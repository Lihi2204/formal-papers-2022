module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Meyer, Hung Tran, Konstantinos
   Tsakalidis, "Certifying Induced Subgraphs in Large Graphs", arXiv:2210.13057,
   https://arxiv.org/abs/2210.13057. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13057.Authentication

/-!
# Joint Non-Vacuity Witnesses (`Witnesses`)

This module constructs concrete, nontrivial, intended-domain instances (`n ∈ {4, 5}`, `B = 2`,
`M = 16`, `W = 4096`) demonstrating joint satisfiability of all hypotheses and both YES and NO
branches of every headline theorem in Meyer–Tran–Tsakalidis (`arXiv:2210.13057`):

- Concrete graphs:
  - `witnessTh5` (`n = 5, m = 6`): split (`|K| = 3, |I| = 2`), threshold (`N(0) ⊊ N(1)`),
    trivially perfect (`γ = Fin.revPerm`), PEO (`Equiv.refl`), zero isolated vertices.
  - `witnessChain4` (`n = 4, m = 3`, induced `P_4` `0-3-1-2`): bipartite chain graph (`W = {0, 1}`,
    `U = {2, 3}`, strictly nested on both sides), and non-threshold / non-trivially-perfect.
  - `SimpleGraph.cycleGraph 4` (`n = 4, m = 4`) & `SimpleGraph.cycleGraph 5` (`n = 5, m = 5`)
    with concrete spanning trees `witnessPathGraph 4` and `witnessPathGraph 5`.
- Witnesses cover all 14 headline theorems: `prop_peo`, `prop_maximumclique`, `lem_split`
  (YES & NO), `prop_universal_isolated`, `lem_threshold` (YES & NO), `prop_uco`,
  `lem_triviallyperfect` (YES & NO), `lem_cycle` (YES & NO), `cor_cycle2`, `lem_chain` (YES & NO),
  `prop_auth_split`, `prop_auth_threshold`, `prop_auth_triviallyperfect`, and `prop_auth_chain`.
-/

public section

namespace Papers.arxiv_2210_13057

/-! ### Disk layout helpers -/

/-- Overlay a list `xs` onto disk `d` starting at block `base` (block size `B`). -/
def putSlice {W : ℕ} (B base : ℕ) (xs : List (EMElem W)) (d : ℕ → List (EMElem W)) :
    ℕ → List (EMElem W) :=
  fun a =>
    if base ≤ a ∧ a < base + numBlocks B xs.length then (xs.drop ((a - base) * B)).take B
    else d a

/-- Empty external-memory disk. -/
def emptyDisk (W : ℕ) : ℕ → List (EMElem W) := fun _ => []

private theorem emptyDisk_wf (W B : ℕ) : ∀ a, (emptyDisk W a).length ≤ B :=
  fun _ => Nat.zero_le B

private theorem putSlice_wf {W B : ℕ} (base : ℕ) (xs : List (EMElem W))
    {d : ℕ → List (EMElem W)} (hd : ∀ a, (d a).length ≤ B) :
    ∀ a, (putSlice B base xs d a).length ≤ B := by
  intro a; unfold putSlice; split_ifs
  · exact List.length_take_le _ _
  · exact hd a

private theorem diskSlice_putSlice_self {W : ℕ} (B base : ℕ) (xs : List (EMElem W))
    (d : ℕ → List (EMElem W)) : DiskSlice (putSlice B base xs d) B base xs := by
  intro j hj
  unfold putSlice
  have h : base ≤ base + j ∧ base + j < base + numBlocks B xs.length := by omega
  simp only [h, and_self, ↓reduceIte, Nat.add_sub_cancel_left]

private theorem diskSlice_putSlice_other {W : ℕ} {B b1 b2 : ℕ} {xs1 xs2 : List (EMElem W)}
    {d : ℕ → List (EMElem W)}
    (hdisj : b1 + numBlocks B xs1.length ≤ b2 ∨ b2 + numBlocks B xs2.length ≤ b1)
    (h : DiskSlice d B b1 xs1) :
    DiskSlice (putSlice B b2 xs2 d) B b1 xs1 := by
  intro j hj
  unfold putSlice
  have hnot : ¬ (b2 ≤ b1 + j ∧ b1 + j < b2 + numBlocks B xs2.length) := by omega
  simp only [hnot, ↓reduceIte]
  exact h j hj

private theorem adjRowRep_putGraph {W B n : ℕ} [NeZero W] (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (ptrBase edgeBase : ℕ)
    (hdisj : ptrBase + numBlocks B (n + 1) ≤ edgeBase ∨
      edgeBase + numBlocks B (2 * G.edgeFinset.card) ≤ ptrBase)
    (d : ℕ → List (EMElem W)) :
    AdjRowRep W B G
      (putSlice B edgeBase (edgeArray W G) (putSlice B ptrBase (ptrArray W G) d))
      ptrBase edgeBase := by
  refine ⟨?_, diskSlice_putSlice_self B edgeBase (edgeArray W G) _⟩
  exact diskSlice_putSlice_other
    (by rw [ptrArray_length, edgeArray_length]; exact hdisj)
    (diskSlice_putSlice_self B ptrBase (ptrArray W G) d)

/-! ### Concrete nontrivial graphs (`n = 4, 5`) -/

/-- Concrete 5-vertex, 6-edge graph (`K_3` on `{2, 3, 4}`, `I = {0, 1}`, edges `0~4, 1~3, 1~4`):
split (`|K| = 3, |I| = 2`), threshold (`N(0) = {4} ⊊ N(1) = {3, 4}`), trivially perfect
(UCO `Fin.revPerm`), and `Equiv.refl` is a non-decreasing-degree PEO. -/
@[expose]
def witnessTh5 : SimpleGraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0) ∨
    (u = 1 ∧ (v = 3 ∨ v = 4)) ∨ ((u = 3 ∨ u = 4) ∧ v = 1) ∨
    (2 ≤ u.val ∧ 2 ≤ v.val ∧ u ≠ v)
  symm := ⟨by
    intro u v h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, h⟩ | ⟨h, rfl⟩ | ⟨hu, hv, hne⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hv, hu, hne.symm⟩)))⟩
  loopless := ⟨by intro u h; fin_cases u <;> simp at h⟩

instance instDecidableRelWitnessTh5 : DecidableRel witnessTh5.Adj := fun u v => by
  unfold witnessTh5; infer_instance

/-- Upper bound `|E(witnessTh5)| ≤ 10`. -/
theorem witnessTh5_edges_le : witnessTh5.edgeFinset.card ≤ 10 := by
  have h := SimpleGraph.card_edgeFinset_le_card_choose_two (G := witnessTh5)
  simp only [Fintype.card_fin] at h
  exact h.trans (by decide)

private theorem witnessTh5_isNonDecDeg : IsNonDecreasingDeg witnessTh5 (Equiv.refl (Fin 5)) := by
  intro u v
  fin_cases u <;> fin_cases v <;> decide

private theorem witnessTh5_isPEO : witnessTh5.IsPerfectElimination (Equiv.refl (Fin 5)) := by
  rw [SimpleGraph.isPerfectElimination_iff]
  intro i j k hij hik hjk hab hac
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [witnessTh5]

private theorem witnessTh5_isSplitPartition :
    witnessTh5.IsSplitPartition {v : Fin 5 | (2 ≤ v.val)} {v : Fin 5 | ¬ (2 ≤ v.val)} := by
  refine ⟨Set.disjoint_left.mpr fun v h1 h2 => h2 h1,
    Set.eq_univ_iff_forall.mpr fun v => by
      simp only [Set.mem_union, Set.mem_ofPred_eq]; omega,
    fun u hu v hv hne => Or.inr (Or.inr (Or.inr (Or.inr ⟨hu, hv, hne⟩))),
    fun u hu v hv _ huv => ?_⟩
  fin_cases u <;> fin_cases v <;> simp_all [witnessTh5]

private theorem witnessTh5_isUCO_rev : IsUCO witnessTh5 (Fin.revPerm (n := 5)) := by
  intro i j hij hreach
  have hwalk_iso : ∀ {S : Set (Fin 5)} {t : Fin 5}
      (_ : ∀ u : Fin 5, u ∈ S → ¬ witnessTh5.Adj u t) {a b : S},
      (witnessTh5.induce S).Walk a b → b.1 = t → a.1 = t := by
    intro S t hiso a b p hb
    induction p with
    | nil => exact hb
    | @cons x y z hxy rest ih =>
        have hy : y.1 = t := ih hb
        exact absurd (hy ▸ hxy) (hiso x.1 x.2)
  have hno_adj0 : ∀ (i : Fin 5), 1 ≤ i.val →
      ∀ u ∈ {v : Fin 5 | i ≤ (Fin.revPerm (n := 5)).symm v}, ¬ witnessTh5.Adj u 0 := by
    intro i hi u hu hadj
    have hu4 : u = 4 := (by decide : ∀ x : Fin 5, witnessTh5.Adj x 0 → x = 4) u hadj
    subst hu4
    simp only [Set.mem_ofPred_eq, Fin.revPerm_symm, Fin.revPerm_apply] at hu
    have h4rev : (Fin.rev (4 : Fin 5)).val = 0 := by decide
    have : i.val ≤ (Fin.rev (4 : Fin 5)).val := hu
    omega
  have hno_adj1 : ∀ u ∈ {v : Fin 5 | (2 : Fin 5) ≤ (Fin.revPerm (n := 5)).symm v},
      ¬ witnessTh5.Adj u 1 := by
    intro u hu hadj
    have hu34 : u = 3 ∨ u = 4 :=
      (by decide : ∀ x : Fin 5, witnessTh5.Adj x 1 → x = 3 ∨ x = 4) u hadj
    simp only [Set.mem_ofPred_eq, Fin.revPerm_symm, Fin.revPerm_apply] at hu
    have : (2 : ℕ) ≤ (Fin.rev u).val := hu
    rcases hu34 with rfl | rfl
    · have : (Fin.rev (3 : Fin 5)).val = 1 := by decide
      omega
    · have : (Fin.rev (4 : Fin 5)).val = 0 := by decide
      omega
  fin_cases i <;> fin_cases j
  · exact absurd hij (by decide)
  · decide
  · decide
  · decide
  · decide
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · decide
  · decide
  · exfalso
    obtain ⟨p⟩ := hreach
    have h0 : Fin.revPerm (n := 5) 1 = 0 :=
      hwalk_iso (hno_adj0 1 (by decide)) p (by simp [Fin.revPerm, Fin.rev])
    exact absurd h0 (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exfalso
    obtain ⟨p⟩ := hreach
    have h1 : Fin.revPerm (n := 5) 2 = 1 :=
      hwalk_iso hno_adj1 p (by simp [Fin.revPerm, Fin.rev])
    exact absurd h1 (by decide)
  · exfalso
    obtain ⟨p⟩ := hreach
    have h0 : Fin.revPerm (n := 5) 2 = 0 :=
      hwalk_iso (hno_adj0 2 (by decide)) p (by simp [Fin.revPerm, Fin.rev])
    exact absurd h0 (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exfalso
    obtain ⟨p⟩ := hreach
    have h0 : Fin.revPerm (n := 5) 3 = 0 :=
      hwalk_iso (hno_adj0 3 (by decide)) p (by simp [Fin.revPerm, Fin.rev])
    exact absurd h0 (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)

/-- Concrete 4-vertex, 3-edge bipartite chain graph (`P_4`: `0-3-1-2`) with `W = {0, 1}`,
`U = {2, 3}`, `N(0) = {3} ⊊ N(1) = {2, 3}`, and `N(2) = {1} ⊊ N(3) = {0, 1}`. -/
@[expose]
def witnessChain4 : SimpleGraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
    (u = 1 ∧ (v = 2 ∨ v = 3)) ∨ ((u = 2 ∨ u = 3) ∧ v = 1)
  symm := ⟨by
    intro u v h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, h⟩ | ⟨h, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inr ⟨h, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))⟩
  loopless := ⟨by intro u h; fin_cases u <;> simp at h⟩

instance instDecidableRelWitnessChain4 : DecidableRel witnessChain4.Adj := fun u v => by
  unfold witnessChain4; infer_instance

/-- Upper bound `|E(witnessChain4)| ≤ 6`. -/
theorem witnessChain4_edges_le : witnessChain4.edgeFinset.card ≤ 6 := by
  have h := SimpleGraph.card_edgeFinset_le_card_choose_two (G := witnessChain4)
  simp only [Fintype.card_fin] at h
  exact h.trans (by decide)

private theorem witnessChain4_not_threshold : ¬ witnessChain4.IsThresholdGraph := by
  have hv : (ThresholdCert.noP4 (W := 4096) ⟨0, by decide⟩ ⟨3, by decide⟩
      ⟨1, by decide⟩ ⟨2, by decide⟩).IsValidNoCert witnessChain4 := by
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    decide
  exact hv.not_isThresholdGraph.2

private theorem witnessChain4_not_triviallyPerfect : ¬ IsTriviallyPerfect witnessChain4 := by
  have hv : (TriviallyPerfectCert.noP4 (W := 4096) ⟨0, by decide⟩ ⟨3, by decide⟩
      ⟨1, by decide⟩ ⟨2, by decide⟩).IsValidNoCert witnessChain4 := by
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    decide
  exact hv.not_isTriviallyPerfect.2

/-- Concrete path graph `P_n` on `Fin n` serving as an explicit spanning tree of `cycleGraph n`. -/
@[expose]
def witnessPathGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u.val + 1 = v.val ∨ v.val + 1 = u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

instance instDecidableRelWitnessPathGraph (n : ℕ) :
    DecidableRel (witnessPathGraph n).Adj := fun u v => by
  unfold witnessPathGraph; infer_instance

private theorem witnessPathGraph_connected {n : ℕ} (u v : Fin n) :
    (witnessPathGraph n).Reachable u v := by
  suffices h : ∀ d (a b : Fin n), a.val + d = b.val → (witnessPathGraph n).Reachable a b by
    rcases le_total u.val v.val with hle | hle
    · exact h (v.val - u.val) u v (by omega)
    · exact (h (u.val - v.val) v u (by omega)).symm
  intro d; induction d with
  | zero => intro a b hab; have : a = b := Fin.ext (by omega); subst this; exact .refl _
  | succ d ih =>
      intro a b hab
      let m : Fin n := ⟨a.val + 1, by omega⟩
      have ham : (witnessPathGraph n).Adj a m := Or.inl rfl
      exact ham.reachable.trans (ih m b (by dsimp only [m]; omega))

private theorem witnessPathGraph_isAcyclic (n : ℕ) : (witnessPathGraph n).IsAcyclic := by
  intro u p hp
  have hne : p.support.toFinset.Nonempty := ⟨u, List.mem_toFinset.mpr p.start_mem_support⟩
  let m := p.support.toFinset.max' hne
  have hm_mem : m ∈ p.support := List.mem_toFinset.mp (Finset.max'_mem _ hne)
  have hm_le : ∀ x ∈ p.support, x ≤ m := fun x hx =>
    Finset.le_max' _ x (List.mem_toFinset.mpr hx)
  let q := p.rotate m hm_mem
  have hq : q.IsCycle := hp.rotate hm_mem
  have hq_len : 3 ≤ q.length := hq.three_le_length
  have h1_adj : (witnessPathGraph n).Adj m (q.getVert 1) := by
    have := q.adj_getVert_succ (i := 0) (by omega)
    simpa [SimpleGraph.Walk.getVert_zero] using this
  have h2_adj : (witnessPathGraph n).Adj (q.getVert (q.length - 1)) m := by
    have := q.adj_getVert_succ (i := q.length - 1) (by omega)
    have heq : q.length - 1 + 1 = q.length := by omega
    simpa [heq, SimpleGraph.Walk.getVert_length] using this
  have hrot_sub : ∀ x ∈ q.support, x ∈ p.support := fun x hx =>
    (SimpleGraph.Walk.mem_support_rotate_iff p m hm_mem).mp hx
  have h1_le : q.getVert 1 ≤ m := hm_le _ (hrot_sub _ (q.getVert_mem_support 1))
  have h2_le : q.getVert (q.length - 1) ≤ m :=
    hm_le _ (hrot_sub _ (q.getVert_mem_support (q.length - 1)))
  have h1_eq : (q.getVert 1).val + 1 = m.val := by
    rcases h1_adj with h | h
    · have : m.val + 1 ≤ m.val := h.le.trans h1_le; omega
    · exact h
  have h2_eq : (q.getVert (q.length - 1)).val + 1 = m.val := by
    rcases h2_adj with h | h
    · exact h
    · have : m.val + 1 ≤ m.val := h.le.trans h2_le; omega
  have hsame : q.getVert 1 = q.getVert (q.length - 1) := Fin.ext (by omega)
  have hnd := hq.support_nodup
  have hlen_sup : q.support.length = q.length + 1 := q.length_support
  have htail_len : q.support.tail.length = q.length := by simp [hlen_sup]
  have hidx1 : 0 < q.support.tail.length := by omega
  have hidx2 : q.length - 2 < q.support.tail.length := by omega
  have hg1 : q.support.tail[0]'hidx1 = q.getVert 1 := by
    rw [List.getElem_tail, SimpleGraph.Walk.getVert_eq_support_getElem q (by omega)]
  have hg2 : q.support.tail[q.length - 2]'hidx2 = q.getVert (q.length - 1) := by
    rw [List.getElem_tail, SimpleGraph.Walk.getVert_eq_support_getElem q (by omega)]
    congr 1; omega
  have hinj := (List.Nodup.getElem_inj_iff hnd).mp (hg1.trans (hsame.trans hg2.symm))
  omega

/-- `witnessPathGraph 4` is a spanning forest of `cycleGraph 4`. -/
theorem witnessPathGraph_spanning_cycleGraph4 :
    IsSpanningForestOf (witnessPathGraph 4) (SimpleGraph.cycleGraph 4) :=
  ⟨fun u v => by fin_cases u <;> fin_cases v <;> decide,
   witnessPathGraph_isAcyclic 4, fun u v _ => witnessPathGraph_connected u v⟩

/-- `witnessPathGraph 5` is a spanning forest of `cycleGraph 5`. -/
theorem witnessPathGraph_spanning_cycleGraph5 :
    IsSpanningForestOf (witnessPathGraph 5) (SimpleGraph.cycleGraph 5) :=
  ⟨fun u v => by fin_cases u <;> fin_cases v <;> decide,
   witnessPathGraph_isAcyclic 5, fun u v _ => witnessPathGraph_connected u v⟩

/-- Upper bound `|E(cycleGraph 4)| ≤ 6`. -/
theorem cycleGraph4_edges_le : (SimpleGraph.cycleGraph 4).edgeFinset.card ≤ 6 := by
  have h := SimpleGraph.card_edgeFinset_le_card_choose_two (G := SimpleGraph.cycleGraph 4)
  simp only [Fintype.card_fin] at h
  exact h.trans (by decide)

/-- Upper bound `|E(cycleGraph 5)| ≤ 10`. -/
theorem cycleGraph5_edges_le : (SimpleGraph.cycleGraph 5).edgeFinset.card ≤ 10 := by
  have h := SimpleGraph.card_edgeFinset_le_card_choose_two (G := SimpleGraph.cycleGraph 5)
  simp only [Fintype.card_fin] at h
  exact h.trans (by decide)

private theorem cycleGraph4_not_split : ¬ (SimpleGraph.cycleGraph 4).IsSplit := by
  have hv : (SplitCert.noC4 (W := 4096) ⟨0, by decide⟩ ⟨1, by decide⟩
      ⟨2, by decide⟩ ⟨3, by decide⟩).IsValidNoCert (SimpleGraph.cycleGraph 4) := by
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    decide
  exact hv.not_isSplit.2

private theorem cycleGraph5_not_bipartite : ¬ (SimpleGraph.cycleGraph 5).IsBipartite := by
  have hcyc : IsSimpleOddCycle (SimpleGraph.cycleGraph 5) (List.finRange 5) := by
    refine ⟨by decide, by decide, List.nodup_finRange 5, fun i hi => ?_⟩
    have hi5 : i < 5 := by simpa only [List.length_finRange] using hi
    have hstep : ∀ k : Fin 5, (SimpleGraph.cycleGraph 5).Adj
        ((List.finRange 5)[k.val]'(by rw [List.length_finRange]; exact k.isLt))
        ((List.finRange 5)[(k.val + 1) % 5]'(by
          rw [List.length_finRange]; exact Nat.mod_lt _ (by decide))) := by
      decide
    simpa only [List.length_finRange] using hstep ⟨i, hi5⟩
  exact hcyc.not_isBipartite

/-! ### Joint non-vacuity witnesses for all 14 headline theorems (`W = 4096, B = 2, M = 16`) -/

/-- Joint non-vacuity witness for **Proposition 1 (`prop_peo`)** on `witnessTh5`
(`n = 5, m = 6`). -/
theorem witness_prop_peo :
    ∃ (cfg' : EMConfig 4096 (16 / 2)) (io : ℕ),
      (emVerifyPEO (W := 4096) (M := 16) (B := 2) (by decide)).Run
        (⟨0, by decide⟩, ⟨50, by decide⟩, ⟨100, by decide⟩,
          ⟨5, by decide⟩, ⟨2 * witnessTh5.edgeFinset.card, by
            have := witnessTh5_edges_le; omega⟩, ⟨200, by decide⟩)
        (EMConfig.emptyRam
          (putSlice 2 100 (rankArray 4096 (Equiv.refl (Fin 5)))
            (putSlice 2 50 (edgeArray 4096 witnessTh5)
              (putSlice 2 0 (ptrArray 4096 witnessTh5) (emptyDisk 4096)))))
        none cfg' io ∧
      io ≤ 36 * sortIO 16 2 (5 + 2 * witnessTh5.edgeFinset.card + 1) := by
  have hm := witnessTh5_edges_le
  have hnb5 : numBlocks 2 (5 + 4 * witnessTh5.edgeFinset.card + 1) ≤ 50 :=
    (numBlocks_mono (by omega : 5 + 4 * witnessTh5.edgeFinset.card + 1 ≤ 46)).trans (by decide)
  have hnbP : numBlocks 2 (5 + 1) ≤ 50 := by decide
  have hnbE : numBlocks 2 (2 * witnessTh5.edgeFinset.card) ≤ 50 :=
    (numBlocks_mono (by omega : 2 * witnessTh5.edgeFinset.card ≤ 20)).trans (by decide)
  have hnbR : numBlocks 2 5 ≤ 50 := by decide
  let d := putSlice 2 100 (rankArray 4096 (Equiv.refl (Fin 5)))
    (putSlice 2 50 (edgeArray 4096 witnessTh5)
      (putSlice 2 0 (ptrArray 4096 witnessTh5) (emptyDisk 4096)))
  have hrep : AdjRowRep 4096 2 witnessTh5 d 0 50 := by
    have hbase := adjRowRep_putGraph (W := 4096) (B := 2) witnessTh5 0 50
      (Or.inl (by omega)) (emptyDisk 4096)
    exact ⟨diskSlice_putSlice_other
        (by rw [ptrArray_length, rankArray_length]; left; omega) hbase.1,
      diskSlice_putSlice_other
        (by rw [edgeArray_length, rankArray_length]; left; omega) hbase.2⟩
  have hrank : DiskSlice d 2 100 (rankArray 4096 (Equiv.refl (Fin 5))) :=
    diskSlice_putSlice_self 2 100 _ _
  have hwf : (EMConfig.emptyRam (F := 16 / 2) d).WellFormed 2 :=
    EMConfig.wellFormed_emptyRam
      (putSlice_wf 100 _ (putSlice_wf 50 _ (putSlice_wf 0 _ (emptyDisk_wf 4096 2))))
  obtain ⟨res, cfg', io, hrun, hio, hiff, _, _⟩ :=
    prop_peo (W := 4096) (M := 16) (B := 2) (by decide) (by decide)
      witnessTh5 (Equiv.refl (Fin 5))
      (ptrBase := ⟨0, by decide⟩) (edgeBase := ⟨50, by decide⟩)
      (rankBase := ⟨100, by decide⟩) (workBase := ⟨200, by decide⟩)
      (by dsimp only; omega) (by omega) (Or.inr (by dsimp only; omega))
      (Or.inr (by dsimp only; omega)) (Or.inr (by dsimp only; omega))
      hwf hrep hrank
  have hnone : res = none := hiff.mpr witnessTh5_isPEO
  subst hnone
  exact ⟨cfg', io, hrun, hio⟩

/-- Joint non-vacuity witness for **Proposition 2 (`prop_maximumclique`)** on `witnessTh5`. -/
theorem witness_prop_maximumclique :
    ∃ (cfg' : EMConfig 4096 (16 / 2)) (io : ℕ),
      (emMaxClique (W := 4096) (M := 16) (B := 2) (by decide)).Run
        (⟨0, by decide⟩, ⟨5, by decide⟩,
          ⟨2 * witnessTh5.edgeFinset.card, by have := witnessTh5_edges_le; omega⟩,
          ⟨50, by decide⟩, ⟨100, by decide⟩)
        (EMConfig.emptyRam
          (putSlice 2 0 (dirEdgeArray 4096 (witnessTh5.comap (Equiv.refl (Fin 5))))
            (emptyDisk 4096)))
        ⟨witnessTh5.cliqueNum, by have := cliqueNum_le_n witnessTh5; omega⟩ cfg' io ∧
      io ≤ 7 * sortIO 16 2 (2 * witnessTh5.edgeFinset.card) := by
  have hm := witnessTh5_edges_le
  have hnbE : numBlocks 2 (2 * witnessTh5.edgeFinset.card) ≤ 50 :=
    (numBlocks_mono (by omega : 2 * witnessTh5.edgeFinset.card ≤ 20)).trans (by decide)
  let d := putSlice 2 0 (dirEdgeArray 4096 (witnessTh5.comap (Equiv.refl (Fin 5)))) (emptyDisk 4096)
  have hwf : (EMConfig.emptyRam (F := 16 / 2) d).WellFormed 2 :=
    EMConfig.wellFormed_emptyRam (putSlice_wf 0 _ (emptyDisk_wf 4096 2))
  obtain ⟨cfg', io, hrun, hio, _, _⟩ :=
    prop_maximumclique (W := 4096) (M := 16) (B := 2) (by decide) (by decide)
      witnessTh5 (Equiv.refl (Fin 5)) witnessTh5_isPEO (by decide) (by omega)
      (inBase := ⟨0, by decide⟩) (scrBase := ⟨50, by decide⟩) (outBase := ⟨100, by decide⟩)
      (List.Perm.refl _) (Or.inr (by dsimp only; omega)) (Or.inr (by dsimp only; omega))
      (Or.inr (by dsimp only; omega)) hwf (diskSlice_putSlice_self 2 0 _ _)
  exact ⟨cfg', io, hrun, hio⟩

private theorem witnessTh5_cert_setup :
    let d := putSlice 2 50 (edgeArray 4096 witnessTh5)
      (putSlice 2 0 (ptrArray 4096 witnessTh5) (emptyDisk 4096))
    let S := numBlocks 2 (4 * 5 + 4 * witnessTh5.edgeFinset.card + 1)
    4 * 5 + 4 * witnessTh5.edgeFinset.card + 2 < 4096 ∧
    200 + 9 * S < 4096 ∧
    (200 + 9 * S ≤ 0 ∨ 0 + numBlocks 2 (5 + 1) ≤ 200) ∧
    (200 + 9 * S ≤ 50 ∨ 50 + numBlocks 2 (2 * witnessTh5.edgeFinset.card) ≤ 200) ∧
    (200 + 9 * S ≤ 100 ∨ 100 + numBlocks 2 5 ≤ 200) ∧
    (EMConfig.emptyRam (F := 16 / 2) d).WellFormed 2 ∧
    AdjRowRep 4096 2 witnessTh5 d 0 50 := by
  have hm := witnessTh5_edges_le
  have hnbS : numBlocks 2 (4 * 5 + 4 * witnessTh5.edgeFinset.card + 1) ≤ 100 :=
    (numBlocks_mono (by omega : 4 * 5 + 4 * witnessTh5.edgeFinset.card + 1 ≤ 61)).trans
      (by decide)
  have hnbP : numBlocks 2 (5 + 1) ≤ 50 := by decide
  have hnbE : numBlocks 2 (2 * witnessTh5.edgeFinset.card) ≤ 50 :=
    (numBlocks_mono (by omega : 2 * witnessTh5.edgeFinset.card ≤ 20)).trans (by decide)
  have hnbC : numBlocks 2 5 ≤ 50 := by decide
  exact ⟨by omega, by omega, Or.inr (by omega), Or.inr (by omega), Or.inr (by omega),
    EMConfig.wellFormed_emptyRam (putSlice_wf 50 _ (putSlice_wf 0 _ (emptyDisk_wf 4096 2))),
    adjRowRep_putGraph (W := 4096) (B := 2) witnessTh5 0 50 (Or.inl (by omega)) (emptyDisk 4096)⟩

private theorem witnessChain4_cert_setup :
    let d := putSlice 2 50 (edgeArray 4096 witnessChain4)
      (putSlice 2 0 (ptrArray 4096 witnessChain4) (emptyDisk 4096))
    let S := numBlocks 2 (4 * 4 + 4 * witnessChain4.edgeFinset.card + 1)
    4 * 4 + 4 * witnessChain4.edgeFinset.card + 2 < 4096 ∧
    200 + 9 * S < 4096 ∧
    (200 + 9 * S ≤ 0 ∨ 0 + numBlocks 2 (4 + 1) ≤ 200) ∧
    (200 + 9 * S ≤ 50 ∨ 50 + numBlocks 2 (2 * witnessChain4.edgeFinset.card) ≤ 200) ∧
    (200 + 9 * S ≤ 100 ∨ 100 + numBlocks 2 4 ≤ 200) ∧
    (EMConfig.emptyRam (F := 16 / 2) d).WellFormed 2 ∧
    AdjRowRep 4096 2 witnessChain4 d 0 50 := by
  have hm := witnessChain4_edges_le
  have hnbS : numBlocks 2 (4 * 4 + 4 * witnessChain4.edgeFinset.card + 1) ≤ 100 :=
    (numBlocks_mono (by omega : 4 * 4 + 4 * witnessChain4.edgeFinset.card + 1 ≤ 41)).trans
      (by decide)
  have hnbP : numBlocks 2 (4 + 1) ≤ 50 := by decide
  have hnbE : numBlocks 2 (2 * witnessChain4.edgeFinset.card) ≤ 50 :=
    (numBlocks_mono (by omega : 2 * witnessChain4.edgeFinset.card ≤ 12)).trans (by decide)
  have hnbC : numBlocks 2 4 ≤ 50 := by decide
  exact ⟨by omega, by omega, Or.inr (by omega), Or.inr (by omega), Or.inr (by omega),
    EMConfig.wellFormed_emptyRam (putSlice_wf 50 _ (putSlice_wf 0 _ (emptyDisk_wf 4096 2))),
    adjRowRep_putGraph (W := 4096) (B := 2) witnessChain4 0 50 (Or.inl (by omega))
      (emptyDisk 4096)⟩

/-- Joint non-vacuity witness for **Lemma 1 (`lem_split`)** — YES branch on `witnessTh5` and
NO branch on `cycleGraph 4`. -/
theorem witness_lem_split :
    (∃ (k : Fin 4096) (cfg' : EMConfig 4096 (16 / 2)) (io : ℕ),
      (emCertifySplit (W := 4096) (M := 16) (B := 2) (by decide)).Run
        (⟨0, by decide⟩, ⟨50, by decide⟩, ⟨5, by decide⟩,
          ⟨2 * witnessTh5.edgeFinset.card, by have := witnessTh5_edges_le; omega⟩,
          ⟨100, by decide⟩, ⟨200, by decide⟩)
        (EMConfig.emptyRam
          (putSlice 2 50 (edgeArray 4096 witnessTh5)
            (putSlice 2 0 (ptrArray 4096 witnessTh5) (emptyDisk 4096))))
        (SplitCert.yes k) cfg' io ∧ k.val = witnessTh5.cliqueNum) ∧
    (∃ (cert : SplitCert 4096) (cfg' : EMConfig 4096 (16 / 2)) (io : ℕ),
      (emCertifySplit (W := 4096) (M := 16) (B := 2) (by decide)).Run
        (⟨0, by decide⟩, ⟨50, by decide⟩, ⟨4, by decide⟩,
          ⟨2 * (SimpleGraph.cycleGraph 4).edgeFinset.card, by
            have := cycleGraph4_edges_le; omega⟩,
          ⟨100, by decide⟩, ⟨200, by decide⟩)
        (EMConfig.emptyRam
          (putSlice 2 50 (edgeArray 4096 (SimpleGraph.cycleGraph 4))
            (putSlice 2 0 (ptrArray 4096 (SimpleGraph.cycleGraph 4)) (emptyDisk 4096))))
        cert cfg' io ∧ cert.IsValidNoCert (SimpleGraph.cycleGraph 4)) := by
  constructor
  · obtain ⟨hnmW, hworkW, hdp, hde, hdc, hwf, hrep⟩ := witnessTh5_cert_setup
    obtain ⟨cert, _, cfg', io, hrun, _, _, hspec, _⟩ :=
      lem_split (W := 4096) (M := 16) (B := 2) (by decide) (by decide) witnessTh5 hnmW
        (ptrBase := ⟨0, by decide⟩) (edgeBase := ⟨50, by decide⟩)
        (certBase := ⟨100, by decide⟩) (workBase := ⟨200, by decide⟩)
        hworkW hdp hde hdc hwf hrep
    cases cert with
    | yes k => exact ⟨k, cfg', io, hrun, hspec.2.1⟩
    | noC4 _ _ _ _ => exact absurd ⟨_, _, witnessTh5_isSplitPartition⟩ hspec.2
    | noC5 _ _ _ _ _ => exact absurd ⟨_, _, witnessTh5_isSplitPartition⟩ hspec.2
    | no2K2 _ _ _ _ => exact absurd ⟨_, _, witnessTh5_isSplitPartition⟩ hspec.2
  · have hm := cycleGraph4_edges_le
    have hnbS : numBlocks 2 (4 * 4 + 4 * (SimpleGraph.cycleGraph 4).edgeFinset.card + 1) ≤ 100 :=
      (numBlocks_mono (by omega :
        4 * 4 + 4 * (SimpleGraph.cycleGraph 4).edgeFinset.card + 1 ≤ 41)).trans (by decide)
    have hnbP : numBlocks 2 (4 + 1) ≤ 50 := by decide
    have hnbE : numBlocks 2 (2 * (SimpleGraph.cycleGraph 4).edgeFinset.card) ≤ 50 :=
      (numBlocks_mono (by omega :
        2 * (SimpleGraph.cycleGraph 4).edgeFinset.card ≤ 12)).trans (by decide)
    have hnbC : numBlocks 2 4 ≤ 50 := by decide
    let d := putSlice 2 50 (edgeArray 4096 (SimpleGraph.cycleGraph 4))
      (putSlice 2 0 (ptrArray 4096 (SimpleGraph.cycleGraph 4)) (emptyDisk 4096))
    have hwf : (EMConfig.emptyRam (F := 16 / 2) d).WellFormed 2 :=
      EMConfig.wellFormed_emptyRam (putSlice_wf 50 _ (putSlice_wf 0 _ (emptyDisk_wf 4096 2)))
    obtain ⟨cert, _, cfg', io, hrun, _, _, hspec, _⟩ :=
      lem_split (W := 4096) (M := 16) (B := 2) (by decide) (by decide)
        (SimpleGraph.cycleGraph 4) (by omega)
        (ptrBase := ⟨0, by decide⟩) (edgeBase := ⟨50, by decide⟩)
        (certBase := ⟨100, by decide⟩) (workBase := ⟨200, by decide⟩)
        (by dsimp only; omega) (Or.inr (by dsimp only; omega))
        (Or.inr (by dsimp only; omega)) (Or.inr (by dsimp only; omega))
        hwf (adjRowRep_putGraph (W := 4096) (B := 2) (SimpleGraph.cycleGraph 4) 0 50
          (Or.inl (by omega)) (emptyDisk 4096))
    cases cert with
    | yes _ => exact absurd hspec.1 cycleGraph4_not_split
    | noC4 _ _ _ _ => exact ⟨_, cfg', io, hrun, hspec.1⟩
    | noC5 _ _ _ _ _ => exact ⟨_, cfg', io, hrun, hspec.1⟩
    | no2K2 _ _ _ _ => exact ⟨_, cfg', io, hrun, hspec.1⟩

/-- Joint non-vacuity witness for **Proposition 3 (`prop_universal_isolated`)** on `witnessTh5`. -/
theorem witness_prop_universal_isolated :
    ∃ (cfg' : EMConfig 4096 (16 / 2)) (io : ℕ),
      (emThresholdPeel (W := 4096) (M := 16) (B := 2) (by decide)).Run
        (⟨0, by decide⟩, ⟨5, by decide⟩,
          ⟨2 * witnessTh5.edgeFinset.card, by have := witnessTh5_edges_le; omega⟩,
          ⟨50, by decide⟩, ⟨100, by decide⟩, ⟨150, by decide⟩, ⟨200, by decide⟩)
        (EMConfig.emptyRam
          (putSlice 2 0 (dirEdgeArray 4096 (witnessTh5.comap (Equiv.refl (Fin 5))))
            (emptyDisk 4096)))
        true cfg' io ∧
      witnessTh5.IsThresholdGraph := by
  have hm := witnessTh5_edges_le
  have hnbN : numBlocks 2 (2 * 5) ≤ 50 := by decide
  have hnbM : numBlocks 2 (5 + 2 * witnessTh5.edgeFinset.card) ≤ 50 :=
    (numBlocks_mono (by omega : 5 + 2 * witnessTh5.edgeFinset.card ≤ 25)).trans (by decide)
  have hnbE : numBlocks 2 (2 * witnessTh5.edgeFinset.card) ≤ 50 :=
    (numBlocks_mono (by omega : 2 * witnessTh5.edgeFinset.card ≤ 20)).trans (by decide)
  let d := putSlice 2 0 (dirEdgeArray 4096 (witnessTh5.comap (Equiv.refl (Fin 5)))) (emptyDisk 4096)
  have hwf : (EMConfig.emptyRam (F := 16 / 2) d).WellFormed 2 :=
    EMConfig.wellFormed_emptyRam (putSlice_wf 0 _ (emptyDisk_wf 4096 2))
  obtain ⟨ans, cfg', io, hrun, _, hiff, _⟩ :=
    prop_universal_isolated (W := 4096) (M := 16) (B := 2) (by decide) (by decide)
      witnessTh5 (Equiv.refl (Fin 5)) witnessTh5_isNonDecDeg (by omega)
      (dirBase := ⟨0, by decide⟩) (b1 := ⟨50, by decide⟩) (b2 := ⟨100, by decide⟩)
      (b3 := ⟨150, by decide⟩) (b4 := ⟨200, by decide⟩)
      (by dsimp only; exact ⟨Or.inr (by omega), Or.inr (by omega), Or.inr (by omega),
        Or.inr (by omega), Or.inr (by omega), Or.inr (by omega), Or.inr (by omega),
        Or.inr (by omega)⟩)
      hwf (diskSlice_putSlice_self 2 0 _ _)
  have hth : witnessTh5.IsThresholdGraph := by
    rw [isThresholdGraph_iff_split_and_nno]
    refine ⟨{v : Fin 5 | 2 ≤ v.val}, {v : Fin 5 | ¬ (2 ≤ v.val)}, witnessTh5_isSplitPartition, 2,
      { toFun := fun r => ⟨⟨r.val, by omega⟩, by simp; omega⟩
        invFun := fun v => ⟨v.1.val, by have := v.2; simp at this; omega⟩
        left_inv := fun r => by ext; simp
        right_inv := fun v => by ext; simp }, fun i j hij x hx => ?_⟩
    fin_cases i <;> fin_cases j <;> fin_cases x <;> simp_all [witnessTh5]
  have hans : ans = true := hiff.mpr hth
  subst hans
  exact ⟨cfg', io, hrun, hth⟩

/-- Joint non-vacuity witness for **Lemma 2 (`lem_threshold`)** — YES branch on `witnessTh5` and
NO branch on `witnessChain4` (`P_4`). -/
theorem witness_lem_threshold :
    (∃ (len : Fin 4096) (cfg' : EMConfig 4096 (16 / 2)) (io : ℕ),
      (emCertifyThreshold (W := 4096) (M := 16) (B := 2) (by decide)).Run
        (⟨0, by decide⟩, ⟨50, by decide⟩, ⟨5, by decide⟩,
          ⟨2 * witnessTh5.edgeFinset.card, by have := witnessTh5_edges_le; omega⟩,
          ⟨100, by decide⟩, ⟨200, by decide⟩)
        (EMConfig.emptyRam
          (putSlice 2 50 (edgeArray 4096 witnessTh5)
            (putSlice 2 0 (ptrArray 4096 witnessTh5) (emptyDisk 4096))))
        (ThresholdCert.yes len) cfg' io ∧ witnessTh5.IsThresholdGraph) ∧
    (∃ (cert : ThresholdCert 4096) (cfg' : EMConfig 4096 (16 / 2)) (io : ℕ),
      (emCertifyThreshold (W := 4096) (M := 16) (B := 2) (by decide)).Run
        (⟨0, by decide⟩, ⟨50, by decide⟩, ⟨4, by decide⟩,
          ⟨2 * witnessChain4.edgeFinset.card, by have := witnessChain4_edges_le; omega⟩,
          ⟨100, by decide⟩, ⟨200, by decide⟩)
        (EMConfig.emptyRam
          (putSlice 2 50 (edgeArray 4096 witnessChain4)
            (putSlice 2 0 (ptrArray 4096 witnessChain4) (emptyDisk 4096))))
        cert cfg' io ∧ cert.IsValidNoCert witnessChain4) := by
  constructor
  · obtain ⟨_, _, _, hth⟩ := witness_prop_universal_isolated
    obtain ⟨hnmW, hworkW, hdp, hde, hdc, hwf, hrep⟩ := witnessTh5_cert_setup
    obtain ⟨cert, _, cfg', io, hrun, _, hspec, _⟩ :=
      lem_threshold (W := 4096) (M := 16) (B := 2) (by decide) (by decide) witnessTh5 hnmW
        (ptrBase := ⟨0, by decide⟩) (edgeBase := ⟨50, by decide⟩)
        (certBase := ⟨100, by decide⟩) (workBase := ⟨200, by decide⟩)
        hworkW hdp hde hdc hwf hrep
    cases cert with
    | yes len => exact ⟨len, cfg', io, hrun, hspec.1⟩
    | noP4 _ _ _ _ => exact absurd hth hspec.2
    | noC4 _ _ _ _ => exact absurd hth hspec.2
    | no2K2 _ _ _ _ => exact absurd hth hspec.2
  · obtain ⟨hnmW, hworkW, hdp, hde, hdc, hwf, hrep⟩ := witnessChain4_cert_setup
    obtain ⟨cert, _, cfg', io, hrun, _, hspec, _⟩ :=
      lem_threshold (W := 4096) (M := 16) (B := 2) (by decide) (by decide) witnessChain4 hnmW
        (ptrBase := ⟨0, by decide⟩) (edgeBase := ⟨50, by decide⟩)
        (certBase := ⟨100, by decide⟩) (workBase := ⟨200, by decide⟩)
        hworkW hdp hde hdc hwf hrep
    cases cert with
    | yes _ => exact absurd hspec.1 witnessChain4_not_threshold
    | noP4 _ _ _ _ => exact ⟨_, cfg', io, hrun, hspec.1⟩
    | noC4 _ _ _ _ => exact ⟨_, cfg', io, hrun, hspec.1⟩
    | no2K2 _ _ _ _ => exact ⟨_, cfg', io, hrun, hspec.1⟩

/-- Joint non-vacuity witness for **Proposition 4 (`prop_uco`)** on `witnessTh5`
with `Fin.revPerm`. -/
theorem witness_prop_uco :
    ∃ (cfg' : EMConfig 4096 (16 / 2)) (io : ℕ),
      (emVerifyUCO (W := 4096) (M := 16) (B := 2) (by decide)).Run
        (⟨0, by decide⟩,
          ⟨2 * witnessTh5.edgeFinset.card, by have := witnessTh5_edges_le; omega⟩,
          ⟨50, by decide⟩, ⟨100, by decide⟩, ⟨150, by decide⟩)
        (EMConfig.emptyRam
          (putSlice 2 0 (dirEdgeArray 4096 (witnessTh5.comap (Fin.revPerm (n := 5))))
            (emptyDisk 4096)))
        none cfg' io := by
  have hm := witnessTh5_edges_le
  have hnbE : numBlocks 2 (2 * witnessTh5.edgeFinset.card) ≤ 50 :=
    (numBlocks_mono (by omega : 2 * witnessTh5.edgeFinset.card ≤ 20)).trans (by decide)
  let d := putSlice 2 0 (dirEdgeArray 4096 (witnessTh5.comap (Fin.revPerm (n := 5))))
    (emptyDisk 4096)
  have hwf : (EMConfig.emptyRam (F := 16 / 2) d).WellFormed 2 :=
    EMConfig.wellFormed_emptyRam (putSlice_wf 0 _ (emptyDisk_wf 4096 2))
  obtain ⟨res, cfg', io, hrun, _, hiff, _, _⟩ :=
    prop_uco (W := 4096) (M := 16) (B := 2) (by decide) (by decide)
      witnessTh5 (Fin.revPerm (n := 5)) (by decide) (by omega)
      (dirBase := ⟨0, by decide⟩) (bufFwd := ⟨50, by decide⟩)
      (bufScr := ⟨100, by decide⟩) (bufSort := ⟨150, by decide⟩)
      (by dsimp only; exact ⟨Or.inr (by omega), Or.inr (by omega),
        Or.inr (by omega), Or.inr (by omega)⟩)
      hwf (diskSlice_putSlice_self 2 0 _ _)
  have hnone : res = none := hiff.mpr witnessTh5_isUCO_rev
  subst hnone
  exact ⟨cfg', io, hrun⟩

/-- Joint non-vacuity witness for **Lemma 3 (`lem_triviallyperfect`)** — YES branch on `witnessTh5`
and NO branch on `witnessChain4` (`P_4`). -/
theorem witness_lem_triviallyperfect :
    (∃ (cfg' : EMConfig 4096 (16 / 2)) (io : ℕ),
      (emCertifyTriviallyPerfect (W := 4096) (M := 16) (B := 2) (by decide)).Run
        (⟨0, by decide⟩, ⟨50, by decide⟩, ⟨5, by decide⟩,
          ⟨2 * witnessTh5.edgeFinset.card, by have := witnessTh5_edges_le; omega⟩,
          ⟨100, by decide⟩, ⟨200, by decide⟩)
        (EMConfig.emptyRam
          (putSlice 2 50 (edgeArray 4096 witnessTh5)
            (putSlice 2 0 (ptrArray 4096 witnessTh5) (emptyDisk 4096))))
        TriviallyPerfectCert.yes cfg' io ∧ IsTriviallyPerfect witnessTh5) ∧
    (∃ (cert : TriviallyPerfectCert 4096) (cfg' : EMConfig 4096 (16 / 2)) (io : ℕ),
      (emCertifyTriviallyPerfect (W := 4096) (M := 16) (B := 2) (by decide)).Run
        (⟨0, by decide⟩, ⟨50, by decide⟩, ⟨4, by decide⟩,
          ⟨2 * witnessChain4.edgeFinset.card, by have := witnessChain4_edges_le; omega⟩,
          ⟨100, by decide⟩, ⟨200, by decide⟩)
        (EMConfig.emptyRam
          (putSlice 2 50 (edgeArray 4096 witnessChain4)
            (putSlice 2 0 (ptrArray 4096 witnessChain4) (emptyDisk 4096))))
        cert cfg' io ∧ cert.IsValidNoCert witnessChain4) := by
  constructor
  · have htp : IsTriviallyPerfect witnessTh5 := isTriviallyPerfect_of_isUCO witnessTh5_isUCO_rev
    obtain ⟨hnmW, hworkW, hdp, hde, hdc, hwf, hrep⟩ := witnessTh5_cert_setup
    obtain ⟨cert, _, cfg', io, hrun, _, _, hspec, _⟩ :=
      lem_triviallyperfect (W := 4096) (M := 16) (B := 2) (by decide) (by decide) witnessTh5
        hnmW (ptrBase := ⟨0, by decide⟩) (edgeBase := ⟨50, by decide⟩)
        (certBase := ⟨100, by decide⟩) (workBase := ⟨200, by decide⟩)
        hworkW hdp hde hdc hwf hrep
    cases cert with
    | yes => exact ⟨cfg', io, hrun, hspec.1⟩
    | noP4 _ _ _ _ => exact absurd htp hspec.2
    | noC4 _ _ _ _ => exact absurd htp hspec.2
  · obtain ⟨hnmW, hworkW, hdp, hde, hdc, hwf, hrep⟩ := witnessChain4_cert_setup
    obtain ⟨cert, _, cfg', io, hrun, _, _, hspec, _⟩ :=
      lem_triviallyperfect (W := 4096) (M := 16) (B := 2) (by decide) (by decide) witnessChain4
        hnmW (ptrBase := ⟨0, by decide⟩) (edgeBase := ⟨50, by decide⟩)
        (certBase := ⟨100, by decide⟩) (workBase := ⟨200, by decide⟩)
        hworkW hdp hde hdc hwf hrep
    cases cert with
    | yes => exact absurd hspec.1 witnessChain4_not_triviallyPerfect
    | noP4 _ _ _ _ => exact ⟨_, cfg', io, hrun, hspec.1⟩
    | noC4 _ _ _ _ => exact ⟨_, cfg', io, hrun, hspec.1⟩

/-- Joint non-vacuity witness for **Lemma 4 (`lem_cycle`)** — YES branch on `(cycleGraph 4, P_4)`
and NO branch on `(cycleGraph 5, P_5)`. -/
theorem witness_lem_cycle :
    (∃ (cfg' : EMConfig 4096 (16 / 2)) (io : ℕ),
      let d := putSlice 2 150 (edgeArray 4096 (witnessPathGraph 4))
        (putSlice 2 100 (ptrArray 4096 (witnessPathGraph 4))
          (putSlice 2 50 (edgeArray 4096 (SimpleGraph.cycleGraph 4))
            (putSlice 2 0 (ptrArray 4096 (SimpleGraph.cycleGraph 4)) (emptyDisk 4096))))
      (emCertifyBipartite (W := 4096) (M := 16) (B := 2) (by decide)).Run
        ((⟨4, by decide⟩,
          ⟨(SimpleGraph.cycleGraph 4).edgeFinset.card, by have := cycleGraph4_edges_le; omega⟩,
          ⟨(witnessPathGraph 4).edgeFinset.card, by
            have := card_edgeFinset_le_of_le witnessPathGraph_spanning_cycleGraph4.1
            have := cycleGraph4_edges_le; omega⟩),
          (⟨0, by decide⟩, ⟨50, by decide⟩, ⟨100, by decide⟩, ⟨150, by decide⟩),
          (⟨200, by decide⟩, ⟨300, by decide⟩))
        (EMConfig.emptyRam d) BipartiteCert.yes cfg' io ∧
        (SimpleGraph.cycleGraph 4).IsBipartite) ∧
    (∃ (lenF : Fin 4096) (cfg' : EMConfig 4096 (16 / 2)) (io : ℕ),
      let d := putSlice 2 150 (edgeArray 4096 (witnessPathGraph 5))
        (putSlice 2 100 (ptrArray 4096 (witnessPathGraph 5))
          (putSlice 2 50 (edgeArray 4096 (SimpleGraph.cycleGraph 5))
            (putSlice 2 0 (ptrArray 4096 (SimpleGraph.cycleGraph 5)) (emptyDisk 4096))))
      (emCertifyBipartite (W := 4096) (M := 16) (B := 2) (by decide)).Run
        ((⟨5, by decide⟩,
          ⟨(SimpleGraph.cycleGraph 5).edgeFinset.card, by have := cycleGraph5_edges_le; omega⟩,
          ⟨(witnessPathGraph 5).edgeFinset.card, by
            have := card_edgeFinset_le_of_le witnessPathGraph_spanning_cycleGraph5.1
            have := cycleGraph5_edges_le; omega⟩),
          (⟨0, by decide⟩, ⟨50, by decide⟩, ⟨100, by decide⟩, ⟨150, by decide⟩),
          (⟨200, by decide⟩, ⟨300, by decide⟩))
        (EMConfig.emptyRam d) (BipartiteCert.no lenF) cfg' io ∧
        ∃ cyc : List (Fin 5),
          IsSimpleOddCycle (SimpleGraph.cycleGraph 5) cyc ∧ lenF.val = cyc.length) := by
  constructor
  · have hSF := witnessPathGraph_spanning_cycleGraph4
    have hmG := cycleGraph4_edges_le
    have hmT := card_edgeFinset_le_of_le hSF.1
    have hnbQ : numBlocks 2 (4 + 1 + 2 * (SimpleGraph.cycleGraph 4).edgeFinset.card) ≤ 20 :=
      (numBlocks_mono (by omega :
        4 + 1 + 2 * (SimpleGraph.cycleGraph 4).edgeFinset.card ≤ 17)).trans (by decide)
    have hnbP : numBlocks 2 (4 + 1) ≤ 20 := by decide
    have hnbEG : numBlocks 2 (2 * (SimpleGraph.cycleGraph 4).edgeFinset.card) ≤ 20 :=
      (numBlocks_mono (by omega :
        2 * (SimpleGraph.cycleGraph 4).edgeFinset.card ≤ 12)).trans (by decide)
    have hnbET : numBlocks 2 (2 * (witnessPathGraph 4).edgeFinset.card) ≤ 20 :=
      (numBlocks_mono (by omega :
        2 * (witnessPathGraph 4).edgeFinset.card ≤ 12)).trans (by decide)
    let d := putSlice 2 150 (edgeArray 4096 (witnessPathGraph 4))
      (putSlice 2 100 (ptrArray 4096 (witnessPathGraph 4))
        (putSlice 2 50 (edgeArray 4096 (SimpleGraph.cycleGraph 4))
          (putSlice 2 0 (ptrArray 4096 (SimpleGraph.cycleGraph 4)) (emptyDisk 4096))))
    have hrepG0 := adjRowRep_putGraph (W := 4096) (B := 2) (SimpleGraph.cycleGraph 4) 0 50
      (Or.inl (by omega)) (emptyDisk 4096)
    have hrepG : AdjRowRep 4096 2 (SimpleGraph.cycleGraph 4) d 0 50 :=
      ⟨diskSlice_putSlice_other (by rw [ptrArray_length, edgeArray_length]; left; omega)
          (diskSlice_putSlice_other (by rw [ptrArray_length, ptrArray_length]; left; omega)
            hrepG0.1),
       diskSlice_putSlice_other (by rw [edgeArray_length, edgeArray_length]; left; omega)
          (diskSlice_putSlice_other (by rw [edgeArray_length, ptrArray_length]; left; omega)
            hrepG0.2)⟩
    have hrepT : AdjRowRep 4096 2 (witnessPathGraph 4) d 100 150 :=
      adjRowRep_putGraph (W := 4096) (B := 2) (witnessPathGraph 4) 100 150 (Or.inl (by omega)) _
    have hbip4 : (SimpleGraph.cycleGraph 4).IsBipartite :=
      ⟨SimpleGraph.Coloring.mk (fun v => ⟨v.val % 2, Nat.mod_lt _ (by decide)⟩) (by decide)⟩
    have hwf : (EMConfig.emptyRam (F := 16 / 2) d).WellFormed 2 :=
      EMConfig.wellFormed_emptyRam
        (putSlice_wf 150 _ (putSlice_wf 100 _ (putSlice_wf 50 _ (putSlice_wf 0 _
          (emptyDisk_wf 4096 2)))))
    obtain ⟨cert, cfg', io, hrun, _, hspec, _⟩ :=
      lem_cycle (W := 4096) (M := 16) (B := 2) (by decide) (by decide) (by decide)
        (SimpleGraph.cycleGraph 4) (witnessPathGraph 4) hSF (by omega) (by omega)
        (ptrG := ⟨0, by decide⟩) (edgeG := ⟨50, by decide⟩)
        (ptrT := ⟨100, by decide⟩) (edgeT := ⟨150, by decide⟩)
        (certBase := ⟨200, by decide⟩) (scrBase := ⟨300, by decide⟩)
        (by dsimp only; omega) (Or.inr (by dsimp only; omega)) (Or.inr (by dsimp only; omega))
        (Or.inr (by dsimp only; omega)) (Or.inr (by dsimp only; omega))
        (Or.inl (by dsimp only; omega)) hwf hrepG hrepT
    cases cert with
    | yes => exact ⟨cfg', io, hrun, hspec.1⟩
    | no _ => exact absurd hbip4 hspec.1
  · have hSF := witnessPathGraph_spanning_cycleGraph5
    have hmG := cycleGraph5_edges_le
    have hmT := card_edgeFinset_le_of_le hSF.1
    have hnbQ : numBlocks 2 (5 + 1 + 2 * (SimpleGraph.cycleGraph 5).edgeFinset.card) ≤ 20 :=
      (numBlocks_mono (by omega :
        5 + 1 + 2 * (SimpleGraph.cycleGraph 5).edgeFinset.card ≤ 26)).trans (by decide)
    have hnbP : numBlocks 2 (5 + 1) ≤ 20 := by decide
    have hnbEG : numBlocks 2 (2 * (SimpleGraph.cycleGraph 5).edgeFinset.card) ≤ 20 :=
      (numBlocks_mono (by omega :
        2 * (SimpleGraph.cycleGraph 5).edgeFinset.card ≤ 20)).trans (by decide)
    have hnbET : numBlocks 2 (2 * (witnessPathGraph 5).edgeFinset.card) ≤ 20 :=
      (numBlocks_mono (by omega :
        2 * (witnessPathGraph 5).edgeFinset.card ≤ 20)).trans (by decide)
    let d := putSlice 2 150 (edgeArray 4096 (witnessPathGraph 5))
      (putSlice 2 100 (ptrArray 4096 (witnessPathGraph 5))
        (putSlice 2 50 (edgeArray 4096 (SimpleGraph.cycleGraph 5))
          (putSlice 2 0 (ptrArray 4096 (SimpleGraph.cycleGraph 5)) (emptyDisk 4096))))
    have hrepG0 := adjRowRep_putGraph (W := 4096) (B := 2) (SimpleGraph.cycleGraph 5) 0 50
      (Or.inl (by omega)) (emptyDisk 4096)
    have hrepG : AdjRowRep 4096 2 (SimpleGraph.cycleGraph 5) d 0 50 :=
      ⟨diskSlice_putSlice_other (by rw [ptrArray_length, edgeArray_length]; left; omega)
          (diskSlice_putSlice_other (by rw [ptrArray_length, ptrArray_length]; left; omega)
            hrepG0.1),
       diskSlice_putSlice_other (by rw [edgeArray_length, edgeArray_length]; left; omega)
          (diskSlice_putSlice_other (by rw [edgeArray_length, ptrArray_length]; left; omega)
            hrepG0.2)⟩
    have hrepT : AdjRowRep 4096 2 (witnessPathGraph 5) d 100 150 :=
      adjRowRep_putGraph (W := 4096) (B := 2) (witnessPathGraph 5) 100 150 (Or.inl (by omega)) _
    have hwf : (EMConfig.emptyRam (F := 16 / 2) d).WellFormed 2 :=
      EMConfig.wellFormed_emptyRam
        (putSlice_wf 150 _ (putSlice_wf 100 _ (putSlice_wf 50 _ (putSlice_wf 0 _
          (emptyDisk_wf 4096 2)))))
    obtain ⟨cert, cfg', io, hrun, _, hspec, _⟩ :=
      lem_cycle (W := 4096) (M := 16) (B := 2) (by decide) (by decide) (by decide)
        (SimpleGraph.cycleGraph 5) (witnessPathGraph 5) hSF (by omega) (by omega)
        (ptrG := ⟨0, by decide⟩) (edgeG := ⟨50, by decide⟩)
        (ptrT := ⟨100, by decide⟩) (edgeT := ⟨150, by decide⟩)
        (certBase := ⟨200, by decide⟩) (scrBase := ⟨300, by decide⟩)
        (by dsimp only; omega) (Or.inr (by dsimp only; omega)) (Or.inr (by dsimp only; omega))
        (Or.inr (by dsimp only; omega)) (Or.inr (by dsimp only; omega))
        (Or.inl (by dsimp only; omega)) hwf hrepG hrepT
    cases cert with
    | yes => exact absurd hspec.1 cycleGraph5_not_bipartite
    | no lenF =>
        obtain ⟨_, cyc, hodd, hlen, _⟩ := hspec
        exact ⟨lenF, cfg', io, hrun, cyc, hodd, hlen⟩

/-- Joint non-vacuity witness for **Corollary 1 (`cor_cycle2`)** on `cycleGraph 5`. -/
theorem witness_cor_cycle2 :
    ∃ (cert : ChainCert 4096) (cfg' : EMConfig 4096 (16 / 2)) (io : ℕ),
      (emCertifyChain (W := 4096) (M := 16) (B := 2) (by decide)).Run
        (⟨0, by decide⟩, ⟨50, by decide⟩, ⟨5, by decide⟩,
          ⟨2 * (SimpleGraph.cycleGraph 5).edgeFinset.card, by
            have := cycleGraph5_edges_le; omega⟩,
          ⟨100, by decide⟩, ⟨200, by decide⟩)
        (EMConfig.emptyRam
          (putSlice 2 50 (edgeArray 4096 (SimpleGraph.cycleGraph 5))
            (putSlice 2 0 (ptrArray 4096 (SimpleGraph.cycleGraph 5)) (emptyDisk 4096))))
        cert cfg' io ∧ cert.IsValidNoCert (SimpleGraph.cycleGraph 5) := by
  have hm := cycleGraph5_edges_le
  have hnbS : numBlocks 2 (4 * 5 + 4 * (SimpleGraph.cycleGraph 5).edgeFinset.card + 1) ≤ 100 :=
    (numBlocks_mono (by omega :
      4 * 5 + 4 * (SimpleGraph.cycleGraph 5).edgeFinset.card + 1 ≤ 61)).trans (by decide)
  have hnbP : numBlocks 2 (5 + 1) ≤ 50 := by decide
  have hnbE : numBlocks 2 (2 * (SimpleGraph.cycleGraph 5).edgeFinset.card) ≤ 50 :=
    (numBlocks_mono (by omega :
      2 * (SimpleGraph.cycleGraph 5).edgeFinset.card ≤ 20)).trans (by decide)
  have hnbC : numBlocks 2 5 ≤ 50 := by decide
  let d := putSlice 2 50 (edgeArray 4096 (SimpleGraph.cycleGraph 5))
    (putSlice 2 0 (ptrArray 4096 (SimpleGraph.cycleGraph 5)) (emptyDisk 4096))
  have hwf : (EMConfig.emptyRam (F := 16 / 2) d).WellFormed 2 :=
    EMConfig.wellFormed_emptyRam (putSlice_wf 50 _ (putSlice_wf 0 _ (emptyDisk_wf 4096 2)))
  obtain ⟨cert, cfg', io, hrun, _, hval⟩ :=
    cor_cycle2 (W := 4096) (M := 16) (B := 2) (by decide) (by decide)
      (SimpleGraph.cycleGraph 5) (Or.inr (Or.inl ⟨SimpleGraph.Iso.refl.toEmbedding⟩))
      (by omega) (ptrBase := ⟨0, by decide⟩) (edgeBase := ⟨50, by decide⟩)
      (certBase := ⟨100, by decide⟩) (workBase := ⟨200, by decide⟩)
      (by dsimp only; omega) (Or.inr (by dsimp only; omega))
      (Or.inr (by dsimp only; omega)) (Or.inr (by dsimp only; omega))
      hwf (adjRowRep_putGraph (W := 4096) (B := 2) (SimpleGraph.cycleGraph 5) 0 50
        (Or.inl (by omega)) (emptyDisk 4096))
  exact ⟨cert, cfg', io, hrun, hval⟩

/-- Joint non-vacuity witness for **Lemma 5 (`lem_chain`)** — YES branch on `witnessChain4` and
NO branch on `cycleGraph 5`. -/
theorem witness_lem_chain :
    (∃ (s : Fin 4096) (cfg' : EMConfig 4096 (16 / 2)) (io : ℕ),
      (emCertifyChain (W := 4096) (M := 16) (B := 2) (by decide)).Run
        (⟨0, by decide⟩, ⟨50, by decide⟩, ⟨4, by decide⟩,
          ⟨2 * witnessChain4.edgeFinset.card, by have := witnessChain4_edges_le; omega⟩,
          ⟨100, by decide⟩, ⟨200, by decide⟩)
        (EMConfig.emptyRam
          (putSlice 2 50 (edgeArray 4096 witnessChain4)
            (putSlice 2 0 (ptrArray 4096 witnessChain4) (emptyDisk 4096))))
        (ChainCert.yes s) cfg' io ∧ IsBipartiteChainGraph witnessChain4) ∧
    (∃ (cert : ChainCert 4096) (cfg' : EMConfig 4096 (16 / 2)) (io : ℕ),
      (emCertifyChain (W := 4096) (M := 16) (B := 2) (by decide)).Run
        (⟨0, by decide⟩, ⟨50, by decide⟩, ⟨5, by decide⟩,
          ⟨2 * (SimpleGraph.cycleGraph 5).edgeFinset.card, by
            have := cycleGraph5_edges_le; omega⟩,
          ⟨100, by decide⟩, ⟨200, by decide⟩)
        (EMConfig.emptyRam
          (putSlice 2 50 (edgeArray 4096 (SimpleGraph.cycleGraph 5))
            (putSlice 2 0 (ptrArray 4096 (SimpleGraph.cycleGraph 5)) (emptyDisk 4096))))
        cert cfg' io ∧ cert.IsValidNoCert (SimpleGraph.cycleGraph 5)) := by
  refine ⟨?_, witness_cor_cycle2⟩
  have hch : IsBipartiteChainGraph witnessChain4 := by
    refine ⟨⟨SimpleGraph.Coloring.mk (fun v => if v.val < 2 then 0 else 1) (by decide)⟩,
      ⟨fun f => ?_⟩⟩
    have h0 := f.map_rel_iff' (a := Sum.inl 0) (b := Sum.inl 1)
    have h1 := f.map_rel_iff' (a := Sum.inr 0) (b := Sum.inr 1)
    have h01 := f.map_rel_iff' (a := Sum.inl 0) (b := Sum.inr 0)
    have h02 := f.map_rel_iff' (a := Sum.inl 0) (b := Sum.inr 1)
    have h11 := f.map_rel_iff' (a := Sum.inl 1) (b := Sum.inr 0)
    have h12 := f.map_rel_iff' (a := Sum.inl 1) (b := Sum.inr 1)
    generalize f (Sum.inl 0) = a at *; generalize f (Sum.inl 1) = b at *
    generalize f (Sum.inr 0) = c at *; generalize f (Sum.inr 1) = d at *
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp_all [SimpleGraph.twoK2Graph_adj_inl, SimpleGraph.twoK2Graph_adj_inr,
        SimpleGraph.not_twoK2Graph_adj_inl_inr, witnessChain4]
  obtain ⟨hnmW, hworkW, hdp, hde, hdc, hwf, hrep⟩ := witnessChain4_cert_setup
  obtain ⟨cert, _, cfg', io, hrun, _, hspec, _⟩ :=
    lem_chain (W := 4096) (M := 16) (B := 2) (by decide) (by decide) witnessChain4 hnmW
      (ptrBase := ⟨0, by decide⟩) (edgeBase := ⟨50, by decide⟩)
      (certBase := ⟨100, by decide⟩) (workBase := ⟨200, by decide⟩)
      hworkW hdp hde hdc hwf hrep
  cases cert with
  | yes s => exact ⟨s, cfg', io, hrun, hspec.1⟩
  | no2K2 _ _ _ _ => exact absurd hch hspec.2
  | noC3 _ _ _ => exact absurd hch hspec.2
  | noC5 _ _ _ _ _ => exact absurd hch hspec.2

private theorem witnessTh5_auth_setup (cert : List (EMElem 4096)) (hlen : cert.length ≤ 5) :
    let d := putSlice 2 100 cert
      (putSlice 2 50 (edgeArray 4096 witnessTh5)
        (putSlice 2 0 (ptrArray 4096 witnessTh5) (emptyDisk 4096)))
    let Q := numBlocks 2 (5 + 1 + 2 * witnessTh5.edgeFinset.card)
    5 + 1 + 2 * witnessTh5.edgeFinset.card < 4096 ∧
    4 * witnessTh5.edgeFinset.card < 4096 ∧
    200 + 16 * Q < 4096 ∧
    (200 + 16 * Q ≤ 0 ∨ 0 + numBlocks 2 (5 + 1) ≤ 200) ∧
    (200 + 16 * Q ≤ 50 ∨ 50 + numBlocks 2 (2 * witnessTh5.edgeFinset.card) ≤ 200) ∧
    (100 + numBlocks 2 5 ≤ 200 ∨ 200 + 16 * Q ≤ 100) ∧
    (EMConfig.emptyRam (F := 16 / 2) d).WellFormed 2 ∧
    AdjRowRep 4096 2 witnessTh5 d 0 50 := by
  have hm := witnessTh5_edges_le
  have hnbQ : numBlocks 2 (5 + 1 + 2 * witnessTh5.edgeFinset.card) ≤ 20 :=
    (numBlocks_mono (by omega : 5 + 1 + 2 * witnessTh5.edgeFinset.card ≤ 26)).trans (by decide)
  have hnbP : numBlocks 2 (5 + 1) ≤ 50 := by decide
  have hnbE : numBlocks 2 (2 * witnessTh5.edgeFinset.card) ≤ 50 :=
    (numBlocks_mono (by omega : 2 * witnessTh5.edgeFinset.card ≤ 20)).trans (by decide)
  have hnbC : numBlocks 2 5 ≤ 50 := by decide
  have hnbCert : numBlocks 2 cert.length ≤ 50 :=
    (numBlocks_mono hlen).trans hnbC
  have hbase := adjRowRep_putGraph (W := 4096) (B := 2) witnessTh5 0 50
    (Or.inl (by omega)) (emptyDisk 4096)
  exact ⟨by omega, by omega, by omega, Or.inr (by omega), Or.inr (by omega), Or.inl (by omega),
    EMConfig.wellFormed_emptyRam
      (putSlice_wf 100 _ (putSlice_wf 50 _ (putSlice_wf 0 _ (emptyDisk_wf 4096 2)))),
    ⟨diskSlice_putSlice_other (by rw [ptrArray_length]; omega) hbase.1,
     diskSlice_putSlice_other (by rw [edgeArray_length]; omega) hbase.2⟩⟩

/-- Joint non-vacuity witness for **Appendix `prop_auth_split`** on `witnessTh5`. -/
theorem witness_prop_auth_split :
    ∃ (cfg' : EMConfig 4096 (16 / 2)) (io : ℕ),
      let isK : Fin 5 → Bool := fun v => decide (2 ≤ v.val)
      let cert := (List.finRange 5).map fun r => mkElem 4096 r.val (if isK r then 1 else 0) 0 0
      let d := putSlice 2 100 cert
        (putSlice 2 50 (edgeArray 4096 witnessTh5)
          (putSlice 2 0 (ptrArray 4096 witnessTh5) (emptyDisk 4096)))
      (emAuthSplit (W := 4096) (M := 16) (B := 2) (by decide)).Run
        (⟨5, by decide⟩, ⟨2 * witnessTh5.edgeFinset.card, by have := witnessTh5_edges_le; omega⟩,
          ⟨0, by decide⟩, ⟨50, by decide⟩, ⟨100, by decide⟩, ⟨200, by decide⟩)
        (EMConfig.emptyRam d) true cfg' io ∧ witnessTh5.IsSplit := by
  let isK : Fin 5 → Bool := fun v => decide (2 ≤ v.val)
  let cert := (List.finRange 5).map fun r => mkElem 4096 r.val (if isK r then 1 else 0) 0 0
  obtain ⟨hnmW, _, hscrW, hdp, hde, hdc, hwf, hrep⟩ := witnessTh5_auth_setup cert (by simp [cert])
  obtain ⟨ans, cfg', io, hrun, _, hiff, hsp, _⟩ :=
    prop_auth_split (W := 4096) (M := 16) (B := 2) (by decide) (by decide) (by decide)
      witnessTh5 (Equiv.refl (Fin 5)) isK hnmW
      (ptrG := ⟨0, by decide⟩) (edgeG := ⟨50, by decide⟩)
      (certBase := ⟨100, by decide⟩) (scrBase := ⟨200, by decide⟩)
      hscrW hdp hde hdc hwf hrep (diskSlice_putSlice_self 2 100 cert _)
  have hans : ans = true := hiff.mpr (by
    convert witnessTh5_isSplitPartition using 1 <;> (ext v; simp [isK]))
  subst hans
  exact ⟨cfg', io, hrun, hsp rfl⟩

/-- Joint non-vacuity witness for **Appendix `prop_auth_threshold`** on `witnessTh5` with `k = 2`
and `useF1 = true` (`nnoCertArray` format). -/
theorem witness_prop_auth_threshold :
    ∃ (cfg' : EMConfig 4096 (16 / 2)) (io : ℕ),
      let β : Fin 2 ↪ Fin 5 :=
        ⟨fun r => ⟨r.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      let cert := (List.finRange 2).map fun r => mkElem 4096 0 (β r).val 0 0
      let d := putSlice 2 100 cert
        (putSlice 2 50 (edgeArray 4096 witnessTh5)
          (putSlice 2 0 (ptrArray 4096 witnessTh5) (emptyDisk 4096)))
      (emAuthThreshold (W := 4096) (M := 16) (B := 2) (by decide) true).Run
        ((⟨5, by decide⟩, ⟨2 * witnessTh5.edgeFinset.card, by have := witnessTh5_edges_le; omega⟩,
          ⟨0, by decide⟩, ⟨50, by decide⟩, ⟨100, by decide⟩, ⟨200, by decide⟩), ⟨2, by decide⟩)
        (EMConfig.emptyRam d) true cfg' io ∧ witnessTh5.IsThresholdGraph := by
  let β : Fin 2 ↪ Fin 5 :=
    ⟨fun r => ⟨r.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let cert := (List.finRange 2).map fun r => mkElem 4096 0 (β r).val 0 0
  obtain ⟨hnmW, h4mW, hscrW, hdp, hde, hdc, hwf, hrep⟩ :=
    witnessTh5_auth_setup cert (by simp [cert])
  obtain ⟨ans, cfg', io, hrun, _, hiff, hth, _⟩ :=
    prop_auth_threshold (W := 4096) (M := 16) (B := 2) (by decide) (by decide) true (by decide)
      witnessTh5 β (fun _ => 0) (fun r => (β r).val) (fun _ => 0) (fun _ => 0) (fun _ => rfl)
      hnmW h4mW (by decide)
      (ptrG := ⟨0, by decide⟩) (edgeG := ⟨50, by decide⟩)
      (certBase := ⟨100, by decide⟩) (scrBase := ⟨200, by decide⟩)
      hscrW hdp hde hdc hwf hrep (diskSlice_putSlice_self 2 100 cert _)
  have hrange : Set.range β = {v : Fin 5 | ¬ (2 ≤ v.val)} := by
    ext v; simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨r, rfl⟩; exact Nat.not_le.mpr r.isLt
    · intro hv; exact ⟨⟨v.val, by omega⟩, Fin.ext rfl⟩
  have hcompl : (Set.range β)ᶜ = {v : Fin 5 | 2 ≤ v.val} := by
    rw [hrange]; ext v; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]
  have hans : ans = true := hiff.mpr ⟨by rw [hcompl, hrange]; exact witnessTh5_isSplitPartition, by
    intro i j hij x hx
    refine ⟨?_, hx.2⟩
    have hxG : witnessTh5.Adj (β i) x := by
      simpa only [SimpleGraph.mem_neighborSet, Equiv.ofInjective_apply] using hx.1
    change witnessTh5.Adj ((Equiv.ofInjective β β.injective) j).1 x
    rw [Equiv.ofInjective_apply]
    fin_cases i <;> fin_cases j <;> fin_cases x <;>
      first | exact absurd hij (by decide) | exact absurd hxG (by decide) | decide⟩
  subst hans
  exact ⟨cfg', io, hrun, hth rfl⟩

/-- Joint non-vacuity witness for **Appendix `prop_auth_triviallyperfect`** on `witnessTh5`. -/
theorem witness_prop_auth_triviallyperfect :
    ∃ (cfg' : EMConfig 4096 (16 / 2)) (io : ℕ),
      let cert := ucoCertArray 4096 5 (Fin.revPerm (n := 5))
      let d := putSlice 2 100 cert
        (putSlice 2 50 (edgeArray 4096 witnessTh5)
          (putSlice 2 0 (ptrArray 4096 witnessTh5) (emptyDisk 4096)))
      (emAuthTriviallyPerfect (W := 4096) (M := 16) (B := 2) (by decide)).Run
        (⟨5, by decide⟩, ⟨2 * witnessTh5.edgeFinset.card, by have := witnessTh5_edges_le; omega⟩,
          ⟨0, by decide⟩, ⟨50, by decide⟩, ⟨100, by decide⟩, ⟨200, by decide⟩)
        (EMConfig.emptyRam d) true cfg' io ∧ IsTriviallyPerfect witnessTh5 := by
  let cert := ucoCertArray 4096 5 (Fin.revPerm (n := 5))
  obtain ⟨hnmW, _, hscrW, hdp, hde, hdc, hwf, hrep⟩ :=
    witnessTh5_auth_setup cert (by simp [cert, ucoCertArray_length])
  obtain ⟨ans, cfg', io, hrun, _, hiff, htp, _⟩ :=
    prop_auth_triviallyperfect (W := 4096) (M := 16) (B := 2) (by decide) (by decide)
      witnessTh5 (Fin.revPerm (n := 5)) (fun _ => 0) (fun _ => 0) (fun _ => 0) hnmW
      (ptrG := ⟨0, by decide⟩) (edgeG := ⟨50, by decide⟩)
      (certBase := ⟨100, by decide⟩) (scrBase := ⟨200, by decide⟩)
      hscrW hdp hde hdc hwf hrep (diskSlice_putSlice_self 2 100 cert _)
  have hans : ans = true := hiff.mpr witnessTh5_isUCO_rev
  subst hans
  exact ⟨cfg', io, hrun, htp rfl⟩

private theorem witnessChain4_nno_W (a b : Fin 2) (y : Fin 4) (hab : a ≤ b)
    (h : witnessChain4.Adj ⟨a.val, by omega⟩ y) :
    witnessChain4.Adj ⟨b.val, by omega⟩ y := by
  revert a b y hab h; decide

private theorem witnessChain4_nno_U (a b : Fin 2) (y : Fin 4) (hab : a ≤ b)
    (h : witnessChain4.Adj ⟨2 + a.val, by omega⟩ y) :
    witnessChain4.Adj ⟨2 + b.val, by omega⟩ y := by
  revert a b y hab h; decide

/-- Joint non-vacuity witness for **Appendix `prop_auth_chain`** on `witnessChain4`. -/
theorem witness_prop_auth_chain :
    ∃ (cfg' : EMConfig 4096 (16 / 2)) (io : ℕ),
      let cert := chainCertArray 4096 4 (Equiv.refl (Fin 4)) 2
      let d := putSlice 2 100 cert
        (putSlice 2 50 (edgeArray 4096 witnessChain4)
          (putSlice 2 0 (ptrArray 4096 witnessChain4) (emptyDisk 4096)))
      (emAuthChain (W := 4096) (M := 16) (B := 2) (by decide)).Run
        ((⟨4, by decide⟩, ⟨2 * witnessChain4.edgeFinset.card, by
            have := witnessChain4_edges_le; omega⟩,
          ⟨0, by decide⟩, ⟨50, by decide⟩, ⟨100, by decide⟩, ⟨200, by decide⟩), ⟨2, by decide⟩)
        (EMConfig.emptyRam d) true cfg' io ∧ IsBipartiteChainGraph witnessChain4 := by
  have hm := witnessChain4_edges_le
  have hnbQ : numBlocks 2 (4 + 1 + 2 * witnessChain4.edgeFinset.card) ≤ 20 :=
    (numBlocks_mono (by omega : 4 + 1 + 2 * witnessChain4.edgeFinset.card ≤ 17)).trans (by decide)
  have hnbP : numBlocks 2 (4 + 1) ≤ 50 := by decide
  have hnb5 : numBlocks 2 5 ≤ 50 := by decide
  have hnbE : numBlocks 2 (2 * witnessChain4.edgeFinset.card) ≤ 50 :=
    (numBlocks_mono (by omega : 2 * witnessChain4.edgeFinset.card ≤ 12)).trans (by decide)
  have hnbC : numBlocks 2 4 ≤ 50 := by decide
  let cert := chainCertArray 4096 4 (Equiv.refl (Fin 4)) 2
  let d := putSlice 2 100 cert (putSlice 2 50 (edgeArray 4096 witnessChain4)
    (putSlice 2 0 (ptrArray 4096 witnessChain4) (emptyDisk 4096)))
  have hbase := adjRowRep_putGraph (W := 4096) (B := 2) witnessChain4 0 50
    (Or.inl (by omega)) (emptyDisk 4096)
  have hrep : AdjRowRep 4096 2 witnessChain4 d 0 50 :=
    ⟨diskSlice_putSlice_other
        (by rw [ptrArray_length]; simp [cert, chainCertArray_length]; omega) hbase.1,
     diskSlice_putSlice_other
        (by rw [edgeArray_length]; simp [cert, chainCertArray_length]; omega) hbase.2⟩
  have hwf : (EMConfig.emptyRam (F := 16 / 2) d).WellFormed 2 :=
    EMConfig.wellFormed_emptyRam
      (putSlice_wf 100 _ (putSlice_wf 50 _ (putSlice_wf 0 _ (emptyDisk_wf 4096 2))))
  obtain ⟨ans, cfg', io, hrun, _, hiff, hch, _⟩ :=
    prop_auth_chain (W := 4096) (M := 16) (B := 2) (by decide) (by decide) (s := 2) (by decide)
      witnessChain4 (Equiv.refl (Fin 4)) (fun r => if 2 ≤ r.val then 1 else 0)
      (fun _ => 0) (fun _ => 0) (by omega) (by omega)
      (ptrG := ⟨0, by decide⟩) (edgeG := ⟨50, by decide⟩)
      (certBase := ⟨100, by decide⟩) (scrBase := ⟨200, by decide⟩)
      (by dsimp only; omega) (Or.inr (by dsimp only; omega))
      (Or.inr (by dsimp only; omega)) (Or.inl (by dsimp only; omega))
      hwf hrep (by
        have hcert_eq : cert = (List.finRange 4).map fun r =>
            mkElem 4096 ((Equiv.refl (Fin 4)) r).val (if 2 ≤ r.val then 1 else 0) 0 0 := by
          dsimp only [cert]; rw [chainCertArray_eq_map]
        rw [← hcert_eq]; exact diskSlice_putSlice_self 2 100 cert _)
  have hans : ans = true := hiff.mpr ⟨⟨Set.disjoint_left.mpr fun v h1 h2 => by
      simp only [Set.mem_ofPred_eq, Equiv.refl_symm, Equiv.refl_apply] at h1 h2; omega,
    fun {u v} huv => by
      fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | decide⟩,
    Set.eq_univ_iff_forall.mpr fun v => by simp; omega,
    fun i j hij x hx => ⟨witnessChain4_nno_W i j x hij hx.1, hx.2⟩,
    fun i j hij x hx => ⟨witnessChain4_nno_U i j x hij hx.1, hx.2⟩⟩
  subst hans
  exact ⟨cfg', io, hrun, hch rfl⟩

end Papers.arxiv_2210_13057
