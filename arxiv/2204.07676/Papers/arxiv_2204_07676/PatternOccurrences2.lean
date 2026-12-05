module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Fuchs, Hexuan Liu, Tsan-Cheng Yu,
   "Limit theorems for patterns in ranked tree‐child networks", arXiv:2204.07676 (v1),
   https://arxiv.org/abs/2204.07676, DOI: https://doi.org/10.1002/rsa.21177. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_07676.PatternOccurrences

/-!
# Occurrence Bridges for `tridentPattern`, `patternA1`, and `patternA2`

Provides reusable upper-gadget structural inversion lemmas on `ForwardHistory.toPhylogeneticNetwork`
and proves exact equality between `h.toPhylogeneticNetwork.fringeOccurrenceCount` and the
forward-history counts `tridentCount h`, `countA1 h`, and `countA2 h`.
-/

public section

namespace Papers.arxiv_2204_07676

open Finset PhylogeneticTree ForwardHistory

/-! ### 1. Linear-Time Injectivity and Upper-Gadget Inversion Helpers -/

section GadgetHelpers

theorem injective_of_internal_and_leaves {n k : ℕ} (h : ForwardHistory n)
    {P : FringePattern k} (φ : P.Vertex → ForwardVertex h)
    (hInt : ∀ u1 u2 : P.InternalVertex, (φ (.inl u1)).1 = (φ (.inl u2)).1 → u1 = u2)
    (hNonLeaf : ∀ u : P.InternalVertex, ∀ j : Fin n, (φ (.inl u)).1 ≠ .leaf j)
    (lin : Fin k → Lineage)
    (hlinExt : ∀ i, ∃ hi : isExt h (lin i) = true,
      φ (.inr i) = ⟨.leaf (extIndexOf h (lin i) hi), rfl⟩)
    (hlinInj : Function.Injective lin) :
    Function.Injective φ := by
  intro x y hxy
  rcases x with u1 | i <;> rcases y with u2 | j
  · exact congrArg Sum.inl (hInt u1 u2 (congrArg Subtype.val hxy))
  · obtain ⟨_, hj⟩ := hlinExt j
    exact absurd ((congrArg Subtype.val hxy).trans (congrArg Subtype.val hj)) (hNonLeaf u1 _)
  · obtain ⟨_, hi⟩ := hlinExt i
    exact absurd ((congrArg Subtype.val hxy).symm.trans (congrArg Subtype.val hi))
      (hNonLeaf u2 _)
  · obtain ⟨h1, hi⟩ := hlinExt i
    obtain ⟨h2, hj⟩ := hlinExt j
    have hEq : (⟨.leaf (extIndexOf h (lin i) h1), rfl⟩ : ForwardVertex h) =
        ⟨.leaf (extIndexOf h (lin j) h2), rfl⟩ := hi.symm.trans (hxy.trans hj)
    by_contra hne
    exact absurd hEq
      (leaf_extIndexOf_ne h h1 h2 (hlinInj.ne fun h_ij ↦ hne (congrArg Sum.inr h_ij)))

theorem events_retic_of_consumes_left_right {n : ℕ} {h : ForwardHistory n}
    {e : Fin (n - 1)} {he : h.isValidVertex (.reticMid e) = true} {p1 p2 : Lineage}
    (h1 : h.consumes p1 ⟨.reticLeft e, he⟩) (h2 : h.consumes p2 ⟨.reticRight e, he⟩) :
    h.events e = .retic p1 p2 := by
  rcases h1 with ⟨q2, hq2⟩
  rcases h2 with ⟨q1, hq1⟩
  rw [hq2] at hq1
  cases hq1
  exact hq2

theorem consumes_branch_lt {n : ℕ} {h : ForwardHistory n} {l : Lineage} {e : Fin (n - 1)}
    {he : h.isValidVertex (.branchNode e) = true} (hc : h.consumes l ⟨.branchNode e, he⟩) :
    l.1 < e.val := by
  apply h.event_parent_lt e
  have h' : h.events e = .branch l := hc
  rw [h']; exact List.mem_singleton.mpr rfl

theorem consumes_reticLeft_lt {n : ℕ} {h : ForwardHistory n} {l : Lineage} {e : Fin (n - 1)}
    {he : h.isValidVertex (.reticLeft e) = true} (hc : h.consumes l ⟨.reticLeft e, he⟩) :
    l.1 < e.val := by
  rcases hc with ⟨p2, hp2⟩
  apply h.event_parent_lt e
  rw [hp2]; exact List.mem_cons_self

theorem consumes_reticRight_lt {n : ℕ} {h : ForwardHistory n} {l : Lineage} {e : Fin (n - 1)}
    {he : h.isValidVertex (.reticRight e) = true} (hc : h.consumes l ⟨.reticRight e, he⟩) :
    l.1 < e.val := by
  rcases hc with ⟨p1, hp1⟩
  apply h.event_parent_lt e
  rw [hp1]; exact List.mem_cons_of_mem p1 List.mem_cons_self

theorem upper_branch_of_child_and_leaf {n : ℕ} (h : ForwardHistory n)
    {u v wL : ForwardVertex h} (hu : h.toPhylogeneticNetwork.IsTreeNode u)
    (hne : v ≠ wL)
    (hadjV : h.toPhylogeneticNetwork.digraph.Adj u v)
    (hadjL : h.toPhylogeneticNetwork.digraph.Adj u wL)
    (hnrV : ¬ h.toPhylogeneticNetwork.IsReticNode v)
    (hlL : h.toPhylogeneticNetwork.IsLeaf wL) :
    ∃ (e1 : Fin (n - 1)) (he1 : h.isValidVertex (.branchNode e1) = true) (s1 : LineageSlot),
      u = ⟨.branchNode e1, he1⟩ ∧ h.consumes (e1.val, s1) v ∧ (s1 = .b0 ∨ s1 = .b1) ∧
        restExt h e1 [s1] = true ∧
        ∃ hi : isExt h (e1.val, if s1 = .b0 then .b1 else .b0) = true,
          wL = ⟨.leaf (extIndexOf h (e1.val, if s1 = .b0 then .b1 else .b0) hi), rfl⟩ := by
  have hnrL : ¬ h.toPhylogeneticNetwork.IsReticNode wL := isLeaf_not_isReticNode h hlL
  obtain ⟨e1, he1, rfl⟩ :=
    branchNode_of_two_nonRetic_children h hu hne hadjV hadjL hnrV hnrL
  rcases branchNode_two_distinct_consumes h he1 hne hadjV hadjL with ⟨hcV, hcL⟩ | ⟨hcV, hcL⟩
  · obtain ⟨hi, hw⟩ := consumes_leaf_ext h hcL hlL
    have hre : restExt h e1 [.b0] = true := (restExt_branch_b0_iff he1).mpr hi
    exact ⟨e1, he1, .b0, rfl, hcV, Or.inl rfl, hre, hi, hw⟩
  · obtain ⟨hi, hw⟩ := consumes_leaf_ext h hcL hlL
    have hre : restExt h e1 [.b1] = true := (restExt_branch_b1_iff he1).mpr hi
    exact ⟨e1, he1, .b1, rfl, hcV, Or.inr rfl, hre, hi, hw⟩

theorem upper_retic_outer_of_child_and_leaves {n : ℕ} (h : ForwardHistory n)
    {uL1 uR1 uM1 v wO wM : ForwardVertex h}
    (hM1 : h.toPhylogeneticNetwork.IsReticNode uM1)
    (hL1 : h.toPhylogeneticNetwork.IsTreeNode uL1)
    (hR1 : h.toPhylogeneticNetwork.IsTreeNode uR1)
    (hne1 : uL1 ≠ uR1)
    (hadjLM : h.toPhylogeneticNetwork.digraph.Adj uL1 uM1)
    (hadjRM : h.toPhylogeneticNetwork.digraph.Adj uR1 uM1)
    (hadjLV : h.toPhylogeneticNetwork.digraph.Adj uL1 v)
    (hadjRO : h.toPhylogeneticNetwork.digraph.Adj uR1 wO)
    (hadjMM : h.toPhylogeneticNetwork.digraph.Adj uM1 wM)
    (hnrV : ¬ h.toPhylogeneticNetwork.IsReticNode v)
    (hlO : h.toPhylogeneticNetwork.IsLeaf wO)
    (hlM : h.toPhylogeneticNetwork.IsLeaf wM) :
    ∃ (e1 : Fin (n - 1)) (he1 : h.isValidVertex (.reticMid e1) = true),
      uM1 = ⟨.reticMid e1, he1⟩ ∧
      ((∃ (hiO : isExt h (e1.val, .o1) = true) (hiM : isExt h (e1.val, .mid) = true),
          uL1 = ⟨.reticLeft e1, he1⟩ ∧ uR1 = ⟨.reticRight e1, he1⟩ ∧
          h.consumes (e1.val, .o0) v ∧ restExt h e1 [.o0] = true ∧
          wO = ⟨.leaf (extIndexOf h (e1.val, .o1) hiO), rfl⟩ ∧
          wM = ⟨.leaf (extIndexOf h (e1.val, .mid) hiM), rfl⟩) ∨
       (∃ (hiO : isExt h (e1.val, .o0) = true) (hiM : isExt h (e1.val, .mid) = true),
          uL1 = ⟨.reticRight e1, he1⟩ ∧ uR1 = ⟨.reticLeft e1, he1⟩ ∧
          h.consumes (e1.val, .o1) v ∧ restExt h e1 [.o1] = true ∧
          wO = ⟨.leaf (extIndexOf h (e1.val, .o0) hiO), rfl⟩ ∧
          wM = ⟨.leaf (extIndexOf h (e1.val, .mid) hiM), rfl⟩)) := by
  obtain ⟨e1, he1, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ :=
    reticMid_parents_of_adj h hM1 hL1 hR1 hne1 hadjLM hadjRM
  · have hcV := adj_reticLeft_of_ne h he1 hadjLV (ne_reticMid_of_not_isReticNode h hnrV e1 he1)
    have hcO := adj_reticRight_of_ne h he1 hadjRO
      (ne_reticMid_of_not_isReticNode h (isLeaf_not_isReticNode h hlO) e1 he1)
    have hcM := adj_reticMid_consumes h he1 hadjMM
    obtain ⟨hiO, hwO⟩ := consumes_leaf_ext h hcO hlO
    obtain ⟨hiM, hwM⟩ := consumes_leaf_ext h hcM hlM
    have hre : restExt h e1 [.o0] = true := (restExt_retic_o0_iff he1).mpr ⟨hiM, hiO⟩
    exact ⟨e1, he1, rfl, Or.inl ⟨hiO, hiM, rfl, rfl, hcV, hre, hwO, hwM⟩⟩
  · have hcV := adj_reticRight_of_ne h he1 hadjLV (ne_reticMid_of_not_isReticNode h hnrV e1 he1)
    have hcO := adj_reticLeft_of_ne h he1 hadjRO
      (ne_reticMid_of_not_isReticNode h (isLeaf_not_isReticNode h hlO) e1 he1)
    have hcM := adj_reticMid_consumes h he1 hadjMM
    obtain ⟨hiO, hwO⟩ := consumes_leaf_ext h hcO hlO
    obtain ⟨hiM, hwM⟩ := consumes_leaf_ext h hcM hlM
    have hre : restExt h e1 [.o1] = true := (restExt_retic_o1_iff he1).mpr ⟨hiM, hiO⟩
    exact ⟨e1, he1, rfl, Or.inr ⟨hiO, hiM, rfl, rfl, hcV, hre, hwO, hwM⟩⟩

theorem upper_retic_mid_of_child_and_leaves {n : ℕ} (h : ForwardHistory n)
    {uL1 uR1 uM1 w0 w1 v : ForwardVertex h}
    (hM1 : h.toPhylogeneticNetwork.IsReticNode uM1)
    (hL1 : h.toPhylogeneticNetwork.IsTreeNode uL1)
    (hR1 : h.toPhylogeneticNetwork.IsTreeNode uR1)
    (hne1 : uL1 ≠ uR1)
    (hadjLM : h.toPhylogeneticNetwork.digraph.Adj uL1 uM1)
    (hadjRM : h.toPhylogeneticNetwork.digraph.Adj uR1 uM1)
    (hadjL0 : h.toPhylogeneticNetwork.digraph.Adj uL1 w0)
    (hadjR1 : h.toPhylogeneticNetwork.digraph.Adj uR1 w1)
    (hadjMV : h.toPhylogeneticNetwork.digraph.Adj uM1 v)
    (hl0 : h.toPhylogeneticNetwork.IsLeaf w0)
    (hl1 : h.toPhylogeneticNetwork.IsLeaf w1) :
    ∃ (e1 : Fin (n - 1)) (he1 : h.isValidVertex (.reticMid e1) = true)
      (hi0 : isExt h (e1.val, .o0) = true) (hi1 : isExt h (e1.val, .o1) = true),
      uM1 = ⟨.reticMid e1, he1⟩ ∧ h.consumes (e1.val, .mid) v ∧ restExt h e1 [.mid] = true ∧
      ((uL1 = ⟨.reticLeft e1, he1⟩ ∧ uR1 = ⟨.reticRight e1, he1⟩ ∧
          w0 = ⟨.leaf (extIndexOf h (e1.val, .o0) hi0), rfl⟩ ∧
          w1 = ⟨.leaf (extIndexOf h (e1.val, .o1) hi1), rfl⟩) ∨
       (uL1 = ⟨.reticRight e1, he1⟩ ∧ uR1 = ⟨.reticLeft e1, he1⟩ ∧
          w0 = ⟨.leaf (extIndexOf h (e1.val, .o1) hi1), rfl⟩ ∧
          w1 = ⟨.leaf (extIndexOf h (e1.val, .o0) hi0), rfl⟩)) := by
  obtain ⟨e1, he1, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ :=
    reticMid_parents_of_adj h hM1 hL1 hR1 hne1 hadjLM hadjRM
  · have hc0 := adj_reticLeft_of_ne h he1 hadjL0
      (ne_reticMid_of_not_isReticNode h (isLeaf_not_isReticNode h hl0) e1 he1)
    have hc1 := adj_reticRight_of_ne h he1 hadjR1
      (ne_reticMid_of_not_isReticNode h (isLeaf_not_isReticNode h hl1) e1 he1)
    have hcV := adj_reticMid_consumes h he1 hadjMV
    obtain ⟨hi0, hw0⟩ := consumes_leaf_ext h hc0 hl0
    obtain ⟨hi1, hw1⟩ := consumes_leaf_ext h hc1 hl1
    have hre : restExt h e1 [.mid] = true := (restExt_retic_mid_iff he1).mpr ⟨hi0, hi1⟩
    exact ⟨e1, he1, hi0, hi1, rfl, hcV, hre, Or.inl ⟨rfl, rfl, hw0, hw1⟩⟩
  · have hc0 := adj_reticRight_of_ne h he1 hadjL0
      (ne_reticMid_of_not_isReticNode h (isLeaf_not_isReticNode h hl0) e1 he1)
    have hc1 := adj_reticLeft_of_ne h he1 hadjR1
      (ne_reticMid_of_not_isReticNode h (isLeaf_not_isReticNode h hl1) e1 he1)
    have hcV := adj_reticMid_consumes h he1 hadjMV
    obtain ⟨hi1, hw0⟩ := consumes_leaf_ext h hc0 hl0
    obtain ⟨hi0, hw1⟩ := consumes_leaf_ext h hc1 hl1
    have hre : restExt h e1 [.mid] = true := (restExt_retic_mid_iff he1).mpr ⟨hi0, hi1⟩
    exact ⟨e1, he1, hi0, hi1, rfl, hcV, hre, Or.inr ⟨rfl, rfl, hw0, hw1⟩⟩

theorem isTreeNode_of_fringe_hint {n k : ℕ} {h : ForwardHistory n} {P : FringePattern k}
    {φ : P.Vertex → ForwardVertex h}
    (hint : ∀ u, if P.isReticInternal u then h.toPhylogeneticNetwork.IsReticNode (φ (.inl u))
      else h.toPhylogeneticNetwork.IsTreeNode (φ (.inl u)))
    (u : P.InternalVertex) (hu : P.isReticInternal u = false) :
    h.toPhylogeneticNetwork.IsTreeNode (φ (.inl u)) := by
  have ht := hint u; rw [hu] at ht; simp only [Bool.false_eq_true, ↓reduceIte] at ht; exact ht

theorem isReticNode_of_fringe_hint {n k : ℕ} {h : ForwardHistory n} {P : FringePattern k}
    {φ : P.Vertex → ForwardVertex h}
    (hint : ∀ u, if P.isReticInternal u then h.toPhylogeneticNetwork.IsReticNode (φ (.inl u))
      else h.toPhylogeneticNetwork.IsTreeNode (φ (.inl u)))
    (u : P.InternalVertex) (hu : P.isReticInternal u = true) :
    h.toPhylogeneticNetwork.IsReticNode (φ (.inl u)) := by
  have ht := hint u; rw [hu] at ht; simp only [↓reduceIte] at ht; exact ht

theorem slot_eq_o0_or_o1_of_isOuter {s : LineageSlot} (h : s.isOuter = true) :
    s = .o0 ∨ s = .o1 := by
  cases s with
  | o0 => exact Or.inl rfl
  | o1 => exact Or.inr rfl
  | b0 => rw [LineageSlot.isOuter_b0] at h; cases h
  | b1 => rw [LineageSlot.isOuter_b1] at h; cases h
  | mid => rw [LineageSlot.isOuter_mid] at h; cases h

theorem slot_eq_mid_of_isMid {s : LineageSlot} (h : s.isMid = true) :
    s = .mid := by
  cases s with
  | mid => rfl
  | b0 => rw [LineageSlot.isMid_b0] at h; cases h
  | b1 => rw [LineageSlot.isMid_b1] at h; cases h
  | o0 => rw [LineageSlot.isMid_o0] at h; cases h
  | o1 => rw [LineageSlot.isMid_o1] at h; cases h

end GadgetHelpers

/-! ### 2. `tridentPattern` Bridge -/

section TridentBridge

private lemma trident_vset_mem_eq {n : ℕ} (h : ForwardHistory n) {e : Fin (n - 1)}
    (he : isTrident h e = true) :
    let ht := (isTrident_eq_true_iff h e).mp he
    h.toPhylogeneticNetwork.IsFringeOccurrence tridentPattern
      {⟨.reticLeft e, ht.1⟩, ⟨.reticRight e, ht.1⟩, ⟨.reticMid e, ht.1⟩,
       ⟨.leaf (extIndexOf h (e.val, .o0) ht.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .mid) ht.2.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .o1) ht.2.2.2), rfl⟩} := by
  intro ht
  let vL : ForwardVertex h := ⟨.reticLeft e, ht.1⟩
  let vR : ForwardVertex h := ⟨.reticRight e, ht.1⟩
  let vM : ForwardVertex h := ⟨.reticMid e, ht.1⟩
  let l0 : ForwardVertex h := ⟨.leaf (extIndexOf h (e.val, .o0) ht.2.1), rfl⟩
  let l1 : ForwardVertex h := ⟨.leaf (extIndexOf h (e.val, .o1) ht.2.2.2), rfl⟩
  let lm : ForwardVertex h := ⟨.leaf (extIndexOf h (e.val, .mid) ht.2.2.1), rfl⟩
  let φ : tridentPattern.Vertex → ForwardVertex h
    | .inl (.inr .left) => vL | .inl (.inr .right) => vR | .inl (.inr .mid) => vM
    | .inl (.inl (.inl u)) => nomatch u | .inl (.inl (.inr u)) => nomatch u
    | .inr 0 => l0 | .inr 1 => l1 | .inr 2 => lm
  let lin : Fin 3 → Lineage := ![(e.val, .o0), (e.val, .o1), (e.val, .mid)]
  have hlinInj : Function.Injective lin := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [lin] at hab ⊢
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_⟩
  · refine injective_of_internal_and_leaves h φ ?_ ?_ lin ?_ hlinInj
    · intro u1 u2 hEq
      rcases u1 with (u | u) | t1 <;> [exact nomatch u; exact nomatch u; skip]
      rcases u2 with (w | w) | t2 <;> [exact nomatch w; exact nomatch w; skip]
      cases t1 <;> cases t2 <;> first | rfl | simp_all [φ, vL, vR, vM]
    · intro u j; rcases u with (u | u) | t
      · exact nomatch u
      · exact nomatch u
      · cases t <;> simp [φ, vL, vR, vM]
    · intro i; fin_cases i
      · exact ⟨ht.2.1, rfl⟩
      · exact ⟨ht.2.2.2, rfl⟩
      · exact ⟨ht.2.2.1, rfl⟩
  · ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨x, rfl⟩
      rcases x with ((u | u) | t) | i
      · exact nomatch u
      · exact nomatch u
      · cases t <;> simp [φ, vL, vR, vM]
      · fin_cases i <;> simp [φ, l0, l1, lm]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨.inl (.inr .left), rfl⟩
      · exact ⟨.inl (.inr .right), rfl⟩
      · exact ⟨.inl (.inr .mid), rfl⟩
      · exact ⟨.inr 0, rfl⟩
      · exact ⟨.inr 2, rfl⟩
      · exact ⟨.inr 1, rfl⟩
  · intro u; rcases u with (u | u) | t
    · exact nomatch u
    · exact nomatch u
    · cases t
      · change if false then _ else _; simp only [Bool.false_eq_true, ↓reduceIte]
        exact (isTreeNode_toPhylogeneticNetwork_iff h vL).mpr (Or.inr (Or.inl ⟨e, rfl⟩))
      · change if false then _ else _; simp only [Bool.false_eq_true, ↓reduceIte]
        exact (isTreeNode_toPhylogeneticNetwork_iff h vR).mpr (Or.inr (Or.inr ⟨e, rfl⟩))
      · change if true then _ else _; simp only [↓reduceIte]
        exact (isReticNode_toPhylogeneticNetwork_iff h vM).mpr ⟨e, rfl⟩
  · intro i; fin_cases i
    · exact (isLeaf_toPhylogeneticNetwork_iff' h l0).mpr ⟨_, rfl⟩
    · exact (isLeaf_toPhylogeneticNetwork_iff' h l1).mpr ⟨_, rfl⟩
    · exact (isLeaf_toPhylogeneticNetwork_iff' h lm).mpr ⟨_, rfl⟩
  · intro u w huw
    rcases u with ((u | u) | t1) | i
    · exact nomatch u
    · exact nomatch u
    · rcases w with ((w | w) | t2) | j
      · exact nomatch w
      · exact nomatch w
      · cases t1 <;> cases t2 <;>
          first
          | exact absurd huw (by decide)
          | exact adj_reticLeft_reticMid h ht.1
          | exact adj_reticRight_reticMid h ht.1
      · cases t1 <;> fin_cases j <;>
          first
          | exact absurd huw (by decide)
          | exact adj_reticLeft_of_consumes h ht.1 (extLineages_extIndexOf h (e.val, .o0) ht.2.1)
          | exact adj_reticRight_of_consumes h ht.1 (extLineages_extIndexOf h (e.val, .o1) ht.2.2.2)
          | exact adj_reticMid_of_consumes h ht.1 (extLineages_extIndexOf h (e.val, .mid) ht.2.2.1)
    · exact absurd huw (by cases huw)

/-- Graph-theoretic occurrence count of `tridentPattern` in `h.toPhylogeneticNetwork` equals
`tridentCount h`. -/
theorem fringeOccurrenceCount_tridentPattern {n : ℕ} (h : ForwardHistory n) :
    h.toPhylogeneticNetwork.fringeOccurrenceCount tridentPattern = tridentCount h := by
  rw [PhylogeneticNetwork.fringeOccurrenceCount_def, tridentCount_def]
  let S_e := Finset.univ.filter fun e : Fin (n - 1) ↦ isTrident h e = true
  have hcard : (∑ e : Fin (n - 1), if isTrident h e then 1 else 0) = S_e.card := by simp [S_e]
  rw [hcard]; symm
  let f (e : Fin (n - 1)) (he : e ∈ S_e) : Finset (ForwardVertex h) :=
    let ht := (isTrident_eq_true_iff h e).mp (Finset.mem_filter.mp he).2
    {⟨.reticLeft e, ht.1⟩, ⟨.reticRight e, ht.1⟩, ⟨.reticMid e, ht.1⟩,
     ⟨.leaf (extIndexOf h (e.val, .o0) ht.2.1), rfl⟩,
     ⟨.leaf (extIndexOf h (e.val, .mid) ht.2.2.1), rfl⟩,
     ⟨.leaf (extIndexOf h (e.val, .o1) ht.2.2.2), rfl⟩}
  refine Finset.card_bij f ?_ ?_ ?_
  · intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact trident_vset_mem_eq h (Finset.mem_filter.mp he).2
  · intro e1 he1 e2 he2 hEq
    have hmem : ⟨.reticMid e1, ((isTrident_eq_true_iff h e1).mp (Finset.mem_filter.mp he1).2).1⟩ ∈
        f e2 he2 := by rw [← hEq]; simp [f]
    simp only [f, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
      RawVertex.reticMid.injEq, reduceCtorEq, false_or, or_false] at hmem
    exact hmem
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      PhylogeneticNetwork.isFringeOccurrence_iff] at hS
    obtain ⟨φ, hinj, himg, hint, hleaf, hadj⟩ := hS
    let uL := φ (.inl (.inr .left))
    let uR := φ (.inl (.inr .right))
    let uM := φ (.inl (.inr .mid))
    let w0 := φ (.inr 0)
    let w1 := φ (.inr 1)
    let wm := φ (.inr 2)
    have hL : h.toPhylogeneticNetwork.IsTreeNode uL := by
      have ht := hint (.inr .left)
      rw [show tridentPattern.isReticInternal (.inr .left) = false from rfl] at ht
      simp only [Bool.false_eq_true, ↓reduceIte] at ht; exact ht
    have hR : h.toPhylogeneticNetwork.IsTreeNode uR := by
      have ht := hint (.inr .right)
      rw [show tridentPattern.isReticInternal (.inr .right) = false from rfl] at ht
      simp only [Bool.false_eq_true, ↓reduceIte] at ht; exact ht
    have hM : h.toPhylogeneticNetwork.IsReticNode uM := by
      have ht := hint (.inr .mid)
      rw [show tridentPattern.isReticInternal (.inr .mid) = true from rfl] at ht
      simp only [↓reduceIte] at ht; exact ht
    have hneLR : uL ≠ uR := fun hc ↦ by cases hinj hc
    obtain ⟨e, he, hMeq, ⟨hLeq, hReq⟩ | ⟨hLeq, hReq⟩⟩ := reticMid_parents_of_adj h hM hL hR hneLR
      (hadj _ _ (by decide)) (hadj _ _ (by decide))
    · have h0 : h.toPhylogeneticNetwork.digraph.Adj uL w0 := hadj _ _ (by decide)
      have hm : h.toPhylogeneticNetwork.digraph.Adj uM wm := hadj _ _ (by decide)
      have h1 : h.toPhylogeneticNetwork.digraph.Adj uR w1 := hadj _ _ (by decide)
      rw [hLeq] at h0; rw [hMeq] at hm; rw [hReq] at h1
      obtain ⟨ht, hw0, hwm, hw1⟩ :=
        isTrident_of_reticMid_three_leaves h he h0 hm h1 (hleaf 0) (hleaf 2) (hleaf 1)
      refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, ?_⟩
      rw [← himg]; ext z
      simp only [f, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
        true_and]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact ⟨_, hLeq⟩
        · exact ⟨_, hReq⟩
        · exact ⟨_, hMeq⟩
        · exact ⟨_, hw0⟩
        · exact ⟨_, hwm⟩
        · exact ⟨_, hw1⟩
      · rintro ⟨x, rfl⟩
        rcases x with ((u | u) | t) | i
        · exact nomatch u
        · exact nomatch u
        · cases t
          · exact Or.inl hLeq
          · exact Or.inr (Or.inl hReq)
          · exact Or.inr (Or.inr (Or.inl hMeq))
        · fin_cases i
          · exact Or.inr (Or.inr (Or.inr (Or.inl hw0)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hw1))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hwm))))
    · have h1 : h.toPhylogeneticNetwork.digraph.Adj uR w1 := hadj _ _ (by decide)
      have hm : h.toPhylogeneticNetwork.digraph.Adj uM wm := hadj _ _ (by decide)
      have h0 : h.toPhylogeneticNetwork.digraph.Adj uL w0 := hadj _ _ (by decide)
      rw [hReq] at h1; rw [hMeq] at hm; rw [hLeq] at h0
      obtain ⟨ht, hw1, hwm, hw0⟩ :=
        isTrident_of_reticMid_three_leaves h he h1 hm h0 (hleaf 1) (hleaf 2) (hleaf 0)
      refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, ?_⟩
      rw [← himg]; ext z
      simp only [f, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
        true_and]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact ⟨_, hReq⟩
        · exact ⟨_, hLeq⟩
        · exact ⟨_, hMeq⟩
        · exact ⟨_, hw1⟩
        · exact ⟨_, hwm⟩
        · exact ⟨_, hw0⟩
      · rintro ⟨x, rfl⟩
        rcases x with ((u | u) | t) | i
        · exact nomatch u
        · exact nomatch u
        · cases t
          · exact Or.inr (Or.inl hLeq)
          · exact Or.inl hReq
          · exact Or.inr (Or.inr (Or.inl hMeq))
        · fin_cases i
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hw0))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl hw1)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hwm))))

end TridentBridge

/-! ### 3. Height-`2` Degenerate Bridges: `patternA1` and `patternA2` -/

section DegenerateBridges

private lemma patternA1_spec_of_eq {n : ℕ} {h : ForwardHistory n} {e e1 : Fin (n - 1)}
    {s1 : LineageSlot} (ha : isPatternA1 h e = true) (hev : h.events e = .branch (e1.val, s1)) :
    h.isValidVertex (.branchNode e1) = true ∧ isCherry h e = true ∧
      (s1 = .b0 ∨ s1 = .b1) ∧
      isExt h (e1.val, if s1 = .b0 then .b1 else .b0) = true ∧ e1.val < e.val := by
  rw [isPatternA1_def] at ha
  by_cases hc_b : isCherry h e = true
  · rw [hc_b, hev] at ha
    dsimp only at ha
    simp only [e1.isLt, ↓reduceDIte, Bool.and_eq_true] at ha
    have hm : (e1.val, s1) ∈ (h.events e).parents := by
      rw [hev]; exact List.mem_singleton.mpr rfl
    have hs1_out : s1 ∈ (h.events e1).outSlots :=
      decide_eq_true_eq.mp (h.event_parent_validSlot e hm)
    obtain ⟨rfl, hiO⟩ | ⟨rfl, hiO⟩ := restExt_branch_other ha.1 hs1_out ha.2
    · exact ⟨ha.1, hc_b, Or.inl rfl, hiO, h.event_parent_lt e hm⟩
    · exact ⟨ha.1, hc_b, Or.inr rfl, hiO, h.event_parent_lt e hm⟩
  · simp [hc_b] at ha

private lemma patternA1_exists_witness {n : ℕ} {h : ForwardHistory n} {e : Fin (n - 1)}
    (ha : isPatternA1 h e = true) :
    ∃ (e1 : Fin (n - 1)) (s1 : LineageSlot), h.events e = .branch (e1.val, s1) := by
  rw [isPatternA1_def] at ha
  cases hc_b : isCherry h e
  · simp [hc_b] at ha
  · cases hev : h.events e
    · simp [hc_b, hev] at ha
    · rename_i p; rcases p with ⟨e1v, s1⟩
      rw [hc_b, hev] at ha; dsimp only at ha
      split_ifs at ha with he1lt
      exact ⟨⟨e1v, he1lt⟩, s1, rfl⟩
    · simp [hc_b, hev] at ha

private lemma patternA1_vset_mem_eq {n : ℕ} (h : ForwardHistory n) {e e1 : Fin (n - 1)}
    {s1 : LineageSlot} (ha : isPatternA1 h e = true) (hev : h.events e = .branch (e1.val, s1)) :
    let sp := patternA1_spec_of_eq ha hev
    let hc := (isCherry_eq_true_iff h e).mp sp.2.1
    h.toPhylogeneticNetwork.IsFringeOccurrence patternA1
      {⟨.branchNode e1, sp.1⟩, ⟨.branchNode e, hc.1⟩,
       ⟨.leaf (extIndexOf h (e1.val, if s1 = .b0 then .b1 else .b0) sp.2.2.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .b0) hc.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .b1) hc.2.2), rfl⟩} := by
  intro sp hc
  let u1 : ForwardVertex h := ⟨.branchNode e1, sp.1⟩
  let u0 : ForwardVertex h := ⟨.branchNode e, hc.1⟩
  let sO : LineageSlot := if s1 = .b0 then .b1 else .b0
  let lO : ForwardVertex h := ⟨.leaf (extIndexOf h (e1.val, sO) sp.2.2.2.1), rfl⟩
  let l0 : ForwardVertex h := ⟨.leaf (extIndexOf h (e.val, .b0) hc.2.1), rfl⟩
  let l1 : ForwardVertex h := ⟨.leaf (extIndexOf h (e.val, .b1) hc.2.2), rfl⟩
  let φ : patternA1.Vertex → ForwardVertex h
    | .inl (.inl (.inl u)) => nomatch u
    | .inl (.inl (.inr ())) => u1
    | .inl (.inr ()) => u0
    | .inr 0 => l0 | .inr 1 => lO | .inr 2 => l1
  let lin : Fin 3 → Lineage := ![(e.val, .b0), (e1.val, sO), (e.val, .b1)]
  have hlt := sp.2.2.2.2
  have hlinInj : Function.Injective lin := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [lin] at hab ⊢ <;> omega
  have hne_e : e1 ≠ e := fun hEq ↦ by subst hEq; exact Nat.lt_irrefl _ hlt
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_⟩
  · refine injective_of_internal_and_leaves h φ ?_ ?_ lin ?_ hlinInj
    · intro x y hEq
      cases x with
      | inr _ =>
        cases y with
        | inr _ => rfl
        | inl y =>
          cases y with
          | inl y => exact nomatch y
          | inr _ => exact (hne_e (RawVertex.branchNode.inj hEq).symm).elim
      | inl x =>
        cases x with
        | inl x => exact nomatch x
        | inr _ =>
          cases y with
          | inl y =>
            cases y with
            | inl y => exact nomatch y
            | inr _ => rfl
          | inr _ => exact (hne_e (RawVertex.branchNode.inj hEq)).elim
    · intro x j
      cases x with
      | inr _ => simp [φ, u0]
      | inl x =>
        cases x with
        | inl x => exact nomatch x
        | inr _ => simp [φ, u1]
    · intro i; fin_cases i
      · exact ⟨hc.2.1, rfl⟩
      · exact ⟨sp.2.2.2.1, rfl⟩
      · exact ⟨hc.2.2, rfl⟩
  · ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨x, rfl⟩
      rcases x with ((x | ⟨⟩) | ⟨⟩) | i
      · exact nomatch x
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · fin_cases i <;> simp [φ, l0, lO, l1, sO]
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨.inl (.inl (.inr ())), rfl⟩
      · exact ⟨.inl (.inr ()), rfl⟩
      · exact ⟨.inr 1, rfl⟩
      · exact ⟨.inr 0, rfl⟩
      · exact ⟨.inr 2, rfl⟩
  · intro x
    rcases x with (x | ⟨⟩) | ⟨⟩
    · exact nomatch x
    · change if false then _ else _; simp only [Bool.false_eq_true, ↓reduceIte]
      exact (isTreeNode_toPhylogeneticNetwork_iff h u1).mpr (Or.inl ⟨e1, rfl⟩)
    · change if false then _ else _; simp only [Bool.false_eq_true, ↓reduceIte]
      exact (isTreeNode_toPhylogeneticNetwork_iff h u0).mpr (Or.inl ⟨e, rfl⟩)
  · intro i; fin_cases i
    · exact (isLeaf_toPhylogeneticNetwork_iff' h l0).mpr ⟨_, rfl⟩
    · exact (isLeaf_toPhylogeneticNetwork_iff' h lO).mpr ⟨_, rfl⟩
    · exact (isLeaf_toPhylogeneticNetwork_iff' h l1).mpr ⟨_, rfl⟩
  · intro x y hxy
    rcases x with ((x | ⟨⟩) | ⟨⟩) | i
    · exact nomatch x
    · rcases y with ((y | ⟨⟩) | ⟨⟩) | j
      · exact nomatch y
      · exact absurd hxy (by decide +revert)
      · refine adj_branchNode_of_consumes h sp.1 ?_
        rcases sp.2.2.1 with rfl | rfl <;> [exact Or.inl hev; exact Or.inr hev]
      · fin_cases j <;> dsimp only [φ, l0, lO, l1] <;> first
        | exact absurd hxy (by decide +revert)
        | (refine adj_branchNode_of_consumes h sp.1 ?_
           have hlo := extLineages_extIndexOf h (e1.val, sO) sp.2.2.2.1
           dsimp only [sO] at hlo
           rcases sp.2.2.1 with rfl | rfl
           · exact Or.inr hlo
           · exact Or.inl hlo)
    · rcases y with ((y | ⟨⟩) | ⟨⟩) | j
      · exact nomatch y
      · exact absurd hxy (by decide +revert)
      · exact absurd hxy (by decide +revert)
      · fin_cases j <;> dsimp only [φ, l0, lO, l1] <;> first
        | exact absurd hxy (by decide +revert)
        | exact adj_branchNode_of_consumes h hc.1
            (Or.inl (extLineages_extIndexOf h (e.val, .b0) hc.2.1))
        | exact adj_branchNode_of_consumes h hc.1
            (Or.inr (extLineages_extIndexOf h (e.val, .b1) hc.2.2))
    · exact absurd hxy (by cases hxy)

/-- Graph-theoretic occurrence count of `patternA1` in `h.toPhylogeneticNetwork` equals
`countA1 h`. -/
theorem fringeOccurrenceCount_patternA1 {n : ℕ} (h : ForwardHistory n) :
    h.toPhylogeneticNetwork.fringeOccurrenceCount patternA1 = countA1 h := by
  rw [PhylogeneticNetwork.fringeOccurrenceCount_def, countA1_def]
  let S_e := Finset.univ.filter fun e : Fin (n - 1) ↦ isPatternA1 h e = true
  have hcard : (∑ e : Fin (n - 1), if isPatternA1 h e then 1 else 0) = S_e.card := by simp [S_e]
  rw [hcard]; symm
  let f (e : Fin (n - 1)) (he : e ∈ S_e) : Finset (ForwardVertex h) :=
    let ha := (Finset.mem_filter.mp he).2
    let w := patternA1_exists_witness ha
    let e1 := w.choose
    let s1 := w.choose_spec.choose
    let hev := w.choose_spec.choose_spec
    let sp := patternA1_spec_of_eq ha hev
    let hc := (isCherry_eq_true_iff h e).mp sp.2.1
    {⟨.branchNode e1, sp.1⟩, ⟨.branchNode e, hc.1⟩,
     ⟨.leaf (extIndexOf h (e1.val, if s1 = .b0 then .b1 else .b0) sp.2.2.2.1), rfl⟩,
     ⟨.leaf (extIndexOf h (e.val, .b0) hc.2.1), rfl⟩,
     ⟨.leaf (extIndexOf h (e.val, .b1) hc.2.2), rfl⟩}
  refine Finset.card_bij f ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    let ha := (Finset.mem_filter.mp he).2
    exact patternA1_vset_mem_eq h ha (patternA1_exists_witness ha).choose_spec.choose_spec
  · intro e1 he1 e2 he2 hEq
    have ha1 := (Finset.mem_filter.mp he1).2
    have ha2 := (Finset.mem_filter.mp he2).2
    let w1 := patternA1_exists_witness ha1
    let w2 := patternA1_exists_witness ha2
    let sp1 := patternA1_spec_of_eq ha1 w1.choose_spec.choose_spec
    let sp2 := patternA1_spec_of_eq ha2 w2.choose_spec.choose_spec
    have hlt1 := sp1.2.2.2.2
    have hlt2 := sp2.2.2.2.2
    have hmem1 : ⟨.branchNode e1, ((isCherry_eq_true_iff h e1).mp sp1.2.1).1⟩ ∈ f e2 he2 := by
      rw [← hEq]; simp [f]
    have hmem2 : ⟨.branchNode e2, ((isCherry_eq_true_iff h e2).mp sp2.2.1).1⟩ ∈ f e1 he1 := by
      rw [hEq]; simp [f]
    simp only [f, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
      RawVertex.branchNode.injEq, reduceCtorEq, or_false] at hmem1 hmem2
    rcases hmem1 with hEq1 | hEq1
    · rcases hmem2 with hEq2 | hEq2
      · have h12 : e1.val < e2.val := by rw [hEq1]; exact hlt2
        have h21 : e2.val < e1.val := by rw [hEq2]; exact hlt1
        omega
      · exact hEq2.symm
    · exact hEq1
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      PhylogeneticNetwork.isFringeOccurrence_iff] at hS
    obtain ⟨φ, hinj, himg, hint, hleaf, hadj⟩ := hS
    let u1 := φ (.inl (.inl (.inr ())))
    let u0 := φ (.inl (.inr ()))
    let w0 := φ (.inr 0)
    let wO := φ (.inr 1)
    let w1 := φ (.inr 2)
    have hu1 : h.toPhylogeneticNetwork.IsTreeNode u1 := by
      have ht := hint (.inl (.inr ()))
      rw [show patternA1.isReticInternal (.inl (.inr ())) = false from rfl] at ht
      simp only [Bool.false_eq_true, ↓reduceIte] at ht; exact ht
    have hu0 : h.toPhylogeneticNetwork.IsTreeNode u0 := by
      have ht := hint (.inr ())
      rw [show patternA1.isReticInternal (.inr ()) = false from rfl] at ht
      simp only [Bool.false_eq_true, ↓reduceIte] at ht; exact ht
    have hne01 : w0 ≠ w1 := fun hc ↦ by cases hinj hc
    have hne_u0O : u0 ≠ wO := fun hc ↦ by cases hinj hc
    have hnr0 : ¬ h.toPhylogeneticNetwork.IsReticNode w0 := isLeaf_not_isReticNode h (hleaf 0)
    have hnr1 : ¬ h.toPhylogeneticNetwork.IsReticNode w1 := isLeaf_not_isReticNode h (hleaf 2)
    have hnr_u0 : ¬ h.toPhylogeneticNetwork.IsReticNode u0 := isTreeNode_not_isReticNode h hu0
    obtain ⟨e, he, hueq⟩ := branchNode_of_two_nonRetic_children h hu0 hne01
      (hadj _ _ (by decide)) (hadj _ _ (by decide)) hnr0 hnr1
    have hadj_u0 : h.toPhylogeneticNetwork.digraph.Adj u0 w0 := hadj _ _ (by decide)
    have hadj_u1 : h.toPhylogeneticNetwork.digraph.Adj u0 w1 := hadj _ _ (by decide)
    rw [hueq] at hadj_u0 hadj_u1
    obtain ⟨hch, hw01⟩ := isCherry_of_branchNode_two_leaves h he hne01 hadj_u0 hadj_u1
      (hleaf 0) (hleaf 2)
    obtain ⟨e1, he1, s1, hu1eq, hcons, hs1, hre1, hiO, hwO⟩ :=
      upper_branch_of_child_and_leaf h hu1 hne_u0O (hadj _ _ (by decide))
        (hadj _ _ (by decide)) hnr_u0 (hleaf 1)
    rw [hueq] at hcons
    have hev_e : h.events e = .branch (e1.val, s1) := hcons
    have ha : isPatternA1 h e = true := by
      rw [isPatternA1_def, hch, hev_e]
      simp only [e1.isLt, ↓reduceDIte, Bool.and_eq_true]
      exact ⟨he1, hre1⟩
    refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, ?_⟩
    dsimp only [f]
    let w := patternA1_exists_witness ha
    have hev' : h.events e = .branch (w.choose.val, w.choose_spec.choose) :=
      w.choose_spec.choose_spec
    have hEq_br := hev'.symm.trans hev_e
    injection hEq_br with hEq_p
    rcases Prod.mk.inj hEq_p with ⟨he1v, hs1eq⟩
    have he1eq : w.choose = e1 := Fin.ext he1v
    have hsetEq : ∀ (hb' hb : h.isValidVertex (.branchNode e1) = true)
        (hc' hc : isCherry h e = true)
        (hiO' hiO : isExt h (e1.val, if s1 = .b0 then .b1 else .b0) = true),
        ({⟨.branchNode e1, hb'⟩, ⟨.branchNode e, ((isCherry_eq_true_iff h e).mp hc').1⟩,
          ⟨.leaf (extIndexOf h (e1.val, if s1 = .b0 then .b1 else .b0) hiO'), rfl⟩,
          ⟨.leaf (extIndexOf h (e.val, .b0) ((isCherry_eq_true_iff h e).mp hc').2.1), rfl⟩,
          ⟨.leaf (extIndexOf h (e.val, .b1) ((isCherry_eq_true_iff h e).mp hc').2.2), rfl⟩} :
            Finset (ForwardVertex h)) =
        {⟨.branchNode e1, hb⟩, ⟨.branchNode e, ((isCherry_eq_true_iff h e).mp hc).1⟩,
         ⟨.leaf (extIndexOf h (e1.val, if s1 = .b0 then .b1 else .b0) hiO), rfl⟩,
         ⟨.leaf (extIndexOf h (e.val, .b0) ((isCherry_eq_true_iff h e).mp hc).2.1), rfl⟩,
         ⟨.leaf (extIndexOf h (e.val, .b1) ((isCherry_eq_true_iff h e).mp hc).2.2), rfl⟩} :=
      fun _ _ _ _ _ _ ↦ rfl
    have he1_rw : ∀ {e1' : Fin (n - 1)} {s1' : LineageSlot} (h1 : e1' = e1) (h2 : s1' = s1)
        {hb' : h.isValidVertex (.branchNode e1') = true} {hc' : isCherry h e = true}
        {hiO' : isExt h (e1'.val, if s1' = .b0 then .b1 else .b0) = true},
        ({⟨.branchNode e1', hb'⟩, ⟨.branchNode e, ((isCherry_eq_true_iff h e).mp hc').1⟩,
          ⟨.leaf (extIndexOf h (e1'.val, if s1' = .b0 then .b1 else .b0) hiO'), rfl⟩,
          ⟨.leaf (extIndexOf h (e.val, .b0) ((isCherry_eq_true_iff h e).mp hc').2.1), rfl⟩,
          ⟨.leaf (extIndexOf h (e.val, .b1) ((isCherry_eq_true_iff h e).mp hc').2.2), rfl⟩} :
            Finset (ForwardVertex h)) =
        {⟨.branchNode e1, he1⟩, ⟨.branchNode e, ((isCherry_eq_true_iff h e).mp hch).1⟩,
         ⟨.leaf (extIndexOf h (e1.val, if s1 = .b0 then .b1 else .b0) hiO), rfl⟩,
         ⟨.leaf (extIndexOf h (e.val, .b0) ((isCherry_eq_true_iff h e).mp hch).2.1), rfl⟩,
         ⟨.leaf (extIndexOf h (e.val, .b1) ((isCherry_eq_true_iff h e).mp hch).2.2), rfl⟩} := by
      intro e1' s1' h1 h2 hb' hc' hiO'; subst h1 h2; exact hsetEq hb' he1 hc' hch hiO' hiO
    rw [he1_rw he1eq hs1eq (hc' := (patternA1_spec_of_eq ha hev').2.1)]
    have himg_eq : Finset.univ.image φ = {u1, u0, wO, w0, w1} := by
      ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨x, rfl⟩
        rcases x with ((x | ⟨⟩) | ⟨⟩) | i
        · exact nomatch x
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · fin_cases i
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · rintro (rfl | rfl | rfl | rfl | rfl)
        · exact ⟨.inl (.inl (.inr ())), rfl⟩
        · exact ⟨.inl (.inr ()), rfl⟩
        · exact ⟨.inr 1, rfl⟩
        · exact ⟨.inr 0, rfl⟩
        · exact ⟨.inr 2, rfl⟩
    rw [← himg, himg_eq, hu1eq, hueq, hwO]
    rcases hw01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]
    · rw [h0, h1]
      congr 3
      exact Finset.pair_comm _ _

private lemma patternA2_spec_of_eq {n : ℕ} {h : ForwardHistory n} {e : Fin (n - 1)}
    {p1 p2 : Lineage} (ha : isPatternA2 h e = true) (hev : h.events e = .retic p1 p2) :
    ∃ (e1 : Fin (n - 1)) (_he1 : h.isValidVertex (.branchNode e1) = true),
      isTrident h e = true ∧ p1.1 = e1.val ∧ p2.1 = e1.val ∧
      ((p1.2 = .b0 ∧ p2.2 = .b1) ∨ (p1.2 = .b1 ∧ p2.2 = .b0)) ∧ e1.val < e.val := by
  rw [isPatternA2_def] at ha
  by_cases ht_b : isTrident h e = true
  · rw [ht_b, hev] at ha; dsimp only at ha
    split_ifs at ha with he1lt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
    let e1 : Fin (n - 1) := ⟨p1.1, he1lt⟩
    have hm1 : p1 ∈ (h.events e).parents := by rw [hev]; exact List.mem_cons_self
    have hm2 : p2 ∈ (h.events e).parents := by
      rw [hev]; exact List.mem_cons_of_mem p1 List.mem_cons_self
    have hs1 : p1.2 ∈ (h.events e1).outSlots :=
      decide_eq_true_eq.mp (h.event_parent_validSlot e hm1)
    have hs2 : p2.2 ∈ (h.events e1).outSlots := by
      have hvs := decide_eq_true_eq.mp (h.event_parent_validSlot e hm2)
      rwa [show (⟨p2.1, _⟩ : Fin (n - 1)) = e1 from Fin.ext ha.1.symm] at hvs
    have hne : p1 ≠ p2 := h.event_retic_parents_ne e hev
    have hp12 : (p1.2 = .b0 ∧ p2.2 = .b1) ∨ (p1.2 = .b1 ∧ p2.2 = .b0) := by
      obtain ⟨hp12e, hbr1⟩ := ha
      have hne_slot : p1.2 ≠ p2.2 := fun hc ↦ hne (Prod.ext hp12e hc)
      cases hev1 : h.events e1 <;> rw [hev1] at hs1 hs2
      · rw [show EventRecord.initBranch.outSlots = [.b0, .b1] from rfl] at hs1 hs2
        rcases p1 with ⟨x1, s1⟩; rcases p2 with ⟨x2, s2⟩
        dsimp at hs1 hs2 hne_slot
        cases s1 <;> cases s2 <;> simp_all
      · have h_out : ∀ q, (EventRecord.branch q).outSlots = [.b0, .b1] := fun _ ↦ rfl
        rw [h_out] at hs1 hs2
        rcases p1 with ⟨x1, s1⟩; rcases p2 with ⟨x2, s2⟩
        dsimp at hs1 hs2 hne_slot
        cases s1 <;> cases s2 <;> simp_all
      · change (h.events e1).isBranch = true at hbr1
        rw [hev1, EventRecord.isBranch_retic] at hbr1
        cases hbr1
    exact ⟨e1, ha.2, ht_b, rfl, ha.1.symm, hp12, h.event_parent_lt e hm1⟩
  · simp [Bool.eq_false_iff.mpr ht_b] at ha

private lemma patternA2_exists_witness {n : ℕ} {h : ForwardHistory n} {e : Fin (n - 1)}
    (ha : isPatternA2 h e = true) :
    ∃ p1 p2 : Lineage, h.events e = .retic p1 p2 := by
  rw [isPatternA2_def] at ha
  cases ht_b : isTrident h e
  · simp [ht_b] at ha
  · cases hev : h.events e <;> simp [ht_b, hev] at ha
    exact ⟨_, _, rfl⟩

private lemma patternA2_vset_mem_eq {n : ℕ} (h : ForwardHistory n) {e : Fin (n - 1)}
    {p1 p2 : Lineage} (ha : isPatternA2 h e = true) (hev : h.events e = .retic p1 p2) :
    let sp := patternA2_spec_of_eq ha hev
    let e1 := sp.choose
    let ht := (isTrident_eq_true_iff h e).mp sp.choose_spec.choose_spec.1
    h.toPhylogeneticNetwork.IsFringeOccurrence patternA2
      {⟨.branchNode e1, sp.choose_spec.choose⟩,
       ⟨.reticLeft e, ht.1⟩, ⟨.reticRight e, ht.1⟩, ⟨.reticMid e, ht.1⟩,
       ⟨.leaf (extIndexOf h (e.val, .o0) ht.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .mid) ht.2.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .o1) ht.2.2.2), rfl⟩} := by
  intro sp e1 ht
  have he1 := sp.choose_spec.choose
  have hsp := sp.choose_spec.choose_spec
  let u1 : ForwardVertex h := ⟨.branchNode e1, he1⟩
  let uL : ForwardVertex h := ⟨.reticLeft e, ht.1⟩
  let uR : ForwardVertex h := ⟨.reticRight e, ht.1⟩
  let uM : ForwardVertex h := ⟨.reticMid e, ht.1⟩
  let l0 : ForwardVertex h := ⟨.leaf (extIndexOf h (e.val, .o0) ht.2.1), rfl⟩
  let lm : ForwardVertex h := ⟨.leaf (extIndexOf h (e.val, .mid) ht.2.2.1), rfl⟩
  let l1 : ForwardVertex h := ⟨.leaf (extIndexOf h (e.val, .o1) ht.2.2.2), rfl⟩
  let φ : patternA2.Vertex → ForwardVertex h
    | .inl (.inl (.inl u)) => nomatch u
    | .inl (.inl (.inr ())) => u1
    | .inl (.inr .left) => uL | .inl (.inr .right) => uR | .inl (.inr .mid) => uM
    | .inr 0 => l0 | .inr 1 => l1 | .inr 2 => lm
  let lin : Fin 3 → Lineage := ![(e.val, .o0), (e.val, .o1), (e.val, .mid)]
  have hlinInj : Function.Injective lin := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [lin] at hab ⊢
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_⟩
  · refine injective_of_internal_and_leaves h φ ?_ ?_ lin ?_ hlinInj
    · intro x y hEq
      cases x with
      | inr t1 =>
        cases y with
        | inr t2 => cases t1 <;> cases t2 <;> first | rfl | simp_all [φ, uL, uR, uM]
        | inl y =>
          cases y with
          | inl y => exact nomatch y
          | inr _ => cases t1 <;> simp [φ, u1, uL, uR, uM] at hEq
      | inl x =>
        cases x with
        | inl x => exact nomatch x
        | inr _ =>
          cases y with
          | inl y =>
            cases y with
            | inl y => exact nomatch y
            | inr _ => rfl
          | inr t2 => cases t2 <;> simp [φ, u1, uL, uR, uM] at hEq
    · intro x j
      cases x with
      | inr t => cases t <;> simp [φ, uL, uR, uM]
      | inl x =>
        cases x with
        | inl x => exact nomatch x
        | inr _ => simp [φ, u1]
    · intro i; fin_cases i
      · exact ⟨ht.2.1, rfl⟩
      · exact ⟨ht.2.2.2, rfl⟩
      · exact ⟨ht.2.2.1, rfl⟩
  · ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨x, rfl⟩
      rcases x with ((x | ⟨⟩) | t) | i
      · exact nomatch x
      · exact Or.inl rfl
      · cases t <;> simp [φ, uL, uR, uM]
      · fin_cases i <;> simp [φ, l0, l1, lm]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨.inl (.inl (.inr ())), rfl⟩
      · exact ⟨.inl (.inr .left), rfl⟩
      · exact ⟨.inl (.inr .right), rfl⟩
      · exact ⟨.inl (.inr .mid), rfl⟩
      · exact ⟨.inr 0, rfl⟩
      · exact ⟨.inr 2, rfl⟩
      · exact ⟨.inr 1, rfl⟩
  · intro x
    rcases x with (x | ⟨⟩) | t
    · exact nomatch x
    · change if false then _ else _; simp only [Bool.false_eq_true, ↓reduceIte]
      exact (isTreeNode_toPhylogeneticNetwork_iff h u1).mpr (Or.inl ⟨e1, rfl⟩)
    · cases t
      · change if false then _ else _; simp only [Bool.false_eq_true, ↓reduceIte]
        exact (isTreeNode_toPhylogeneticNetwork_iff h uL).mpr (Or.inr (Or.inl ⟨e, rfl⟩))
      · change if false then _ else _; simp only [Bool.false_eq_true, ↓reduceIte]
        exact (isTreeNode_toPhylogeneticNetwork_iff h uR).mpr (Or.inr (Or.inr ⟨e, rfl⟩))
      · change if true then _ else _; simp only [↓reduceIte]
        exact (isReticNode_toPhylogeneticNetwork_iff h uM).mpr ⟨e, rfl⟩
  · intro i; fin_cases i
    · exact (isLeaf_toPhylogeneticNetwork_iff' h l0).mpr ⟨_, rfl⟩
    · exact (isLeaf_toPhylogeneticNetwork_iff' h l1).mpr ⟨_, rfl⟩
    · exact (isLeaf_toPhylogeneticNetwork_iff' h lm).mpr ⟨_, rfl⟩
  · intro x y hxy
    rcases x with ((x | ⟨⟩) | t1) | i
    · exact nomatch x
    · rcases y with ((y | ⟨⟩) | t2) | j
      · exact nomatch y
      · exact absurd hxy (by decide +revert)
      · cases t2
        · refine adj_branchNode_of_consumes h he1 ?_
          rcases hsp.2.2.2.1 with ⟨hb1, _⟩ | ⟨hb1, _⟩
          · exact Or.inl ⟨p2, by rwa [show p1 = (e1.val, .b0) from Prod.ext hsp.2.1 hb1] at hev⟩
          · exact Or.inr ⟨p2, by rwa [show p1 = (e1.val, .b1) from Prod.ext hsp.2.1 hb1] at hev⟩
        · refine adj_branchNode_of_consumes h he1 ?_
          rcases hsp.2.2.2.1 with ⟨_, hb2⟩ | ⟨_, hb2⟩
          · exact Or.inr ⟨p1, by rwa [show p2 = (e1.val, .b1) from Prod.ext hsp.2.2.1 hb2] at hev⟩
          · exact Or.inl ⟨p1, by rwa [show p2 = (e1.val, .b0) from Prod.ext hsp.2.2.1 hb2] at hev⟩
        · exact absurd hxy (by decide +revert)
      · exact absurd hxy (by fin_cases j <;> decide +revert)
    · rcases y with ((y | ⟨⟩) | t2) | j
      · exact nomatch y
      · exact absurd hxy (by cases t1 <;> decide +revert)
      · cases t1 <;> cases t2 <;>
          first
          | exact absurd hxy (by decide +revert)
          | exact adj_reticLeft_reticMid h ht.1
          | exact adj_reticRight_reticMid h ht.1
      · cases t1 <;> fin_cases j <;> dsimp only [φ, l0, l1, lm] <;>
          first
          | exact absurd hxy (by decide +revert)
          | exact adj_reticLeft_of_consumes h ht.1 (extLineages_extIndexOf h (e.val, .o0) ht.2.1)
          | exact adj_reticRight_of_consumes h ht.1 (extLineages_extIndexOf h (e.val, .o1) ht.2.2.2)
          | exact adj_reticMid_of_consumes h ht.1 (extLineages_extIndexOf h (e.val, .mid) ht.2.2.1)
    · exact absurd hxy (by cases hxy)

/-- Graph-theoretic occurrence count of `patternA2` in `h.toPhylogeneticNetwork` equals
`countA2 h`. -/
theorem fringeOccurrenceCount_patternA2 {n : ℕ} (h : ForwardHistory n) :
    h.toPhylogeneticNetwork.fringeOccurrenceCount patternA2 = countA2 h := by
  rw [PhylogeneticNetwork.fringeOccurrenceCount_def, countA2_def]
  let S_e := Finset.univ.filter fun e : Fin (n - 1) ↦ isPatternA2 h e = true
  have hcard : (∑ e : Fin (n - 1), if isPatternA2 h e then 1 else 0) = S_e.card := by simp [S_e]
  rw [hcard]; symm
  let f (e : Fin (n - 1)) (he : e ∈ S_e) : Finset (ForwardVertex h) :=
    let ha := (Finset.mem_filter.mp he).2
    let w := patternA2_exists_witness ha
    let sp := patternA2_spec_of_eq ha w.choose_spec.choose_spec
    let e1 := sp.choose
    let ht := (isTrident_eq_true_iff h e).mp sp.choose_spec.choose_spec.1
    {⟨.branchNode e1, sp.choose_spec.choose⟩,
     ⟨.reticLeft e, ht.1⟩, ⟨.reticRight e, ht.1⟩, ⟨.reticMid e, ht.1⟩,
     ⟨.leaf (extIndexOf h (e.val, .o0) ht.2.1), rfl⟩,
     ⟨.leaf (extIndexOf h (e.val, .mid) ht.2.2.1), rfl⟩,
     ⟨.leaf (extIndexOf h (e.val, .o1) ht.2.2.2), rfl⟩}
  refine Finset.card_bij f ?_ ?_ ?_
  · intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    let ha := (Finset.mem_filter.mp he).2
    exact patternA2_vset_mem_eq h ha (patternA2_exists_witness ha).choose_spec.choose_spec
  · intro e1 he1 e2 he2 hEq
    have ha1 := (Finset.mem_filter.mp he1).2
    let w1 := patternA2_exists_witness ha1
    let sp1 := patternA2_spec_of_eq ha1 w1.choose_spec.choose_spec
    have hmem : ⟨.reticMid e1, ((isTrident_eq_true_iff h e1).mp
        sp1.choose_spec.choose_spec.1).1⟩ ∈ f e2 he2 := by rw [← hEq]; simp [f]
    simp only [f, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
      RawVertex.reticMid.injEq, reduceCtorEq, false_or, or_false] at hmem
    exact hmem
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      PhylogeneticNetwork.isFringeOccurrence_iff] at hS
    obtain ⟨φ, hinj, himg, hint, hleaf, hadj⟩ := hS
    let u1 := φ (.inl (.inl (.inr ())))
    let uL := φ (.inl (.inr .left))
    let uR := φ (.inl (.inr .right))
    let uM := φ (.inl (.inr .mid))
    let w0 := φ (.inr 0)
    let w1 := φ (.inr 1)
    let wm := φ (.inr 2)
    have hu1 : h.toPhylogeneticNetwork.IsTreeNode u1 := by
      have ht := hint (.inl (.inr ()))
      rw [show patternA2.isReticInternal (.inl (.inr ())) = false from rfl] at ht
      simp only [Bool.false_eq_true, ↓reduceIte] at ht; exact ht
    have hL : h.toPhylogeneticNetwork.IsTreeNode uL := by
      have ht := hint (.inr .left)
      rw [show patternA2.isReticInternal (.inr .left) = false from rfl] at ht
      simp only [Bool.false_eq_true, ↓reduceIte] at ht; exact ht
    have hR : h.toPhylogeneticNetwork.IsTreeNode uR := by
      have ht := hint (.inr .right)
      rw [show patternA2.isReticInternal (.inr .right) = false from rfl] at ht
      simp only [Bool.false_eq_true, ↓reduceIte] at ht; exact ht
    have hM : h.toPhylogeneticNetwork.IsReticNode uM := by
      have ht := hint (.inr .mid)
      rw [show patternA2.isReticInternal (.inr .mid) = true from rfl] at ht
      simp only [↓reduceIte] at ht; exact ht
    have hneLR : uL ≠ uR := fun hc ↦ by cases hinj hc
    have hnrL : ¬ h.toPhylogeneticNetwork.IsReticNode uL := isTreeNode_not_isReticNode h hL
    have hnrR : ¬ h.toPhylogeneticNetwork.IsReticNode uR := isTreeNode_not_isReticNode h hR
    obtain ⟨e1, he1, hu1eq⟩ := branchNode_of_two_nonRetic_children h hu1 hneLR
      (hadj _ _ (by decide)) (hadj _ _ (by decide)) hnrL hnrR
    have hadj_1L : h.toPhylogeneticNetwork.digraph.Adj u1 uL := hadj _ _ (by decide)
    have hadj_1R : h.toPhylogeneticNetwork.digraph.Adj u1 uR := hadj _ _ (by decide)
    rw [hu1eq] at hadj_1L hadj_1R
    have hcons1 := branchNode_two_distinct_consumes h he1 hneLR hadj_1L hadj_1R
    obtain ⟨e, he, hMeq, hLR⟩ := reticMid_parents_of_adj h hM hL hR hneLR
      (hadj _ _ (by decide)) (hadj _ _ (by decide))
    have h0 : h.toPhylogeneticNetwork.digraph.Adj uL w0 := hadj _ _ (by decide)
    have hm : h.toPhylogeneticNetwork.digraph.Adj uM wm := hadj _ _ (by decide)
    have h1 : h.toPhylogeneticNetwork.digraph.Adj uR w1 := hadj _ _ (by decide)
    rcases hLR with ⟨hLeq, hReq⟩ | ⟨hLeq, hReq⟩
    · rw [hLeq] at h0; rw [hMeq] at hm; rw [hReq] at h1
      obtain ⟨ht, hw0, hwm, hw1⟩ :=
        isTrident_of_reticMid_three_leaves h he h0 hm h1 (hleaf 0) (hleaf 2) (hleaf 1)
      rw [hLeq, hReq] at hcons1
      have hev_e : (h.events e = .retic (e1.val, .b0) (e1.val, .b1)) ∨
          (h.events e = .retic (e1.val, .b1) (e1.val, .b0)) := by
        rcases hcons1 with ⟨cL, cR⟩ | ⟨cL, cR⟩
        · exact Or.inl (events_retic_of_consumes_left_right cL cR)
        · exact Or.inr (events_retic_of_consumes_left_right cL cR)
      have ha : isPatternA2 h e = true := by
        rcases hev_e with hev | hev <;>
          · rw [isPatternA2_def, ht, hev]
            simp only [e1.isLt, ↓reduceDIte, decide_true, Bool.true_and]
            exact he1
      refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, ?_⟩
      dsimp only [f]
      let w := patternA2_exists_witness ha
      let sp := patternA2_spec_of_eq ha w.choose_spec.choose_spec
      have hev' : h.events e = .retic w.choose w.choose_spec.choose := w.choose_spec.choose_spec
      have he1eq : sp.choose = e1 := by
        rcases hev_e with hev | hev <;>
          have hp := hev'.symm.trans hev <;> injection hp with h1' _ <;>
          exact Fin.ext (sp.choose_spec.choose_spec.2.1.symm.trans (congrArg Prod.fst h1'))
      rw [← himg]
      have himg_eq : Finset.univ.image φ = {u1, uL, uR, uM, w0, wm, w1} := by
        ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨x, rfl⟩
          rcases x with ((x | ⟨⟩) | t) | i
          · exact nomatch x
          · exact Or.inl rfl
          · cases t <;> simp [uL, uR, uM]
          · fin_cases i <;> simp [w0, w1, wm]
        · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
          · exact ⟨.inl (.inl (.inr ())), rfl⟩
          · exact ⟨.inl (.inr .left), rfl⟩
          · exact ⟨.inl (.inr .right), rfl⟩
          · exact ⟨.inl (.inr .mid), rfl⟩
          · exact ⟨.inr 0, rfl⟩
          · exact ⟨.inr 2, rfl⟩
          · exact ⟨.inr 1, rfl⟩
      rw [himg_eq, hu1eq, hLeq, hReq, hMeq, hw0, hwm, hw1]
      have hbr_eq : (⟨.branchNode sp.choose, sp.choose_spec.choose⟩ : ForwardVertex h) =
          ⟨.branchNode e1, he1⟩ := Subtype.ext (congrArg RawVertex.branchNode he1eq)
      rw [hbr_eq]
    · rw [hReq] at h1; rw [hMeq] at hm; rw [hLeq] at h0
      obtain ⟨ht, hw1, hwm, hw0⟩ :=
        isTrident_of_reticMid_three_leaves h he h1 hm h0 (hleaf 1) (hleaf 2) (hleaf 0)
      rw [hLeq, hReq] at hcons1
      have hev_e : (h.events e = .retic (e1.val, .b0) (e1.val, .b1)) ∨
          (h.events e = .retic (e1.val, .b1) (e1.val, .b0)) := by
        rcases hcons1 with ⟨cR, cL⟩ | ⟨cR, cL⟩
        · exact Or.inr (events_retic_of_consumes_left_right cL cR)
        · exact Or.inl (events_retic_of_consumes_left_right cL cR)
      have ha : isPatternA2 h e = true := by
        rcases hev_e with hev | hev <;>
          · rw [isPatternA2_def, ht, hev]
            simp only [e1.isLt, ↓reduceDIte, decide_true, Bool.true_and]
            exact he1
      refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, ?_⟩
      dsimp only [f]
      let w := patternA2_exists_witness ha
      let sp := patternA2_spec_of_eq ha w.choose_spec.choose_spec
      have hev' : h.events e = .retic w.choose w.choose_spec.choose := w.choose_spec.choose_spec
      have he1eq : sp.choose = e1 := by
        rcases hev_e with hev | hev <;>
          have hp := hev'.symm.trans hev <;> injection hp with h1' _ <;>
          exact Fin.ext (sp.choose_spec.choose_spec.2.1.symm.trans (congrArg Prod.fst h1'))
      rw [← himg]
      have himg_eq : Finset.univ.image φ = {u1, uL, uR, uM, w0, wm, w1} := by
        ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨x, rfl⟩
          rcases x with ((x | ⟨⟩) | t) | i
          · exact nomatch x
          · exact Or.inl rfl
          · cases t <;> simp [uL, uR, uM]
          · fin_cases i <;> simp [w0, w1, wm]
        · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
          · exact ⟨.inl (.inl (.inr ())), rfl⟩
          · exact ⟨.inl (.inr .left), rfl⟩
          · exact ⟨.inl (.inr .right), rfl⟩
          · exact ⟨.inl (.inr .mid), rfl⟩
          · exact ⟨.inr 0, rfl⟩
          · exact ⟨.inr 2, rfl⟩
          · exact ⟨.inr 1, rfl⟩
      rw [himg_eq, hu1eq, hLeq, hReq, hMeq, hw0, hwm, hw1]
      have hbr_eq : (⟨.branchNode sp.choose, sp.choose_spec.choose⟩ : ForwardVertex h) =
          ⟨.branchNode e1, he1⟩ := Subtype.ext (congrArg RawVertex.branchNode he1eq)
      rw [hbr_eq]
      let ht' := (isTrident_eq_true_iff h e).mp ht
      congr 1
      rw [Finset.insert_comm (⟨.reticLeft e, ht'.1⟩ : ForwardVertex h)]
      congr 2
      rw [Finset.insert_comm (⟨.leaf (extIndexOf h (e.val, .o0) ht'.2.1), rfl⟩ :
            ForwardVertex h),
        Finset.pair_comm,
        Finset.insert_comm (⟨.leaf (extIndexOf h (e.val, .mid) ht'.2.2.1), rfl⟩ :
            ForwardVertex h)]

end DegenerateBridges

end Papers.arxiv_2204_07676
