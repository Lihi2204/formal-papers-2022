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

public import Papers.arxiv_2204_07676.PatternOccurrences6

/-!
# Occurrence Bridge for Overlapping `(b-i)` Pattern

Proves exact equality between `h.toPhylogeneticNetwork.fringeOccurrenceCount overlapB1Pattern`
and the forward-history count `countOverlapB1 h`.
-/

public section

namespace Papers.arxiv_2204_07676

open Finset PhylogeneticTree ForwardHistory

section OverlapB1Bridge

private lemma overlapB1_exists_witness {n : ℕ} {h : ForwardHistory n} {e : Fin (n - 1)}
    (ho : isOverlapB1 h e = true) :
    ∃ p0 p1 : Lineage, h.events e = .retic p0 p1 := by
  rw [isOverlapB1_def, Bool.and_eq_true] at ho
  rw [isPatternB1On_def] at ho
  by_cases ht_b : isTrident h e = true
  · cases hev : h.events e <;> simp [ht_b, hev] at ho
    exact ⟨_, _, rfl⟩
  · have ht_f : isTrident h e = false := Bool.eq_false_iff.mpr ht_b
    have h1 := ho.1; rw [ht_f] at h1; simp at h1

private lemma overlapB1_spec_of_eq {n : ℕ} {h : ForwardHistory n} {e : Fin (n - 1)}
    {p0 p1 : Lineage} (ho : isOverlapB1 h e = true) (hev : h.events e = .retic p0 p1) :
    ∃ (e1 e2 : Fin (n - 1)) (_h1 : h.isValidVertex (.branchNode e1) = true)
      (_h2 : h.isValidVertex (.branchNode e2) = true) (s1 s2 : LineageSlot),
      isTrident h e = true ∧ e1 ≠ e2 ∧
      p0 = (e1.val, s1) ∧ p1 = (e2.val, s2) ∧
      (s1 = .b0 ∨ s1 = .b1) ∧ (s2 = .b0 ∨ s2 = .b1) ∧
      isExt h (e1.val, if s1 = .b0 then .b1 else .b0) = true ∧
      isExt h (e2.val, if s2 = .b0 then .b1 else .b0) = true ∧
      e1.val < e.val ∧ e2.val < e.val := by
  rw [isOverlapB1_def, Bool.and_eq_true] at ho
  have extractSide : ∀ (side : Fin 2), isPatternB1On h e side = true →
      ∃ (ei : Fin (n - 1)) (_hi : h.isValidVertex (.branchNode ei) = true) (si : LineageSlot),
        isTrident h e = true ∧ p0.1 ≠ p1.1 ∧
        (if side = 0 then p0 else p1) = (ei.val, si) ∧ (si = .b0 ∨ si = .b1) ∧
        isExt h (ei.val, if si = .b0 then .b1 else .b0) = true ∧ ei.val < e.val := by
    intro side hb
    rw [isPatternB1On_def] at hb
    by_cases ht_b : isTrident h e = true
    · rw [ht_b, hev] at hb; dsimp only at hb
      let eiv := (if side = 0 then p0 else p1).1
      let si := (if side = 0 then p0 else p1).2
      change (if hei : eiv < n - 1 then
        decide (p0.1 ≠ p1.1) && (h.events ⟨eiv, hei⟩).isBranch &&
          restExt h ⟨eiv, hei⟩ [si] else false) = true at hb
      split_ifs at hb with heilt
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      rcases hb with ⟨⟨hne1, hbr1⟩, hre1⟩
      let ei : Fin (n - 1) := ⟨eiv, heilt⟩
      have hm : (eiv, si) ∈ (h.events e).parents := by
        rw [hev]
        rcases (by fin_cases side <;> [exact Or.inl rfl; exact Or.inr rfl] :
          side = 0 ∨ side = 1) with rfl | rfl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem p0 List.mem_cons_self
      have hsi_out : si ∈ (h.events ei).outSlots :=
        decide_eq_true_eq.mp (h.event_parent_validSlot e hm)
      have hpair : (if side = 0 then p0 else p1) = (ei.val, si) := by ext <;> rfl
      rcases restExt_branch_other hbr1 hsi_out hre1 with ⟨hsi_eq, hiO⟩ | ⟨hsi_eq, hiO⟩
      · refine ⟨ei, hbr1, .b0, ht_b, hne1, ?_, Or.inl rfl, hiO, h.event_parent_lt e hm⟩
        simpa only [hsi_eq] using hpair
      · refine ⟨ei, hbr1, .b1, ht_b, hne1, ?_, Or.inr rfl, hiO, h.event_parent_lt e hm⟩
        simpa only [hsi_eq] using hpair
    · rw [Bool.eq_false_iff.mpr ht_b] at hb; simp at hb
  obtain ⟨e1, h1, s1, ht, hne01, hp0, hs1, hi1, hlt1⟩ := extractSide 0 ho.1
  obtain ⟨e2, h2, s2, _, _, hp1, hs2, hi2, hlt2⟩ := extractSide 1 ho.2
  simp only [↓reduceIte] at hp0
  simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at hp1
  have hne12 : e1 ≠ e2 := fun hc ↦ hne01 (by
    rw [congrArg Prod.fst hp0, congrArg Prod.fst hp1, hc])
  exact ⟨e1, e2, h1, h2, s1, s2, ht, hne12, hp0, hp1, hs1, hs2, hi1, hi2, hlt1, hlt2⟩

private lemma overlapB1_adj_spec {x y : overlapB1Pattern.Vertex}
    (h : overlapB1Pattern.digraph.Adj x y) :
    (x = .inl (.inl (.inl (.inr ()))) ∧ (y = .inl (.inr .left) ∨ y = .inr 1)) ∨
    (x = .inl (.inl (.inr (.inr ()))) ∧ (y = .inl (.inr .right) ∨ y = .inr 3)) ∨
    (x = .inl (.inr .left) ∧ (y = .inl (.inr .mid) ∨ y = .inr 0)) ∨
    (x = .inl (.inr .right) ∧ (y = .inl (.inr .mid) ∨ y = .inr 2)) ∨
    (x = .inl (.inr .mid) ∧ y = .inr 4) := by
  revert x y h; decide

private lemma overlapB1_vset_mem_eq {n : ℕ} (h : ForwardHistory n) {e : Fin (n - 1)}
    {p0 p1 : Lineage} (ho : isOverlapB1 h e = true) (hev : h.events e = .retic p0 p1) :
    let sp := overlapB1_spec_of_eq ho hev
    let e1 := sp.choose
    let e2 := sp.choose_spec.choose
    let s1 := sp.choose_spec.choose_spec.choose_spec.choose_spec.choose
    let s2 := sp.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
    let hsp := sp.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    let ht := (isTrident_eq_true_iff h e).mp hsp.1
    h.toPhylogeneticNetwork.IsFringeOccurrence overlapB1Pattern
      {⟨.branchNode e1, sp.choose_spec.choose_spec.choose⟩,
       ⟨.branchNode e2, sp.choose_spec.choose_spec.choose_spec.choose⟩,
       ⟨.reticLeft e, ht.1⟩, ⟨.reticRight e, ht.1⟩, ⟨.reticMid e, ht.1⟩,
       ⟨.leaf (extIndexOf h (e1.val, if s1 = .b0 then .b1 else .b0) hsp.2.2.2.2.2.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e2.val, if s2 = .b0 then .b1 else .b0) hsp.2.2.2.2.2.2.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .o0) ht.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .mid) ht.2.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .o1) ht.2.2.2), rfl⟩} := by
  intro sp e1 e2 s1 s2 hsp ht
  have h1 := sp.choose_spec.choose_spec.choose
  have h2 := sp.choose_spec.choose_spec.choose_spec.choose
  have hne12 := hsp.2.1
  let sO1 : LineageSlot := if s1 = .b0 then .b1 else .b0
  let sO2 : LineageSlot := if s2 = .b0 then .b1 else .b0
  let u1L : ForwardVertex h := ⟨.branchNode e1, h1⟩
  let u1R : ForwardVertex h := ⟨.branchNode e2, h2⟩
  let uL : ForwardVertex h := ⟨.reticLeft e, ht.1⟩
  let uR : ForwardVertex h := ⟨.reticRight e, ht.1⟩
  let uM : ForwardVertex h := ⟨.reticMid e, ht.1⟩
  let l0 : ForwardVertex h := ⟨.leaf (extIndexOf h (e.val, .o0) ht.2.1), rfl⟩
  let l1 : ForwardVertex h := ⟨.leaf (extIndexOf h (e.val, .o1) ht.2.2.2), rfl⟩
  let lm : ForwardVertex h := ⟨.leaf (extIndexOf h (e.val, .mid) ht.2.2.1), rfl⟩
  let lO1 : ForwardVertex h := ⟨.leaf (extIndexOf h (e1.val, sO1) hsp.2.2.2.2.2.2.1), rfl⟩
  let lO2 : ForwardVertex h := ⟨.leaf (extIndexOf h (e2.val, sO2) hsp.2.2.2.2.2.2.2.1), rfl⟩
  let φ : overlapB1Pattern.Vertex → ForwardVertex h
    | .inl (.inl (.inl (.inl u))) => nomatch u
    | .inl (.inl (.inl (.inr ()))) => u1L
    | .inl (.inl (.inr (.inl u))) => nomatch u
    | .inl (.inl (.inr (.inr ()))) => u1R
    | .inl (.inr .left) => uL | .inl (.inr .right) => uR | .inl (.inr .mid) => uM
    | .inr 0 => l0 | .inr 1 => lO1 | .inr 2 => l1 | .inr 3 => lO2 | .inr 4 => lm
  let lin : Fin 5 → Lineage
    | 0 => (e.val, .o0) | 1 => (e1.val, sO1) | 2 => (e.val, .o1)
    | 3 => (e2.val, sO2) | 4 => (e.val, .mid)
  have h12_val : e1.val ≠ e2.val := fun hc ↦ hne12 (Fin.ext hc)
  have h1e_val : e1.val ≠ e.val := Nat.ne_of_lt hsp.2.2.2.2.2.2.2.2.1
  have h2e_val : e2.val ≠ e.val := Nat.ne_of_lt hsp.2.2.2.2.2.2.2.2.2
  have hlinInj : Function.Injective lin := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> dsimp only [lin] at hab <;>
      first
      | rfl
      | (injection hab with h1' h2'
         first | exact absurd h1' h12_val | exact absurd h1'.symm h12_val |
           exact absurd h1' h1e_val | exact absurd h1'.symm h1e_val |
           exact absurd h1' h2e_val | exact absurd h1'.symm h2e_val |
           exact absurd h2' (by decide))
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_⟩
  · refine injective_of_internal_and_leaves h φ ?_ ?_ lin ?_ hlinInj
    · intro x y hEq
      rcases x with ((x | ⟨⟩) | (x | ⟨⟩)) | t1
      · exact nomatch x
      · rcases y with ((y | ⟨⟩) | (y | ⟨⟩)) | t2
        · exact nomatch y
        · rfl
        · exact nomatch y
        · exact absurd (RawVertex.branchNode.inj hEq) hne12
        · cases t2 <;> cases hEq
      · exact nomatch x
      · rcases y with ((y | ⟨⟩) | (y | ⟨⟩)) | t2
        · exact nomatch y
        · exact absurd (RawVertex.branchNode.inj hEq).symm hne12
        · exact nomatch y
        · rfl
        · cases t2 <;> cases hEq
      · rcases y with ((y | ⟨⟩) | (y | ⟨⟩)) | t2
        · exact nomatch y
        · cases t1 <;> cases hEq
        · exact nomatch y
        · cases t1 <;> cases hEq
        · cases t1 <;> cases t2 <;> first | rfl | cases hEq
    · intro x j
      rcases x with ((x | ⟨⟩) | (x | ⟨⟩)) | t
      · exact nomatch x
      · simp [φ, u1L]
      · exact nomatch x
      · simp [φ, u1R]
      · cases t <;> simp [φ, uL, uR, uM]
    · intro i; fin_cases i
      · exact ⟨ht.2.1, rfl⟩
      · exact ⟨hsp.2.2.2.2.2.2.1, rfl⟩
      · exact ⟨ht.2.2.2, rfl⟩
      · exact ⟨hsp.2.2.2.2.2.2.2.1, rfl⟩
      · exact ⟨ht.2.2.1, rfl⟩
  · ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨x, rfl⟩
      rcases x with (((x | ⟨⟩) | (x | ⟨⟩)) | t) | i
      · exact nomatch x
      · simp [φ, u1L]
      · exact nomatch x
      · simp [φ, u1R]
      · cases t <;> simp [φ, uL, uR, uM]
      · fin_cases i <;> simp [φ, l0, lO1, l1, lO2, lm, sO1, sO2]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨.inl (.inl (.inl (.inr ()))), rfl⟩
      · exact ⟨.inl (.inl (.inr (.inr ()))), rfl⟩
      · exact ⟨.inl (.inr .left), rfl⟩
      · exact ⟨.inl (.inr .right), rfl⟩
      · exact ⟨.inl (.inr .mid), rfl⟩
      · exact ⟨.inr 1, rfl⟩
      · exact ⟨.inr 3, rfl⟩
      · exact ⟨.inr 0, rfl⟩
      · exact ⟨.inr 4, rfl⟩
      · exact ⟨.inr 2, rfl⟩
  · intro x; rcases x with ((x | ⟨⟩) | (x | ⟨⟩)) | t
    · exact nomatch x
    · change if false then _ else _; simp only [Bool.false_eq_true, ↓reduceIte]
      exact (isTreeNode_toPhylogeneticNetwork_iff h u1L).mpr (Or.inl ⟨e1, rfl⟩)
    · exact nomatch x
    · change if false then _ else _; simp only [Bool.false_eq_true, ↓reduceIte]
      exact (isTreeNode_toPhylogeneticNetwork_iff h u1R).mpr (Or.inl ⟨e2, rfl⟩)
    · cases t
      · change if false then _ else _; simp only [Bool.false_eq_true, ↓reduceIte]
        exact (isTreeNode_toPhylogeneticNetwork_iff h uL).mpr (Or.inr (Or.inl ⟨e, rfl⟩))
      · change if false then _ else _; simp only [Bool.false_eq_true, ↓reduceIte]
        exact (isTreeNode_toPhylogeneticNetwork_iff h uR).mpr (Or.inr (Or.inr ⟨e, rfl⟩))
      · change if true then _ else _; simp only [↓reduceIte]
        exact (isReticNode_toPhylogeneticNetwork_iff h uM).mpr ⟨e, rfl⟩
  · intro i; fin_cases i
    · exact (isLeaf_toPhylogeneticNetwork_iff' h l0).mpr ⟨_, rfl⟩
    · exact (isLeaf_toPhylogeneticNetwork_iff' h lO1).mpr ⟨_, rfl⟩
    · exact (isLeaf_toPhylogeneticNetwork_iff' h l1).mpr ⟨_, rfl⟩
    · exact (isLeaf_toPhylogeneticNetwork_iff' h lO2).mpr ⟨_, rfl⟩
    · exact (isLeaf_toPhylogeneticNetwork_iff' h lm).mpr ⟨_, rfl⟩
  · intro x y hxy
    rcases overlapB1_adj_spec hxy with
      ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
    · refine adj_branchNode_of_consumes h h1 ?_
      have hp := hsp.2.2.1
      rcases hsp.2.2.2.2.1 with hs1 | hs1
      · exact Or.inl ⟨p1, hev.trans
          (congrArg (fun x ↦ EventRecord.retic x p1) (hp.trans (Prod.ext rfl hs1)))⟩
      · exact Or.inr ⟨p1, hev.trans
          (congrArg (fun x ↦ EventRecord.retic x p1) (hp.trans (Prod.ext rfl hs1)))⟩
    · refine adj_branchNode_of_consumes h h1 ?_
      have hl : h.consumes (e1.val, sO1) (φ (.inr 1)) :=
        extLineages_extIndexOf h (e1.val, sO1) hsp.2.2.2.2.2.2.1
      rcases hsp.2.2.2.2.1 with hs1 | hs1
      · have hsO : (e1.val, sO1) = (e1.val, .b1) :=
          Prod.ext rfl (by dsimp only [sO1]; rw [ite_eq_left (show s1 = .b0 from hs1)])
        exact Or.inr (hsO ▸ hl)
      · have hsO : (e1.val, sO1) = (e1.val, .b0) :=
          Prod.ext rfl (by dsimp only [sO1]; rw [ite_eq_right (show s1 ≠ .b0 from fun hc ↦ by
            cases (hs1.symm.trans hc))])
        exact Or.inl (hsO ▸ hl)
    · refine adj_branchNode_of_consumes h h2 ?_
      have hp := hsp.2.2.2.1
      rcases hsp.2.2.2.2.2.1 with hs2 | hs2
      · exact Or.inl ⟨p0, hev.trans
          (congrArg (EventRecord.retic p0) (hp.trans (Prod.ext rfl hs2)))⟩
      · exact Or.inr ⟨p0, hev.trans
          (congrArg (EventRecord.retic p0) (hp.trans (Prod.ext rfl hs2)))⟩
    · refine adj_branchNode_of_consumes h h2 ?_
      have hl : h.consumes (e2.val, sO2) (φ (.inr 3)) :=
        extLineages_extIndexOf h (e2.val, sO2) hsp.2.2.2.2.2.2.2.1
      rcases hsp.2.2.2.2.2.1 with hs2 | hs2
      · have hsO : (e2.val, sO2) = (e2.val, .b1) :=
          Prod.ext rfl (by dsimp only [sO2]; rw [ite_eq_left (show s2 = .b0 from hs2)])
        exact Or.inr (hsO ▸ hl)
      · have hsO : (e2.val, sO2) = (e2.val, .b0) :=
          Prod.ext rfl (by dsimp only [sO2]; rw [ite_eq_right (show s2 ≠ .b0 from fun hc ↦ by
            cases (hs2.symm.trans hc))])
        exact Or.inl (hsO ▸ hl)
    · exact adj_reticLeft_reticMid h ht.1
    · exact adj_reticLeft_of_consumes h ht.1 (extLineages_extIndexOf h (e.val, .o0) ht.2.1)
    · exact adj_reticRight_reticMid h ht.1
    · exact adj_reticRight_of_consumes h ht.1 (extLineages_extIndexOf h (e.val, .o1) ht.2.2.2)
    · exact adj_reticMid_of_consumes h ht.1 (extLineages_extIndexOf h (e.val, .mid) ht.2.2.1)

private noncomputable def ob1VSet {n : ℕ} (h : ForwardHistory n) (e : Fin (n - 1))
    (ho : isOverlapB1 h e = true) : Finset (ForwardVertex h) :=
  let w := overlapB1_exists_witness ho
  let sp := overlapB1_spec_of_eq ho w.choose_spec.choose_spec
  let e1 := sp.choose
  let e2 := sp.choose_spec.choose
  let s1 := sp.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let s2 := sp.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let hsp := sp.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  let ht := (isTrident_eq_true_iff h e).mp hsp.1
  {⟨.branchNode e1, sp.choose_spec.choose_spec.choose⟩,
   ⟨.branchNode e2, sp.choose_spec.choose_spec.choose_spec.choose⟩,
   ⟨.reticLeft e, ht.1⟩, ⟨.reticRight e, ht.1⟩, ⟨.reticMid e, ht.1⟩,
   ⟨.leaf (extIndexOf h (e1.val, if s1 = .b0 then .b1 else .b0) hsp.2.2.2.2.2.2.1), rfl⟩,
   ⟨.leaf (extIndexOf h (e2.val, if s2 = .b0 then .b1 else .b0) hsp.2.2.2.2.2.2.2.1), rfl⟩,
   ⟨.leaf (extIndexOf h (e.val, .o0) ht.2.1), rfl⟩,
   ⟨.leaf (extIndexOf h (e.val, .mid) ht.2.2.1), rfl⟩,
   ⟨.leaf (extIndexOf h (e.val, .o1) ht.2.2.2), rfl⟩}

private lemma ob1VSet_eq_of_events {n : ℕ} (h : ForwardHistory n) {e e1 e2 : Fin (n - 1)}
    {s1 s2 : LineageSlot} (ho : isOverlapB1 h e = true)
    (hev : h.events e = .retic (e1.val, s1) (e2.val, s2))
    (h1 : h.isValidVertex (.branchNode e1) = true)
    (h2 : h.isValidVertex (.branchNode e2) = true)
    (ht : isTrident h e = true)
    (hiO1 : isExt h (e1.val, if s1 = .b0 then .b1 else .b0) = true)
    (hiO2 : isExt h (e2.val, if s2 = .b0 then .b1 else .b0) = true) :
    ob1VSet h e ho =
      {⟨.branchNode e1, h1⟩, ⟨.branchNode e2, h2⟩,
       ⟨.reticLeft e, ((isTrident_eq_true_iff h e).mp ht).1⟩,
       ⟨.reticRight e, ((isTrident_eq_true_iff h e).mp ht).1⟩,
       ⟨.reticMid e, ((isTrident_eq_true_iff h e).mp ht).1⟩,
       ⟨.leaf (extIndexOf h (e1.val, if s1 = .b0 then .b1 else .b0) hiO1), rfl⟩,
       ⟨.leaf (extIndexOf h (e2.val, if s2 = .b0 then .b1 else .b0) hiO2), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .o0) ((isTrident_eq_true_iff h e).mp ht).2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .mid) ((isTrident_eq_true_iff h e).mp ht).2.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .o1) ((isTrident_eq_true_iff h e).mp ht).2.2.2), rfl⟩} := by
  dsimp only [ob1VSet]
  let w := overlapB1_exists_witness ho
  let sp := overlapB1_spec_of_eq ho w.choose_spec.choose_spec
  let hsp := sp.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  rcases EventRecord.retic.inj (w.choose_spec.choose_spec.symm.trans hev) with ⟨hq0, hq1⟩
  have hp1 := hsp.2.2.1.symm.trans hq0
  have hp2 := hsp.2.2.2.1.symm.trans hq1
  have he1eq : sp.choose = e1 := Fin.ext (congrArg Prod.fst hp1)
  have he2eq : sp.choose_spec.choose = e2 := Fin.ext (congrArg Prod.fst hp2)
  have hs1eq : sp.choose_spec.choose_spec.choose_spec.choose_spec.choose = s1 :=
    congrArg Prod.snd hp1
  have hs2eq : sp.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose = s2 :=
    congrArg Prod.snd hp2
  have hEqFun : ∀ {e1' e2' : Fin (n - 1)} {s1' s2' : LineageSlot},
      e1' = e1 → e2' = e2 → s1' = s1 → s2' = s2 →
      ∀ {h1' : h.isValidVertex (.branchNode e1') = true}
        {h2' : h.isValidVertex (.branchNode e2') = true} {ht' : isTrident h e = true}
        {hiO1' : isExt h (e1'.val, if s1' = .b0 then .b1 else .b0) = true}
        {hiO2' : isExt h (e2'.val, if s2' = .b0 then .b1 else .b0) = true},
        ({⟨.branchNode e1', h1'⟩, ⟨.branchNode e2', h2'⟩,
          ⟨.reticLeft e, ((isTrident_eq_true_iff h e).mp ht').1⟩,
          ⟨.reticRight e, ((isTrident_eq_true_iff h e).mp ht').1⟩,
          ⟨.reticMid e, ((isTrident_eq_true_iff h e).mp ht').1⟩,
          ⟨.leaf (extIndexOf h (e1'.val, if s1' = .b0 then .b1 else .b0) hiO1'), rfl⟩,
          ⟨.leaf (extIndexOf h (e2'.val, if s2' = .b0 then .b1 else .b0) hiO2'), rfl⟩,
          ⟨.leaf (extIndexOf h (e.val, .o0) ((isTrident_eq_true_iff h e).mp ht').2.1), rfl⟩,
          ⟨.leaf (extIndexOf h (e.val, .mid) ((isTrident_eq_true_iff h e).mp ht').2.2.1), rfl⟩,
          ⟨.leaf (extIndexOf h (e.val, .o1) ((isTrident_eq_true_iff h e).mp ht').2.2.2), rfl⟩} :
            Finset (ForwardVertex h)) =
        {⟨.branchNode e1, h1⟩, ⟨.branchNode e2, h2⟩,
         ⟨.reticLeft e, ((isTrident_eq_true_iff h e).mp ht).1⟩,
         ⟨.reticRight e, ((isTrident_eq_true_iff h e).mp ht).1⟩,
         ⟨.reticMid e, ((isTrident_eq_true_iff h e).mp ht).1⟩,
         ⟨.leaf (extIndexOf h (e1.val, if s1 = .b0 then .b1 else .b0) hiO1), rfl⟩,
         ⟨.leaf (extIndexOf h (e2.val, if s2 = .b0 then .b1 else .b0) hiO2), rfl⟩,
         ⟨.leaf (extIndexOf h (e.val, .o0) ((isTrident_eq_true_iff h e).mp ht).2.1), rfl⟩,
         ⟨.leaf (extIndexOf h (e.val, .mid) ((isTrident_eq_true_iff h e).mp ht).2.2.1), rfl⟩,
         ⟨.leaf (extIndexOf h (e.val, .o1) ((isTrident_eq_true_iff h e).mp ht).2.2.2), rfl⟩} := by
    intro e1' e2' s1' s2' he1' he2' hs1' hs2' _ _ _ _ _
    subst he1' he2' hs1' hs2'; rfl
  exact hEqFun he1eq he2eq hs1eq hs2eq (ht' := hsp.1)

private lemma finset10_ob1_eq {α : Type*} [DecidableEq α]
    {a1 a2 b1 b2 b3 c0 c1 c2 c3 c4 a1' a2' b1' b2' x y p q : α}
    (ha : (a1 = a1' ∧ a2 = a2') ∨ (a1 = a2' ∧ a2 = a1'))
    (hb : (b1 = b1' ∧ b2 = b2') ∨ (b1 = b2' ∧ b2 = b1'))
    (hxy : (x = c1 ∧ y = c3) ∨ (x = c3 ∧ y = c1))
    (hpq : (p = c0 ∧ q = c2) ∨ (p = c2 ∧ q = c0)) :
    ({a1, a2, b1, b2, b3, x, y, p, c4, q} : Finset α) =
      {a1', a2', b1', b2', b3, c0, c1, c2, c3, c4} := by
  have htail : ({x, y, p, c4, q} : Finset α) = {c0, c1, c2, c3, c4} := by
    ext z; rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto
  rw [congrArg (insert a1) (congrArg (insert a2) (congrArg (insert b1) (congrArg (insert b2)
    (congrArg (insert b3) htail))))]
  rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Finset.insert_comm _ _ _
  · exact congrArg (insert _) (congrArg (insert _) (Finset.insert_comm _ _ _))
  · rw [Finset.insert_comm a1 a2, congrArg (insert a2) (congrArg (insert a1)
      (Finset.insert_comm _ _ _))]

private lemma patternOverlapB1_surj {n : ℕ} (h : ForwardHistory n) (S : Finset (ForwardVertex h))
    (hS : h.toPhylogeneticNetwork.IsFringeOccurrence overlapB1Pattern S) :
    ∃ (e : Fin (n - 1)) (ho : isOverlapB1 h e = true), ob1VSet h e ho = S := by
  obtain ⟨φ, hinj, himg, hint, hleaf, hadj⟩ :=
    (PhylogeneticNetwork.isFringeOccurrence_iff _ _ _).mp hS
  let u1L := φ (.inl (.inl (.inl (.inr ()))))
  let u1R := φ (.inl (.inl (.inr (.inr ()))))
  let uL := φ (.inl (.inr .left))
  let uR := φ (.inl (.inr .right))
  let uM := φ (.inl (.inr .mid))
  let w0 := φ (.inr 0); let w1 := φ (.inr 1); let w2 := φ (.inr 2)
  let w3 := φ (.inr 3); let w4 := φ (.inr 4)
  have hu1L := isTreeNode_of_fringe_hint hint (.inl (.inl (.inr ()))) rfl
  have hu1R := isTreeNode_of_fringe_hint hint (.inl (.inr (.inr ()))) rfl
  have hL := isTreeNode_of_fringe_hint hint (.inr .left) rfl
  have hR := isTreeNode_of_fringe_hint hint (.inr .right) rfl
  have hM := isReticNode_of_fringe_hint hint (.inr .mid) rfl
  have hneLR : uL ≠ uR := fun hc ↦ by cases hinj hc
  have hne1LR : u1L ≠ u1R := fun hc ↦ by cases hinj hc
  have hneLw1 : uL ≠ w1 := fun hc ↦ by cases hinj hc
  have hneRw3 : uR ≠ w3 := fun hc ↦ by cases hinj hc
  have hnrL : ¬ h.toPhylogeneticNetwork.IsReticNode uL := isTreeNode_not_isReticNode h hL
  have hnrR : ¬ h.toPhylogeneticNetwork.IsReticNode uR := isTreeNode_not_isReticNode h hR
  obtain ⟨e, he, hMeq, hLR⟩ := reticMid_parents_of_adj h hM hL hR hneLR
    (hadj _ _ (by decide)) (hadj _ _ (by decide))
  obtain ⟨e1, he1, s1, hu1Leq, hcons1, _, hre1, hiO1, hw1⟩ :=
    upper_branch_of_child_and_leaf h hu1L hneLw1 (hadj _ _ (by decide))
      (hadj _ _ (by decide)) hnrL (hleaf 1)
  obtain ⟨e2, he2, s2, hu1Req, hcons2, _, hre2, hiO2, hw3⟩ :=
    upper_branch_of_child_and_leaf h hu1R hneRw3 (hadj _ _ (by decide))
      (hadj _ _ (by decide)) hnrR (hleaf 3)
  change uM = _ at hMeq
  change (uL = _ ∧ uR = _) ∨ (uL = _ ∧ uR = _) at hLR
  change u1L = _ at hu1Leq
  change u1R = _ at hu1Req
  have hne12 : e1 ≠ e2 := fun hc ↦ by subst hc; exact hne1LR (hu1Leq.trans hu1Req.symm)
  have h0 : h.toPhylogeneticNetwork.digraph.Adj uL w0 := hadj _ _ (by decide)
  have h2 : h.toPhylogeneticNetwork.digraph.Adj uR w2 := hadj _ _ (by decide)
  have hm : h.toPhylogeneticNetwork.digraph.Adj uM w4 := hadj _ _ (by decide)
  have himg_eq : Finset.univ.image φ = {u1L, u1R, uL, uR, uM, w0, w1, w2, w3, w4} := by
    ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨x, rfl⟩
      rcases x with (((x | ⟨⟩) | (x | ⟨⟩)) | t) | i
      · exact nomatch x
      · simp [u1L]
      · exact nomatch x
      · simp [u1R]
      · cases t <;> simp [uL, uR, uM]
      · fin_cases i <;> simp [w0, w1, w2, w3, w4]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨.inl (.inl (.inl (.inr ()))), rfl⟩
      · exact ⟨.inl (.inl (.inr (.inr ()))), rfl⟩
      · exact ⟨.inl (.inr .left), rfl⟩
      · exact ⟨.inl (.inr .right), rfl⟩
      · exact ⟨.inl (.inr .mid), rfl⟩
      · exact ⟨.inr 0, rfl⟩
      · exact ⟨.inr 1, rfl⟩
      · exact ⟨.inr 2, rfl⟩
      · exact ⟨.inr 3, rfl⟩
      · exact ⟨.inr 4, rfl⟩
  rcases hLR with ⟨hLeq, hReq⟩ | ⟨hLeq, hReq⟩
  · rw [hLeq] at h0 hcons1; rw [hMeq] at hm; rw [hReq] at h2 hcons2
    obtain ⟨ht, hw0, hwm, hw2⟩ :=
      isTrident_of_reticMid_three_leaves h he h0 hm h2 (hleaf 0) (hleaf 4) (hleaf 2)
    have hev_e := events_retic_of_consumes_left_right hcons1 hcons2
    have ho : isOverlapB1 h e = true := by
      rw [isOverlapB1_def, isPatternB1On_def, isPatternB1On_def, ht, hev_e]
      simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, e1.isLt, e2.isLt, ↓reduceDIte,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨fun hc ↦ hne12 (Fin.ext hc), he1⟩, hre1⟩,
        ⟨fun hc ↦ hne12 (Fin.ext hc), he2⟩, hre2⟩
    refine ⟨e, ho, ?_⟩
    rw [ob1VSet_eq_of_events h ho hev_e he1 he2 ht hiO1 hiO2, ← himg, himg_eq, hu1Leq, hu1Req,
      hMeq, hwm]
    exact finset10_ob1_eq (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨hLeq.symm, hReq.symm⟩)
      (Or.inl ⟨hw1.symm, hw3.symm⟩) (Or.inl ⟨hw0.symm, hw2.symm⟩)
  · rw [hReq] at h2 hcons2; rw [hMeq] at hm; rw [hLeq] at h0 hcons1
    obtain ⟨ht, hw2, hwm, hw0⟩ :=
      isTrident_of_reticMid_three_leaves h he h2 hm h0 (hleaf 2) (hleaf 4) (hleaf 0)
    have hev_e := events_retic_of_consumes_left_right hcons2 hcons1
    have ho : isOverlapB1 h e = true := by
      rw [isOverlapB1_def, isPatternB1On_def, isPatternB1On_def, ht, hev_e]
      simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, e1.isLt, e2.isLt, ↓reduceDIte,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨fun hc ↦ hne12 (Fin.ext hc.symm), he2⟩, hre2⟩,
        ⟨fun hc ↦ hne12 (Fin.ext hc.symm), he1⟩, hre1⟩
    refine ⟨e, ho, ?_⟩
    rw [ob1VSet_eq_of_events h ho hev_e he2 he1 ht hiO2 hiO1, ← himg, himg_eq, hu1Leq, hu1Req,
      hMeq, hwm]
    exact finset10_ob1_eq (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨hReq.symm, hLeq.symm⟩)
      (Or.inr ⟨hw3.symm, hw1.symm⟩) (Or.inr ⟨hw2.symm, hw0.symm⟩)

/-- Graph-theoretic occurrence count of `overlapB1Pattern` in `h.toPhylogeneticNetwork` equals
`countOverlapB1 h`. -/
theorem fringeOccurrenceCount_overlapB1Pattern {n : ℕ} (h : ForwardHistory n) :
    h.toPhylogeneticNetwork.fringeOccurrenceCount overlapB1Pattern = countOverlapB1 h := by
  rw [PhylogeneticNetwork.fringeOccurrenceCount_def, countOverlapB1_def]
  let S_e := Finset.univ.filter fun e : Fin (n - 1) ↦ isOverlapB1 h e = true
  have hcard : (∑ e : Fin (n - 1), if isOverlapB1 h e then 1 else 0) = S_e.card := by simp [S_e]
  rw [hcard]; symm
  refine Finset.card_bij (fun e he ↦ ob1VSet h e (Finset.mem_filter.mp he).2) ?_ ?_ ?_
  · intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    let ho := (Finset.mem_filter.mp he).2
    exact overlapB1_vset_mem_eq h ho (overlapB1_exists_witness ho).choose_spec.choose_spec
  · intro e1 he1 e2 he2 hEq
    have ho1 := (Finset.mem_filter.mp he1).2
    let w1 := overlapB1_exists_witness ho1
    let sp1 := overlapB1_spec_of_eq ho1 w1.choose_spec.choose_spec
    have hmem : ⟨.reticMid e1, ((isTrident_eq_true_iff h e1).mp
        sp1.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1).1⟩ ∈
        ob1VSet h e2 (Finset.mem_filter.mp he2).2 := by
      rw [← hEq]; simp [ob1VSet]
    simp only [ob1VSet, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
      RawVertex.reticMid.injEq, reduceCtorEq, false_or, or_false] at hmem
    exact hmem
  · intro S hS
    obtain ⟨e, ho, heq⟩ := patternOverlapB1_surj h S (Finset.mem_filter.mp hS).2
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩, heq⟩

end OverlapB1Bridge

end Papers.arxiv_2204_07676
