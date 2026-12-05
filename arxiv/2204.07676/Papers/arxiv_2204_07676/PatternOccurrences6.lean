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

public import Papers.arxiv_2204_07676.PatternOccurrences2

/-!
# Occurrence Bridge for Height-`2` Sporadic Pattern `(b-i)`

Proves exact equality between `h.toPhylogeneticNetwork.fringeOccurrenceCount patternB1` and
the forward-history count `countB1 h`.
-/

public section

namespace Papers.arxiv_2204_07676

open Finset PhylogeneticTree ForwardHistory

section PatternB1Bridge

private lemma fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma patternB1_exists_witness {n : ℕ} {h : ForwardHistory n} {e : Fin (n - 1)}
    {side : Fin 2} (hb : isPatternB1On h e side = true) :
    ∃ p0 p1 : Lineage, h.events e = .retic p0 p1 := by
  rw [isPatternB1On_def] at hb
  by_cases ht_b : isTrident h e = true
  · cases hev : h.events e <;> simp [ht_b, hev] at hb
    exact ⟨_, _, rfl⟩
  · rw [Bool.eq_false_iff.mpr ht_b] at hb; simp at hb

private lemma patternB1_spec_of_eq {n : ℕ} {h : ForwardHistory n} {e : Fin (n - 1)}
    {side : Fin 2} {p0 p1 : Lineage} (hb : isPatternB1On h e side = true)
    (hev : h.events e = .retic p0 p1) :
    ∃ (e1 : Fin (n - 1)) (_hbr1 : h.isValidVertex (.branchNode e1) = true) (s1 : LineageSlot),
      isTrident h e = true ∧ p0.1 ≠ p1.1 ∧
      (if side = 0 then p0 else p1) = (e1.val, s1) ∧ (s1 = .b0 ∨ s1 = .b1) ∧
      isExt h (e1.val, if s1 = .b0 then .b1 else .b0) = true ∧ e1.val < e.val := by
  rw [isPatternB1On_def] at hb
  by_cases ht_b : isTrident h e = true
  · rw [ht_b, hev] at hb; dsimp only at hb
    let e1v := (if side = 0 then p0 else p1).1
    let s1 := (if side = 0 then p0 else p1).2
    change (if he1 : e1v < n - 1 then
      decide (p0.1 ≠ p1.1) && (h.events ⟨e1v, he1⟩).isBranch &&
        restExt h ⟨e1v, he1⟩ [s1] else false) = true at hb
    split_ifs at hb with he1lt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    rcases hb with ⟨⟨hne1, hbr1⟩, hre1⟩
    let e1 : Fin (n - 1) := ⟨e1v, he1lt⟩
    have hm : (e1v, s1) ∈ (h.events e).parents := by
      rw [hev]
      rcases fin2_eq_zero_or_one side with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem p0 List.mem_cons_self
    have hs1_out : s1 ∈ (h.events e1).outSlots :=
      decide_eq_true_eq.mp (h.event_parent_validSlot e hm)
    have hpair : (if side = 0 then p0 else p1) = (e1.val, s1) := by ext <;> rfl
    rcases restExt_branch_other hbr1 hs1_out hre1 with ⟨hs1_eq, hiO⟩ | ⟨hs1_eq, hiO⟩
    · refine ⟨e1, hbr1, .b0, ht_b, hne1, ?_, Or.inl rfl, hiO, h.event_parent_lt e hm⟩
      simpa only [hs1_eq] using hpair
    · refine ⟨e1, hbr1, .b1, ht_b, hne1, ?_, Or.inr rfl, hiO, h.event_parent_lt e hm⟩
      simpa only [hs1_eq] using hpair
  · rw [Bool.eq_false_iff.mpr ht_b] at hb; simp at hb

private lemma patternB1_adj_spec {x y : patternB1.Vertex}
    (h : patternB1.digraph.Adj x y) :
    (x = .inl (.inl (.inl (.inr ()))) ∧ (y = .inl (.inr .left) ∨ y = .inr 1)) ∨
    (x = .inl (.inr .left) ∧ (y = .inl (.inr .mid) ∨ y = .inr 0)) ∨
    (x = .inl (.inr .right) ∧ (y = .inl (.inr .mid) ∨ y = .inr 2)) ∨
    (x = .inl (.inr .mid) ∧ y = .inr 3) := by
  revert x y h; decide

private lemma patternB1_vset_mem_eq {n : ℕ} (h : ForwardHistory n) {e : Fin (n - 1)}
    {side : Fin 2} {p0 p1 : Lineage} (hb : isPatternB1On h e side = true)
    (hev : h.events e = .retic p0 p1) :
    let sp := patternB1_spec_of_eq hb hev
    let e1 := sp.choose
    let s1 := sp.choose_spec.choose_spec.choose
    let hsp := sp.choose_spec.choose_spec.choose_spec
    let ht := (isTrident_eq_true_iff h e).mp hsp.1
    h.toPhylogeneticNetwork.IsFringeOccurrence patternB1
      {⟨.branchNode e1, sp.choose_spec.choose⟩,
       ⟨.reticLeft e, ht.1⟩, ⟨.reticRight e, ht.1⟩, ⟨.reticMid e, ht.1⟩,
       ⟨.leaf (extIndexOf h (e1.val, if s1 = .b0 then .b1 else .b0) hsp.2.2.2.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .o0) ht.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .mid) ht.2.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .o1) ht.2.2.2), rfl⟩} := by
  intro sp e1 s1 hsp ht
  have hbr1 := sp.choose_spec.choose
  let bS : Bool := decide (side = 0)
  let sO : LineageSlot := if s1 = .b0 then .b1 else .b0
  let u1 : ForwardVertex h := ⟨.branchNode e1, hbr1⟩
  let uL : ForwardVertex h := if bS then ⟨.reticLeft e, ht.1⟩ else ⟨.reticRight e, ht.1⟩
  let uR : ForwardVertex h := if bS then ⟨.reticRight e, ht.1⟩ else ⟨.reticLeft e, ht.1⟩
  let uM : ForwardVertex h := ⟨.reticMid e, ht.1⟩
  let l0 : ForwardVertex h := ⟨.leaf (extIndexOf h (e.val, .o0) ht.2.1), rfl⟩
  let l1 : ForwardVertex h := ⟨.leaf (extIndexOf h (e.val, .o1) ht.2.2.2), rfl⟩
  let lm : ForwardVertex h := ⟨.leaf (extIndexOf h (e.val, .mid) ht.2.2.1), rfl⟩
  let lO : ForwardVertex h := ⟨.leaf (extIndexOf h (e1.val, sO) hsp.2.2.2.2.1), rfl⟩
  let lL : ForwardVertex h := if bS then l0 else l1
  let lR : ForwardVertex h := if bS then l1 else l0
  let φ : patternB1.Vertex → ForwardVertex h
    | .inl (.inl (.inl (.inl u))) => nomatch u
    | .inl (.inl (.inl (.inr ()))) => u1
    | .inl (.inl (.inr u)) => nomatch u
    | .inl (.inr .left) => uL | .inl (.inr .right) => uR | .inl (.inr .mid) => uM
    | .inr 0 => lL | .inr 1 => lO | .inr 2 => lR | .inr 3 => lm
  let lin : Fin 4 → Lineage
    | 0 => (e.val, if bS then .o0 else .o1)
    | 1 => (e1.val, sO)
    | 2 => (e.val, if bS then .o1 else .o0)
    | 3 => (e.val, .mid)
  have hne_e_val : e1.val ≠ e.val := Nat.ne_of_lt hsp.2.2.2.2.2
  have hlinInj : Function.Injective lin := fun a b hab ↦ by
    cases hbS : bS <;> fin_cases a <;> fin_cases b <;> dsimp only [lin] at hab <;>
      (try simp only [hbS, Bool.false_eq_true, ↓reduceIte] at hab) <;>
      first
      | rfl
      | (injection hab with h1 h2
         first | exact absurd h1 hne_e_val | exact absurd h1.symm hne_e_val |
           exact absurd h2 (by decide))
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_⟩
  · refine injective_of_internal_and_leaves h φ ?_ ?_ lin ?_ hlinInj
    · intro x y hEq
      cases x with
      | inr t1 =>
        cases y with
        | inr t2 =>
          dsimp only [φ, uL, uR, uM] at hEq
          cases t1 <;> cases t2 <;> first
          | rfl | (cases hbS : bS <;>
              simp only [hbS, ↓reduceIte, Bool.false_eq_true] at hEq <;> cases hEq)
        | inl y =>
          cases y with
          | inr y => exact nomatch y
          | inl y =>
            cases y with
            | inl y => exact nomatch y
            | inr _ =>
              dsimp only [φ, u1, uL, uR, uM] at hEq
              cases t1 <;> cases hbS : bS <;>
                simp only [hbS, ↓reduceIte, Bool.false_eq_true] at hEq <;> cases hEq
      | inl x =>
        cases x with
        | inr x => exact nomatch x
        | inl x =>
          cases x with
          | inl x => exact nomatch x
          | inr _ =>
            cases y with
            | inl y =>
              cases y with
              | inr y => exact nomatch y
              | inl y => cases y with | inl y => exact nomatch y | inr _ => rfl
            | inr t2 =>
              dsimp only [φ, u1, uL, uR, uM] at hEq
              cases t2 <;> cases hbS : bS <;>
                simp only [hbS, ↓reduceIte, Bool.false_eq_true] at hEq <;> cases hEq
    · intro x j
      cases x with
      | inr t => cases t <;> cases hbS : bS <;> simp [φ, uL, uR, uM, hbS]
      | inl x =>
        cases x with
        | inr x => exact nomatch x
        | inl x => cases x with | inl x => exact nomatch x | inr _ => simp [φ, u1]
    · intro i; fin_cases i
      · cases hbS : bS <;>
          simp only [φ, lin, lL, l0, l1, hbS, Bool.false_eq_true, ↓reduceIte] <;>
          [exact ⟨ht.2.2.2, trivial⟩; exact ⟨ht.2.1, trivial⟩]
      · exact ⟨hsp.2.2.2.2.1, rfl⟩
      · cases hbS : bS <;>
          simp only [φ, lin, lR, l0, l1, hbS, Bool.false_eq_true, ↓reduceIte] <;>
          [exact ⟨ht.2.1, trivial⟩; exact ⟨ht.2.2.2, trivial⟩]
      · exact ⟨ht.2.2.1, rfl⟩
  · ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨x, rfl⟩
      rcases x with (((x | ⟨⟩) | x) | t) | i
      · exact nomatch x
      · simp [φ, u1]
      · exact nomatch x
      · cases t <;> cases hbS : bS <;> simp [φ, uL, uR, uM, hbS]
      · fin_cases i <;> cases hbS : bS <;> simp [φ, lL, lR, lO, lm, l0, l1, sO, hbS]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨.inl (.inl (.inl (.inr ()))), rfl⟩
      · cases hbS : bS
        · exact ⟨.inl (.inr .right), by simp [φ, uR, hbS]⟩
        · exact ⟨.inl (.inr .left), by simp [φ, uL, hbS]⟩
      · cases hbS : bS
        · exact ⟨.inl (.inr .left), by simp [φ, uL, hbS]⟩
        · exact ⟨.inl (.inr .right), by simp [φ, uR, hbS]⟩
      · exact ⟨.inl (.inr .mid), rfl⟩
      · exact ⟨.inr 1, rfl⟩
      · cases hbS : bS
        · exact ⟨.inr 2, by simp only [φ, lR, l0, hbS, Bool.false_eq_true, ↓reduceIte]⟩
        · exact ⟨.inr 0, by simp only [φ, lL, l0, hbS, ↓reduceIte]⟩
      · exact ⟨.inr 3, rfl⟩
      · cases hbS : bS
        · exact ⟨.inr 0, by simp only [φ, lL, l1, hbS, Bool.false_eq_true, ↓reduceIte]⟩
        · exact ⟨.inr 2, by simp only [φ, lR, l1, hbS, ↓reduceIte]⟩
  · intro x; rcases x with ((x | ⟨⟩) | x) | t
    · exact nomatch x
    · change if false then _ else _; simp only [Bool.false_eq_true, ↓reduceIte]
      exact (isTreeNode_toPhylogeneticNetwork_iff h u1).mpr (Or.inl ⟨e1, rfl⟩)
    · exact nomatch x
    · cases t
      · change if false then _ else _; simp only [Bool.false_eq_true, ↓reduceIte]
        cases hbS : bS <;> simp only [φ, uL, hbS, ↓reduceIte, Bool.false_eq_true]
        · exact (isTreeNode_toPhylogeneticNetwork_iff h _).mpr (Or.inr (Or.inr ⟨e, rfl⟩))
        · exact (isTreeNode_toPhylogeneticNetwork_iff h _).mpr (Or.inr (Or.inl ⟨e, rfl⟩))
      · change if false then _ else _; simp only [Bool.false_eq_true, ↓reduceIte]
        cases hbS : bS <;> simp only [φ, uR, hbS, ↓reduceIte, Bool.false_eq_true]
        · exact (isTreeNode_toPhylogeneticNetwork_iff h _).mpr (Or.inr (Or.inl ⟨e, rfl⟩))
        · exact (isTreeNode_toPhylogeneticNetwork_iff h _).mpr (Or.inr (Or.inr ⟨e, rfl⟩))
      · change if true then _ else _; simp only [↓reduceIte]
        exact (isReticNode_toPhylogeneticNetwork_iff h uM).mpr ⟨e, rfl⟩
  · intro i; fin_cases i
    · cases hbS : bS <;> simp only [φ, lL, hbS, Bool.false_eq_true, ↓reduceIte]
      · exact (isLeaf_toPhylogeneticNetwork_iff' h l1).mpr ⟨_, rfl⟩
      · exact (isLeaf_toPhylogeneticNetwork_iff' h l0).mpr ⟨_, rfl⟩
    · exact (isLeaf_toPhylogeneticNetwork_iff' h lO).mpr ⟨_, rfl⟩
    · cases hbS : bS <;> simp only [φ, lR, hbS, Bool.false_eq_true, ↓reduceIte]
      · exact (isLeaf_toPhylogeneticNetwork_iff' h l0).mpr ⟨_, rfl⟩
      · exact (isLeaf_toPhylogeneticNetwork_iff' h l1).mpr ⟨_, rfl⟩
    · exact (isLeaf_toPhylogeneticNetwork_iff' h lm).mpr ⟨_, rfl⟩
  · intro x y hxy
    rcases patternB1_adj_spec hxy with
      ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
    · refine adj_branchNode_of_consumes h hbr1 ?_
      have hp := hsp.2.2.1
      cases hbS : bS
      · have hne0 : side ≠ 0 := by simpa [bS] using hbS
        simp only [φ, uL, hbS, Bool.false_eq_true, ↓reduceIte]
        have hp' : p1 = (e1.val, s1) := (ite_eq_right hne0).symm.trans hp
        rcases hsp.2.2.2.1 with hs1 | hs1
        · exact Or.inl ⟨p0,
            hev.trans (congrArg (EventRecord.retic p0) (hp'.trans (Prod.ext rfl hs1)))⟩
        · exact Or.inr ⟨p0,
            hev.trans (congrArg (EventRecord.retic p0) (hp'.trans (Prod.ext rfl hs1)))⟩
      · have h0 : side = 0 := by simpa [bS] using hbS
        simp only [φ, uL, hbS, ↓reduceIte]
        have hp' : p0 = (e1.val, s1) := (ite_eq_left h0).symm.trans hp
        rcases hsp.2.2.2.1 with hs1 | hs1
        · exact Or.inl ⟨p1, hev.trans
            (congrArg (fun x ↦ EventRecord.retic x p1) (hp'.trans (Prod.ext rfl hs1)))⟩
        · exact Or.inr ⟨p1, hev.trans
            (congrArg (fun x ↦ EventRecord.retic x p1) (hp'.trans (Prod.ext rfl hs1)))⟩
    · refine adj_branchNode_of_consumes h hbr1 ?_
      have hl : h.consumes (e1.val, sO) (φ (.inr 1)) :=
        extLineages_extIndexOf h (e1.val, sO) hsp.2.2.2.2.1
      rcases hsp.2.2.2.1 with hs1 | hs1
      · have hsO : (e1.val, sO) = (e1.val, .b1) :=
          Prod.ext rfl (by dsimp only [sO]; rw [ite_eq_left (show s1 = .b0 from hs1)])
        exact Or.inr (hsO ▸ hl)
      · have hsO : (e1.val, sO) = (e1.val, .b0) :=
          Prod.ext rfl (by dsimp only [sO]; rw [ite_eq_right (show s1 ≠ .b0 from fun hc ↦ by
            cases (hs1.symm.trans hc))])
        exact Or.inl (hsO ▸ hl)
    · cases hbS : bS <;> simp only [φ, uL, uM, hbS, ↓reduceIte, Bool.false_eq_true]
      · exact adj_reticRight_reticMid h ht.1
      · exact adj_reticLeft_reticMid h ht.1
    · cases hbS : bS <;>
        simp only [φ, uL, lL, l0, l1, hbS, ↓reduceIte, Bool.false_eq_true]
      · exact adj_reticRight_of_consumes h ht.1 (extLineages_extIndexOf h (e.val, .o1) ht.2.2.2)
      · exact adj_reticLeft_of_consumes h ht.1 (extLineages_extIndexOf h (e.val, .o0) ht.2.1)
    · cases hbS : bS <;> simp only [φ, uR, uM, hbS, ↓reduceIte, Bool.false_eq_true]
      · exact adj_reticLeft_reticMid h ht.1
      · exact adj_reticRight_reticMid h ht.1
    · cases hbS : bS <;>
        simp only [φ, uR, lR, l0, l1, hbS, ↓reduceIte, Bool.false_eq_true]
      · exact adj_reticLeft_of_consumes h ht.1 (extLineages_extIndexOf h (e.val, .o0) ht.2.1)
      · exact adj_reticRight_of_consumes h ht.1 (extLineages_extIndexOf h (e.val, .o1) ht.2.2.2)
    · exact adj_reticMid_of_consumes h ht.1 (extLineages_extIndexOf h (e.val, .mid) ht.2.2.1)

private noncomputable def b1VSet {n : ℕ} (h : ForwardHistory n) (e : Fin (n - 1))
    (side : Fin 2) (hb : isPatternB1On h e side = true) : Finset (ForwardVertex h) :=
  let w := patternB1_exists_witness hb
  let sp := patternB1_spec_of_eq hb w.choose_spec.choose_spec
  let e1 := sp.choose
  let s1 := sp.choose_spec.choose_spec.choose
  let hsp := sp.choose_spec.choose_spec.choose_spec
  let ht := (isTrident_eq_true_iff h e).mp hsp.1
  {⟨.branchNode e1, sp.choose_spec.choose⟩,
   ⟨.reticLeft e, ht.1⟩, ⟨.reticRight e, ht.1⟩, ⟨.reticMid e, ht.1⟩,
   ⟨.leaf (extIndexOf h (e1.val, if s1 = .b0 then .b1 else .b0) hsp.2.2.2.2.1), rfl⟩,
   ⟨.leaf (extIndexOf h (e.val, .o0) ht.2.1), rfl⟩,
   ⟨.leaf (extIndexOf h (e.val, .mid) ht.2.2.1), rfl⟩,
   ⟨.leaf (extIndexOf h (e.val, .o1) ht.2.2.2), rfl⟩}

private lemma b1VSet_eq_of_events {n : ℕ} (h : ForwardHistory n) {e e1 : Fin (n - 1)}
    {side : Fin 2} {s1 : LineageSlot} {q0 q1 : Lineage} (hb : isPatternB1On h e side = true)
    (hev : h.events e = .retic q0 q1)
    (hside : (if side = 0 then q0 else q1) = (e1.val, s1))
    (hbr1 : h.isValidVertex (.branchNode e1) = true)
    (ht : isTrident h e = true)
    (hiO : isExt h (e1.val, if s1 = .b0 then .b1 else .b0) = true) :
    b1VSet h e side hb =
      {⟨.branchNode e1, hbr1⟩,
       ⟨.reticLeft e, ((isTrident_eq_true_iff h e).mp ht).1⟩,
       ⟨.reticRight e, ((isTrident_eq_true_iff h e).mp ht).1⟩,
       ⟨.reticMid e, ((isTrident_eq_true_iff h e).mp ht).1⟩,
       ⟨.leaf (extIndexOf h (e1.val, if s1 = .b0 then .b1 else .b0) hiO), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .o0) ((isTrident_eq_true_iff h e).mp ht).2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .mid) ((isTrident_eq_true_iff h e).mp ht).2.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .o1) ((isTrident_eq_true_iff h e).mp ht).2.2.2), rfl⟩} := by
  dsimp only [b1VSet]
  let w := patternB1_exists_witness hb
  let sp := patternB1_spec_of_eq hb w.choose_spec.choose_spec
  rcases EventRecord.retic.inj (w.choose_spec.choose_spec.symm.trans hev) with ⟨hq0, hq1⟩
  have hp_eq : (if side = 0 then w.choose else w.choose_spec.choose) = (e1.val, s1) := by
    rcases fin2_eq_zero_or_one side with rfl | rfl
    · simp only [↓reduceIte] at hside ⊢; exact hq0.trans hside
    · simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at hside ⊢; exact hq1.trans hside
  have hp_sp := sp.choose_spec.choose_spec.choose_spec.2.2.1.symm.trans hp_eq
  have he1eq : sp.choose = e1 := Fin.ext (congrArg Prod.fst hp_sp)
  have hs1eq : sp.choose_spec.choose_spec.choose = s1 := congrArg Prod.snd hp_sp
  have hEqFun : ∀ {e1' : Fin (n - 1)} {s1' : LineageSlot}, e1' = e1 → s1' = s1 →
      ∀ {hbr1' : h.isValidVertex (.branchNode e1') = true} {ht' : isTrident h e = true}
        {hiO' : isExt h (e1'.val, if s1' = .b0 then .b1 else .b0) = true},
        ({⟨.branchNode e1', hbr1'⟩,
          ⟨.reticLeft e, ((isTrident_eq_true_iff h e).mp ht').1⟩,
          ⟨.reticRight e, ((isTrident_eq_true_iff h e).mp ht').1⟩,
          ⟨.reticMid e, ((isTrident_eq_true_iff h e).mp ht').1⟩,
          ⟨.leaf (extIndexOf h (e1'.val, if s1' = .b0 then .b1 else .b0) hiO'), rfl⟩,
          ⟨.leaf (extIndexOf h (e.val, .o0) ((isTrident_eq_true_iff h e).mp ht').2.1), rfl⟩,
          ⟨.leaf (extIndexOf h (e.val, .mid) ((isTrident_eq_true_iff h e).mp ht').2.2.1), rfl⟩,
          ⟨.leaf (extIndexOf h (e.val, .o1) ((isTrident_eq_true_iff h e).mp ht').2.2.2), rfl⟩} :
            Finset (ForwardVertex h)) =
        {⟨.branchNode e1, hbr1⟩,
         ⟨.reticLeft e, ((isTrident_eq_true_iff h e).mp ht).1⟩,
         ⟨.reticRight e, ((isTrident_eq_true_iff h e).mp ht).1⟩,
         ⟨.reticMid e, ((isTrident_eq_true_iff h e).mp ht).1⟩,
         ⟨.leaf (extIndexOf h (e1.val, if s1 = .b0 then .b1 else .b0) hiO), rfl⟩,
         ⟨.leaf (extIndexOf h (e.val, .o0) ((isTrident_eq_true_iff h e).mp ht).2.1), rfl⟩,
         ⟨.leaf (extIndexOf h (e.val, .mid) ((isTrident_eq_true_iff h e).mp ht).2.2.1), rfl⟩,
         ⟨.leaf (extIndexOf h (e.val, .o1) ((isTrident_eq_true_iff h e).mp ht).2.2.2), rfl⟩} := by
    intro e1' s1' he1' hs1' _ _ _; subst he1' hs1'; rfl
  exact hEqFun he1eq hs1eq (ht' := sp.choose_spec.choose_spec.choose_spec.1)

private lemma finset4_b1_tail {α : Type*} [DecidableEq α] (a b c d : α)
    {x y : α} (h : (x = b ∧ y = d) ∨ (x = d ∧ y = b)) :
    ({x, a, y, c} : Finset α) = {a, b, c, d} := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [Finset.insert_comm x a]; exact congrArg _ (congrArg _ (Finset.pair_comm y c))
  · rw [Finset.insert_comm x a, Finset.insert_comm x y, Finset.pair_comm x c]

private lemma finset8_b1_eq {α : Type*} [DecidableEq α]
    {a b1 b2 b3 c0 c1 c2 c3 b1' b2' c0' c1' c2' c3' : α}
    (hb : (b1 = b1' ∧ b2 = b2') ∨ (b1 = b2' ∧ b2 = b1'))
    (hc : (c0' = c0 ∧ c2' = c2) ∨ (c0' = c2 ∧ c2' = c0)) (hc1 : c1' = c1) (hc3 : c3' = c3) :
    ({a, b1, b2, b3, c1, c0, c3, c2} : Finset α) = {a, b1', b2', b3, c0', c1', c2', c3'} := by
  subst hc1 hc3
  have htail : ({c1', c0, c3', c2} : Finset α) = {c0', c1', c2', c3'} :=
    (finset4_b1_tail c1' c0 c3' c2 hc).symm
  rw [congrArg (insert a)
    (congrArg (insert b1) (congrArg (insert b2) (congrArg (insert b3) htail)))]
  rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact congrArg (insert a) (Finset.insert_comm _ _ _)

private lemma patternB1_surj {n : ℕ} (h : ForwardHistory n) (S : Finset (ForwardVertex h))
    (hS : h.toPhylogeneticNetwork.IsFringeOccurrence patternB1 S) :
    ∃ (e : Fin (n - 1)) (side : Fin 2) (hb : isPatternB1On h e side = true),
      b1VSet h e side hb = S := by
  obtain ⟨φ, hinj, himg, hint, hleaf, hadj⟩ :=
    (PhylogeneticNetwork.isFringeOccurrence_iff _ _ _).mp hS
  let u1 := φ (.inl (.inl (.inl (.inr ()))))
  let uL := φ (.inl (.inr .left))
  let uR := φ (.inl (.inr .right))
  let uM := φ (.inl (.inr .mid))
  let w0 := φ (.inr 0); let w1 := φ (.inr 1); let w2 := φ (.inr 2); let w3 := φ (.inr 3)
  have hu1 := isTreeNode_of_fringe_hint hint (.inl (.inl (.inr ()))) rfl
  have hL := isTreeNode_of_fringe_hint hint (.inr .left) rfl
  have hR := isTreeNode_of_fringe_hint hint (.inr .right) rfl
  have hM := isReticNode_of_fringe_hint hint (.inr .mid) rfl
  have hneLR : uL ≠ uR := fun hc ↦ by cases hinj hc
  have hneLw1 : uL ≠ w1 := fun hc ↦ by cases hinj hc
  have hnrL : ¬ h.toPhylogeneticNetwork.IsReticNode uL := isTreeNode_not_isReticNode h hL
  obtain ⟨e, he, hMeq, hLR⟩ := reticMid_parents_of_adj h hM hL hR hneLR
    (hadj _ _ (by decide)) (hadj _ _ (by decide))
  obtain ⟨e1, he1, s1, hu1eq, hcons1, hs1, hre1, hiO, hw1⟩ :=
    upper_branch_of_child_and_leaf h hu1 hneLw1 (hadj _ _ (by decide))
      (hadj _ _ (by decide)) hnrL (hleaf 1)
  change uM = _ at hMeq
  change (uL = _ ∧ uR = _) ∨ (uL = _ ∧ uR = _) at hLR
  change u1 = _ at hu1eq
  have h0 : h.toPhylogeneticNetwork.digraph.Adj uL w0 := hadj _ _ (by decide)
  have h2 : h.toPhylogeneticNetwork.digraph.Adj uR w2 := hadj _ _ (by decide)
  have hm : h.toPhylogeneticNetwork.digraph.Adj uM w3 := hadj _ _ (by decide)
  have himg_eq : Finset.univ.image φ = {u1, uL, uR, uM, w0, w1, w2, w3} := by
    ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨x, rfl⟩
      rcases x with (((x | ⟨⟩) | x) | t) | i
      · exact nomatch x
      · simp [u1]
      · exact nomatch x
      · cases t <;> simp [uL, uR, uM]
      · fin_cases i <;> simp [w0, w1, w2, w3]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨.inl (.inl (.inl (.inr ()))), rfl⟩
      · exact ⟨.inl (.inr .left), rfl⟩
      · exact ⟨.inl (.inr .right), rfl⟩
      · exact ⟨.inl (.inr .mid), rfl⟩
      · exact ⟨.inr 0, rfl⟩
      · exact ⟨.inr 1, rfl⟩
      · exact ⟨.inr 2, rfl⟩
      · exact ⟨.inr 3, rfl⟩
  have huniq_other : ∀ {q : Lineage} (hq : h.consumes q uR), q.1 ≠ e1.val := by
    intro q hq heq
    have hm_e : q ∈ (h.events e).parents := by
      rcases hLR with ⟨_, hReq⟩ | ⟨_, hReq⟩ <;> rw [hReq] at hq
      · rcases hq with ⟨p0, hp0⟩; rw [hp0]; exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases hq with ⟨p1, hp1⟩; rw [hp1]; exact List.mem_cons_self
    have hvs : q.2 ∈ (h.events e1).outSlots := by
      have h' := decide_eq_true_eq.mp (h.event_parent_validSlot e hm_e)
      rwa [show (⟨q.1, _⟩ : Fin (n - 1)) = e1 from Fin.ext heq] at h'
    have hs_cases : q.2 = .b0 ∨ q.2 = .b1 := by
      cases hev1 : h.events e1 <;> rw [hev1] at hvs
      · change q.2 ∈ [.b0, .b1] at hvs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hvs; exact hvs
      · change q.2 ∈ [.b0, .b1] at hvs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hvs; exact hvs
      · change (h.events e1).isBranch = true at he1
        rw [hev1, EventRecord.isBranch_retic] at he1; cases he1
    have hqeq : q = (e1.val, s1) ∨ q = (e1.val, if s1 = .b0 then .b1 else .b0) := by
      rcases hs_cases with hs | hs <;> rcases hs1 with rfl | rfl <;>
        first | exact Or.inl (Prod.ext heq hs) | exact Or.inr (Prod.ext heq hs)
    rcases hqeq with hq1 | hq1
    · rw [hq1] at hq
      obtain ⟨_, _, huniq⟩ := h.lineage_unique_consumer e1 s1
        (EventRecord.validSlot_of_isBranch he1 (by rcases hs1 with rfl | rfl <;> simp))
      exact hneLR ((huniq uL hcons1).trans (huniq uR hq).symm)
    · rw [hq1] at hq
      obtain ⟨_, _, huniq⟩ := h.lineage_unique_consumer e1 (if s1 = .b0 then .b1 else .b0)
        (EventRecord.validSlot_of_isBranch he1 (by rcases hs1 with rfl | rfl <;> simp))
      have hcw1 : h.consumes (e1.val, if s1 = .b0 then .b1 else .b0) w1 := by
        rw [hw1]; exact extLineages_extIndexOf h _ hiO
      have hnw1 : uR ≠ w1 := fun hc ↦ by cases hinj hc
      exact hnw1 ((huniq uR hq).trans (huniq w1 hcw1).symm)
  rcases hLR with ⟨hLeq, hReq⟩ | ⟨hLeq, hReq⟩
  · rw [hLeq] at h0 hcons1; rw [hMeq] at hm; rw [hReq] at h2
    obtain ⟨ht, hw0, hwm, hw2⟩ :=
      isTrident_of_reticMid_three_leaves h he h0 hm h2 (hleaf 0) (hleaf 3) (hleaf 2)
    rcases hcons1 with ⟨q1, hev_e⟩
    have hq1_cons : h.consumes q1 uR := by rw [hReq]; exact ⟨(e1.val, s1), hev_e⟩
    have hne_q1 : e1.val ≠ q1.1 := fun hc ↦ huniq_other hq1_cons hc.symm
    have hb1 : isPatternB1On h e 0 = true := by
      rw [isPatternB1On_def, ht, hev_e]
      simp only [↓reduceIte, e1.isLt, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hne_q1, he1⟩, hre1⟩
    refine ⟨e, 0, hb1, ?_⟩
    rw [b1VSet_eq_of_events h hb1 hev_e rfl he1 ht hiO, ← himg, himg_eq, hu1eq, hMeq]
    exact finset8_b1_eq (Or.inl ⟨hLeq.symm, hReq.symm⟩) (Or.inl ⟨hw0, hw2⟩) hw1 hwm
  · rw [hReq] at h2; rw [hMeq] at hm; rw [hLeq] at h0 hcons1
    obtain ⟨ht, hw2, hwm, hw0⟩ :=
      isTrident_of_reticMid_three_leaves h he h2 hm h0 (hleaf 2) (hleaf 3) (hleaf 0)
    rcases hcons1 with ⟨q0, hev_e⟩
    have hq0_cons : h.consumes q0 uR := by rw [hReq]; exact ⟨(e1.val, s1), hev_e⟩
    have hne_q0 : q0.1 ≠ e1.val := huniq_other hq0_cons
    have hb1 : isPatternB1On h e 1 = true := by
      rw [isPatternB1On_def, ht, hev_e]
      simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, e1.isLt, ↓reduceDIte,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hne_q0, he1⟩, hre1⟩
    refine ⟨e, 1, hb1, ?_⟩
    rw [b1VSet_eq_of_events h hb1 hev_e rfl he1 ht hiO, ← himg, himg_eq, hu1eq, hMeq]
    exact finset8_b1_eq (Or.inr ⟨hReq.symm, hLeq.symm⟩) (Or.inr ⟨hw0, hw2⟩) hw1 hwm

/-- Graph-theoretic occurrence count of `patternB1` in `h.toPhylogeneticNetwork` equals
`countB1 h`. -/
theorem fringeOccurrenceCount_patternB1 {n : ℕ} (h : ForwardHistory n) :
    h.toPhylogeneticNetwork.fringeOccurrenceCount patternB1 = countB1 h := by
  rw [PhylogeneticNetwork.fringeOccurrenceCount_def, countB1_def]
  let S_p := Finset.univ.filter fun x : Fin (n - 1) × Fin 2 ↦ isPatternB1On h x.1 x.2 = true
  have hcard : (∑ e : Fin (n - 1),
      ((if isPatternB1On h e 0 then 1 else 0) + if isPatternB1On h e 1 then 1 else 0)) =
      S_p.card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun e _ ↦
      (Fin.sum_univ_two (fun j : Fin 2 ↦ if isPatternB1On h e j = true then 1 else 0)).symm
  rw [hcard]; symm
  refine Finset.card_bij (fun x hx ↦ b1VSet h x.1 x.2 (Finset.mem_filter.mp hx).2) ?_ ?_ ?_
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    let hb := (Finset.mem_filter.mp hx).2
    exact patternB1_vset_mem_eq h hb (patternB1_exists_witness hb).choose_spec.choose_spec
  · intro x1 hx1 x2 hx2 hEq
    rcases x1 with ⟨e1, sA⟩; rcases x2 with ⟨e2, sB⟩
    have hb1 := (Finset.mem_filter.mp hx1).2
    have hb2 := (Finset.mem_filter.mp hx2).2
    let w1 := patternB1_exists_witness hb1
    let sp1 := patternB1_spec_of_eq hb1 w1.choose_spec.choose_spec
    let w2 := patternB1_exists_witness hb2
    let sp2 := patternB1_spec_of_eq hb2 w2.choose_spec.choose_spec
    have hmemM : ⟨.reticMid e1, ((isTrident_eq_true_iff h e1).mp
        sp1.choose_spec.choose_spec.choose_spec.1).1⟩ ∈ b1VSet h e2 sB hb2 := by
      rw [← hEq]; simp [b1VSet]
    simp only [b1VSet, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
      RawVertex.reticMid.injEq, reduceCtorEq, false_or, or_false] at hmemM
    subst hmemM
    have hmemB : ⟨.branchNode sp1.choose, sp1.choose_spec.choose⟩ ∈ b1VSet h e1 sB hb2 := by
      rw [← hEq]; simp [b1VSet]
    simp only [b1VSet, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
      RawVertex.branchNode.injEq, reduceCtorEq, or_false] at hmemB
    rcases EventRecord.retic.inj
      (w1.choose_spec.choose_spec.symm.trans w2.choose_spec.choose_spec) with ⟨hp0, hp1⟩
    have hsp1 := sp1.choose_spec.choose_spec.choose_spec
    have hsp2 := sp2.choose_spec.choose_spec.choose_spec
    rcases fin2_eq_zero_or_one sA with rfl | rfl <;> rcases fin2_eq_zero_or_one sB with rfl | rfl
    · rfl
    · exfalso
      have h0 := congrArg Prod.fst hsp1.2.2.1
      have h1 := congrArg Prod.fst hsp2.2.2.1
      simp only [↓reduceIte] at h0
      simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at h1
      exact hsp1.2.1 (h0.trans (congrArg Fin.val hmemB |>.trans
        (h1.symm.trans (congrArg Prod.fst hp1.symm))))
    · exfalso
      have h1 := congrArg Prod.fst hsp1.2.2.1
      have h0 := congrArg Prod.fst hsp2.2.2.1
      simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at h1
      simp only [↓reduceIte] at h0
      exact hsp1.2.1 ((congrArg Prod.fst hp0).trans (h0.trans
        (congrArg Fin.val hmemB.symm |>.trans h1.symm)))
    · rfl
  · intro S hS
    obtain ⟨e, side, hb, heq⟩ := patternB1_surj h S (Finset.mem_filter.mp hS).2
    exact ⟨(e, side), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, heq⟩

end PatternB1Bridge

end Papers.arxiv_2204_07676
