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
# Occurrence Bridge for Height-`2` Frequent Pattern `(c-i)`

Proves exact equality between `h.toPhylogeneticNetwork.fringeOccurrenceCount patternC1` and
the forward-history count `countC1 h`.
-/

public section

namespace Papers.arxiv_2204_07676

open Finset PhylogeneticTree ForwardHistory

section PatternC1Bridge

private lemma fin2_eq_zero_or_one_c1 (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma patternC1_exists_witness {n : ℕ} {h : ForwardHistory n} {e : Fin (n - 1)}
    {side : Fin 2} (hb : isPatternC1On h e side = true) :
    ∃ p0 p1 : Lineage, h.events e = .retic p0 p1 := by
  rw [isPatternC1On_def] at hb
  by_cases ht_b : isTrident h e = true
  · cases hev : h.events e <;> simp [ht_b, hev] at hb
    exact ⟨_, _, rfl⟩
  · rw [Bool.eq_false_iff.mpr ht_b] at hb; simp at hb

private lemma patternC1_spec_of_eq {n : ℕ} {h : ForwardHistory n} {e : Fin (n - 1)}
    {side : Fin 2} {p0 p1 : Lineage} (hb : isPatternC1On h e side = true)
    (hev : h.events e = .retic p0 p1) :
    ∃ (e1 : Fin (n - 1)) (_hr1 : h.isValidVertex (.reticMid e1) = true) (s1 : LineageSlot),
      isTrident h e = true ∧ p0.1 ≠ p1.1 ∧
      (if side = 0 then p0 else p1) = (e1.val, s1) ∧ (s1 = .o0 ∨ s1 = .o1) ∧
      isExt h (e1.val, if s1 = .o0 then .o1 else .o0) = true ∧
      isExt h (e1.val, .mid) = true ∧ e1.val < e.val := by
  rw [isPatternC1On_def] at hb
  by_cases ht_b : isTrident h e = true
  · rw [ht_b, hev] at hb; dsimp only at hb
    let e1v := (if side = 0 then p0 else p1).1
    let s1 := (if side = 0 then p0 else p1).2
    change (if he1 : e1v < n - 1 then
      decide (p0.1 ≠ p1.1) && (h.events ⟨e1v, he1⟩).isRetic &&
        s1.isOuter && restExt h ⟨e1v, he1⟩ [s1] else false) = true at hb
    split_ifs at hb with he1lt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    rcases hb with ⟨⟨⟨hne1, hr1⟩, hsO⟩, hre1⟩
    let e1 : Fin (n - 1) := ⟨e1v, he1lt⟩
    have hm : (e1v, s1) ∈ (h.events e).parents := by
      rw [hev]
      rcases fin2_eq_zero_or_one_c1 side with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem p0 List.mem_cons_self
    have hpair : (if side = 0 then p0 else p1) = (e1.val, s1) := by ext <;> rfl
    rcases slot_eq_o0_or_o1_of_isOuter hsO with hs1 | hs1
    · rw [hs1] at hre1
      obtain ⟨hmid, hiO⟩ := (restExt_retic_o0_iff hr1).mp hre1
      refine ⟨e1, hr1, .o0, ht_b, hne1, ?_, Or.inl rfl, hiO, hmid, h.event_parent_lt e hm⟩
      simpa only [hs1] using hpair
    · rw [hs1] at hre1
      obtain ⟨hmid, hiO⟩ := (restExt_retic_o1_iff hr1).mp hre1
      refine ⟨e1, hr1, .o1, ht_b, hne1, ?_, Or.inr rfl, hiO, hmid, h.event_parent_lt e hm⟩
      simpa only [hs1] using hpair
  · rw [Bool.eq_false_iff.mpr ht_b] at hb; simp at hb

private lemma patternC1_adj_spec {x y : patternC1.Vertex}
    (h : patternC1.digraph.Adj x y) :
    (x = .inl (.inl (.inl (.inr .left))) ∧
      (y = .inl (.inl (.inl (.inr .mid))) ∨ y = .inl (.inr .left))) ∨
    (x = .inl (.inl (.inl (.inr .right))) ∧
      (y = .inl (.inl (.inl (.inr .mid))) ∨ y = .inr 1)) ∨
    (x = .inl (.inl (.inl (.inr .mid))) ∧ y = .inr 2) ∨
    (x = .inl (.inr .left) ∧ (y = .inl (.inr .mid) ∨ y = .inr 0)) ∨
    (x = .inl (.inr .right) ∧ (y = .inl (.inr .mid) ∨ y = .inr 3)) ∨
    (x = .inl (.inr .mid) ∧ y = .inr 4) := by
  revert x y h; decide

private lemma reticTriple_ne_of_rank_ne_c1 {n : ℕ} {h : ForwardHistory n} {e1 e : Fin (n - 1)}
    (hne : e1 ≠ e) (v1 v2 : ForwardVertex h)
    (h1 : v1.1 = .reticLeft e1 ∨ v1.1 = .reticRight e1 ∨ v1.1 = .reticMid e1)
    (h2 : v2.1 = .reticLeft e ∨ v2.1 = .reticRight e ∨ v2.1 = .reticMid e) :
    v1.1 ≠ v2.1 := by
  intro hEq
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
    rw [h1, h2] at hEq
  · exact hne (RawVertex.reticLeft.inj hEq)
  · cases hEq
  · cases hEq
  · cases hEq
  · exact hne (RawVertex.reticRight.inj hEq)
  · cases hEq
  · cases hEq
  · cases hEq
  · exact hne (RawVertex.reticMid.inj hEq)

private lemma patternC1_vset_mem_eq {n : ℕ} (h : ForwardHistory n) {e : Fin (n - 1)}
    {side : Fin 2} {p0 p1 : Lineage} (hb : isPatternC1On h e side = true)
    (hev : h.events e = .retic p0 p1) :
    let sp := patternC1_spec_of_eq hb hev
    let e1 := sp.choose
    let s1 := sp.choose_spec.choose_spec.choose
    let hsp := sp.choose_spec.choose_spec.choose_spec
    let ht := (isTrident_eq_true_iff h e).mp hsp.1
    h.toPhylogeneticNetwork.IsFringeOccurrence patternC1
      {⟨.reticLeft e1, sp.choose_spec.choose⟩, ⟨.reticRight e1, sp.choose_spec.choose⟩,
       ⟨.reticMid e1, sp.choose_spec.choose⟩,
       ⟨.reticLeft e, ht.1⟩, ⟨.reticRight e, ht.1⟩, ⟨.reticMid e, ht.1⟩,
       ⟨.leaf (extIndexOf h (e1.val, if s1 = .o0 then .o1 else .o0) hsp.2.2.2.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e1.val, .mid) hsp.2.2.2.2.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .o0) ht.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .mid) ht.2.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .o1) ht.2.2.2), rfl⟩} := by
  intro sp e1 s1 hsp ht
  have hr1 := sp.choose_spec.choose
  let bS : Bool := decide (side = 0)
  let bS1 : Bool := decide (s1 = .o0)
  let sO : LineageSlot := if s1 = .o0 then .o1 else .o0
  let uL1 : ForwardVertex h :=
    if bS1 then ⟨.reticLeft e1, hr1⟩ else ⟨.reticRight e1, hr1⟩
  let uR1 : ForwardVertex h :=
    if bS1 then ⟨.reticRight e1, hr1⟩ else ⟨.reticLeft e1, hr1⟩
  let uM1 : ForwardVertex h := ⟨.reticMid e1, hr1⟩
  let uL : ForwardVertex h := if bS then ⟨.reticLeft e, ht.1⟩ else ⟨.reticRight e, ht.1⟩
  let uR : ForwardVertex h := if bS then ⟨.reticRight e, ht.1⟩ else ⟨.reticLeft e, ht.1⟩
  let uM : ForwardVertex h := ⟨.reticMid e, ht.1⟩
  let l0 : ForwardVertex h := ⟨.leaf (extIndexOf h (e.val, .o0) ht.2.1), rfl⟩
  let l1 : ForwardVertex h := ⟨.leaf (extIndexOf h (e.val, .o1) ht.2.2.2), rfl⟩
  let lm : ForwardVertex h := ⟨.leaf (extIndexOf h (e.val, .mid) ht.2.2.1), rfl⟩
  let lO1 : ForwardVertex h := ⟨.leaf (extIndexOf h (e1.val, sO) hsp.2.2.2.2.1), rfl⟩
  let lM1 : ForwardVertex h := ⟨.leaf (extIndexOf h (e1.val, .mid) hsp.2.2.2.2.2.1), rfl⟩
  let lL : ForwardVertex h := if bS then l0 else l1
  let lR : ForwardVertex h := if bS then l1 else l0
  let φ : patternC1.Vertex → ForwardVertex h
    | .inl (.inl (.inl (.inl u))) => nomatch u
    | .inl (.inl (.inl (.inr .left))) => uL1
    | .inl (.inl (.inl (.inr .right))) => uR1
    | .inl (.inl (.inl (.inr .mid))) => uM1
    | .inl (.inl (.inr u)) => nomatch u
    | .inl (.inr .left) => uL | .inl (.inr .right) => uR | .inl (.inr .mid) => uM
    | .inr 0 => lL | .inr 1 => lO1 | .inr 2 => lM1 | .inr 3 => lR | .inr 4 => lm
  let lin : Fin 5 → Lineage
    | 0 => (e.val, if bS then .o0 else .o1)
    | 1 => (e1.val, sO)
    | 2 => (e1.val, .mid)
    | 3 => (e.val, if bS then .o1 else .o0)
    | 4 => (e.val, .mid)
  have hne_e_val : e1.val ≠ e.val := Nat.ne_of_lt hsp.2.2.2.2.2.2
  have hne_e : e1 ≠ e := fun hc ↦ hne_e_val (congrArg Fin.val hc)
  have hne_sO : sO ≠ .mid := by
    cases hbS1 : bS1
    · have hs1' : s1 ≠ .o0 := by simpa [bS1] using hbS1
      simp only [sO, ite_eq_right hs1']; decide
    · have hs1' : s1 = .o0 := by simpa [bS1] using hbS1
      simp only [sO, ite_eq_left hs1']; decide
  have hlinInj : Function.Injective lin := fun a b hab ↦ by
    cases hbS : bS <;> fin_cases a <;> fin_cases b <;> dsimp only [lin] at hab <;>
      (try simp only [hbS, Bool.false_eq_true, ↓reduceIte] at hab) <;>
      first
      | rfl
      | (injection hab with h1 h2
         first | exact absurd h1 hne_e_val | exact absurd h1.symm hne_e_val |
           exact absurd h2 hne_sO | exact absurd h2.symm hne_sO | exact absurd h2 (by decide))
  have hmem1 : ∀ t1 : ReticTriple,
      (φ (.inl (.inl (.inl (.inr t1))))).1 = .reticLeft e1 ∨
      (φ (.inl (.inl (.inl (.inr t1))))).1 = .reticRight e1 ∨
      (φ (.inl (.inl (.inl (.inr t1))))).1 = .reticMid e1 := fun t1 ↦ by
    dsimp only [φ, uL1, uR1, uM1]; cases t1 <;> split_ifs <;> simp
  have hmem2 : ∀ t2 : ReticTriple,
      (φ (.inl (.inr t2))).1 = .reticLeft e ∨
      (φ (.inl (.inr t2))).1 = .reticRight e ∨
      (φ (.inl (.inr t2))).1 = .reticMid e := fun t2 ↦ by
    dsimp only [φ, uL, uR, uM]; cases t2 <;> split_ifs <;> simp
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_⟩
  · refine injective_of_internal_and_leaves h φ ?_ ?_ lin ?_ hlinInj
    · intro x y hEq
      cases x with
      | inr t1 =>
        cases y with
        | inr t2 =>
          dsimp only [φ, uL, uR, uM] at hEq
          cases t1 <;> cases t2 <;> first
          | rfl
          | (cases hbS : bS <;>
              simp only [hbS, ↓reduceIte, Bool.false_eq_true] at hEq <;> cases hEq)
        | inl y =>
          cases y with
          | inr y => exact nomatch y
          | inl y =>
            cases y with
            | inl y => exact nomatch y
            | inr t2 =>
              exact absurd hEq.symm
                (reticTriple_ne_of_rank_ne_c1 hne_e _ _ (hmem1 t2) (hmem2 t1))
      | inl x =>
        cases x with
        | inr x => exact nomatch x
        | inl x =>
          cases x with
          | inl x => exact nomatch x
          | inr t1 =>
            cases y with
            | inl y =>
              cases y with
              | inr y => exact nomatch y
              | inl y =>
                cases y with
                | inl y => exact nomatch y
                | inr t2 =>
                  dsimp only [φ, uL1, uR1, uM1] at hEq
                  cases t1 <;> cases t2 <;> first
                  | rfl
                  | (cases hbS1 : bS1 <;>
                      simp only [hbS1, ↓reduceIte, Bool.false_eq_true] at hEq <;> cases hEq)
            | inr t2 =>
              exact absurd hEq
                (reticTriple_ne_of_rank_ne_c1 hne_e _ _ (hmem1 t1) (hmem2 t2))
    · intro x j
      cases x with
      | inr t => cases t <;> cases hbS : bS <;> simp [φ, uL, uR, uM, hbS]
      | inl x =>
        cases x with
        | inr x => exact nomatch x
        | inl x =>
          cases x with
          | inl x => exact nomatch x
          | inr t => cases t <;> cases hbS1 : bS1 <;> simp [φ, uL1, uR1, uM1, hbS1]
    · intro i; fin_cases i
      · cases hbS : bS <;>
          simp only [φ, lin, lL, l0, l1, hbS, Bool.false_eq_true, ↓reduceIte] <;>
          [exact ⟨ht.2.2.2, trivial⟩; exact ⟨ht.2.1, trivial⟩]
      · exact ⟨hsp.2.2.2.2.1, rfl⟩
      · exact ⟨hsp.2.2.2.2.2.1, rfl⟩
      · cases hbS : bS <;>
          simp only [φ, lin, lR, l0, l1, hbS, Bool.false_eq_true, ↓reduceIte] <;>
          [exact ⟨ht.2.1, trivial⟩; exact ⟨ht.2.2.2, trivial⟩]
      · exact ⟨ht.2.2.1, rfl⟩
  · ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨x, rfl⟩
      rcases x with (((x | t) | x) | t) | i
      · exact nomatch x
      · cases t <;> cases hbS1 : bS1 <;> simp [φ, uL1, uR1, uM1, hbS1]
      · exact nomatch x
      · cases t <;> cases hbS : bS <;> simp [φ, uL, uR, uM, hbS]
      · fin_cases i <;> cases hbS : bS <;> simp [φ, lL, lR, lO1, lM1, lm, l0, l1, sO, hbS]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · cases hbS1 : bS1
        · exact ⟨.inl (.inl (.inl (.inr .right))), by simp [φ, uR1, hbS1]⟩
        · exact ⟨.inl (.inl (.inl (.inr .left))), by simp [φ, uL1, hbS1]⟩
      · cases hbS1 : bS1
        · exact ⟨.inl (.inl (.inl (.inr .left))), by simp [φ, uL1, hbS1]⟩
        · exact ⟨.inl (.inl (.inl (.inr .right))), by simp [φ, uR1, hbS1]⟩
      · exact ⟨.inl (.inl (.inl (.inr .mid))), rfl⟩
      · cases hbS : bS
        · exact ⟨.inl (.inr .right), by simp [φ, uR, hbS]⟩
        · exact ⟨.inl (.inr .left), by simp [φ, uL, hbS]⟩
      · cases hbS : bS
        · exact ⟨.inl (.inr .left), by simp [φ, uL, hbS]⟩
        · exact ⟨.inl (.inr .right), by simp [φ, uR, hbS]⟩
      · exact ⟨.inl (.inr .mid), rfl⟩
      · exact ⟨.inr 1, rfl⟩
      · exact ⟨.inr 2, rfl⟩
      · cases hbS : bS
        · exact ⟨.inr 3, by simp only [φ, lR, l0, hbS, Bool.false_eq_true, ↓reduceIte]⟩
        · exact ⟨.inr 0, by simp only [φ, lL, l0, hbS, ↓reduceIte]⟩
      · exact ⟨.inr 4, rfl⟩
      · cases hbS : bS
        · exact ⟨.inr 0, by simp only [φ, lL, l1, hbS, Bool.false_eq_true, ↓reduceIte]⟩
        · exact ⟨.inr 3, by simp only [φ, lR, l1, hbS, ↓reduceIte]⟩
  · intro x; rcases x with ((x | t) | x) | t
    · exact nomatch x
    · cases t
      · change if false then _ else _; simp only [Bool.false_eq_true, ↓reduceIte]
        cases hbS1 : bS1 <;> simp only [φ, uL1, hbS1, ↓reduceIte, Bool.false_eq_true]
        · exact (isTreeNode_toPhylogeneticNetwork_iff h _).mpr (Or.inr (Or.inr ⟨e1, rfl⟩))
        · exact (isTreeNode_toPhylogeneticNetwork_iff h _).mpr (Or.inr (Or.inl ⟨e1, rfl⟩))
      · change if false then _ else _; simp only [Bool.false_eq_true, ↓reduceIte]
        cases hbS1 : bS1 <;> simp only [φ, uR1, hbS1, ↓reduceIte, Bool.false_eq_true]
        · exact (isTreeNode_toPhylogeneticNetwork_iff h _).mpr (Or.inr (Or.inl ⟨e1, rfl⟩))
        · exact (isTreeNode_toPhylogeneticNetwork_iff h _).mpr (Or.inr (Or.inr ⟨e1, rfl⟩))
      · change if true then _ else _; simp only [↓reduceIte]
        exact (isReticNode_toPhylogeneticNetwork_iff h uM1).mpr ⟨e1, rfl⟩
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
    · exact (isLeaf_toPhylogeneticNetwork_iff' h lO1).mpr ⟨_, rfl⟩
    · exact (isLeaf_toPhylogeneticNetwork_iff' h lM1).mpr ⟨_, rfl⟩
    · cases hbS : bS <;> simp only [φ, lR, hbS, Bool.false_eq_true, ↓reduceIte]
      · exact (isLeaf_toPhylogeneticNetwork_iff' h l0).mpr ⟨_, rfl⟩
      · exact (isLeaf_toPhylogeneticNetwork_iff' h l1).mpr ⟨_, rfl⟩
    · exact (isLeaf_toPhylogeneticNetwork_iff' h lm).mpr ⟨_, rfl⟩
  · intro x y hxy
    rcases patternC1_adj_spec hxy with
      ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
    · cases hbS1 : bS1 <;> simp only [φ, uL1, uM1, hbS1, ↓reduceIte, Bool.false_eq_true]
      · exact adj_reticRight_reticMid h hr1
      · exact adj_reticLeft_reticMid h hr1
    · have hp := hsp.2.2.1
      have hs1_bS1 : ∀ {b : Bool}, bS1 = b → s1 = (if b then .o0 else .o1) := by
        intro b hb1
        cases b
        · have hs1' : s1 ≠ .o0 := by simpa [bS1] using hb1
          rcases hsp.2.2.2.1 with h0 | h1
          · exact absurd h0 hs1'
          · exact h1
        · exact by simpa [bS1] using hb1
      cases hbS1 : bS1
      · have hs1eq := hs1_bS1 hbS1
        simp only [Bool.false_eq_true, ↓reduceIte] at hs1eq
        cases hbS : bS
        · have hne0 : side ≠ 0 := by simpa [bS] using hbS
          have hp' : p1 = (e1.val, .o1) := ((ite_eq_right hne0).symm.trans hp).trans
            (Prod.ext rfl hs1eq)
          simp only [φ, uL1, uL, hbS1, hbS, Bool.false_eq_true, ↓reduceIte]
          exact adj_reticRight_of_consumes h hr1
            ⟨p0, hev.trans (congrArg (EventRecord.retic p0) hp')⟩
        · have h0 : side = 0 := by simpa [bS] using hbS
          have hp' : p0 = (e1.val, .o1) := ((ite_eq_left h0).symm.trans hp).trans
            (Prod.ext rfl hs1eq)
          simp only [φ, uL1, uL, hbS1, hbS, Bool.false_eq_true, ↓reduceIte]
          exact adj_reticRight_of_consumes h hr1 ⟨p1, hev.trans
            (congrArg (fun z ↦ EventRecord.retic z p1) hp')⟩
      · have hs1eq := hs1_bS1 hbS1
        simp only [↓reduceIte] at hs1eq
        cases hbS : bS
        · have hne0 : side ≠ 0 := by simpa [bS] using hbS
          have hp' : p1 = (e1.val, .o0) := ((ite_eq_right hne0).symm.trans hp).trans
            (Prod.ext rfl hs1eq)
          simp only [φ, uL1, uL, hbS1, hbS, Bool.false_eq_true, ↓reduceIte]
          exact adj_reticLeft_of_consumes h hr1
            ⟨p0, hev.trans (congrArg (EventRecord.retic p0) hp')⟩
        · have h0 : side = 0 := by simpa [bS] using hbS
          have hp' : p0 = (e1.val, .o0) := ((ite_eq_left h0).symm.trans hp).trans
            (Prod.ext rfl hs1eq)
          simp only [φ, uL1, uL, hbS1, hbS, ↓reduceIte]
          exact adj_reticLeft_of_consumes h hr1 ⟨p1, hev.trans
            (congrArg (fun z ↦ EventRecord.retic z p1) hp')⟩
    · cases hbS1 : bS1 <;> simp only [φ, uR1, uM1, hbS1, ↓reduceIte, Bool.false_eq_true]
      · exact adj_reticLeft_reticMid h hr1
      · exact adj_reticRight_reticMid h hr1
    · have hl : h.consumes (e1.val, sO) (φ (.inr 1)) :=
        extLineages_extIndexOf h (e1.val, sO) hsp.2.2.2.2.1
      rcases hsp.2.2.2.1 with hs1 | hs1
      · have hs1' : s1 = .o0 := hs1
        have hbT : bS1 = true := by simp [bS1, hs1']
        have hsO : (e1.val, sO) = (e1.val, .o1) :=
          Prod.ext rfl (by dsimp only [sO]; rw [ite_eq_left hs1'])
        simp only [φ, uR1, hbT, ↓reduceIte]
        exact adj_reticRight_of_consumes h hr1 (hsO ▸ hl)
      · have hs1' : s1 = .o1 := hs1
        have hbF : bS1 = false := by simp [bS1, hs1']
        have hsO : (e1.val, sO) = (e1.val, .o0) :=
          Prod.ext rfl (by dsimp only [sO]; rw [ite_eq_right (show s1 ≠ .o0 from fun hc ↦ by
            cases (hs1'.symm.trans hc))])
        simp only [φ, uR1, hbF, Bool.false_eq_true, ↓reduceIte]
        exact adj_reticLeft_of_consumes h hr1 (hsO ▸ hl)
    · exact adj_reticMid_of_consumes h hr1 (extLineages_extIndexOf h (e1.val, .mid) hsp.2.2.2.2.2.1)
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

private noncomputable def c1VSet {n : ℕ} (h : ForwardHistory n) (e : Fin (n - 1))
    (side : Fin 2) (hb : isPatternC1On h e side = true) : Finset (ForwardVertex h) :=
  let w := patternC1_exists_witness hb
  let sp := patternC1_spec_of_eq hb w.choose_spec.choose_spec
  let e1 := sp.choose
  let s1 := sp.choose_spec.choose_spec.choose
  let hsp := sp.choose_spec.choose_spec.choose_spec
  let ht := (isTrident_eq_true_iff h e).mp hsp.1
  {⟨.reticLeft e1, sp.choose_spec.choose⟩, ⟨.reticRight e1, sp.choose_spec.choose⟩,
   ⟨.reticMid e1, sp.choose_spec.choose⟩,
   ⟨.reticLeft e, ht.1⟩, ⟨.reticRight e, ht.1⟩, ⟨.reticMid e, ht.1⟩,
   ⟨.leaf (extIndexOf h (e1.val, if s1 = .o0 then .o1 else .o0) hsp.2.2.2.2.1), rfl⟩,
   ⟨.leaf (extIndexOf h (e1.val, .mid) hsp.2.2.2.2.2.1), rfl⟩,
   ⟨.leaf (extIndexOf h (e.val, .o0) ht.2.1), rfl⟩,
   ⟨.leaf (extIndexOf h (e.val, .mid) ht.2.2.1), rfl⟩,
   ⟨.leaf (extIndexOf h (e.val, .o1) ht.2.2.2), rfl⟩}

private lemma c1VSet_eq_of_events {n : ℕ} (h : ForwardHistory n) {e e1 : Fin (n - 1)}
    {side : Fin 2} {s1 : LineageSlot} {q0 q1 : Lineage} (hb : isPatternC1On h e side = true)
    (hev : h.events e = .retic q0 q1)
    (hside : (if side = 0 then q0 else q1) = (e1.val, s1))
    (hr1 : h.isValidVertex (.reticMid e1) = true)
    (ht : isTrident h e = true)
    (hiO : isExt h (e1.val, if s1 = .o0 then .o1 else .o0) = true)
    (hiM : isExt h (e1.val, .mid) = true) :
    c1VSet h e side hb =
      {⟨.reticLeft e1, hr1⟩, ⟨.reticRight e1, hr1⟩, ⟨.reticMid e1, hr1⟩,
       ⟨.reticLeft e, ((isTrident_eq_true_iff h e).mp ht).1⟩,
       ⟨.reticRight e, ((isTrident_eq_true_iff h e).mp ht).1⟩,
       ⟨.reticMid e, ((isTrident_eq_true_iff h e).mp ht).1⟩,
       ⟨.leaf (extIndexOf h (e1.val, if s1 = .o0 then .o1 else .o0) hiO), rfl⟩,
       ⟨.leaf (extIndexOf h (e1.val, .mid) hiM), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .o0) ((isTrident_eq_true_iff h e).mp ht).2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .mid) ((isTrident_eq_true_iff h e).mp ht).2.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .o1) ((isTrident_eq_true_iff h e).mp ht).2.2.2), rfl⟩} := by
  dsimp only [c1VSet]
  let w := patternC1_exists_witness hb
  let sp := patternC1_spec_of_eq hb w.choose_spec.choose_spec
  rcases EventRecord.retic.inj (w.choose_spec.choose_spec.symm.trans hev) with ⟨hq0, hq1⟩
  have hp_eq : (if side = 0 then w.choose else w.choose_spec.choose) = (e1.val, s1) := by
    rcases fin2_eq_zero_or_one_c1 side with rfl | rfl
    · simp only [↓reduceIte] at hside ⊢; exact hq0.trans hside
    · simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at hside ⊢; exact hq1.trans hside
  have hp_sp := sp.choose_spec.choose_spec.choose_spec.2.2.1.symm.trans hp_eq
  have he1eq : sp.choose = e1 := Fin.ext (congrArg Prod.fst hp_sp)
  have hs1eq : sp.choose_spec.choose_spec.choose = s1 := congrArg Prod.snd hp_sp
  have hEqFun : ∀ {e1' : Fin (n - 1)} {s1' : LineageSlot}, e1' = e1 → s1' = s1 →
      ∀ {hr1' : h.isValidVertex (.reticMid e1') = true} {ht' : isTrident h e = true}
        {hiO' : isExt h (e1'.val, if s1' = .o0 then .o1 else .o0) = true}
        {hiM' : isExt h (e1'.val, .mid) = true},
        ({⟨.reticLeft e1', hr1'⟩, ⟨.reticRight e1', hr1'⟩, ⟨.reticMid e1', hr1'⟩,
          ⟨.reticLeft e, ((isTrident_eq_true_iff h e).mp ht').1⟩,
          ⟨.reticRight e, ((isTrident_eq_true_iff h e).mp ht').1⟩,
          ⟨.reticMid e, ((isTrident_eq_true_iff h e).mp ht').1⟩,
          ⟨.leaf (extIndexOf h (e1'.val, if s1' = .o0 then .o1 else .o0) hiO'), rfl⟩,
          ⟨.leaf (extIndexOf h (e1'.val, .mid) hiM'), rfl⟩,
          ⟨.leaf (extIndexOf h (e.val, .o0) ((isTrident_eq_true_iff h e).mp ht').2.1), rfl⟩,
          ⟨.leaf (extIndexOf h (e.val, .mid) ((isTrident_eq_true_iff h e).mp ht').2.2.1), rfl⟩,
          ⟨.leaf (extIndexOf h (e.val, .o1) ((isTrident_eq_true_iff h e).mp ht').2.2.2), rfl⟩} :
            Finset (ForwardVertex h)) =
        {⟨.reticLeft e1, hr1⟩, ⟨.reticRight e1, hr1⟩, ⟨.reticMid e1, hr1⟩,
         ⟨.reticLeft e, ((isTrident_eq_true_iff h e).mp ht).1⟩,
         ⟨.reticRight e, ((isTrident_eq_true_iff h e).mp ht).1⟩,
         ⟨.reticMid e, ((isTrident_eq_true_iff h e).mp ht).1⟩,
         ⟨.leaf (extIndexOf h (e1.val, if s1 = .o0 then .o1 else .o0) hiO), rfl⟩,
         ⟨.leaf (extIndexOf h (e1.val, .mid) hiM), rfl⟩,
         ⟨.leaf (extIndexOf h (e.val, .o0) ((isTrident_eq_true_iff h e).mp ht).2.1), rfl⟩,
         ⟨.leaf (extIndexOf h (e.val, .mid) ((isTrident_eq_true_iff h e).mp ht).2.2.1), rfl⟩,
         ⟨.leaf (extIndexOf h (e.val, .o1) ((isTrident_eq_true_iff h e).mp ht).2.2.2), rfl⟩} := by
    intro e1' s1' he1' hs1' _ _ _ _; subst he1' hs1'; rfl
  exact hEqFun he1eq hs1eq (ht' := sp.choose_spec.choose_spec.choose_spec.1)

private lemma finset5_c1_tail {α : Type*} [DecidableEq α]
    {x1 x2 x0 xm x3 y0 y1 y2 y3 y4 : α}
    (h1 : y1 = x1) (h2 : y2 = x2) (h4 : y4 = xm)
    (h03 : (y0 = x0 ∧ y3 = x3) ∨ (y0 = x3 ∧ y3 = x0)) :
    ({x1, x2, x0, xm, x3} : Finset α) = {y0, y1, y2, y3, y4} := by
  subst h1 h2 h4
  ext z
  rcases h03 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto

private lemma finset11_c1_eq {α : Type*} [DecidableEq α]
    {a1 a2 a3 b1 b2 b3 x1 x2 x0 xm x3 a1' a2' b1' b2' y0 y1 y2 y3 y4 : α}
    (ha : (a1 = a1' ∧ a2 = a2') ∨ (a1 = a2' ∧ a2 = a1'))
    (hb : (b1 = b1' ∧ b2 = b2') ∨ (b1 = b2' ∧ b2 = b1'))
    (h1 : y1 = x1) (h2 : y2 = x2) (h4 : y4 = xm)
    (h03 : (y0 = x0 ∧ y3 = x3) ∨ (y0 = x3 ∧ y3 = x0)) :
    ({a1, a2, a3, b1, b2, b3, x1, x2, x0, xm, x3} : Finset α) =
      {a1', a2', a3, b1', b2', b3, y0, y1, y2, y3, y4} := by
  have htail := finset5_c1_tail h1 h2 h4 h03
  rw [congrArg (insert a1) (congrArg (insert a2) (congrArg (insert a3)
    (congrArg (insert b1) (congrArg (insert b2) (congrArg (insert b3) htail)))))]
  rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Finset.insert_comm _ _ _
  · exact congrArg (insert _) (congrArg (insert _) (congrArg (insert _)
      (Finset.insert_comm _ _ _)))
  · rw [Finset.insert_comm a1 a2, congrArg (insert a2) (congrArg (insert a1)
      (congrArg (insert a3) (Finset.insert_comm _ _ _)))]

private lemma patternC1_surj {n : ℕ} (h : ForwardHistory n) (S : Finset (ForwardVertex h))
    (hS : h.toPhylogeneticNetwork.IsFringeOccurrence patternC1 S) :
    ∃ (e : Fin (n - 1)) (side : Fin 2) (hb : isPatternC1On h e side = true),
      c1VSet h e side hb = S := by
  obtain ⟨φ, hinj, himg, hint, hleaf, hadj⟩ :=
    (PhylogeneticNetwork.isFringeOccurrence_iff _ _ _).mp hS
  let uL1 := φ (.inl (.inl (.inl (.inr .left))))
  let uR1 := φ (.inl (.inl (.inl (.inr .right))))
  let uM1 := φ (.inl (.inl (.inl (.inr .mid))))
  let uL := φ (.inl (.inr .left))
  let uR := φ (.inl (.inr .right))
  let uM := φ (.inl (.inr .mid))
  let w0 := φ (.inr 0); let w1 := φ (.inr 1); let w2 := φ (.inr 2)
  let w3 := φ (.inr 3); let w4 := φ (.inr 4)
  have hL1 := isTreeNode_of_fringe_hint hint (.inl (.inl (.inr .left))) rfl
  have hR1 := isTreeNode_of_fringe_hint hint (.inl (.inl (.inr .right))) rfl
  have hM1 := isReticNode_of_fringe_hint hint (.inl (.inl (.inr .mid))) rfl
  have hL := isTreeNode_of_fringe_hint hint (.inr .left) rfl
  have hR := isTreeNode_of_fringe_hint hint (.inr .right) rfl
  have hM := isReticNode_of_fringe_hint hint (.inr .mid) rfl
  have hneLR : uL ≠ uR := fun hc ↦ by cases hinj hc
  have hneLR1 : uL1 ≠ uR1 := fun hc ↦ by cases hinj hc
  have hnrL : ¬ h.toPhylogeneticNetwork.IsReticNode uL := isTreeNode_not_isReticNode h hL
  obtain ⟨e, he, hMeq, hLR⟩ := reticMid_parents_of_adj h hM hL hR hneLR
    (hadj _ _ (by decide)) (hadj _ _ (by decide))
  obtain ⟨e1, he1, hMeq1, hcase1⟩ := upper_retic_outer_of_child_and_leaves h (v := uL) hM1 hL1 hR1
    hneLR1 (hadj _ _ (by decide)) (hadj _ _ (by decide)) (hadj _ _ (by decide))
    (hadj _ _ (by decide)) (hadj _ _ (by decide)) hnrL (hleaf 1) (hleaf 2)
  change uM = _ at hMeq
  change (uL = _ ∧ uR = _) ∨ (uL = _ ∧ uR = _) at hLR
  change uM1 = _ at hMeq1
  have h0 : h.toPhylogeneticNetwork.digraph.Adj uL w0 := hadj _ _ (by decide)
  have h3 : h.toPhylogeneticNetwork.digraph.Adj uR w3 := hadj _ _ (by decide)
  have hm : h.toPhylogeneticNetwork.digraph.Adj uM w4 := hadj _ _ (by decide)
  have himg_eq : Finset.univ.image φ = {uL1, uR1, uM1, uL, uR, uM, w0, w1, w2, w3, w4} := by
    ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨x, rfl⟩
      rcases x with (((x | t) | x) | t) | i
      · exact nomatch x
      · cases t <;> simp [uL1, uR1, uM1]
      · exact nomatch x
      · cases t <;> simp [uL, uR, uM]
      · fin_cases i <;> simp [w0, w1, w2, w3, w4]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨.inl (.inl (.inl (.inr .left))), rfl⟩
      · exact ⟨.inl (.inl (.inl (.inr .right))), rfl⟩
      · exact ⟨.inl (.inl (.inl (.inr .mid))), rfl⟩
      · exact ⟨.inl (.inr .left), rfl⟩
      · exact ⟨.inl (.inr .right), rfl⟩
      · exact ⟨.inl (.inr .mid), rfl⟩
      · exact ⟨.inr 0, rfl⟩
      · exact ⟨.inr 1, rfl⟩
      · exact ⟨.inr 2, rfl⟩
      · exact ⟨.inr 3, rfl⟩
      · exact ⟨.inr 4, rfl⟩
  have hnw1 : uR ≠ w1 := fun hc ↦ by cases hinj hc
  have hnw2 : uR ≠ w2 := fun hc ↦ by cases hinj hc
  have huniq_other : ∀ {s1 : LineageSlot} (hs1 : s1 = .o0 ∨ s1 = .o1)
      (hiO : isExt h (e1.val, if s1 = .o0 then .o1 else .o0) = true)
      (hiM : isExt h (e1.val, .mid) = true)
      (hw1 : w1 = ⟨.leaf (extIndexOf h (e1.val, if s1 = .o0 then .o1 else .o0) hiO), rfl⟩)
      (hw2 : w2 = ⟨.leaf (extIndexOf h (e1.val, .mid) hiM), rfl⟩)
      (hcons1 : h.consumes (e1.val, s1) uL) {q : Lineage} (hq : h.consumes q uR),
      q.1 ≠ e1.val := by
    intro s1 hs1 hiO hiM hw1 hw2 hcons1 q hq heq
    have hm_e : q ∈ (h.events e).parents := by
      rcases hLR with ⟨_, hReq⟩ | ⟨_, hReq⟩ <;> rw [hReq] at hq
      · rcases hq with ⟨p0, hp0⟩; rw [hp0]; exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases hq with ⟨p1, hp1⟩; rw [hp1]; exact List.mem_cons_self
    have hvs : q.2 ∈ (h.events e1).outSlots := by
      have h' := decide_eq_true_eq.mp (h.event_parent_validSlot e hm_e)
      rwa [show (⟨q.1, _⟩ : Fin (n - 1)) = e1 from Fin.ext heq] at h'
    have hs_cases : q.2 = .o0 ∨ q.2 = .mid ∨ q.2 = .o1 := by
      cases hev1 : h.events e1 <;> rw [hev1] at hvs
      · change (h.events e1).isRetic = true at he1
        rw [hev1, EventRecord.isRetic_initBranch] at he1; cases he1
      · change (h.events e1).isRetic = true at he1
        rw [hev1, EventRecord.isRetic_branch] at he1; cases he1
      · change q.2 ∈ [.o0, .mid, .o1] at hvs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hvs; exact hvs
    rcases hs_cases with hqs | hqs | hqs
    · rcases hs1 with rfl | rfl
      · have hq1 : q = (e1.val, .o0) := Prod.ext heq hqs
        rw [hq1] at hq
        obtain ⟨_, _, huniq⟩ := h.lineage_unique_consumer e1 .o0
          (EventRecord.validSlot_of_isRetic he1 (Or.inl rfl))
        exact hneLR ((huniq uL hcons1).trans (huniq uR hq).symm)
      · have hq1 : q = (e1.val, .o0) := Prod.ext heq hqs
        rw [hq1] at hq
        obtain ⟨_, _, huniq⟩ := h.lineage_unique_consumer e1 .o0
          (EventRecord.validSlot_of_isRetic he1 (Or.inl rfl))
        have hcw1 : h.consumes (e1.val, .o0) w1 := by
          rw [hw1]; exact extLineages_extIndexOf h _ hiO
        exact hnw1 ((huniq uR hq).trans (huniq w1 hcw1).symm)
    · have hq1 : q = (e1.val, .mid) := Prod.ext heq hqs
      rw [hq1] at hq
      obtain ⟨_, _, huniq⟩ := h.lineage_unique_consumer e1 .mid
        (EventRecord.validSlot_of_isRetic he1 (Or.inr (Or.inl rfl)))
      have hcw2 : h.consumes (e1.val, .mid) w2 := by
        rw [hw2]; exact extLineages_extIndexOf h _ hiM
      exact hnw2 ((huniq uR hq).trans (huniq w2 hcw2).symm)
    · rcases hs1 with rfl | rfl
      · have hq1 : q = (e1.val, .o1) := Prod.ext heq hqs
        rw [hq1] at hq
        obtain ⟨_, _, huniq⟩ := h.lineage_unique_consumer e1 .o1
          (EventRecord.validSlot_of_isRetic he1 (Or.inr (Or.inr rfl)))
        have hcw1 : h.consumes (e1.val, .o1) w1 := by
          rw [hw1]; exact extLineages_extIndexOf h _ hiO
        exact hnw1 ((huniq uR hq).trans (huniq w1 hcw1).symm)
      · have hq1 : q = (e1.val, .o1) := Prod.ext heq hqs
        rw [hq1] at hq
        obtain ⟨_, _, huniq⟩ := h.lineage_unique_consumer e1 .o1
          (EventRecord.validSlot_of_isRetic he1 (Or.inr (Or.inr rfl)))
        exact hneLR ((huniq uL hcons1).trans (huniq uR hq).symm)
  obtain ⟨s1, hs1, hso1, hiO, hiM, hcons1, hre1, hw1, hw2, hL1R1⟩ :
      ∃ (s1 : LineageSlot) (hs1 : s1 = .o0 ∨ s1 = .o1) (_ : s1.isOuter = true)
        (hiO : isExt h (e1.val, if s1 = .o0 then .o1 else .o0) = true)
        (hiM : isExt h (e1.val, .mid) = true),
        h.consumes (e1.val, s1) uL ∧ restExt h e1 [s1] = true ∧
        w1 = ⟨.leaf (extIndexOf h (e1.val, if s1 = .o0 then .o1 else .o0) hiO), rfl⟩ ∧
        w2 = ⟨.leaf (extIndexOf h (e1.val, .mid) hiM), rfl⟩ ∧
        ((uL1 = ⟨.reticLeft e1, he1⟩ ∧ uR1 = ⟨.reticRight e1, he1⟩) ∨
         (uL1 = ⟨.reticRight e1, he1⟩ ∧ uR1 = ⟨.reticLeft e1, he1⟩)) := by
    rcases hcase1 with ⟨hiO, hiM, hL1eq, hR1eq, hc, hr, hw1', hw2'⟩ |
        ⟨hiO, hiM, hL1eq, hR1eq, hc, hr, hw1', hw2'⟩
    · exact ⟨.o0, Or.inl rfl, rfl, hiO, hiM, hc, hr, hw1', hw2', Or.inl ⟨hL1eq, hR1eq⟩⟩
    · exact ⟨.o1, Or.inr rfl, rfl, hiO, hiM, hc, hr, hw1', hw2', Or.inr ⟨hL1eq, hR1eq⟩⟩
  have hLR1' : (⟨.reticLeft e1, he1⟩ = uL1 ∧ ⟨.reticRight e1, he1⟩ = uR1) ∨
      (⟨.reticLeft e1, he1⟩ = uR1 ∧ ⟨.reticRight e1, he1⟩ = uL1) :=
    hL1R1.elim (fun ⟨a, b⟩ ↦ Or.inl ⟨a.symm, b.symm⟩) (fun ⟨a, b⟩ ↦ Or.inr ⟨b.symm, a.symm⟩)
  rcases hLR with ⟨hLeq, hReq⟩ | ⟨hLeq, hReq⟩
  · rw [hLeq] at h0 hcons1; rw [hMeq] at hm; rw [hReq] at h3
    obtain ⟨ht, hw0, hwm, hw3⟩ :=
      isTrident_of_reticMid_three_leaves h he h0 hm h3 (hleaf 0) (hleaf 4) (hleaf 3)
    rcases hcons1 with ⟨q1, hev_e⟩
    have hq1_cons : h.consumes q1 uR := by rw [hReq]; exact ⟨(e1.val, s1), hev_e⟩
    have hne_q1 : e1.val ≠ q1.1 := fun hc ↦
      huniq_other hs1 hiO hiM hw1 hw2 (by rw [hLeq]; exact ⟨q1, hev_e⟩) hq1_cons hc.symm
    have hb1 : isPatternC1On h e 0 = true := by
      rw [isPatternC1On_def, ht, hev_e]
      simp only [↓reduceIte, e1.isLt, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨hne_q1, he1⟩, hso1⟩, hre1⟩
    refine ⟨e, 0, hb1, ?_⟩
    rw [c1VSet_eq_of_events h hb1 hev_e rfl he1 ht hiO hiM, ← himg, himg_eq, hMeq1, hMeq]
    exact finset11_c1_eq hLR1' (Or.inl ⟨hLeq.symm, hReq.symm⟩) hw1 hw2 hwm (Or.inl ⟨hw0, hw3⟩)
  · rw [hReq] at h3; rw [hMeq] at hm; rw [hLeq] at h0 hcons1
    obtain ⟨ht, hw3, hwm, hw0⟩ :=
      isTrident_of_reticMid_three_leaves h he h3 hm h0 (hleaf 3) (hleaf 4) (hleaf 0)
    rcases hcons1 with ⟨q0, hev_e⟩
    have hq0_cons : h.consumes q0 uR := by rw [hReq]; exact ⟨(e1.val, s1), hev_e⟩
    have hne_q0 : q0.1 ≠ e1.val :=
      huniq_other hs1 hiO hiM hw1 hw2 (by rw [hLeq]; exact ⟨q0, hev_e⟩) hq0_cons
    have hb1 : isPatternC1On h e 1 = true := by
      rw [isPatternC1On_def, ht, hev_e]
      simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, e1.isLt, ↓reduceDIte,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨hne_q0, he1⟩, hso1⟩, hre1⟩
    refine ⟨e, 1, hb1, ?_⟩
    rw [c1VSet_eq_of_events h hb1 hev_e rfl he1 ht hiO hiM, ← himg, himg_eq, hMeq1, hMeq]
    exact finset11_c1_eq hLR1' (Or.inr ⟨hReq.symm, hLeq.symm⟩) hw1 hw2 hwm (Or.inr ⟨hw0, hw3⟩)

/-- Graph-theoretic occurrence count of `patternC1` in `h.toPhylogeneticNetwork` equals
`countC1 h`. -/
theorem fringeOccurrenceCount_patternC1 {n : ℕ} (h : ForwardHistory n) :
    h.toPhylogeneticNetwork.fringeOccurrenceCount patternC1 = countC1 h := by
  rw [PhylogeneticNetwork.fringeOccurrenceCount_def, countC1_def]
  let S_p := Finset.univ.filter fun x : Fin (n - 1) × Fin 2 ↦ isPatternC1On h x.1 x.2 = true
  have hcard : (∑ e : Fin (n - 1),
      ((if isPatternC1On h e 0 then 1 else 0) + if isPatternC1On h e 1 then 1 else 0)) =
      S_p.card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun e _ ↦
      (Fin.sum_univ_two (fun j : Fin 2 ↦ if isPatternC1On h e j = true then 1 else 0)).symm
  rw [hcard]; symm
  refine Finset.card_bij (fun x hx ↦ c1VSet h x.1 x.2 (Finset.mem_filter.mp hx).2) ?_ ?_ ?_
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    let hb := (Finset.mem_filter.mp hx).2
    exact patternC1_vset_mem_eq h hb (patternC1_exists_witness hb).choose_spec.choose_spec
  · intro x1 hx1 x2 hx2 hEq
    rcases x1 with ⟨e1, sA⟩; rcases x2 with ⟨e2, sB⟩
    have hb1 := (Finset.mem_filter.mp hx1).2
    have hb2 := (Finset.mem_filter.mp hx2).2
    let w1 := patternC1_exists_witness hb1
    let sp1 := patternC1_spec_of_eq hb1 w1.choose_spec.choose_spec
    let w2 := patternC1_exists_witness hb2
    let sp2 := patternC1_spec_of_eq hb2 w2.choose_spec.choose_spec
    have hsp1 := sp1.choose_spec.choose_spec.choose_spec
    have hsp2 := sp2.choose_spec.choose_spec.choose_spec
    have hmemM : ⟨.reticMid e1, ((isTrident_eq_true_iff h e1).mp hsp1.1).1⟩ ∈
        c1VSet h e2 sB hb2 := by
      rw [← hEq]; simp [c1VSet]
    simp only [c1VSet, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
      RawVertex.reticMid.injEq, reduceCtorEq, false_or, or_false] at hmemM
    rcases hmemM with hM_up | hM_lo
    · have hmemM2 : ⟨.reticMid e2, ((isTrident_eq_true_iff h e2).mp hsp2.1).1⟩ ∈
          c1VSet h e1 sA hb1 := by
        rw [hEq]; simp [c1VSet]
      simp only [c1VSet, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
        RawVertex.reticMid.injEq, reduceCtorEq, false_or, or_false] at hmemM2
      rcases hmemM2 with hM2_up | hM2_lo
      · exfalso
        have hlt1 : e1.val < e2.val := hM_up ▸ hsp2.2.2.2.2.2.2
        have hlt2 : e2.val < e1.val := hM2_up ▸ hsp1.2.2.2.2.2.2
        omega
      · subst hM2_lo
        exfalso
        have hlt := hsp2.2.2.2.2.2.2
        rw [← hM_up] at hlt
        exact Nat.lt_irrefl _ hlt
    · subst hM_lo
      have hmem1 : ⟨.reticMid sp1.choose, sp1.choose_spec.choose⟩ ∈ c1VSet h e1 sB hb2 := by
        rw [← hEq]; simp [c1VSet]
      simp only [c1VSet, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
        RawVertex.reticMid.injEq, reduceCtorEq, false_or, or_false] at hmem1
      rcases hmem1 with hupEq | hloEq
      · rcases EventRecord.retic.inj
          (w1.choose_spec.choose_spec.symm.trans w2.choose_spec.choose_spec) with ⟨hp0, hp1⟩
        rcases fin2_eq_zero_or_one_c1 sA with rfl | rfl <;>
          rcases fin2_eq_zero_or_one_c1 sB with rfl | rfl
        · rfl
        · exfalso
          have h0 := congrArg Prod.fst hsp1.2.2.1
          have h1 := congrArg Prod.fst hsp2.2.2.1
          simp only [↓reduceIte] at h0
          simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at h1
          exact hsp1.2.1 (h0.trans (congrArg Fin.val hupEq |>.trans
            (h1.symm.trans (congrArg Prod.fst hp1.symm))))
        · exfalso
          have h1 := congrArg Prod.fst hsp1.2.2.1
          have h0 := congrArg Prod.fst hsp2.2.2.1
          simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at h1
          simp only [↓reduceIte] at h0
          exact hsp1.2.1 ((congrArg Prod.fst hp0).trans (h0.trans
            (congrArg Fin.val hupEq.symm |>.trans h1.symm)))
        · rfl
      · exfalso
        exact Nat.lt_irrefl _ (hloEq ▸ hsp1.2.2.2.2.2.2)
  · intro S hS
    obtain ⟨e, side, hb, heq⟩ := patternC1_surj h S (Finset.mem_filter.mp hS).2
    exact ⟨(e, side), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, heq⟩

end PatternC1Bridge

end Papers.arxiv_2204_07676
