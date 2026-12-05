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
# Occurrence Bridge for Height-`2` Sporadic Pattern `(b-v)`

Proves exact equality between `h.toPhylogeneticNetwork.fringeOccurrenceCount patternB5` and
`countB5 h`.
-/

public section

namespace Papers.arxiv_2204_07676

open Finset PhylogeneticTree ForwardHistory

section PatternB5Bridge

private lemma patternB5_exists_witness {n : ℕ} {h : ForwardHistory n} {e : Fin (n - 1)}
    (hb : isPatternB5 h e = true) :
    ∃ p1 p2 : Lineage, h.events e = .retic p1 p2 := by
  rw [isPatternB5_def] at hb
  by_cases ht_b : isTrident h e = true
  · cases hev : h.events e <;> simp [ht_b, hev] at hb
    exact ⟨_, _, rfl⟩
  · rw [Bool.eq_false_iff.mpr ht_b] at hb; simp at hb

private lemma patternB5_spec_of_eq {n : ℕ} {h : ForwardHistory n} {e : Fin (n - 1)}
    {p1 p2 : Lineage} (hb : isPatternB5 h e = true) (hev : h.events e = .retic p1 p2) :
    ∃ (e1 : Fin (n - 1)) (_hr1 : h.isValidVertex (.reticMid e1) = true),
      isTrident h e = true ∧ p1.1 = e1.val ∧ p2.1 = e1.val ∧
      ((p1.2 = .o0 ∧ p2.2 = .o1) ∨ (p1.2 = .o1 ∧ p2.2 = .o0)) ∧
      isExt h (e1.val, .mid) = true ∧ e1.val < e.val := by
  rw [isPatternB5_def] at hb
  by_cases ht_b : isTrident h e = true
  · rw [ht_b, hev] at hb; dsimp only at hb
    split_ifs at hb with he1lt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    rcases hb with ⟨⟨⟨⟨he1eq, hr1⟩, ho1⟩, ho2⟩, hre1⟩
    let e1 : Fin (n - 1) := ⟨p1.1, he1lt⟩
    have hm1 : p1 ∈ (h.events e).parents := by rw [hev]; exact List.mem_cons_self
    have h12 : p1.2 ≠ p2.2 := fun hc ↦ h.event_retic_parents_ne e hev (Prod.ext he1eq hc)
    have hcase : (p1.2 = .o0 ∧ p2.2 = .o1) ∨ (p1.2 = .o1 ∧ p2.2 = .o0) := by
      rcases slot_eq_o0_or_o1_of_isOuter ho1 with hs1 | hs1 <;>
        rcases slot_eq_o0_or_o1_of_isOuter ho2 with hs2 | hs2
      · exact (h12 (hs1.trans hs2.symm)).elim
      · exact Or.inl ⟨hs1, hs2⟩
      · exact Or.inr ⟨hs1, hs2⟩
      · exact (h12 (hs1.trans hs2.symm)).elim
    have hmid : isExt h (e1.val, .mid) = true := by
      rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hre1
      · exact (restExt_retic_two_iff hr1 .o0 .o1 .mid (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)).mp hre1
      · exact (restExt_retic_two_iff hr1 .o1 .o0 .mid (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)).mp hre1
    exact ⟨e1, hr1, ht_b, rfl, he1eq.symm, hcase, hmid, h.event_parent_lt e hm1⟩
  · rw [Bool.eq_false_iff.mpr ht_b] at hb; simp at hb

private lemma reticTriple_ne_of_rank_ne_b5 {n : ℕ} {h : ForwardHistory n} {e1 e : Fin (n - 1)}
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

private lemma patternB5_vset_mem_eq {n : ℕ} (h : ForwardHistory n) {e : Fin (n - 1)}
    {p1 p2 : Lineage} (hb : isPatternB5 h e = true) (hev : h.events e = .retic p1 p2) :
    let sp := patternB5_spec_of_eq hb hev
    let e1 := sp.choose
    let ht := (isTrident_eq_true_iff h e).mp sp.choose_spec.choose_spec.1
    h.toPhylogeneticNetwork.IsFringeOccurrence patternB5
      {⟨.reticLeft e1, sp.choose_spec.choose⟩, ⟨.reticRight e1, sp.choose_spec.choose⟩,
       ⟨.reticMid e1, sp.choose_spec.choose⟩,
       ⟨.reticLeft e, ht.1⟩, ⟨.reticRight e, ht.1⟩, ⟨.reticMid e, ht.1⟩,
       ⟨.leaf (extIndexOf h (e1.val, .mid) sp.choose_spec.choose_spec.2.2.2.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .o0) ht.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .mid) ht.2.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .o1) ht.2.2.2), rfl⟩} := by
  intro sp e1 ht
  have hr1 := sp.choose_spec.choose
  have hsp := sp.choose_spec.choose_spec
  have hp1e : p1.1 = e1.val := hsp.2.1
  have hp2e : p2.1 = e1.val := hsp.2.2.1
  have hlt := hsp.2.2.2.2.2
  let uL1 : ForwardVertex h := ⟨.reticLeft e1, hr1⟩
  let uR1 : ForwardVertex h := ⟨.reticRight e1, hr1⟩
  let uM1 : ForwardVertex h := ⟨.reticMid e1, hr1⟩
  let bSw : Bool := decide (p1.2 = .o0)
  let uL : ForwardVertex h := if bSw then ⟨.reticLeft e, ht.1⟩ else ⟨.reticRight e, ht.1⟩
  let uR : ForwardVertex h := if bSw then ⟨.reticRight e, ht.1⟩ else ⟨.reticLeft e, ht.1⟩
  let uM : ForwardVertex h := ⟨.reticMid e, ht.1⟩
  let lM1 : ForwardVertex h := ⟨.leaf (extIndexOf h (e1.val, .mid) hsp.2.2.2.2.1), rfl⟩
  let l0 : ForwardVertex h := ⟨.leaf (extIndexOf h (e.val, .o0) ht.2.1), rfl⟩
  let l1 : ForwardVertex h := ⟨.leaf (extIndexOf h (e.val, .o1) ht.2.2.2), rfl⟩
  let lm : ForwardVertex h := ⟨.leaf (extIndexOf h (e.val, .mid) ht.2.2.1), rfl⟩
  let lL : ForwardVertex h := if bSw then l0 else l1
  let lR : ForwardVertex h := if bSw then l1 else l0
  let φ : patternB5.Vertex → ForwardVertex h
    | .inl (.inl (.inl (.inl u))) => nomatch u
    | .inl (.inl (.inl (.inr u))) => nomatch u
    | .inl (.inl (.inr .left)) => uL1
    | .inl (.inl (.inr .right)) => uR1
    | .inl (.inl (.inr .mid)) => uM1
    | .inl (.inr .left) => uL | .inl (.inr .right) => uR | .inl (.inr .mid) => uM
    | .inr 0 => lL | .inr 1 => lR | .inr 2 => lM1 | .inr 3 => lm
  let lin : Fin 4 → Lineage
    | 0 => (e.val, if bSw then .o0 else .o1) | 1 => (e.val, if bSw then .o1 else .o0)
    | 2 => (e1.val, .mid) | 3 => (e.val, .mid)
  have hne_e_val : e1.val ≠ e.val := Nat.ne_of_lt hlt
  have hlinInj : Function.Injective lin := fun a b hab ↦ by
    rcases Bool.eq_false_or_eq_true bSw with hbS | hbS <;>
      fin_cases a <;> fin_cases b <;> dsimp only [lin] at hab <;>
      (try simp only [hbS, Bool.false_eq_true, ↓reduceIte] at hab) <;>
      first
      | rfl
      | (injection hab with h1 h2
         first | exact absurd h1 hne_e_val | exact absurd h1.symm hne_e_val |
           exact absurd h2 (by decide))
  have hne_e : e1 ≠ e := fun hc ↦ absurd (congrArg Fin.val hc) hne_e_val
  have hmem1 : ∀ t1 : ReticTriple, (φ (.inl (.inl (.inr t1)))).1 = .reticLeft e1 ∨
      (φ (.inl (.inl (.inr t1)))).1 = .reticRight e1 ∨
      (φ (.inl (.inl (.inr t1)))).1 = .reticMid e1 := fun t1 ↦ by
    cases t1 <;> simp [φ, uL1, uR1, uM1]
  have hmem2 : ∀ t2 : ReticTriple, (φ (.inl (.inr t2))).1 = .reticLeft e ∨
      (φ (.inl (.inr t2))).1 = .reticRight e ∨
      (φ (.inl (.inr t2))).1 = .reticMid e := fun t2 ↦ by
    dsimp only [φ, uL, uR, uM]; cases t2 <;> split_ifs <;> simp
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_⟩
  · refine injective_of_internal_and_leaves h φ ?_ ?_ lin ?_ hlinInj
    · intro x y hEq
      cases x with
      | inl x =>
        cases x with
        | inl x => cases x with | inl x => exact nomatch x | inr x => exact nomatch x
        | inr t1 =>
          cases y with
          | inr t2 =>
            exact absurd hEq (reticTriple_ne_of_rank_ne_b5 hne_e _ _ (hmem1 t1) (hmem2 t2))
          | inl y =>
            cases y with
            | inl y => cases y with | inl y => exact nomatch y | inr y => exact nomatch y
            | inr t2 => cases t1 <;> cases t2 <;> first | rfl | cases hEq
      | inr t1 =>
        cases y with
        | inl y =>
          cases y with
          | inl y => cases y with | inl y => exact nomatch y | inr y => exact nomatch y
          | inr t2 =>
            exact absurd hEq.symm (reticTriple_ne_of_rank_ne_b5 hne_e _ _ (hmem1 t2) (hmem2 t1))
        | inr t2 =>
          dsimp only [φ, uL, uR, uM] at hEq
          cases t1 <;> cases t2 <;> first
          | rfl
          | (cases hbS : bSw <;> simp only [hbS, ↓reduceIte, Bool.false_eq_true] at hEq <;>
              cases hEq)
    · intro x j
      cases x with
      | inl x =>
        cases x with
        | inl x => cases x with | inl x => exact nomatch x | inr x => exact nomatch x
        | inr t => cases t <;> simp [φ, uL1, uR1, uM1]
      | inr t => cases t <;> cases hbS : bSw <;> simp [φ, uL, uR, uM, hbS]
    · intro i; fin_cases i
      · cases hbS : bSw <;>
          simp only [φ, lin, lL, l0, l1, hbS, Bool.false_eq_true, ↓reduceIte] <;>
          [exact ⟨ht.2.2.2, trivial⟩; exact ⟨ht.2.1, trivial⟩]
      · cases hbS : bSw <;>
          simp only [φ, lin, lR, l0, l1, hbS, Bool.false_eq_true, ↓reduceIte] <;>
          [exact ⟨ht.2.1, trivial⟩; exact ⟨ht.2.2.2, trivial⟩]
      · exact ⟨hsp.2.2.2.2.1, rfl⟩
      · exact ⟨ht.2.2.1, rfl⟩
  · ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨x, rfl⟩
      rcases x with (((x | x) | t) | t) | i
      · exact nomatch x
      · exact nomatch x
      · cases t <;> simp [φ, uL1, uR1, uM1]
      · cases t <;> cases hbS : bSw <;> simp [φ, uL, uR, uM, hbS]
      · fin_cases i <;> cases hbS : bSw <;> simp [φ, lL, lR, lM1, lm, l0, l1, hbS]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨.inl (.inl (.inr .left)), rfl⟩
      · exact ⟨.inl (.inl (.inr .right)), rfl⟩
      · exact ⟨.inl (.inl (.inr .mid)), rfl⟩
      · cases hbS : bSw
        · exact ⟨.inl (.inr .right), by simp [φ, uR, hbS]⟩
        · exact ⟨.inl (.inr .left), by simp [φ, uL, hbS]⟩
      · cases hbS : bSw
        · exact ⟨.inl (.inr .left), by simp [φ, uL, hbS]⟩
        · exact ⟨.inl (.inr .right), by simp [φ, uR, hbS]⟩
      · exact ⟨.inl (.inr .mid), rfl⟩
      · exact ⟨.inr 2, rfl⟩
      · cases hbS : bSw
        · exact ⟨.inr 1, by simp only [φ, lR, l0, hbS, Bool.false_eq_true, ↓reduceIte]⟩
        · exact ⟨.inr 0, by simp only [φ, lL, l0, hbS, ↓reduceIte]⟩
      · exact ⟨.inr 3, rfl⟩
      · cases hbS : bSw
        · exact ⟨.inr 0, by simp only [φ, lL, l1, hbS, Bool.false_eq_true, ↓reduceIte]⟩
        · exact ⟨.inr 1, by simp only [φ, lR, l1, hbS, ↓reduceIte]⟩
  · intro x; rcases x with ((x | x) | t) | t
    · exact nomatch x
    · exact nomatch x
    · cases t
      · change if false then _ else _; simp only [Bool.false_eq_true, ↓reduceIte]
        exact (isTreeNode_toPhylogeneticNetwork_iff h uL1).mpr (Or.inr (Or.inl ⟨e1, rfl⟩))
      · change if false then _ else _; simp only [Bool.false_eq_true, ↓reduceIte]
        exact (isTreeNode_toPhylogeneticNetwork_iff h uR1).mpr (Or.inr (Or.inr ⟨e1, rfl⟩))
      · change if true then _ else _; simp only [↓reduceIte]
        exact (isReticNode_toPhylogeneticNetwork_iff h uM1).mpr ⟨e1, rfl⟩
    · cases t
      · change if false then _ else _; simp only [Bool.false_eq_true, ↓reduceIte]
        cases hbS : bSw <;> simp only [φ, uL, hbS, ↓reduceIte, Bool.false_eq_true]
        · exact (isTreeNode_toPhylogeneticNetwork_iff h _).mpr (Or.inr (Or.inr ⟨e, rfl⟩))
        · exact (isTreeNode_toPhylogeneticNetwork_iff h _).mpr (Or.inr (Or.inl ⟨e, rfl⟩))
      · change if false then _ else _; simp only [Bool.false_eq_true, ↓reduceIte]
        cases hbS : bSw <;> simp only [φ, uR, hbS, ↓reduceIte, Bool.false_eq_true]
        · exact (isTreeNode_toPhylogeneticNetwork_iff h _).mpr (Or.inr (Or.inl ⟨e, rfl⟩))
        · exact (isTreeNode_toPhylogeneticNetwork_iff h _).mpr (Or.inr (Or.inr ⟨e, rfl⟩))
      · change if true then _ else _; simp only [↓reduceIte]
        exact (isReticNode_toPhylogeneticNetwork_iff h uM).mpr ⟨e, rfl⟩
  · intro i; fin_cases i
    · cases hbS : bSw <;> simp only [φ, lL, hbS, Bool.false_eq_true, ↓reduceIte]
      · exact (isLeaf_toPhylogeneticNetwork_iff' h l1).mpr ⟨_, rfl⟩
      · exact (isLeaf_toPhylogeneticNetwork_iff' h l0).mpr ⟨_, rfl⟩
    · cases hbS : bSw <;> simp only [φ, lR, hbS, Bool.false_eq_true, ↓reduceIte]
      · exact (isLeaf_toPhylogeneticNetwork_iff' h l0).mpr ⟨_, rfl⟩
      · exact (isLeaf_toPhylogeneticNetwork_iff' h l1).mpr ⟨_, rfl⟩
    · exact (isLeaf_toPhylogeneticNetwork_iff' h lM1).mpr ⟨_, rfl⟩
    · exact (isLeaf_toPhylogeneticNetwork_iff' h lm).mpr ⟨_, rfl⟩
  · intro x y hxy
    rcases x with (((x | x) | t1) | t1) | i
    · exact nomatch x
    · exact nomatch x
    · rcases y with (((y | y) | t2) | t2) | j
      · exact nomatch y
      · exact nomatch y
      · cases t1 <;> cases t2 <;>
          first
          | exact absurd hxy (by decide +revert)
          | exact adj_reticLeft_reticMid h hr1
          | exact adj_reticRight_reticMid h hr1
      · cases t1 <;> cases t2 <;> first
          | exact absurd hxy (by decide +revert)
          | (rcases hsp.2.2.2.1 with ⟨hp1, _⟩ | ⟨hp1, _⟩
             · have hbT : bSw = true := by simp [bSw, hp1]
               have hp1' : p1 = (e1.val, .o0) := Prod.ext hp1e hp1
               simp only [φ, uL1, uL, hbT, ↓reduceIte]
               exact adj_reticLeft_of_consumes h hr1 ⟨p2, by rwa [← hp1']⟩
             · have hbF : bSw = false := by simp [bSw, hp1]
               have hp2s : p2.2 = .o0 := by
                 rcases hsp.2.2.2.1 with ⟨hp1', _⟩ | ⟨_, hp2'⟩
                 · exact absurd (hp1.symm.trans hp1') (by decide)
                 · exact hp2'
               have hp2' : p2 = (e1.val, .o0) := Prod.ext hp2e hp2s
               simp only [φ, uL1, uL, hbF, ↓reduceIte, Bool.false_eq_true]
               exact adj_reticLeft_of_consumes h hr1 ⟨p1, by rwa [← hp2']⟩)
          | (rcases hsp.2.2.2.1 with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
             · have hbT : bSw = true := by simp [bSw, hp1]
               have hp2' : p2 = (e1.val, .o1) := Prod.ext hp2e hp2
               simp only [φ, uR1, uR, hbT, ↓reduceIte]
               exact adj_reticRight_of_consumes h hr1 ⟨p1, by rwa [← hp2']⟩
             · have hbF : bSw = false := by simp [bSw, hp1]
               have hp1' : p1 = (e1.val, .o1) := Prod.ext hp1e hp1
               simp only [φ, uR1, uR, hbF, ↓reduceIte, Bool.false_eq_true]
               exact adj_reticRight_of_consumes h hr1 ⟨p2, by rwa [← hp1']⟩)
      · cases t1 <;> fin_cases j <;> dsimp only [φ] <;> first
          | exact absurd hxy (by decide +revert)
          | exact adj_reticMid_of_consumes h hr1
              (extLineages_extIndexOf h (e1.val, .mid) hsp.2.2.2.2.1)
    · rcases y with (((y | y) | t2) | t2) | j
      · exact nomatch y
      · exact nomatch y
      · exact absurd hxy (by cases t1 <;> cases t2 <;> decide +revert)
      · cases t1 <;> cases t2 <;>
          first
          | exact absurd hxy (by decide +revert)
          | (cases hbS : bSw <;> simp only [φ, uL, uR, uM, hbS, ↓reduceIte, Bool.false_eq_true]
             · exact adj_reticRight_reticMid h ht.1
             · exact adj_reticLeft_reticMid h ht.1)
          | (cases hbS : bSw <;> simp only [φ, uL, uR, uM, hbS, ↓reduceIte, Bool.false_eq_true]
             · exact adj_reticLeft_reticMid h ht.1
             · exact adj_reticRight_reticMid h ht.1)
      · cases t1 <;> fin_cases j <;> dsimp only [φ] <;>
          first
          | exact absurd hxy (by decide +revert)
          | (cases hbS : bSw <;> simp only [uL, lL, l0, l1, hbS, ↓reduceIte, Bool.false_eq_true]
             · exact adj_reticRight_of_consumes h ht.1
                 (extLineages_extIndexOf h (e.val, .o1) ht.2.2.2)
             · exact adj_reticLeft_of_consumes h ht.1
                 (extLineages_extIndexOf h (e.val, .o0) ht.2.1))
          | (cases hbS : bSw <;> simp only [uR, lR, l0, l1, hbS, ↓reduceIte, Bool.false_eq_true]
             · exact adj_reticLeft_of_consumes h ht.1
                 (extLineages_extIndexOf h (e.val, .o0) ht.2.1)
             · exact adj_reticRight_of_consumes h ht.1
                 (extLineages_extIndexOf h (e.val, .o1) ht.2.2.2))
          | exact adj_reticMid_of_consumes h ht.1 (extLineages_extIndexOf h (e.val, .mid) ht.2.2.1)
    · exact absurd hxy (by cases hxy)

private lemma finset4_b5_tail {α : Type*} [DecidableEq α] (a b c d : α)
    {x y : α} (h : (x = b ∧ y = d) ∨ (x = d ∧ y = b)) :
    ({x, y, a, c} : Finset α) = {a, b, c, d} := by
  rw [Finset.insert_comm y a, Finset.insert_comm x a]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact congrArg _ (congrArg _ (Finset.pair_comm y c))
  · exact congrArg _ (by rw [Finset.insert_comm x y, Finset.pair_comm x c])

private noncomputable def b5VSet {n : ℕ} (h : ForwardHistory n) (e : Fin (n - 1))
    (hb : isPatternB5 h e = true) : Finset (ForwardVertex h) :=
  let w := patternB5_exists_witness hb
  let sp := patternB5_spec_of_eq hb w.choose_spec.choose_spec
  let e1 := sp.choose
  let ht := (isTrident_eq_true_iff h e).mp sp.choose_spec.choose_spec.1
  {⟨.reticLeft e1, sp.choose_spec.choose⟩, ⟨.reticRight e1, sp.choose_spec.choose⟩,
   ⟨.reticMid e1, sp.choose_spec.choose⟩,
   ⟨.reticLeft e, ht.1⟩, ⟨.reticRight e, ht.1⟩, ⟨.reticMid e, ht.1⟩,
   ⟨.leaf (extIndexOf h (e1.val, .mid) sp.choose_spec.choose_spec.2.2.2.2.1), rfl⟩,
   ⟨.leaf (extIndexOf h (e.val, .o0) ht.2.1), rfl⟩,
   ⟨.leaf (extIndexOf h (e.val, .mid) ht.2.2.1), rfl⟩,
   ⟨.leaf (extIndexOf h (e.val, .o1) ht.2.2.2), rfl⟩}

private lemma b5VSet_eq_of_events {n : ℕ} (h : ForwardHistory n) {e e1 : Fin (n - 1)}
    {q1 q2 : Lineage} (hb : isPatternB5 h e = true) (hev : h.events e = .retic q1 q2)
    (hq1 : q1.1 = e1.val) (hr1 : h.isValidVertex (.reticMid e1) = true)
    (ht : isTrident h e = true) (hiM : isExt h (e1.val, .mid) = true) :
    b5VSet h e hb =
      {⟨.reticLeft e1, hr1⟩, ⟨.reticRight e1, hr1⟩, ⟨.reticMid e1, hr1⟩,
       ⟨.reticLeft e, ((isTrident_eq_true_iff h e).mp ht).1⟩,
       ⟨.reticRight e, ((isTrident_eq_true_iff h e).mp ht).1⟩,
       ⟨.reticMid e, ((isTrident_eq_true_iff h e).mp ht).1⟩,
       ⟨.leaf (extIndexOf h (e1.val, .mid) hiM), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .o0) ((isTrident_eq_true_iff h e).mp ht).2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .mid) ((isTrident_eq_true_iff h e).mp ht).2.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .o1) ((isTrident_eq_true_iff h e).mp ht).2.2.2), rfl⟩} := by
  dsimp only [b5VSet]
  let w := patternB5_exists_witness hb
  let sp := patternB5_spec_of_eq hb w.choose_spec.choose_spec
  rcases EventRecord.retic.inj (w.choose_spec.choose_spec.symm.trans hev) with ⟨hq1eq, _⟩
  have he1eq : sp.choose = e1 :=
    Fin.ext (sp.choose_spec.choose_spec.2.1.symm.trans ((congrArg Prod.fst hq1eq).trans hq1))
  have hEqFun : ∀ {e1' : Fin (n - 1)}, e1' = e1 →
      ∀ {hr1' : h.isValidVertex (.reticMid e1') = true} {ht' : isTrident h e = true}
        {hiM' : isExt h (e1'.val, .mid) = true},
        ({⟨.reticLeft e1', hr1'⟩, ⟨.reticRight e1', hr1'⟩, ⟨.reticMid e1', hr1'⟩,
          ⟨.reticLeft e, ((isTrident_eq_true_iff h e).mp ht').1⟩,
          ⟨.reticRight e, ((isTrident_eq_true_iff h e).mp ht').1⟩,
          ⟨.reticMid e, ((isTrident_eq_true_iff h e).mp ht').1⟩,
          ⟨.leaf (extIndexOf h (e1'.val, .mid) hiM'), rfl⟩,
          ⟨.leaf (extIndexOf h (e.val, .o0) ((isTrident_eq_true_iff h e).mp ht').2.1), rfl⟩,
          ⟨.leaf (extIndexOf h (e.val, .mid) ((isTrident_eq_true_iff h e).mp ht').2.2.1), rfl⟩,
          ⟨.leaf (extIndexOf h (e.val, .o1) ((isTrident_eq_true_iff h e).mp ht').2.2.2), rfl⟩} :
            Finset (ForwardVertex h)) =
        {⟨.reticLeft e1, hr1⟩, ⟨.reticRight e1, hr1⟩, ⟨.reticMid e1, hr1⟩,
         ⟨.reticLeft e, ((isTrident_eq_true_iff h e).mp ht).1⟩,
         ⟨.reticRight e, ((isTrident_eq_true_iff h e).mp ht).1⟩,
         ⟨.reticMid e, ((isTrident_eq_true_iff h e).mp ht).1⟩,
         ⟨.leaf (extIndexOf h (e1.val, .mid) hiM), rfl⟩,
         ⟨.leaf (extIndexOf h (e.val, .o0) ((isTrident_eq_true_iff h e).mp ht).2.1), rfl⟩,
         ⟨.leaf (extIndexOf h (e.val, .mid) ((isTrident_eq_true_iff h e).mp ht).2.2.1), rfl⟩,
         ⟨.leaf (extIndexOf h (e.val, .o1) ((isTrident_eq_true_iff h e).mp ht).2.2.2), rfl⟩} := by
    intro e1' he1' _ _ _; subst he1'; rfl
  exact hEqFun he1eq (ht' := sp.choose_spec.choose_spec.1)

private lemma patternB5_surj {n : ℕ} (h : ForwardHistory n) (S : Finset (ForwardVertex h))
    (hS : h.toPhylogeneticNetwork.IsFringeOccurrence patternB5 S) :
    ∃ (e : Fin (n - 1)) (hb : isPatternB5 h e = true), b5VSet h e hb = S := by
  obtain ⟨φ, hinj, himg, hint, hleaf, hadj⟩ :=
    (PhylogeneticNetwork.isFringeOccurrence_iff _ _ _).mp hS
  let uL1 := φ (.inl (.inl (.inr .left)))
  let uR1 := φ (.inl (.inl (.inr .right)))
  let uM1 := φ (.inl (.inl (.inr .mid)))
  let uL := φ (.inl (.inr .left))
  let uR := φ (.inl (.inr .right))
  let uM := φ (.inl (.inr .mid))
  let w0 := φ (.inr 0); let w1 := φ (.inr 1); let w2 := φ (.inr 2); let w3 := φ (.inr 3)
  have hL1 : h.toPhylogeneticNetwork.IsTreeNode uL1 :=
    isTreeNode_of_fringe_hint hint (.inl (.inr .left)) rfl
  have hR1 : h.toPhylogeneticNetwork.IsTreeNode uR1 :=
    isTreeNode_of_fringe_hint hint (.inl (.inr .right)) rfl
  have hM1 : h.toPhylogeneticNetwork.IsReticNode uM1 :=
    isReticNode_of_fringe_hint hint (.inl (.inr .mid)) rfl
  have hL : h.toPhylogeneticNetwork.IsTreeNode uL :=
    isTreeNode_of_fringe_hint hint (.inr .left) rfl
  have hR : h.toPhylogeneticNetwork.IsTreeNode uR :=
    isTreeNode_of_fringe_hint hint (.inr .right) rfl
  have hM : h.toPhylogeneticNetwork.IsReticNode uM :=
    isReticNode_of_fringe_hint hint (.inr .mid) rfl
  have hneLR : uL ≠ uR := fun hc ↦ by cases hinj hc
  have hneLR1 : uL1 ≠ uR1 := fun hc ↦ by cases hinj hc
  obtain ⟨e, he, hMeq, hLR⟩ := reticMid_parents_of_adj h hM hL hR hneLR
    (hadj _ _ (by decide)) (hadj _ _ (by decide))
  obtain ⟨e1, he1, hMeq1, hLR1⟩ := reticMid_parents_of_adj h hM1 hL1 hR1 hneLR1
    (hadj _ _ (by decide)) (hadj _ _ (by decide))
  have h0 : h.toPhylogeneticNetwork.digraph.Adj uL w0 := hadj _ _ (by decide)
  have hm : h.toPhylogeneticNetwork.digraph.Adj uM w3 := hadj _ _ (by decide)
  have h1 : h.toPhylogeneticNetwork.digraph.Adj uR w1 := hadj _ _ (by decide)
  have hL1L : h.toPhylogeneticNetwork.digraph.Adj uL1 uL := hadj _ _ (by decide)
  have hR1R : h.toPhylogeneticNetwork.digraph.Adj uR1 uR := hadj _ _ (by decide)
  have hM1w2 : h.toPhylogeneticNetwork.digraph.Adj uM1 w2 := hadj _ _ (by decide)
  have hcM1 := adj_reticMid_consumes h he1 (by rw [← hMeq1]; exact hM1w2)
  obtain ⟨hiM1, hw2eq⟩ := consumes_leaf_ext h hcM1 (hleaf 2)
  have hre1 : restExt h e1 [.o0, .o1] = true :=
    (restExt_retic_two_iff he1 .o0 .o1 .mid (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).mpr hiM1
  have hre1' : restExt h e1 [.o1, .o0] = true :=
    (restExt_retic_two_iff he1 .o1 .o0 .mid (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).mpr hiM1
  have himg_eq : Finset.univ.image φ = {uL1, uR1, uM1, uL, uR, uM, w0, w1, w2, w3} := by
    ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨x, rfl⟩
      rcases x with (((x | x) | t) | t) | i
      · exact nomatch x
      · exact nomatch x
      · cases t <;> simp [uL1, uR1, uM1]
      · cases t <;> simp [uL, uR, uM]
      · fin_cases i <;> simp [w0, w1, w2, w3]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨.inl (.inl (.inr .left)), rfl⟩
      · exact ⟨.inl (.inl (.inr .right)), rfl⟩
      · exact ⟨.inl (.inl (.inr .mid)), rfl⟩
      · exact ⟨.inl (.inr .left), rfl⟩
      · exact ⟨.inl (.inr .right), rfl⟩
      · exact ⟨.inl (.inr .mid), rfl⟩
      · exact ⟨.inr 0, rfl⟩
      · exact ⟨.inr 1, rfl⟩
      · exact ⟨.inr 2, rfl⟩
      · exact ⟨.inr 3, rfl⟩
  have hnotM1_L : uL ≠ ⟨.reticMid e1, he1⟩ := fun hc ↦
    isTreeNode_not_isReticNode h hL ((isReticNode_toPhylogeneticNetwork_iff h uL).mpr
      ⟨e1, congrArg Subtype.val hc⟩)
  have hnotM1_R : uR ≠ ⟨.reticMid e1, he1⟩ := fun hc ↦
    isTreeNode_not_isReticNode h hR ((isReticNode_toPhylogeneticNetwork_iff h uR).mpr
      ⟨e1, congrArg Subtype.val hc⟩)
  have hfin6 : ∀ {a1 a2 a3 b1 b2 b3 c0 c1 c2 c3 b1' b2' c0' c1' c2' c3' : ForwardVertex h},
      (b1 = b1' ∧ b2 = b2') ∨ (b1 = b2' ∧ b2 = b1') →
      (c0' = c1 ∧ c1' = c3) ∨ (c0' = c3 ∧ c1' = c1) → c2' = c0 → c3' = c2 →
      ({a1, a2, a3, b1, b2, b3, c0, c1, c2, c3} : Finset (ForwardVertex h)) =
        {a1, a2, a3, b1', b2', b3, c0', c1', c2', c3'} := by
    intro a1 a2 a3 b1 b2 b3 c0 c1 c2 c3 b1' b2' c0' c1' c2' c3' hb hc hc0 hc2
    subst hc0 hc2
    have htop : ({a1, a2, a3, b1, b2, b3, c2', c1, c3', c3} : Finset (ForwardVertex h)) =
        {a1, a2, a3, b1, b2, b3, c0', c1', c2', c3'} :=
      congrArg _ (congrArg _ (congrArg _ (congrArg _ (congrArg _ (congrArg _
        (finset4_b5_tail _ _ _ _ hc).symm)))))
    rw [htop]
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact congrArg _ (congrArg _ (congrArg _ (Finset.insert_comm _ _ _)))
  rcases hLR with ⟨hLeq, hReq⟩ | ⟨hLeq, hReq⟩
  · rw [hLeq] at h0; rw [hMeq] at hm; rw [hReq] at h1
    obtain ⟨ht, hw0, hwm, hw1⟩ :=
      isTrident_of_reticMid_three_leaves h he h0 hm h1 (hleaf 0) (hleaf 3) (hleaf 1)
    rcases hLR1 with ⟨hL1eq, hR1eq⟩ | ⟨hL1eq, hR1eq⟩
    · have hcL := adj_reticLeft_of_ne h he1 (by rw [← hL1eq]; exact hL1L) hnotM1_L
      have hcR := adj_reticRight_of_ne h he1 (by rw [← hR1eq]; exact hR1R) hnotM1_R
      rw [hLeq] at hcL; rw [hReq] at hcR
      have hev_e := events_retic_of_consumes_left_right hcL hcR
      have hb5 : isPatternB5 h e = true := by
        rw [isPatternB5_def, ht, hev_e]
        simp only [e1.isLt, ↓reduceDIte, decide_true, Bool.true_and, LineageSlot.isOuter_o0,
          LineageSlot.isOuter_o1, hre1, Bool.and_true]
        exact he1
      refine ⟨e, hb5, ?_⟩
      rw [b5VSet_eq_of_events h hb5 hev_e rfl he1 ht hiM1, ← himg, himg_eq, hL1eq, hR1eq,
        hMeq1, hMeq]
      exact hfin6 (Or.inl ⟨hLeq.symm, hReq.symm⟩) (Or.inl ⟨hw0, hw1⟩) hw2eq hwm
    · have hcL := adj_reticRight_of_ne h he1 (by rw [← hL1eq]; exact hL1L) hnotM1_L
      have hcR := adj_reticLeft_of_ne h he1 (by rw [← hR1eq]; exact hR1R) hnotM1_R
      rw [hLeq] at hcL; rw [hReq] at hcR
      have hev_e := events_retic_of_consumes_left_right hcL hcR
      have hb5 : isPatternB5 h e = true := by
        rw [isPatternB5_def, ht, hev_e]
        simp only [e1.isLt, ↓reduceDIte, decide_true, Bool.true_and, LineageSlot.isOuter_o1,
          LineageSlot.isOuter_o0, hre1', Bool.and_true]
        exact he1
      refine ⟨e, hb5, ?_⟩
      rw [b5VSet_eq_of_events h hb5 hev_e rfl he1 ht hiM1, ← himg, himg_eq, hL1eq, hR1eq,
        hMeq1, hMeq, Finset.insert_comm (⟨.reticLeft e1, he1⟩ : ForwardVertex h)]
      exact hfin6 (Or.inl ⟨hLeq.symm, hReq.symm⟩) (Or.inl ⟨hw0, hw1⟩) hw2eq hwm
  · rw [hReq] at h1; rw [hMeq] at hm; rw [hLeq] at h0
    obtain ⟨ht, hw1, hwm, hw0⟩ :=
      isTrident_of_reticMid_three_leaves h he h1 hm h0 (hleaf 1) (hleaf 3) (hleaf 0)
    rcases hLR1 with ⟨hL1eq, hR1eq⟩ | ⟨hL1eq, hR1eq⟩
    · have hcL := adj_reticLeft_of_ne h he1 (by rw [← hL1eq]; exact hL1L) hnotM1_L
      have hcR := adj_reticRight_of_ne h he1 (by rw [← hR1eq]; exact hR1R) hnotM1_R
      rw [hLeq] at hcL; rw [hReq] at hcR
      have hev_e := events_retic_of_consumes_left_right hcR hcL
      have hb5 : isPatternB5 h e = true := by
        rw [isPatternB5_def, ht, hev_e]
        simp only [e1.isLt, ↓reduceDIte, decide_true, Bool.true_and, LineageSlot.isOuter_o1,
          LineageSlot.isOuter_o0, hre1', Bool.and_true]
        exact he1
      refine ⟨e, hb5, ?_⟩
      rw [b5VSet_eq_of_events h hb5 hev_e rfl he1 ht hiM1, ← himg, himg_eq, hL1eq, hR1eq,
        hMeq1, hMeq]
      exact hfin6 (Or.inr ⟨hReq.symm, hLeq.symm⟩) (Or.inr ⟨hw0, hw1⟩) hw2eq hwm
    · have hcL := adj_reticRight_of_ne h he1 (by rw [← hL1eq]; exact hL1L) hnotM1_L
      have hcR := adj_reticLeft_of_ne h he1 (by rw [← hR1eq]; exact hR1R) hnotM1_R
      rw [hLeq] at hcL; rw [hReq] at hcR
      have hev_e := events_retic_of_consumes_left_right hcR hcL
      have hb5 : isPatternB5 h e = true := by
        rw [isPatternB5_def, ht, hev_e]
        simp only [e1.isLt, ↓reduceDIte, decide_true, Bool.true_and, LineageSlot.isOuter_o0,
          LineageSlot.isOuter_o1, hre1, Bool.and_true]
        exact he1
      refine ⟨e, hb5, ?_⟩
      rw [b5VSet_eq_of_events h hb5 hev_e rfl he1 ht hiM1, ← himg, himg_eq, hL1eq, hR1eq,
        hMeq1, hMeq, Finset.insert_comm (⟨.reticLeft e1, he1⟩ : ForwardVertex h)]
      exact hfin6 (Or.inr ⟨hReq.symm, hLeq.symm⟩) (Or.inr ⟨hw0, hw1⟩) hw2eq hwm

/-- Graph-theoretic occurrence count of `patternB5` in `h.toPhylogeneticNetwork` equals
`countB5 h`. -/
theorem fringeOccurrenceCount_patternB5 {n : ℕ} (h : ForwardHistory n) :
    h.toPhylogeneticNetwork.fringeOccurrenceCount patternB5 = countB5 h := by
  rw [PhylogeneticNetwork.fringeOccurrenceCount_def, countB5_def]
  let S_e := Finset.univ.filter fun e : Fin (n - 1) ↦ isPatternB5 h e = true
  have hcard : (∑ e : Fin (n - 1), if isPatternB5 h e then 1 else 0) = S_e.card := by simp [S_e]
  rw [hcard]; symm
  refine Finset.card_bij (fun e he ↦ b5VSet h e (Finset.mem_filter.mp he).2) ?_ ?_ ?_
  · intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    let hb := (Finset.mem_filter.mp he).2
    exact patternB5_vset_mem_eq h hb (patternB5_exists_witness hb).choose_spec.choose_spec
  · intro e1 he1 e2 he2 hEq
    have hb1 := (Finset.mem_filter.mp he1).2
    have hb2 := (Finset.mem_filter.mp he2).2
    let w1 := patternB5_exists_witness hb1
    let w2 := patternB5_exists_witness hb2
    let sp1 := patternB5_spec_of_eq hb1 w1.choose_spec.choose_spec
    let sp2 := patternB5_spec_of_eq hb2 w2.choose_spec.choose_spec
    have hlt1 := sp1.choose_spec.choose_spec.2.2.2.2.2
    have hlt2 := sp2.choose_spec.choose_spec.2.2.2.2.2
    have hmem1 : ⟨.reticMid e1, ((isTrident_eq_true_iff h e1).mp
        sp1.choose_spec.choose_spec.1).1⟩ ∈ b5VSet h e2 hb2 := by
      rw [← hEq]; simp [b5VSet]
    have hmem2 : ⟨.reticMid e2, ((isTrident_eq_true_iff h e2).mp
        sp2.choose_spec.choose_spec.1).1⟩ ∈ b5VSet h e1 hb1 := by
      rw [hEq]; simp [b5VSet]
    simp only [b5VSet, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
      RawVertex.reticMid.injEq, reduceCtorEq, false_or, or_false] at hmem1 hmem2
    rcases hmem1 with h1 | h1
    · rcases hmem2 with h2 | h2
      · have h12 : e1.val < e2.val := by rw [h1]; exact hlt2
        have h21 : e2.val < e1.val := by rw [h2]; exact hlt1
        omega
      · exact h2.symm
    · exact h1
  · intro S hS
    obtain ⟨e, hb, heq⟩ := patternB5_surj h S (Finset.mem_filter.mp hS).2
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, heq⟩

end PatternB5Bridge

end Papers.arxiv_2204_07676
