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
# Occurrence Bridge for Height-`2` Sporadic Pattern `(b-iv)`

Proves exact equality between `h.toPhylogeneticNetwork.fringeOccurrenceCount patternB4` and
`countB4 h`.
-/

public section

namespace Papers.arxiv_2204_07676

open Finset PhylogeneticTree ForwardHistory

section PatternB4Bridge

private lemma patternB4_exists_witness {n : ℕ} {h : ForwardHistory n} {e : Fin (n - 1)}
    (hb : isPatternB4 h e = true) :
    ∃ p1 p2 : Lineage, h.events e = .retic p1 p2 := by
  rw [isPatternB4_def] at hb
  by_cases ht_b : isTrident h e = true
  · cases hev : h.events e <;> simp [ht_b, hev] at hb
    exact ⟨_, _, rfl⟩
  · rw [Bool.eq_false_iff.mpr ht_b] at hb; simp at hb

private lemma patternB4_spec_of_eq {n : ℕ} {h : ForwardHistory n} {e : Fin (n - 1)}
    {p1 p2 : Lineage} (hb : isPatternB4 h e = true) (hev : h.events e = .retic p1 p2) :
    ∃ (e1 : Fin (n - 1)) (_hr1 : h.isValidVertex (.reticMid e1) = true),
      isTrident h e = true ∧ p1.1 = e1.val ∧ p2.1 = e1.val ∧
      ((p1.2.isOuter = true ∧ p2.2 = .mid) ∨ (p1.2 = .mid ∧ p2.2.isOuter = true)) ∧
      isExt h (e1.val, if p1.2 = .o0 ∨ p2.2 = .o0 then .o1 else .o0) = true ∧ e1.val < e.val := by
  rw [isPatternB4_def] at hb
  by_cases ht_b : isTrident h e = true
  · rw [ht_b, hev] at hb; dsimp only at hb
    split_ifs at hb with he1lt
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hb
    rcases hb with ⟨⟨⟨he1eq, hr1⟩, hslots⟩, hre1⟩
    let e1 : Fin (n - 1) := ⟨p1.1, he1lt⟩
    have hm1 : p1 ∈ (h.events e).parents := by rw [hev]; exact List.mem_cons_self
    have hcase : (p1.2.isOuter = true ∧ p2.2 = .mid) ∨
        (p1.2 = .mid ∧ p2.2.isOuter = true) := by
      rcases hslots with ⟨ho, hm⟩ | ⟨hm, ho⟩
      · exact Or.inl ⟨ho, slot_eq_mid_of_isMid hm⟩
      · exact Or.inr ⟨slot_eq_mid_of_isMid hm, ho⟩
    have hre' : isExt h (e1.val, if p1.2 = .o0 ∨ p2.2 = .o0 then .o1 else .o0) = true := by
      rcases hcase with ⟨ho, hm⟩ | ⟨hm, ho⟩
      · rcases slot_eq_o0_or_o1_of_isOuter ho with hp | hp <;> rw [hp, hm] at hre1 ⊢
        · simp only [true_or, ↓reduceIte]
          exact (restExt_retic_two_iff hr1 .o0 .mid .o1 (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)).mp hre1
        · simp only [reduceCtorEq, or_self, ↓reduceIte]
          exact (restExt_retic_two_iff hr1 .o1 .mid .o0 (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)).mp hre1
      · rcases slot_eq_o0_or_o1_of_isOuter ho with hp | hp <;> rw [hm, hp] at hre1 ⊢
        · simp only [or_true, ↓reduceIte]
          exact (restExt_retic_two_iff hr1 .mid .o0 .o1 (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)).mp hre1
        · simp only [reduceCtorEq, or_self, ↓reduceIte]
          exact (restExt_retic_two_iff hr1 .mid .o1 .o0 (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)).mp hre1
    exact ⟨e1, hr1, ht_b, rfl, he1eq.symm, hcase, hre', h.event_parent_lt e hm1⟩
  · rw [Bool.eq_false_iff.mpr ht_b] at hb; simp at hb

private lemma reticTriple_ne_of_rank_ne {n : ℕ} {h : ForwardHistory n} {e1 e : Fin (n - 1)}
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

private lemma patternB4_vset_mem_eq {n : ℕ} (h : ForwardHistory n) {e : Fin (n - 1)}
    {p1 p2 : Lineage} (hb : isPatternB4 h e = true) (hev : h.events e = .retic p1 p2) :
    let sp := patternB4_spec_of_eq hb hev
    let e1 := sp.choose
    let ht := (isTrident_eq_true_iff h e).mp sp.choose_spec.choose_spec.1
    h.toPhylogeneticNetwork.IsFringeOccurrence patternB4
      {⟨.reticLeft e1, sp.choose_spec.choose⟩, ⟨.reticRight e1, sp.choose_spec.choose⟩,
       ⟨.reticMid e1, sp.choose_spec.choose⟩,
       ⟨.reticLeft e, ht.1⟩, ⟨.reticRight e, ht.1⟩, ⟨.reticMid e, ht.1⟩,
       ⟨.leaf (extIndexOf h (e1.val, if p1.2 = .o0 ∨ p2.2 = .o0 then .o1 else .o0)
         sp.choose_spec.choose_spec.2.2.2.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .o0) ht.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .mid) ht.2.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .o1) ht.2.2.2), rfl⟩} := by
  intro sp e1 ht
  have hr1 := sp.choose_spec.choose
  have hsp := sp.choose_spec.choose_spec
  have hp1e : p1.1 = e1.val := hsp.2.1
  have hp2e : p2.1 = e1.val := hsp.2.2.1
  have hlt := hsp.2.2.2.2.2
  let sO : LineageSlot := if p1.2 = .o0 ∨ p2.2 = .o0 then .o1 else .o0
  let sFeed : LineageSlot := if p1.2 = .o0 ∨ p2.2 = .o0 then .o0 else .o1
  have hOuterMid : (p1.2 = sFeed ∧ p2.2 = .mid) ∨ (p1.2 = .mid ∧ p2.2 = sFeed) := by
    rcases hsp.2.2.2.1 with ⟨ho, hm⟩ | ⟨hm, ho⟩
    · rcases slot_eq_o0_or_o1_of_isOuter ho with h1 | h1 <;> rw [h1] <;>
        exact Or.inl ⟨by dsimp only [sFeed]; rw [h1, hm]; decide, hm⟩
    · rcases slot_eq_o0_or_o1_of_isOuter ho with h2 | h2 <;> rw [h2] <;>
        exact Or.inr ⟨hm, by dsimp only [sFeed]; rw [hm, h2]; decide⟩
  let uL1 : ForwardVertex h :=
    if sFeed = .o0 then ⟨.reticLeft e1, hr1⟩ else ⟨.reticRight e1, hr1⟩
  let uR1 : ForwardVertex h :=
    if sFeed = .o0 then ⟨.reticRight e1, hr1⟩ else ⟨.reticLeft e1, hr1⟩
  let uM1 : ForwardVertex h := ⟨.reticMid e1, hr1⟩
  let bLeft : Bool := decide (p1.2 = sFeed)
  let uL : ForwardVertex h := if bLeft then ⟨.reticLeft e, ht.1⟩ else ⟨.reticRight e, ht.1⟩
  let uR : ForwardVertex h := if bLeft then ⟨.reticRight e, ht.1⟩ else ⟨.reticLeft e, ht.1⟩
  let uM : ForwardVertex h := ⟨.reticMid e, ht.1⟩
  let lO1 : ForwardVertex h := ⟨.leaf (extIndexOf h (e1.val, sO) hsp.2.2.2.2.1), rfl⟩
  let l0 : ForwardVertex h := ⟨.leaf (extIndexOf h (e.val, .o0) ht.2.1), rfl⟩
  let l1 : ForwardVertex h := ⟨.leaf (extIndexOf h (e.val, .o1) ht.2.2.2), rfl⟩
  let lm : ForwardVertex h := ⟨.leaf (extIndexOf h (e.val, .mid) ht.2.2.1), rfl⟩
  let lL : ForwardVertex h := if bLeft then l0 else l1
  let lR : ForwardVertex h := if bLeft then l1 else l0
  let φ : patternB4.Vertex → ForwardVertex h
    | .inl (.inl (.inl (.inl u))) => nomatch u
    | .inl (.inl (.inl (.inr u))) => nomatch u
    | .inl (.inl (.inr .left)) => uL1
    | .inl (.inl (.inr .right)) => uR1
    | .inl (.inl (.inr .mid)) => uM1
    | .inl (.inr .left) => uL | .inl (.inr .right) => uR | .inl (.inr .mid) => uM
    | .inr 0 => lL | .inr 1 => lO1 | .inr 2 => lR | .inr 3 => lm
  let lin : Fin 4 → Lineage
    | 0 => (e.val, if bLeft then .o0 else .o1) | 1 => (e1.val, sO)
    | 2 => (e.val, if bLeft then .o1 else .o0) | 3 => (e.val, .mid)
  have hne_e_val : e1.val ≠ e.val := Nat.ne_of_lt hlt
  have hlinInj : Function.Injective lin := fun a b hab ↦ by
    rcases Bool.eq_false_or_eq_true bLeft with hbL | hbL <;>
      fin_cases a <;> fin_cases b <;> dsimp only [lin] at hab <;>
      (try simp only [hbL, Bool.false_eq_true, ↓reduceIte] at hab) <;>
      first
      | rfl
      | (injection hab with h1 h2
         first | exact absurd h1 hne_e_val | exact absurd h1.symm hne_e_val |
           exact absurd h2 (by decide))
  have hne_e : e1 ≠ e := fun hc ↦ absurd (congrArg Fin.val hc) hne_e_val
  have hmem1 : ∀ t1 : ReticTriple, (φ (.inl (.inl (.inr t1)))).1 = .reticLeft e1 ∨
      (φ (.inl (.inl (.inr t1)))).1 = .reticRight e1 ∨
      (φ (.inl (.inl (.inr t1)))).1 = .reticMid e1 := fun t1 ↦ by
    dsimp only [φ, uL1, uR1, uM1]
    cases t1 <;> split_ifs <;> simp
  have hmem2 : ∀ t2 : ReticTriple, (φ (.inl (.inr t2))).1 = .reticLeft e ∨
      (φ (.inl (.inr t2))).1 = .reticRight e ∨
      (φ (.inl (.inr t2))).1 = .reticMid e := fun t2 ↦ by
    dsimp only [φ, uL, uR, uM]
    cases t2 <;> split_ifs <;> simp
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_⟩
  · refine injective_of_internal_and_leaves h φ ?_ ?_ lin ?_ hlinInj
    · intro x y hEq
      cases x with
      | inl x =>
        cases x with
        | inl x => cases x with | inl x => exact nomatch x | inr x => exact nomatch x
        | inr t1 =>
          cases y with
          | inr t2 => exact absurd hEq (reticTriple_ne_of_rank_ne hne_e _ _ (hmem1 t1) (hmem2 t2))
          | inl y =>
            cases y with
            | inl y => cases y with | inl y => exact nomatch y | inr y => exact nomatch y
            | inr t2 =>
              dsimp only [φ, uL1, uR1, uM1] at hEq
              cases t1 <;> cases t2 <;> first
              | rfl
              | (by_cases hsf : sFeed = .o0 <;> simp only [hsf, ↓reduceIte] at hEq <;> cases hEq)
      | inr t1 =>
        cases y with
        | inl y =>
          cases y with
          | inl y => cases y with | inl y => exact nomatch y | inr y => exact nomatch y
          | inr t2 =>
            exact absurd hEq.symm (reticTriple_ne_of_rank_ne hne_e _ _ (hmem1 t2) (hmem2 t1))
        | inr t2 =>
          dsimp only [φ, uL, uR, uM] at hEq
          cases t1 <;> cases t2 <;> first
          | rfl
          | (cases hbL : bLeft <;> simp only [hbL, ↓reduceIte, Bool.false_eq_true] at hEq <;>
              cases hEq)
    · intro x j
      cases x with
      | inl x =>
        cases x with
        | inl x => cases x with | inl x => exact nomatch x | inr x => exact nomatch x
        | inr t => cases t <;> by_cases hsf : sFeed = .o0 <;> simp [φ, uL1, uR1, uM1, hsf]
      | inr t => cases t <;> cases hbL : bLeft <;> simp [φ, uL, uR, uM, hbL]
    · intro i; fin_cases i
      · cases hbL : bLeft <;>
          simp only [φ, lin, lL, l0, l1, hbL, Bool.false_eq_true, ↓reduceIte] <;>
          [exact ⟨ht.2.2.2, trivial⟩; exact ⟨ht.2.1, trivial⟩]
      · exact ⟨hsp.2.2.2.2.1, rfl⟩
      · cases hbL : bLeft <;>
          simp only [φ, lin, lR, l0, l1, hbL, Bool.false_eq_true, ↓reduceIte] <;>
          [exact ⟨ht.2.1, trivial⟩; exact ⟨ht.2.2.2, trivial⟩]
      · exact ⟨ht.2.2.1, rfl⟩
  · ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨x, rfl⟩
      rcases x with (((x | x) | t) | t) | i
      · exact nomatch x
      · exact nomatch x
      · cases t <;> by_cases hsf : sFeed = .o0 <;> simp [φ, uL1, uR1, uM1, hsf]
      · cases t <;> cases hbL : bLeft <;> simp [φ, uL, uR, uM, hbL]
      · fin_cases i <;> cases hbL : bLeft <;> simp [φ, lL, lO1, lR, lm, l0, l1, sO, hbL]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · by_cases hsf : sFeed = .o0
        · exact ⟨.inl (.inl (.inr .left)), by simp [φ, uL1, hsf]⟩
        · exact ⟨.inl (.inl (.inr .right)), by simp [φ, uR1, hsf]⟩
      · by_cases hsf : sFeed = .o0
        · exact ⟨.inl (.inl (.inr .right)), by simp [φ, uR1, hsf]⟩
        · exact ⟨.inl (.inl (.inr .left)), by simp [φ, uL1, hsf]⟩
      · exact ⟨.inl (.inl (.inr .mid)), rfl⟩
      · cases hbL : bLeft
        · exact ⟨.inl (.inr .right), by simp [φ, uR, hbL]⟩
        · exact ⟨.inl (.inr .left), by simp [φ, uL, hbL]⟩
      · cases hbL : bLeft
        · exact ⟨.inl (.inr .left), by simp [φ, uL, hbL]⟩
        · exact ⟨.inl (.inr .right), by simp [φ, uR, hbL]⟩
      · exact ⟨.inl (.inr .mid), rfl⟩
      · exact ⟨.inr 1, rfl⟩
      · cases hbL : bLeft
        · exact ⟨.inr 2, by simp only [φ, lR, l0, hbL, Bool.false_eq_true, ↓reduceIte]⟩
        · exact ⟨.inr 0, by simp only [φ, lL, l0, hbL, ↓reduceIte]⟩
      · exact ⟨.inr 3, rfl⟩
      · cases hbL : bLeft
        · exact ⟨.inr 0, by simp only [φ, lL, l1, hbL, Bool.false_eq_true, ↓reduceIte]⟩
        · exact ⟨.inr 2, by simp only [φ, lR, l1, hbL, ↓reduceIte]⟩
  · intro x; rcases x with ((x | x) | t) | t
    · exact nomatch x
    · exact nomatch x
    · cases t
      · change if false then _ else _; simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hsf : sFeed = .o0 <;> simp only [φ, uL1, hsf, ↓reduceIte]
        · exact (isTreeNode_toPhylogeneticNetwork_iff h _).mpr (Or.inr (Or.inl ⟨e1, rfl⟩))
        · exact (isTreeNode_toPhylogeneticNetwork_iff h _).mpr (Or.inr (Or.inr ⟨e1, rfl⟩))
      · change if false then _ else _; simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hsf : sFeed = .o0 <;> simp only [φ, uR1, hsf, ↓reduceIte]
        · exact (isTreeNode_toPhylogeneticNetwork_iff h _).mpr (Or.inr (Or.inr ⟨e1, rfl⟩))
        · exact (isTreeNode_toPhylogeneticNetwork_iff h _).mpr (Or.inr (Or.inl ⟨e1, rfl⟩))
      · change if true then _ else _; simp only [↓reduceIte]
        exact (isReticNode_toPhylogeneticNetwork_iff h uM1).mpr ⟨e1, rfl⟩
    · cases t
      · change if false then _ else _; simp only [Bool.false_eq_true, ↓reduceIte]
        cases hbL : bLeft <;> simp only [φ, uL, hbL, ↓reduceIte, Bool.false_eq_true]
        · exact (isTreeNode_toPhylogeneticNetwork_iff h _).mpr (Or.inr (Or.inr ⟨e, rfl⟩))
        · exact (isTreeNode_toPhylogeneticNetwork_iff h _).mpr (Or.inr (Or.inl ⟨e, rfl⟩))
      · change if false then _ else _; simp only [Bool.false_eq_true, ↓reduceIte]
        cases hbL : bLeft <;> simp only [φ, uR, hbL, ↓reduceIte, Bool.false_eq_true]
        · exact (isTreeNode_toPhylogeneticNetwork_iff h _).mpr (Or.inr (Or.inl ⟨e, rfl⟩))
        · exact (isTreeNode_toPhylogeneticNetwork_iff h _).mpr (Or.inr (Or.inr ⟨e, rfl⟩))
      · change if true then _ else _; simp only [↓reduceIte]
        exact (isReticNode_toPhylogeneticNetwork_iff h uM).mpr ⟨e, rfl⟩
  · intro i; fin_cases i
    · cases hbL : bLeft <;> simp only [φ, lL, hbL, Bool.false_eq_true, ↓reduceIte]
      · exact (isLeaf_toPhylogeneticNetwork_iff' h l1).mpr ⟨_, rfl⟩
      · exact (isLeaf_toPhylogeneticNetwork_iff' h l0).mpr ⟨_, rfl⟩
    · exact (isLeaf_toPhylogeneticNetwork_iff' h lO1).mpr ⟨_, rfl⟩
    · cases hbL : bLeft <;> simp only [φ, lR, hbL, Bool.false_eq_true, ↓reduceIte]
      · exact (isLeaf_toPhylogeneticNetwork_iff' h l0).mpr ⟨_, rfl⟩
      · exact (isLeaf_toPhylogeneticNetwork_iff' h l1).mpr ⟨_, rfl⟩
    · exact (isLeaf_toPhylogeneticNetwork_iff' h lm).mpr ⟨_, rfl⟩
  · intro x y hxy
    have hsF_ne : sFeed = .o0 ∨ sFeed = .o1 := by
      dsimp only [sFeed]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases x with (((x | x) | t1) | t1) | i
    · exact nomatch x
    · exact nomatch x
    · rcases y with (((y | y) | t2) | t2) | j
      · exact nomatch y
      · exact nomatch y
      · cases t1 <;> cases t2 <;>
          first
          | exact absurd hxy (by decide +revert)
          | (rcases hsF_ne with hsf | hsf <;>
              simp only [φ, uL1, uR1, uM1, hsf, ↓reduceIte, reduceCtorEq] <;>
              first | exact adj_reticLeft_reticMid h hr1 | exact adj_reticRight_reticMid h hr1)
      · cases t1 <;> cases t2 <;> first
          | exact absurd hxy (by decide +revert)
          | (rcases hOuterMid with ⟨hp1, _⟩ | ⟨hp1m, hp2⟩
             · have hbT : bLeft = true := by simp [bLeft, hp1]
               rcases hsF_ne with hsf | hsf
               · have hp1' : p1 = (e1.val, .o0) := Prod.ext hp1e (hp1.trans hsf)
                 simp only [φ, uL1, uL, hsf, hbT, ↓reduceIte]
                 exact adj_reticLeft_of_consumes h hr1 ⟨p2, by rwa [← hp1']⟩
               · have hp1' : p1 = (e1.val, .o1) := Prod.ext hp1e (hp1.trans hsf)
                 simp only [φ, uL1, uL, hsf, hbT, ↓reduceIte, reduceCtorEq]
                 exact adj_reticRight_of_consumes h hr1 ⟨p2, by rwa [← hp1']⟩
             · have hbF : bLeft = false := by
                 simp only [bLeft, decide_eq_false_iff_not, hp1m]
                 rcases hsF_ne with hsf | hsf <;> rw [hsf] <;> decide
               rcases hsF_ne with hsf | hsf
               · have hp2' : p2 = (e1.val, .o0) := Prod.ext hp2e (hp2.trans hsf)
                 simp only [φ, uL1, uL, hsf, hbF, ↓reduceIte, Bool.false_eq_true]
                 exact adj_reticLeft_of_consumes h hr1 ⟨p1, by rwa [← hp2']⟩
               · have hp2' : p2 = (e1.val, .o1) := Prod.ext hp2e (hp2.trans hsf)
                 simp only [φ, uL1, uL, hsf, hbF, ↓reduceIte, reduceCtorEq, Bool.false_eq_true]
                 exact adj_reticRight_of_consumes h hr1 ⟨p1, by rwa [← hp2']⟩)
          | (rcases hOuterMid with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
             · have hbT : bLeft = true := by simp [bLeft, hp1]
               have hp2' : p2 = (e1.val, .mid) := Prod.ext hp2e hp2
               simp only [φ, uM1, uR, hbT, ↓reduceIte]
               refine adj_reticMid_of_consumes h hr1 ?_
               exact ⟨p1, by rwa [← hp2']⟩
             · have hbF : bLeft = false := by
                 simp only [bLeft, decide_eq_false_iff_not, hp1]
                 intro hc; rcases hsF_ne with hsf | hsf <;> rw [hsf] at hc <;> cases hc
               have hp1' : p1 = (e1.val, .mid) := Prod.ext hp1e hp1
               simp only [φ, uM1, uR, hbF, ↓reduceIte, Bool.false_eq_true]
               refine adj_reticMid_of_consumes h hr1 ?_
               exact ⟨p2, by rwa [← hp1']⟩)
      · cases t1 <;> fin_cases j <;> first
          | exact absurd hxy (by decide +revert)
          | (dsimp only [φ]
             rcases hsF_ne with hsf | hsf
             · have hsO : sO = .o1 := by
                 dsimp only [sO, sFeed] at hsf ⊢; split_ifs at hsf ⊢; simp at hsf ⊢
               simp only [uR1, lO1, hsf, ↓reduceIte]
               have hl := extLineages_extIndexOf h (e1.val, sO) hsp.2.2.2.2.1
               exact adj_reticRight_of_consumes h hr1 (hl.trans (congrArg (e1.val, ·) hsO))
             · have hsO : sO = .o0 := by
                 dsimp only [sO, sFeed] at hsf ⊢; split_ifs at hsf ⊢; simp at hsf ⊢
               simp only [uR1, lO1, hsf, ↓reduceIte, reduceCtorEq]
               have hl := extLineages_extIndexOf h (e1.val, sO) hsp.2.2.2.2.1
               exact adj_reticLeft_of_consumes h hr1 (hl.trans (congrArg (e1.val, ·) hsO)))
    · rcases y with (((y | y) | t2) | t2) | j
      · exact nomatch y
      · exact nomatch y
      · exact absurd hxy (by cases t1 <;> cases t2 <;> decide +revert)
      · cases t1 <;> cases t2 <;>
          first
          | exact absurd hxy (by decide +revert)
          | (cases hbL : bLeft <;> simp only [φ, uL, uR, uM, hbL, ↓reduceIte, Bool.false_eq_true]
             · exact adj_reticRight_reticMid h ht.1
             · exact adj_reticLeft_reticMid h ht.1)
          | (cases hbL : bLeft <;> simp only [φ, uL, uR, uM, hbL, ↓reduceIte, Bool.false_eq_true]
             · exact adj_reticLeft_reticMid h ht.1
             · exact adj_reticRight_reticMid h ht.1)
      · cases t1 <;> fin_cases j <;> dsimp only [φ] <;>
          first
          | exact absurd hxy (by decide +revert)
          | (cases hbL : bLeft <;> simp only [uL, lL, l0, l1, hbL, ↓reduceIte, Bool.false_eq_true]
             · exact adj_reticRight_of_consumes h ht.1
                 (extLineages_extIndexOf h (e.val, .o1) ht.2.2.2)
             · exact adj_reticLeft_of_consumes h ht.1
                 (extLineages_extIndexOf h (e.val, .o0) ht.2.1))
          | (cases hbL : bLeft <;> simp only [uR, lR, l0, l1, hbL, ↓reduceIte, Bool.false_eq_true]
             · exact adj_reticLeft_of_consumes h ht.1
                 (extLineages_extIndexOf h (e.val, .o0) ht.2.1)
             · exact adj_reticRight_of_consumes h ht.1
                 (extLineages_extIndexOf h (e.val, .o1) ht.2.2.2))
          | exact adj_reticMid_of_consumes h ht.1 (extLineages_extIndexOf h (e.val, .mid) ht.2.2.1)
    · exact absurd hxy (by cases hxy)

private noncomputable def b4VSet {n : ℕ} (h : ForwardHistory n) (e : Fin (n - 1))
    (hb : isPatternB4 h e = true) : Finset (ForwardVertex h) :=
  let w := patternB4_exists_witness hb
  let sp := patternB4_spec_of_eq hb w.choose_spec.choose_spec
  let e1 := sp.choose
  let ht := (isTrident_eq_true_iff h e).mp sp.choose_spec.choose_spec.1
  {⟨.reticLeft e1, sp.choose_spec.choose⟩, ⟨.reticRight e1, sp.choose_spec.choose⟩,
   ⟨.reticMid e1, sp.choose_spec.choose⟩,
   ⟨.reticLeft e, ht.1⟩, ⟨.reticRight e, ht.1⟩, ⟨.reticMid e, ht.1⟩,
   ⟨.leaf (extIndexOf h (e1.val, if w.choose.2 = .o0 ∨ w.choose_spec.choose.2 = .o0 then .o1
     else .o0) sp.choose_spec.choose_spec.2.2.2.2.1), rfl⟩,
   ⟨.leaf (extIndexOf h (e.val, .o0) ht.2.1), rfl⟩,
   ⟨.leaf (extIndexOf h (e.val, .mid) ht.2.2.1), rfl⟩,
   ⟨.leaf (extIndexOf h (e.val, .o1) ht.2.2.2), rfl⟩}

private lemma b4VSet_eq_of_events {n : ℕ} (h : ForwardHistory n) {e e1 : Fin (n - 1)}
    {q1 q2 : Lineage} (hb : isPatternB4 h e = true) (hev : h.events e = .retic q1 q2)
    (hq1 : q1.1 = e1.val) (hr1 : h.isValidVertex (.reticMid e1) = true)
    (ht : isTrident h e = true) (sO : LineageSlot)
    (hsO : (if q1.2 = .o0 ∨ q2.2 = .o0 then LineageSlot.o1 else .o0) = sO)
    (hiO : isExt h (e1.val, sO) = true) :
    b4VSet h e hb =
      {⟨.reticLeft e1, hr1⟩, ⟨.reticRight e1, hr1⟩, ⟨.reticMid e1, hr1⟩,
       ⟨.reticLeft e, ((isTrident_eq_true_iff h e).mp ht).1⟩,
       ⟨.reticRight e, ((isTrident_eq_true_iff h e).mp ht).1⟩,
       ⟨.reticMid e, ((isTrident_eq_true_iff h e).mp ht).1⟩,
       ⟨.leaf (extIndexOf h (e1.val, sO) hiO), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .o0) ((isTrident_eq_true_iff h e).mp ht).2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .mid) ((isTrident_eq_true_iff h e).mp ht).2.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .o1) ((isTrident_eq_true_iff h e).mp ht).2.2.2), rfl⟩} := by
  dsimp only [b4VSet]
  let w := patternB4_exists_witness hb
  let sp := patternB4_spec_of_eq hb w.choose_spec.choose_spec
  rcases EventRecord.retic.inj (w.choose_spec.choose_spec.symm.trans hev) with ⟨hq1eq, hq2eq⟩
  have he1eq : sp.choose = e1 :=
    Fin.ext (sp.choose_spec.choose_spec.2.1.symm.trans ((congrArg Prod.fst hq1eq).trans hq1))
  have hsOeq : (if w.choose.2 = .o0 ∨ w.choose_spec.choose.2 = .o0 then LineageSlot.o1 else .o0) =
      sO := by
    have hfst := congrArg (fun x : Lineage ↦ x.2 = .o0) hq1eq
    have hsnd := congrArg (fun x : Lineage ↦ x.2 = .o0) hq2eq
    simp only [hfst, hsnd]; exact hsO
  have hEqFun : ∀ {e1' : Fin (n - 1)} {sO' : LineageSlot}, e1' = e1 → sO' = sO →
      ∀ {hr1' : h.isValidVertex (.reticMid e1') = true} {ht' : isTrident h e = true}
        {hiO' : isExt h (e1'.val, sO') = true},
        ({⟨.reticLeft e1', hr1'⟩, ⟨.reticRight e1', hr1'⟩, ⟨.reticMid e1', hr1'⟩,
          ⟨.reticLeft e, ((isTrident_eq_true_iff h e).mp ht').1⟩,
          ⟨.reticRight e, ((isTrident_eq_true_iff h e).mp ht').1⟩,
          ⟨.reticMid e, ((isTrident_eq_true_iff h e).mp ht').1⟩,
          ⟨.leaf (extIndexOf h (e1'.val, sO') hiO'), rfl⟩,
          ⟨.leaf (extIndexOf h (e.val, .o0) ((isTrident_eq_true_iff h e).mp ht').2.1), rfl⟩,
          ⟨.leaf (extIndexOf h (e.val, .mid) ((isTrident_eq_true_iff h e).mp ht').2.2.1), rfl⟩,
          ⟨.leaf (extIndexOf h (e.val, .o1) ((isTrident_eq_true_iff h e).mp ht').2.2.2), rfl⟩} :
            Finset (ForwardVertex h)) =
        {⟨.reticLeft e1, hr1⟩, ⟨.reticRight e1, hr1⟩, ⟨.reticMid e1, hr1⟩,
         ⟨.reticLeft e, ((isTrident_eq_true_iff h e).mp ht).1⟩,
         ⟨.reticRight e, ((isTrident_eq_true_iff h e).mp ht).1⟩,
         ⟨.reticMid e, ((isTrident_eq_true_iff h e).mp ht).1⟩,
         ⟨.leaf (extIndexOf h (e1.val, sO) hiO), rfl⟩,
         ⟨.leaf (extIndexOf h (e.val, .o0) ((isTrident_eq_true_iff h e).mp ht).2.1), rfl⟩,
         ⟨.leaf (extIndexOf h (e.val, .mid) ((isTrident_eq_true_iff h e).mp ht).2.2.1), rfl⟩,
         ⟨.leaf (extIndexOf h (e.val, .o1) ((isTrident_eq_true_iff h e).mp ht).2.2.2), rfl⟩} := by
    intro e1' sO' he1' hsO' _ _ _; subst he1' hsO'; rfl
  exact hEqFun he1eq hsOeq (ht' := sp.choose_spec.choose_spec.1)

private lemma finset4_b4_tail {α : Type*} [DecidableEq α] (a b c d : α)
    {x y : α} (h : (x = b ∧ y = d) ∨ (x = d ∧ y = b)) :
    ({x, a, y, c} : Finset α) = {a, b, c, d} := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [Finset.insert_comm x a]; exact congrArg _ (congrArg _ (Finset.pair_comm y c))
  · rw [Finset.insert_comm x a, Finset.insert_comm x y, Finset.pair_comm x c]

private lemma patternB4_surj {n : ℕ} (h : ForwardHistory n) (S : Finset (ForwardVertex h))
    (hS : h.toPhylogeneticNetwork.IsFringeOccurrence patternB4 S) :
    ∃ (e : Fin (n - 1)) (hb : isPatternB4 h e = true), b4VSet h e hb = S := by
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
  have h2 : h.toPhylogeneticNetwork.digraph.Adj uR w2 := hadj _ _ (by decide)
  have hL1L : h.toPhylogeneticNetwork.digraph.Adj uL1 uL := hadj _ _ (by decide)
  have hM1R : h.toPhylogeneticNetwork.digraph.Adj uM1 uR := hadj _ _ (by decide)
  have hR1w1 : h.toPhylogeneticNetwork.digraph.Adj uR1 w1 := hadj _ _ (by decide)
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
  have hfin6 : ∀ {a1 a2 a3 b1 b2 b3 c0 c1 c2 c3 b1' b2' c0' c1' c2' c3' : ForwardVertex h},
      (b1 = b1' ∧ b2 = b2') ∨ (b1 = b2' ∧ b2 = b1') →
      (c1' = c1 ∧ c3' = c3) ∨ (c1' = c3 ∧ c3' = c1) → c0' = c0 → c2' = c2 →
      ({a1, a2, a3, b1, b2, b3, c0, c1, c2, c3} : Finset (ForwardVertex h)) =
        {a1, a2, a3, b1', b2', b3, c1', c0', c3', c2'} := by
    intro a1 a2 a3 b1 b2 b3 c0 c1 c2 c3 b1' b2' c0' c1' c2' c3' hb hc hc0 hc2
    subst hc0 hc2
    have htop : ({a1, a2, a3, b1, b2, b3, c0', c1, c2', c3} : Finset (ForwardVertex h)) =
        {a1, a2, a3, b1, b2, b3, c1', c0', c3', c2'} :=
      congrArg _ (congrArg _ (congrArg _ (congrArg _ (congrArg _ (congrArg _
        (finset4_b4_tail _ _ _ _ hc).symm)))))
    rw [htop]
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact congrArg _ (congrArg _ (congrArg _ (Finset.insert_comm _ _ _)))
  have hM1c := adj_reticMid_consumes h he1 (by rw [← hMeq1]; exact hM1R)
  have hnotM1_L : uL ≠ ⟨.reticMid e1, he1⟩ := fun hc ↦
    isTreeNode_not_isReticNode h hL ((isReticNode_toPhylogeneticNetwork_iff h uL).mpr
      ⟨e1, congrArg Subtype.val hc⟩)
  rcases hLR with ⟨hLeq, hReq⟩ | ⟨hLeq, hReq⟩
  · rw [hLeq] at h0; rw [hMeq] at hm; rw [hReq] at h2
    obtain ⟨ht, hw0, hwm, hw2⟩ :=
      isTrident_of_reticMid_three_leaves h he h0 hm h2 (hleaf 0) (hleaf 3) (hleaf 2)
    rw [hReq] at hM1c
    rcases hLR1 with ⟨hL1eq, hR1eq⟩ | ⟨hL1eq, hR1eq⟩
    · have hcL := adj_reticLeft_of_ne h he1 (by rw [← hL1eq]; exact hL1L) hnotM1_L
      have hcO := adj_reticRight_of_ne h he1 (by rw [← hR1eq]; exact hR1w1)
        (ne_reticMid_of_not_isReticNode h (isLeaf_not_isReticNode h (hleaf 1)) e1 he1)
      obtain ⟨hiO, hw1eq⟩ := consumes_leaf_ext h hcO (hleaf 1)
      rw [hLeq] at hcL
      have hev_e := events_retic_of_consumes_left_right hcL hM1c
      have hre : restExt h e1 [.o0, .mid] = true :=
        (restExt_retic_two_iff he1 .o0 .mid .o1 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)).mpr hiO
      have hb4 : isPatternB4 h e = true := by
        rw [isPatternB4_def, ht, hev_e]
        simp only [e1.isLt, ↓reduceDIte, decide_true, Bool.true_and, LineageSlot.isOuter_o0,
          LineageSlot.isMid_mid, Bool.and_self, Bool.true_or, hre, Bool.and_true]
        exact he1
      refine ⟨e, hb4, ?_⟩
      rw [b4VSet_eq_of_events h hb4 hev_e rfl he1 ht .o1 rfl hiO, ← himg, himg_eq, hL1eq, hR1eq,
        hMeq1, hMeq]
      exact hfin6 (Or.inl ⟨hLeq.symm, hReq.symm⟩) (Or.inl ⟨hw0, hw2⟩) hw1eq hwm
    · have hcL := adj_reticRight_of_ne h he1 (by rw [← hL1eq]; exact hL1L) hnotM1_L
      have hcO := adj_reticLeft_of_ne h he1 (by rw [← hR1eq]; exact hR1w1)
        (ne_reticMid_of_not_isReticNode h (isLeaf_not_isReticNode h (hleaf 1)) e1 he1)
      obtain ⟨hiO, hw1eq⟩ := consumes_leaf_ext h hcO (hleaf 1)
      rw [hLeq] at hcL
      have hev_e := events_retic_of_consumes_left_right hcL hM1c
      have hre : restExt h e1 [.o1, .mid] = true :=
        (restExt_retic_two_iff he1 .o1 .mid .o0 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)).mpr hiO
      have hb4 : isPatternB4 h e = true := by
        rw [isPatternB4_def, ht, hev_e]
        simp only [e1.isLt, ↓reduceDIte, decide_true, Bool.true_and, LineageSlot.isOuter_o1,
          LineageSlot.isMid_mid, Bool.and_self, Bool.true_or, hre, Bool.and_true]
        exact he1
      refine ⟨e, hb4, ?_⟩
      rw [b4VSet_eq_of_events h hb4 hev_e rfl he1 ht .o0 rfl hiO, ← himg, himg_eq, hL1eq, hR1eq,
        hMeq1, hMeq, Finset.insert_comm (⟨.reticLeft e1, he1⟩ : ForwardVertex h)]
      exact hfin6 (Or.inl ⟨hLeq.symm, hReq.symm⟩) (Or.inl ⟨hw0, hw2⟩) hw1eq hwm
  · rw [hReq] at h2; rw [hMeq] at hm; rw [hLeq] at h0
    obtain ⟨ht, hw2, hwm, hw0⟩ :=
      isTrident_of_reticMid_three_leaves h he h2 hm h0 (hleaf 2) (hleaf 3) (hleaf 0)
    rw [hReq] at hM1c
    rcases hLR1 with ⟨hL1eq, hR1eq⟩ | ⟨hL1eq, hR1eq⟩
    · have hcL := adj_reticLeft_of_ne h he1 (by rw [← hL1eq]; exact hL1L) hnotM1_L
      have hcO := adj_reticRight_of_ne h he1 (by rw [← hR1eq]; exact hR1w1)
        (ne_reticMid_of_not_isReticNode h (isLeaf_not_isReticNode h (hleaf 1)) e1 he1)
      obtain ⟨hiO, hw1eq⟩ := consumes_leaf_ext h hcO (hleaf 1)
      rw [hLeq] at hcL
      have hev_e := events_retic_of_consumes_left_right hM1c hcL
      have hre : restExt h e1 [.mid, .o0] = true :=
        (restExt_retic_two_iff he1 .mid .o0 .o1 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)).mpr hiO
      have hb4 : isPatternB4 h e = true := by
        rw [isPatternB4_def, ht, hev_e]
        simp only [e1.isLt, ↓reduceDIte, decide_true, Bool.true_and, LineageSlot.isMid_mid,
          LineageSlot.isOuter_o0, Bool.and_self, Bool.or_true, hre, Bool.and_true]
        exact he1
      refine ⟨e, hb4, ?_⟩
      rw [b4VSet_eq_of_events h hb4 hev_e rfl he1 ht .o1 rfl hiO, ← himg, himg_eq, hL1eq, hR1eq,
        hMeq1, hMeq]
      exact hfin6 (Or.inr ⟨hReq.symm, hLeq.symm⟩) (Or.inr ⟨hw0, hw2⟩) hw1eq hwm
    · have hcL := adj_reticRight_of_ne h he1 (by rw [← hL1eq]; exact hL1L) hnotM1_L
      have hcO := adj_reticLeft_of_ne h he1 (by rw [← hR1eq]; exact hR1w1)
        (ne_reticMid_of_not_isReticNode h (isLeaf_not_isReticNode h (hleaf 1)) e1 he1)
      obtain ⟨hiO, hw1eq⟩ := consumes_leaf_ext h hcO (hleaf 1)
      rw [hLeq] at hcL
      have hev_e := events_retic_of_consumes_left_right hM1c hcL
      have hre : restExt h e1 [.mid, .o1] = true :=
        (restExt_retic_two_iff he1 .mid .o1 .o0 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)).mpr hiO
      have hb4 : isPatternB4 h e = true := by
        rw [isPatternB4_def, ht, hev_e]
        simp only [e1.isLt, ↓reduceDIte, decide_true, Bool.true_and, LineageSlot.isMid_mid,
          LineageSlot.isOuter_o1, Bool.and_self, Bool.or_true, hre, Bool.and_true]
        exact he1
      refine ⟨e, hb4, ?_⟩
      rw [b4VSet_eq_of_events h hb4 hev_e rfl he1 ht .o0 rfl hiO, ← himg, himg_eq, hL1eq, hR1eq,
        hMeq1, hMeq, Finset.insert_comm (⟨.reticLeft e1, he1⟩ : ForwardVertex h)]
      exact hfin6 (Or.inr ⟨hReq.symm, hLeq.symm⟩) (Or.inr ⟨hw0, hw2⟩) hw1eq hwm

/-- Graph-theoretic occurrence count of `patternB4` in `h.toPhylogeneticNetwork` equals
`countB4 h`. -/
theorem fringeOccurrenceCount_patternB4 {n : ℕ} (h : ForwardHistory n) :
    h.toPhylogeneticNetwork.fringeOccurrenceCount patternB4 = countB4 h := by
  rw [PhylogeneticNetwork.fringeOccurrenceCount_def, countB4_def]
  let S_e := Finset.univ.filter fun e : Fin (n - 1) ↦ isPatternB4 h e = true
  have hcard : (∑ e : Fin (n - 1), if isPatternB4 h e then 1 else 0) = S_e.card := by simp [S_e]
  rw [hcard]; symm
  refine Finset.card_bij (fun e he ↦ b4VSet h e (Finset.mem_filter.mp he).2) ?_ ?_ ?_
  · intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    let hb := (Finset.mem_filter.mp he).2
    exact patternB4_vset_mem_eq h hb (patternB4_exists_witness hb).choose_spec.choose_spec
  · intro e1 he1 e2 he2 hEq
    have hb1 := (Finset.mem_filter.mp he1).2
    have hb2 := (Finset.mem_filter.mp he2).2
    let w1 := patternB4_exists_witness hb1
    let w2 := patternB4_exists_witness hb2
    let sp1 := patternB4_spec_of_eq hb1 w1.choose_spec.choose_spec
    let sp2 := patternB4_spec_of_eq hb2 w2.choose_spec.choose_spec
    have hlt1 := sp1.choose_spec.choose_spec.2.2.2.2.2
    have hlt2 := sp2.choose_spec.choose_spec.2.2.2.2.2
    have hmem1 : ⟨.reticMid e1, ((isTrident_eq_true_iff h e1).mp
        sp1.choose_spec.choose_spec.1).1⟩ ∈ b4VSet h e2 hb2 := by
      rw [← hEq]; simp [b4VSet]
    have hmem2 : ⟨.reticMid e2, ((isTrident_eq_true_iff h e2).mp
        sp2.choose_spec.choose_spec.1).1⟩ ∈ b4VSet h e1 hb1 := by
      rw [hEq]; simp [b4VSet]
    simp only [b4VSet, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
      RawVertex.reticMid.injEq, reduceCtorEq, false_or, or_false] at hmem1 hmem2
    rcases hmem1 with h1 | h1
    · rcases hmem2 with h2 | h2
      · have h12 : e1.val < e2.val := by rw [h1]; exact hlt2
        have h21 : e2.val < e1.val := by rw [h2]; exact hlt1
        omega
      · exact h2.symm
    · exact h1
  · intro S hS
    obtain ⟨e, hb, heq⟩ := patternB4_surj h S (Finset.mem_filter.mp hS).2
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, heq⟩

end PatternB4Bridge

end Papers.arxiv_2204_07676
