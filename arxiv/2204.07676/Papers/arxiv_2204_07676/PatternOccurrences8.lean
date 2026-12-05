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
# Occurrence Bridge for Height-`2` Frequent Pattern `(c-ii)`

Proves exact equality between `h.toPhylogeneticNetwork.fringeOccurrenceCount patternC2` and
the forward-history count `countC2 h`.
-/

public section

namespace Papers.arxiv_2204_07676

open Finset PhylogeneticTree ForwardHistory

section PatternC2Bridge

private lemma fin2_eq_zero_or_one_c2 (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma patternC2_exists_witness {n : ℕ} {h : ForwardHistory n} {e : Fin (n - 1)}
    {side : Fin 2} (hb : isPatternC2On h e side = true) :
    ∃ p0 p1 : Lineage, h.events e = .retic p0 p1 := by
  rw [isPatternC2On_def] at hb
  by_cases ht_b : isTrident h e = true
  · cases hev : h.events e <;> simp [ht_b, hev] at hb
    exact ⟨_, _, rfl⟩
  · rw [Bool.eq_false_iff.mpr ht_b] at hb; simp at hb

private lemma patternC2_spec_of_eq {n : ℕ} {h : ForwardHistory n} {e : Fin (n - 1)}
    {side : Fin 2} {p0 p1 : Lineage} (hb : isPatternC2On h e side = true)
    (hev : h.events e = .retic p0 p1) :
    ∃ (e1 : Fin (n - 1)) (_hr1 : h.isValidVertex (.reticMid e1) = true),
      isTrident h e = true ∧ p0.1 ≠ p1.1 ∧
      (if side = 0 then p0 else p1) = (e1.val, .mid) ∧
      isExt h (e1.val, .o0) = true ∧ isExt h (e1.val, .o1) = true ∧ e1.val < e.val := by
  rw [isPatternC2On_def] at hb
  by_cases ht_b : isTrident h e = true
  · rw [ht_b, hev] at hb; dsimp only at hb
    let e1v := (if side = 0 then p0 else p1).1
    let s1 := (if side = 0 then p0 else p1).2
    change (if he1 : e1v < n - 1 then
      decide (p0.1 ≠ p1.1) && (h.events ⟨e1v, he1⟩).isRetic &&
        s1.isMid && restExt h ⟨e1v, he1⟩ [s1] else false) = true at hb
    split_ifs at hb with he1lt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    rcases hb with ⟨⟨⟨hne1, hr1⟩, hsM⟩, hre1⟩
    let e1 : Fin (n - 1) := ⟨e1v, he1lt⟩
    have hm : (e1v, s1) ∈ (h.events e).parents := by
      rw [hev]
      rcases fin2_eq_zero_or_one_c2 side with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem p0 List.mem_cons_self
    have hs1 : s1 = .mid := slot_eq_mid_of_isMid hsM
    rw [hs1] at hre1
    obtain ⟨hi0, hi1⟩ := (restExt_retic_mid_iff hr1).mp hre1
    have hpair : (if side = 0 then p0 else p1) = (e1.val, .mid) := by
      ext <;> [rfl; exact hs1]
    exact ⟨e1, hr1, ht_b, hne1, hpair, hi0, hi1, h.event_parent_lt e hm⟩
  · rw [Bool.eq_false_iff.mpr ht_b] at hb; simp at hb

private lemma patternC2_adj_spec {x y : patternC2.Vertex}
    (h : patternC2.digraph.Adj x y) :
    (x = .inl (.inl (.inl (.inr .left))) ∧
      (y = .inl (.inl (.inl (.inr .mid))) ∨ y = .inr 0)) ∨
    (x = .inl (.inl (.inl (.inr .right))) ∧
      (y = .inl (.inl (.inl (.inr .mid))) ∨ y = .inr 1)) ∨
    (x = .inl (.inl (.inl (.inr .mid))) ∧ y = .inl (.inr .left)) ∨
    (x = .inl (.inr .left) ∧ (y = .inl (.inr .mid) ∨ y = .inr 2)) ∨
    (x = .inl (.inr .right) ∧ (y = .inl (.inr .mid) ∨ y = .inr 3)) ∨
    (x = .inl (.inr .mid) ∧ y = .inr 4) := by
  revert x y h; decide

private lemma reticTriple_ne_of_rank_ne_c2 {n : ℕ} {h : ForwardHistory n} {e1 e : Fin (n - 1)}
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

private lemma patternC2_vset_mem_eq {n : ℕ} (h : ForwardHistory n) {e : Fin (n - 1)}
    {side : Fin 2} {p0 p1 : Lineage} (hb : isPatternC2On h e side = true)
    (hev : h.events e = .retic p0 p1) :
    let sp := patternC2_spec_of_eq hb hev
    let e1 := sp.choose
    let hsp := sp.choose_spec.choose_spec
    let ht := (isTrident_eq_true_iff h e).mp hsp.1
    h.toPhylogeneticNetwork.IsFringeOccurrence patternC2
      {⟨.reticLeft e1, sp.choose_spec.choose⟩, ⟨.reticRight e1, sp.choose_spec.choose⟩,
       ⟨.reticMid e1, sp.choose_spec.choose⟩,
       ⟨.reticLeft e, ht.1⟩, ⟨.reticRight e, ht.1⟩, ⟨.reticMid e, ht.1⟩,
       ⟨.leaf (extIndexOf h (e1.val, .o0) hsp.2.2.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e1.val, .o1) hsp.2.2.2.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .o0) ht.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .mid) ht.2.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .o1) ht.2.2.2), rfl⟩} := by
  intro sp e1 hsp ht
  have hr1 := sp.choose_spec.choose
  let bS : Bool := decide (side = 0)
  let uL1 : ForwardVertex h := ⟨.reticLeft e1, hr1⟩
  let uR1 : ForwardVertex h := ⟨.reticRight e1, hr1⟩
  let uM1 : ForwardVertex h := ⟨.reticMid e1, hr1⟩
  let uL : ForwardVertex h := if bS then ⟨.reticLeft e, ht.1⟩ else ⟨.reticRight e, ht.1⟩
  let uR : ForwardVertex h := if bS then ⟨.reticRight e, ht.1⟩ else ⟨.reticLeft e, ht.1⟩
  let uM : ForwardVertex h := ⟨.reticMid e, ht.1⟩
  let l01 : ForwardVertex h := ⟨.leaf (extIndexOf h (e1.val, .o0) hsp.2.2.2.1), rfl⟩
  let l11 : ForwardVertex h := ⟨.leaf (extIndexOf h (e1.val, .o1) hsp.2.2.2.2.1), rfl⟩
  let l0 : ForwardVertex h := ⟨.leaf (extIndexOf h (e.val, .o0) ht.2.1), rfl⟩
  let l1 : ForwardVertex h := ⟨.leaf (extIndexOf h (e.val, .o1) ht.2.2.2), rfl⟩
  let lm : ForwardVertex h := ⟨.leaf (extIndexOf h (e.val, .mid) ht.2.2.1), rfl⟩
  let lL : ForwardVertex h := if bS then l0 else l1
  let lR : ForwardVertex h := if bS then l1 else l0
  let φ : patternC2.Vertex → ForwardVertex h
    | .inl (.inl (.inl (.inl u))) => nomatch u
    | .inl (.inl (.inl (.inr .left))) => uL1
    | .inl (.inl (.inl (.inr .right))) => uR1
    | .inl (.inl (.inl (.inr .mid))) => uM1
    | .inl (.inl (.inr u)) => nomatch u
    | .inl (.inr .left) => uL | .inl (.inr .right) => uR | .inl (.inr .mid) => uM
    | .inr 0 => l01 | .inr 1 => l11 | .inr 2 => lL | .inr 3 => lR | .inr 4 => lm
  let lin : Fin 5 → Lineage
    | 0 => (e1.val, .o0)
    | 1 => (e1.val, .o1)
    | 2 => (e.val, if bS then .o0 else .o1)
    | 3 => (e.val, if bS then .o1 else .o0)
    | 4 => (e.val, .mid)
  have hne_e_val : e1.val ≠ e.val := Nat.ne_of_lt hsp.2.2.2.2.2
  have hne_e : e1 ≠ e := fun hc ↦ hne_e_val (congrArg Fin.val hc)
  have hlinInj : Function.Injective lin := fun a b hab ↦ by
    cases hbS : bS <;> fin_cases a <;> fin_cases b <;> dsimp only [lin] at hab <;>
      (try simp only [hbS, Bool.false_eq_true, ↓reduceIte] at hab) <;>
      first
      | rfl
      | (injection hab with h1 h2
         first | exact absurd h1 hne_e_val | exact absurd h1.symm hne_e_val |
           exact absurd h2 (by decide))
  have hmem1 : ∀ t1 : ReticTriple,
      (φ (.inl (.inl (.inl (.inr t1))))).1 = .reticLeft e1 ∨
      (φ (.inl (.inl (.inl (.inr t1))))).1 = .reticRight e1 ∨
      (φ (.inl (.inl (.inl (.inr t1))))).1 = .reticMid e1 := fun t1 ↦ by
    cases t1 <;> simp [φ, uL1, uR1, uM1]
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
                (reticTriple_ne_of_rank_ne_c2 hne_e _ _ (hmem1 t2) (hmem2 t1))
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
                | inr t2 => cases t1 <;> cases t2 <;> first | rfl | cases hEq
            | inr t2 =>
              exact absurd hEq
                (reticTriple_ne_of_rank_ne_c2 hne_e _ _ (hmem1 t1) (hmem2 t2))
    · intro x j
      cases x with
      | inr t => cases t <;> cases hbS : bS <;> simp [φ, uL, uR, uM, hbS]
      | inl x =>
        cases x with
        | inr x => exact nomatch x
        | inl x =>
          cases x with
          | inl x => exact nomatch x
          | inr t => cases t <;> simp [φ, uL1, uR1, uM1]
    · intro i; fin_cases i
      · exact ⟨hsp.2.2.2.1, rfl⟩
      · exact ⟨hsp.2.2.2.2.1, rfl⟩
      · cases hbS : bS <;>
          simp only [φ, lin, lL, l0, l1, hbS, Bool.false_eq_true, ↓reduceIte] <;>
          [exact ⟨ht.2.2.2, trivial⟩; exact ⟨ht.2.1, trivial⟩]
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
      · cases t <;> simp [φ, uL1, uR1, uM1]
      · exact nomatch x
      · cases t <;> cases hbS : bS <;> simp [φ, uL, uR, uM, hbS]
      · fin_cases i <;> cases hbS : bS <;> simp [φ, l01, l11, lL, lR, lm, l0, l1, hbS]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨.inl (.inl (.inl (.inr .left))), rfl⟩
      · exact ⟨.inl (.inl (.inl (.inr .right))), rfl⟩
      · exact ⟨.inl (.inl (.inl (.inr .mid))), rfl⟩
      · cases hbS : bS
        · exact ⟨.inl (.inr .right), by simp [φ, uR, hbS]⟩
        · exact ⟨.inl (.inr .left), by simp [φ, uL, hbS]⟩
      · cases hbS : bS
        · exact ⟨.inl (.inr .left), by simp [φ, uL, hbS]⟩
        · exact ⟨.inl (.inr .right), by simp [φ, uR, hbS]⟩
      · exact ⟨.inl (.inr .mid), rfl⟩
      · exact ⟨.inr 0, rfl⟩
      · exact ⟨.inr 1, rfl⟩
      · cases hbS : bS
        · exact ⟨.inr 3, by simp only [φ, lR, l0, hbS, Bool.false_eq_true, ↓reduceIte]⟩
        · exact ⟨.inr 2, by simp only [φ, lL, l0, hbS, ↓reduceIte]⟩
      · exact ⟨.inr 4, rfl⟩
      · cases hbS : bS
        · exact ⟨.inr 2, by simp only [φ, lL, l1, hbS, Bool.false_eq_true, ↓reduceIte]⟩
        · exact ⟨.inr 3, by simp only [φ, lR, l1, hbS, ↓reduceIte]⟩
  · intro x; rcases x with ((x | t) | x) | t
    · exact nomatch x
    · cases t
      · change if false then _ else _; simp only [Bool.false_eq_true, ↓reduceIte]
        exact (isTreeNode_toPhylogeneticNetwork_iff h uL1).mpr (Or.inr (Or.inl ⟨e1, rfl⟩))
      · change if false then _ else _; simp only [Bool.false_eq_true, ↓reduceIte]
        exact (isTreeNode_toPhylogeneticNetwork_iff h uR1).mpr (Or.inr (Or.inr ⟨e1, rfl⟩))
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
    · exact (isLeaf_toPhylogeneticNetwork_iff' h l01).mpr ⟨_, rfl⟩
    · exact (isLeaf_toPhylogeneticNetwork_iff' h l11).mpr ⟨_, rfl⟩
    · cases hbS : bS <;> simp only [φ, lL, hbS, Bool.false_eq_true, ↓reduceIte]
      · exact (isLeaf_toPhylogeneticNetwork_iff' h l1).mpr ⟨_, rfl⟩
      · exact (isLeaf_toPhylogeneticNetwork_iff' h l0).mpr ⟨_, rfl⟩
    · cases hbS : bS <;> simp only [φ, lR, hbS, Bool.false_eq_true, ↓reduceIte]
      · exact (isLeaf_toPhylogeneticNetwork_iff' h l0).mpr ⟨_, rfl⟩
      · exact (isLeaf_toPhylogeneticNetwork_iff' h l1).mpr ⟨_, rfl⟩
    · exact (isLeaf_toPhylogeneticNetwork_iff' h lm).mpr ⟨_, rfl⟩
  · intro x y hxy
    rcases patternC2_adj_spec hxy with
      ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
    · exact adj_reticLeft_reticMid h hr1
    · exact adj_reticLeft_of_consumes h hr1 (extLineages_extIndexOf h (e1.val, .o0) hsp.2.2.2.1)
    · exact adj_reticRight_reticMid h hr1
    · exact adj_reticRight_of_consumes h hr1
        (extLineages_extIndexOf h (e1.val, .o1) hsp.2.2.2.2.1)
    · have hp := hsp.2.2.1
      cases hbS : bS
      · have hne0 : side ≠ 0 := by simpa [bS] using hbS
        have hp' : p1 = (e1.val, .mid) := (ite_eq_right hne0).symm.trans hp
        simp only [φ, uM1, uL, hbS, Bool.false_eq_true, ↓reduceIte]
        exact adj_reticMid_of_consumes h hr1 ⟨p0, hev.trans (congrArg (EventRecord.retic p0) hp')⟩
      · have h0 : side = 0 := by simpa [bS] using hbS
        have hp' : p0 = (e1.val, .mid) := (ite_eq_left h0).symm.trans hp
        simp only [φ, uM1, uL, hbS, ↓reduceIte]
        exact adj_reticMid_of_consumes h hr1 ⟨p1, hev.trans
          (congrArg (fun z ↦ EventRecord.retic z p1) hp')⟩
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

private noncomputable def c2VSet {n : ℕ} (h : ForwardHistory n) (e : Fin (n - 1))
    (side : Fin 2) (hb : isPatternC2On h e side = true) : Finset (ForwardVertex h) :=
  let w := patternC2_exists_witness hb
  let sp := patternC2_spec_of_eq hb w.choose_spec.choose_spec
  let e1 := sp.choose
  let hsp := sp.choose_spec.choose_spec
  let ht := (isTrident_eq_true_iff h e).mp hsp.1
  {⟨.reticLeft e1, sp.choose_spec.choose⟩, ⟨.reticRight e1, sp.choose_spec.choose⟩,
   ⟨.reticMid e1, sp.choose_spec.choose⟩,
   ⟨.reticLeft e, ht.1⟩, ⟨.reticRight e, ht.1⟩, ⟨.reticMid e, ht.1⟩,
   ⟨.leaf (extIndexOf h (e1.val, .o0) hsp.2.2.2.1), rfl⟩,
   ⟨.leaf (extIndexOf h (e1.val, .o1) hsp.2.2.2.2.1), rfl⟩,
   ⟨.leaf (extIndexOf h (e.val, .o0) ht.2.1), rfl⟩,
   ⟨.leaf (extIndexOf h (e.val, .mid) ht.2.2.1), rfl⟩,
   ⟨.leaf (extIndexOf h (e.val, .o1) ht.2.2.2), rfl⟩}

private lemma c2VSet_eq_of_events {n : ℕ} (h : ForwardHistory n) {e e1 : Fin (n - 1)}
    {side : Fin 2} {q0 q1 : Lineage} (hb : isPatternC2On h e side = true)
    (hev : h.events e = .retic q0 q1)
    (hside : (if side = 0 then q0 else q1) = (e1.val, .mid))
    (hr1 : h.isValidVertex (.reticMid e1) = true)
    (ht : isTrident h e = true)
    (hi0 : isExt h (e1.val, .o0) = true)
    (hi1 : isExt h (e1.val, .o1) = true) :
    c2VSet h e side hb =
      {⟨.reticLeft e1, hr1⟩, ⟨.reticRight e1, hr1⟩, ⟨.reticMid e1, hr1⟩,
       ⟨.reticLeft e, ((isTrident_eq_true_iff h e).mp ht).1⟩,
       ⟨.reticRight e, ((isTrident_eq_true_iff h e).mp ht).1⟩,
       ⟨.reticMid e, ((isTrident_eq_true_iff h e).mp ht).1⟩,
       ⟨.leaf (extIndexOf h (e1.val, .o0) hi0), rfl⟩,
       ⟨.leaf (extIndexOf h (e1.val, .o1) hi1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .o0) ((isTrident_eq_true_iff h e).mp ht).2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .mid) ((isTrident_eq_true_iff h e).mp ht).2.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .o1) ((isTrident_eq_true_iff h e).mp ht).2.2.2), rfl⟩} := by
  dsimp only [c2VSet]
  let w := patternC2_exists_witness hb
  let sp := patternC2_spec_of_eq hb w.choose_spec.choose_spec
  rcases EventRecord.retic.inj (w.choose_spec.choose_spec.symm.trans hev) with ⟨hq0, hq1⟩
  have hp_eq : (if side = 0 then w.choose else w.choose_spec.choose) = (e1.val, .mid) := by
    rcases fin2_eq_zero_or_one_c2 side with rfl | rfl
    · simp only [↓reduceIte] at hside ⊢; exact hq0.trans hside
    · simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at hside ⊢; exact hq1.trans hside
  have he1eq : sp.choose = e1 :=
    Fin.ext (congrArg Prod.fst (sp.choose_spec.choose_spec.2.2.1.symm.trans hp_eq))
  have hEqFun : ∀ {e1' : Fin (n - 1)}, e1' = e1 →
      ∀ {hr1' : h.isValidVertex (.reticMid e1') = true} {ht' : isTrident h e = true}
        {hi0' : isExt h (e1'.val, .o0) = true} {hi1' : isExt h (e1'.val, .o1) = true},
        ({⟨.reticLeft e1', hr1'⟩, ⟨.reticRight e1', hr1'⟩, ⟨.reticMid e1', hr1'⟩,
          ⟨.reticLeft e, ((isTrident_eq_true_iff h e).mp ht').1⟩,
          ⟨.reticRight e, ((isTrident_eq_true_iff h e).mp ht').1⟩,
          ⟨.reticMid e, ((isTrident_eq_true_iff h e).mp ht').1⟩,
          ⟨.leaf (extIndexOf h (e1'.val, .o0) hi0'), rfl⟩,
          ⟨.leaf (extIndexOf h (e1'.val, .o1) hi1'), rfl⟩,
          ⟨.leaf (extIndexOf h (e.val, .o0) ((isTrident_eq_true_iff h e).mp ht').2.1), rfl⟩,
          ⟨.leaf (extIndexOf h (e.val, .mid) ((isTrident_eq_true_iff h e).mp ht').2.2.1), rfl⟩,
          ⟨.leaf (extIndexOf h (e.val, .o1) ((isTrident_eq_true_iff h e).mp ht').2.2.2), rfl⟩} :
            Finset (ForwardVertex h)) =
        {⟨.reticLeft e1, hr1⟩, ⟨.reticRight e1, hr1⟩, ⟨.reticMid e1, hr1⟩,
         ⟨.reticLeft e, ((isTrident_eq_true_iff h e).mp ht).1⟩,
         ⟨.reticRight e, ((isTrident_eq_true_iff h e).mp ht).1⟩,
         ⟨.reticMid e, ((isTrident_eq_true_iff h e).mp ht).1⟩,
         ⟨.leaf (extIndexOf h (e1.val, .o0) hi0), rfl⟩,
         ⟨.leaf (extIndexOf h (e1.val, .o1) hi1), rfl⟩,
         ⟨.leaf (extIndexOf h (e.val, .o0) ((isTrident_eq_true_iff h e).mp ht).2.1), rfl⟩,
         ⟨.leaf (extIndexOf h (e.val, .mid) ((isTrident_eq_true_iff h e).mp ht).2.2.1), rfl⟩,
         ⟨.leaf (extIndexOf h (e.val, .o1) ((isTrident_eq_true_iff h e).mp ht).2.2.2), rfl⟩} := by
    intro e1' he1' _ _ _ _; subst he1'; rfl
  exact hEqFun he1eq (ht' := sp.choose_spec.choose_spec.1)

private lemma finset5_c2_tail {α : Type*} [DecidableEq α]
    {x01 x11 x0 xm x1 y0 y1 y2 y3 y4 : α}
    (h01 : (y0 = x01 ∧ y1 = x11) ∨ (y0 = x11 ∧ y1 = x01))
    (h23 : (y2 = x0 ∧ y3 = x1) ∨ (y2 = x1 ∧ y3 = x0))
    (h4 : y4 = xm) :
    ({x01, x11, x0, xm, x1} : Finset α) = {y0, y1, y2, y3, y4} := by
  subst h4; ext z
  rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h23 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto

private lemma finset11_c2_eq {α : Type*} [DecidableEq α]
    {a1 a2 a3 b1 b2 b3 x01 x11 x0 xm x1 b1' b2' y0 y1 y2 y3 y4 : α}
    (hb : (b1 = b1' ∧ b2 = b2') ∨ (b1 = b2' ∧ b2 = b1'))
    (h01 : (y0 = x01 ∧ y1 = x11) ∨ (y0 = x11 ∧ y1 = x01))
    (h23 : (y2 = x0 ∧ y3 = x1) ∨ (y2 = x1 ∧ y3 = x0))
    (h4 : y4 = xm) :
    ({a1, a2, a3, b1, b2, b3, x01, x11, x0, xm, x1} : Finset α) =
      {a1, a2, a3, b1', b2', b3, y0, y1, y2, y3, y4} := by
  have htail := finset5_c2_tail h01 h23 h4
  rw [congrArg (insert a1) (congrArg (insert a2) (congrArg (insert a3)
    (congrArg (insert b1) (congrArg (insert b2) (congrArg (insert b3) htail)))))]
  rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact congrArg (insert a1) (congrArg (insert a2) (congrArg (insert a3)
      (Finset.insert_comm _ _ _)))

private lemma patternC2_surj {n : ℕ} (h : ForwardHistory n) (S : Finset (ForwardVertex h))
    (hS : h.toPhylogeneticNetwork.IsFringeOccurrence patternC2 S) :
    ∃ (e : Fin (n - 1)) (side : Fin 2) (hb : isPatternC2On h e side = true),
      c2VSet h e side hb = S := by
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
  obtain ⟨e, he, hMeq, hLR⟩ := reticMid_parents_of_adj h hM hL hR hneLR
    (hadj _ _ (by decide)) (hadj _ _ (by decide))
  obtain ⟨e1, he1, hi0, hi1, hMeq1, hcons1, hre1, hLR1⟩ :=
    upper_retic_mid_of_child_and_leaves h (v := uL) hM1 hL1 hR1 hneLR1
      (hadj _ _ (by decide)) (hadj _ _ (by decide)) (hadj _ _ (by decide))
      (hadj _ _ (by decide)) (hadj _ _ (by decide)) (hleaf 0) (hleaf 1)
  change uM = _ at hMeq
  change (uL = _ ∧ uR = _) ∨ (uL = _ ∧ uR = _) at hLR
  change uM1 = _ at hMeq1
  have h2 : h.toPhylogeneticNetwork.digraph.Adj uL w2 := hadj _ _ (by decide)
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
  have hnw0 : uR ≠ w0 := fun hc ↦ by cases hinj hc
  have hnw1 : uR ≠ w1 := fun hc ↦ by cases hinj hc
  have hcw01 : (h.consumes (e1.val, .o0) w0 ∧ h.consumes (e1.val, .o1) w1) ∨
      (h.consumes (e1.val, .o1) w0 ∧ h.consumes (e1.val, .o0) w1) := by
    rcases hLR1 with ⟨_, _, hw0, hw1⟩ | ⟨_, _, hw0, hw1⟩
    · exact Or.inl ⟨by dsimp only [w0]; rw [hw0]; exact extLineages_extIndexOf h _ hi0,
        by dsimp only [w1]; rw [hw1]; exact extLineages_extIndexOf h _ hi1⟩
    · exact Or.inr ⟨by dsimp only [w0]; rw [hw0]; exact extLineages_extIndexOf h _ hi1,
        by dsimp only [w1]; rw [hw1]; exact extLineages_extIndexOf h _ hi0⟩
  have huniq_other : ∀ {q : Lineage} (hq : h.consumes q uR), q.1 ≠ e1.val := by
    intro q hq heq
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
    · have hq1 : q = (e1.val, .o0) := Prod.ext heq hqs
      rw [hq1] at hq
      obtain ⟨_, _, huniq⟩ := h.lineage_unique_consumer e1 .o0
        (EventRecord.validSlot_of_isRetic he1 (Or.inl rfl))
      rcases hcw01 with ⟨hc0, _⟩ | ⟨_, hc0⟩
      · exact hnw0 ((huniq uR hq).trans (huniq w0 hc0).symm)
      · exact hnw1 ((huniq uR hq).trans (huniq w1 hc0).symm)
    · have hq1 : q = (e1.val, .mid) := Prod.ext heq hqs
      rw [hq1] at hq
      obtain ⟨_, _, huniq⟩ := h.lineage_unique_consumer e1 .mid
        (EventRecord.validSlot_of_isRetic he1 (Or.inr (Or.inl rfl)))
      exact hneLR ((huniq uL hcons1).trans (huniq uR hq).symm)
    · have hq1 : q = (e1.val, .o1) := Prod.ext heq hqs
      rw [hq1] at hq
      obtain ⟨_, _, huniq⟩ := h.lineage_unique_consumer e1 .o1
        (EventRecord.validSlot_of_isRetic he1 (Or.inr (Or.inr rfl)))
      rcases hcw01 with ⟨_, hc1⟩ | ⟨hc1, _⟩
      · exact hnw1 ((huniq uR hq).trans (huniq w1 hc1).symm)
      · exact hnw0 ((huniq uR hq).trans (huniq w0 hc1).symm)
  have hw01_eq : (w0 = ⟨.leaf (extIndexOf h (e1.val, .o0) hi0), rfl⟩ ∧
        w1 = ⟨.leaf (extIndexOf h (e1.val, .o1) hi1), rfl⟩) ∨
      (w0 = ⟨.leaf (extIndexOf h (e1.val, .o1) hi1), rfl⟩ ∧
        w1 = ⟨.leaf (extIndexOf h (e1.val, .o0) hi0), rfl⟩) :=
    hLR1.elim (fun ⟨_, _, a, b⟩ ↦ Or.inl ⟨a, b⟩) (fun ⟨_, _, a, b⟩ ↦ Or.inr ⟨a, b⟩)
  rcases hLR with ⟨hLeq, hReq⟩ | ⟨hLeq, hReq⟩
  · rw [hLeq] at h2 hcons1; rw [hMeq] at hm; rw [hReq] at h3
    obtain ⟨ht, hw2, hwm, hw3⟩ :=
      isTrident_of_reticMid_three_leaves h he h2 hm h3 (hleaf 2) (hleaf 4) (hleaf 3)
    rcases hcons1 with ⟨q1, hev_e⟩
    have hq1_cons : h.consumes q1 uR := by rw [hReq]; exact ⟨(e1.val, .mid), hev_e⟩
    have hne_q1 : e1.val ≠ q1.1 := fun hc ↦ huniq_other hq1_cons hc.symm
    have hb2 : isPatternC2On h e 0 = true := by
      rw [isPatternC2On_def, ht, hev_e]
      simp only [↓reduceIte, e1.isLt, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨hne_q1, he1⟩, rfl⟩, hre1⟩
    refine ⟨e, 0, hb2, ?_⟩
    rw [c2VSet_eq_of_events h hb2 hev_e rfl he1 ht hi0 hi1, ← himg, himg_eq, hMeq1, hMeq]
    dsimp only [uL1, uR1]
    rcases hLR1 with ⟨hL1eq, hR1eq, _, _⟩ | ⟨hL1eq, hR1eq, _, _⟩
    · rw [hL1eq, hR1eq]
      exact finset11_c2_eq (Or.inl ⟨hLeq.symm, hReq.symm⟩) hw01_eq (Or.inl ⟨hw2, hw3⟩) hwm
    · rw [hL1eq, hR1eq, Finset.insert_comm (⟨.reticLeft e1, he1⟩ : ForwardVertex h)]
      exact finset11_c2_eq (Or.inl ⟨hLeq.symm, hReq.symm⟩) hw01_eq (Or.inl ⟨hw2, hw3⟩) hwm
  · rw [hReq] at h3; rw [hMeq] at hm; rw [hLeq] at h2 hcons1
    obtain ⟨ht, hw3, hwm, hw2⟩ :=
      isTrident_of_reticMid_three_leaves h he h3 hm h2 (hleaf 3) (hleaf 4) (hleaf 2)
    rcases hcons1 with ⟨q0, hev_e⟩
    have hq0_cons : h.consumes q0 uR := by rw [hReq]; exact ⟨(e1.val, .mid), hev_e⟩
    have hne_q0 : q0.1 ≠ e1.val := huniq_other hq0_cons
    have hb2 : isPatternC2On h e 1 = true := by
      rw [isPatternC2On_def, ht, hev_e]
      simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, e1.isLt, ↓reduceDIte,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨hne_q0, he1⟩, rfl⟩, hre1⟩
    refine ⟨e, 1, hb2, ?_⟩
    rw [c2VSet_eq_of_events h hb2 hev_e rfl he1 ht hi0 hi1, ← himg, himg_eq, hMeq1, hMeq]
    dsimp only [uL1, uR1]
    rcases hLR1 with ⟨hL1eq, hR1eq, _, _⟩ | ⟨hL1eq, hR1eq, _, _⟩
    · rw [hL1eq, hR1eq]
      exact finset11_c2_eq (Or.inr ⟨hReq.symm, hLeq.symm⟩) hw01_eq (Or.inr ⟨hw2, hw3⟩) hwm
    · rw [hL1eq, hR1eq, Finset.insert_comm (⟨.reticLeft e1, he1⟩ : ForwardVertex h)]
      exact finset11_c2_eq (Or.inr ⟨hReq.symm, hLeq.symm⟩) hw01_eq (Or.inr ⟨hw2, hw3⟩) hwm

/-- Graph-theoretic occurrence count of `patternC2` in `h.toPhylogeneticNetwork` equals
`countC2 h`. -/
theorem fringeOccurrenceCount_patternC2 {n : ℕ} (h : ForwardHistory n) :
    h.toPhylogeneticNetwork.fringeOccurrenceCount patternC2 = countC2 h := by
  rw [PhylogeneticNetwork.fringeOccurrenceCount_def, countC2_def]
  let S_p := Finset.univ.filter fun x : Fin (n - 1) × Fin 2 ↦ isPatternC2On h x.1 x.2 = true
  have hcard : (∑ e : Fin (n - 1),
      ((if isPatternC2On h e 0 then 1 else 0) + if isPatternC2On h e 1 then 1 else 0)) =
      S_p.card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun e _ ↦
      (Fin.sum_univ_two (fun j : Fin 2 ↦ if isPatternC2On h e j = true then 1 else 0)).symm
  rw [hcard]; symm
  refine Finset.card_bij (fun x hx ↦ c2VSet h x.1 x.2 (Finset.mem_filter.mp hx).2) ?_ ?_ ?_
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    let hb := (Finset.mem_filter.mp hx).2
    exact patternC2_vset_mem_eq h hb (patternC2_exists_witness hb).choose_spec.choose_spec
  · intro x1 hx1 x2 hx2 hEq
    rcases x1 with ⟨e1, sA⟩; rcases x2 with ⟨e2, sB⟩
    have hb1 := (Finset.mem_filter.mp hx1).2
    have hb2 := (Finset.mem_filter.mp hx2).2
    let w1 := patternC2_exists_witness hb1
    let sp1 := patternC2_spec_of_eq hb1 w1.choose_spec.choose_spec
    let w2 := patternC2_exists_witness hb2
    let sp2 := patternC2_spec_of_eq hb2 w2.choose_spec.choose_spec
    have hsp1 := sp1.choose_spec.choose_spec
    have hsp2 := sp2.choose_spec.choose_spec
    have hmemM : ⟨.reticMid e1, ((isTrident_eq_true_iff h e1).mp hsp1.1).1⟩ ∈
        c2VSet h e2 sB hb2 := by
      rw [← hEq]; simp [c2VSet]
    simp only [c2VSet, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
      RawVertex.reticMid.injEq, reduceCtorEq, false_or, or_false] at hmemM
    rcases hmemM with hM_up | hM_lo
    · have hmemM2 : ⟨.reticMid e2, ((isTrident_eq_true_iff h e2).mp hsp2.1).1⟩ ∈
          c2VSet h e1 sA hb1 := by
        rw [hEq]; simp [c2VSet]
      simp only [c2VSet, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
        RawVertex.reticMid.injEq, reduceCtorEq, false_or, or_false] at hmemM2
      rcases hmemM2 with hM2_up | hM2_lo
      · exfalso
        have hlt1 : e1.val < e2.val := hM_up ▸ hsp2.2.2.2.2.2
        have hlt2 : e2.val < e1.val := hM2_up ▸ hsp1.2.2.2.2.2
        omega
      · subst hM2_lo
        exfalso
        have hlt := hsp2.2.2.2.2.2
        rw [← hM_up] at hlt
        exact Nat.lt_irrefl _ hlt
    · subst hM_lo
      have hmem1 : ⟨.reticMid sp1.choose, sp1.choose_spec.choose⟩ ∈ c2VSet h e1 sB hb2 := by
        rw [← hEq]; simp [c2VSet]
      simp only [c2VSet, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
        RawVertex.reticMid.injEq, reduceCtorEq, false_or, or_false] at hmem1
      rcases hmem1 with hupEq | hloEq
      · rcases EventRecord.retic.inj
          (w1.choose_spec.choose_spec.symm.trans w2.choose_spec.choose_spec) with ⟨hp0, hp1⟩
        rcases fin2_eq_zero_or_one_c2 sA with rfl | rfl <;>
          rcases fin2_eq_zero_or_one_c2 sB with rfl | rfl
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
        exact Nat.lt_irrefl _ (hloEq ▸ hsp1.2.2.2.2.2)
  · intro S hS
    obtain ⟨e, side, hb, heq⟩ := patternC2_surj h S (Finset.mem_filter.mp hS).2
    exact ⟨(e, side), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, heq⟩

end PatternC2Bridge

end Papers.arxiv_2204_07676
