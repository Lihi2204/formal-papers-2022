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
# Occurrence Bridges for Height-`2` Sporadic Patterns `(b-ii)` and `(b-iii)`

Proves exact equality between `h.toPhylogeneticNetwork.fringeOccurrenceCount` for `patternB2` and
`patternB3` and the forward-history counts `countB2 h` and `countB3 h`.
-/

public section

namespace Papers.arxiv_2204_07676

open Finset PhylogeneticTree ForwardHistory

/-! ### 1. `patternB2` Bridge -/

section PatternB2Bridge

private lemma patternB2_exists_witness {n : ℕ} {h : ForwardHistory n} {e : Fin (n - 1)}
    (hb : isPatternB2 h e = true) :
    ∃ (e1 : Fin (n - 1)) (s1 : LineageSlot), h.events e = .branch (e1.val, s1) := by
  rw [isPatternB2_def] at hb
  by_cases hc_b : isCherry h e = true
  · cases hev : h.events e with
    | initBranch | retic _ _ => simp [hc_b, hev] at hb
    | branch p =>
      rcases p with ⟨e1v, s1⟩
      rw [hc_b, hev] at hb; dsimp only at hb
      split_ifs at hb with he1lt
      exact ⟨⟨e1v, he1lt⟩, s1, rfl⟩
  · simp [Bool.eq_false_iff.mpr hc_b] at hb

private lemma patternB2_spec_of_eq {n : ℕ} {h : ForwardHistory n} {e e1 : Fin (n - 1)}
    {s1 : LineageSlot} (hb : isPatternB2 h e = true) (hev : h.events e = .branch (e1.val, s1)) :
    h.isValidVertex (.reticMid e1) = true ∧ isCherry h e = true ∧
      (s1 = .o0 ∨ s1 = .o1) ∧
      isExt h (e1.val, if s1 = .o0 then .o1 else .o0) = true ∧
      isExt h (e1.val, .mid) = true ∧ e1.val < e.val := by
  rw [isPatternB2_def] at hb
  by_cases hc_b : isCherry h e = true
  · rw [hc_b, hev] at hb; dsimp only at hb
    simp only [e1.isLt, ↓reduceDIte, Bool.and_eq_true] at hb
    rcases hb with ⟨⟨hr1, hsO⟩, hre1⟩
    have hm : (e1.val, s1) ∈ (h.events e).parents := by
      rw [hev]; exact List.mem_singleton.mpr rfl
    rcases slot_eq_o0_or_o1_of_isOuter hsO with rfl | rfl
    · obtain ⟨hmid, hO⟩ := (restExt_retic_o0_iff hr1).mp hre1
      exact ⟨hr1, hc_b, Or.inl rfl, hO, hmid, h.event_parent_lt e hm⟩
    · obtain ⟨hmid, hO⟩ := (restExt_retic_o1_iff hr1).mp hre1
      exact ⟨hr1, hc_b, Or.inr rfl, hO, hmid, h.event_parent_lt e hm⟩
  · simp [Bool.eq_false_iff.mpr hc_b] at hb

private lemma patternB2_vset_mem_eq {n : ℕ} (h : ForwardHistory n) {e e1 : Fin (n - 1)}
    {s1 : LineageSlot} (hb : isPatternB2 h e = true) (hev : h.events e = .branch (e1.val, s1)) :
    let sp := patternB2_spec_of_eq hb hev
    let hc := (isCherry_eq_true_iff h e).mp sp.2.1
    h.toPhylogeneticNetwork.IsFringeOccurrence patternB2
      {⟨.reticLeft e1, sp.1⟩, ⟨.reticRight e1, sp.1⟩, ⟨.reticMid e1, sp.1⟩,
       ⟨.branchNode e, hc.1⟩,
       ⟨.leaf (extIndexOf h (e1.val, if s1 = .o0 then .o1 else .o0) sp.2.2.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e1.val, .mid) sp.2.2.2.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .b0) hc.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .b1) hc.2.2), rfl⟩} := by
  intro sp hc
  let sO : LineageSlot := if s1 = .o0 then .o1 else .o0
  let uL1 : ForwardVertex h :=
    if s1 = .o0 then ⟨.reticLeft e1, sp.1⟩ else ⟨.reticRight e1, sp.1⟩
  let uR1 : ForwardVertex h :=
    if s1 = .o0 then ⟨.reticRight e1, sp.1⟩ else ⟨.reticLeft e1, sp.1⟩
  let uM1 : ForwardVertex h := ⟨.reticMid e1, sp.1⟩
  let u0 : ForwardVertex h := ⟨.branchNode e, hc.1⟩
  let lO : ForwardVertex h := ⟨.leaf (extIndexOf h (e1.val, sO) sp.2.2.2.1), rfl⟩
  let lM : ForwardVertex h := ⟨.leaf (extIndexOf h (e1.val, .mid) sp.2.2.2.2.1), rfl⟩
  let l0 : ForwardVertex h := ⟨.leaf (extIndexOf h (e.val, .b0) hc.2.1), rfl⟩
  let l1 : ForwardVertex h := ⟨.leaf (extIndexOf h (e.val, .b1) hc.2.2), rfl⟩
  let φ : patternB2.Vertex → ForwardVertex h
    | .inl (.inl (.inl (.inl u))) => nomatch u
    | .inl (.inl (.inl (.inr u))) => nomatch u
    | .inl (.inl (.inr .left)) => uL1
    | .inl (.inl (.inr .right)) => uR1
    | .inl (.inl (.inr .mid)) => uM1
    | .inl (.inr ()) => u0
    | .inr 0 => l0 | .inr 1 => lO | .inr 2 => lM | .inr 3 => l1
  let lin : Fin 4 → Lineage
    | 0 => (e.val, .b0) | 1 => (e1.val, sO) | 2 => (e1.val, .mid) | 3 => (e.val, .b1)
  have hlt := sp.2.2.2.2.2
  have hne_sO : sO ≠ .mid := by rcases sp.2.2.1 with rfl | rfl <;> decide
  have hlinInj : Function.Injective lin := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> dsimp only [lin] at hab <;>
      first
      | rfl
      | (injection hab with h1 h2
         first | exact absurd h2 hne_sO | exact absurd h2.symm hne_sO | cases h2 | omega)
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_⟩
  · refine injective_of_internal_and_leaves h φ ?_ ?_ lin ?_ hlinInj
    · intro x y hEq
      cases x with
      | inr _ =>
        cases y with
        | inr _ => rfl
        | inl y =>
          cases y with
          | inl y => cases y with | inl y => exact nomatch y | inr y => exact nomatch y
          | inr t2 =>
            dsimp only [φ, uL1, uR1, uM1, u0] at hEq
            cases t2 <;> rcases sp.2.2.1 with rfl | rfl <;> cases hEq
      | inl x =>
        cases x with
        | inl x => cases x with | inl x => exact nomatch x | inr x => exact nomatch x
        | inr t1 =>
          cases y with
          | inl y =>
            cases y with
            | inl y => cases y with | inl y => exact nomatch y | inr y => exact nomatch y
            | inr t2 =>
              dsimp only [φ, uL1, uR1, uM1] at hEq
              cases t1 <;> cases t2 <;> first
              | rfl
              | (rcases sp.2.2.1 with rfl | rfl <;> cases hEq)
          | inr _ =>
            dsimp only [φ, uL1, uR1, uM1, u0] at hEq
            cases t1 <;> rcases sp.2.2.1 with rfl | rfl <;> cases hEq
    · intro x j
      cases x with
      | inr _ => simp [φ, u0]
      | inl x =>
        cases x with
        | inl x => cases x with | inl x => exact nomatch x | inr x => exact nomatch x
        | inr t => cases t <;> rcases sp.2.2.1 with rfl | rfl <;> simp [φ, uL1, uR1, uM1]
    · intro i; fin_cases i
      · exact ⟨hc.2.1, rfl⟩
      · exact ⟨sp.2.2.2.1, rfl⟩
      · exact ⟨sp.2.2.2.2.1, rfl⟩
      · exact ⟨hc.2.2, rfl⟩
  · ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨x, rfl⟩
      rcases x with (((x | x) | t) | ⟨⟩) | i
      · exact nomatch x
      · exact nomatch x
      · cases t <;> rcases sp.2.2.1 with rfl | rfl <;> simp [φ, uL1, uR1, uM1]
      · simp [φ, u0]
      · fin_cases i <;> simp [φ, l0, lO, lM, l1, sO]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · rcases sp.2.2.1 with rfl | rfl
        · exact ⟨.inl (.inl (.inr .left)), by simp [φ, uL1]⟩
        · exact ⟨.inl (.inl (.inr .right)), by simp [φ, uR1]⟩
      · rcases sp.2.2.1 with rfl | rfl
        · exact ⟨.inl (.inl (.inr .right)), by simp [φ, uR1]⟩
        · exact ⟨.inl (.inl (.inr .left)), by simp [φ, uL1]⟩
      · exact ⟨.inl (.inl (.inr .mid)), rfl⟩
      · exact ⟨.inl (.inr ()), rfl⟩
      · exact ⟨.inr 1, rfl⟩
      · exact ⟨.inr 2, rfl⟩
      · exact ⟨.inr 0, rfl⟩
      · exact ⟨.inr 3, rfl⟩
  · intro x
    rcases x with ((x | x) | t) | ⟨⟩
    · exact nomatch x
    · exact nomatch x
    · cases t
      · change if false then _ else _; simp only [Bool.false_eq_true, ↓reduceIte]
        rcases sp.2.2.1 with rfl | rfl <;> simp only [φ, uL1, ↓reduceIte]
        · exact (isTreeNode_toPhylogeneticNetwork_iff h _).mpr (Or.inr (Or.inl ⟨e1, rfl⟩))
        · exact (isTreeNode_toPhylogeneticNetwork_iff h _).mpr (Or.inr (Or.inr ⟨e1, rfl⟩))
      · change if false then _ else _; simp only [Bool.false_eq_true, ↓reduceIte]
        rcases sp.2.2.1 with rfl | rfl <;> simp only [φ, uR1, ↓reduceIte]
        · exact (isTreeNode_toPhylogeneticNetwork_iff h _).mpr (Or.inr (Or.inr ⟨e1, rfl⟩))
        · exact (isTreeNode_toPhylogeneticNetwork_iff h _).mpr (Or.inr (Or.inl ⟨e1, rfl⟩))
      · change if true then _ else _; simp only [↓reduceIte]
        exact (isReticNode_toPhylogeneticNetwork_iff h uM1).mpr ⟨e1, rfl⟩
    · change if false then _ else _; simp only [Bool.false_eq_true, ↓reduceIte]
      exact (isTreeNode_toPhylogeneticNetwork_iff h u0).mpr (Or.inl ⟨e, rfl⟩)
  · intro i; fin_cases i
    · exact (isLeaf_toPhylogeneticNetwork_iff' h l0).mpr ⟨_, rfl⟩
    · exact (isLeaf_toPhylogeneticNetwork_iff' h lO).mpr ⟨_, rfl⟩
    · exact (isLeaf_toPhylogeneticNetwork_iff' h lM).mpr ⟨_, rfl⟩
    · exact (isLeaf_toPhylogeneticNetwork_iff' h l1).mpr ⟨_, rfl⟩
  · intro x y hxy
    rcases x with (((x | x) | t1) | ⟨⟩) | i
    · exact nomatch x
    · exact nomatch x
    · rcases y with (((y | y) | t2) | ⟨⟩) | j
      · exact nomatch y
      · exact nomatch y
      · cases t1 <;> cases t2 <;>
          first
          | exact absurd hxy (by decide +revert)
          | (rcases sp.2.2.1 with rfl | rfl <;> simp only [φ, uL1, uR1, uM1, ↓reduceIte] <;>
              first | exact adj_reticLeft_reticMid h sp.1 | exact adj_reticRight_reticMid h sp.1)
      · cases t1 <;> first
          | exact absurd hxy (by decide +revert)
          | (rcases sp.2.2.1 with rfl | rfl <;> simp only [φ, uL1, u0, ↓reduceIte]
             · exact adj_reticLeft_of_consumes h sp.1 hev
             · exact adj_reticRight_of_consumes h sp.1 hev)
      · cases t1 <;> fin_cases j <;> dsimp only [φ, l0, lO, lM, l1] <;> first
          | exact absurd hxy (by decide +revert)
          | (have hl := extLineages_extIndexOf h (e1.val, sO) sp.2.2.2.1
             dsimp only [sO] at hl
             rcases sp.2.2.1 with rfl | rfl <;> simp only [uR1, ↓reduceIte]
             · exact adj_reticRight_of_consumes h sp.1 hl
             · exact adj_reticLeft_of_consumes h sp.1 hl)
          | exact adj_reticMid_of_consumes h sp.1
              (extLineages_extIndexOf h (e1.val, .mid) sp.2.2.2.2.1)
    · rcases y with (((y | y) | t2) | ⟨⟩) | j
      · exact nomatch y
      · exact nomatch y
      · exact absurd hxy (by cases t2 <;> decide +revert)
      · exact absurd hxy (by decide +revert)
      · fin_cases j <;> dsimp only [φ, l0, lO, lM, l1] <;> first
          | exact absurd hxy (by decide +revert)
          | exact adj_branchNode_of_consumes h hc.1
              (Or.inl (extLineages_extIndexOf h (e.val, .b0) hc.2.1))
          | exact adj_branchNode_of_consumes h hc.1
              (Or.inr (extLineages_extIndexOf h (e.val, .b1) hc.2.2))
    · exact absurd hxy (by cases hxy)

private noncomputable def b2VSet {n : ℕ} (h : ForwardHistory n) (e : Fin (n - 1))
    (hb : isPatternB2 h e = true) : Finset (ForwardVertex h) :=
  let w := patternB2_exists_witness hb
  let e1 := w.choose
  let s1 := w.choose_spec.choose
  let sp := patternB2_spec_of_eq hb w.choose_spec.choose_spec
  let hc := (isCherry_eq_true_iff h e).mp sp.2.1
  {⟨.reticLeft e1, sp.1⟩, ⟨.reticRight e1, sp.1⟩, ⟨.reticMid e1, sp.1⟩,
   ⟨.branchNode e, hc.1⟩,
   ⟨.leaf (extIndexOf h (e1.val, if s1 = .o0 then .o1 else .o0) sp.2.2.2.1), rfl⟩,
   ⟨.leaf (extIndexOf h (e1.val, .mid) sp.2.2.2.2.1), rfl⟩,
   ⟨.leaf (extIndexOf h (e.val, .b0) hc.2.1), rfl⟩,
   ⟨.leaf (extIndexOf h (e.val, .b1) hc.2.2), rfl⟩}

private lemma b2VSet_eq_of_events {n : ℕ} (h : ForwardHistory n) {e e1 : Fin (n - 1)}
    {s1 : LineageSlot} (hb : isPatternB2 h e = true) (hev : h.events e = .branch (e1.val, s1))
    (hr1 : h.isValidVertex (.reticMid e1) = true) (hc : isCherry h e = true)
    (hiO : isExt h (e1.val, if s1 = .o0 then .o1 else .o0) = true)
    (hiM : isExt h (e1.val, .mid) = true) :
    b2VSet h e hb =
      {⟨.reticLeft e1, hr1⟩, ⟨.reticRight e1, hr1⟩, ⟨.reticMid e1, hr1⟩,
       ⟨.branchNode e, ((isCherry_eq_true_iff h e).mp hc).1⟩,
       ⟨.leaf (extIndexOf h (e1.val, if s1 = .o0 then .o1 else .o0) hiO), rfl⟩,
       ⟨.leaf (extIndexOf h (e1.val, .mid) hiM), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .b0) ((isCherry_eq_true_iff h e).mp hc).2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .b1) ((isCherry_eq_true_iff h e).mp hc).2.2), rfl⟩} := by
  dsimp only [b2VSet]
  have hEq := EventRecord.branch.inj
    ((patternB2_exists_witness hb).choose_spec.choose_spec.symm.trans hev)
  rcases Prod.mk.inj hEq with ⟨h1, h2⟩
  have hEqFun : ∀ {e1' : Fin (n - 1)} {s1' : LineageSlot}, e1' = e1 → s1' = s1 →
      ∀ {hr1' : h.isValidVertex (.reticMid e1') = true} {hc' : isCherry h e = true}
        {hO' : isExt h (e1'.val, if s1' = .o0 then .o1 else .o0) = true}
        {hM' : isExt h (e1'.val, .mid) = true},
        ({⟨.reticLeft e1', hr1'⟩, ⟨.reticRight e1', hr1'⟩, ⟨.reticMid e1', hr1'⟩,
          ⟨.branchNode e, ((isCherry_eq_true_iff h e).mp hc').1⟩,
          ⟨.leaf (extIndexOf h (e1'.val, if s1' = .o0 then .o1 else .o0) hO'), rfl⟩,
          ⟨.leaf (extIndexOf h (e1'.val, .mid) hM'), rfl⟩,
          ⟨.leaf (extIndexOf h (e.val, .b0) ((isCherry_eq_true_iff h e).mp hc').2.1), rfl⟩,
          ⟨.leaf (extIndexOf h (e.val, .b1) ((isCherry_eq_true_iff h e).mp hc').2.2), rfl⟩} :
            Finset (ForwardVertex h)) =
        {⟨.reticLeft e1, hr1⟩, ⟨.reticRight e1, hr1⟩, ⟨.reticMid e1, hr1⟩,
         ⟨.branchNode e, ((isCherry_eq_true_iff h e).mp hc).1⟩,
         ⟨.leaf (extIndexOf h (e1.val, if s1 = .o0 then .o1 else .o0) hiO), rfl⟩,
         ⟨.leaf (extIndexOf h (e1.val, .mid) hiM), rfl⟩,
         ⟨.leaf (extIndexOf h (e.val, .b0) ((isCherry_eq_true_iff h e).mp hc).2.1), rfl⟩,
         ⟨.leaf (extIndexOf h (e.val, .b1) ((isCherry_eq_true_iff h e).mp hc).2.2), rfl⟩} := by
    intro e1' s1' he1 hs1 _ _ _ _; subst he1 hs1; rfl
  exact hEqFun (Fin.ext h1) h2
    (hc' := (patternB2_spec_of_eq hb (patternB2_exists_witness hb).choose_spec.choose_spec).2.1)

private lemma finset8_b2_eq {α : Type*} [DecidableEq α] (a b c d e f g k g' k' : α)
    (h : (g' = g ∧ k' = k) ∨ (g' = k ∧ k' = g)) :
    ({a, b, c, d, e, f, g, k} : Finset α) = {a, b, c, d, g', e, f, k'} := by
  have h1 : ({a, b, c, d, g', e, f, k'} : Finset α) = {a, b, c, d, e, f, g', k'} :=
    congrArg _ (congrArg _ (congrArg _ (congrArg _
      (by rw [Finset.insert_comm g' e, Finset.insert_comm g' f]))))
  rw [h1]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · rw [Finset.pair_comm]

private lemma patternB2_surj {n : ℕ} (h : ForwardHistory n) (S : Finset (ForwardVertex h))
    (hS : h.toPhylogeneticNetwork.IsFringeOccurrence patternB2 S) :
    ∃ (e : Fin (n - 1)) (hb : isPatternB2 h e = true), b2VSet h e hb = S := by
  obtain ⟨φ, hinj, himg, hint, hleaf, hadj⟩ :=
    (PhylogeneticNetwork.isFringeOccurrence_iff _ _ _).mp hS
  let uL1 := φ (.inl (.inl (.inr .left)))
  let uR1 := φ (.inl (.inl (.inr .right)))
  let uM1 := φ (.inl (.inl (.inr .mid)))
  let u0 := φ (.inl (.inr ()))
  let w0 := φ (.inr 0); let wO := φ (.inr 1); let wM := φ (.inr 2); let w3 := φ (.inr 3)
  have hL1 : h.toPhylogeneticNetwork.IsTreeNode uL1 :=
    isTreeNode_of_fringe_hint hint (.inl (.inr .left)) rfl
  have hR1 : h.toPhylogeneticNetwork.IsTreeNode uR1 :=
    isTreeNode_of_fringe_hint hint (.inl (.inr .right)) rfl
  have hM1 : h.toPhylogeneticNetwork.IsReticNode uM1 :=
    isReticNode_of_fringe_hint hint (.inl (.inr .mid)) rfl
  have hu0 : h.toPhylogeneticNetwork.IsTreeNode u0 :=
    isTreeNode_of_fringe_hint hint (.inr ()) rfl
  have hne03 : w0 ≠ w3 := fun hc ↦ by cases hinj hc
  have hneLR1 : uL1 ≠ uR1 := fun hc ↦ by cases hinj hc
  have hnr0 : ¬ h.toPhylogeneticNetwork.IsReticNode w0 := isLeaf_not_isReticNode h (hleaf 0)
  have hnr3 : ¬ h.toPhylogeneticNetwork.IsReticNode w3 := isLeaf_not_isReticNode h (hleaf 3)
  have hnr_u0 : ¬ h.toPhylogeneticNetwork.IsReticNode u0 := isTreeNode_not_isReticNode h hu0
  obtain ⟨e, he, hueq⟩ := branchNode_of_two_nonRetic_children h hu0 hne03
    (hadj _ _ (by decide)) (hadj _ _ (by decide)) hnr0 hnr3
  have hadj_u0 : h.toPhylogeneticNetwork.digraph.Adj u0 w0 := hadj _ _ (by decide)
  have hadj_u3 : h.toPhylogeneticNetwork.digraph.Adj u0 w3 := hadj _ _ (by decide)
  rw [hueq] at hadj_u0 hadj_u3
  obtain ⟨hch, hw03⟩ := isCherry_of_branchNode_two_leaves h he hne03 hadj_u0 hadj_u3
    (hleaf 0) (hleaf 3)
  obtain ⟨e1, he1, hMeq1, hLR1⟩ := upper_retic_outer_of_child_and_leaves h (v := u0)
    hM1 hL1 hR1 hneLR1
    (hadj _ _ (by decide)) (hadj _ _ (by decide)) (hadj _ _ (by decide))
    (hadj _ _ (by decide)) (hadj _ _ (by decide)) hnr_u0 (hleaf 1) (hleaf 2)
  have himg_eq : Finset.univ.image φ = {uL1, uR1, uM1, u0, w0, wO, wM, w3} := by
    ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨x, rfl⟩
      rcases x with (((x | x) | t) | ⟨⟩) | i
      · exact nomatch x
      · exact nomatch x
      · cases t <;> simp [uL1, uR1, uM1]
      · simp [u0]
      · fin_cases i <;> simp [w0, wO, wM, w3]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨.inl (.inl (.inr .left)), rfl⟩
      · exact ⟨.inl (.inl (.inr .right)), rfl⟩
      · exact ⟨.inl (.inl (.inr .mid)), rfl⟩
      · exact ⟨.inl (.inr ()), rfl⟩
      · exact ⟨.inr 0, rfl⟩
      · exact ⟨.inr 1, rfl⟩
      · exact ⟨.inr 2, rfl⟩
      · exact ⟨.inr 3, rfl⟩
  rcases hLR1 with
      ⟨hiO, hiM, hL1eq, hR1eq, hcons, hre1, hwO, hwM⟩ |
      ⟨hiO, hiM, hL1eq, hR1eq, hcons, hre1, hwO, hwM⟩
  · change h.consumes (e1.val, .o0) u0 at hcons
    rw [hueq] at hcons
    have hev_e : h.events e = .branch (e1.val, .o0) := hcons
    have hb : isPatternB2 h e = true := by
      rw [isPatternB2_def, hch, hev_e]
      simp only [e1.isLt, ↓reduceDIte, Bool.and_eq_true]; exact ⟨⟨he1, rfl⟩, hre1⟩
    refine ⟨e, hb, ?_⟩
    rw [b2VSet_eq_of_events h hb hev_e he1 hch hiO hiM, ← himg, himg_eq, hL1eq, hR1eq,
      hMeq1, hueq]
    dsimp only [wO, wM]
    rw [hwO, hwM]
    exact finset8_b2_eq _ _ _ _ _ _ _ _ _ _ hw03
  · change h.consumes (e1.val, .o1) u0 at hcons
    rw [hueq] at hcons
    have hev_e : h.events e = .branch (e1.val, .o1) := hcons
    have hb : isPatternB2 h e = true := by
      rw [isPatternB2_def, hch, hev_e]
      simp only [e1.isLt, ↓reduceDIte, Bool.and_eq_true]; exact ⟨⟨he1, rfl⟩, hre1⟩
    refine ⟨e, hb, ?_⟩
    rw [b2VSet_eq_of_events h hb hev_e he1 hch hiO hiM, ← himg, himg_eq, hL1eq, hR1eq,
      hMeq1, hueq, Finset.insert_comm (⟨.reticLeft e1, he1⟩ : ForwardVertex h)]
    dsimp only [wO, wM]
    rw [hwO, hwM]
    exact finset8_b2_eq _ _ _ _ _ _ _ _ _ _ hw03

/-- Graph-theoretic occurrence count of `patternB2` in `h.toPhylogeneticNetwork` equals
`countB2 h`. -/
theorem fringeOccurrenceCount_patternB2 {n : ℕ} (h : ForwardHistory n) :
    h.toPhylogeneticNetwork.fringeOccurrenceCount patternB2 = countB2 h := by
  rw [PhylogeneticNetwork.fringeOccurrenceCount_def, countB2_def]
  let S_e := Finset.univ.filter fun e : Fin (n - 1) ↦ isPatternB2 h e = true
  have hcard : (∑ e : Fin (n - 1), if isPatternB2 h e then 1 else 0) = S_e.card := by simp [S_e]
  rw [hcard]; symm
  refine Finset.card_bij (fun e he ↦ b2VSet h e (Finset.mem_filter.mp he).2) ?_ ?_ ?_
  · intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    let hb := (Finset.mem_filter.mp he).2
    exact patternB2_vset_mem_eq h hb (patternB2_exists_witness hb).choose_spec.choose_spec
  · intro e1 he1 e2 he2 hEq
    have hb1 := (Finset.mem_filter.mp he1).2
    let w1 := patternB2_exists_witness hb1
    let sp1 := patternB2_spec_of_eq hb1 w1.choose_spec.choose_spec
    have hmem : ⟨.branchNode e1, ((isCherry_eq_true_iff h e1).mp sp1.2.1).1⟩ ∈
        b2VSet h e2 (Finset.mem_filter.mp he2).2 := by
      rw [← hEq]; simp [b2VSet]
    simp only [b2VSet, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
      RawVertex.branchNode.injEq, reduceCtorEq, false_or, or_false] at hmem
    exact hmem
  · intro S hS
    obtain ⟨e, hb, heq⟩ := patternB2_surj h S (Finset.mem_filter.mp hS).2
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, heq⟩

end PatternB2Bridge

/-! ### 2. `patternB3` Bridge -/

section PatternB3Bridge

private lemma patternB3_exists_witness {n : ℕ} {h : ForwardHistory n} {e : Fin (n - 1)}
    (hb : isPatternB3 h e = true) :
    ∃ (e1 : Fin (n - 1)) (s1 : LineageSlot), h.events e = .branch (e1.val, s1) := by
  rw [isPatternB3_def] at hb
  by_cases hc_b : isCherry h e = true
  · cases hev : h.events e with
    | initBranch | retic _ _ => simp [hc_b, hev] at hb
    | branch p =>
      rcases p with ⟨e1v, s1⟩
      rw [hc_b, hev] at hb; dsimp only at hb
      split_ifs at hb with he1lt
      exact ⟨⟨e1v, he1lt⟩, s1, rfl⟩
  · simp [Bool.eq_false_iff.mpr hc_b] at hb

private lemma patternB3_spec_of_eq {n : ℕ} {h : ForwardHistory n} {e e1 : Fin (n - 1)}
    {s1 : LineageSlot} (hb : isPatternB3 h e = true) (hev : h.events e = .branch (e1.val, s1)) :
    h.isValidVertex (.reticMid e1) = true ∧ isCherry h e = true ∧ s1 = .mid ∧
      isExt h (e1.val, .o0) = true ∧ isExt h (e1.val, .o1) = true ∧ e1.val < e.val := by
  rw [isPatternB3_def] at hb
  by_cases hc_b : isCherry h e = true
  · rw [hc_b, hev] at hb; dsimp only at hb
    simp only [e1.isLt, ↓reduceDIte, Bool.and_eq_true] at hb
    rcases hb with ⟨⟨hr1, hsM⟩, hre1⟩
    have hm : (e1.val, s1) ∈ (h.events e).parents := by
      rw [hev]; exact List.mem_singleton.mpr rfl
    have hs : s1 = .mid := slot_eq_mid_of_isMid hsM
    subst hs
    obtain ⟨h0, h1⟩ := (restExt_retic_mid_iff hr1).mp hre1
    exact ⟨hr1, hc_b, rfl, h0, h1, h.event_parent_lt e hm⟩
  · simp [Bool.eq_false_iff.mpr hc_b] at hb

private lemma patternB3_vset_mem_eq {n : ℕ} (h : ForwardHistory n) {e e1 : Fin (n - 1)}
    {s1 : LineageSlot} (hb : isPatternB3 h e = true) (hev : h.events e = .branch (e1.val, s1)) :
    let sp := patternB3_spec_of_eq hb hev
    let hc := (isCherry_eq_true_iff h e).mp sp.2.1
    h.toPhylogeneticNetwork.IsFringeOccurrence patternB3
      {⟨.reticLeft e1, sp.1⟩, ⟨.reticRight e1, sp.1⟩, ⟨.reticMid e1, sp.1⟩,
       ⟨.branchNode e, hc.1⟩,
       ⟨.leaf (extIndexOf h (e1.val, .o0) sp.2.2.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e1.val, .o1) sp.2.2.2.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .b0) hc.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .b1) hc.2.2), rfl⟩} := by
  intro sp hc
  let uL1 : ForwardVertex h := ⟨.reticLeft e1, sp.1⟩
  let uR1 : ForwardVertex h := ⟨.reticRight e1, sp.1⟩
  let uM1 : ForwardVertex h := ⟨.reticMid e1, sp.1⟩
  let u0 : ForwardVertex h := ⟨.branchNode e, hc.1⟩
  let l01 : ForwardVertex h := ⟨.leaf (extIndexOf h (e1.val, .o0) sp.2.2.2.1), rfl⟩
  let l11 : ForwardVertex h := ⟨.leaf (extIndexOf h (e1.val, .o1) sp.2.2.2.2.1), rfl⟩
  let l0 : ForwardVertex h := ⟨.leaf (extIndexOf h (e.val, .b0) hc.2.1), rfl⟩
  let l1 : ForwardVertex h := ⟨.leaf (extIndexOf h (e.val, .b1) hc.2.2), rfl⟩
  let φ : patternB3.Vertex → ForwardVertex h
    | .inl (.inl (.inl (.inl u))) => nomatch u
    | .inl (.inl (.inl (.inr u))) => nomatch u
    | .inl (.inl (.inr .left)) => uL1
    | .inl (.inl (.inr .right)) => uR1
    | .inl (.inl (.inr .mid)) => uM1
    | .inl (.inr ()) => u0
    | .inr 0 => l01 | .inr 1 => l11 | .inr 2 => l0 | .inr 3 => l1
  let lin : Fin 4 → Lineage
    | 0 => (e1.val, .o0) | 1 => (e1.val, .o1) | 2 => (e.val, .b0) | 3 => (e.val, .b1)
  have hlt := sp.2.2.2.2.2
  have hlinInj : Function.Injective lin := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> dsimp only [lin] at hab <;>
      first | rfl | (injection hab with _ h2; cases h2)
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_⟩
  · refine injective_of_internal_and_leaves h φ ?_ ?_ lin ?_ hlinInj
    · intro x y hEq
      cases x with
      | inr _ =>
        cases y with
        | inr _ => rfl
        | inl y =>
          cases y with
          | inl y => cases y with | inl y => exact nomatch y | inr y => exact nomatch y
          | inr t2 => cases t2 <;> cases hEq
      | inl x =>
        cases x with
        | inl x => cases x with | inl x => exact nomatch x | inr x => exact nomatch x
        | inr t1 =>
          cases y with
          | inl y =>
            cases y with
            | inl y => cases y with | inl y => exact nomatch y | inr y => exact nomatch y
            | inr t2 => cases t1 <;> cases t2 <;> first | rfl | cases hEq
          | inr _ => cases t1 <;> cases hEq
    · intro x j
      cases x with
      | inr _ => simp [φ, u0]
      | inl x =>
        cases x with
        | inl x => cases x with | inl x => exact nomatch x | inr x => exact nomatch x
        | inr t => cases t <;> simp [φ, uL1, uR1, uM1]
    · intro i; fin_cases i
      · exact ⟨sp.2.2.2.1, rfl⟩
      · exact ⟨sp.2.2.2.2.1, rfl⟩
      · exact ⟨hc.2.1, rfl⟩
      · exact ⟨hc.2.2, rfl⟩
  · ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨x, rfl⟩
      rcases x with (((x | x) | t) | ⟨⟩) | i
      · exact nomatch x
      · exact nomatch x
      · cases t <;> simp [φ, uL1, uR1, uM1]
      · simp [φ, u0]
      · fin_cases i <;> simp [φ, l01, l11, l0, l1]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨.inl (.inl (.inr .left)), rfl⟩
      · exact ⟨.inl (.inl (.inr .right)), rfl⟩
      · exact ⟨.inl (.inl (.inr .mid)), rfl⟩
      · exact ⟨.inl (.inr ()), rfl⟩
      · exact ⟨.inr 0, rfl⟩
      · exact ⟨.inr 1, rfl⟩
      · exact ⟨.inr 2, rfl⟩
      · exact ⟨.inr 3, rfl⟩
  · intro x; rcases x with ((x | x) | t) | ⟨⟩
    · exact nomatch x
    · exact nomatch x
    · cases t
      · change if false then _ else _; simp only [Bool.false_eq_true, ↓reduceIte]
        exact (isTreeNode_toPhylogeneticNetwork_iff h uL1).mpr (Or.inr (Or.inl ⟨e1, rfl⟩))
      · change if false then _ else _; simp only [Bool.false_eq_true, ↓reduceIte]
        exact (isTreeNode_toPhylogeneticNetwork_iff h uR1).mpr (Or.inr (Or.inr ⟨e1, rfl⟩))
      · change if true then _ else _; simp only [↓reduceIte]
        exact (isReticNode_toPhylogeneticNetwork_iff h uM1).mpr ⟨e1, rfl⟩
    · change if false then _ else _; simp only [Bool.false_eq_true, ↓reduceIte]
      exact (isTreeNode_toPhylogeneticNetwork_iff h u0).mpr (Or.inl ⟨e, rfl⟩)
  · intro i; fin_cases i
    · exact (isLeaf_toPhylogeneticNetwork_iff' h l01).mpr ⟨_, rfl⟩
    · exact (isLeaf_toPhylogeneticNetwork_iff' h l11).mpr ⟨_, rfl⟩
    · exact (isLeaf_toPhylogeneticNetwork_iff' h l0).mpr ⟨_, rfl⟩
    · exact (isLeaf_toPhylogeneticNetwork_iff' h l1).mpr ⟨_, rfl⟩
  · intro x y hxy
    rcases x with (((x | x) | t1) | ⟨⟩) | i
    · exact nomatch x
    · exact nomatch x
    · rcases y with (((y | y) | t2) | ⟨⟩) | j
      · exact nomatch y
      · exact nomatch y
      · cases t1 <;> cases t2 <;>
          first
          | exact absurd hxy (by decide +revert)
          | exact adj_reticLeft_reticMid h sp.1
          | exact adj_reticRight_reticMid h sp.1
      · cases t1 <;> first
          | exact absurd hxy (by decide +revert)
          | exact adj_reticMid_of_consumes h sp.1 (sp.2.2.1 ▸ hev)
      · cases t1 <;> fin_cases j <;> dsimp only [φ, l01, l11, l0, l1] <;> first
          | exact absurd hxy (by decide +revert)
          | exact adj_reticLeft_of_consumes h sp.1
              (extLineages_extIndexOf h (e1.val, .o0) sp.2.2.2.1)
          | exact adj_reticRight_of_consumes h sp.1
              (extLineages_extIndexOf h (e1.val, .o1) sp.2.2.2.2.1)
    · rcases y with (((y | y) | t2) | ⟨⟩) | j
      · exact nomatch y
      · exact nomatch y
      · exact absurd hxy (by cases t2 <;> decide +revert)
      · exact absurd hxy (by decide +revert)
      · fin_cases j <;> dsimp only [φ, l01, l11, l0, l1] <;> first
          | exact absurd hxy (by decide +revert)
          | exact adj_branchNode_of_consumes h hc.1
              (Or.inl (extLineages_extIndexOf h (e.val, .b0) hc.2.1))
          | exact adj_branchNode_of_consumes h hc.1
              (Or.inr (extLineages_extIndexOf h (e.val, .b1) hc.2.2))
    · exact absurd hxy (by cases hxy)

/-- Graph-theoretic occurrence count of `patternB3` in `h.toPhylogeneticNetwork` equals
`countB3 h`. -/
theorem fringeOccurrenceCount_patternB3 {n : ℕ} (h : ForwardHistory n) :
    h.toPhylogeneticNetwork.fringeOccurrenceCount patternB3 = countB3 h := by
  rw [PhylogeneticNetwork.fringeOccurrenceCount_def, countB3_def]
  let S_e := Finset.univ.filter fun e : Fin (n - 1) ↦ isPatternB3 h e = true
  have hcard : (∑ e : Fin (n - 1), if isPatternB3 h e then 1 else 0) = S_e.card := by simp [S_e]
  rw [hcard]; symm
  let f (e : Fin (n - 1)) (he : e ∈ S_e) : Finset (ForwardVertex h) :=
    let hb := (Finset.mem_filter.mp he).2
    let w := patternB3_exists_witness hb
    let sp := patternB3_spec_of_eq hb w.choose_spec.choose_spec
    let hc := (isCherry_eq_true_iff h e).mp sp.2.1
    {⟨.reticLeft w.choose, sp.1⟩, ⟨.reticRight w.choose, sp.1⟩, ⟨.reticMid w.choose, sp.1⟩,
     ⟨.branchNode e, hc.1⟩,
     ⟨.leaf (extIndexOf h (w.choose.val, .o0) sp.2.2.2.1), rfl⟩,
     ⟨.leaf (extIndexOf h (w.choose.val, .o1) sp.2.2.2.2.1), rfl⟩,
     ⟨.leaf (extIndexOf h (e.val, .b0) hc.2.1), rfl⟩,
     ⟨.leaf (extIndexOf h (e.val, .b1) hc.2.2), rfl⟩}
  refine Finset.card_bij f ?_ ?_ ?_
  · intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    let hb := (Finset.mem_filter.mp he).2
    exact patternB3_vset_mem_eq h hb (patternB3_exists_witness hb).choose_spec.choose_spec
  · intro e1 he1 e2 he2 hEq
    have hb1 := (Finset.mem_filter.mp he1).2
    let w1 := patternB3_exists_witness hb1
    let sp1 := patternB3_spec_of_eq hb1 w1.choose_spec.choose_spec
    have hmem : ⟨.branchNode e1, ((isCherry_eq_true_iff h e1).mp sp1.2.1).1⟩ ∈ f e2 he2 := by
      rw [← hEq]; simp [f]
    simp only [f, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
      RawVertex.branchNode.injEq, reduceCtorEq, false_or, or_false] at hmem
    exact hmem
  · intro S hS
    obtain ⟨φ, hinj, himg, hint, hleaf, hadj⟩ :=
      (PhylogeneticNetwork.isFringeOccurrence_iff _ _ _).mp (Finset.mem_filter.mp hS).2
    let uL1 := φ (.inl (.inl (.inr .left)))
    let uR1 := φ (.inl (.inl (.inr .right)))
    let uM1 := φ (.inl (.inl (.inr .mid)))
    let u0 := φ (.inl (.inr ()))
    let w0 := φ (.inr 0); let w1 := φ (.inr 1); let w2 := φ (.inr 2); let w3 := φ (.inr 3)
    have hL1 : h.toPhylogeneticNetwork.IsTreeNode uL1 :=
      isTreeNode_of_fringe_hint hint (.inl (.inr .left)) rfl
    have hR1 : h.toPhylogeneticNetwork.IsTreeNode uR1 :=
      isTreeNode_of_fringe_hint hint (.inl (.inr .right)) rfl
    have hM1 : h.toPhylogeneticNetwork.IsReticNode uM1 :=
      isReticNode_of_fringe_hint hint (.inl (.inr .mid)) rfl
    have hu0 : h.toPhylogeneticNetwork.IsTreeNode u0 :=
      isTreeNode_of_fringe_hint hint (.inr ()) rfl
    have hne23 : w2 ≠ w3 := fun hc ↦ by cases hinj hc
    have hneLR1 : uL1 ≠ uR1 := fun hc ↦ by cases hinj hc
    have hnr2 : ¬ h.toPhylogeneticNetwork.IsReticNode w2 := isLeaf_not_isReticNode h (hleaf 2)
    have hnr3 : ¬ h.toPhylogeneticNetwork.IsReticNode w3 := isLeaf_not_isReticNode h (hleaf 3)
    obtain ⟨e, he, hueq⟩ := branchNode_of_two_nonRetic_children h hu0 hne23
      (hadj _ _ (by decide)) (hadj _ _ (by decide)) hnr2 hnr3
    have hadj_u2 : h.toPhylogeneticNetwork.digraph.Adj u0 w2 := hadj _ _ (by decide)
    have hadj_u3 : h.toPhylogeneticNetwork.digraph.Adj u0 w3 := hadj _ _ (by decide)
    rw [hueq] at hadj_u2 hadj_u3
    obtain ⟨hch, hw23⟩ := isCherry_of_branchNode_two_leaves h he hne23 hadj_u2 hadj_u3
      (hleaf 2) (hleaf 3)
    obtain ⟨e1, he1, hi0, hi1, hMeq1, hcons, hre1, hLR1⟩ :=
      upper_retic_mid_of_child_and_leaves h (v := u0) hM1 hL1 hR1 hneLR1
        (hadj _ _ (by decide)) (hadj _ _ (by decide)) (hadj _ _ (by decide))
        (hadj _ _ (by decide)) (hadj _ _ (by decide)) (hleaf 0) (hleaf 1)
    rw [hueq] at hcons
    have hev_e : h.events e = .branch (e1.val, .mid) := hcons
    have hb : isPatternB3 h e = true := by
      rw [isPatternB3_def, hch, hev_e]
      simp only [e1.isLt, ↓reduceDIte, Bool.and_eq_true]; exact ⟨⟨he1, rfl⟩, hre1⟩
    refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, ?_⟩
    dsimp only [f]
    let w := patternB3_exists_witness hb
    have hEq_br := w.choose_spec.choose_spec.symm.trans hev_e
    injection hEq_br with hEq_p
    have he1eq : w.choose = e1 := Fin.ext (Prod.mk.inj hEq_p).1
    have himg_eq : Finset.univ.image φ = {uL1, uR1, uM1, u0, w0, w1, w2, w3} := by
      ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨x, rfl⟩
        rcases x with (((x | x) | t) | ⟨⟩) | i
        · exact nomatch x
        · exact nomatch x
        · cases t <;> simp [uL1, uR1, uM1]
        · simp [u0]
        · fin_cases i <;> simp [w0, w1, w2, w3]
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        · exact ⟨.inl (.inl (.inr .left)), rfl⟩
        · exact ⟨.inl (.inl (.inr .right)), rfl⟩
        · exact ⟨.inl (.inl (.inr .mid)), rfl⟩
        · exact ⟨.inl (.inr ()), rfl⟩
        · exact ⟨.inr 0, rfl⟩
        · exact ⟨.inr 1, rfl⟩
        · exact ⟨.inr 2, rfl⟩
        · exact ⟨.inr 3, rfl⟩
    have hw_rw : ∀ {e1' : Fin (n - 1)} (h1 : e1' = e1)
        {hr1' : h.isValidVertex (.reticMid e1') = true} {hc' : isCherry h e = true}
        {h0' : isExt h (e1'.val, .o0) = true} {h1' : isExt h (e1'.val, .o1) = true},
        ({⟨.reticLeft e1', hr1'⟩, ⟨.reticRight e1', hr1'⟩, ⟨.reticMid e1', hr1'⟩,
          ⟨.branchNode e, ((isCherry_eq_true_iff h e).mp hc').1⟩,
          ⟨.leaf (extIndexOf h (e1'.val, .o0) h0'), rfl⟩,
          ⟨.leaf (extIndexOf h (e1'.val, .o1) h1'), rfl⟩,
          ⟨.leaf (extIndexOf h (e.val, .b0) ((isCherry_eq_true_iff h e).mp hc').2.1), rfl⟩,
          ⟨.leaf (extIndexOf h (e.val, .b1) ((isCherry_eq_true_iff h e).mp hc').2.2), rfl⟩} :
            Finset (ForwardVertex h)) =
        {⟨.reticLeft e1, he1⟩, ⟨.reticRight e1, he1⟩, ⟨.reticMid e1, he1⟩,
         ⟨.branchNode e, ((isCherry_eq_true_iff h e).mp hch).1⟩,
         ⟨.leaf (extIndexOf h (e1.val, .o0) hi0), rfl⟩,
         ⟨.leaf (extIndexOf h (e1.val, .o1) hi1), rfl⟩,
         ⟨.leaf (extIndexOf h (e.val, .b0) ((isCherry_eq_true_iff h e).mp hch).2.1), rfl⟩,
         ⟨.leaf (extIndexOf h (e.val, .b1) ((isCherry_eq_true_iff h e).mp hch).2.2), rfl⟩} := by
      intro e1' h1 _ _ _ _; subst h1; rfl
    have hfin8 : ∀ {a b c d e0 f0 g k e' f' g' k' : ForwardVertex h},
        ((e0 = e' ∧ f0 = f') ∨ (e0 = f' ∧ f0 = e')) →
        ((g = g' ∧ k = k') ∨ (g = k' ∧ k = g')) →
        ({a, b, c, d, e0, f0, g, k} : Finset (ForwardVertex h)) =
          {a, b, c, d, e', f', g', k'} := by
      intro a b c d e0 f0 g k e' f' g' k' h1 h2
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · rw [Finset.pair_comm]
      · exact congrArg _ (congrArg _ (congrArg _ (congrArg _ (Finset.insert_comm e0 f0 _))))
      · rw [Finset.pair_comm]
        exact congrArg _ (congrArg _ (congrArg _ (congrArg _ (Finset.insert_comm e0 f0 _))))
    have hc_w := (patternB3_spec_of_eq hb w.choose_spec.choose_spec).2.1
    rw [hw_rw he1eq (hc' := hc_w), ← himg, himg_eq, hMeq1, hueq]
    dsimp only [w0, w1]
    have hw23' := (hw23.imp (And.imp Eq.symm Eq.symm) (And.imp Eq.symm Eq.symm)).imp id And.comm.mp
    rcases hLR1 with ⟨hL1eq, hR1eq, hw0, hw1⟩ | ⟨hL1eq, hR1eq, hw0, hw1⟩ <;>
      rw [hL1eq, hR1eq, hw0, hw1]
    · exact hfin8 (Or.inl ⟨rfl, rfl⟩) hw23'
    · rw [Finset.insert_comm (⟨.reticLeft e1, he1⟩ : ForwardVertex h)]
      exact hfin8 (Or.inr ⟨rfl, rfl⟩) hw23'

end PatternB3Bridge

end Papers.arxiv_2204_07676
