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
public import Papers.arxiv_2204_07676.PatternOccurrences2
public import Papers.arxiv_2204_07676.PatternOccurrences3
public import Papers.arxiv_2204_07676.PatternOccurrences4
public import Papers.arxiv_2204_07676.PatternOccurrences5
public import Papers.arxiv_2204_07676.PatternOccurrences6
public import Papers.arxiv_2204_07676.PatternOccurrences6b
public import Papers.arxiv_2204_07676.PatternOccurrences7
public import Papers.arxiv_2204_07676.PatternOccurrences8
public import Papers.arxiv_2204_07676.PatternOccurrences9

/-!
# Occurrence Bridge for Overlapping `(c-ii)` Pattern and Orientation-Flip Invariance

Proves exact equality between `h.toPhylogeneticNetwork.fringeOccurrenceCount overlapC2Pattern`
and the forward-history count `countOverlapC2 h`, and deduces invariance under `RankedNetworkIso`
and `flipAction` for every height-`1`, height-`2`, and overlapping height-`3` pattern count in the
paper.
-/

public section

namespace Papers.arxiv_2204_07676

open Finset PhylogeneticTree ForwardHistory

section OverlapC2Bridge

private lemma overlapC2_exists_witness {n : ℕ} {h : ForwardHistory n} {e : Fin (n - 1)}
    (ho : isOverlapC2 h e = true) :
    ∃ p0 p1 : Lineage, h.events e = .retic p0 p1 := by
  rw [isOverlapC2_def, Bool.and_eq_true, isPatternC2On_def] at ho
  by_cases ht_b : isTrident h e = true
  · cases hev : h.events e <;> simp [ht_b, hev] at ho
    exact ⟨_, _, rfl⟩
  · have ht_f : isTrident h e = false := Bool.eq_false_iff.mpr ht_b
    have h1 := ho.1; rw [ht_f] at h1; simp at h1

private lemma overlapC2_spec_of_eq {n : ℕ} {h : ForwardHistory n} {e : Fin (n - 1)}
    {p0 p1 : Lineage} (ho : isOverlapC2 h e = true) (hev : h.events e = .retic p0 p1) :
    ∃ (e1 e2 : Fin (n - 1)) (_hr1 : h.isValidVertex (.reticMid e1) = true)
      (_hr2 : h.isValidVertex (.reticMid e2) = true),
      isTrident h e = true ∧ e1 ≠ e2 ∧
      p0 = (e1.val, .mid) ∧ p1 = (e2.val, .mid) ∧
      isExt h (e1.val, .o0) = true ∧ isExt h (e1.val, .o1) = true ∧
      isExt h (e2.val, .o0) = true ∧ isExt h (e2.val, .o1) = true ∧
      e1.val < e.val ∧ e2.val < e.val := by
  rw [isOverlapC2_def, Bool.and_eq_true] at ho
  have extractSide : ∀ (side : Fin 2), isPatternC2On h e side = true →
      ∃ (ei : Fin (n - 1)) (_hri : h.isValidVertex (.reticMid ei) = true),
        isTrident h e = true ∧ p0.1 ≠ p1.1 ∧
        (if side = 0 then p0 else p1) = (ei.val, .mid) ∧
        isExt h (ei.val, .o0) = true ∧ isExt h (ei.val, .o1) = true ∧
        ei.val < e.val := by
    intro side hb
    rw [isPatternC2On_def] at hb
    by_cases ht_b : isTrident h e = true
    · rw [ht_b, hev] at hb; dsimp only at hb
      let eiv := (if side = 0 then p0 else p1).1
      let si := (if side = 0 then p0 else p1).2
      change (if hei : eiv < n - 1 then
        decide (p0.1 ≠ p1.1) && (h.events ⟨eiv, hei⟩).isRetic &&
          si.isMid && restExt h ⟨eiv, hei⟩ [si] else false) = true at hb
      split_ifs at hb with heilt
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      rcases hb with ⟨⟨⟨hne1, hri⟩, hsM⟩, hre1⟩
      let ei : Fin (n - 1) := ⟨eiv, heilt⟩
      have hm : (eiv, si) ∈ (h.events e).parents := by
        rw [hev]
        rcases (by fin_cases side <;> [exact Or.inl rfl; exact Or.inr rfl] :
          side = 0 ∨ side = 1) with rfl | rfl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem p0 List.mem_cons_self
      have hsi : si = .mid := slot_eq_mid_of_isMid hsM
      have hpair : (if side = 0 then p0 else p1) = (ei.val, .mid) := Prod.ext rfl hsi
      rw [hsi] at hre1
      obtain ⟨hi0, hi1⟩ := (restExt_retic_mid_iff hri).mp hre1
      exact ⟨ei, hri, ht_b, hne1, hpair, hi0, hi1, h.event_parent_lt e hm⟩
    · rw [Bool.eq_false_iff.mpr ht_b] at hb; simp at hb
  obtain ⟨e1, hr1, ht, hne01, hp0, hi01, hi11, hlt1⟩ := extractSide 0 ho.1
  obtain ⟨e2, hr2, _, _, hp1, hi02, hi12, hlt2⟩ := extractSide 1 ho.2
  simp only [↓reduceIte] at hp0
  simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at hp1
  have hne12 : e1 ≠ e2 := fun hc ↦ hne01 (by
    rw [congrArg Prod.fst hp0, congrArg Prod.fst hp1, hc])
  exact ⟨e1, e2, hr1, hr2, ht, hne12, hp0, hp1, hi01, hi11, hi02, hi12, hlt1, hlt2⟩

private lemma overlapC2_adj_spec {x y : overlapC2Pattern.Vertex}
    (h : overlapC2Pattern.digraph.Adj x y) :
    (x = .inl (.inl (.inl (.inr .left))) ∧
      (y = .inl (.inl (.inl (.inr .mid))) ∨ y = .inr 0)) ∨
    (x = .inl (.inl (.inl (.inr .right))) ∧
      (y = .inl (.inl (.inl (.inr .mid))) ∨ y = .inr 1)) ∨
    (x = .inl (.inl (.inl (.inr .mid))) ∧ y = .inl (.inr .left)) ∨
    (x = .inl (.inl (.inr (.inr .left))) ∧
      (y = .inl (.inl (.inr (.inr .mid))) ∨ y = .inr 3)) ∨
    (x = .inl (.inl (.inr (.inr .right))) ∧
      (y = .inl (.inl (.inr (.inr .mid))) ∨ y = .inr 4)) ∨
    (x = .inl (.inl (.inr (.inr .mid))) ∧ y = .inl (.inr .right)) ∨
    (x = .inl (.inr .left) ∧ (y = .inl (.inr .mid) ∨ y = .inr 2)) ∨
    (x = .inl (.inr .right) ∧ (y = .inl (.inr .mid) ∨ y = .inr 5)) ∨
    (x = .inl (.inr .mid) ∧ y = .inr 6) := by
  rcases x with (((u | t1) | (u | t1)) | t1) | i
  · exact nomatch u
  · rcases y with (((w | t2) | (w | t2)) | t2) | j
    · exact nomatch w
    · cases t1 <;> cases t2 <;> revert h <;> decide
    · exact nomatch w
    · cases t1 <;> cases t2 <;> revert h <;> decide
    · cases t1 <;> cases t2 <;> revert h <;> decide
    · cases t1 <;> fin_cases j <;> revert h <;> decide
  · exact nomatch u
  · rcases y with (((w | t2) | (w | t2)) | t2) | j
    · exact nomatch w
    · cases t1 <;> cases t2 <;> revert h <;> decide
    · exact nomatch w
    · cases t1 <;> cases t2 <;> revert h <;> decide
    · cases t1 <;> cases t2 <;> revert h <;> decide
    · cases t1 <;> fin_cases j <;> revert h <;> decide
  · rcases y with (((w | t2) | (w | t2)) | t2) | j
    · exact nomatch w
    · cases t1 <;> cases t2 <;> revert h <;> decide
    · exact nomatch w
    · cases t1 <;> cases t2 <;> revert h <;> decide
    · cases t1 <;> cases t2 <;> revert h <;> decide
    · cases t1 <;> fin_cases j <;> revert h <;> decide
  · cases h

private lemma reticTriple_ne_of_rank_ne_oc2 {n : ℕ} {h : ForwardHistory n} {a b : Fin (n - 1)}
    (hne : a ≠ b) (v1 v2 : ForwardVertex h)
    (h1 : v1.1 = .reticLeft a ∨ v1.1 = .reticRight a ∨ v1.1 = .reticMid a)
    (h2 : v2.1 = .reticLeft b ∨ v2.1 = .reticRight b ∨ v2.1 = .reticMid b) :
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

private lemma overlapC2_vset_mem_eq {n : ℕ} (h : ForwardHistory n) {e : Fin (n - 1)}
    {p0 p1 : Lineage} (ho : isOverlapC2 h e = true) (hev : h.events e = .retic p0 p1) :
    let sp := overlapC2_spec_of_eq ho hev
    let e1 := sp.choose
    let e2 := sp.choose_spec.choose
    let hsp := sp.choose_spec.choose_spec.choose_spec.choose_spec
    let ht := (isTrident_eq_true_iff h e).mp hsp.1
    h.toPhylogeneticNetwork.IsFringeOccurrence overlapC2Pattern
      {⟨.reticLeft e1, sp.choose_spec.choose_spec.choose⟩,
       ⟨.reticRight e1, sp.choose_spec.choose_spec.choose⟩,
       ⟨.reticMid e1, sp.choose_spec.choose_spec.choose⟩,
       ⟨.reticLeft e2, sp.choose_spec.choose_spec.choose_spec.choose⟩,
       ⟨.reticRight e2, sp.choose_spec.choose_spec.choose_spec.choose⟩,
       ⟨.reticMid e2, sp.choose_spec.choose_spec.choose_spec.choose⟩,
       ⟨.reticLeft e, ht.1⟩, ⟨.reticRight e, ht.1⟩, ⟨.reticMid e, ht.1⟩,
       ⟨.leaf (extIndexOf h (e1.val, .o0) hsp.2.2.2.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e1.val, .o1) hsp.2.2.2.2.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e2.val, .o0) hsp.2.2.2.2.2.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e2.val, .o1) hsp.2.2.2.2.2.2.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .o0) ht.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .mid) ht.2.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .o1) ht.2.2.2), rfl⟩} := by
  intro sp e1 e2 hsp ht
  have hr1 := sp.choose_spec.choose_spec.choose
  have hr2 := sp.choose_spec.choose_spec.choose_spec.choose
  let uL1 : ForwardVertex h := ⟨.reticLeft e1, hr1⟩
  let uR1 : ForwardVertex h := ⟨.reticRight e1, hr1⟩
  let uM1 : ForwardVertex h := ⟨.reticMid e1, hr1⟩
  let uL2 : ForwardVertex h := ⟨.reticLeft e2, hr2⟩
  let uR2 : ForwardVertex h := ⟨.reticRight e2, hr2⟩
  let uM2 : ForwardVertex h := ⟨.reticMid e2, hr2⟩
  let uL : ForwardVertex h := ⟨.reticLeft e, ht.1⟩
  let uR : ForwardVertex h := ⟨.reticRight e, ht.1⟩
  let uM : ForwardVertex h := ⟨.reticMid e, ht.1⟩
  let l01 : ForwardVertex h := ⟨.leaf (extIndexOf h (e1.val, .o0) hsp.2.2.2.2.1), rfl⟩
  let l11 : ForwardVertex h := ⟨.leaf (extIndexOf h (e1.val, .o1) hsp.2.2.2.2.2.1), rfl⟩
  let l02 : ForwardVertex h := ⟨.leaf (extIndexOf h (e2.val, .o0) hsp.2.2.2.2.2.2.1), rfl⟩
  let l12 : ForwardVertex h := ⟨.leaf (extIndexOf h (e2.val, .o1) hsp.2.2.2.2.2.2.2.1), rfl⟩
  let l0 : ForwardVertex h := ⟨.leaf (extIndexOf h (e.val, .o0) ht.2.1), rfl⟩
  let lm : ForwardVertex h := ⟨.leaf (extIndexOf h (e.val, .mid) ht.2.2.1), rfl⟩
  let l1 : ForwardVertex h := ⟨.leaf (extIndexOf h (e.val, .o1) ht.2.2.2), rfl⟩
  let φ : overlapC2Pattern.Vertex → ForwardVertex h
    | .inl (.inl (.inl (.inl _))) => uL1
    | .inl (.inl (.inl (.inr .left))) => uL1
    | .inl (.inl (.inl (.inr .right))) => uR1
    | .inl (.inl (.inl (.inr .mid))) => uM1
    | .inl (.inl (.inr (.inl _))) => uL2
    | .inl (.inl (.inr (.inr .left))) => uL2
    | .inl (.inl (.inr (.inr .right))) => uR2
    | .inl (.inl (.inr (.inr .mid))) => uM2
    | .inl (.inr .left) => uL | .inl (.inr .right) => uR | .inl (.inr .mid) => uM
    | .inr 0 => l01 | .inr 1 => l11 | .inr 2 => l0
    | .inr 3 => l02 | .inr 4 => l12 | .inr 5 => l1 | .inr 6 => lm
  let lin : Fin 7 → Lineage
    | 0 => (e1.val, .o0) | 1 => (e1.val, .o1) | 2 => (e.val, .o0)
    | 3 => (e2.val, .o0) | 4 => (e2.val, .o1) | 5 => (e.val, .o1) | 6 => (e.val, .mid)
  have h12 : e1 ≠ e2 := hsp.2.1
  have h12_val : e1.val ≠ e2.val := fun hc ↦ h12 (Fin.ext hc)
  have h1e_val : e1.val ≠ e.val := Nat.ne_of_lt hsp.2.2.2.2.2.2.2.2.1
  have h2e_val : e2.val ≠ e.val := Nat.ne_of_lt hsp.2.2.2.2.2.2.2.2.2
  have h1e : e1 ≠ e := fun hc ↦ h1e_val (congrArg Fin.val hc)
  have h2e : e2 ≠ e := fun hc ↦ h2e_val (congrArg Fin.val hc)
  have hlinInj : Function.Injective lin := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> dsimp only [lin] at hab <;>
      first
      | rfl
      | (injection hab with hfst hsnd
         first | exact absurd hfst h12_val | exact absurd hfst.symm h12_val |
           exact absurd hfst h1e_val | exact absurd hfst.symm h1e_val |
           exact absurd hfst h2e_val | exact absurd hfst.symm h2e_val |
           exact absurd hsnd (by decide))
  have hmem1 : ∀ t1 : ReticTriple,
      (φ (.inl (.inl (.inl (.inr t1))))).1 = .reticLeft e1 ∨
      (φ (.inl (.inl (.inl (.inr t1))))).1 = .reticRight e1 ∨
      (φ (.inl (.inl (.inl (.inr t1))))).1 = .reticMid e1 := fun t1 ↦ by
    dsimp only [φ, uL1, uR1, uM1]; cases t1 <;> simp
  have hmem2 : ∀ t2 : ReticTriple,
      (φ (.inl (.inl (.inr (.inr t2))))).1 = .reticLeft e2 ∨
      (φ (.inl (.inl (.inr (.inr t2))))).1 = .reticRight e2 ∨
      (φ (.inl (.inl (.inr (.inr t2))))).1 = .reticMid e2 := fun t2 ↦ by
    dsimp only [φ, uL2, uR2, uM2]; cases t2 <;> simp
  have hmem0 : ∀ t0 : ReticTriple,
      (φ (.inl (.inr t0))).1 = .reticLeft e ∨
      (φ (.inl (.inr t0))).1 = .reticRight e ∨
      (φ (.inl (.inr t0))).1 = .reticMid e := fun t0 ↦ by
    dsimp only [φ, uL, uR, uM]; cases t0 <;> simp
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_⟩
  · refine injective_of_internal_and_leaves h φ ?_ ?_ lin ?_ hlinInj
    · intro x y hEq
      rcases x with ((u | t1) | (u | t1)) | t1
      · exact nomatch u
      · rcases y with ((w | t2) | (w | t2)) | t2
        · exact nomatch w
        · dsimp only [φ, uL1, uR1, uM1] at hEq
          cases t1 <;> cases t2 <;> first | rfl | cases hEq
        · exact nomatch w
        · exact absurd hEq (reticTriple_ne_of_rank_ne_oc2 h12 _ _ (hmem1 t1) (hmem2 t2))
        · exact absurd hEq (reticTriple_ne_of_rank_ne_oc2 h1e _ _ (hmem1 t1) (hmem0 t2))
      · exact nomatch u
      · rcases y with ((w | t2) | (w | t2)) | t2
        · exact nomatch w
        · exact absurd hEq.symm (reticTriple_ne_of_rank_ne_oc2 h12 _ _ (hmem1 t2) (hmem2 t1))
        · exact nomatch w
        · dsimp only [φ, uL2, uR2, uM2] at hEq
          cases t1 <;> cases t2 <;> first | rfl | cases hEq
        · exact absurd hEq (reticTriple_ne_of_rank_ne_oc2 h2e _ _ (hmem2 t1) (hmem0 t2))
      · rcases y with ((w | t2) | (w | t2)) | t2
        · exact nomatch w
        · exact absurd hEq.symm (reticTriple_ne_of_rank_ne_oc2 h1e _ _ (hmem1 t2) (hmem0 t1))
        · exact nomatch w
        · exact absurd hEq.symm (reticTriple_ne_of_rank_ne_oc2 h2e _ _ (hmem2 t2) (hmem0 t1))
        · dsimp only [φ, uL, uR, uM] at hEq
          cases t1 <;> cases t2 <;> first | rfl | cases hEq
    · intro x j
      rcases x with ((u | t) | (u | t)) | t
      · exact nomatch u
      · cases t <;> simp [φ, uL1, uR1, uM1]
      · exact nomatch u
      · cases t <;> simp [φ, uL2, uR2, uM2]
      · cases t <;> simp [φ, uL, uR, uM]
    · intro i; fin_cases i
      · exact ⟨hsp.2.2.2.2.1, rfl⟩
      · exact ⟨hsp.2.2.2.2.2.1, rfl⟩
      · exact ⟨ht.2.1, rfl⟩
      · exact ⟨hsp.2.2.2.2.2.2.1, rfl⟩
      · exact ⟨hsp.2.2.2.2.2.2.2.1, rfl⟩
      · exact ⟨ht.2.2.2, rfl⟩
      · exact ⟨ht.2.2.1, rfl⟩
  · ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨x, rfl⟩
      rcases x with (((u | t) | (u | t)) | t) | i
      · exact nomatch u
      · cases t <;> simp [φ, uL1, uR1, uM1]
      · exact nomatch u
      · cases t <;> simp [φ, uL2, uR2, uM2]
      · cases t <;> simp [φ, uL, uR, uM]
      · fin_cases i <;> simp [φ, l01, l11, l0, l02, l12, l1, lm]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl)
      · exact ⟨.inl (.inl (.inl (.inr .left))), rfl⟩
      · exact ⟨.inl (.inl (.inl (.inr .right))), rfl⟩
      · exact ⟨.inl (.inl (.inl (.inr .mid))), rfl⟩
      · exact ⟨.inl (.inl (.inr (.inr .left))), rfl⟩
      · exact ⟨.inl (.inl (.inr (.inr .right))), rfl⟩
      · exact ⟨.inl (.inl (.inr (.inr .mid))), rfl⟩
      · exact ⟨.inl (.inr .left), rfl⟩
      · exact ⟨.inl (.inr .right), rfl⟩
      · exact ⟨.inl (.inr .mid), rfl⟩
      · exact ⟨.inr 0, rfl⟩
      · exact ⟨.inr 1, rfl⟩
      · exact ⟨.inr 3, rfl⟩
      · exact ⟨.inr 4, rfl⟩
      · exact ⟨.inr 2, rfl⟩
      · exact ⟨.inr 6, rfl⟩
      · exact ⟨.inr 5, rfl⟩
  · intro x; rcases x with ((u | t) | (u | t)) | t
    · exact nomatch u
    · cases t
      · change if false then _ else _; simp only [Bool.false_eq_true, ↓reduceIte]
        exact (isTreeNode_toPhylogeneticNetwork_iff h uL1).mpr (Or.inr (Or.inl ⟨e1, rfl⟩))
      · change if false then _ else _; simp only [Bool.false_eq_true, ↓reduceIte]
        exact (isTreeNode_toPhylogeneticNetwork_iff h uR1).mpr (Or.inr (Or.inr ⟨e1, rfl⟩))
      · change if true then _ else _; simp only [↓reduceIte]
        exact (isReticNode_toPhylogeneticNetwork_iff h uM1).mpr ⟨e1, rfl⟩
    · exact nomatch u
    · cases t
      · change if false then _ else _; simp only [Bool.false_eq_true, ↓reduceIte]
        exact (isTreeNode_toPhylogeneticNetwork_iff h uL2).mpr (Or.inr (Or.inl ⟨e2, rfl⟩))
      · change if false then _ else _; simp only [Bool.false_eq_true, ↓reduceIte]
        exact (isTreeNode_toPhylogeneticNetwork_iff h uR2).mpr (Or.inr (Or.inr ⟨e2, rfl⟩))
      · change if true then _ else _; simp only [↓reduceIte]
        exact (isReticNode_toPhylogeneticNetwork_iff h uM2).mpr ⟨e2, rfl⟩
    · cases t
      · change if false then _ else _; simp only [Bool.false_eq_true, ↓reduceIte]
        exact (isTreeNode_toPhylogeneticNetwork_iff h uL).mpr (Or.inr (Or.inl ⟨e, rfl⟩))
      · change if false then _ else _; simp only [Bool.false_eq_true, ↓reduceIte]
        exact (isTreeNode_toPhylogeneticNetwork_iff h uR).mpr (Or.inr (Or.inr ⟨e, rfl⟩))
      · change if true then _ else _; simp only [↓reduceIte]
        exact (isReticNode_toPhylogeneticNetwork_iff h uM).mpr ⟨e, rfl⟩
  · intro i; fin_cases i
    · exact (isLeaf_toPhylogeneticNetwork_iff' h l01).mpr ⟨_, rfl⟩
    · exact (isLeaf_toPhylogeneticNetwork_iff' h l11).mpr ⟨_, rfl⟩
    · exact (isLeaf_toPhylogeneticNetwork_iff' h l0).mpr ⟨_, rfl⟩
    · exact (isLeaf_toPhylogeneticNetwork_iff' h l02).mpr ⟨_, rfl⟩
    · exact (isLeaf_toPhylogeneticNetwork_iff' h l12).mpr ⟨_, rfl⟩
    · exact (isLeaf_toPhylogeneticNetwork_iff' h l1).mpr ⟨_, rfl⟩
    · exact (isLeaf_toPhylogeneticNetwork_iff' h lm).mpr ⟨_, rfl⟩
  · intro x y hxy
    rcases overlapC2_adj_spec hxy with
      ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
    · exact adj_reticLeft_reticMid h hr1
    · exact adj_reticLeft_of_consumes h hr1 (extLineages_extIndexOf h (e1.val, .o0) hsp.2.2.2.2.1)
    · exact adj_reticRight_reticMid h hr1
    · exact adj_reticRight_of_consumes h hr1
        (extLineages_extIndexOf h (e1.val, .o1) hsp.2.2.2.2.2.1)
    · exact adj_reticMid_of_consumes h hr1 ⟨p1, hev.trans
        (congrArg (fun z ↦ EventRecord.retic z p1) hsp.2.2.1)⟩
    · exact adj_reticLeft_reticMid h hr2
    · exact adj_reticLeft_of_consumes h hr2
        (extLineages_extIndexOf h (e2.val, .o0) hsp.2.2.2.2.2.2.1)
    · exact adj_reticRight_reticMid h hr2
    · exact adj_reticRight_of_consumes h hr2
        (extLineages_extIndexOf h (e2.val, .o1) hsp.2.2.2.2.2.2.2.1)
    · exact adj_reticMid_of_consumes h hr2 ⟨p0, hev.trans
        (congrArg (EventRecord.retic p0) hsp.2.2.2.1)⟩
    · exact adj_reticLeft_reticMid h ht.1
    · exact adj_reticLeft_of_consumes h ht.1 (extLineages_extIndexOf h (e.val, .o0) ht.2.1)
    · exact adj_reticRight_reticMid h ht.1
    · exact adj_reticRight_of_consumes h ht.1 (extLineages_extIndexOf h (e.val, .o1) ht.2.2.2)
    · exact adj_reticMid_of_consumes h ht.1 (extLineages_extIndexOf h (e.val, .mid) ht.2.2.1)

private noncomputable def oc2VSet {n : ℕ} (h : ForwardHistory n) (e : Fin (n - 1))
    (ho : isOverlapC2 h e = true) : Finset (ForwardVertex h) :=
  let w := overlapC2_exists_witness ho
  let sp := overlapC2_spec_of_eq ho w.choose_spec.choose_spec
  let e1 := sp.choose
  let e2 := sp.choose_spec.choose
  let hsp := sp.choose_spec.choose_spec.choose_spec.choose_spec
  let ht := (isTrident_eq_true_iff h e).mp hsp.1
  {⟨.reticLeft e1, sp.choose_spec.choose_spec.choose⟩,
   ⟨.reticRight e1, sp.choose_spec.choose_spec.choose⟩,
   ⟨.reticMid e1, sp.choose_spec.choose_spec.choose⟩,
   ⟨.reticLeft e2, sp.choose_spec.choose_spec.choose_spec.choose⟩,
   ⟨.reticRight e2, sp.choose_spec.choose_spec.choose_spec.choose⟩,
   ⟨.reticMid e2, sp.choose_spec.choose_spec.choose_spec.choose⟩,
   ⟨.reticLeft e, ht.1⟩, ⟨.reticRight e, ht.1⟩, ⟨.reticMid e, ht.1⟩,
   ⟨.leaf (extIndexOf h (e1.val, .o0) hsp.2.2.2.2.1), rfl⟩,
   ⟨.leaf (extIndexOf h (e1.val, .o1) hsp.2.2.2.2.2.1), rfl⟩,
   ⟨.leaf (extIndexOf h (e2.val, .o0) hsp.2.2.2.2.2.2.1), rfl⟩,
   ⟨.leaf (extIndexOf h (e2.val, .o1) hsp.2.2.2.2.2.2.2.1), rfl⟩,
   ⟨.leaf (extIndexOf h (e.val, .o0) ht.2.1), rfl⟩,
   ⟨.leaf (extIndexOf h (e.val, .mid) ht.2.2.1), rfl⟩,
   ⟨.leaf (extIndexOf h (e.val, .o1) ht.2.2.2), rfl⟩}

private lemma oc2VSet_eq_of_events {n : ℕ} (h : ForwardHistory n) {e e1 e2 : Fin (n - 1)}
    (ho : isOverlapC2 h e = true) (hev : h.events e = .retic (e1.val, .mid) (e2.val, .mid))
    (hr1 : h.isValidVertex (.reticMid e1) = true)
    (hr2 : h.isValidVertex (.reticMid e2) = true)
    (ht : isTrident h e = true)
    (hi01 : isExt h (e1.val, .o0) = true) (hi11 : isExt h (e1.val, .o1) = true)
    (hi02 : isExt h (e2.val, .o0) = true) (hi12 : isExt h (e2.val, .o1) = true) :
    oc2VSet h e ho =
      {⟨.reticLeft e1, hr1⟩, ⟨.reticRight e1, hr1⟩, ⟨.reticMid e1, hr1⟩,
       ⟨.reticLeft e2, hr2⟩, ⟨.reticRight e2, hr2⟩, ⟨.reticMid e2, hr2⟩,
       ⟨.reticLeft e, ((isTrident_eq_true_iff h e).mp ht).1⟩,
       ⟨.reticRight e, ((isTrident_eq_true_iff h e).mp ht).1⟩,
       ⟨.reticMid e, ((isTrident_eq_true_iff h e).mp ht).1⟩,
       ⟨.leaf (extIndexOf h (e1.val, .o0) hi01), rfl⟩,
       ⟨.leaf (extIndexOf h (e1.val, .o1) hi11), rfl⟩,
       ⟨.leaf (extIndexOf h (e2.val, .o0) hi02), rfl⟩,
       ⟨.leaf (extIndexOf h (e2.val, .o1) hi12), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .o0) ((isTrident_eq_true_iff h e).mp ht).2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .mid) ((isTrident_eq_true_iff h e).mp ht).2.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .o1) ((isTrident_eq_true_iff h e).mp ht).2.2.2), rfl⟩} := by
  dsimp only [oc2VSet]
  let w := overlapC2_exists_witness ho
  let sp := overlapC2_spec_of_eq ho w.choose_spec.choose_spec
  let hsp := sp.choose_spec.choose_spec.choose_spec.choose_spec
  rcases EventRecord.retic.inj (w.choose_spec.choose_spec.symm.trans hev) with ⟨hq0, hq1⟩
  have he1eq : sp.choose = e1 := Fin.ext (congrArg Prod.fst (hsp.2.2.1.symm.trans hq0))
  have he2eq : sp.choose_spec.choose = e2 :=
    Fin.ext (congrArg Prod.fst (hsp.2.2.2.1.symm.trans hq1))
  have hEqFun : ∀ {e1' e2' : Fin (n - 1)}, e1' = e1 → e2' = e2 →
      ∀ {hr1' : h.isValidVertex (.reticMid e1') = true}
        {hr2' : h.isValidVertex (.reticMid e2') = true} {ht' : isTrident h e = true}
        {hi01' : isExt h (e1'.val, .o0) = true} {hi11' : isExt h (e1'.val, .o1) = true}
        {hi02' : isExt h (e2'.val, .o0) = true} {hi12' : isExt h (e2'.val, .o1) = true},
        ({⟨.reticLeft e1', hr1'⟩, ⟨.reticRight e1', hr1'⟩, ⟨.reticMid e1', hr1'⟩,
          ⟨.reticLeft e2', hr2'⟩, ⟨.reticRight e2', hr2'⟩, ⟨.reticMid e2', hr2'⟩,
          ⟨.reticLeft e, ((isTrident_eq_true_iff h e).mp ht').1⟩,
          ⟨.reticRight e, ((isTrident_eq_true_iff h e).mp ht').1⟩,
          ⟨.reticMid e, ((isTrident_eq_true_iff h e).mp ht').1⟩,
          ⟨.leaf (extIndexOf h (e1'.val, .o0) hi01'), rfl⟩,
          ⟨.leaf (extIndexOf h (e1'.val, .o1) hi11'), rfl⟩,
          ⟨.leaf (extIndexOf h (e2'.val, .o0) hi02'), rfl⟩,
          ⟨.leaf (extIndexOf h (e2'.val, .o1) hi12'), rfl⟩,
          ⟨.leaf (extIndexOf h (e.val, .o0) ((isTrident_eq_true_iff h e).mp ht').2.1), rfl⟩,
          ⟨.leaf (extIndexOf h (e.val, .mid) ((isTrident_eq_true_iff h e).mp ht').2.2.1), rfl⟩,
          ⟨.leaf (extIndexOf h (e.val, .o1) ((isTrident_eq_true_iff h e).mp ht').2.2.2), rfl⟩} :
            Finset (ForwardVertex h)) =
        {⟨.reticLeft e1, hr1⟩, ⟨.reticRight e1, hr1⟩, ⟨.reticMid e1, hr1⟩,
         ⟨.reticLeft e2, hr2⟩, ⟨.reticRight e2, hr2⟩, ⟨.reticMid e2, hr2⟩,
         ⟨.reticLeft e, ((isTrident_eq_true_iff h e).mp ht).1⟩,
         ⟨.reticRight e, ((isTrident_eq_true_iff h e).mp ht).1⟩,
         ⟨.reticMid e, ((isTrident_eq_true_iff h e).mp ht).1⟩,
         ⟨.leaf (extIndexOf h (e1.val, .o0) hi01), rfl⟩,
         ⟨.leaf (extIndexOf h (e1.val, .o1) hi11), rfl⟩,
         ⟨.leaf (extIndexOf h (e2.val, .o0) hi02), rfl⟩,
         ⟨.leaf (extIndexOf h (e2.val, .o1) hi12), rfl⟩,
         ⟨.leaf (extIndexOf h (e.val, .o0) ((isTrident_eq_true_iff h e).mp ht).2.1), rfl⟩,
         ⟨.leaf (extIndexOf h (e.val, .mid) ((isTrident_eq_true_iff h e).mp ht).2.2.1), rfl⟩,
         ⟨.leaf (extIndexOf h (e.val, .o1) ((isTrident_eq_true_iff h e).mp ht).2.2.2), rfl⟩} := by
    intro e1' e2' he1' he2' _ _ _ _ _ _ _; subst he1' he2'; rfl
  exact hEqFun he1eq he2eq (ht' := hsp.1)

private lemma finset7_oc2_tail {α : Type*} [DecidableEq α]
    {x01 x11 x02 x12 x0 xm x1 y0 y1 y2 y3 y4 y5 y6 : α}
    (h01 : (y0 = x01 ∧ y1 = x11) ∨ (y0 = x11 ∧ y1 = x01))
    (h34 : (y3 = x02 ∧ y4 = x12) ∨ (y3 = x12 ∧ y4 = x02))
    (h25 : (y2 = x0 ∧ y5 = x1) ∨ (y2 = x1 ∧ y5 = x0))
    (h6 : y6 = xm) :
    ({x01, x11, x02, x12, x0, xm, x1} : Finset α) = {y0, y1, y2, y3, y4, y5, y6} := by
  subst h6
  ext z
  rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h34 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h25 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto

private lemma finset7_oc2_tail_swap {α : Type*} [DecidableEq α]
    {x01 x11 x02 x12 x0 xm x1 y0 y1 y2 y3 y4 y5 y6 : α}
    (h01 : (y0 = x02 ∧ y1 = x12) ∨ (y0 = x12 ∧ y1 = x02))
    (h34 : (y3 = x01 ∧ y4 = x11) ∨ (y3 = x11 ∧ y4 = x01))
    (h25 : (y2 = x0 ∧ y5 = x1) ∨ (y2 = x1 ∧ y5 = x0))
    (h6 : y6 = xm) :
    ({x01, x11, x02, x12, x0, xm, x1} : Finset α) = {y0, y1, y2, y3, y4, y5, y6} := by
  subst h6
  ext z
  rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h34 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h25 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto

private lemma finset9_prefix_swap_oc2 {α : Type*} [DecidableEq α]
    (a1 a2 a3 b1 b2 b3 : α) (T : Finset α) :
    (insert b1 (insert b2 (insert b3 (insert a1 (insert a2 (insert a3 T))))) : Finset α) =
      insert a1 (insert a2 (insert a3 (insert b1 (insert b2 (insert b3 T))))) := by
  ext z; simp only [Finset.mem_insert]; tauto

private lemma finset16_oc2_eq {α : Type*} [DecidableEq α]
    {a1 a2 a3 b1 b2 b3 c1 c2 c3 x01 x11 x02 x12 x0 xm x1
      a1' a2' b1' b2' c1' c2' y0 y1 y2 y3 y4 y5 y6 : α}
    (ha : (a1 = a1' ∧ a2 = a2') ∨ (a1 = a2' ∧ a2 = a1'))
    (hb : (b1 = b1' ∧ b2 = b2') ∨ (b1 = b2' ∧ b2 = b1'))
    (hc : (c1 = c1' ∧ c2 = c2') ∨ (c1 = c2' ∧ c2 = c1'))
    (h01 : (y0 = x01 ∧ y1 = x11) ∨ (y0 = x11 ∧ y1 = x01))
    (h34 : (y3 = x02 ∧ y4 = x12) ∨ (y3 = x12 ∧ y4 = x02))
    (h25 : (y2 = x0 ∧ y5 = x1) ∨ (y2 = x1 ∧ y5 = x0)) (h6 : y6 = xm) :
    ({a1, a2, a3, b1, b2, b3, c1, c2, c3, x01, x11, x02, x12, x0, xm, x1} : Finset α) =
      {a1', a2', a3, b1', b2', b3, c1', c2', c3, y0, y1, y2, y3, y4, y5, y6} := by
  have htail := finset7_oc2_tail h01 h34 h25 h6
  rw [congrArg (insert a1) (congrArg (insert a2) (congrArg (insert a3)
    (congrArg (insert b1) (congrArg (insert b2) (congrArg (insert b3)
    (congrArg (insert c1) (congrArg (insert c2) (congrArg (insert c3) htail))))))))]
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Finset.insert_comm _ _ _
    · exact congrArg (insert _) (congrArg (insert _) (congrArg (insert _)
        (Finset.insert_comm _ _ _)))
    · rw [Finset.insert_comm a1 a2, congrArg (insert a2) (congrArg (insert a1)
        (congrArg (insert a3) (Finset.insert_comm _ _ _)))]
  · rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact congrArg (insert _) (congrArg (insert _) (congrArg (insert _)
        (congrArg (insert _) (congrArg (insert _) (congrArg (insert _)
        (Finset.insert_comm _ _ _))))))
    · rw [Finset.insert_comm a1 a2, congrArg (insert a2) (congrArg (insert a1) (congrArg (insert a3)
        (congrArg (insert b1) (congrArg (insert b2) (congrArg (insert b3)
        (Finset.insert_comm _ _ _))))))]
    · rw [congrArg (insert a1) (congrArg (insert a2) (congrArg (insert a3)
        (by rw [Finset.insert_comm b1 b2, congrArg (insert b2) (congrArg (insert b1)
          (congrArg (insert b3) (Finset.insert_comm _ _ _)))])))]
    · rw [Finset.insert_comm a1 a2, congrArg (insert a2) (congrArg (insert a1) (congrArg (insert a3)
        (by rw [Finset.insert_comm b1 b2, congrArg (insert b2) (congrArg (insert b1)
          (congrArg (insert b3) (Finset.insert_comm _ _ _)))])))]

private lemma finset16_oc2_swap_eq {α : Type*} [DecidableEq α]
    {a1 a2 a3 b1 b2 b3 c1 c2 c3 x01 x11 x02 x12 x0 xm x1
      a1' a2' b1' b2' c1' c2' y0 y1 y2 y3 y4 y5 y6 : α}
    (ha : (a1 = a1' ∧ a2 = a2') ∨ (a1 = a2' ∧ a2 = a1'))
    (hb : (b1 = b1' ∧ b2 = b2') ∨ (b1 = b2' ∧ b2 = b1'))
    (hc : (c1 = c1' ∧ c2 = c2') ∨ (c1 = c2' ∧ c2 = c1'))
    (h01 : (y0 = x02 ∧ y1 = x12) ∨ (y0 = x12 ∧ y1 = x02))
    (h34 : (y3 = x01 ∧ y4 = x11) ∨ (y3 = x11 ∧ y4 = x01))
    (h25 : (y2 = x0 ∧ y5 = x1) ∨ (y2 = x1 ∧ y5 = x0)) (h6 : y6 = xm) :
    ({b1, b2, b3, a1, a2, a3, c1, c2, c3, x01, x11, x02, x12, x0, xm, x1} : Finset α) =
      {a1', a2', a3, b1', b2', b3, c1', c2', c3, y0, y1, y2, y3, y4, y5, y6} := by
  have htail := finset7_oc2_tail_swap h01 h34 h25 h6
  rw [congrArg (insert b1) (congrArg (insert b2) (congrArg (insert b3)
    (congrArg (insert a1) (congrArg (insert a2) (congrArg (insert a3)
    (congrArg (insert c1) (congrArg (insert c2) (congrArg (insert c3) htail)))))))),
    finset9_prefix_swap_oc2 a1 a2 a3 b1 b2 b3 _]
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Finset.insert_comm _ _ _
    · exact congrArg (insert _) (congrArg (insert _) (congrArg (insert _)
        (Finset.insert_comm _ _ _)))
    · rw [Finset.insert_comm a1 a2, congrArg (insert a2) (congrArg (insert a1)
        (congrArg (insert a3) (Finset.insert_comm _ _ _)))]
  · rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact congrArg (insert _) (congrArg (insert _) (congrArg (insert _)
        (congrArg (insert _) (congrArg (insert _) (congrArg (insert _)
        (Finset.insert_comm _ _ _))))))
    · rw [Finset.insert_comm a1 a2, congrArg (insert a2) (congrArg (insert a1) (congrArg (insert a3)
        (congrArg (insert b1) (congrArg (insert b2) (congrArg (insert b3)
        (Finset.insert_comm _ _ _))))))]
    · rw [congrArg (insert a1) (congrArg (insert a2) (congrArg (insert a3)
        (by rw [Finset.insert_comm b1 b2, congrArg (insert b2) (congrArg (insert b1)
          (congrArg (insert b3) (Finset.insert_comm _ _ _)))])))]
    · rw [Finset.insert_comm a1 a2, congrArg (insert a2) (congrArg (insert a1) (congrArg (insert a3)
        (by rw [Finset.insert_comm b1 b2, congrArg (insert b2) (congrArg (insert b1)
          (congrArg (insert b3) (Finset.insert_comm _ _ _)))])))]

private lemma patternOverlapC2_surj {n : ℕ} (h : ForwardHistory n) (S : Finset (ForwardVertex h))
    (hS : h.toPhylogeneticNetwork.IsFringeOccurrence overlapC2Pattern S) :
    ∃ (e : Fin (n - 1)) (ho : isOverlapC2 h e = true), oc2VSet h e ho = S := by
  obtain ⟨φ, hinj, himg, hint, hleaf, hadj⟩ :=
    (PhylogeneticNetwork.isFringeOccurrence_iff _ _ _).mp hS
  let uL1 := φ (.inl (.inl (.inl (.inr .left))))
  let uR1 := φ (.inl (.inl (.inl (.inr .right))))
  let uM1 := φ (.inl (.inl (.inl (.inr .mid))))
  let uL2 := φ (.inl (.inl (.inr (.inr .left))))
  let uR2 := φ (.inl (.inl (.inr (.inr .right))))
  let uM2 := φ (.inl (.inl (.inr (.inr .mid))))
  let uL := φ (.inl (.inr .left))
  let uR := φ (.inl (.inr .right))
  let uM := φ (.inl (.inr .mid))
  let w0 := φ (.inr 0); let w1 := φ (.inr 1); let w2 := φ (.inr 2)
  let w3 := φ (.inr 3); let w4 := φ (.inr 4); let w5 := φ (.inr 5); let w6 := φ (.inr 6)
  have hL1 := isTreeNode_of_fringe_hint hint (.inl (.inl (.inr .left))) rfl
  have hR1 := isTreeNode_of_fringe_hint hint (.inl (.inl (.inr .right))) rfl
  have hM1 := isReticNode_of_fringe_hint hint (.inl (.inl (.inr .mid))) rfl
  have hL2 := isTreeNode_of_fringe_hint hint (.inl (.inr (.inr .left))) rfl
  have hR2 := isTreeNode_of_fringe_hint hint (.inl (.inr (.inr .right))) rfl
  have hM2 := isReticNode_of_fringe_hint hint (.inl (.inr (.inr .mid))) rfl
  have hL := isTreeNode_of_fringe_hint hint (.inr .left) rfl
  have hR := isTreeNode_of_fringe_hint hint (.inr .right) rfl
  have hM := isReticNode_of_fringe_hint hint (.inr .mid) rfl
  have hneLR : uL ≠ uR := fun hc ↦ by cases hinj hc
  have hneLR1 : uL1 ≠ uR1 := fun hc ↦ by cases hinj hc
  have hneLR2 : uL2 ≠ uR2 := fun hc ↦ by cases hinj hc
  have hneM12 : uM1 ≠ uM2 := fun hc ↦ by cases hinj hc
  obtain ⟨e, he, hMeq, hLR⟩ := reticMid_parents_of_adj h hM hL hR hneLR
    (hadj _ _ (by decide)) (hadj _ _ (by decide))
  obtain ⟨e1, hr1, hi01, hi11, hMeq1, hcons1, hre1, hLR1⟩ :=
    upper_retic_mid_of_child_and_leaves h (v := uL) hM1 hL1 hR1 hneLR1
      (hadj _ _ (by decide)) (hadj _ _ (by decide)) (hadj _ _ (by decide))
      (hadj _ _ (by decide)) (hadj _ _ (by decide)) (hleaf 0) (hleaf 1)
  obtain ⟨e2, hr2, hi02, hi12, hMeq2, hcons2, hre2, hLR2⟩ :=
    upper_retic_mid_of_child_and_leaves h (v := uR) hM2 hL2 hR2 hneLR2
      (hadj _ _ (by decide)) (hadj _ _ (by decide)) (hadj _ _ (by decide))
      (hadj _ _ (by decide)) (hadj _ _ (by decide)) (hleaf 3) (hleaf 4)
  change uM = _ at hMeq
  change (uL = _ ∧ uR = _) ∨ (uL = _ ∧ uR = _) at hLR
  change uM1 = _ at hMeq1
  change uM2 = _ at hMeq2
  have hne12 : e1 ≠ e2 := fun hc ↦ by subst hc; exact hneM12 (hMeq1.trans hMeq2.symm)
  have h2 : h.toPhylogeneticNetwork.digraph.Adj uL w2 := hadj _ _ (by decide)
  have h5 : h.toPhylogeneticNetwork.digraph.Adj uR w5 := hadj _ _ (by decide)
  have hm : h.toPhylogeneticNetwork.digraph.Adj uM w6 := hadj _ _ (by decide)
  have himg_eq : Finset.univ.image φ =
      {uL1, uR1, uM1, uL2, uR2, uM2, uL, uR, uM, w0, w1, w2, w3, w4, w5, w6} := by
    ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨x, rfl⟩
      rcases x with (((u | t) | (u | t)) | t) | i
      · exact nomatch u
      · cases t <;> simp [uL1, uR1, uM1]
      · exact nomatch u
      · cases t <;> simp [uL2, uR2, uM2]
      · cases t <;> simp [uL, uR, uM]
      · fin_cases i <;> simp [w0, w1, w2, w3, w4, w5, w6]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl)
      · exact ⟨.inl (.inl (.inl (.inr .left))), rfl⟩
      · exact ⟨.inl (.inl (.inl (.inr .right))), rfl⟩
      · exact ⟨.inl (.inl (.inl (.inr .mid))), rfl⟩
      · exact ⟨.inl (.inl (.inr (.inr .left))), rfl⟩
      · exact ⟨.inl (.inl (.inr (.inr .right))), rfl⟩
      · exact ⟨.inl (.inl (.inr (.inr .mid))), rfl⟩
      · exact ⟨.inl (.inr .left), rfl⟩
      · exact ⟨.inl (.inr .right), rfl⟩
      · exact ⟨.inl (.inr .mid), rfl⟩
      · exact ⟨.inr 0, rfl⟩
      · exact ⟨.inr 1, rfl⟩
      · exact ⟨.inr 2, rfl⟩
      · exact ⟨.inr 3, rfl⟩
      · exact ⟨.inr 4, rfl⟩
      · exact ⟨.inr 5, rfl⟩
      · exact ⟨.inr 6, rfl⟩
  have hw01_eq : (w0 = ⟨.leaf (extIndexOf h (e1.val, .o0) hi01), rfl⟩ ∧
        w1 = ⟨.leaf (extIndexOf h (e1.val, .o1) hi11), rfl⟩) ∨
      (w0 = ⟨.leaf (extIndexOf h (e1.val, .o1) hi11), rfl⟩ ∧
        w1 = ⟨.leaf (extIndexOf h (e1.val, .o0) hi01), rfl⟩) :=
    hLR1.elim (fun ⟨_, _, a, b⟩ ↦ Or.inl ⟨a, b⟩) (fun ⟨_, _, a, b⟩ ↦ Or.inr ⟨a, b⟩)
  have hw34_eq : (w3 = ⟨.leaf (extIndexOf h (e2.val, .o0) hi02), rfl⟩ ∧
        w4 = ⟨.leaf (extIndexOf h (e2.val, .o1) hi12), rfl⟩) ∨
      (w3 = ⟨.leaf (extIndexOf h (e2.val, .o1) hi12), rfl⟩ ∧
        w4 = ⟨.leaf (extIndexOf h (e2.val, .o0) hi02), rfl⟩) :=
    hLR2.elim (fun ⟨_, _, a, b⟩ ↦ Or.inl ⟨a, b⟩) (fun ⟨_, _, a, b⟩ ↦ Or.inr ⟨a, b⟩)
  have hLR1' : (⟨.reticLeft e1, hr1⟩ = uL1 ∧ ⟨.reticRight e1, hr1⟩ = uR1) ∨
      (⟨.reticLeft e1, hr1⟩ = uR1 ∧ ⟨.reticRight e1, hr1⟩ = uL1) :=
    hLR1.elim (fun ⟨a, b, _⟩ ↦ Or.inl ⟨a.symm, b.symm⟩)
      (fun ⟨a, b, _⟩ ↦ Or.inr ⟨b.symm, a.symm⟩)
  have hLR2' : (⟨.reticLeft e2, hr2⟩ = uL2 ∧ ⟨.reticRight e2, hr2⟩ = uR2) ∨
      (⟨.reticLeft e2, hr2⟩ = uR2 ∧ ⟨.reticRight e2, hr2⟩ = uL2) :=
    hLR2.elim (fun ⟨a, b, _⟩ ↦ Or.inl ⟨a.symm, b.symm⟩)
      (fun ⟨a, b, _⟩ ↦ Or.inr ⟨b.symm, a.symm⟩)
  rcases hLR with ⟨hLeq, hReq⟩ | ⟨hLeq, hReq⟩
  · rw [hLeq] at h2 hcons1; rw [hMeq] at hm; rw [hReq] at h5 hcons2
    obtain ⟨ht, hw2, hwm, hw5⟩ :=
      isTrident_of_reticMid_three_leaves h he h2 hm h5 (hleaf 2) (hleaf 6) (hleaf 5)
    have hev_e := events_retic_of_consumes_left_right hcons1 hcons2
    have ho : isOverlapC2 h e = true := by
      rw [isOverlapC2_def, isPatternC2On_def, isPatternC2On_def, ht, hev_e]
      simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, e1.isLt, e2.isLt, ↓reduceDIte,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨fun hc ↦ hne12 (Fin.ext hc), hr1⟩, rfl⟩, hre1⟩,
        ⟨⟨⟨fun hc ↦ hne12 (Fin.ext hc), hr2⟩, rfl⟩, hre2⟩⟩
    refine ⟨e, ho, ?_⟩
    rw [oc2VSet_eq_of_events h ho hev_e hr1 hr2 ht hi01 hi11 hi02 hi12,
      ← himg, himg_eq, hMeq1, hMeq2, hMeq]
    exact finset16_oc2_eq hLR1' hLR2' (Or.inl ⟨hLeq.symm, hReq.symm⟩)
      hw01_eq hw34_eq (Or.inl ⟨hw2, hw5⟩) hwm
  · rw [hReq] at h5 hcons2; rw [hMeq] at hm; rw [hLeq] at h2 hcons1
    obtain ⟨ht, hw5, hwm, hw2⟩ :=
      isTrident_of_reticMid_three_leaves h he h5 hm h2 (hleaf 5) (hleaf 6) (hleaf 2)
    have hev_e := events_retic_of_consumes_left_right hcons2 hcons1
    have ho : isOverlapC2 h e = true := by
      rw [isOverlapC2_def, isPatternC2On_def, isPatternC2On_def, ht, hev_e]
      simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, e1.isLt, e2.isLt, ↓reduceDIte,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨fun hc ↦ hne12 (Fin.ext hc.symm), hr2⟩, rfl⟩, hre2⟩,
        ⟨⟨⟨fun hc ↦ hne12 (Fin.ext hc.symm), hr1⟩, rfl⟩, hre1⟩⟩
    refine ⟨e, ho, ?_⟩
    rw [oc2VSet_eq_of_events h ho hev_e hr2 hr1 ht hi02 hi12 hi01 hi11,
      ← himg, himg_eq, hMeq1, hMeq2, hMeq]
    exact finset16_oc2_swap_eq hLR1' hLR2' (Or.inr ⟨hReq.symm, hLeq.symm⟩)
      hw01_eq hw34_eq (Or.inr ⟨hw2, hw5⟩) hwm

/-- Graph-theoretic occurrence count of `overlapC2Pattern` in `h.toPhylogeneticNetwork` equals
`countOverlapC2 h`. -/
theorem fringeOccurrenceCount_overlapC2Pattern {n : ℕ} (h : ForwardHistory n) :
    h.toPhylogeneticNetwork.fringeOccurrenceCount overlapC2Pattern = countOverlapC2 h := by
  rw [PhylogeneticNetwork.fringeOccurrenceCount_def, countOverlapC2_def]
  let S_e := Finset.univ.filter fun e : Fin (n - 1) ↦ isOverlapC2 h e = true
  have hcard : (∑ e : Fin (n - 1), if isOverlapC2 h e then 1 else 0) = S_e.card := by simp [S_e]
  rw [hcard]; symm
  refine Finset.card_bij (fun e he ↦ oc2VSet h e (Finset.mem_filter.mp he).2) ?_ ?_ ?_
  · intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    let ho := (Finset.mem_filter.mp he).2
    exact overlapC2_vset_mem_eq h ho (overlapC2_exists_witness ho).choose_spec.choose_spec
  · intro e1 he1 e2 he2 hEq
    have ho1 := (Finset.mem_filter.mp he1).2
    have ho2 := (Finset.mem_filter.mp he2).2
    let w1 := overlapC2_exists_witness ho1
    let sp1 := overlapC2_spec_of_eq ho1 w1.choose_spec.choose_spec
    let w2 := overlapC2_exists_witness ho2
    let sp2 := overlapC2_spec_of_eq ho2 w2.choose_spec.choose_spec
    have hsp1 := sp1.choose_spec.choose_spec.choose_spec.choose_spec
    have hsp2 := sp2.choose_spec.choose_spec.choose_spec.choose_spec
    have hmem1 : ⟨.reticMid e1, ((isTrident_eq_true_iff h e1).mp hsp1.1).1⟩ ∈
        oc2VSet h e2 ho2 := by
      rw [← hEq]; simp [oc2VSet]
    simp only [oc2VSet, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
      RawVertex.reticMid.injEq, reduceCtorEq, false_or, or_false] at hmem1
    rcases hmem1 with h1 | h1 | h1
    · have hmem2 : ⟨.reticMid e2, ((isTrident_eq_true_iff h e2).mp hsp2.1).1⟩ ∈
          oc2VSet h e1 ho1 := by
        rw [hEq]; simp [oc2VSet]
      simp only [oc2VSet, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
        RawVertex.reticMid.injEq, reduceCtorEq, false_or, or_false] at hmem2
      rcases hmem2 with h2 | h2 | h2
      · exfalso
        have hlt1 : e1.val < e2.val := h1 ▸ hsp2.2.2.2.2.2.2.2.2.1
        have hlt2 : e2.val < e1.val := h2 ▸ hsp1.2.2.2.2.2.2.2.2.1
        omega
      · exfalso
        have hlt1 : e1.val < e2.val := h1 ▸ hsp2.2.2.2.2.2.2.2.2.1
        have hlt2 : e2.val < e1.val := h2 ▸ hsp1.2.2.2.2.2.2.2.2.2
        omega
      · exact h2.symm
    · have hmem2 : ⟨.reticMid e2, ((isTrident_eq_true_iff h e2).mp hsp2.1).1⟩ ∈
          oc2VSet h e1 ho1 := by
        rw [hEq]; simp [oc2VSet]
      simp only [oc2VSet, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
        RawVertex.reticMid.injEq, reduceCtorEq, false_or, or_false] at hmem2
      rcases hmem2 with h2 | h2 | h2
      · exfalso
        have hlt1 : e1.val < e2.val := h1 ▸ hsp2.2.2.2.2.2.2.2.2.2
        have hlt2 : e2.val < e1.val := h2 ▸ hsp1.2.2.2.2.2.2.2.2.1
        omega
      · exfalso
        have hlt1 : e1.val < e2.val := h1 ▸ hsp2.2.2.2.2.2.2.2.2.2
        have hlt2 : e2.val < e1.val := h2 ▸ hsp1.2.2.2.2.2.2.2.2.2
        omega
      · exact h2.symm
    · exact h1
  · intro S hS
    obtain ⟨e, ho, heq⟩ := patternOverlapC2_surj h S (Finset.mem_filter.mp hS).2
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩, heq⟩

end OverlapC2Bridge

/-! ### Ranked-Isomorphism and Orientation-Flip Invariance of All Pattern Counts -/

section FlipInvariance

private theorem congr_rankedNetworkIso_of_fringe {k : ℕ} (F : FringePattern k)
    (cnt : ∀ {n : ℕ}, ForwardHistory n → ℕ)
    (hbr : ∀ {n : ℕ} (h : ForwardHistory n),
      h.toPhylogeneticNetwork.fringeOccurrenceCount F = cnt h)
    {n : ℕ} {x y : ForwardHistory n × Equiv.Perm (Fin n)} (hxy : RankedNetworkIso x y) :
    cnt x.1 = cnt y.1 := by
  obtain ⟨φ, _, _⟩ := hxy
  rw [← hbr, ← hbr]
  exact PhylogeneticNetwork.fringeOccurrenceCount_congr_iso F φ

/-- Ranked-network isomorphism invariance of `cherryCount`. -/
theorem cherryCount_congr_rankedNetworkIso {n : ℕ}
    {x y : ForwardHistory n × Equiv.Perm (Fin n)} (hxy : RankedNetworkIso x y) :
    cherryCount x.1 = cherryCount y.1 :=
  congr_rankedNetworkIso_of_fringe cherryPattern (fun h' ↦ cherryCount h')
    fringeOccurrenceCount_cherryPattern hxy

/-- Orientation-flip invariance of `cherryCount` under `flipAction`. -/
theorem cherryCount_flipAction {n : ℕ} (σ : Fin (n - 1) → Bool)
    (x : ForwardHistory n × Equiv.Perm (Fin n)) :
    cherryCount (flipAction σ x).1 = cherryCount x.1 :=
  (cherryCount_congr_rankedNetworkIso (rankedNetworkIso_flipAction σ x)).symm

/-- Ranked-network isomorphism invariance of `tridentCount`. -/
theorem tridentCount_congr_rankedNetworkIso {n : ℕ}
    {x y : ForwardHistory n × Equiv.Perm (Fin n)} (hxy : RankedNetworkIso x y) :
    tridentCount x.1 = tridentCount y.1 :=
  congr_rankedNetworkIso_of_fringe tridentPattern (fun h' ↦ tridentCount h')
    fringeOccurrenceCount_tridentPattern hxy

/-- Orientation-flip invariance of `tridentCount` under `flipAction`. -/
theorem tridentCount_flipAction {n : ℕ} (σ : Fin (n - 1) → Bool)
    (x : ForwardHistory n × Equiv.Perm (Fin n)) :
    tridentCount (flipAction σ x).1 = tridentCount x.1 :=
  (tridentCount_congr_rankedNetworkIso (rankedNetworkIso_flipAction σ x)).symm

/-- Ranked-network isomorphism invariance of `countA1`. -/
theorem countA1_congr_rankedNetworkIso {n : ℕ}
    {x y : ForwardHistory n × Equiv.Perm (Fin n)} (hxy : RankedNetworkIso x y) :
    countA1 x.1 = countA1 y.1 :=
  congr_rankedNetworkIso_of_fringe patternA1 (fun h' ↦ countA1 h')
    fringeOccurrenceCount_patternA1 hxy

/-- Ranked-network isomorphism invariance of `countA2`. -/
theorem countA2_congr_rankedNetworkIso {n : ℕ}
    {x y : ForwardHistory n × Equiv.Perm (Fin n)} (hxy : RankedNetworkIso x y) :
    countA2 x.1 = countA2 y.1 :=
  congr_rankedNetworkIso_of_fringe patternA2 (fun h' ↦ countA2 h')
    fringeOccurrenceCount_patternA2 hxy

/-- Ranked-network isomorphism invariance of `countB1`. -/
theorem countB1_congr_rankedNetworkIso {n : ℕ}
    {x y : ForwardHistory n × Equiv.Perm (Fin n)} (hxy : RankedNetworkIso x y) :
    countB1 x.1 = countB1 y.1 :=
  congr_rankedNetworkIso_of_fringe patternB1 (fun h' ↦ countB1 h')
    fringeOccurrenceCount_patternB1 hxy

/-- Ranked-network isomorphism invariance of `countB2`. -/
theorem countB2_congr_rankedNetworkIso {n : ℕ}
    {x y : ForwardHistory n × Equiv.Perm (Fin n)} (hxy : RankedNetworkIso x y) :
    countB2 x.1 = countB2 y.1 :=
  congr_rankedNetworkIso_of_fringe patternB2 (fun h' ↦ countB2 h')
    fringeOccurrenceCount_patternB2 hxy

/-- Ranked-network isomorphism invariance of `countB3`. -/
theorem countB3_congr_rankedNetworkIso {n : ℕ}
    {x y : ForwardHistory n × Equiv.Perm (Fin n)} (hxy : RankedNetworkIso x y) :
    countB3 x.1 = countB3 y.1 :=
  congr_rankedNetworkIso_of_fringe patternB3 (fun h' ↦ countB3 h')
    fringeOccurrenceCount_patternB3 hxy

/-- Ranked-network isomorphism invariance of `countB4`. -/
theorem countB4_congr_rankedNetworkIso {n : ℕ}
    {x y : ForwardHistory n × Equiv.Perm (Fin n)} (hxy : RankedNetworkIso x y) :
    countB4 x.1 = countB4 y.1 :=
  congr_rankedNetworkIso_of_fringe patternB4 (fun h' ↦ countB4 h')
    fringeOccurrenceCount_patternB4 hxy

/-- Ranked-network isomorphism invariance of `countB5`. -/
theorem countB5_congr_rankedNetworkIso {n : ℕ}
    {x y : ForwardHistory n × Equiv.Perm (Fin n)} (hxy : RankedNetworkIso x y) :
    countB5 x.1 = countB5 y.1 :=
  congr_rankedNetworkIso_of_fringe patternB5 (fun h' ↦ countB5 h')
    fringeOccurrenceCount_patternB5 hxy

/-- Ranked-network isomorphism invariance of `countC1`. -/
theorem countC1_congr_rankedNetworkIso {n : ℕ}
    {x y : ForwardHistory n × Equiv.Perm (Fin n)} (hxy : RankedNetworkIso x y) :
    countC1 x.1 = countC1 y.1 :=
  congr_rankedNetworkIso_of_fringe patternC1 (fun h' ↦ countC1 h')
    fringeOccurrenceCount_patternC1 hxy

/-- Ranked-network isomorphism invariance of `countC2`. -/
theorem countC2_congr_rankedNetworkIso {n : ℕ}
    {x y : ForwardHistory n × Equiv.Perm (Fin n)} (hxy : RankedNetworkIso x y) :
    countC2 x.1 = countC2 y.1 :=
  congr_rankedNetworkIso_of_fringe patternC2 (fun h' ↦ countC2 h')
    fringeOccurrenceCount_patternC2 hxy

/-- Ranked-network isomorphism invariance of `patternCount p` for every height-`2` pattern `p`. -/
theorem patternCount_congr_rankedNetworkIso (p : PatternHeight2) {n : ℕ}
    {x y : ForwardHistory n × Equiv.Perm (Fin n)} (hxy : RankedNetworkIso x y) :
    patternCount p x.1 = patternCount p y.1 := by
  cases p
  · exact countA1_congr_rankedNetworkIso hxy
  · exact countA2_congr_rankedNetworkIso hxy
  · exact countB1_congr_rankedNetworkIso hxy
  · exact countB2_congr_rankedNetworkIso hxy
  · exact countB3_congr_rankedNetworkIso hxy
  · exact countB4_congr_rankedNetworkIso hxy
  · exact countB5_congr_rankedNetworkIso hxy
  · exact countC1_congr_rankedNetworkIso hxy
  · exact countC2_congr_rankedNetworkIso hxy

/-- Orientation-flip invariance of `patternCount p` under `flipAction`. -/
theorem patternCount_flipAction (p : PatternHeight2) {n : ℕ} (σ : Fin (n - 1) → Bool)
    (x : ForwardHistory n × Equiv.Perm (Fin n)) :
    patternCount p (flipAction σ x).1 = patternCount p x.1 :=
  (patternCount_congr_rankedNetworkIso p (rankedNetworkIso_flipAction σ x)).symm

/-- Ranked-network isomorphism invariance of `countOverlapB1`. -/
theorem countOverlapB1_congr_rankedNetworkIso {n : ℕ}
    {x y : ForwardHistory n × Equiv.Perm (Fin n)} (hxy : RankedNetworkIso x y) :
    countOverlapB1 x.1 = countOverlapB1 y.1 :=
  congr_rankedNetworkIso_of_fringe overlapB1Pattern (fun h' ↦ countOverlapB1 h')
    fringeOccurrenceCount_overlapB1Pattern hxy

/-- Ranked-network isomorphism invariance of `countNonOverlapB1`. -/
theorem countNonOverlapB1_congr_rankedNetworkIso {n : ℕ}
    {x y : ForwardHistory n × Equiv.Perm (Fin n)} (hxy : RankedNetworkIso x y) :
    countNonOverlapB1 x.1 = countNonOverlapB1 y.1 := by
  have hx := countB1_eq x.1
  have hy := countB1_eq y.1
  rw [countB1_congr_rankedNetworkIso hxy, countOverlapB1_congr_rankedNetworkIso hxy] at hx
  omega

/-- Ranked-network isomorphism invariance of `countOverlapC1`. -/
theorem countOverlapC1_congr_rankedNetworkIso {n : ℕ}
    {x y : ForwardHistory n × Equiv.Perm (Fin n)} (hxy : RankedNetworkIso x y) :
    countOverlapC1 x.1 = countOverlapC1 y.1 :=
  congr_rankedNetworkIso_of_fringe overlapC1Pattern (fun h' ↦ countOverlapC1 h')
    fringeOccurrenceCount_overlapC1Pattern hxy

/-- Ranked-network isomorphism invariance of `countNonOverlapC1`. -/
theorem countNonOverlapC1_congr_rankedNetworkIso {n : ℕ}
    {x y : ForwardHistory n × Equiv.Perm (Fin n)} (hxy : RankedNetworkIso x y) :
    countNonOverlapC1 x.1 = countNonOverlapC1 y.1 := by
  have hx := countC1_eq x.1
  have hy := countC1_eq y.1
  rw [countC1_congr_rankedNetworkIso hxy, countOverlapC1_congr_rankedNetworkIso hxy] at hx
  omega

/-- Ranked-network isomorphism invariance of `countOverlapC2`. -/
theorem countOverlapC2_congr_rankedNetworkIso {n : ℕ}
    {x y : ForwardHistory n × Equiv.Perm (Fin n)} (hxy : RankedNetworkIso x y) :
    countOverlapC2 x.1 = countOverlapC2 y.1 :=
  congr_rankedNetworkIso_of_fringe overlapC2Pattern (fun h' ↦ countOverlapC2 h')
    fringeOccurrenceCount_overlapC2Pattern hxy

/-- Ranked-network isomorphism invariance of `countNonOverlapC2`. -/
theorem countNonOverlapC2_congr_rankedNetworkIso {n : ℕ}
    {x y : ForwardHistory n × Equiv.Perm (Fin n)} (hxy : RankedNetworkIso x y) :
    countNonOverlapC2 x.1 = countNonOverlapC2 y.1 := by
  have hx := countC2_eq x.1
  have hy := countC2_eq y.1
  rw [countC2_congr_rankedNetworkIso hxy, countOverlapC2_congr_rankedNetworkIso hxy] at hx
  omega

end FlipInvariance

end Papers.arxiv_2204_07676
