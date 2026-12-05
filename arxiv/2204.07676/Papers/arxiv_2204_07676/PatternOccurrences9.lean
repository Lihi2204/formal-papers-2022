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
# Occurrence Bridge for Overlapping `(c-i)` Pattern

Proves exact equality between `h.toPhylogeneticNetwork.fringeOccurrenceCount overlapC1Pattern`
and the forward-history count `countOverlapC1 h`.
-/

public section

namespace Papers.arxiv_2204_07676

open Finset PhylogeneticTree ForwardHistory

section OverlapC1Bridge

private lemma overlapC1_exists_witness {n : ℕ} {h : ForwardHistory n} {e : Fin (n - 1)}
    (ho : isOverlapC1 h e = true) :
    ∃ p0 p1 : Lineage, h.events e = .retic p0 p1 := by
  rw [isOverlapC1_def, Bool.and_eq_true, isPatternC1On_def] at ho
  by_cases ht_b : isTrident h e = true
  · cases hev : h.events e <;> simp [ht_b, hev] at ho
    exact ⟨_, _, rfl⟩
  · have ht_f : isTrident h e = false := Bool.eq_false_iff.mpr ht_b
    have h1 := ho.1; rw [ht_f] at h1; simp at h1

private lemma overlapC1_spec_of_eq {n : ℕ} {h : ForwardHistory n} {e : Fin (n - 1)}
    {p0 p1 : Lineage} (ho : isOverlapC1 h e = true) (hev : h.events e = .retic p0 p1) :
    ∃ (e1 e2 : Fin (n - 1)) (_hr1 : h.isValidVertex (.reticMid e1) = true)
      (_hr2 : h.isValidVertex (.reticMid e2) = true) (s1 s2 : LineageSlot),
      isTrident h e = true ∧ e1 ≠ e2 ∧
      p0 = (e1.val, s1) ∧ p1 = (e2.val, s2) ∧
      (s1 = .o0 ∨ s1 = .o1) ∧ (s2 = .o0 ∨ s2 = .o1) ∧
      isExt h (e1.val, if s1 = .o0 then .o1 else .o0) = true ∧
      isExt h (e1.val, .mid) = true ∧
      isExt h (e2.val, if s2 = .o0 then .o1 else .o0) = true ∧
      isExt h (e2.val, .mid) = true ∧
      e1.val < e.val ∧ e2.val < e.val := by
  rw [isOverlapC1_def, Bool.and_eq_true] at ho
  have extractSide : ∀ (side : Fin 2), isPatternC1On h e side = true →
      ∃ (ei : Fin (n - 1)) (_hri : h.isValidVertex (.reticMid ei) = true) (si : LineageSlot),
        isTrident h e = true ∧ p0.1 ≠ p1.1 ∧
        (if side = 0 then p0 else p1) = (ei.val, si) ∧ (si = .o0 ∨ si = .o1) ∧
        isExt h (ei.val, if si = .o0 then .o1 else .o0) = true ∧
        isExt h (ei.val, .mid) = true ∧ ei.val < e.val := by
    intro side hb
    rw [isPatternC1On_def] at hb
    by_cases ht_b : isTrident h e = true
    · rw [ht_b, hev] at hb; dsimp only at hb
      let eiv := (if side = 0 then p0 else p1).1
      let si := (if side = 0 then p0 else p1).2
      change (if hei : eiv < n - 1 then
        decide (p0.1 ≠ p1.1) && (h.events ⟨eiv, hei⟩).isRetic &&
          si.isOuter && restExt h ⟨eiv, hei⟩ [si] else false) = true at hb
      split_ifs at hb with heilt
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      rcases hb with ⟨⟨⟨hne1, hri⟩, hsO⟩, hre1⟩
      let ei : Fin (n - 1) := ⟨eiv, heilt⟩
      have hm : (eiv, si) ∈ (h.events e).parents := by
        rw [hev]
        rcases (by fin_cases side <;> [exact Or.inl rfl; exact Or.inr rfl] :
          side = 0 ∨ side = 1) with rfl | rfl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem p0 List.mem_cons_self
      have hpair : (if side = 0 then p0 else p1) = (ei.val, si) := by ext <;> rfl
      rcases slot_eq_o0_or_o1_of_isOuter hsO with hsi | hsi
      · rw [hsi] at hre1
        obtain ⟨hmid, hiO⟩ := (restExt_retic_o0_iff hri).mp hre1
        refine ⟨ei, hri, .o0, ht_b, hne1, ?_, Or.inl rfl, hiO, hmid, h.event_parent_lt e hm⟩
        simpa only [hsi] using hpair
      · rw [hsi] at hre1
        obtain ⟨hmid, hiO⟩ := (restExt_retic_o1_iff hri).mp hre1
        refine ⟨ei, hri, .o1, ht_b, hne1, ?_, Or.inr rfl, hiO, hmid, h.event_parent_lt e hm⟩
        simpa only [hsi] using hpair
    · rw [Bool.eq_false_iff.mpr ht_b] at hb; simp at hb
  obtain ⟨e1, hr1, s1, ht, hne01, hp0, hs1, hiO1, hiM1, hlt1⟩ := extractSide 0 ho.1
  obtain ⟨e2, hr2, s2, _, _, hp1, hs2, hiO2, hiM2, hlt2⟩ := extractSide 1 ho.2
  simp only [↓reduceIte] at hp0
  simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at hp1
  have hne12 : e1 ≠ e2 := fun hc ↦ hne01 (by
    rw [congrArg Prod.fst hp0, congrArg Prod.fst hp1, hc])
  exact ⟨e1, e2, hr1, hr2, s1, s2, ht, hne12, hp0, hp1, hs1, hs2, hiO1, hiM1, hiO2, hiM2,
    hlt1, hlt2⟩

private lemma overlapC1_adj_spec {x y : overlapC1Pattern.Vertex}
    (h : overlapC1Pattern.digraph.Adj x y) :
    (x = .inl (.inl (.inl (.inr .left))) ∧
      (y = .inl (.inl (.inl (.inr .mid))) ∨ y = .inl (.inr .left))) ∨
    (x = .inl (.inl (.inl (.inr .right))) ∧
      (y = .inl (.inl (.inl (.inr .mid))) ∨ y = .inr 1)) ∨
    (x = .inl (.inl (.inl (.inr .mid))) ∧ y = .inr 2) ∨
    (x = .inl (.inl (.inr (.inr .left))) ∧
      (y = .inl (.inl (.inr (.inr .mid))) ∨ y = .inl (.inr .right))) ∨
    (x = .inl (.inl (.inr (.inr .right))) ∧
      (y = .inl (.inl (.inr (.inr .mid))) ∨ y = .inr 4)) ∨
    (x = .inl (.inl (.inr (.inr .mid))) ∧ y = .inr 5) ∨
    (x = .inl (.inr .left) ∧ (y = .inl (.inr .mid) ∨ y = .inr 0)) ∨
    (x = .inl (.inr .right) ∧ (y = .inl (.inr .mid) ∨ y = .inr 3)) ∨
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

private lemma reticTriple_ne_of_rank_ne_oc1 {n : ℕ} {h : ForwardHistory n} {a b : Fin (n - 1)}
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

private lemma overlapC1_vset_mem_eq {n : ℕ} (h : ForwardHistory n) {e : Fin (n - 1)}
    {p0 p1 : Lineage} (ho : isOverlapC1 h e = true) (hev : h.events e = .retic p0 p1) :
    let sp := overlapC1_spec_of_eq ho hev
    let e1 := sp.choose
    let e2 := sp.choose_spec.choose
    let s1 := sp.choose_spec.choose_spec.choose_spec.choose_spec.choose
    let s2 := sp.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
    let hsp := sp.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    let ht := (isTrident_eq_true_iff h e).mp hsp.1
    h.toPhylogeneticNetwork.IsFringeOccurrence overlapC1Pattern
      {⟨.reticLeft e1, sp.choose_spec.choose_spec.choose⟩,
       ⟨.reticRight e1, sp.choose_spec.choose_spec.choose⟩,
       ⟨.reticMid e1, sp.choose_spec.choose_spec.choose⟩,
       ⟨.reticLeft e2, sp.choose_spec.choose_spec.choose_spec.choose⟩,
       ⟨.reticRight e2, sp.choose_spec.choose_spec.choose_spec.choose⟩,
       ⟨.reticMid e2, sp.choose_spec.choose_spec.choose_spec.choose⟩,
       ⟨.reticLeft e, ht.1⟩, ⟨.reticRight e, ht.1⟩, ⟨.reticMid e, ht.1⟩,
       ⟨.leaf (extIndexOf h (e1.val, if s1 = .o0 then .o1 else .o0)
         hsp.2.2.2.2.2.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e1.val, .mid) hsp.2.2.2.2.2.2.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e2.val, if s2 = .o0 then .o1 else .o0)
         hsp.2.2.2.2.2.2.2.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e2.val, .mid) hsp.2.2.2.2.2.2.2.2.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .o0) ht.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .mid) ht.2.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .o1) ht.2.2.2), rfl⟩} := by
  intro sp e1 e2 s1 s2 hsp ht
  have hr1 := sp.choose_spec.choose_spec.choose
  have hr2 := sp.choose_spec.choose_spec.choose_spec.choose
  let bS1 : Bool := decide (s1 = .o0)
  let bS2 : Bool := decide (s2 = .o0)
  let sO1 : LineageSlot := if s1 = .o0 then .o1 else .o0
  let sO2 : LineageSlot := if s2 = .o0 then .o1 else .o0
  let uL1 : ForwardVertex h :=
    if bS1 then ⟨.reticLeft e1, hr1⟩ else ⟨.reticRight e1, hr1⟩
  let uR1 : ForwardVertex h :=
    if bS1 then ⟨.reticRight e1, hr1⟩ else ⟨.reticLeft e1, hr1⟩
  let uM1 : ForwardVertex h := ⟨.reticMid e1, hr1⟩
  let uL2 : ForwardVertex h :=
    if bS2 then ⟨.reticLeft e2, hr2⟩ else ⟨.reticRight e2, hr2⟩
  let uR2 : ForwardVertex h :=
    if bS2 then ⟨.reticRight e2, hr2⟩ else ⟨.reticLeft e2, hr2⟩
  let uM2 : ForwardVertex h := ⟨.reticMid e2, hr2⟩
  let uL : ForwardVertex h := ⟨.reticLeft e, ht.1⟩
  let uR : ForwardVertex h := ⟨.reticRight e, ht.1⟩
  let uM : ForwardVertex h := ⟨.reticMid e, ht.1⟩
  let l0 : ForwardVertex h := ⟨.leaf (extIndexOf h (e.val, .o0) ht.2.1), rfl⟩
  let l1 : ForwardVertex h := ⟨.leaf (extIndexOf h (e.val, .o1) ht.2.2.2), rfl⟩
  let lm : ForwardVertex h := ⟨.leaf (extIndexOf h (e.val, .mid) ht.2.2.1), rfl⟩
  let lO1 : ForwardVertex h := ⟨.leaf (extIndexOf h (e1.val, sO1) hsp.2.2.2.2.2.2.1), rfl⟩
  let lM1 : ForwardVertex h :=
    ⟨.leaf (extIndexOf h (e1.val, .mid) hsp.2.2.2.2.2.2.2.1), rfl⟩
  let lO2 : ForwardVertex h :=
    ⟨.leaf (extIndexOf h (e2.val, sO2) hsp.2.2.2.2.2.2.2.2.1), rfl⟩
  let lM2 : ForwardVertex h :=
    ⟨.leaf (extIndexOf h (e2.val, .mid) hsp.2.2.2.2.2.2.2.2.2.1), rfl⟩
  let φ : overlapC1Pattern.Vertex → ForwardVertex h
    | .inl (.inl (.inl (.inl _))) => uL1
    | .inl (.inl (.inl (.inr .left))) => uL1
    | .inl (.inl (.inl (.inr .right))) => uR1
    | .inl (.inl (.inl (.inr .mid))) => uM1
    | .inl (.inl (.inr (.inl _))) => uL2
    | .inl (.inl (.inr (.inr .left))) => uL2
    | .inl (.inl (.inr (.inr .right))) => uR2
    | .inl (.inl (.inr (.inr .mid))) => uM2
    | .inl (.inr .left) => uL | .inl (.inr .right) => uR | .inl (.inr .mid) => uM
    | .inr 0 => l0 | .inr 1 => lO1 | .inr 2 => lM1
    | .inr 3 => l1 | .inr 4 => lO2 | .inr 5 => lM2 | .inr 6 => lm
  let lin : Fin 7 → Lineage
    | 0 => (e.val, .o0) | 1 => (e1.val, sO1) | 2 => (e1.val, .mid)
    | 3 => (e.val, .o1) | 4 => (e2.val, sO2) | 5 => (e2.val, .mid)
    | 6 => (e.val, .mid)
  have h12 : e1 ≠ e2 := hsp.2.1
  have h12_val : e1.val ≠ e2.val := fun hc ↦ h12 (Fin.ext hc)
  have h1e_val : e1.val ≠ e.val := Nat.ne_of_lt hsp.2.2.2.2.2.2.2.2.2.2.1
  have h2e_val : e2.val ≠ e.val := Nat.ne_of_lt hsp.2.2.2.2.2.2.2.2.2.2.2
  have h1e : e1 ≠ e := fun hc ↦ h1e_val (congrArg Fin.val hc)
  have h2e : e2 ≠ e := fun hc ↦ h2e_val (congrArg Fin.val hc)
  have hsO1_ne : sO1 ≠ .mid := by
    cases hb1 : bS1
    · have hs1' : s1 ≠ .o0 := by simpa [bS1] using hb1
      simp only [sO1, ite_eq_right hs1']; decide
    · have hs1' : s1 = .o0 := by simpa [bS1] using hb1
      simp only [sO1, ite_eq_left hs1']; decide
  have hsO2_ne : sO2 ≠ .mid := by
    cases hb2 : bS2
    · have hs2' : s2 ≠ .o0 := by simpa [bS2] using hb2
      simp only [sO2, ite_eq_right hs2']; decide
    · have hs2' : s2 = .o0 := by simpa [bS2] using hb2
      simp only [sO2, ite_eq_left hs2']; decide
  have hlinInj : Function.Injective lin := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> dsimp only [lin] at hab <;>
      first
      | rfl
      | (injection hab with hfst hsnd
         first | exact absurd hfst h12_val | exact absurd hfst.symm h12_val |
           exact absurd hfst h1e_val | exact absurd hfst.symm h1e_val |
           exact absurd hfst h2e_val | exact absurd hfst.symm h2e_val |
           exact absurd hsnd hsO1_ne | exact absurd hsnd.symm hsO1_ne |
           exact absurd hsnd hsO2_ne | exact absurd hsnd.symm hsO2_ne |
           exact absurd hsnd (by decide))
  have hmem1 : ∀ t1 : ReticTriple,
      (φ (.inl (.inl (.inl (.inr t1))))).1 = .reticLeft e1 ∨
      (φ (.inl (.inl (.inl (.inr t1))))).1 = .reticRight e1 ∨
      (φ (.inl (.inl (.inl (.inr t1))))).1 = .reticMid e1 := fun t1 ↦ by
    dsimp only [φ, uL1, uR1, uM1]; cases t1 <;> split_ifs <;> simp
  have hmem2 : ∀ t2 : ReticTriple,
      (φ (.inl (.inl (.inr (.inr t2))))).1 = .reticLeft e2 ∨
      (φ (.inl (.inl (.inr (.inr t2))))).1 = .reticRight e2 ∨
      (φ (.inl (.inl (.inr (.inr t2))))).1 = .reticMid e2 := fun t2 ↦ by
    dsimp only [φ, uL2, uR2, uM2]; cases t2 <;> split_ifs <;> simp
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
          cases t1 <;> cases t2 <;> first
          | rfl
          | (cases hb1 : bS1 <;>
              simp only [hb1, ↓reduceIte, Bool.false_eq_true] at hEq <;> cases hEq)
        · exact nomatch w
        · exact absurd hEq (reticTriple_ne_of_rank_ne_oc1 h12 _ _ (hmem1 t1) (hmem2 t2))
        · exact absurd hEq (reticTriple_ne_of_rank_ne_oc1 h1e _ _ (hmem1 t1) (hmem0 t2))
      · exact nomatch u
      · rcases y with ((w | t2) | (w | t2)) | t2
        · exact nomatch w
        · exact absurd hEq.symm (reticTriple_ne_of_rank_ne_oc1 h12 _ _ (hmem1 t2) (hmem2 t1))
        · exact nomatch w
        · dsimp only [φ, uL2, uR2, uM2] at hEq
          cases t1 <;> cases t2 <;> first
          | rfl
          | (cases hb2 : bS2 <;>
              simp only [hb2, ↓reduceIte, Bool.false_eq_true] at hEq <;> cases hEq)
        · exact absurd hEq (reticTriple_ne_of_rank_ne_oc1 h2e _ _ (hmem2 t1) (hmem0 t2))
      · rcases y with ((w | t2) | (w | t2)) | t2
        · exact nomatch w
        · exact absurd hEq.symm (reticTriple_ne_of_rank_ne_oc1 h1e _ _ (hmem1 t2) (hmem0 t1))
        · exact nomatch w
        · exact absurd hEq.symm (reticTriple_ne_of_rank_ne_oc1 h2e _ _ (hmem2 t2) (hmem0 t1))
        · dsimp only [φ, uL, uR, uM] at hEq
          cases t1 <;> cases t2 <;> first | rfl | cases hEq
    · intro x j
      rcases x with ((u | t) | (u | t)) | t
      · exact nomatch u
      · cases t <;> cases hb1 : bS1 <;> simp [φ, uL1, uR1, uM1, hb1]
      · exact nomatch u
      · cases t <;> cases hb2 : bS2 <;> simp [φ, uL2, uR2, uM2, hb2]
      · cases t <;> simp [φ, uL, uR, uM]
    · intro i; fin_cases i
      · exact ⟨ht.2.1, rfl⟩
      · exact ⟨hsp.2.2.2.2.2.2.1, rfl⟩
      · exact ⟨hsp.2.2.2.2.2.2.2.1, rfl⟩
      · exact ⟨ht.2.2.2, rfl⟩
      · exact ⟨hsp.2.2.2.2.2.2.2.2.1, rfl⟩
      · exact ⟨hsp.2.2.2.2.2.2.2.2.2.1, rfl⟩
      · exact ⟨ht.2.2.1, rfl⟩
  · ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨x, rfl⟩
      rcases x with (((u | t) | (u | t)) | t) | i
      · exact nomatch u
      · cases t <;> cases hb1 : bS1 <;> simp [φ, uL1, uR1, uM1, hb1]
      · exact nomatch u
      · cases t <;> cases hb2 : bS2 <;> simp [φ, uL2, uR2, uM2, hb2]
      · cases t <;> simp [φ, uL, uR, uM]
      · fin_cases i <;> simp [φ, l0, lO1, lM1, l1, lO2, lM2, lm, sO1, sO2]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl)
      · cases hb1 : bS1
        · exact ⟨.inl (.inl (.inl (.inr .right))), by simp [φ, uR1, hb1]⟩
        · exact ⟨.inl (.inl (.inl (.inr .left))), by simp [φ, uL1, hb1]⟩
      · cases hb1 : bS1
        · exact ⟨.inl (.inl (.inl (.inr .left))), by simp [φ, uL1, hb1]⟩
        · exact ⟨.inl (.inl (.inl (.inr .right))), by simp [φ, uR1, hb1]⟩
      · exact ⟨.inl (.inl (.inl (.inr .mid))), rfl⟩
      · cases hb2 : bS2
        · exact ⟨.inl (.inl (.inr (.inr .right))), by simp [φ, uR2, hb2]⟩
        · exact ⟨.inl (.inl (.inr (.inr .left))), by simp [φ, uL2, hb2]⟩
      · cases hb2 : bS2
        · exact ⟨.inl (.inl (.inr (.inr .left))), by simp [φ, uL2, hb2]⟩
        · exact ⟨.inl (.inl (.inr (.inr .right))), by simp [φ, uR2, hb2]⟩
      · exact ⟨.inl (.inl (.inr (.inr .mid))), rfl⟩
      · exact ⟨.inl (.inr .left), rfl⟩
      · exact ⟨.inl (.inr .right), rfl⟩
      · exact ⟨.inl (.inr .mid), rfl⟩
      · exact ⟨.inr 1, rfl⟩
      · exact ⟨.inr 2, rfl⟩
      · exact ⟨.inr 4, rfl⟩
      · exact ⟨.inr 5, rfl⟩
      · exact ⟨.inr 0, rfl⟩
      · exact ⟨.inr 6, rfl⟩
      · exact ⟨.inr 3, rfl⟩
  · intro x; rcases x with ((u | t) | (u | t)) | t
    · exact nomatch u
    · cases t
      · change if false then _ else _; simp only [Bool.false_eq_true, ↓reduceIte]
        cases hb1 : bS1 <;> simp only [φ, uL1, hb1, ↓reduceIte, Bool.false_eq_true]
        · exact (isTreeNode_toPhylogeneticNetwork_iff h _).mpr (Or.inr (Or.inr ⟨e1, rfl⟩))
        · exact (isTreeNode_toPhylogeneticNetwork_iff h _).mpr (Or.inr (Or.inl ⟨e1, rfl⟩))
      · change if false then _ else _; simp only [Bool.false_eq_true, ↓reduceIte]
        cases hb1 : bS1 <;> simp only [φ, uR1, hb1, ↓reduceIte, Bool.false_eq_true]
        · exact (isTreeNode_toPhylogeneticNetwork_iff h _).mpr (Or.inr (Or.inl ⟨e1, rfl⟩))
        · exact (isTreeNode_toPhylogeneticNetwork_iff h _).mpr (Or.inr (Or.inr ⟨e1, rfl⟩))
      · change if true then _ else _; simp only [↓reduceIte]
        exact (isReticNode_toPhylogeneticNetwork_iff h uM1).mpr ⟨e1, rfl⟩
    · exact nomatch u
    · cases t
      · change if false then _ else _; simp only [Bool.false_eq_true, ↓reduceIte]
        cases hb2 : bS2 <;> simp only [φ, uL2, hb2, ↓reduceIte, Bool.false_eq_true]
        · exact (isTreeNode_toPhylogeneticNetwork_iff h _).mpr (Or.inr (Or.inr ⟨e2, rfl⟩))
        · exact (isTreeNode_toPhylogeneticNetwork_iff h _).mpr (Or.inr (Or.inl ⟨e2, rfl⟩))
      · change if false then _ else _; simp only [Bool.false_eq_true, ↓reduceIte]
        cases hb2 : bS2 <;> simp only [φ, uR2, hb2, ↓reduceIte, Bool.false_eq_true]
        · exact (isTreeNode_toPhylogeneticNetwork_iff h _).mpr (Or.inr (Or.inl ⟨e2, rfl⟩))
        · exact (isTreeNode_toPhylogeneticNetwork_iff h _).mpr (Or.inr (Or.inr ⟨e2, rfl⟩))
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
    · exact (isLeaf_toPhylogeneticNetwork_iff' h l0).mpr ⟨_, rfl⟩
    · exact (isLeaf_toPhylogeneticNetwork_iff' h lO1).mpr ⟨_, rfl⟩
    · exact (isLeaf_toPhylogeneticNetwork_iff' h lM1).mpr ⟨_, rfl⟩
    · exact (isLeaf_toPhylogeneticNetwork_iff' h l1).mpr ⟨_, rfl⟩
    · exact (isLeaf_toPhylogeneticNetwork_iff' h lO2).mpr ⟨_, rfl⟩
    · exact (isLeaf_toPhylogeneticNetwork_iff' h lM2).mpr ⟨_, rfl⟩
    · exact (isLeaf_toPhylogeneticNetwork_iff' h lm).mpr ⟨_, rfl⟩
  · intro x y hxy
    rcases overlapC1_adj_spec hxy with
      ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
    · cases hb1 : bS1 <;> simp only [φ, uL1, uM1, hb1, ↓reduceIte, Bool.false_eq_true]
      · exact adj_reticRight_reticMid h hr1
      · exact adj_reticLeft_reticMid h hr1
    · have hp := hsp.2.2.1
      rcases hsp.2.2.2.2.1 with hs1 | hs1
      · have hs1' : s1 = .o0 := hs1
        have hbT : bS1 = true := by simp [bS1, hs1']
        have hp' : p0 = (e1.val, .o0) := hp.trans (Prod.ext rfl hs1')
        simp only [φ, uL1, uL, hbT, ↓reduceIte]
        exact adj_reticLeft_of_consumes h hr1
          ⟨p1, hev.trans (congrArg (fun z ↦ EventRecord.retic z p1) hp')⟩
      · have hs1' : s1 = .o1 := hs1
        have hbF : bS1 = false := by simp [bS1, hs1']
        have hp' : p0 = (e1.val, .o1) := hp.trans (Prod.ext rfl hs1')
        simp only [φ, uL1, uL, hbF, Bool.false_eq_true, ↓reduceIte]
        exact adj_reticRight_of_consumes h hr1
          ⟨p1, hev.trans (congrArg (fun z ↦ EventRecord.retic z p1) hp')⟩
    · cases hb1 : bS1 <;> simp only [φ, uR1, uM1, hb1, ↓reduceIte, Bool.false_eq_true]
      · exact adj_reticLeft_reticMid h hr1
      · exact adj_reticRight_reticMid h hr1
    · have hl : h.consumes (e1.val, sO1) (φ (.inr 1)) :=
        extLineages_extIndexOf h (e1.val, sO1) hsp.2.2.2.2.2.2.1
      rcases hsp.2.2.2.2.1 with hs1 | hs1
      · have hs1' : s1 = .o0 := hs1
        have hbT : bS1 = true := by simp [bS1, hs1']
        have hsO : (e1.val, sO1) = (e1.val, .o1) :=
          Prod.ext rfl (by dsimp only [sO1]; rw [ite_eq_left hs1'])
        simp only [φ, uR1, hbT, ↓reduceIte]
        exact adj_reticRight_of_consumes h hr1 (hsO ▸ hl)
      · have hs1' : s1 = .o1 := hs1
        have hbF : bS1 = false := by simp [bS1, hs1']
        have hsO : (e1.val, sO1) = (e1.val, .o0) :=
          Prod.ext rfl (by dsimp only [sO1]; rw [ite_eq_right (show s1 ≠ .o0 from fun hc ↦ by
            cases (hs1'.symm.trans hc))])
        simp only [φ, uR1, hbF, Bool.false_eq_true, ↓reduceIte]
        exact adj_reticLeft_of_consumes h hr1 (hsO ▸ hl)
    · exact adj_reticMid_of_consumes h hr1
        (extLineages_extIndexOf h (e1.val, .mid) hsp.2.2.2.2.2.2.2.1)
    · cases hb2 : bS2 <;> simp only [φ, uL2, uM2, hb2, ↓reduceIte, Bool.false_eq_true]
      · exact adj_reticRight_reticMid h hr2
      · exact adj_reticLeft_reticMid h hr2
    · have hp := hsp.2.2.2.1
      rcases hsp.2.2.2.2.2.1 with hs2 | hs2
      · have hs2' : s2 = .o0 := hs2
        have hbT : bS2 = true := by simp [bS2, hs2']
        have hp' : p1 = (e2.val, .o0) := hp.trans (Prod.ext rfl hs2')
        simp only [φ, uL2, uR, hbT, ↓reduceIte]
        exact adj_reticLeft_of_consumes h hr2 ⟨p0, hev.trans (congrArg (EventRecord.retic p0) hp')⟩
      · have hs2' : s2 = .o1 := hs2
        have hbF : bS2 = false := by simp [bS2, hs2']
        have hp' : p1 = (e2.val, .o1) := hp.trans (Prod.ext rfl hs2')
        simp only [φ, uL2, uR, hbF, Bool.false_eq_true, ↓reduceIte]
        exact adj_reticRight_of_consumes h hr2 ⟨p0, hev.trans (congrArg (EventRecord.retic p0) hp')⟩
    · cases hb2 : bS2 <;> simp only [φ, uR2, uM2, hb2, ↓reduceIte, Bool.false_eq_true]
      · exact adj_reticLeft_reticMid h hr2
      · exact adj_reticRight_reticMid h hr2
    · have hl : h.consumes (e2.val, sO2) (φ (.inr 4)) :=
        extLineages_extIndexOf h (e2.val, sO2) hsp.2.2.2.2.2.2.2.2.1
      rcases hsp.2.2.2.2.2.1 with hs2 | hs2
      · have hs2' : s2 = .o0 := hs2
        have hbT : bS2 = true := by simp [bS2, hs2']
        have hsO : (e2.val, sO2) = (e2.val, .o1) :=
          Prod.ext rfl (by dsimp only [sO2]; rw [ite_eq_left hs2'])
        simp only [φ, uR2, hbT, ↓reduceIte]
        exact adj_reticRight_of_consumes h hr2 (hsO ▸ hl)
      · have hs2' : s2 = .o1 := hs2
        have hbF : bS2 = false := by simp [bS2, hs2']
        have hsO : (e2.val, sO2) = (e2.val, .o0) :=
          Prod.ext rfl (by dsimp only [sO2]; rw [ite_eq_right (show s2 ≠ .o0 from fun hc ↦ by
            cases (hs2'.symm.trans hc))])
        simp only [φ, uR2, hbF, Bool.false_eq_true, ↓reduceIte]
        exact adj_reticLeft_of_consumes h hr2 (hsO ▸ hl)
    · exact adj_reticMid_of_consumes h hr2
        (extLineages_extIndexOf h (e2.val, .mid) hsp.2.2.2.2.2.2.2.2.2.1)
    · exact adj_reticLeft_reticMid h ht.1
    · exact adj_reticLeft_of_consumes h ht.1 (extLineages_extIndexOf h (e.val, .o0) ht.2.1)
    · exact adj_reticRight_reticMid h ht.1
    · exact adj_reticRight_of_consumes h ht.1 (extLineages_extIndexOf h (e.val, .o1) ht.2.2.2)
    · exact adj_reticMid_of_consumes h ht.1 (extLineages_extIndexOf h (e.val, .mid) ht.2.2.1)

private noncomputable def oc1VSet {n : ℕ} (h : ForwardHistory n) (e : Fin (n - 1))
    (ho : isOverlapC1 h e = true) : Finset (ForwardVertex h) :=
  let w := overlapC1_exists_witness ho
  let sp := overlapC1_spec_of_eq ho w.choose_spec.choose_spec
  let e1 := sp.choose
  let e2 := sp.choose_spec.choose
  let s1 := sp.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let s2 := sp.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let hsp := sp.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  let ht := (isTrident_eq_true_iff h e).mp hsp.1
  {⟨.reticLeft e1, sp.choose_spec.choose_spec.choose⟩,
   ⟨.reticRight e1, sp.choose_spec.choose_spec.choose⟩,
   ⟨.reticMid e1, sp.choose_spec.choose_spec.choose⟩,
   ⟨.reticLeft e2, sp.choose_spec.choose_spec.choose_spec.choose⟩,
   ⟨.reticRight e2, sp.choose_spec.choose_spec.choose_spec.choose⟩,
   ⟨.reticMid e2, sp.choose_spec.choose_spec.choose_spec.choose⟩,
   ⟨.reticLeft e, ht.1⟩, ⟨.reticRight e, ht.1⟩, ⟨.reticMid e, ht.1⟩,
   ⟨.leaf (extIndexOf h (e1.val, if s1 = .o0 then .o1 else .o0)
     hsp.2.2.2.2.2.2.1), rfl⟩,
   ⟨.leaf (extIndexOf h (e1.val, .mid) hsp.2.2.2.2.2.2.2.1), rfl⟩,
   ⟨.leaf (extIndexOf h (e2.val, if s2 = .o0 then .o1 else .o0)
     hsp.2.2.2.2.2.2.2.2.1), rfl⟩,
   ⟨.leaf (extIndexOf h (e2.val, .mid) hsp.2.2.2.2.2.2.2.2.2.1), rfl⟩,
   ⟨.leaf (extIndexOf h (e.val, .o0) ht.2.1), rfl⟩,
   ⟨.leaf (extIndexOf h (e.val, .mid) ht.2.2.1), rfl⟩,
   ⟨.leaf (extIndexOf h (e.val, .o1) ht.2.2.2), rfl⟩}

private lemma oc1VSet_eq_of_events {n : ℕ} (h : ForwardHistory n) {e e1 e2 : Fin (n - 1)}
    {s1 s2 : LineageSlot} (ho : isOverlapC1 h e = true)
    (hev : h.events e = .retic (e1.val, s1) (e2.val, s2))
    (hr1 : h.isValidVertex (.reticMid e1) = true)
    (hr2 : h.isValidVertex (.reticMid e2) = true)
    (ht : isTrident h e = true)
    (hiO1 : isExt h (e1.val, if s1 = .o0 then .o1 else .o0) = true)
    (hiM1 : isExt h (e1.val, .mid) = true)
    (hiO2 : isExt h (e2.val, if s2 = .o0 then .o1 else .o0) = true)
    (hiM2 : isExt h (e2.val, .mid) = true) :
    oc1VSet h e ho =
      {⟨.reticLeft e1, hr1⟩, ⟨.reticRight e1, hr1⟩, ⟨.reticMid e1, hr1⟩,
       ⟨.reticLeft e2, hr2⟩, ⟨.reticRight e2, hr2⟩, ⟨.reticMid e2, hr2⟩,
       ⟨.reticLeft e, ((isTrident_eq_true_iff h e).mp ht).1⟩,
       ⟨.reticRight e, ((isTrident_eq_true_iff h e).mp ht).1⟩,
       ⟨.reticMid e, ((isTrident_eq_true_iff h e).mp ht).1⟩,
       ⟨.leaf (extIndexOf h (e1.val, if s1 = .o0 then .o1 else .o0) hiO1), rfl⟩,
       ⟨.leaf (extIndexOf h (e1.val, .mid) hiM1), rfl⟩,
       ⟨.leaf (extIndexOf h (e2.val, if s2 = .o0 then .o1 else .o0) hiO2), rfl⟩,
       ⟨.leaf (extIndexOf h (e2.val, .mid) hiM2), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .o0) ((isTrident_eq_true_iff h e).mp ht).2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .mid) ((isTrident_eq_true_iff h e).mp ht).2.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .o1) ((isTrident_eq_true_iff h e).mp ht).2.2.2), rfl⟩} := by
  dsimp only [oc1VSet]
  let w := overlapC1_exists_witness ho
  let sp := overlapC1_spec_of_eq ho w.choose_spec.choose_spec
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
      ∀ {hr1' : h.isValidVertex (.reticMid e1') = true}
        {hr2' : h.isValidVertex (.reticMid e2') = true} {ht' : isTrident h e = true}
        {hiO1' : isExt h (e1'.val, if s1' = .o0 then .o1 else .o0) = true}
        {hiM1' : isExt h (e1'.val, .mid) = true}
        {hiO2' : isExt h (e2'.val, if s2' = .o0 then .o1 else .o0) = true}
        {hiM2' : isExt h (e2'.val, .mid) = true},
        ({⟨.reticLeft e1', hr1'⟩, ⟨.reticRight e1', hr1'⟩, ⟨.reticMid e1', hr1'⟩,
          ⟨.reticLeft e2', hr2'⟩, ⟨.reticRight e2', hr2'⟩, ⟨.reticMid e2', hr2'⟩,
          ⟨.reticLeft e, ((isTrident_eq_true_iff h e).mp ht').1⟩,
          ⟨.reticRight e, ((isTrident_eq_true_iff h e).mp ht').1⟩,
          ⟨.reticMid e, ((isTrident_eq_true_iff h e).mp ht').1⟩,
          ⟨.leaf (extIndexOf h (e1'.val, if s1' = .o0 then .o1 else .o0) hiO1'), rfl⟩,
          ⟨.leaf (extIndexOf h (e1'.val, .mid) hiM1'), rfl⟩,
          ⟨.leaf (extIndexOf h (e2'.val, if s2' = .o0 then .o1 else .o0) hiO2'), rfl⟩,
          ⟨.leaf (extIndexOf h (e2'.val, .mid) hiM2'), rfl⟩,
          ⟨.leaf (extIndexOf h (e.val, .o0) ((isTrident_eq_true_iff h e).mp ht').2.1), rfl⟩,
          ⟨.leaf (extIndexOf h (e.val, .mid) ((isTrident_eq_true_iff h e).mp ht').2.2.1), rfl⟩,
          ⟨.leaf (extIndexOf h (e.val, .o1) ((isTrident_eq_true_iff h e).mp ht').2.2.2), rfl⟩} :
            Finset (ForwardVertex h)) =
        {⟨.reticLeft e1, hr1⟩, ⟨.reticRight e1, hr1⟩, ⟨.reticMid e1, hr1⟩,
         ⟨.reticLeft e2, hr2⟩, ⟨.reticRight e2, hr2⟩, ⟨.reticMid e2, hr2⟩,
         ⟨.reticLeft e, ((isTrident_eq_true_iff h e).mp ht).1⟩,
         ⟨.reticRight e, ((isTrident_eq_true_iff h e).mp ht).1⟩,
         ⟨.reticMid e, ((isTrident_eq_true_iff h e).mp ht).1⟩,
         ⟨.leaf (extIndexOf h (e1.val, if s1 = .o0 then .o1 else .o0) hiO1), rfl⟩,
         ⟨.leaf (extIndexOf h (e1.val, .mid) hiM1), rfl⟩,
         ⟨.leaf (extIndexOf h (e2.val, if s2 = .o0 then .o1 else .o0) hiO2), rfl⟩,
         ⟨.leaf (extIndexOf h (e2.val, .mid) hiM2), rfl⟩,
         ⟨.leaf (extIndexOf h (e.val, .o0) ((isTrident_eq_true_iff h e).mp ht).2.1), rfl⟩,
         ⟨.leaf (extIndexOf h (e.val, .mid) ((isTrident_eq_true_iff h e).mp ht).2.2.1), rfl⟩,
         ⟨.leaf (extIndexOf h (e.val, .o1) ((isTrident_eq_true_iff h e).mp ht).2.2.2), rfl⟩} := by
    intro e1' e2' s1' s2' he1' he2' hs1' hs2' _ _ _ _ _ _ _
    subst he1' he2' hs1' hs2'; rfl
  exact hEqFun he1eq he2eq hs1eq hs2eq (ht' := hsp.1)

private lemma finset7_oc1_tail {α : Type*} [DecidableEq α]
    {x1 x2 x3 x4 x0 xm x5 y0 y1 y2 y3 y4 y5 y6 : α}
    (h1 : y1 = x1) (h2 : y2 = x2) (h4 : y4 = x3) (h5 : y5 = x4) (h6 : y6 = xm)
    (h03 : (y0 = x0 ∧ y3 = x5) ∨ (y0 = x5 ∧ y3 = x0)) :
    ({x1, x2, x3, x4, x0, xm, x5} : Finset α) = {y0, y1, y2, y3, y4, y5, y6} := by
  subst h1 h2 h4 h5 h6
  ext z
  rcases h03 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto

private lemma finset7_oc1_tail_swap {α : Type*} [DecidableEq α]
    {x1 x2 x3 x4 x0 xm x5 y0 y1 y2 y3 y4 y5 y6 : α}
    (h1 : y1 = x3) (h2 : y2 = x4) (h4 : y4 = x1) (h5 : y5 = x2) (h6 : y6 = xm)
    (h03 : (y0 = x0 ∧ y3 = x5) ∨ (y0 = x5 ∧ y3 = x0)) :
    ({x1, x2, x3, x4, x0, xm, x5} : Finset α) = {y0, y1, y2, y3, y4, y5, y6} := by
  subst h1 h2 h4 h5 h6
  ext z
  rcases h03 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto

private lemma finset9_prefix_swap {α : Type*} [DecidableEq α]
    (a1 a2 a3 b1 b2 b3 : α) (T : Finset α) :
    (insert b1 (insert b2 (insert b3 (insert a1 (insert a2 (insert a3 T))))) : Finset α) =
      insert a1 (insert a2 (insert a3 (insert b1 (insert b2 (insert b3 T))))) := by
  ext z; simp only [Finset.mem_insert]; tauto

private lemma finset16_oc1_eq {α : Type*} [DecidableEq α]
    {a1 a2 a3 b1 b2 b3 c1 c2 c3 x1 x2 x3 x4 x0 xm x5
      a1' a2' b1' b2' c1' c2' y0 y1 y2 y3 y4 y5 y6 : α}
    (ha : (a1 = a1' ∧ a2 = a2') ∨ (a1 = a2' ∧ a2 = a1'))
    (hb : (b1 = b1' ∧ b2 = b2') ∨ (b1 = b2' ∧ b2 = b1'))
    (hc : (c1 = c1' ∧ c2 = c2') ∨ (c1 = c2' ∧ c2 = c1'))
    (h1 : y1 = x1) (h2 : y2 = x2) (h4 : y4 = x3) (h5 : y5 = x4) (h6 : y6 = xm)
    (h03 : (y0 = x0 ∧ y3 = x5) ∨ (y0 = x5 ∧ y3 = x0)) :
    ({a1, a2, a3, b1, b2, b3, c1, c2, c3, x1, x2, x3, x4, x0, xm, x5} : Finset α) =
      {a1', a2', a3, b1', b2', b3, c1', c2', c3, y0, y1, y2, y3, y4, y5, y6} := by
  have htail := finset7_oc1_tail h1 h2 h4 h5 h6 h03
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

private lemma finset16_oc1_swap_eq {α : Type*} [DecidableEq α]
    {a1 a2 a3 b1 b2 b3 c1 c2 c3 x1 x2 x3 x4 x0 xm x5
      a1' a2' b1' b2' c1' c2' y0 y1 y2 y3 y4 y5 y6 : α}
    (ha : (a1 = a1' ∧ a2 = a2') ∨ (a1 = a2' ∧ a2 = a1'))
    (hb : (b1 = b1' ∧ b2 = b2') ∨ (b1 = b2' ∧ b2 = b1'))
    (hc : (c1 = c1' ∧ c2 = c2') ∨ (c1 = c2' ∧ c2 = c1'))
    (h1 : y1 = x3) (h2 : y2 = x4) (h4 : y4 = x1) (h5 : y5 = x2) (h6 : y6 = xm)
    (h03 : (y0 = x0 ∧ y3 = x5) ∨ (y0 = x5 ∧ y3 = x0)) :
    ({b1, b2, b3, a1, a2, a3, c1, c2, c3, x1, x2, x3, x4, x0, xm, x5} : Finset α) =
      {a1', a2', a3, b1', b2', b3, c1', c2', c3, y0, y1, y2, y3, y4, y5, y6} := by
  have htail := finset7_oc1_tail_swap h1 h2 h4 h5 h6 h03
  rw [congrArg (insert b1) (congrArg (insert b2) (congrArg (insert b3)
    (congrArg (insert a1) (congrArg (insert a2) (congrArg (insert a3)
    (congrArg (insert c1) (congrArg (insert c2) (congrArg (insert c3) htail))))))))]
  rw [finset9_prefix_swap a1 a2 a3 b1 b2 b3 _]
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

private lemma patternOverlapC1_surj {n : ℕ} (h : ForwardHistory n) (S : Finset (ForwardVertex h))
    (hS : h.toPhylogeneticNetwork.IsFringeOccurrence overlapC1Pattern S) :
    ∃ (e : Fin (n - 1)) (ho : isOverlapC1 h e = true), oc1VSet h e ho = S := by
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
  have hnrL : ¬ h.toPhylogeneticNetwork.IsReticNode uL := isTreeNode_not_isReticNode h hL
  have hnrR : ¬ h.toPhylogeneticNetwork.IsReticNode uR := isTreeNode_not_isReticNode h hR
  obtain ⟨e, he, hMeq, hLR⟩ := reticMid_parents_of_adj h hM hL hR hneLR
    (hadj _ _ (by decide)) (hadj _ _ (by decide))
  obtain ⟨e1, hr1, hMeq1, hcase1⟩ := upper_retic_outer_of_child_and_leaves h (v := uL) hM1 hL1 hR1
    hneLR1 (hadj _ _ (by decide)) (hadj _ _ (by decide)) (hadj _ _ (by decide))
    (hadj _ _ (by decide)) (hadj _ _ (by decide)) hnrL (hleaf 1) (hleaf 2)
  obtain ⟨e2, hr2, hMeq2, hcase2⟩ := upper_retic_outer_of_child_and_leaves h (v := uR) hM2 hL2 hR2
    hneLR2 (hadj _ _ (by decide)) (hadj _ _ (by decide)) (hadj _ _ (by decide))
    (hadj _ _ (by decide)) (hadj _ _ (by decide)) hnrR (hleaf 4) (hleaf 5)
  change uM = _ at hMeq
  change (uL = _ ∧ uR = _) ∨ (uL = _ ∧ uR = _) at hLR
  change uM1 = _ at hMeq1
  change uM2 = _ at hMeq2
  have hne12 : e1 ≠ e2 := fun hc ↦ by
    subst hc; exact hneM12 (hMeq1.trans hMeq2.symm)
  have h0 : h.toPhylogeneticNetwork.digraph.Adj uL w0 := hadj _ _ (by decide)
  have h3 : h.toPhylogeneticNetwork.digraph.Adj uR w3 := hadj _ _ (by decide)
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
  obtain ⟨s1, hs1o, hiO1, hiM1, hcons1, hre1, hw1, hw2, hL1R1⟩ :
      ∃ (s1 : LineageSlot) (_ : s1.isOuter = true)
        (hiO1 : isExt h (e1.val, if s1 = .o0 then .o1 else .o0) = true)
        (hiM1 : isExt h (e1.val, .mid) = true),
        h.consumes (e1.val, s1) uL ∧ restExt h e1 [s1] = true ∧
        w1 = ⟨.leaf (extIndexOf h (e1.val, if s1 = .o0 then .o1 else .o0) hiO1), rfl⟩ ∧
        w2 = ⟨.leaf (extIndexOf h (e1.val, .mid) hiM1), rfl⟩ ∧
        ((uL1 = ⟨.reticLeft e1, hr1⟩ ∧ uR1 = ⟨.reticRight e1, hr1⟩) ∨
         (uL1 = ⟨.reticRight e1, hr1⟩ ∧ uR1 = ⟨.reticLeft e1, hr1⟩)) := by
    rcases hcase1 with ⟨hiO, hiM, hL1eq, hR1eq, hc, hr, hw1', hw2'⟩ |
        ⟨hiO, hiM, hL1eq, hR1eq, hc, hr, hw1', hw2'⟩
    · exact ⟨.o0, rfl, hiO, hiM, hc, hr, hw1', hw2', Or.inl ⟨hL1eq, hR1eq⟩⟩
    · exact ⟨.o1, rfl, hiO, hiM, hc, hr, hw1', hw2', Or.inr ⟨hL1eq, hR1eq⟩⟩
  obtain ⟨s2, hs2o, hiO2, hiM2, hcons2, hre2, hw4, hw5, hL2R2⟩ :
      ∃ (s2 : LineageSlot) (_ : s2.isOuter = true)
        (hiO2 : isExt h (e2.val, if s2 = .o0 then .o1 else .o0) = true)
        (hiM2 : isExt h (e2.val, .mid) = true),
        h.consumes (e2.val, s2) uR ∧ restExt h e2 [s2] = true ∧
        w4 = ⟨.leaf (extIndexOf h (e2.val, if s2 = .o0 then .o1 else .o0) hiO2), rfl⟩ ∧
        w5 = ⟨.leaf (extIndexOf h (e2.val, .mid) hiM2), rfl⟩ ∧
        ((uL2 = ⟨.reticLeft e2, hr2⟩ ∧ uR2 = ⟨.reticRight e2, hr2⟩) ∨
         (uL2 = ⟨.reticRight e2, hr2⟩ ∧ uR2 = ⟨.reticLeft e2, hr2⟩)) := by
    rcases hcase2 with ⟨hiO, hiM, hL2eq, hR2eq, hc, hr, hw4', hw5'⟩ |
        ⟨hiO, hiM, hL2eq, hR2eq, hc, hr, hw4', hw5'⟩
    · exact ⟨.o0, rfl, hiO, hiM, hc, hr, hw4', hw5', Or.inl ⟨hL2eq, hR2eq⟩⟩
    · exact ⟨.o1, rfl, hiO, hiM, hc, hr, hw4', hw5', Or.inr ⟨hL2eq, hR2eq⟩⟩
  have hLR1' : (⟨.reticLeft e1, hr1⟩ = uL1 ∧ ⟨.reticRight e1, hr1⟩ = uR1) ∨
      (⟨.reticLeft e1, hr1⟩ = uR1 ∧ ⟨.reticRight e1, hr1⟩ = uL1) :=
    hL1R1.elim (fun ⟨a, b⟩ ↦ Or.inl ⟨a.symm, b.symm⟩) (fun ⟨a, b⟩ ↦ Or.inr ⟨b.symm, a.symm⟩)
  have hLR2' : (⟨.reticLeft e2, hr2⟩ = uL2 ∧ ⟨.reticRight e2, hr2⟩ = uR2) ∨
      (⟨.reticLeft e2, hr2⟩ = uR2 ∧ ⟨.reticRight e2, hr2⟩ = uL2) :=
    hL2R2.elim (fun ⟨a, b⟩ ↦ Or.inl ⟨a.symm, b.symm⟩) (fun ⟨a, b⟩ ↦ Or.inr ⟨b.symm, a.symm⟩)
  rcases hLR with ⟨hLeq, hReq⟩ | ⟨hLeq, hReq⟩
  · rw [hLeq] at h0 hcons1; rw [hMeq] at hm; rw [hReq] at h3 hcons2
    obtain ⟨ht, hw0, hwm, hw3⟩ :=
      isTrident_of_reticMid_three_leaves h he h0 hm h3 (hleaf 0) (hleaf 6) (hleaf 3)
    have hev_e := events_retic_of_consumes_left_right hcons1 hcons2
    have ho : isOverlapC1 h e = true := by
      rw [isOverlapC1_def, isPatternC1On_def, isPatternC1On_def, ht, hev_e]
      simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, e1.isLt, e2.isLt, ↓reduceDIte,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨fun hc ↦ hne12 (Fin.ext hc), hr1⟩, hs1o⟩, hre1⟩,
        ⟨⟨⟨fun hc ↦ hne12 (Fin.ext hc), hr2⟩, hs2o⟩, hre2⟩⟩
    refine ⟨e, ho, ?_⟩
    rw [oc1VSet_eq_of_events h ho hev_e hr1 hr2 ht hiO1 hiM1 hiO2 hiM2,
      ← himg, himg_eq, hMeq1, hMeq2, hMeq]
    exact finset16_oc1_eq hLR1' hLR2' (Or.inl ⟨hLeq.symm, hReq.symm⟩)
      hw1 hw2 hw4 hw5 hwm (Or.inl ⟨hw0, hw3⟩)
  · rw [hReq] at h3 hcons2; rw [hMeq] at hm; rw [hLeq] at h0 hcons1
    obtain ⟨ht, hw3, hwm, hw0⟩ :=
      isTrident_of_reticMid_three_leaves h he h3 hm h0 (hleaf 3) (hleaf 6) (hleaf 0)
    have hev_e := events_retic_of_consumes_left_right hcons2 hcons1
    have ho : isOverlapC1 h e = true := by
      rw [isOverlapC1_def, isPatternC1On_def, isPatternC1On_def, ht, hev_e]
      simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, e1.isLt, e2.isLt, ↓reduceDIte,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨fun hc ↦ hne12 (Fin.ext hc.symm), hr2⟩, hs2o⟩, hre2⟩,
        ⟨⟨⟨fun hc ↦ hne12 (Fin.ext hc.symm), hr1⟩, hs1o⟩, hre1⟩⟩
    refine ⟨e, ho, ?_⟩
    rw [oc1VSet_eq_of_events h ho hev_e hr2 hr1 ht hiO2 hiM2 hiO1 hiM1,
      ← himg, himg_eq, hMeq1, hMeq2, hMeq]
    exact finset16_oc1_swap_eq hLR1' hLR2' (Or.inr ⟨hReq.symm, hLeq.symm⟩)
      hw1 hw2 hw4 hw5 hwm (Or.inr ⟨hw0, hw3⟩)

/-- Graph-theoretic occurrence count of `overlapC1Pattern` in `h.toPhylogeneticNetwork` equals
`countOverlapC1 h`. -/
theorem fringeOccurrenceCount_overlapC1Pattern {n : ℕ} (h : ForwardHistory n) :
    h.toPhylogeneticNetwork.fringeOccurrenceCount overlapC1Pattern = countOverlapC1 h := by
  rw [PhylogeneticNetwork.fringeOccurrenceCount_def, countOverlapC1_def]
  let S_e := Finset.univ.filter fun e : Fin (n - 1) ↦ isOverlapC1 h e = true
  have hcard : (∑ e : Fin (n - 1), if isOverlapC1 h e then 1 else 0) = S_e.card := by simp [S_e]
  rw [hcard]; symm
  refine Finset.card_bij (fun e he ↦ oc1VSet h e (Finset.mem_filter.mp he).2) ?_ ?_ ?_
  · intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    let ho := (Finset.mem_filter.mp he).2
    exact overlapC1_vset_mem_eq h ho (overlapC1_exists_witness ho).choose_spec.choose_spec
  · intro e1 he1 e2 he2 hEq
    have ho1 := (Finset.mem_filter.mp he1).2
    have ho2 := (Finset.mem_filter.mp he2).2
    let w1 := overlapC1_exists_witness ho1
    let sp1 := overlapC1_spec_of_eq ho1 w1.choose_spec.choose_spec
    let w2 := overlapC1_exists_witness ho2
    let sp2 := overlapC1_spec_of_eq ho2 w2.choose_spec.choose_spec
    have hsp1 := sp1.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    have hsp2 := sp2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    have hmem1 : ⟨.reticMid e1, ((isTrident_eq_true_iff h e1).mp hsp1.1).1⟩ ∈
        oc1VSet h e2 ho2 := by
      rw [← hEq]; simp [oc1VSet]
    simp only [oc1VSet, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
      RawVertex.reticMid.injEq, reduceCtorEq, false_or, or_false] at hmem1
    rcases hmem1 with h1 | h1 | h1
    · have hmem2 : ⟨.reticMid e2, ((isTrident_eq_true_iff h e2).mp hsp2.1).1⟩ ∈
          oc1VSet h e1 ho1 := by
        rw [hEq]; simp [oc1VSet]
      simp only [oc1VSet, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
        RawVertex.reticMid.injEq, reduceCtorEq, false_or, or_false] at hmem2
      rcases hmem2 with h2 | h2 | h2
      · exfalso
        have hlt1 : e1.val < e2.val := h1 ▸ hsp2.2.2.2.2.2.2.2.2.2.2.1
        have hlt2 : e2.val < e1.val := h2 ▸ hsp1.2.2.2.2.2.2.2.2.2.2.1
        omega
      · exfalso
        have hlt1 : e1.val < e2.val := h1 ▸ hsp2.2.2.2.2.2.2.2.2.2.2.1
        have hlt2 : e2.val < e1.val := h2 ▸ hsp1.2.2.2.2.2.2.2.2.2.2.2
        omega
      · exact h2.symm
    · have hmem2 : ⟨.reticMid e2, ((isTrident_eq_true_iff h e2).mp hsp2.1).1⟩ ∈
          oc1VSet h e1 ho1 := by
        rw [hEq]; simp [oc1VSet]
      simp only [oc1VSet, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
        RawVertex.reticMid.injEq, reduceCtorEq, false_or, or_false] at hmem2
      rcases hmem2 with h2 | h2 | h2
      · exfalso
        have hlt1 : e1.val < e2.val := h1 ▸ hsp2.2.2.2.2.2.2.2.2.2.2.2
        have hlt2 : e2.val < e1.val := h2 ▸ hsp1.2.2.2.2.2.2.2.2.2.2.1
        omega
      · exfalso
        have hlt1 : e1.val < e2.val := h1 ▸ hsp2.2.2.2.2.2.2.2.2.2.2.2
        have hlt2 : e2.val < e1.val := h2 ▸ hsp1.2.2.2.2.2.2.2.2.2.2.2
        omega
      · exact h2.symm
    · exact h1
  · intro S hS
    obtain ⟨e, ho, heq⟩ := patternOverlapC1_surj h S (Finset.mem_filter.mp hS).2
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩, heq⟩

end OverlapC1Bridge

end Papers.arxiv_2204_07676
