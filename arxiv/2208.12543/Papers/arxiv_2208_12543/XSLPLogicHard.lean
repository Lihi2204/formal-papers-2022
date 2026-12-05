module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans L. Bodlaender, Carla Groenland, Michał
   Pilipczuk, "Parameterized Complexity of Binary CSP: Vertex Cover, Treedepth, and Related
   Parameters", arXiv:2208.12543, https://arxiv.org/abs/2208.12543. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2208_12543.XSLPLogicDefs
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Logic Characterization of `XSLP`: Direction `(1) ⇒ (2)` (`BinCSPTD → ForestFOMC sig₅`)

Constructs `binCSPTDToForestFOMC` via uniform-depth leaf padding and proves its exact semantic
equivalence `binCSPTDToForestFOMC_mem_iff`.
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing.MultiTapeTM

public section

/-- Parameterized log-space reduction from Binary CSP parameterized by treedepth to
`ForestFOMC` (`arXiv:2208.12543` Theorem 12). -/
@[expose] def binCSPTDToForestFOMC (I : BinCSPTDInstance) : ForestFOMCInstance :=
  if !checkValidForest I.forest I.csp.graph then noForestFOMC
  else
    let G := I.csp.graph
    let V := G.vertices
    let D := I.csp.domains
    let n := V.length
    let k' := min I.forest.depth n
    if k' == 0 then yesForestFOMC
    else
      let uniqueIdx := (List.range n).filter fun i => firstIdxOf V (V.getD i 0) == i
      let realNodes := uniqueIdx.map fun i => 4 * i
      let padPairs := uniqueIdx.flatMap fun i =>
        ((List.range k').filter fun d => decide (elimDepthOf I.forest G (V.getD i 0) < d)).map
          fun d => (i, d)
      let padNodes := padPairs.map fun p => 4 * (p.1 * n + p.2) + 1
      let domNodes := (List.range D.length).map fun j => 4 * j + 2
      let dummyDomNodes := padPairs.map fun p => 4 * (p.1 * n + p.2) + 3
      let univ := realNodes ++ padNodes ++ domNodes ++ dummyDomNodes
      let prReal := uniqueIdx.flatMap fun i =>
        let u := V.getD i 0
        let pu := I.forest.parentOf u
        if pu == u then [] else [[4 * firstIdxOf V pu, 4 * i]]
      let prPad := padPairs.map fun p =>
        let dep := elimDepthOf I.forest G (V.getD p.1 0)
        if p.2 == dep + 1 then [4 * p.1, 4 * (p.1 * n + p.2) + 1]
        else [4 * (p.1 * n + (p.2 - 1)) + 1, 4 * (p.1 * n + p.2) + 1]
      let relPr := prReal ++ prPad
      let rtReal := (uniqueIdx.filter fun i =>
        I.forest.parentOf (V.getD i 0) == V.getD i 0).map fun i => [4 * i]
      let rtDom := domNodes.map fun x => [x]
      let rtDummy := dummyDomNodes.map fun x => [x]
      let relRt := rtReal ++ rtDom ++ rtDummy
      let relForb := (List.range D.length).flatMap fun j₁ =>
        (List.range D.length).flatMap fun j₂ =>
          let e₁ := D.getD j₁ (0, 0)
          let e₂ := D.getD j₂ (0, 0)
          if decide (e₁.1 ∈ V) && decide (e₂.1 ∈ V) &&
              isAdjB G e₁.1 e₂.1 && !allowsB I.csp e₁.1 e₂.1 e₁.2 e₂.2 then
            [[4 * j₁ + 2, 4 * j₂ + 2]]
          else []
      let dmReal := (List.range D.length).flatMap fun j =>
        let e := D.getD j (0, 0)
        if decide (e.1 ∈ V) then [[4 * firstIdxOf V e.1, 4 * j + 2]] else []
      let dmPad := padPairs.map fun p =>
        [4 * (p.1 * n + p.2) + 1, 4 * (p.1 * n + p.2) + 3]
      let relDm := dmReal ++ dmPad
      let relForest := (realNodes ++ padNodes).map fun x => [x]
      ⟨⟨univ, [relPr, relRt, relForb, relDm, relForest]⟩, cspToGuidedSentence k'⟩

theorem binCSPTDToForestFOMC_eq (I : BinCSPTDInstance) :
    binCSPTDToForestFOMC I = (
  if !checkValidForest I.forest I.csp.graph then noForestFOMC
  else
    let G := I.csp.graph
    let V := G.vertices
    let D := I.csp.domains
    let n := V.length
    let k' := min I.forest.depth n
    if k' == 0 then yesForestFOMC
    else
      let uniqueIdx := (List.range n).filter fun i => firstIdxOf V (V.getD i 0) == i
      let realNodes := uniqueIdx.map fun i => 4 * i
      let padPairs := uniqueIdx.flatMap fun i =>
        ((List.range k').filter fun d => decide (elimDepthOf I.forest G (V.getD i 0) < d)).map
          fun d => (i, d)
      let padNodes := padPairs.map fun p => 4 * (p.1 * n + p.2) + 1
      let domNodes := (List.range D.length).map fun j => 4 * j + 2
      let dummyDomNodes := padPairs.map fun p => 4 * (p.1 * n + p.2) + 3
      let univ := realNodes ++ padNodes ++ domNodes ++ dummyDomNodes
      let prReal := uniqueIdx.flatMap fun i =>
        let u := V.getD i 0
        let pu := I.forest.parentOf u
        if pu == u then [] else [[4 * firstIdxOf V pu, 4 * i]]
      let prPad := padPairs.map fun p =>
        let dep := elimDepthOf I.forest G (V.getD p.1 0)
        if p.2 == dep + 1 then [4 * p.1, 4 * (p.1 * n + p.2) + 1]
        else [4 * (p.1 * n + (p.2 - 1)) + 1, 4 * (p.1 * n + p.2) + 1]
      let relPr := prReal ++ prPad
      let rtReal := (uniqueIdx.filter fun i =>
        I.forest.parentOf (V.getD i 0) == V.getD i 0).map fun i => [4 * i]
      let rtDom := domNodes.map fun x => [x]
      let rtDummy := dummyDomNodes.map fun x => [x]
      let relRt := rtReal ++ rtDom ++ rtDummy
      let relForb := (List.range D.length).flatMap fun j₁ =>
        (List.range D.length).flatMap fun j₂ =>
          let e₁ := D.getD j₁ (0, 0)
          let e₂ := D.getD j₂ (0, 0)
          if decide (e₁.1 ∈ V) && decide (e₂.1 ∈ V) &&
              isAdjB G e₁.1 e₂.1 && !allowsB I.csp e₁.1 e₂.1 e₁.2 e₂.2 then
            [[4 * j₁ + 2, 4 * j₂ + 2]]
          else []
      let dmReal := (List.range D.length).flatMap fun j =>
        let e := D.getD j (0, 0)
        if decide (e.1 ∈ V) then [[4 * firstIdxOf V e.1, 4 * j + 2]] else []
      let dmPad := padPairs.map fun p =>
        [4 * (p.1 * n + p.2) + 1, 4 * (p.1 * n + p.2) + 3]
      let relDm := dmReal ++ dmPad
      let relForest := (realNodes ++ padNodes).map fun x => [x]
      ⟨⟨univ, [relPr, relRt, relForb, relDm, relForest]⟩, cspToGuidedSentence k'⟩
    ) := rfl

theorem binCSPTDToForestFOMC_mem_iff (I : BinCSPTDInstance) :
    binCSPTDToForestFOMC I ∈ ForestFOMC sig₅ ↔ I ∈ BinCSPTD := by
  unfold binCSPTDToForestFOMC
  by_cases hval : checkValidForest I.forest I.csp.graph = true
  · have hF : I.forest.IsValidFor I.csp.graph := (checkValidForest_eq_true_iff _ _).1 hval
    simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    set G := I.csp.graph
    set V := G.vertices
    set D := I.csp.domains
    set n := V.length
    set k' := min I.forest.depth n
    by_cases hk0 : k' = 0
    · simp only [hk0, beq_self_eq_true, ↓reduceIte]
      have hVnil : V = [] := by
        cases hV : V with
        | nil => rfl
        | cons v vs =>
          have hv : v ∈ G.vertices := by change v ∈ V; rw [hV]; exact List.mem_cons_self
          have hlt : elimDepthOf I.forest G v < k' := (elimDepthOf_spec hF hv).1
          omega
      refine ⟨fun _ => ⟨hF, fun _ => 0, fun u hu => ?_, fun u hu => ?_⟩, fun _ => yesForestFOMC_mem⟩
      · change u ∈ V at hu; rw [hVnil] at hu; exact False.elim (List.not_mem_nil hu)
      · change u ∈ V at hu; rw [hVnil] at hu; exact False.elim (List.not_mem_nil hu)
    · have hk_pos : 1 ≤ k' := by omega
      have hkne : (k' == 0) = false := beq_eq_false_iff_ne.2 hk0
      simp only [hkne, Bool.false_eq_true, ↓reduceIte]
      set uniqueIdx := (List.range n).filter fun i => firstIdxOf V (V.getD i 0) == i
      set realNodes := uniqueIdx.map fun i => 4 * i
      set padPairs := uniqueIdx.flatMap fun i =>
        ((List.range k').filter fun d => decide (elimDepthOf I.forest G (V.getD i 0) < d)).map
          fun d => (i, d)
      set padNodes := padPairs.map fun p => 4 * (p.1 * n + p.2) + 1
      set domNodes := (List.range D.length).map fun j => 4 * j + 2
      set dummyDomNodes := padPairs.map fun p => 4 * (p.1 * n + p.2) + 3
      set univ := realNodes ++ padNodes ++ domNodes ++ dummyDomNodes
      set prReal := uniqueIdx.flatMap fun i =>
        let u := V.getD i 0
        let pu := I.forest.parentOf u
        if pu == u then [] else [[4 * firstIdxOf V pu, 4 * i]]
      set prPad := padPairs.map fun p =>
        let dep := elimDepthOf I.forest G (V.getD p.1 0)
        if p.2 == dep + 1 then [4 * p.1, 4 * (p.1 * n + p.2) + 1]
        else [4 * (p.1 * n + (p.2 - 1)) + 1, 4 * (p.1 * n + p.2) + 1]
      set relPr := prReal ++ prPad
      set rtReal := (uniqueIdx.filter fun i =>
        I.forest.parentOf (V.getD i 0) == V.getD i 0).map fun i => [4 * i]
      set rtDom := domNodes.map fun x => [x]
      set rtDummy := dummyDomNodes.map fun x => [x]
      set relRt := rtReal ++ rtDom ++ rtDummy
      set relForb := (List.range D.length).flatMap fun j₁ =>
        (List.range D.length).flatMap fun j₂ =>
          let e₁ := D.getD j₁ (0, 0)
          let e₂ := D.getD j₂ (0, 0)
          if decide (e₁.1 ∈ V) && decide (e₂.1 ∈ V) &&
              isAdjB G e₁.1 e₂.1 && !allowsB I.csp e₁.1 e₂.1 e₁.2 e₂.2 then
            [[4 * j₁ + 2, 4 * j₂ + 2]]
          else []
      set dmReal := (List.range D.length).flatMap fun j =>
        let e := D.getD j (0, 0)
        if decide (e.1 ∈ V) then [[4 * firstIdxOf V e.1, 4 * j + 2]] else []
      set dmPad := padPairs.map fun p =>
        [4 * (p.1 * n + p.2) + 1, 4 * (p.1 * n + p.2) + 3]
      set relDm := dmReal ++ dmPad
      set relForest := (realNodes ++ padNodes).map fun x => [x]
      set A : FinRelStruct := ⟨univ, [relPr, relRt, relForb, relDm, relForest]⟩
      -- Helper membership lemmas for `uniqueIdx` and `padPairs`.
      have huniq_mem : ∀ i, i ∈ uniqueIdx ↔ i < n ∧ firstIdxOf V (V.getD i 0) = i := fun i => by
        simp [uniqueIdx]
      have huniq_first : ∀ {u}, u ∈ V → firstIdxOf V u ∈ uniqueIdx := fun {u} hu => by
        rw [huniq_mem]
        exact ⟨firstIdxOf_lt_iff.2 hu, by rw [getD_firstIdxOf hu]⟩
      have hpad_mem : ∀ p : ℕ × ℕ, p ∈ padPairs ↔
          p.1 ∈ uniqueIdx ∧ p.2 < k' ∧ elimDepthOf I.forest G (V.getD p.1 0) < p.2 := by
        intro ⟨i, d⟩
        simp only [padPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
          decide_eq_true_eq, Prod.mk.injEq]
        exact ⟨fun ⟨i', hi', d', ⟨hd', hdep⟩, heq1, heq2⟩ => by
            subst heq1; subst heq2; exact ⟨hi', hd', hdep⟩,
          fun ⟨hi, hd, hdep⟩ => ⟨i, hi, d, ⟨hd, hdep⟩, rfl, rfl⟩⟩
      have hn_pos : 0 < n := by omega
      have hk'_le_n : k' ≤ n := Nat.min_le_right _ _
      have hpair_inj : ∀ {i₁ d₁ i₂ d₂}, d₁ < k' → d₂ < k' →
          i₁ * n + d₁ = i₂ * n + d₂ → i₁ = i₂ ∧ d₁ = d₂ := by
        intro i₁ d₁ i₂ d₂ hd₁ hd₂ heq
        have h1 : d₁ < n := lt_of_lt_of_le hd₁ hk'_le_n
        have h2 : d₂ < n := lt_of_lt_of_le hd₂ hk'_le_n
        have hmod : (i₁ * n + d₁) % n = (i₂ * n + d₂) % n := congrArg (· % n) heq
        simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
        subst hmod
        have hmul : i₁ * n = i₂ * n := by omega
        exact ⟨Nat.eq_of_mul_eq_mul_right hn_pos hmul, rfl⟩
      -- Prove `A.IsForestShaped sig₅`.
      have hA_valid : A.IsValidFor sig₅ := by
        refine ⟨rfl, fun r hr tup htup => ?_⟩
        have hr5 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by simp [sig₅_eq] at hr; omega
        rcases hr5 with rfl | rfl | rfl | rfl | rfl
        · -- `relPr`
          refine ⟨?_, ?_⟩
          · rcases List.mem_append.1 htup with h1 | h2
            · simp only [prReal, List.mem_flatMap] at h1
              obtain ⟨i, _, hif⟩ := h1
              split_ifs at hif with heq
              · exact False.elim (List.not_mem_nil hif)
              · simp only [List.mem_singleton] at hif; subst hif; rfl
            · obtain ⟨p, _, hp⟩ := List.mem_map.1 h2
              dsimp only at hp
              split_ifs at hp <;> (subst hp; rfl)
          · intro x hx
            rcases List.mem_append.1 htup with h1 | h2
            · simp only [prReal, List.mem_flatMap] at h1
              obtain ⟨i, hi, hif⟩ := h1
              split_ifs at hif with heq
              · exact False.elim (List.not_mem_nil hif)
              · simp only [List.mem_singleton] at hif; subst hif
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                have huV : V.getD i 0 ∈ V := by
                  have hlt := (huniq_mem i).1 hi
                  rw [List.getD_eq_getElem V 0 hlt.1]; exact List.getElem_mem hlt.1
                rcases hx with rfl | rfl
                · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                    (List.mem_map.2 ⟨firstIdxOf V (I.forest.parentOf (V.getD i 0)),
                      huniq_first (hF.1 _ huV), rfl⟩)))
                · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                    (List.mem_map.2 ⟨i, hi, rfl⟩)))
            · obtain ⟨⟨i, d⟩, hpd, hp⟩ := List.mem_map.1 h2
              obtain ⟨hi, hd, hdep⟩ := (hpad_mem (i, d)).1 hpd
              dsimp only at hi hd hdep hp
              split_ifs at hp with hdeq
              · subst hp
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl
                · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                    (List.mem_map.2 ⟨i, hi, rfl⟩)))
                · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
                    (List.mem_map.2 ⟨(i, d), hpd, rfl⟩)))
              · subst hp
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl
                · have hpd' : (i, d - 1) ∈ padPairs := (hpad_mem (i, d - 1)).2
                    ⟨hi, by dsimp only; omega, by
                      dsimp only
                      have hne : d ≠ elimDepthOf I.forest G (V.getD i 0) + 1 :=
                        fun h => hdeq (beq_iff_eq.2 h)
                      omega⟩
                  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
                    (List.mem_map.2 ⟨(i, d - 1), hpd', rfl⟩)))
                · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
                    (List.mem_map.2 ⟨(i, d), hpd, rfl⟩)))
        · -- `relRt`
          rcases List.mem_append.1 htup with h1 | h3
          · rcases List.mem_append.1 h1 with h1a | h1b
            · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h1a
              have hi' := (List.mem_filter.1 hi).1
              refine ⟨rfl, fun x hx => ?_⟩
              simp only [List.mem_singleton] at hx; subst hx
              exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                (List.mem_map.2 ⟨i, hi', rfl⟩)))
            · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h1b
              refine ⟨rfl, fun x hx => ?_⟩
              simp only [List.mem_singleton] at hx; subst hx
              exact List.mem_append_left _ (List.mem_append_right _ hy)
          · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h3
            refine ⟨rfl, fun x hx => ?_⟩
            simp only [List.mem_singleton] at hx; subst hx
            exact List.mem_append_right _ hy
        · -- `relForb`
          simp only [A, List.getD_cons_succ, List.getD_cons_zero, relForb, List.mem_flatMap,
            List.mem_range] at htup
          obtain ⟨j₁, hj₁, j₂, hj₂, hif⟩ := htup
          split_ifs at hif with hcond
          · simp only [List.mem_singleton] at hif; subst hif
            refine ⟨rfl, fun x hx => ?_⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact List.mem_append_left _ (List.mem_append_right _
                (List.mem_map.2 ⟨j₁, List.mem_range.2 hj₁, rfl⟩))
            · exact List.mem_append_left _ (List.mem_append_right _
                (List.mem_map.2 ⟨j₂, List.mem_range.2 hj₂, rfl⟩))
          · exact False.elim (List.not_mem_nil hif)
        · -- `relDm`
          rcases List.mem_append.1 htup with h1 | h2
          · simp only [dmReal, List.mem_flatMap, List.mem_range] at h1
            obtain ⟨j, hj, hif⟩ := h1
            split_ifs at hif with heV
            · simp only [List.mem_singleton] at hif; subst hif
              refine ⟨rfl, fun x hx => ?_⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl
              · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                  (List.mem_map.2 ⟨firstIdxOf V (D.getD j (0, 0)).1,
                    huniq_first (of_decide_eq_true heV), rfl⟩)))
              · exact List.mem_append_left _ (List.mem_append_right _
                  (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))
            · exact False.elim (List.not_mem_nil hif)
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h2
            refine ⟨rfl, fun x hx => ?_⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
                (List.mem_map.2 ⟨p, hp, rfl⟩)))
            · exact List.mem_append_right _ (List.mem_map.2 ⟨p, hp, rfl⟩)
        · -- `relForest`
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 htup
          refine ⟨rfl, fun x hx => ?_⟩
          simp only [List.mem_singleton] at hx; subst hx
          exact List.mem_append_left _ (List.mem_append_left _ hy)
      -- Characterize `A.holds 0 [p, c]` and `A.holds 1 [u]`.
      have hpr_iff : ∀ p c, A.holds 0 [p, c] ↔
          (∃ i ∈ uniqueIdx, I.forest.parentOf (V.getD i 0) ≠ V.getD i 0 ∧
            p = 4 * firstIdxOf V (I.forest.parentOf (V.getD i 0)) ∧ c = 4 * i) ∨
          (∃ i d, (i, d) ∈ padPairs ∧ c = 4 * (i * n + d) + 1 ∧
            ((d = elimDepthOf I.forest G (V.getD i 0) + 1 ∧ p = 4 * i) ∨
             (d ≠ elimDepthOf I.forest G (V.getD i 0) + 1 ∧
               p = 4 * (i * n + (d - 1)) + 1))) := by
        intro p c
        simp only [FinRelStruct.holds_eq, A, List.getD_cons_zero, relPr, List.mem_append, prReal,
          List.mem_flatMap, prPad, List.mem_map]
        constructor
        · rintro (⟨i, hi, hif⟩ | ⟨⟨i, d⟩, hpd, hif⟩)
          · left
            split_ifs at hif with heq
            · exact False.elim (List.not_mem_nil hif)
            · simp only [List.mem_singleton, List.cons.injEq, and_true] at hif
              exact ⟨i, hi, fun h => heq (beq_iff_eq.2 h), hif.1, hif.2⟩
          · right
            dsimp only at hif
            split_ifs at hif with hdeq
            · simp only [List.cons.injEq, and_true] at hif
              exact ⟨i, d, hpd, hif.2.symm, Or.inl ⟨beq_iff_eq.1 hdeq, hif.1.symm⟩⟩
            · simp only [List.cons.injEq, and_true] at hif
              exact ⟨i, d, hpd, hif.2.symm,
                Or.inr ⟨fun h => hdeq (beq_iff_eq.2 h), hif.1.symm⟩⟩
        · rintro (⟨i, hi, hne, rfl, rfl⟩ | ⟨i, d, hpd, rfl, ⟨hdeq, rfl⟩ | ⟨hdne, rfl⟩⟩)
          · left
            refine ⟨i, hi, ?_⟩
            have hbf : (I.forest.parentOf (V.getD i 0) == V.getD i 0) = false :=
              beq_eq_false_iff_ne.2 hne
            rw [hbf]; simp
          · right
            refine ⟨(i, d), hpd, ?_⟩
            dsimp only; simp [hdeq]
          · right
            refine ⟨(i, d), hpd, ?_⟩
            have hbf : (d == elimDepthOf I.forest G (V.getD i 0) + 1) = false :=
              beq_eq_false_iff_ne.2 hdne
            dsimp only; rw [hbf]; simp
      have hrt_iff : ∀ u, A.holds 1 [u] ↔
          (∃ i ∈ uniqueIdx, I.forest.parentOf (V.getD i 0) = V.getD i 0 ∧ u = 4 * i) ∨
          u ∈ domNodes ∨ u ∈ dummyDomNodes := by
        intro u
        simp only [FinRelStruct.holds_eq, A, List.getD_cons_succ, List.getD_cons_zero, relRt,
          List.mem_append, rtReal, rtDom, rtDummy, List.mem_map, List.mem_filter,
          List.cons.injEq, and_true, beq_iff_eq]
        constructor
        · rintro ((⟨i, ⟨hi, hpar⟩, heq⟩ | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩)
          · exact Or.inl ⟨i, hi, hpar, heq.symm⟩
          · exact Or.inr (Or.inl hy)
          · exact Or.inr (Or.inr hy)
        · rintro (⟨i, hi, hpar, rfl⟩ | hdom | hdd)
          · exact Or.inl (Or.inl ⟨i, ⟨hi, hpar⟩, rfl⟩)
          · exact Or.inl (Or.inr ⟨u, hdom, rfl⟩)
          · exact Or.inr ⟨u, hdd, rfl⟩
      -- Rank function for acyclicity of `A`.
      let rank : ℕ → ℕ := fun x =>
        if x % 4 = 0 then elimDepthOf I.forest G (V.getD (x / 4) 0)
        else if x % 4 = 1 then (x / 4) % n
        else 0
      have hA_forest : A.IsForestShaped sig₅ := by
        refine ⟨hA_valid, fun u hu => ?_, rank, fun p c hpc => ?_⟩
        · rcases List.mem_append.1 hu with h123 | h4
          · rcases List.mem_append.1 h123 with h12 | h3
            · rcases List.mem_append.1 h12 with h1 | h2
              · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h1
                have huV : V.getD i 0 ∈ V := by
                  have hlt := (huniq_mem i).1 hi
                  rw [List.getD_eq_getElem V 0 hlt.1]; exact List.getElem_mem hlt.1
                by_cases hpar : I.forest.parentOf (V.getD i 0) = V.getD i 0
                · left
                  refine ⟨(hrt_iff _).2 (Or.inl ⟨i, hi, hpar, rfl⟩), fun p _ hpc => ?_⟩
                  rcases (hpr_iff p (4 * i)).1 hpc with ⟨i', _, hne, _, heq⟩ | ⟨_, _, _, heq, _⟩
                  · have : i = i' := by omega
                    subst this; exact hne hpar
                  · omega
                · right
                  refine ⟨fun hrt => ?_, 4 * firstIdxOf V (I.forest.parentOf (V.getD i 0)), ?_,
                    (hpr_iff _ _).2 (Or.inl ⟨i, hi, hpar, rfl, rfl⟩), fun p' _ hp' => ?_⟩
                  · rcases (hrt_iff _).1 hrt with ⟨i', _, hpar', heq⟩ | hdom | hdd
                    · have : i = i' := by omega
                      subst this; exact hpar hpar'
                    · obtain ⟨j, _, hj⟩ := List.mem_map.1 hdom; omega
                    · obtain ⟨q, _, hq⟩ := List.mem_map.1 hdd; omega
                  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                      (List.mem_map.2 ⟨firstIdxOf V (I.forest.parentOf (V.getD i 0)),
                        huniq_first (hF.1 _ huV), rfl⟩)))
                  · rcases (hpr_iff p' (4 * i)).1 hp' with ⟨i', _, _, rfl, heq⟩ | ⟨_, _, _, heq, _⟩
                    · have : i = i' := by omega
                      subst this; rfl
                    · omega
              · obtain ⟨⟨i, d⟩, hpd, rfl⟩ := List.mem_map.1 h2
                obtain ⟨hi, hd, hdep⟩ := (hpad_mem (i, d)).1 hpd
                dsimp only at hi hd hdep
                right
                have hnotrt : ¬ A.holds 1 [4 * (i * n + d) + 1] := fun hrt => by
                  rcases (hrt_iff _).1 hrt with ⟨_, _, _, heq⟩ | hdom | hdd
                  · omega
                  · obtain ⟨j, _, hj⟩ := List.mem_map.1 hdom; omega
                  · obtain ⟨q, _, hq⟩ := List.mem_map.1 hdd; omega
                by_cases hdeq : d = elimDepthOf I.forest G (V.getD i 0) + 1
                · refine ⟨hnotrt, 4 * i,
                    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                      (List.mem_map.2 ⟨i, hi, rfl⟩))),
                    (hpr_iff _ _).2 (Or.inr ⟨i, d, hpd, rfl, Or.inl ⟨hdeq, rfl⟩⟩),
                    fun p' _ hp' => ?_⟩
                  rcases (hpr_iff p' _).1 hp' with ⟨_, _, _, _, heq⟩ |
                      ⟨i', d', hpd', heq, ⟨_, rfl⟩ | ⟨hdne', rfl⟩⟩
                  · omega
                  · obtain ⟨_, hd', _⟩ := (hpad_mem (i', d')).1 hpd'
                    dsimp only at hd' heq
                    obtain ⟨rfl, rfl⟩ := hpair_inj (i₁ := i) (i₂ := i') hd hd' (by omega)
                    rfl
                  · obtain ⟨_, hd', _⟩ := (hpad_mem (i', d')).1 hpd'
                    dsimp only at hd' heq
                    obtain ⟨rfl, rfl⟩ := hpair_inj (i₁ := i) (i₂ := i') hd hd' (by omega)
                    exact False.elim (hdne' hdeq)
                · have hpd' : (i, d - 1) ∈ padPairs := (hpad_mem (i, d - 1)).2
                    ⟨hi, by dsimp only; omega, by dsimp only; omega⟩
                  refine ⟨hnotrt, 4 * (i * n + (d - 1)) + 1,
                    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
                      (List.mem_map.2 ⟨(i, d - 1), hpd', rfl⟩))),
                    (hpr_iff _ _).2 (Or.inr ⟨i, d, hpd, rfl, Or.inr ⟨hdeq, rfl⟩⟩),
                    fun p' _ hp' => ?_⟩
                  rcases (hpr_iff p' _).1 hp' with ⟨_, _, _, _, heq⟩ |
                      ⟨i', d', hpd', heq, ⟨hdeq', rfl⟩ | ⟨_, rfl⟩⟩
                  · omega
                  · obtain ⟨_, hd', _⟩ := (hpad_mem (i', d')).1 hpd'
                    dsimp only at hd' heq
                    obtain ⟨rfl, rfl⟩ := hpair_inj (i₁ := i) (i₂ := i') hd hd' (by omega)
                    exact False.elim (hdeq hdeq')
                  · obtain ⟨_, hd', _⟩ := (hpad_mem (i', d')).1 hpd'
                    dsimp only at hd' heq
                    obtain ⟨rfl, rfl⟩ := hpair_inj (i₁ := i) (i₂ := i') hd hd' (by omega)
                    rfl
            · left
              refine ⟨(hrt_iff _).2 (Or.inr (Or.inl h3)), fun p _ hpc => ?_⟩
              obtain ⟨j, _, rfl⟩ := List.mem_map.1 h3
              rcases (hpr_iff p _).1 hpc with ⟨_, _, _, _, heq⟩ | ⟨_, _, _, heq, _⟩ <;> omega
          · left
            refine ⟨(hrt_iff _).2 (Or.inr (Or.inr h4)), fun p _ hpc => ?_⟩
            obtain ⟨q, _, rfl⟩ := List.mem_map.1 h4
            rcases (hpr_iff p _).1 hpc with ⟨_, _, _, _, heq⟩ | ⟨_, _, _, heq, _⟩ <;> omega
        · -- `rank p < rank c`
          rcases (hpr_iff p c).1 hpc with ⟨i, hi, hne, rfl, rfl⟩ |
              ⟨i, d, hpd, rfl, ⟨hdeq, rfl⟩ | ⟨hdne, rfl⟩⟩
          · have huV : V.getD i 0 ∈ V := by
              have hlt := (huniq_mem i).1 hi
              rw [List.getD_eq_getElem V 0 hlt.1]; exact List.getElem_mem hlt.1
            have hpV : I.forest.parentOf (V.getD i 0) ∈ V := hF.1 _ huV
            have hdep := elimDepthOf_parent hF huV hne
            dsimp only [rank]
            simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by omega : 0 < 4),
              getD_firstIdxOf hpV]
            omega
          · obtain ⟨hi, hd, hdep⟩ := (hpad_mem (i, d)).1 hpd
            dsimp only [rank]
            have h1 : (4 * i) % 4 = 0 := by omega
            have h2 : (4 * i) / 4 = i := by omega
            have h3 : (4 * (i * n + d) + 1) % 4 = 1 := by omega
            have h4 : (4 * (i * n + d) + 1) / 4 = i * n + d := by omega
            have h5 : (i * n + d) % n = d := by
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (lt_of_lt_of_le hd hk'_le_n)]
            rw [h1, h2, h3, h4, h5]; simp [hdeq]
          · obtain ⟨hi, hd, hdep⟩ := (hpad_mem (i, d)).1 hpd
            dsimp only [rank]
            have h1 : (4 * (i * n + (d - 1)) + 1) % 4 = 1 := by omega
            have h2 : (4 * (i * n + (d - 1)) + 1) / 4 = i * n + (d - 1) := by omega
            have h3 : (4 * (i * n + d) + 1) % 4 = 1 := by omega
            have h4 : (4 * (i * n + d) + 1) / 4 = i * n + d := by omega
            have h5 : (i * n + (d - 1)) % n = d - 1 := by
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            have h6 : (i * n + d) % n = d := by
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (lt_of_lt_of_le hd hk'_le_n)]
            rw [h1, h2, h3, h4, h5, h6]; simp; omega
      -- Now prove semantic equivalence `φ.holds A ↔ I ∈ BinCSPTD`!
      have hsent_val : (cspToGuidedSentence k').IsValidFor sig₅ :=
        cspToGuidedSentence_valid k' hk_pos
      refine ⟨fun ⟨_, _, hholds⟩ => ⟨hF, ?_⟩,
        fun ⟨_, hsat⟩ => ⟨hA_forest, hsent_val, ?_⟩⟩
      · -- `φ.holds A → I.csp ∈ BinCSP`
        rw [ForallGuidedSentence.holds_iff_stepGuided] at hholds
        -- Every node `x` of `realNodes ∪ padNodes` has a unique root-to-`x` path of length
        -- `rank x + 1` in `A`. From `hholds`, extract a canonical Skolem choice `choiceOf x ∈ univ`
        -- for every forest node `x` at depth `d < k'`.
        have hroot_path : ∀ (u : ℕ) (hu : u ∈ V),
            ∃ seq : Fin (k') → ℕ,
              (∀ t : Fin k', seq t ∈ univ) ∧
              A.holds 1 [seq ⟨0, hk_pos⟩] ∧
              A.holds 4 [seq ⟨0, hk_pos⟩] ∧
              (∀ t : Fin k', (ht : t.1 + 1 < k') → A.holds 0 [seq t, seq ⟨t.1 + 1, ht⟩]) ∧
              seq ⟨elimDepthOf I.forest G u, (elimDepthOf_spec hF hu).1⟩ = 4 * firstIdxOf V u ∧
              (∀ t : Fin k', t.1 ≤ elimDepthOf I.forest G u →
                seq t =
                  4 * firstIdxOf V
                    ((I.forest.parentOf)^[elimDepthOf I.forest G u - t.1] u)) := by
          intro u hu
          set du := elimDepthOf I.forest G u
          have hdu_lt : du < k' := (elimDepthOf_spec hF hu).1
          have hanc_mem : ∀ m, (I.forest.parentOf)^[m] u ∈ V := fun m => by
            induction m with
            | zero => exact hu
            | succ m ih => rw [Function.iterate_succ_apply']; exact hF.1 _ ih
          have hanc_dep : ∀ m ≤ du,
              elimDepthOf I.forest G ((I.forest.parentOf)^[m] u) = du - m := by
            intro m hm
            induction m with
            | zero => simp [du]
            | succ m ih =>
              have hne :
                  I.forest.parentOf ((I.forest.parentOf)^[m] u) ≠
                    (I.forest.parentOf)^[m] u :=
                (elimDepthOf_spec hF hu).2.2 m (by omega)
              have h1 := elimDepthOf_parent hF (hanc_mem m) hne
              rw [Function.iterate_succ_apply']
              have h2 := ih (by omega)
              omega
          let seq : Fin k' → ℕ := fun t =>
            if t.1 ≤ du then 4 * firstIdxOf V ((I.forest.parentOf)^[du - t.1] u)
            else 4 * (firstIdxOf V u * n + t.1) + 1
          refine ⟨seq, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro t
            dsimp only [seq]
            split_ifs with hle
            · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                (List.mem_map.2 ⟨_, huniq_first (hanc_mem _), rfl⟩)))
            · have hpd : (firstIdxOf V u, t.1) ∈ padPairs := (hpad_mem _).2
                ⟨huniq_first hu, t.2, by rw [getD_firstIdxOf hu]; omega⟩
              exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
                (List.mem_map.2 ⟨_, hpd, rfl⟩)))
          · dsimp only [seq]
            simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
            refine (hrt_iff _).2 (Or.inl ⟨_, huniq_first (hanc_mem du), ?_, rfl⟩)
            rw [getD_firstIdxOf (hanc_mem du)]
            exact (elimDepthOf_spec hF hu).2.1
          · dsimp only [seq]
            simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
            simp only [FinRelStruct.holds_eq, A, List.getD_cons_succ, List.getD_cons_zero,
              relForest,
              List.mem_map, List.cons.injEq, and_true]
            exact ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨_, huniq_first (hanc_mem du), rfl⟩),
              rfl⟩
          · intro t ht
            dsimp only [seq]
            by_cases h1 : t.1 + 1 ≤ du
            · have h0 : t.1 ≤ du := by omega
              simp only [h0, h1, ↓reduceIte]
              have hne : I.forest.parentOf ((I.forest.parentOf)^[du - (t.1 + 1)] u) ≠
                  (I.forest.parentOf)^[du - (t.1 + 1)] u :=
                (elimDepthOf_spec hF hu).2.2 _ (by omega)
              refine (hpr_iff _ _).2 (Or.inl ⟨_, huniq_first (hanc_mem _), ?_, ?_, rfl⟩)
              · rw [getD_firstIdxOf (hanc_mem _)]; exact hne
              · rw [getD_firstIdxOf (hanc_mem _),
                  ← Function.iterate_succ_apply' I.forest.parentOf (du - (t.1 + 1)) u,
                  show (du - (t.1 + 1)).succ = du - t.1 by omega]
            · by_cases h0 : t.1 ≤ du
              · have heq : t.1 = du := by omega
                simp only [h0, h1, ↓reduceIte]
                simp only [heq, Nat.sub_self, Function.iterate_zero_apply]
                have hpd : (firstIdxOf V u, du + 1) ∈ padPairs := (hpad_mem _).2
                  ⟨huniq_first hu, by omega, by rw [getD_firstIdxOf hu]; omega⟩
                refine (hpr_iff _ _).2 (Or.inr ⟨firstIdxOf V u, du + 1, hpd, rfl,
                  Or.inl ⟨by rw [getD_firstIdxOf hu], rfl⟩⟩)
              · simp only [h0, h1, ↓reduceIte]
                have hpd : (firstIdxOf V u, t.1 + 1) ∈ padPairs := (hpad_mem _).2
                  ⟨huniq_first hu, ht, by rw [getD_firstIdxOf hu]; omega⟩
                refine (hpr_iff _ _).2 (Or.inr ⟨firstIdxOf V u, t.1 + 1, hpd, rfl,
                  Or.inr ⟨by rw [getD_firstIdxOf hu]; omega, by simp⟩⟩)
          · dsimp only [seq]; simp [du]
          · intro t ht; dsimp only [seq]; simp [ht, du]
        -- Extract canonical Skolem functions by recursion on depth `0..k'-1`.
        -- Because `evalStepGuided` is universal over `x_0, ..., x_{k'-1}` and existential over
        -- `y_0, ..., y_{k'-1}`, we extract `skolemY` inductively along any valid prefix!
        -- Even cleaner: directly define the canonical choice for each prefix `pref : List ℕ`!
        classical
        have hskolem :
            ∃ f : List ℕ → ℕ,
              ∀ (seq : Fin k' → ℕ),
                (∀ t : Fin k', seq t ∈ univ) →
                A.holds 1 [seq ⟨0, hk_pos⟩] →
                (∀ t : Fin k', (ht : t.1 + 1 < k') → A.holds 0 [seq t, seq ⟨t.1 + 1, ht⟩]) →
                (∀ t : Fin k',
                  f ((List.finRange (t.1 + 1)).map fun s => seq ⟨s.1, by omega⟩) ∈ univ) ∧
                (cspToGuidedSentence k').matrix.eval A (fun v =>
                  if hv : v / 2 < k' then
                    if v % 2 = 0 then seq ⟨v / 2, hv⟩
                    else f ((List.finRange (v / 2 + 1)).map fun s => seq ⟨s.1, by omega⟩)
                  else 0) := by
          -- Build the Skolem function by choosing witnesses along the game tree `evalStepGuided`!
          have htree : ∀ (m : ℕ) (hm : m ≤ k') (pref : List ℕ) (val : ℕ → ℕ),
              evalStepGuided A k' (cspToGuidedSentence k').matrix (k' - m)
                (if m = 0 then none else some (pref.getLastD 0)) val →
              ∃ g : List ℕ → ℕ,
                ∀ (seq : Fin k' → ℕ),
                  (∀ j (hj : j < m), pref[j]? = some (seq ⟨j, by omega⟩)) →
                  pref.length = m →
                  (∀ j (hj : j < m), val (2 * j) = seq ⟨j, by omega⟩) →
                  (∀ t : Fin k', seq t ∈ univ) →
                  A.holds 1 [seq ⟨0, hk_pos⟩] →
                  (∀ t : Fin k', (ht : t.1 + 1 < k') → A.holds 0 [seq t, seq ⟨t.1 + 1, ht⟩]) →
                  (∀ t : Fin k', m ≤ t.1 →
                    g ((List.finRange (t.1 + 1)).map fun s => seq ⟨s.1, by omega⟩) ∈ univ) ∧
                  (cspToGuidedSentence k').matrix.eval A (fun v =>
                    if hv : v / 2 < k' then
                      if v / 2 < m then val v
                      else if v % 2 = 0 then seq ⟨v / 2, hv⟩
                      else g ((List.finRange (v / 2 + 1)).map fun s => seq ⟨s.1, by omega⟩)
                    else val v) := by
            intro m
            -- Induction on `rem = k' - m`!
            suffices ∀ (rem : ℕ), rem ≤ k' → ∀ (pref : List ℕ) (val : ℕ → ℕ),
                evalStepGuided A k' (cspToGuidedSentence k').matrix rem
                  (if k' - rem = 0 then none else some (pref.getLastD 0)) val →
                ∃ g : List ℕ → ℕ,
                  ∀ (seq : Fin k' → ℕ),
                    (∀ j (hj : j < k' - rem), pref[j]? = some (seq ⟨j, by omega⟩)) →
                    pref.length = k' - rem →
                    (∀ j (hj : j < k' - rem), val (2 * j) = seq ⟨j, by omega⟩) →
                    (∀ t : Fin k', seq t ∈ univ) →
                    A.holds 1 [seq ⟨0, hk_pos⟩] →
                    (∀ t : Fin k', (ht : t.1 + 1 < k') → A.holds 0 [seq t, seq ⟨t.1 + 1, ht⟩]) →
                    (∀ t : Fin k', k' - rem ≤ t.1 →
                      g ((List.finRange (t.1 + 1)).map fun s => seq ⟨s.1, by omega⟩) ∈ univ) ∧
                    (cspToGuidedSentence k').matrix.eval A (fun v =>
                      if hv : v / 2 < k' then
                        if v / 2 < k' - rem then val v
                        else if v % 2 = 0 then seq ⟨v / 2, hv⟩
                        else g ((List.finRange (v / 2 + 1)).map fun s => seq ⟨s.1, by omega⟩)
                      else val v) by
              intro hm pref val hev
              have h1 := this (k' - m) (Nat.sub_le _ _) pref val
                (by simpa [Nat.sub_sub_self hm] using hev)
              simpa [Nat.sub_sub_self hm] using h1
            intro rem
            induction rem with
            | zero =>
              intro _ pref val hev
              refine ⟨fun _ => 0, fun seq _ _ _ _ _ _ => ⟨fun t ht => by omega, ?_⟩⟩
              have heq_val : (fun v =>
                  if hv : v / 2 < k' then
                    if v / 2 < k' - 0 then val v
                    else if v % 2 = 0 then seq ⟨v / 2, hv⟩ else 0
                  else val v) = val := by
                funext v; split_ifs with h1 h2 <;> first | rfl | omega
              rw [heq_val]; exact hev
            | succ rem ih =>
              intro hle pref val hev
              set m := k' - (rem + 1)
              have hm_lt : m < k' := by omega
              have hsub : k' - rem = m + 1 := by omega
              -- For each valid next element `x`, pick witness `y_x` and sub-Skolem `g_x`!
              let stepCond : ℕ → Prop := fun x =>
                x ∈ univ ∧ match (if m = 0 then none else some (pref.getLastD 0)) with
                  | none => A.holds 1 [x] | some p => A.holds 0 [p, x]
              have hex_y : ∀ x, stepCond x → ∃ y ∈ univ,
                  evalStepGuided A k' (cspToGuidedSentence k').matrix rem (some x)
                    (Function.update (Function.update val (2 * m) x) (2 * m + 1) y) :=
                fun x ⟨hx, hs⟩ => hev x hx hs
              have hex_g : ∀ x (hx : stepCond x), ∃ g : List ℕ → ℕ,
                  ∀ (seq : Fin k' → ℕ),
                    (∀ j (hj : j < k' - rem), (pref ++ [x])[j]? = some (seq ⟨j, by omega⟩)) →
                    (pref ++ [x]).length = k' - rem →
                    (∀ j (hj : j < k' - rem),
                      Function.update (Function.update val (2 * m) x) (2 * m + 1)
                        (hex_y x hx).choose (2 * j) = seq ⟨j, by omega⟩) →
                    (∀ t : Fin k', seq t ∈ univ) →
                    A.holds 1 [seq ⟨0, hk_pos⟩] →
                    (∀ t : Fin k', (ht : t.1 + 1 < k') → A.holds 0 [seq t, seq ⟨t.1 + 1, ht⟩]) →
                    (∀ t : Fin k', k' - rem ≤ t.1 →
                      g ((List.finRange (t.1 + 1)).map fun s => seq ⟨s.1, by omega⟩) ∈ univ) ∧
                    (cspToGuidedSentence k').matrix.eval A (fun v =>
                      if hv : v / 2 < k' then
                        if v / 2 < k' - rem then
                          Function.update (Function.update val (2 * m) x) (2 * m + 1)
                            (hex_y x hx).choose v
                        else if v % 2 = 0 then seq ⟨v / 2, hv⟩
                        else g ((List.finRange (v / 2 + 1)).map fun s => seq ⟨s.1, by omega⟩)
                      else Function.update (Function.update val (2 * m) x) (2 * m + 1)
                        (hex_y x hx).choose v) := fun x hx => by
                have hgl : (pref ++ [x]).getLastD 0 = x := by
                  cases pref <;> simp [List.getLastD]
                refine ih (by omega) (pref ++ [x]) _ ?_
                have hne0 : k' - rem ≠ 0 := by omega
                simpa [hne0, hgl] using (hex_y x hx).choose_spec.2
              let g : List ℕ → ℕ := fun xs =>
                if hlen : xs.length = m + 1 then
                  let x := xs.getD m 0
                  if hx : stepCond x then (hex_y x hx).choose else 0
                else if hgt : m + 1 < xs.length then
                  let x := xs.getD m 0
                  if hx : stepCond x then (hex_g x hx).choose xs else 0
                else 0
              refine ⟨g, fun seq hpref hplen hval_agree hseq_u hrt0 hpr_seq => ?_⟩
              have hplen_m : pref.length = m := hplen
              set x := seq ⟨m, hm_lt⟩
              have hx_cond : stepCond x := by
                refine ⟨hseq_u ⟨m, hm_lt⟩, ?_⟩
                by_cases hm0 : m = 0
                · simp only [hm0, ↓reduceIte]
                  simpa [x, hm0] using hrt0
                · simp only [hm0, ↓reduceIte]
                  have hlast : pref.getLastD 0 = seq ⟨m - 1, by omega⟩ := by
                    have hgl_elem : ∀ (l : List ℕ) (hne : l ≠ []),
                        l.getLastD 0 = l[l.length - 1]'(by
                          cases l with
                          | nil => exact absurd rfl hne
                          | cons _ _ => simp) := by
                      intro l; cases l with
                      | nil => intro h; exact absurd rfl h
                      | cons a as => intro _; simp [List.getLastD, List.getLast_eq_getElem]
                    have hne : pref ≠ [] := by intro h; rw [h] at hplen_m; simp at hplen_m; omega
                    have h1 := hpref (m - 1) (by omega)
                    have hlt_len : m - 1 < pref.length := by omega
                    have hidx : pref.length - 1 = m - 1 := by omega
                    rw [List.getElem?_eq_getElem hlt_len] at h1
                    injection h1 with h1'
                    rw [hgl_elem pref hne]
                    simpa [hidx] using h1'
                  rw [hlast]
                  have hstep := hpr_seq ⟨m - 1, by omega⟩ (by dsimp only; omega)
                  have heq_m : m - 1 + 1 = m := by omega
                  simpa [heq_m, x] using hstep
              have hpref' : ∀ j (hj : j < k' - rem),
                  (pref ++ [x])[j]? = some (seq ⟨j, by omega⟩) := by
                intro j hj
                by_cases hjm : j < m
                · rw [List.getElem?_append_left (by omega)]
                  exact hpref j hjm
                · have hjeq : j = m := by omega
                  subst hjeq
                  rw [List.getElem?_append_right (by omega), hplen_m, Nat.sub_self]; rfl
              have hplen' : (pref ++ [x]).length = k' - rem := by simp [hplen_m, hsub]
              have hval' : ∀ j (hj : j < k' - rem),
                  Function.update (Function.update val (2 * m) x) (2 * m + 1)
                    (hex_y x hx_cond).choose (2 * j) = seq ⟨j, by omega⟩ := by
                intro j hj
                rw [Function.update_of_ne (by omega)]
                by_cases hjm : j < m
                · rw [Function.update_of_ne (by omega)]; exact hval_agree j hjm
                · have hjeq : j = m := by omega
                  subst hjeq; rw [Function.update_self]
              obtain ⟨hg_u, hg_ev⟩ := (hex_g x hx_cond).choose_spec seq hpref' hplen' hval'
                hseq_u hrt0 hpr_seq
              have hlist_m : ∀ (t : Fin k'), m ≤ t.1 →
                  (((List.finRange (t.1 + 1)).map fun s => seq ⟨s.1, by omega⟩).getD m 0) = x := by
                intro t ht
                rw [List.getD_eq_getElem _ 0 (by simp; omega)]
                simp [x]
              refine ⟨fun t ht => ?_, ?_⟩
              · by_cases htm : t.1 = m
                · dsimp only [g]
                  have hlen : ((List.finRange (t.1 + 1)).map
                      fun s => seq ⟨s.1, by omega⟩).length = m + 1 := by simp [htm]
                  simp only [hlen, ↓reduceDIte]
                  rw [hlist_m t ht]
                  simp only [hx_cond, ↓reduceDIte]
                  exact (hex_y x hx_cond).choose_spec.1
                · dsimp only [g]
                  have hlen : ¬ ((List.finRange (t.1 + 1)).map
                      fun s => seq ⟨s.1, by omega⟩).length = m + 1 := by simp; omega
                  have hgt : m + 1 < ((List.finRange (t.1 + 1)).map
                      fun s => seq ⟨s.1, by omega⟩).length := by simp; omega
                  simp only [hlen, hgt, ↓reduceDIte]
                  rw [hlist_m t ht]
                  simp only [hx_cond, ↓reduceDIte]
                  exact hg_u t (by omega)
              · convert hg_ev using 1
                funext v
                have hm_eq : k' - (rem + 1) = m := rfl
                simp only [hm_eq]
                by_cases hv : v / 2 < k'
                · simp only [hv, ↓reduceDIte]
                  by_cases hvm : v / 2 < m
                  · have hvm' : v / 2 < k' - rem := by omega
                    simp only [hvm, hvm', ↓reduceIte]
                    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                  · by_cases hveq : v / 2 = m
                    · have hvm' : v / 2 < k' - rem := by omega
                      simp only [hvm, hvm', ↓reduceIte]
                      by_cases hmod : v % 2 = 0
                      · simp only [hmod, ↓reduceIte]
                        have hv2m : v = 2 * m := by omega
                        have hrhs : Function.update (Function.update val (2 * m) x) (2 * m + 1)
                            (hex_y x hx_cond).choose v = x := by
                          rw [hv2m, Function.update_of_ne (by omega), Function.update_self]
                        rw [hrhs]
                        exact congrArg seq (Fin.ext hveq)
                      · simp only [hmod, ↓reduceIte]
                        have hv2m1 : v = 2 * m + 1 := by omega
                        have hrhs : Function.update (Function.update val (2 * m) x) (2 * m + 1)
                            (hex_y x hx_cond).choose v = (hex_y x hx_cond).choose := by
                          rw [hv2m1, Function.update_self]
                        rw [hrhs]
                        dsimp only [g]
                        have hlen : ((List.finRange (v / 2 + 1)).map
                            fun s => seq ⟨s.1, by omega⟩).length = m + 1 := by simp [hveq]
                        simp only [hlen, ↓reduceDIte]
                        rw [hlist_m ⟨v / 2, hv⟩ (by dsimp only; omega)]
                        simp only [hx_cond, ↓reduceDIte]
                    · have hvm' : ¬ v / 2 < k' - rem := by omega
                      simp only [hvm, hvm', ↓reduceIte]
                      by_cases hmod : v % 2 = 0
                      · simp only [hmod, ↓reduceIte]
                      · simp only [hmod, ↓reduceIte]
                        dsimp only [g]
                        have hlen : ¬ ((List.finRange (v / 2 + 1)).map
                            fun s => seq ⟨s.1, by omega⟩).length = m + 1 := by simp; omega
                        have hgt : m + 1 < ((List.finRange (v / 2 + 1)).map
                            fun s => seq ⟨s.1, by omega⟩).length := by simp; omega
                        simp only [hlen, hgt, ↓reduceDIte]
                        rw [hlist_m ⟨v / 2, hv⟩ (by dsimp only; omega)]
                        simp only [hx_cond, ↓reduceDIte]
                · simp only [hv, ↓reduceDIte]
                  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          obtain ⟨g, hg⟩ := htree 0 (Nat.zero_le _) [] (fun _ => 0)
            (by simpa [cspToGuidedSentence_eq] using hholds)
          refine ⟨g, fun seq hu hrt hpr => ?_⟩
          obtain ⟨h1, h2⟩ := hg seq (fun _ hj => absurd hj (Nat.not_lt_zero _)) rfl
            (fun _ hj => absurd hj (Nat.not_lt_zero _)) hu hrt hpr
          refine ⟨fun t => h1 t (Nat.zero_le _), ?_⟩
          convert h2 using 1
          funext v
          split_ifs with h1' h2' <;> omega
        obtain ⟨f, hf⟩ := hskolem
        -- For every vertex `u ∈ V`, let `pathTo u` be the unique root-to-`u` path of `realNodes`.
        let pathTo : ℕ → List ℕ := fun u =>
          let du := elimDepthOf I.forest G u
          (List.finRange (du + 1)).map fun s =>
            4 * firstIdxOf V ((I.forest.parentOf)^[du - s.1] u)
        -- Helper: `f (pathTo u)` is a domain node `4 * j + 2` with `D[j].1 = u`!
        have hdom_u : ∀ u ∈ V, ∃ j < D.length,
            f (pathTo u) = 4 * j + 2 ∧ (D.getD j (0, 0)).1 = u := by
          intro u hu
          obtain ⟨seq, hsu, hrt0, hfor0, hpr_s, hseq_u, hseq_pref⟩ := hroot_path u hu
          obtain ⟨_, hev⟩ := hf seq hsu hrt0 hpr_s
          set du := elimDepthOf I.forest G u
          have hdu_lt : du < k' := (elimDepthOf_spec hF hu).1
          -- `forest(seq 0)` holds, so the second disjunct of `matrix` must hold!
          dsimp only [cspToGuidedSentence_eq, QFFormula.eval_top, QFFormula.eval_bot,
            QFFormula.eval_eq, QFFormula.eval_rel, QFFormula.eval_neg, QFFormula.eval_and,
            QFFormula.eval_or] at hev
          have hk0_lt : 0 < k' := by omega
          have hfor_eval : A.holds 4 [seq ⟨0, hk_pos⟩] := hfor0
          have hdm_all :=
            (hev.resolve_left fun hnf => hnf (by simpa [List.map, hk0_lt] using hfor_eval)).1
          rw [QFFormula.eval_bigAnd] at hdm_all
          have hdm_du := hdm_all (.rel 3 [2 * du, 2 * du + 1])
            (List.mem_map.2 ⟨du, List.mem_range.2 hdu_lt, rfl⟩)
          have hdm_rel : A.holds 3 [4 * firstIdxOf V u, f (pathTo u)] := by
            dsimp only [QFFormula.eval_top, QFFormula.eval_bot, QFFormula.eval_eq,
              QFFormula.eval_rel, QFFormula.eval_neg, QFFormula.eval_and, QFFormula.eval_or,
              List.map] at hdm_du
            have h1 : 2 * du / 2 = du := by omega
            have h2 : (2 * du + 1) / 2 = du := by omega
            have h3 : (2 * du) % 2 = 0 := by omega
            have h4 : (2 * du + 1) % 2 = 1 := by omega
            simp only [h1, h3, h4, show (2 * du + 1) / 2 < k' by omega, hdu_lt,
              ↓reduceDIte, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega] at hdm_du
            have hpath_eq : (List.map (fun s : Fin ((2 * du + 1) / 2 + 1) =>
                seq ⟨s.1, by omega⟩) (List.finRange ((2 * du + 1) / 2 + 1))) = pathTo u := by
              refine List.ext_getElem (by simp [pathTo, du]; omega) fun r hr1 hr2 => ?_
              simp only [List.length_map, List.length_finRange] at hr1
              simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, pathTo, du]
              exact hseq_pref ⟨r, by omega⟩ (by dsimp only; omega)
            have hseq_u' : seq ⟨du, hdu_lt⟩ = 4 * firstIdxOf V u := hseq_u
            rw [hseq_u', hpath_eq] at hdm_du
            exact hdm_du
          simp only [FinRelStruct.holds_eq, A, List.getD_cons_succ, List.getD_cons_zero, relDm,
            List.mem_append, dmReal, dmPad, List.mem_flatMap, List.mem_range,
            List.mem_map] at hdm_rel
          rcases hdm_rel with ⟨j, hj, hif⟩ | ⟨p, _, hp⟩
          · split_ifs at hif with heV
            · simp only [List.mem_singleton, List.cons.injEq, and_true] at hif
              have hfidx : firstIdxOf V (D.getD j (0, 0)).1 = firstIdxOf V u := by omega
              have hueq : (D.getD j (0, 0)).1 = u := by
                rw [← getD_firstIdxOf (of_decide_eq_true heV), hfidx, getD_firstIdxOf hu]
              exact ⟨j, hj, hif.2, hueq⟩
            · exact False.elim (List.not_mem_nil hif)
          · simp only [List.cons.injEq, and_true] at hp; omega
        -- Define CSP assignment `η(u) := (D.getD j (0, 0)).2` where `f (pathTo u) = 4 * j + 2`.
        let η : ℕ → ℕ := fun u =>
          if hu : u ∈ V then (D.getD (hdom_u u hu).choose (0, 0)).2 else 0
        refine ⟨η, fun u hu => ?_, fun u hu v hv hadj => ?_⟩
        · have hu' : u ∈ V := hu
          dsimp only [η]; simp only [hu', ↓reduceDIte]
          obtain ⟨hj, _, hu_eq⟩ := (hdom_u u hu').choose_spec
          have hmem : D.getD (hdom_u u hu').choose (0, 0) ∈ D := by
            rw [List.getD_eq_getElem D _ hj]; exact List.getElem_mem hj
          have hpair : (u, (D.getD (hdom_u u hu').choose (0, 0)).2) =
              D.getD (hdom_u u hu').choose (0, 0) :=
            Prod.ext hu_eq.symm rfl
          rw [hpair]; exact hmem
        · -- By `hF.2.2`, `u` is an ancestor of `v` or `v` is an ancestor of `u`!
          have hedge_aux : ∀ a ∈ V, ∀ b ∈ V, G.toSimpleGraph.Adj a b →
              I.forest.IsAncestor a b → I.csp.allows a b (η a) (η b) := by
            intro a ha b hb hab ⟨m, hm⟩
            have hne : a ≠ b := hab.ne
            have hm_pos : 0 < m := by
              by_contra h0; have : m = 0 := by omega
              subst this; simp at hm; exact hne hm.symm
            set da := elimDepthOf I.forest G a
            set db := elimDepthOf I.forest G b
            have hda_lt : da < k' := (elimDepthOf_spec hF ha).1
            have hdb_lt : db < k' := (elimDepthOf_spec hF hb).1
            have hda_lt_db : da < db := by
              by_cases hle : m ≤ db
              · have hdep_m : ∀ r ≤ db,
                    elimDepthOf I.forest G ((I.forest.parentOf)^[r] b) = db - r := by
                  intro r hr; induction r with
                  | zero => simp [db]
                  | succ r ih =>
                    have hrm : (I.forest.parentOf)^[r] b ∈ V := by
                      clear ih hr; induction r with
                      | zero => exact hb
                      | succ r ih' => rw [Function.iterate_succ_apply']; exact hF.1 _ ih'
                    have h1 := elimDepthOf_parent hF hrm
                      ((elimDepthOf_spec hF hb).2.2 r (by omega))
                    rw [Function.iterate_succ_apply']
                    have h2 := ih (by omega)
                    omega
                have hda_eq : da = db - m := by
                  dsimp only [da]; rw [← hm]; exact hdep_m m hle
                omega
              · have heq : (I.forest.parentOf)^[m] b = (I.forest.parentOf)^[db] b := by
                  rw [show m = db + (m - db) by omega,
                    iter_parentOf_fix (elimDepthOf_spec hF hb).2.1]
                have hfix_a : I.forest.parentOf a = a := by
                  rw [← hm, heq]; exact (elimDepthOf_spec hF hb).2.1
                have hda0 : da = 0 := by
                  by_contra h0
                  exact (elimDepthOf_spec hF ha).2.2 0 (by omega) hfix_a
                have hdb_ne0 : db ≠ 0 := by
                  intro hdb0
                  have : a = b := by rw [← hm, heq, hdb0]; rfl
                  exact hne this
                omega
            -- Take `hroot_path b hb`! Both `a` (at `da`) and `b` (at `db`) lie on `seq`!
            obtain ⟨seq, hsu, hrt0, hfor0, hpr_s, _, hseq_pref⟩ := hroot_path b hb
            obtain ⟨_, hev⟩ := hf seq hsu hrt0 hpr_s
            dsimp only [cspToGuidedSentence_eq, QFFormula.eval_top, QFFormula.eval_bot,
              QFFormula.eval_eq, QFFormula.eval_rel, QFFormula.eval_neg, QFFormula.eval_and,
              QFFormula.eval_or] at hev
            have hk0_lt : 0 < k' := by omega
            have hforb_all :=
              (hev.resolve_left fun hnf => hnf (by simpa [List.map, hk0_lt] using hfor0)).2
            rw [QFFormula.eval_bigAnd] at hforb_all
            have hnotforb := hforb_all (.neg (.rel 2 [2 * da + 1, 2 * db + 1])) (by
              simp only [List.mem_flatMap, List.mem_range]
              exact ⟨da, hda_lt, db, hdb_lt, by simp [hda_lt_db]⟩)
            have hdep_m : ∀ r ≤ db,
                elimDepthOf I.forest G ((I.forest.parentOf)^[r] b) = db - r := by
              intro r hr; induction r with
              | zero => simp [db]
              | succ r ih =>
                have hrm : (I.forest.parentOf)^[r] b ∈ V := by
                  clear ih hr; induction r with
                  | zero => exact hb
                  | succ r ih' => rw [Function.iterate_succ_apply']; exact hF.1 _ ih'
                have h1 := elimDepthOf_parent hF hrm ((elimDepthOf_spec hF hb).2.2 r (by omega))
                rw [Function.iterate_succ_apply']
                have h2 := ih (by omega)
                omega
            have hm_eq : (I.forest.parentOf)^[db - da] b = a := by
              by_cases hle : m ≤ db
              · have : da = db - m := by dsimp [da]; rw [← hm]; exact hdep_m m hle
                have : db - da = m := by omega
                rw [this, hm]
              · have heq : (I.forest.parentOf)^[m] b = (I.forest.parentOf)^[db] b := by
                  rw [show m = db + (m - db) by omega,
                    iter_parentOf_fix (elimDepthOf_spec hF hb).2.1]
                have hda0 : da = 0 := by
                  by_contra h0
                  exact (elimDepthOf_spec hF ha).2.2 0 (by omega)
                    (by rw [← hm, heq]; exact (elimDepthOf_spec hF hb).2.1)
                rw [hda0, Nat.sub_zero, ← heq, hm]
            have hnf_rel : ¬ A.holds 2 [f (pathTo a), f (pathTo b)] := by
              dsimp only [QFFormula.eval_top, QFFormula.eval_bot, QFFormula.eval_eq,
                QFFormula.eval_rel, QFFormula.eval_neg, QFFormula.eval_and, QFFormula.eval_or,
                List.map] at hnotforb
              have h3 : (2 * da + 1) % 2 = 1 := by omega
              have h4 : (2 * db + 1) % 2 = 1 := by omega
              simp only [h3, h4, show (2 * da + 1) / 2 < k' by omega,
                show (2 * db + 1) / 2 < k' by omega, ↓reduceDIte,
                show (1 : ℕ) ≠ 0 by omega, ↓reduceIte] at hnotforb
              have hpref_a : (List.map (fun s : Fin ((2 * da + 1) / 2 + 1) =>
                  seq ⟨s.1, by omega⟩) (List.finRange ((2 * da + 1) / 2 + 1))) = pathTo a := by
                refine List.ext_getElem (by simp [pathTo, da]; omega) fun r hr1 hr2 => ?_
                simp only [List.length_map, List.length_finRange] at hr1
                simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, pathTo, da]
                have hsp := hseq_pref ⟨r, by omega⟩ (by dsimp only; omega)
                dsimp only at hsp
                rw [hsp]; congr 2
                change (I.forest.parentOf)^[db - r] b = (I.forest.parentOf)^[da - r] a
                rw [← hm_eq, ← Function.iterate_add_apply,
                  show (da - r) + (db - da) = db - r by omega]
              have hpref_b : (List.map (fun s : Fin ((2 * db + 1) / 2 + 1) =>
                  seq ⟨s.1, by omega⟩) (List.finRange ((2 * db + 1) / 2 + 1))) = pathTo b := by
                refine List.ext_getElem (by simp [pathTo, db]; omega) fun r hr1 hr2 => ?_
                simp only [List.length_map, List.length_finRange] at hr1
                simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, pathTo, db]
                exact hseq_pref ⟨r, by omega⟩ (by dsimp only; omega)
              rw [hpref_a, hpref_b] at hnotforb
              exact hnotforb
            obtain ⟨hja, hfa, hea⟩ := (hdom_u a ha).choose_spec
            obtain ⟨hjb, hfb, heb⟩ := (hdom_u b hb).choose_spec
            by_contra hnotallow
            apply hnf_rel
            rw [hfa, hfb]
            simp only [FinRelStruct.holds_eq, A, List.getD_cons_succ, List.getD_cons_zero, relForb,
              List.mem_flatMap, List.mem_range]
            refine ⟨(hdom_u a ha).choose, hja, (hdom_u b hb).choose, hjb, ?_⟩
            have hadjB : isAdjB G a b = true := (isAdjB_eq_true_iff G a b).2 hab
            have halB : allowsB I.csp a b (η a) (η b) = false :=
              Bool.eq_false_iff.2 fun h => hnotallow ((allowsB_eq_true_iff _ _ _ _ _).1 h)
            have hηa : (D.getD (hdom_u a ha).choose (0, 0)).2 = η a := by simp [η, ha]
            have hηb : (D.getD (hdom_u b hb).choose (0, 0)).2 = η b := by simp [η, hb]
            simp only [hea, heb, ha, hb, decide_true, hadjB, hηa, hηb, halB,
              Bool.not_false, Bool.and_self, ↓reduceIte, List.mem_singleton]
          rcases hF.2.2 u hu v hv hadj with hanc | hanc
          · exact hedge_aux u hu v hv hadj hanc
          · exact (BinCSPInstance.allows_symm I.csp).2 (hedge_aux v hv u hu hadj.symm hanc)
      · -- `I.csp ∈ BinCSP → φ.holds A`
        obtain ⟨η, hηD, hηE⟩ := hsat
        rw [ForallGuidedSentence.holds_iff_stepGuided]
        -- For every `u ∈ V`, pick an index `domIdx u < D.length` with `D[domIdx u] = (u, η u)`.
        classical
        have hexD : ∀ u ∈ V, ∃ j < D.length, D.getD j (0, 0) = (u, η u) := fun u hu => by
          obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem (hηD u hu)
          exact ⟨j, hj, by rw [List.getD_eq_getElem D _ hj, hjeq]⟩
        -- Choose `y` for any forest node `x`:
        -- - tag 0 (`4 * i`): `4 * domIdx (V[i]) + 2`
        -- - tag 1 (`4 * (i * n + d) + 1`): `4 * (i * n + d) + 3`
        -- - tag 2 or 3 (non-forest root): `x` itself!
        let chooseY : ℕ → ℕ := fun x =>
          if x % 4 = 0 then
            let u := V.getD (x / 4) 0
            if hu : u ∈ V then 4 * (hexD u hu).choose + 2 else x
          else if x % 4 = 1 then x + 2
          else x
        have hchooseY_univ : ∀ x ∈ univ, chooseY x ∈ univ := fun x hx => by
          dsimp only [chooseY]
          split_ifs with h0 hu h1
          · exact List.mem_append_left _ (List.mem_append_right _
              (List.mem_map.2 ⟨_, List.mem_range.2 (hexD _ hu).choose_spec.1, rfl⟩))
          · exact hx
          · rcases List.mem_append.1 hx with h123 | h4
            · rcases List.mem_append.1 h123 with h12 | h3
              · rcases List.mem_append.1 h12 with h1' | h2'
                · obtain ⟨i, _, rfl⟩ := List.mem_map.1 h1'; omega
                · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h2'
                  exact List.mem_append_right _ (List.mem_map.2 ⟨p, hp, by omega⟩)
              · obtain ⟨j, _, rfl⟩ := List.mem_map.1 h3; omega
            · obtain ⟨p, _, rfl⟩ := List.mem_map.1 h4; omega
          · exact hx
        -- Step-by-step induction proving `evalStepGuided` holds using `chooseY`!
        have hstep : ∀ (rem : ℕ), rem ≤ k' → ∀ (prev : Option ℕ) (val : ℕ → ℕ),
            (prev = none ↔ rem = k') →
            (∀ p, prev = some p → p ∈ univ ∧
              (A.holds 4 [val 0] →
                (∀ j < k' - rem, A.holds 3 [val (2 * j), val (2 * j + 1)] ∧
                  val (2 * j + 1) = chooseY (val (2 * j))) ∧
                (∀ j < k' - rem, val (2 * j) ∈ realNodes ∨ val (2 * j) ∈ padNodes) ∧
                (∀ i < k' - rem, ∀ j < k' - rem, i < j →
                  ¬ A.holds 2 [val (2 * i + 1), val (2 * j + 1)]))) →
            evalStepGuided A k' (cspToGuidedSentence k').matrix rem prev val := by
          intro rem
          induction rem with
          | zero =>
            intro _ prev val hinit hinv
            dsimp only [evalStepGuided_zero, evalStepGuided_succ, cspToGuidedSentence_eq,
              QFFormula.eval_top, QFFormula.eval_bot, QFFormula.eval_eq, QFFormula.eval_rel,
              QFFormula.eval_neg, QFFormula.eval_and, QFFormula.eval_or]
            by_cases hf0 : A.holds 4 [val 0]
            · right
              have hprev_ne : prev ≠ none := fun hnone => by
                have := hinit.1 hnone; omega
              cases prev with
              | none => exact False.elim (hprev_ne rfl)
              | some p =>
                obtain ⟨hdm, _, hfb⟩ := (hinv p rfl).2 hf0
                rw [Nat.sub_zero] at hdm hfb
                constructor
                · rw [QFFormula.eval_bigAnd]
                  intro φ hφ
                  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hφ
                  rw [List.mem_range] at hi
                  exact (hdm i hi).1
                · rw [QFFormula.eval_bigAnd]
                  intro φ hφ
                  simp only [List.mem_flatMap, List.mem_range] at hφ
                  obtain ⟨i, hi, j, hj, hif⟩ := hφ
                  split_ifs at hif with hij
                  · simp only [List.mem_singleton] at hif; subst hif
                    exact hfb i hi j hj hij
                  · exact False.elim (List.not_mem_nil hif)
            · left; simpa [List.map] using hf0
          | succ rem ih =>
            intro hle prev val hinit hinv x hx hguard
            set m := k' - (rem + 1)
            refine ⟨chooseY x, hchooseY_univ x hx,
              ih (by omega) (some x)
                (Function.update (Function.update val (2 * m) x) (2 * m + 1) (chooseY x))
                ⟨(fun h => by cases h), fun h => by omega⟩ fun p hp => ?_⟩
            injection hp with hpx; subst hpx
            refine ⟨hx, fun hf0 => ?_⟩
            set val' := Function.update (Function.update val (2 * m) x) (2 * m + 1) (chooseY x)
            have hval'_m0 : val' (2 * m) = x := by simp [val']
            have hval'_m1 : val' (2 * m + 1) = chooseY x := by simp [val']
            have hval'_lt : ∀ j < m, val' (2 * j) = val (2 * j) ∧
                val' (2 * j + 1) = val (2 * j + 1) := fun j hj => by
              simp only [val']
              exact ⟨by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)],
                by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]⟩
            -- First show `x ∈ realNodes ∨ x ∈ padNodes` (since `A.holds 4 [val' 0]`!).
            have hx_for : x ∈ realNodes ∨ x ∈ padNodes := by
              by_cases hm0 : m = 0
              · have h0 : val' 0 = x := by simpa [hm0] using hval'_m0
                rw [h0] at hf0
                simp only [FinRelStruct.holds_eq, A, List.getD_cons_succ, List.getD_cons_zero,
                  relForest, List.mem_map, List.cons.injEq, and_true, List.mem_append] at hf0
                obtain ⟨y, hy, hyx⟩ := hf0; exact hyx ▸ hy
              · cases prev with
                | none =>
                  have := hinit.1 rfl; omega
                | some p =>
                  rcases (hpr_iff p x).1 hguard with ⟨i, hi, _, _, rfl⟩ | ⟨i, d, hpd, rfl, _⟩
                  · exact Or.inl (List.mem_map.2 ⟨i, hi, rfl⟩)
                  · exact Or.inr (List.mem_map.2 ⟨(i, d), hpd, rfl⟩)
            -- Show `A.holds 3 [x, chooseY x]`!
            have hdm_x : A.holds 3 [x, chooseY x] := by
              rcases hx_for with hr | hp
              · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
                have hlt := (huniq_mem i).1 hi
                have huV : V.getD i 0 ∈ V := by
                  rw [List.getD_eq_getElem V 0 hlt.1]; exact List.getElem_mem hlt.1
                have hcy : chooseY (4 * i) = 4 * (hexD (V.getD i 0) huV).choose + 2 := by
                  dsimp only [chooseY]
                  have h1 : (4 * i) % 4 = 0 := by omega
                  have h2 : (4 * i) / 4 = i := by omega
                  simp only [h1, h2, ↓reduceIte, huV, ↓reduceDIte]
                rw [hcy]
                simp only [FinRelStruct.holds_eq, A, List.getD_cons_succ, List.getD_cons_zero,
                  relDm,
                  List.mem_append, dmReal, List.mem_flatMap, List.mem_range]
                left
                obtain ⟨hj, hjeq⟩ := (hexD (V.getD i 0) huV).choose_spec
                refine ⟨_, hj, ?_⟩
                simp only [hjeq, huV, decide_true, ↓reduceIte, List.mem_singleton, hlt.2]
              · obtain ⟨⟨i, d⟩, hpd, rfl⟩ := List.mem_map.1 hp
                have hcy : chooseY (4 * (i * n + d) + 1) = 4 * (i * n + d) + 3 := by
                  dsimp only [chooseY]
                  have h2 : (4 * (i * n + d) + 1) % 4 = 1 := by omega
                  simp only [h2, Nat.one_ne_zero, ↓reduceIte]
                rw [hcy]
                simp only [FinRelStruct.holds_eq, A, List.getD_cons_succ, List.getD_cons_zero,
                  relDm,
                  List.mem_append, dmPad, List.mem_map]
                right
                exact ⟨(i, d), hpd, rfl⟩
            -- Get previous invariant when `m > 0`.
            have hprev_inv : m > 0 →
                (∀ j < m, A.holds 3 [val (2 * j), val (2 * j + 1)] ∧
                  val (2 * j + 1) = chooseY (val (2 * j))) ∧
                (∀ j < m, val (2 * j) ∈ realNodes ∨ val (2 * j) ∈ padNodes) ∧
                (∀ i < m, ∀ j < m, i < j → ¬ A.holds 2 [val (2 * i + 1), val (2 * j + 1)]) := by
              intro hm_pos
              cases prev with
              | none =>
                have := hinit.1 rfl; omega
              | some p =>
                have hf0' : A.holds 4 [val 0] := by
                  have h0 := (hval'_lt 0 hm_pos).1
                  simpa [h0] using hf0
                exact (hinv p rfl).2 hf0'
            -- Wait: let's check `hforb` for any `i < m` vs `j = m`!
            have hforb_new : ∀ i < m, (val (2 * i) ∈ realNodes ∨ val (2 * i) ∈ padNodes) →
                val (2 * i + 1) = chooseY (val (2 * i)) →
                ¬ A.holds 2 [val (2 * i + 1), chooseY x] := by
              intro i hi hfor_i hcy_i hforb
              rw [hcy_i] at hforb
              simp only [FinRelStruct.holds_eq, A, List.getD_cons_succ, List.getD_cons_zero,
                relForb,
                List.mem_flatMap, List.mem_range] at hforb
              obtain ⟨j₁, hj₁, j₂, hj₂, hif⟩ := hforb
              split_ifs at hif with hcond
              · simp only [List.mem_singleton, List.cons.injEq, and_true] at hif
                -- Both `chooseY (val (2*i))` and `chooseY x` are `≡ 2 (mod 4)`, so both come
                -- from `realNodes`!
                rcases hfor_i with hr₁ | hp₁
                · rcases hx_for with hr₂ | hp₂
                  · obtain ⟨i₁, hi₁, hvi₁⟩ := List.mem_map.1 hr₁
                    obtain ⟨i₂, hi₂, rfl⟩ := List.mem_map.1 hr₂
                    have hu₁ : V.getD i₁ 0 ∈ V := by
                      have hlt := (huniq_mem i₁).1 hi₁
                      rw [List.getD_eq_getElem V 0 hlt.1]; exact List.getElem_mem hlt.1
                    have hu₂ : V.getD i₂ 0 ∈ V := by
                      have hlt := (huniq_mem i₂).1 hi₂
                      rw [List.getD_eq_getElem V 0 hlt.1]; exact List.getElem_mem hlt.1
                    have hc₁ : chooseY (val (2 * i)) =
                        4 * (hexD (V.getD i₁ 0) hu₁).choose + 2 := by
                      rw [← hvi₁]; dsimp only [chooseY]
                      have h1 : (4 * i₁) % 4 = 0 := by omega
                      have h2 : (4 * i₁) / 4 = i₁ := by omega
                      simp only [h1, h2, ↓reduceIte, hu₁, ↓reduceDIte]
                    have hc₂ : chooseY (4 * i₂) =
                        4 * (hexD (V.getD i₂ 0) hu₂).choose + 2 := by
                      dsimp only [chooseY]
                      have h1 : (4 * i₂) % 4 = 0 := by omega
                      have h2 : (4 * i₂) / 4 = i₂ := by omega
                      simp only [h1, h2, ↓reduceIte, hu₂, ↓reduceDIte]
                    rw [hc₁, hc₂] at hif
                    have hj₁_eq : j₁ = (hexD (V.getD i₁ 0) hu₁).choose := by omega
                    have hj₂_eq : j₂ = (hexD (V.getD i₂ 0) hu₂).choose := by omega
                    subst hj₁_eq; subst hj₂_eq
                    have hd₁ := (hexD (V.getD i₁ 0) hu₁).choose_spec.2
                    have hd₂ := (hexD (V.getD i₂ 0) hu₂).choose_spec.2
                    simp only [hd₁, hd₂, Bool.and_eq_true, decide_eq_true_eq, isAdjB_eq_true_iff,
                      Bool.not_eq_true', Bool.eq_false_iff] at hcond
                    exact hcond.2 ((allowsB_eq_true_iff ..).2 (hηE _ hu₁ _ hu₂ hcond.1.2))
                  · obtain ⟨p, _, rfl⟩ := List.mem_map.1 hp₂
                    have hcy_p : chooseY (4 * (p.1 * n + p.2) + 1) = 4 * (p.1 * n + p.2) + 3 := by
                      dsimp only [chooseY]
                      have h2 : (4 * (p.1 * n + p.2) + 1) % 4 = 1 := by omega
                      simp only [h2, Nat.one_ne_zero, ↓reduceIte]
                    rw [hcy_p] at hif; omega
                · obtain ⟨p, _, hp₁'⟩ := List.mem_map.1 hp₁
                  have hcy_p : chooseY (val (2 * i)) = 4 * (p.1 * n + p.2) + 3 := by
                    rw [← hp₁']; dsimp only [chooseY]
                    have h2 : (4 * (p.1 * n + p.2) + 1) % 4 = 1 := by omega
                    simp only [h2, Nat.one_ne_zero, ↓reduceIte]
                  rw [hcy_p] at hif; omega
              · exact False.elim (List.not_mem_nil hif)
            have hsub : k' - rem = m + 1 := by omega
            rw [hsub]
            refine ⟨fun j hj => ?_, fun j hj => ?_, fun i hi j hj hij => ?_⟩
            · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with hlt | rfl
              · rw [(hval'_lt j hlt).1, (hval'_lt j hlt).2]
                exact (hprev_inv (by omega)).1 j hlt
              · rw [hval'_m0, hval'_m1]; exact ⟨hdm_x, rfl⟩
            · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with hlt | rfl
              · rw [(hval'_lt j hlt).1]; exact (hprev_inv (by omega)).2.1 j hlt
              · rw [hval'_m0]; exact hx_for
            · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with hlt | rfl
              · rw [(hval'_lt i (by omega)).2, (hval'_lt j hlt).2]
                exact (hprev_inv (by omega)).2.2 i (by omega) j hlt hij
              · rw [(hval'_lt i hij).2, hval'_m1]
                exact hforb_new i hij ((hprev_inv (by omega)).2.1 i hij)
                  ((hprev_inv (by omega)).1 i hij).2
        exact hstep k' le_rfl none (fun _ => 0) ⟨fun _ => rfl, fun _ => rfl⟩
          (fun _ h => by cases h)
  · have hfalse : checkValidForest I.forest I.csp.graph = false := Bool.eq_false_iff.2 hval
    simp only [hfalse, Bool.not_false, ↓reduceIte]
    exact ⟨fun h => False.elim (noForestFOMC_not_mem h),
      fun ⟨hF, _⟩ => False.elim (hval ((checkValidForest_eq_true_iff _ _).2 hF))⟩


end

end Papers.arxiv_2208_12543
