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

public import Papers.arxiv_2208_12543.VertexCoverW3
public import Papers.arxiv_2208_12543.WSATAntiMonotone
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# `W[SAT]`-Hardness of `BinCSP` Parameterized by Feedback Vertex Set

Formalizes `Lemma lemma:fvs-hardness` (Appendix A.1 of Bodlaender, Groenland, and Pilipczuk,
`arXiv:2208.12543`): `BinCSP` parameterized by the feedback vertex number `graphFeedbackVertexNum`
is `W[SAT]`-hard, via a polynomial-time reduction from `WeightedAntiMonotoneSAT`.
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing.MultiTapeTM SimpleGraph

public section

/-! ### Decidable anti-monotone checker -/

/-- Decidable Boolean check for `IsAntiMonotoneFormula`. -/
@[expose] def checkAntiMono (nodes : List FormulaNode) : Bool :=
  nodes.all fun nd => nd.1 == 0 || nd.1 == 1 || (decide (3 ≤ nd.1) && (nd.1 - 3) % 2 == 0)

theorem checkAntiMono_eq_true_iff (nodes : List FormulaNode) :
    checkAntiMono nodes = true ↔ IsAntiMonotoneFormula nodes := by
  simp only [checkAntiMono, IsAntiMonotoneFormula_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, or_assoc]

/-! ### Reduction `antiFormulaToBinCSP` -/

/-- Polynomial-time reduction from `WeightedAntiMonotoneSAT` to `BinCSP` whose Gaifman graph has
feedback vertex number at most `I.weight + 1`. -/
@[expose] def antiFormulaToBinCSP (I : FormulaSATInstance) : BinCSPInstance :=
  if !checkFormulaTree I.nodes || !checkAntiMono I.nodes || decide (I.numVars < I.weight) then
    unsatBinCSP
  else
    let k := min I.numVars I.weight
    let n := I.numVars
    let m := I.nodes.length
    let cliqueEdges : List (ℕ × ℕ) :=
      (List.range k).flatMap fun w₁ =>
        ((List.range k).filter (· != w₁)).map fun w₂ => (w₁, w₂)
    let treeEdges : List (ℕ × ℕ) :=
      (List.range m).flatMap fun i =>
        let nd := I.nodes.getD i (0, [])
        if nd.1 == 0 || nd.1 == 1 then nd.2.map fun c => (k + i, k + c) else []
    let litEdges : List (ℕ × ℕ) :=
      ((List.range m).filter fun i => decide (3 ≤ (I.nodes.getD i (0, [])).1)).flatMap fun i =>
        (List.range k).map fun w => (k + i, w)
    let domW : List (ℕ × ℕ) :=
      (List.range k).flatMap fun w => (List.range n).map fun a => (w, a)
    let domF : List (ℕ × ℕ) :=
      (List.range m).flatMap fun i =>
        let nd := I.nodes.getD i (0, [])
        let isRoot := i + 1 == m
        let zeroOpt : List (ℕ × ℕ) := if isRoot then [] else [(k + i, 0)]
        let actDom : List (ℕ × ℕ) :=
          if nd.1 == 1 then (List.range nd.2.length).map fun j => (k + i, j + 1)
          else [(k + i, 1)]
        zeroOpt ++ actDom
    let conWW : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
      (List.range k).flatMap fun w₁ =>
        ((List.range k).filter (· != w₁)).flatMap fun w₂ =>
          (List.range n).flatMap fun a =>
            ((List.range n).filter (· != a)).map fun b => ((w₁, w₂), (a, b))
    let conTree : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
      (List.range m).flatMap fun i =>
        let nd := I.nodes.getD i (0, [])
        if nd.1 == 0 then
          nd.2.flatMap fun c =>
            let cnd := I.nodes.getD c (0, [])
            let cmax := if cnd.1 == 1 then cnd.2.length + 1 else 2
            ((List.range cmax).map fun cv => ((k + i, k + c), (0, cv))) ++
            ((List.range cmax).filter (· != 0)).map fun cv => ((k + i, k + c), (1, cv))
        else if nd.1 == 1 then
          (List.range nd.2.length).flatMap fun j =>
            let c := nd.2.getD j 0
            let cnd := I.nodes.getD c (0, [])
            let cmax := if cnd.1 == 1 then cnd.2.length + 1 else 2
            (List.range (nd.2.length + 1)).flatMap fun pv =>
              ((List.range cmax).filter fun cv => pv != j + 1 || cv != 0).map fun cv =>
                ((k + i, k + c), (pv, cv))
        else []
    let conLit : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
      ((List.range m).filter fun i => decide (3 ≤ (I.nodes.getD i (0, [])).1)).flatMap fun i =>
        let v := ((I.nodes.getD i (0, [])).1 - 3) / 2
        (List.range k).flatMap fun w =>
          ((List.range n).map fun a => ((k + i, w), (0, a))) ++
          ((List.range n).filter (· != v)).map fun a => ((k + i, w), (1, a))
    { graph := ⟨List.range (k + m), cliqueEdges ++ treeEdges ++ litEdges⟩
      domains := domW ++ domF
      constraints := conWW ++ conTree ++ conLit }

/-- Parameter bound: `graphFeedbackVertexNum (antiFormulaToBinCSP I).graph ≤ I.weight + 1`. -/
theorem antiFormulaToBinCSP_fvs_le (I : FormulaSATInstance) :
    graphFeedbackVertexNum (antiFormulaToBinCSP I).graph ≤ I.weight + 1 := by
  dsimp only [antiFormulaToBinCSP]
  split_ifs with hbad
  · -- `unsatBinCSP` has 1 vertex `{0}`, so FVS ≤ 1
    have h1 := feedbackVertexNum_toNat_le_modToDepthForestNum 1 unsatBinCSP.graph.induced
    have h2 : modToDepthForestNum 1 unsatBinCSP.graph.induced ≤ 1 := by
      rw [modToDepthForestNum_le_iff]
      refine ⟨Set.univ, ?_, isModToDepthForest_univ 1 _⟩
      rw [Set.ncard_univ, Nat.card_eq_fintype_card]
      have : Fintype.card {v : ℕ // v ∈ ([0] : List ℕ)} = 1 := by
        rw [Fintype.card_eq_one_iff]
        exact ⟨⟨0, by simp⟩, fun ⟨x, hx⟩ => Subtype.ext (by simpa using hx)⟩
      exact le_of_eq this
    change unsatBinCSP.graph.induced.feedbackVertexNum.toNat ≤ I.weight + 1
    omega
  · simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or, not_lt] at hbad
    have hchk : checkFormulaTree I.nodes = true := by
      cases h : checkFormulaTree I.nodes <;> simp_all
    have ht : IsFormulaTree I.nodes := (checkFormulaTree_eq_true_iff I.nodes).1 hchk
    have hle : I.weight ≤ I.numVars := hbad.2
    have hk : min I.numVars I.weight = I.weight := Nat.min_eq_right hle
    simp only [hk]
    set k := I.weight
    set m := I.nodes.length
    set G : Cslib.Complexity.Graph :=
      ⟨List.range (k + m),
        ((List.range k).flatMap fun w₁ =>
          ((List.range k).filter (· != w₁)).map fun w₂ => (w₁, w₂)) ++
        ((List.range m).flatMap fun i =>
          let nd := I.nodes.getD i (0, [])
          if nd.1 == 0 || nd.1 == 1 then nd.2.map fun c => (k + i, k + c) else []) ++
        (((List.range m).filter fun i => decide (3 ≤ (I.nodes.getD i (0, [])).1)).flatMap fun i =>
          (List.range k).map fun w => (k + i, w))⟩
    -- Use `feedbackVertexNum_toNat_le_modToDepthForestNum m` with `W = {v | v < k}`
    refine (feedbackVertexNum_toNat_le_modToDepthForestNum m G.induced).trans ?_
    rw [modToDepthForestNum_le_iff]
    let W : Set {v : ℕ // v ∈ G.vertices} := {v | v.val < k}
    refine ⟨W, ?_, ?_⟩
    · have hcard : W.ncard ≤ k := by
        have hsub : W ⊆ Set.range (fun i : Fin k => (⟨i.val, List.mem_range.2 (by omega)⟩ :
            {v : ℕ // v ∈ G.vertices})) := by
          rintro ⟨v, hv⟩ hvk; exact ⟨⟨v, hvk⟩, rfl⟩
        calc W.ncard
            ≤ (Set.range (fun i : Fin k => (⟨i.val, List.mem_range.2 (by omega)⟩ :
                {v : ℕ // v ∈ G.vertices}))).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
          _ ≤ (Set.univ : Set (Fin k)).ncard := by
              rw [← Set.image_univ]; exact Set.ncard_image_le (Set.toFinite _)
          _ = k := by rw [Set.ncard_univ, Nat.card_fin]
      omega
    · -- In `G - W`, every vertex `k + c` has at most one parent `k + i` (with `c < i < m`)
      have hWc : ∀ u : (Wᶜ : Set {v : ℕ // v ∈ G.vertices}),
          k ≤ u.val.val ∧ u.val.val - k < m := by
        intro u
        have h1 : u.val.val < k + m := List.mem_range.1 u.val.property
        have h2 : ¬(u.val.val < k) := u.property
        omega
      have huniq_par : ∀ c i₁ i₂ (hi₁ : i₁ < m) (hi₂ : i₂ < m),
          c ∈ (I.nodes[i₁]'hi₁).2 → c ∈ (I.nodes[i₂]'hi₂).2 → i₁ = i₂ :=
        fun c i₁ i₂ hi₁ hi₂ h1 h2 =>
          (fanOut_le_one_iff I.nodes c).1 (ht.2.1 c (lt_trans (ht.1 i₁ hi₁ c h1) hi₁))
            i₁ i₂ hi₁ hi₂ h1 h2
      classical
      let isPar : ℕ → ℕ → Prop := fun i c =>
        ∃ hi : i < m, ((I.nodes[i]'hi).1 = 0 ∨ (I.nodes[i]'hi).1 = 1) ∧ c ∈ (I.nodes[i]'hi).2
      let par : (Wᶜ : Set {v : ℕ // v ∈ G.vertices}) →
          (Wᶜ : Set {v : ℕ // v ∈ G.vertices}) := fun u =>
        let c := u.val.val - k
        if h : ∃ i, isPar i c then
          let i := Classical.choose h
          have hi : i < m := (Classical.choose_spec h).1
          ⟨⟨k + i, List.mem_range.2 (by omega)⟩, by change ¬(k + i < k); omega⟩
        else u
      have hpar_spec : ∀ u v : (Wᶜ : Set {v : ℕ // v ∈ G.vertices}),
          (par u = v ∧ u ≠ v) ↔ isPar (v.val.val - k) (u.val.val - k) := by
        intro u v
        have hu := hWc u; have hv := hWc v
        constructor
        · rintro ⟨hpeq, hne⟩
          by_cases hex : ∃ i, isPar i (u.val.val - k)
          · have hsp := Classical.choose_spec hex
            have hv_val : v.val.val = k + Classical.choose hex := by
              have := congrArg (fun z => z.val.val) hpeq
              simp only [par, hex, ↓reduceDIte] at this
              exact this.symm
            have hidx_eq : v.val.val - k = Classical.choose hex := by omega
            rwa [hidx_eq]
          · exfalso; apply hne
            simp only [par, hex, ↓reduceDIte] at hpeq; exact hpeq
        · intro hpi
          have hex : ∃ i, isPar i (u.val.val - k) := ⟨v.val.val - k, hpi⟩
          have hsp := Classical.choose_spec hex
          have heq_i : Classical.choose hex = v.val.val - k :=
            huniq_par (u.val.val - k) (Classical.choose hex) (v.val.val - k)
              hsp.1 hpi.1 hsp.2.2 hpi.2.2
          have hlt_cu : u.val.val - k < v.val.val - k := ht.1 (v.val.val - k) hpi.1 _ hpi.2.2
          constructor
          · apply Subtype.ext; apply Subtype.ext
            simp only [par, hex, ↓reduceDIte, heq_i]; omega
          · intro heq; have := congrArg (fun z => z.val.val) heq; omega
      have hpar_step : ∀ u : (Wᶜ : Set {v : ℕ // v ∈ G.vertices}),
          par u = u ∨ u.val.val - k < (par u).val.val - k := by
        intro u
        by_cases hfix : par u = u
        · exact Or.inl hfix
        · right
          have hpi := (hpar_spec u (par u)).1 ⟨rfl, fun h => hfix h.symm⟩
          exact ht.1 _ hpi.1 _ hpi.2.2
      have hreach_aux : ∀ s (u : (Wᶜ : Set {v : ℕ // v ∈ G.vertices})),
          m - 1 - (u.val.val - k) ≤ s →
          ∃ t ≤ s, par (par^[t] u) = par^[t] u := by
        intro s
        induction s with
        | zero =>
          intro u h0
          rcases hpar_step u with hfix | hinc
          · exact ⟨0, le_refl 0, hfix⟩
          · have h1 := (hWc (par u)).2; omega
        | succ s ih =>
          intro u hs
          rcases hpar_step u with hfix | hinc
          · exact ⟨0, Nat.zero_le _, hfix⟩
          · obtain ⟨t, ht', hfix⟩ := ih (par u) (by omega)
            refine ⟨t + 1, by omega, ?_⟩
            simpa [Function.iterate_succ_apply] using hfix
      let F : RootedForest (Wᶜ : Set {v : ℕ // v ∈ G.vertices}) :=
        { parent := par
          depthBound := m
          reachesRoot := fun u => by
            have hu := hWc u
            obtain ⟨t, ht', hfix⟩ := hreach_aux (m - 1) u (by omega)
            exact ⟨t, by omega, hfix⟩ }
      refine ⟨F, le_refl m, ?_⟩
      ext u v
      simp only [SimpleGraph.induce_adj, Cslib.Complexity.Graph.induced,
        Cslib.Complexity.Graph.toSimpleGraph_adj, RootedForest.toSimpleGraph_adj, F]
      have hu := hWc u; have hv := hWc v
      have hne_iff : u.val.val ≠ v.val.val ↔ u ≠ v := by
        constructor
        · intro h heq; exact h (congrArg (fun z => z.val.val) heq)
        · intro h heq; exact h (Subtype.ext (Subtype.ext heq))
      rw [hne_iff]
      refine and_congr_right fun hne => ?_
      have hedge_iff : ∀ a b : (Wᶜ : Set {v : ℕ // v ∈ G.vertices}),
          (a.val.val, b.val.val) ∈ G.edges ↔ isPar (a.val.val - k) (b.val.val - k) := by
        intro a b
        have ha := hWc a; have hb := hWc b
        constructor
        · intro hedge
          rcases List.mem_append.1 hedge with h1 | h3
          · rcases List.mem_append.1 h1 with h1a | h2
            · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
                Prod.mk.injEq] at h1a
              obtain ⟨w₁, hw₁, _, _, heq1, _⟩ := h1a; omega
            · simp only [List.mem_flatMap, List.mem_range] at h2
              obtain ⟨i, hi, h2'⟩ := h2
              split_ifs at h2' with h01
              · simp only [List.mem_map, Prod.mk.injEq] at h2'
                obtain ⟨c, hc, heqa, heqb⟩ := h2'
                have hi_eq : a.val.val - k = i := by omega
                have hc_eq : b.val.val - k = c := by omega
                rw [hi_eq, hc_eq]
                rw [List.getD_eq_getElem _ _ hi] at h01 hc
                simp only [Bool.or_eq_true, beq_iff_eq] at h01
                exact ⟨hi, h01, hc⟩
              · simp at h2'
          · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
              Prod.mk.injEq] at h3
            obtain ⟨_, _, w, hw, _, heqb⟩ := h3; omega
        · rintro ⟨hi, h01, hc⟩
          apply List.mem_append_left; apply List.mem_append_right
          simp only [List.mem_flatMap, List.mem_range]
          refine ⟨a.val.val - k, hi, ?_⟩
          have hcond : ((I.nodes.getD (a.val.val - k) (0, [])).1 == 0 ||
              (I.nodes.getD (a.val.val - k) (0, [])).1 == 1) = true := by
            rw [List.getD_eq_getElem _ _ hi]
            simp only [Bool.or_eq_true, beq_iff_eq]; exact h01
          simp only [hcond, ↓reduceIte, List.mem_map, Prod.mk.injEq]
          refine ⟨b.val.val - k, ?_, by omega, by omega⟩
          rw [List.getD_eq_getElem _ _ hi]; exact hc
      rw [hedge_iff u v, hedge_iff v u, ← hpar_spec v u, ← hpar_spec u v]
      constructor
      · rintro (⟨h1, _⟩ | ⟨h2, _⟩)
        · exact Or.inr h1
        · exact Or.inl h2
      · rintro (h1 | h2)
        · exact Or.inr ⟨h1, hne⟩
        · exact Or.inl ⟨h2, hne.symm⟩

/-! ### Correctness (`I ∈ WeightedAntiMonotoneSAT ↔ antiFormulaToBinCSP I ∈ BinCSP`) -/

theorem antiFormulaToBinCSP_mem_iff (I : FormulaSATInstance) :
    I ∈ WeightedAntiMonotoneSAT ↔ antiFormulaToBinCSP I ∈ BinCSP := by
  dsimp only [antiFormulaToBinCSP]
  split_ifs with hbad
  · simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hbad
    constructor
    · rintro ⟨ht, hAM, x, hwx, _⟩
      rcases hbad with (h1 | h2) | h3
      · rw [(checkFormulaTree_eq_true_iff I.nodes).2 ht] at h1; exact Bool.noConfusion h1
      · rw [(checkAntiMono_eq_true_iff I.nodes).2 hAM] at h2; exact Bool.noConfusion h2
      · have hcard := Cslib.BitString.weight_le x; rw [Fintype.card_fin] at hcard; omega
    · exact fun h => (unsatBinCSP_not_mem h).elim
  · simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or, not_lt] at hbad
    have hchk : checkFormulaTree I.nodes = true := by
      cases h : checkFormulaTree I.nodes <;> simp_all
    have hchkAM : checkAntiMono I.nodes = true := by
      cases h : checkAntiMono I.nodes <;> simp_all
    have ht : IsFormulaTree I.nodes := (checkFormulaTree_eq_true_iff I.nodes).1 hchk
    have hAM : IsAntiMonotoneFormula I.nodes := (checkAntiMono_eq_true_iff I.nodes).1 hchkAM
    have hle : I.weight ≤ I.numVars := hbad.2
    have hk : min I.numVars I.weight = I.weight := Nat.min_eq_right hle
    simp only [hk]
    set k := I.weight
    set n := I.numVars
    set m := I.nodes.length
    simp only [WeightedAntiMonotoneSAT_eq, Set.mem_ofPred_eq, ht, hAM, true_and]
    constructor
    · rintro ⟨x, hwx, hev⟩
      -- Enumerate the `k` true variables of `x`
      let S : Finset ℕ := (Finset.univ.filter fun i : Fin n => x i = true).map
        ⟨Fin.val, Fin.val_injective⟩
      have hScard : S.card = k := by
        rw [Finset.card_map]; simpa [Cslib.BitString.weight] using hwx
      let L := S.sort (· ≤ ·)
      have hLlen : L.length = k := by rw [Finset.length_sort, hScard]
      have hLnodup : L.Nodup := S.sort_nodup (· ≤ ·)
      have hLmem : ∀ w < k, L.getD w 0 < n ∧ bitAssign x (L.getD w 0) = true := by
        intro w hw
        have hwL : w < L.length := by rw [hLlen]; exact hw
        have hmem : L[w]'hwL ∈ S := (Finset.mem_sort _).1 (List.getElem_mem hwL)
        obtain ⟨i, hiT, hi⟩ := Finset.mem_map.1 hmem
        rw [List.getD_eq_getElem _ _ hwL, ← hi]
        have hilt : i.val < I.numVars := i.isLt
        exact ⟨hilt, by simp [bitAssign_eq, hilt, (Finset.mem_filter.1 hiT).2]⟩
      have hL_inj : ∀ w₁ < k, ∀ w₂ < k, w₁ ≠ w₂ → L.getD w₁ 0 ≠ L.getD w₂ 0 := by
        intro w₁ hw₁ w₂ hw₂ hne heq
        have hw₁L : w₁ < L.length := by rw [hLlen]; exact hw₁
        have hw₂L : w₂ < L.length := by rw [hLlen]; exact hw₂
        rw [List.getD_eq_getElem _ _ hw₁L, List.getD_eq_getElem _ _ hw₂L] at heq
        exact hne ((List.Nodup.getElem_inj_iff hLnodup).1 heq)
      let ev := evalFormulaNodes I.nodes (bitAssign x)
      classical
      have hex_node : ∀ i, ∃ val : ℕ,
          (i < m →
            let nd := I.nodes.getD i (0, [])
            (ev.getD i false = false → val = 0) ∧
            (ev.getD i false = true →
              (nd.1 = 1 → ∃ j < nd.2.length, val = j + 1 ∧ ev.getD (nd.2.getD j 0) false = true) ∧
              (nd.1 ≠ 1 → val = 1))) := by
        intro i
        by_cases hi : i < m
        · by_cases hevi : ev.getD i false = true
          · rw [evalFormulaNodes_getD_topo ht.1 (bitAssign x) hi] at hevi
            by_cases htag1 : (I.nodes[i]'hi).1 = 1
            · simp only [htag1, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
                beq_self_eq_true, List.any_eq_true] at hevi
              obtain ⟨c, hc, hce⟩ := hevi
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hc
              refine ⟨j + 1, fun _ => ⟨fun hf => by
                rw [evalFormulaNodes_getD_topo ht.1 (bitAssign x) hi] at hf
                simp only [htag1, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
                  beq_self_eq_true, List.any_eq_false] at hf
                have := hf _ (List.getElem_mem hj); rw [hce] at this; exact (this rfl).elim,
                fun _ => ⟨fun _ => ?_, fun hne => by
                  rw [List.getD_eq_getElem _ _ hi] at hne; exact (hne htag1).elim⟩⟩⟩
              rw [List.getD_eq_getElem _ _ hi]
              refine ⟨j, hj, rfl, ?_⟩
              rw [List.getD_eq_getElem _ _ hj]; exact hce
            · refine ⟨1, fun _ => ⟨fun hf => by
                rw [evalFormulaNodes_getD_topo ht.1 (bitAssign x) hi] at hf
                rw [hevi] at hf; exact Bool.noConfusion hf,
                fun _ => ⟨fun h1 => by
                  rw [List.getD_eq_getElem _ _ hi] at h1; exact (htag1 h1).elim,
                  fun _ => rfl⟩⟩⟩
          · have hfalse : ev.getD i false = false := Bool.eq_false_iff.2 hevi
            exact ⟨0, fun _ => ⟨fun _ => rfl, fun ht' => by
              rw [hfalse] at ht'; exact Bool.noConfusion ht'⟩⟩
        · exact ⟨0, fun h => (hi h).elim⟩
      choose valF hvalF using hex_node
      have hvalF_bound : ∀ i < m,
          let nd := I.nodes.getD i (0, [])
          valF i < (if nd.1 == 1 then nd.2.length + 1 else 2) := by
        intro i hi
        dsimp only
        obtain ⟨h0, h1⟩ := hvalF i hi
        by_cases hevi : ev.getD i false = true
        · obtain ⟨hor, hne⟩ := h1 hevi
          by_cases ht1 : (I.nodes.getD i (0, [])).1 = 1
          · obtain ⟨j, hj, hveq, _⟩ := hor ht1
            simp only [ht1, beq_self_eq_true, ↓reduceIte, hveq]; omega
          · simp only [beq_eq_false_iff_ne.2 ht1, Bool.false_eq_true, ↓reduceIte, hne ht1]; omega
        · rw [h0 (Bool.eq_false_iff.2 hevi)]; split_ifs <;> omega
      let η : ℕ → ℕ := fun u => if u < k then L.getD u 0 else valF (u - k)
      refine ⟨η, ?_, ?_⟩
      · intro u hu
        have hu_lt : u < k + m := List.mem_range.1 hu
        by_cases huk : u < k
        · apply List.mem_append_left
          simp only [List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq, η, huk,
            ↓reduceIte]
          exact ⟨u, huk, L.getD u 0, (hLmem u huk).1, rfl, rfl⟩
        · apply List.mem_append_right
          have hi : u - k < m := by omega
          simp only [List.mem_flatMap, List.mem_range, η, huk, ↓reduceIte]
          refine ⟨u - k, hi, ?_⟩
          obtain ⟨h0, h1⟩ := hvalF (u - k) hi
          by_cases hevi : ev.getD (u - k) false = true
          · apply List.mem_append_right
            obtain ⟨hor, hne⟩ := h1 hevi
            by_cases ht1 : (I.nodes.getD (u - k) (0, [])).1 = 1
            · obtain ⟨j, hj, hveq, _⟩ := hor ht1
              simp only [ht1, beq_self_eq_true, ↓reduceIte, List.mem_map, List.mem_range,
                Prod.mk.injEq]
              exact ⟨j, hj, Nat.add_sub_of_le (Nat.le_of_not_lt huk), hveq.symm⟩
            · simp only [beq_eq_false_iff_ne.2 ht1, Bool.false_eq_true, ↓reduceIte, hne ht1,
                List.mem_singleton, Prod.mk.injEq]
              exact ⟨(Nat.add_sub_of_le (Nat.le_of_not_lt huk)).symm, trivial⟩
          · have hfalse : ev.getD (u - k) false = false := Bool.eq_false_iff.2 hevi
            have hnotRoot : (u - k + 1 == m) = false := by
              rw [beq_eq_false_iff_ne]
              intro hrt
              have hmne : I.nodes.isEmpty = false := by
                rw [List.isEmpty_eq_false_iff]; intro h; simp [m, h] at hi
              have hroot_true : ev.getD (m - 1) false = true := by
                simpa [evalFormulaTree_eq, hmne, ev, m] using hev
              have heq_idx : u - k = m - 1 := by omega
              rw [heq_idx, hroot_true] at hfalse; exact Bool.noConfusion hfalse
            apply List.mem_append_left
            simp only [hnotRoot, Bool.false_eq_true, ↓reduceIte, h0 hfalse,
              List.mem_singleton, Prod.mk.injEq]
            exact ⟨(Nat.add_sub_of_le (Nat.le_of_not_lt huk)).symm, trivial⟩
      · have hcon_dir : ∀ u v,
            (u, v) ∈ ((List.range k).flatMap fun w₁ =>
              ((List.range k).filter (· != w₁)).map fun w₂ => (w₁, w₂)) ++
              ((List.range m).flatMap fun i =>
                let nd := I.nodes.getD i (0, [])
                if nd.1 == 0 || nd.1 == 1 then nd.2.map fun c => (k + i, k + c) else []) ++
              (((List.range m).filter fun i => decide (3 ≤ (I.nodes.getD i (0, [])).1)).flatMap
                fun i => (List.range k).map fun w => (k + i, w)) →
            ((u, v), (η u, η v)) ∈
              ((List.range k).flatMap fun w₁ =>
                ((List.range k).filter (· != w₁)).flatMap fun w₂ =>
                  (List.range n).flatMap fun a =>
                    ((List.range n).filter (· != a)).map fun b => ((w₁, w₂), (a, b))) ++
              ((List.range m).flatMap fun i =>
                let nd := I.nodes.getD i (0, [])
                if nd.1 == 0 then
                  nd.2.flatMap fun c =>
                    let cnd := I.nodes.getD c (0, [])
                    let cmax := if cnd.1 == 1 then cnd.2.length + 1 else 2
                    ((List.range cmax).map fun cv => ((k + i, k + c), (0, cv))) ++
                    ((List.range cmax).filter (· != 0)).map fun cv => ((k + i, k + c), (1, cv))
                else if nd.1 == 1 then
                  (List.range nd.2.length).flatMap fun j =>
                    let c := nd.2.getD j 0
                    let cnd := I.nodes.getD c (0, [])
                    let cmax := if cnd.1 == 1 then cnd.2.length + 1 else 2
                    (List.range (nd.2.length + 1)).flatMap fun pv =>
                      ((List.range cmax).filter fun cv => pv != j + 1 || cv != 0).map fun cv =>
                        ((k + i, k + c), (pv, cv))
                else []) ++
              (((List.range m).filter fun i => decide (3 ≤ (I.nodes.getD i (0, [])).1)).flatMap
                fun i =>
                  let v := ((I.nodes.getD i (0, [])).1 - 3) / 2
                  (List.range k).flatMap fun w =>
                    ((List.range n).map fun a => ((k + i, w), (0, a))) ++
                    ((List.range n).filter (· != v)).map fun a => ((k + i, w), (1, a))) := by
          intro u v hedge
          rcases List.mem_append.1 hedge with h1 | h3
          · rcases List.mem_append.1 h1 with h1a | h2
            · -- Clique edge
              simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
                bne_iff_ne, Prod.mk.injEq] at h1a
              obtain ⟨w₁, hw₁, w₂, ⟨hw₂, hne12⟩, rfl, rfl⟩ := h1a
              apply List.mem_append_left; apply List.mem_append_left
              simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
                bne_iff_ne, Prod.mk.injEq, η, hw₁, hw₂, ↓reduceIte]
              exact ⟨w₁, hw₁, w₂, ⟨hw₂, hne12⟩, L.getD w₁ 0, (hLmem w₁ hw₁).1,
                L.getD w₂ 0, ⟨(hLmem w₂ hw₂).1, Ne.symm (hL_inj w₁ hw₁ w₂ hw₂ hne12.symm)⟩,
                ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
            · -- Tree edge `(k + i, k + c)`
              simp only [List.mem_flatMap, List.mem_range] at h2
              obtain ⟨i, hi, h2'⟩ := h2
              split_ifs at h2' with h01
              · simp only [List.mem_map, Prod.mk.injEq] at h2'
                obtain ⟨c, hc, rfl, rfl⟩ := h2'
                have hc_lt : c < m := lt_trans (ht.1 i hi c (by
                  rw [List.getD_eq_getElem _ _ hi] at hc; exact hc)) hi
                have hcb := hvalF_bound c hc_lt
                apply List.mem_append_left; apply List.mem_append_right
                simp only [List.mem_flatMap, List.mem_range, η,
                  show ¬(k + i < k) by omega, show ¬(k + c < k) by omega, ↓reduceIte,
                  Nat.add_sub_cancel_left]
                refine ⟨i, hi, ?_⟩
                simp only [Bool.or_eq_true, beq_iff_eq] at h01
                rcases h01 with ht0 | ht1
                · simp only [ht0, beq_self_eq_true, ↓reduceIte, List.mem_flatMap]
                  refine ⟨c, hc, ?_⟩
                  by_cases hevi : ev.getD i false = true
                  · apply List.mem_append_right
                    have hval_i : valF i = 1 := (hvalF i hi).2 hevi |>.2 (by omega)
                    have hce : ev.getD c false = true := by
                      rw [evalFormulaNodes_getD_topo ht.1 (bitAssign x) hi] at hevi
                      rw [List.getD_eq_getElem _ _ hi] at ht0 hc
                      simp only [ht0, beq_self_eq_true, ↓reduceIte, List.all_eq_true] at hevi
                      exact hevi c hc
                    have hvc_ne0 : valF c ≠ 0 := by
                      obtain ⟨hor, hne⟩ := (hvalF c hc_lt).2 hce
                      by_cases hct1 : (I.nodes.getD c (0, [])).1 = 1
                      · obtain ⟨j, _, hveq, _⟩ := hor hct1; omega
                      · rw [hne hct1]; omega
                    simp only [List.mem_map, List.mem_filter, List.mem_range, bne_iff_ne,
                      Prod.mk.injEq, true_and]
                    exact ⟨valF c, ⟨hcb, hvc_ne0⟩, hval_i.symm, rfl⟩
                  · apply List.mem_append_left
                    have hval_i : valF i = 0 := (hvalF i hi).1 (Bool.eq_false_iff.2 hevi)
                    simp only [List.mem_map, List.mem_range, Prod.mk.injEq, true_and]
                    exact ⟨valF c, hcb, hval_i.symm, rfl⟩
                · simp only [ht1, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
                    beq_self_eq_true, List.mem_flatMap, List.mem_range]
                  obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.1 hc
                  have hbi : valF i < (I.nodes.getD i (0, [])).2.length + 1 := by
                    have hbi' := hvalF_bound i hi
                    dsimp only at hbi'
                    simpa only [ht1, beq_self_eq_true, ↓reduceIte] using hbi'
                  refine ⟨j, hj, valF i, hbi, ?_⟩
                  simp only [List.mem_map, List.mem_filter, List.mem_range, Bool.or_eq_true,
                    bne_iff_ne, Prod.mk.injEq, List.getD_eq_getElem _ _ hj, hjeq, true_and]
                  refine ⟨valF c, ⟨hcb, ?_⟩, rfl⟩
                  by_cases hact : valF i = j + 1
                  · right
                    have hevi : ev.getD i false = true := by
                      by_contra hnf
                      have := (hvalF i hi).1 (Bool.eq_false_iff.2 hnf); omega
                    obtain ⟨j', hj', hveq, hce'⟩ := ((hvalF i hi).2 hevi).1 ht1
                    have hjeq' : j' = j := by omega
                    subst hjeq'
                    rw [List.getD_eq_getElem _ _ hj', hjeq] at hce'
                    obtain ⟨hor, hne⟩ := (hvalF c hc_lt).2 hce'
                    by_cases hct1 : (I.nodes.getD c (0, [])).1 = 1
                    · obtain ⟨j2, _, hveq2, _⟩ := hor hct1; omega
                    · rw [hne hct1]; omega
                  · left; exact hact
              · simp at h2'
          · -- Literal edge `(k + i, w)`
            simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
              decide_eq_true_eq, Prod.mk.injEq] at h3
            obtain ⟨i, ⟨hi, hge3⟩, w, hw, rfl, rfl⟩ := h3
            apply List.mem_append_right
            simp only [List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq,
              η, show ¬(k + i < k) by omega, hw, ↓reduceIte, Nat.add_sub_cancel_left]
            refine ⟨i, ⟨hi, hge3⟩, w, hw, ?_⟩
            by_cases hevi : ev.getD i false = true
            · apply List.mem_append_right
              have hval_i : valF i = 1 := (hvalF i hi).2 hevi |>.2 (by omega)
              have hne_v : L.getD w 0 ≠ ((I.nodes.getD i (0, [])).1 - 3) / 2 := by
                intro heq
                rw [evalFormulaNodes_getD_topo ht.1 (bitAssign x) hi] at hevi
                have hnd_am := hAM (I.nodes[i]'hi) (List.getElem_mem hi)
                rw [List.getD_eq_getElem _ _ hi] at hge3 heq
                have hpar : ((I.nodes[i]'hi).1 - 3) % 2 = 0 := by omega
                have h0f : ((I.nodes[i]'hi).1 == 0) = false := beq_false_of_ne (by omega)
                have h1f : ((I.nodes[i]'hi).1 == 1) = false := beq_false_of_ne (by omega)
                have h2f : ((I.nodes[i]'hi).1 == 2) = false := beq_false_of_ne (by omega)
                simp only [h0f, h1f, h2f, hpar, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
                  Bool.not_eq_true'] at hevi
                rw [← heq, (hLmem w hw).2] at hevi; exact Bool.noConfusion hevi
              simp only [List.mem_map, List.mem_filter, List.mem_range, bne_iff_ne, Prod.mk.injEq,
                true_and]
              exact ⟨L.getD w 0, ⟨(hLmem w hw).1, hne_v⟩, hval_i.symm, rfl⟩
            · apply List.mem_append_left
              have hval_i : valF i = 0 := (hvalF i hi).1 (Bool.eq_false_iff.2 hevi)
              simp only [List.mem_map, List.mem_range, Prod.mk.injEq, true_and]
              exact ⟨L.getD w 0, (hLmem w hw).1, hval_i.symm, rfl⟩
        intro u _ v _ huv
        rw [Graph.toSimpleGraph_adj] at huv
        obtain ⟨_, hedge | hedge⟩ := huv
        · exact Or.inl (hcon_dir u v hedge)
        · exact Or.inr (hcon_dir v u hedge)
    · -- Backward direction
      rintro ⟨η, hdom, hcon⟩
      have hdomW : ∀ w < k, η w < n := by
        intro w hw
        have hm := hdom w (List.mem_range.2 (by omega))
        rcases List.mem_append.1 hm with h1 | h2
        · simp only [List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq] at h1
          obtain ⟨_, _, a, ha, _, rfl⟩ := h1; exact ha
        · simp only [List.mem_flatMap, List.mem_range] at h2
          obtain ⟨i, _, h2'⟩ := h2
          rcases List.mem_append.1 h2' with h2a | h2b
          · split_ifs at h2a
            · simp at h2a
            · simp only [List.mem_singleton, Prod.mk.injEq] at h2a; omega
          · split_ifs at h2b
            · simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at h2b
              obtain ⟨_, _, heq, _⟩ := h2b; omega
            · simp only [List.mem_singleton, Prod.mk.injEq] at h2b; omega
      have hdomF : ∀ i < m,
          let nd := I.nodes.getD i (0, [])
          (i + 1 = m → η (k + i) ≠ 0) ∧
          (nd.1 = 1 → η (k + i) ≤ nd.2.length) ∧
          (nd.1 ≠ 1 → η (k + i) = 0 ∨ η (k + i) = 1) := by
        intro i hi
        have hm := hdom (k + i) (List.mem_range.2 (by omega))
        rcases List.mem_append.1 hm with h1 | h2
        · simp only [List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq] at h1
          obtain ⟨w, hw, _, _, heq, _⟩ := h1; omega
        · simp only [List.mem_flatMap, List.mem_range] at h2
          obtain ⟨i', _, h2'⟩ := h2
          rcases List.mem_append.1 h2' with h2a | h2b
          · split_ifs at h2a with hrt
            · simp at h2a
            · simp only [List.mem_singleton, Prod.mk.injEq] at h2a
              have hi_eq : i' = i := by omega
              subst hi_eq
              simp only [beq_iff_eq] at hrt
              exact ⟨fun h => (hrt h).elim, fun _ => by omega, fun _ => Or.inl h2a.2⟩
          · split_ifs at h2b with ht1
            · simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at h2b
              obtain ⟨j, hj, heq1, heq2⟩ := h2b
              have hi_eq : i' = i := by omega
              subst hi_eq
              simp only [beq_iff_eq] at ht1
              exact ⟨fun _ => by omega, fun _ => by omega, fun hne => (hne ht1).elim⟩
            · simp only [List.mem_singleton, Prod.mk.injEq] at h2b
              have hi_eq : i' = i := by omega
              subst hi_eq
              simp only [beq_iff_eq] at ht1
              exact ⟨fun _ => by omega, fun h => (ht1 h).elim, fun _ => Or.inr h2b.2⟩
      have hnot_ww : ∀ a b va vb, ¬(a < k ∧ b < k) →
          ((a, b), (va, vb)) ∉ (List.range k).flatMap fun w₁ =>
            ((List.range k).filter (· != w₁)).flatMap fun w₂ =>
              (List.range n).flatMap fun a' =>
                ((List.range n).filter (· != a')).map fun b' => ((w₁, w₂), (a', b')) := by
        intro a b va vb hnk hmem
        simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
          Prod.mk.injEq] at hmem
        obtain ⟨w₁, hw₁, w₂, ⟨hw₂, _⟩, _, _, _, _, ⟨h1, h2⟩, _⟩ := hmem
        exact hnk ⟨by omega, by omega⟩
      have hnot_tr : ∀ a b va vb, ¬(k ≤ a ∧ k ≤ b) →
          ((a, b), (va, vb)) ∉ (List.range m).flatMap fun i' =>
            let nd := I.nodes.getD i' (0, [])
            if nd.1 == 0 then nd.2.flatMap fun c =>
              let cnd := I.nodes.getD c (0, [])
              let cmax := if cnd.1 == 1 then cnd.2.length + 1 else 2
              ((List.range cmax).map fun cv => ((k + i', k + c), (0, cv))) ++
              ((List.range cmax).filter (· != 0)).map fun cv => ((k + i', k + c), (1, cv))
            else if nd.1 == 1 then (List.range nd.2.length).flatMap fun j =>
              let c := nd.2.getD j 0
              let cnd := I.nodes.getD c (0, [])
              let cmax := if cnd.1 == 1 then cnd.2.length + 1 else 2
              (List.range (nd.2.length + 1)).flatMap fun pv =>
                ((List.range cmax).filter fun cv => pv != j + 1 || cv != 0).map fun cv =>
                  ((k + i', k + c), (pv, cv))
            else [] := by
        intro a b va vb hnk hmem
        simp only [List.mem_flatMap, List.mem_range] at hmem
        obtain ⟨i', _, h2'⟩ := hmem
        split_ifs at h2'
        · simp only [List.mem_flatMap] at h2'
          obtain ⟨_, _, h2''⟩ := h2'
          rcases List.mem_append.1 h2'' with ha' | hb'
          · simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at ha'
            obtain ⟨_, _, ⟨h1, h2⟩, _⟩ := ha'; exact hnk ⟨by omega, by omega⟩
          · simp only [List.mem_map, List.mem_filter, List.mem_range, Prod.mk.injEq] at hb'
            obtain ⟨_, _, ⟨h1, h2⟩, _⟩ := hb'; exact hnk ⟨by omega, by omega⟩
        · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Prod.mk.injEq] at h2'
          obtain ⟨_, _, _, _, _, _, ⟨h1, h2⟩, _⟩ := h2'; exact hnk ⟨by omega, by omega⟩
        · simp at h2'
      have hnot_lit : ∀ a b va vb, ¬(k ≤ a ∧ b < k) →
          ((a, b), (va, vb)) ∉ ((List.range m).filter fun i' =>
            decide (3 ≤ (I.nodes.getD i' (0, [])).1)).flatMap fun i' =>
              let v := ((I.nodes.getD i' (0, [])).1 - 3) / 2
              (List.range k).flatMap fun w =>
                ((List.range n).map fun a' => ((k + i', w), (0, a'))) ++
                ((List.range n).filter (· != v)).map fun a' => ((k + i', w), (1, a')) := by
        intro a b va vb hnk hmem
        simp only [List.mem_flatMap, List.mem_filter, List.mem_range] at hmem
        obtain ⟨_, _, w, hw, h'⟩ := hmem
        rcases List.mem_append.1 h' with ha' | hb'
        · simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at ha'
          obtain ⟨_, _, ⟨h1, h2⟩, _⟩ := ha'; exact hnk ⟨by omega, by omega⟩
        · simp only [List.mem_map, List.mem_filter, List.mem_range, Prod.mk.injEq] at hb'
          obtain ⟨_, _, ⟨h1, h2⟩, _⟩ := hb'; exact hnk ⟨by omega, by omega⟩
      have hinj : ∀ w₁ < k, ∀ w₂ < k, η w₁ = η w₂ → w₁ = w₂ := by
        intro w₁ hw₁ w₂ hw₂ heq
        by_contra hne
        have hall := hcon w₁ (List.mem_range.2 (by omega)) w₂ (List.mem_range.2 (by omega)) (by
          rw [Graph.toSimpleGraph_adj]
          refine ⟨hne, Or.inl ?_⟩
          apply List.mem_append_left; apply List.mem_append_left
          simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            bne_iff_ne, Prod.mk.injEq]
          exact ⟨w₁, hw₁, w₂, ⟨hw₂, Ne.symm hne⟩, rfl, rfl⟩)
        rcases hall with h | h
        · rcases List.mem_append.1 h with h1 | h3
          · rcases List.mem_append.1 h1 with h1a | h2
            · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
                bne_iff_ne, Prod.mk.injEq] at h1a
              obtain ⟨_, _, _, _, x1, _, x2, ⟨_, hnex⟩, _, ⟨rfl, rfl⟩⟩ := h1a
              exact hnex.symm heq
            · exact hnot_tr w₁ w₂ _ _ (by omega) h2
          · exact hnot_lit w₁ w₂ _ _ (by omega) h3
        · rcases List.mem_append.1 h with h1 | h3
          · rcases List.mem_append.1 h1 with h1a | h2
            · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
                bne_iff_ne, Prod.mk.injEq] at h1a
              obtain ⟨_, _, _, _, x1, _, x2, ⟨_, hnex⟩, _, ⟨rfl, rfl⟩⟩ := h1a
              exact hnex.symm heq.symm
            · exact hnot_tr w₂ w₁ _ _ (by omega) h2
          · exact hnot_lit w₂ w₁ _ _ (by omega) h3
      classical
      let x : Cslib.BitString n := fun a => decide (∃ w < k, η w = a.val)
      have hwx : Cslib.BitString.weight x = k := by
        rw [Cslib.BitString.weight]
        let fW : Fin k → Fin n := fun w => ⟨η w.val, hdomW w.val w.isLt⟩
        have hfW : Function.Injective fW := fun a b h =>
          Fin.ext (hinj a.val a.isLt b.val b.isLt (congrArg Fin.val h))
        let embW : Fin k ↪ Fin n := ⟨fW, hfW⟩
        have hbi : (Finset.univ.filter fun a : Fin n => x a = true) =
            (Finset.univ : Finset (Fin k)).map embW := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, embW, fW,
            x, decide_eq_true_eq]
          constructor
          · rintro ⟨w, hw, hη⟩; exact ⟨⟨w, hw⟩, Fin.ext hη⟩
          · rintro ⟨w, rfl⟩; exact ⟨w.val, w.isLt, rfl⟩
        rw [hbi, Finset.card_map, Finset.card_fin]
      refine ⟨x, hwx, ?_⟩
      -- Strong induction on `i < m`: `η (k + i) ≠ 0 → ev.getD i false = true`
      have htree_edge_con : ∀ i (hi : i < m) c (hc : c ∈ (I.nodes[i]'hi).2),
          ((I.nodes[i]'hi).1 = 0 → η (k + i) = 1 → η (k + c) ≠ 0) ∧
          ((I.nodes[i]'hi).1 = 1 → ∀ j (hj : j < (I.nodes[i]'hi).2.length),
            (I.nodes[i]'hi).2[j]'hj = c → η (k + i) = j + 1 → η (k + c) ≠ 0) := by
        intro i hi c hc
        have hc_lt : c < i := ht.1 i hi c hc
        have hget_i : I.nodes.getD i (0, []) = I.nodes[i]'hi := List.getD_eq_getElem _ _ hi
        have hcon_tree : ∀ (h01 : (I.nodes[i]'hi).1 = 0 ∨ (I.nodes[i]'hi).1 = 1),
            ((k + i, k + c), (η (k + i), η (k + c))) ∈
              ((List.range m).flatMap fun i' =>
                let nd := I.nodes.getD i' (0, [])
                if nd.1 == 0 then
                  nd.2.flatMap fun c' =>
                    let cnd := I.nodes.getD c' (0, [])
                    let cmax := if cnd.1 == 1 then cnd.2.length + 1 else 2
                    ((List.range cmax).map fun cv => ((k + i', k + c'), (0, cv))) ++
                    ((List.range cmax).filter (· != 0)).map fun cv => ((k + i', k + c'), (1, cv))
                else if nd.1 == 1 then
                  (List.range nd.2.length).flatMap fun j =>
                    let c' := nd.2.getD j 0
                    let cnd := I.nodes.getD c' (0, [])
                    let cmax := if cnd.1 == 1 then cnd.2.length + 1 else 2
                    (List.range (nd.2.length + 1)).flatMap fun pv =>
                      ((List.range cmax).filter fun cv => pv != j + 1 || cv != 0).map fun cv =>
                        ((k + i', k + c'), (pv, cv))
                else []) := by
          intro h01
          have hall := hcon (k + i) (List.mem_range.2 (by omega)) (k + c)
            (List.mem_range.2 (by omega)) (by
              rw [Graph.toSimpleGraph_adj]
              refine ⟨by omega, Or.inl ?_⟩
              apply List.mem_append_left; apply List.mem_append_right
              simp only [List.mem_flatMap, List.mem_range]
              refine ⟨i, hi, ?_⟩
              have hcond : ((I.nodes.getD i (0, [])).1 == 0 ||
                  (I.nodes.getD i (0, [])).1 == 1) = true := by
                rw [hget_i]; simp only [Bool.or_eq_true, beq_iff_eq]; exact h01
              simp only [hcond, ↓reduceIte, List.mem_map, Prod.mk.injEq]
              exact ⟨c, by rwa [hget_i], trivial, rfl⟩)
          rcases hall with h | h
          · rcases List.mem_append.1 h with h1 | h3
            · rcases List.mem_append.1 h1 with h1a | h2
              · exact (hnot_ww _ _ _ _ (by omega) h1a).elim
              · exact h2
            · exact (hnot_lit _ _ _ _ (by omega) h3).elim
          · -- Impossible: `(k + c, k + i)` cannot appear in `conTree` since `c < i`
            exfalso
            rcases List.mem_append.1 h with h1 | h3
            · rcases List.mem_append.1 h1 with h1a | h2
              · exact hnot_ww _ _ _ _ (by omega) h1a
              · simp only [List.mem_flatMap, List.mem_range] at h2
                obtain ⟨i', hi', h2'⟩ := h2
                split_ifs at h2' with ht0' ht1'
                · simp only [List.mem_flatMap] at h2'
                  obtain ⟨c', hc', h2''⟩ := h2'
                  have hc'_lt : c' < i' := ht.1 i' hi' c' (by
                    rw [List.getD_eq_getElem _ _ hi'] at hc'; exact hc')
                  rcases List.mem_append.1 h2'' with ha' | hb'
                  · simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at ha'
                    obtain ⟨_, _, ⟨heq1, heq2⟩, _⟩ := ha'; omega
                  · simp only [List.mem_map, List.mem_filter, List.mem_range, Prod.mk.injEq] at hb'
                    obtain ⟨_, _, ⟨heq1, heq2⟩, _⟩ := hb'; omega
                · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
                    Prod.mk.injEq] at h2'
                  obtain ⟨j', hj', _, _, _, _, ⟨heq1, heq2⟩, _⟩ := h2'
                  have hc'_mem : (I.nodes[i']'hi').2.getD j' 0 ∈ (I.nodes[i']'hi').2 := by
                    rw [List.getD_eq_getElem _ _ hi'] at hj'
                    rw [List.getD_eq_getElem _ _ hj']; exact List.getElem_mem hj'
                  have hc'_lt : (I.nodes.getD i' (0, [])).2.getD j' 0 < i' := by
                    rw [List.getD_eq_getElem _ _ hi']; exact ht.1 i' hi' _ hc'_mem
                  omega
                · simp at h2'
            · exact hnot_lit _ _ _ _ (by omega) h3
        constructor
        · intro ht0 hact
          have hmem := hcon_tree (Or.inl ht0)
          simp only [List.mem_flatMap, List.mem_range] at hmem
          obtain ⟨i', hi', hmem'⟩ := hmem
          split_ifs at hmem' with ht0' ht1'
          · simp only [List.mem_flatMap] at hmem'
            obtain ⟨c', _, hmem''⟩ := hmem'
            rcases List.mem_append.1 hmem'' with ha' | hb'
            · simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at ha'
              obtain ⟨_, _, ⟨heq1, _⟩, ⟨heq0, _⟩⟩ := ha'
              have hi_eq : i' = i := by omega
              subst hi_eq; omega
            · simp only [List.mem_map, List.mem_filter, List.mem_range, bne_iff_ne,
                Prod.mk.injEq] at hb'
              obtain ⟨cv, ⟨_, hcv0⟩, ⟨_, heq2⟩, ⟨_, heqcv⟩⟩ := hb'
              have hc_eq : c' = c := by omega
              subst hc_eq; rw [← heqcv]; exact hcv0
          · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
              Prod.mk.injEq] at hmem'
            obtain ⟨_, _, _, _, _, _, ⟨heq1, _⟩, _⟩ := hmem'
            have hi_eq : i' = i := by omega
            subst hi_eq; rw [hget_i, ht0] at ht1'; simp at ht1'
          · simp at hmem'
        · intro ht1 j hj hjeq hact
          have hmem := hcon_tree (Or.inr ht1)
          simp only [List.mem_flatMap, List.mem_range] at hmem
          obtain ⟨i', hi', hmem'⟩ := hmem
          split_ifs at hmem' with ht0' ht1'
          · simp only [List.mem_flatMap] at hmem'
            obtain ⟨_, _, hmem''⟩ := hmem'
            rcases List.mem_append.1 hmem'' with ha' | hb'
            · simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at ha'
              obtain ⟨_, _, ⟨heq1, _⟩, _⟩ := ha'
              have hi_eq : i' = i := by omega
              subst hi_eq; rw [hget_i, ht1] at ht0'; simp at ht0'
            · simp only [List.mem_map, List.mem_filter, List.mem_range, Prod.mk.injEq] at hb'
              obtain ⟨_, _, ⟨heq1, _⟩, _⟩ := hb'
              have hi_eq : i' = i := by omega
              subst hi_eq; rw [hget_i, ht1] at ht0'; simp at ht0'
          · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
              Bool.or_eq_true, bne_iff_ne, Prod.mk.injEq] at hmem'
            obtain ⟨j', hj', pv, _, cv, ⟨_, hcond⟩, ⟨heq1, heq2⟩, ⟨heqpv, heqcv⟩⟩ := hmem'
            have hi_eq : i' = i := by omega
            subst hi_eq
            rw [hget_i] at hj' heq2
            have hc_eq : (I.nodes[i']'hi').2.getD j' 0 = c := by omega
            rw [List.getD_eq_getElem _ _ hj'] at hc_eq
            have hj_eq : j' = j :=
              (List.Nodup.getElem_inj_iff (ht.2.2 i' hi')).1 (hc_eq.trans hjeq.symm)
            subst hj_eq
            rcases hcond with hne1 | hne2
            · exact (hne1 (heqpv.trans hact)).elim
            · exact fun h0 => hne2 (heqcv.trans h0)
          · simp at hmem'
      have hind : ∀ i < m, η (k + i) ≠ 0 →
          (evalFormulaNodes I.nodes (bitAssign x)).getD i false = true := by
        intro i
        induction i using Nat.strong_induction_on with
        | ind i ih =>
          intro hi hne0
          rw [evalFormulaNodes_getD_topo ht.1 (bitAssign x) hi]
          have hget_i : I.nodes.getD i (0, []) = I.nodes[i]'hi := List.getD_eq_getElem _ _ hi
          have hnd_am := hAM (I.nodes[i]'hi) (List.getElem_mem hi)
          rcases hnd_am with ht0 | ht1 | ⟨hge3, hpar⟩
          · -- `AND` gate
            have hact : η (k + i) = 1 := by
              have h01 := (hdomF i hi).2.2 (by rw [hget_i, ht0]; omega)
              rcases h01 with h0 | h1
              · exact (hne0 h0).elim
              · exact h1
            simp only [ht0, beq_self_eq_true, ↓reduceIte, List.all_eq_true]
            intro c hc
            have hc_lt : c < i := ht.1 i hi c hc
            exact ih c hc_lt (lt_trans hc_lt hi) ((htree_edge_con i hi c hc).1 ht0 hact)
          · -- `OR` gate
            have hle_j : η (k + i) ≤ (I.nodes[i]'hi).2.length := by
              have := (hdomF i hi).2.1 (by rw [hget_i]; exact ht1)
              rwa [hget_i] at this
            have hj : η (k + i) - 1 < (I.nodes[i]'hi).2.length := by omega
            set c := (I.nodes[i]'hi).2[η (k + i) - 1]'hj
            have hc_mem : c ∈ (I.nodes[i]'hi).2 := List.getElem_mem hj
            have hc_lt : c < i := ht.1 i hi c hc_mem
            simp only [ht1, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
              beq_self_eq_true, List.any_eq_true]
            refine ⟨c, hc_mem, ih c hc_lt (lt_trans hc_lt hi) ?_⟩
            exact (htree_edge_con i hi c hc_mem).2 ht1 (η (k + i) - 1) hj rfl (by omega)
          · -- Negative literal `¬x_v`
            have hact : η (k + i) = 1 := by
              have h01 := (hdomF i hi).2.2 (by rw [hget_i]; omega)
              rcases h01 with h0 | h1
              · exact (hne0 h0).elim
              · exact h1
            have h0f : ((I.nodes[i]'hi).1 == 0) = false := beq_false_of_ne (by omega)
            have h1f : ((I.nodes[i]'hi).1 == 1) = false := beq_false_of_ne (by omega)
            have h2f : ((I.nodes[i]'hi).1 == 2) = false := beq_false_of_ne (by omega)
            simp only [h0f, h1f, h2f, hpar, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
              Bool.not_eq_true']
            set v := ((I.nodes[i]'hi).1 - 3) / 2
            by_cases hvn : v < n
            · simp only [bitAssign_eq, hvn, ↓reduceDIte, x, decide_eq_false_iff_not, not_exists,
                not_and]
              intro w hw hηw
              have hall := hcon (k + i) (List.mem_range.2 (by omega)) w
                (List.mem_range.2 (by omega)) (by
                  rw [Graph.toSimpleGraph_adj]
                  refine ⟨by omega, Or.inl ?_⟩
                  apply List.mem_append_right
                  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
                    decide_eq_true_eq, Prod.mk.injEq]
                  exact ⟨i, ⟨hi, by rwa [hget_i]⟩, w, hw, rfl, rfl⟩)
              rcases hall with h | h
              · rcases List.mem_append.1 h with h1 | h3
                · rcases List.mem_append.1 h1 with h1a | h2
                  · exact (hnot_ww _ _ _ _ (by omega) h1a).elim
                  · exact (hnot_tr _ _ _ _ (by omega) h2).elim
                · simp only [List.mem_flatMap, List.mem_filter, List.mem_range] at h3
                  obtain ⟨i', _, _, _, h3'⟩ := h3
                  rcases List.mem_append.1 h3' with ha' | hb'
                  · simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at ha'
                    obtain ⟨_, _, ⟨heq1, _⟩, ⟨heq0, _⟩⟩ := ha'; omega
                  · simp only [List.mem_map, List.mem_filter, List.mem_range, bne_iff_ne,
                      Prod.mk.injEq] at hb'
                    obtain ⟨a, ⟨_, hnea⟩, ⟨heq1, _⟩, ⟨_, heqa⟩⟩ := hb'
                    have hi_eq : i' = i := by omega
                    subst hi_eq; rw [hget_i] at hnea; exact hnea (heqa.trans hηw)
              · rcases List.mem_append.1 h with h1 | h3
                · rcases List.mem_append.1 h1 with h1a | h2
                  · exact (hnot_ww _ _ _ _ (by omega) h1a).elim
                  · exact (hnot_tr _ _ _ _ (by omega) h2).elim
                · exact (hnot_lit _ _ _ _ (by omega) h3).elim
            · simp [bitAssign_eq, hvn]
      simp only [evalFormulaTree_eq]
      by_cases hemp : I.nodes.isEmpty = true
      · simp [hemp]
      · have hempf : I.nodes.isEmpty = false := Bool.eq_false_iff.2 hemp
        have hmpos : 0 < m := List.length_pos_of_ne_nil (by
          intro h; simp [h] at hempf)
        simp only [hempf, Bool.false_eq_true, ↓reduceIte]
        exact hind (m - 1) (by omega) ((hdomF (m - 1) (by omega)).1 (by omega))

/-! ### Polynomial-time computability of `checkAntiMono` and `antiFormulaToBinCSP` -/

private theorem computableInPolyTime_checkAntiMono :
    ComputableInPolyTime checkAntiMono (encList encFormulaNode) encBool := by
  unfold checkAntiMono
  refine computableInPolyTime_allWithInput ComputableInPolyTime.id' ?_
  let encP := encPair (encList encFormulaNode) encFormulaNode
  have htag : ComputableInPolyTime (fun p : List FormulaNode × FormulaNode => p.2.1) encP encNat :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hc0 := ComputableInPolyTime.const (encIn := encP) (encOut := encNat) 0
  have hc1 := ComputableInPolyTime.const (encIn := encP) (encOut := encNat) 1
  have hc2 := ComputableInPolyTime.const (encIn := encP) (encOut := encNat) 2
  have hc3 := ComputableInPolyTime.const (encIn := encP) (encOut := encNat) 3
  have hge3 : ComputableInPolyTime (fun p : List FormulaNode × FormulaNode => decide (3 ≤ p.2.1))
      encP encBool := poly_binary_le hc3 htag
  have hpar : ComputableInPolyTime (fun p : List FormulaNode × FormulaNode => (p.2.1 - 3) % 2 == 0)
      encP encBool :=
    poly_binary_beq
      (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_sub' htag hc3) hc2) hc0
  exact poly_bool_or (poly_bool_or (poly_binary_beq htag hc0) (poly_binary_beq htag hc1))
    (poly_bool_and hge3 hpar)

private theorem computableInPolyTime_antiFormulaToBinCSP :
    ComputableInPolyTime antiFormulaToBinCSP encFormulaSAT encBinCSP := by
  have hn : ComputableInPolyTime FormulaSATInstance.numVars encFormulaSAT encUnary :=
    (ComputableInDegree.fst' (ComputableInDegree.of_eq
      (f := fun I : FormulaSATInstance => (I.numVars, (I.nodes, I.weight)))
      (fun _ => rfl))).computableInPolyTime
  have hnodes : ComputableInPolyTime FormulaSATInstance.nodes encFormulaSAT
      (encList encFormulaNode) :=
    (ComputableInDegree.fst' (ComputableInDegree.snd' (ComputableInDegree.of_eq
      (f := fun I : FormulaSATInstance => (I.numVars, (I.nodes, I.weight)))
      (fun _ => rfl)))).computableInPolyTime
  have hwt : ComputableInPolyTime FormulaSATInstance.weight encFormulaSAT encNat :=
    (ComputableInDegree.snd' (ComputableInDegree.snd' (ComputableInDegree.of_eq
      (f := fun I : FormulaSATInstance => (I.numVars, (I.nodes, I.weight)))
      (fun _ => rfl)))).computableInPolyTime
  have hbad : ComputableInPolyTime
      (fun I : FormulaSATInstance =>
        !checkFormulaTree I.nodes || !checkAntiMono I.nodes || decide (I.numVars < I.weight))
      encFormulaSAT encBool :=
    poly_bool_or
      (poly_bool_or (poly_bool_not (computableInPolyTime_checkFormulaTree.comp hnodes))
        (poly_bool_not (computableInPolyTime_checkAntiMono.comp hnodes)))
      (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.unary_to_binary.comp hn) hwt)
  have hk : ComputableInPolyTime (fun I : FormulaSATInstance => min I.numVars I.weight)
      encFormulaSAT encUnary := ComputableInPolyTime.binary_min_unary' hn hwt
  have hkb : ComputableInPolyTime (fun I : FormulaSATInstance => min I.numVars I.weight)
      encFormulaSAT encNat := ComputableInPolyTime.unary_to_binary.comp hk
  have hm : ComputableInPolyTime (fun I : FormulaSATInstance => I.nodes.length)
      encFormulaSAT encUnary := (ComputableInPolyTime.length_list encFormulaNode).comp hnodes
  have hmb : ComputableInPolyTime (fun I : FormulaSATInstance => I.nodes.length)
      encFormulaSAT encNat := ComputableInPolyTime.unary_to_binary.comp hm
  have hrk := ComputableInPolyTime.range.comp hk
  have hrn := ComputableInPolyTime.range.comp hn
  have hrm := ComputableInPolyTime.range.comp hm
  have hrkm := ComputableInPolyTime.range.comp (ComputableInPolyTime.unary_add' hk hm)
  have hverts : ComputableInPolyTime
      (fun I : FormulaSATInstance => List.range (min I.numVars I.weight + I.nodes.length))
      encFormulaSAT (encList encNat) :=
    (ComputableInPolyTime.mapWithInput (f := fun (_ : FormulaSATInstance) (x : ℕ) => x) hrkm
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.snd encFormulaSAT encUnary))).of_enc_eq fun I =>
      congrArg (encList encNat) (by simp)
  have hcliqueEdges : ComputableInPolyTime
      (fun I : FormulaSATInstance =>
        (List.range (min I.numVars I.weight)).flatMap fun w₁ =>
          ((List.range (min I.numVars I.weight)).filter (· != w₁)).map fun w₂ => (w₁, w₂))
      encFormulaSAT (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hrk ?_
    have hfilt : ComputableInPolyTime
        (fun x : FormulaSATInstance × ℕ =>
          (List.range (min x.1.numVars x.1.weight)).filter (· != x.2))
        (encPair encFormulaSAT encUnary) (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (hrk.comp (ComputableInPolyTime.fst _ _)) ?_
      have hu := ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.snd (encPair encFormulaSAT encUnary) encUnary)
      have hw := ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd encFormulaSAT encUnary).comp
          (ComputableInPolyTime.fst (encPair encFormulaSAT encUnary) encUnary))
      exact (poly_bool_not (poly_binary_beq hu hw)).of_enc_eq fun _ =>
        congrArg encBool (by simp [bne])
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    exact (ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.snd encFormulaSAT encUnary).comp
        (ComputableInPolyTime.fst (encPair encFormulaSAT encUnary) encUnary))).prod
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.snd (encPair encFormulaSAT encUnary) encUnary))
  have htreeEdges : ComputableInPolyTime
      (fun I : FormulaSATInstance =>
        (List.range I.nodes.length).flatMap fun i =>
          let nd := I.nodes.getD i (0, [])
          if nd.1 == 0 || nd.1 == 1 then nd.2.map fun c => (min I.numVars I.weight + i,
            min I.numVars I.weight + c)
          else [])
      encFormulaSAT (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hrm ?_
    let enc1 := encPair encFormulaSAT encUnary
    have hI1 : ComputableInPolyTime (fun x : FormulaSATInstance × ℕ => x.1) enc1 encFormulaSAT :=
      ComputableInPolyTime.fst _ _
    have hi1 : ComputableInPolyTime (fun x : FormulaSATInstance × ℕ => x.2) enc1 encUnary :=
      ComputableInPolyTime.snd _ _
    have hnd1 := ComputableInPolyTime.listGetDWithInput (fallback := (0, []))
      (hnodes.comp hI1) hi1
    have htag1 := (ComputableInPolyTime.fst _ _).comp hnd1
    have hcs1 := (ComputableInPolyTime.snd _ _).comp hnd1
    have h01 := poly_bool_or (poly_binary_beq htag1 (ComputableInPolyTime.const 0))
      (poly_binary_beq htag1 (ComputableInPolyTime.const 1))
    have hmapC : ComputableInPolyTime
        (fun x : FormulaSATInstance × ℕ =>
          (x.1.nodes.getD x.2 (0, [])).2.map fun c =>
            (min x.1.numVars x.1.weight + x.2, min x.1.numVars x.1.weight + c))
        enc1 (encList (encPair encNat encNat)) := by
      refine ComputableInPolyTime.mapWithInput hcs1 ?_
      have hkb2 := hkb.comp (hI1.comp (ComputableInPolyTime.fst enc1 encNat))
      have hi2 := ComputableInPolyTime.unary_to_binary.comp
        (hi1.comp (ComputableInPolyTime.fst enc1 encNat))
      have hc2 := ComputableInPolyTime.snd enc1 encNat
      exact (ComputableInPolyTime.binary_add' hkb2 hi2).prod
        (ComputableInPolyTime.binary_add' hkb2 hc2)
    exact ComputableInPolyTime.ite' h01 hmapC
      (ComputableInPolyTime.const (encOut := encList (encPair encNat encNat)) [])
  have hlitIdx : ComputableInPolyTime
      (fun I : FormulaSATInstance =>
        (List.range I.nodes.length).filter fun i => decide (3 ≤ (I.nodes.getD i (0, [])).1))
      encFormulaSAT (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput hrm ?_
    have hnd := ComputableInPolyTime.listGetDWithInput (fallback := (0, []))
      (hnodes.comp (ComputableInPolyTime.fst encFormulaSAT encUnary))
      (ComputableInPolyTime.snd encFormulaSAT encUnary)
    exact poly_binary_le (ComputableInPolyTime.const 3) ((ComputableInPolyTime.fst _ _).comp hnd)
  have hlitEdges : ComputableInPolyTime
      (fun I : FormulaSATInstance =>
        ((List.range I.nodes.length).filter fun i =>
            decide (3 ≤ (I.nodes.getD i (0, [])).1)).flatMap fun i =>
          (List.range (min I.numVars I.weight)).map fun w =>
            (min I.numVars I.weight + i, w))
      encFormulaSAT (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hlitIdx ?_
    refine ComputableInPolyTime.mapWithInput
      (hrk.comp (ComputableInPolyTime.fst encFormulaSAT encUnary)) ?_
    have hkb2 := hkb.comp ((ComputableInPolyTime.fst encFormulaSAT encUnary).comp
      (ComputableInPolyTime.fst (encPair encFormulaSAT encUnary) encUnary))
    have hi2 := ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.snd encFormulaSAT encUnary).comp
        (ComputableInPolyTime.fst (encPair encFormulaSAT encUnary) encUnary))
    have hw2 := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.snd (encPair encFormulaSAT encUnary) encUnary)
    exact (ComputableInPolyTime.binary_add' hkb2 hi2).prod hw2
  have hdomW : ComputableInPolyTime
      (fun I : FormulaSATInstance =>
        (List.range (min I.numVars I.weight)).flatMap fun w =>
          (List.range I.numVars).map fun a => (w, a))
      encFormulaSAT (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hrk ?_
    refine ComputableInPolyTime.mapWithInput
      (hrn.comp (ComputableInPolyTime.fst encFormulaSAT encUnary)) ?_
    exact (ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.snd encFormulaSAT encUnary).comp
        (ComputableInPolyTime.fst (encPair encFormulaSAT encUnary) encUnary))).prod
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.snd (encPair encFormulaSAT encUnary) encUnary))
  have hdomF : ComputableInPolyTime
      (fun I : FormulaSATInstance =>
        let k := min I.numVars I.weight
        let m := I.nodes.length
        (List.range m).flatMap fun i =>
          let nd := I.nodes.getD i (0, [])
          (if i + 1 == m then [] else [(k + i, 0)]) ++
          (if nd.1 == 1 then (List.range nd.2.length).map fun j => (k + i, j + 1)
           else [(k + i, 1)]))
      encFormulaSAT (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hrm ?_
    let enc1 := encPair encFormulaSAT encUnary
    have hI1 : ComputableInPolyTime (fun x : FormulaSATInstance × ℕ => x.1) enc1 encFormulaSAT :=
      ComputableInPolyTime.fst _ _
    have hi1 : ComputableInPolyTime (fun x : FormulaSATInstance × ℕ => x.2) enc1 encUnary :=
      ComputableInPolyTime.snd _ _
    have hi1b := ComputableInPolyTime.unary_to_binary.comp hi1
    have hnd1 := ComputableInPolyTime.listGetDWithInput (fallback := (0, []))
      (hnodes.comp hI1) hi1
    have htag1 := (ComputableInPolyTime.fst _ _).comp hnd1
    have hcs1 := (ComputableInPolyTime.snd _ _).comp hnd1
    have hki := ComputableInPolyTime.binary_add' (hkb.comp hI1) hi1b
    have hisRoot := poly_binary_beq
      (ComputableInPolyTime.binary_add' hi1b (ComputableInPolyTime.const 1)) (hmb.comp hI1)
    have hzero := ComputableInPolyTime.ite' hisRoot
      (ComputableInPolyTime.const (encOut := encList (encPair encNat encNat)) [])
      (ComputableInPolyTime.cons' (hki.prod (ComputableInPolyTime.const (encOut := encNat) 0))
        (ComputableInPolyTime.const (encOut := encList (encPair encNat encNat)) []))
    have horDom : ComputableInPolyTime
        (fun x : FormulaSATInstance × ℕ =>
          (List.range (x.1.nodes.getD x.2 (0, [])).2.length).map fun j =>
            (min x.1.numVars x.1.weight + x.2, j + 1))
        enc1 (encList (encPair encNat encNat)) := by
      refine ComputableInPolyTime.mapWithInput
        (ComputableInPolyTime.range.comp
          ((ComputableInPolyTime.length_list encNat).comp hcs1)) ?_
      exact (hki.comp (ComputableInPolyTime.fst enc1 encUnary)).prod
        (ComputableInPolyTime.binary_add'
          (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd enc1 encUnary))
          (ComputableInPolyTime.const 1))
    have hact := ComputableInPolyTime.ite' (poly_binary_beq htag1 (ComputableInPolyTime.const 1))
      horDom
      (ComputableInPolyTime.cons' (hki.prod (ComputableInPolyTime.const (encOut := encNat) 1))
        (ComputableInPolyTime.const (encOut := encList (encPair encNat encNat)) []))
    exact hzero.listAppend' hact
  have hconWW : ComputableInPolyTime
      (fun I : FormulaSATInstance =>
        (List.range (min I.numVars I.weight)).flatMap fun w₁ =>
          ((List.range (min I.numVars I.weight)).filter (· != w₁)).flatMap fun w₂ =>
            (List.range I.numVars).flatMap fun a =>
              ((List.range I.numVars).filter (· != a)).map fun b => ((w₁, w₂), (a, b)))
      encFormulaSAT (encList (encPair (encPair encNat encNat) (encPair encNat encNat))) := by
    refine ComputableInPolyTime.flatMapWithInput hrk ?_
    have hfiltW : ComputableInPolyTime
        (fun x : FormulaSATInstance × ℕ =>
          (List.range (min x.1.numVars x.1.weight)).filter (· != x.2))
        (encPair encFormulaSAT encUnary) (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (hrk.comp (ComputableInPolyTime.fst _ _)) ?_
      have hu := ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.snd (encPair encFormulaSAT encUnary) encUnary)
      have hw := ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd encFormulaSAT encUnary).comp
          (ComputableInPolyTime.fst (encPair encFormulaSAT encUnary) encUnary))
      exact (poly_bool_not (poly_binary_beq hu hw)).of_enc_eq fun _ =>
        congrArg encBool (by simp [bne])
    refine ComputableInPolyTime.flatMapWithInput hfiltW ?_
    let enc2 := encPair (encPair encFormulaSAT encUnary) encUnary
    have hI2 : ComputableInPolyTime (fun x : _ × ℕ => x.1.1) enc2 encFormulaSAT :=
      (ComputableInPolyTime.fst encFormulaSAT encUnary).comp (ComputableInPolyTime.fst _ _)
    refine ComputableInPolyTime.flatMapWithInput (hrn.comp hI2) ?_
    let enc3 := encPair enc2 encUnary
    have hfiltB : ComputableInPolyTime
        (fun y : ((FormulaSATInstance × ℕ) × ℕ) × ℕ =>
          (List.range y.1.1.1.numVars).filter (· != y.2))
        enc3 (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput
        (hrn.comp (hI2.comp (ComputableInPolyTime.fst enc2 encUnary))) ?_
      have hb := ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd enc3 encUnary)
      have ha := ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd enc2 encUnary).comp (ComputableInPolyTime.fst enc3 encUnary))
      exact (poly_bool_not (poly_binary_beq hb ha)).of_enc_eq fun _ =>
        congrArg encBool (by simp [bne])
    refine ComputableInPolyTime.mapWithInput hfiltB ?_
    have hw1 := ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.snd encFormulaSAT encUnary).comp
        ((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst enc3 encUnary))))
    have hw2 := ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst enc3 encUnary)))
    have ha4 := ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.snd enc2 encUnary).comp (ComputableInPolyTime.fst enc3 encUnary))
    have hb4 := ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd enc3 encUnary)
    exact (hw1.prod hw2).prod (ha4.prod hb4)
  -- Helper: given `(I, c)` with `c` binary, `cmax(I, c)` in unary is polytime
  have hcmax_fn : ComputableInPolyTime
      (fun p : FormulaSATInstance × ℕ =>
        let cnd := p.1.nodes.getD p.2 (0, [])
        if cnd.1 == 1 then cnd.2.length + 1 else 2)
      (encPair encFormulaSAT encNat) encUnary := by
    let encP := encPair encFormulaSAT encNat
    have hI : ComputableInPolyTime (fun p : FormulaSATInstance × ℕ => p.1) encP encFormulaSAT :=
      ComputableInPolyTime.fst _ _
    have hc : ComputableInPolyTime (fun p : FormulaSATInstance × ℕ => p.2) encP encNat :=
      ComputableInPolyTime.snd _ _
    have hcnd : ComputableInPolyTime
        (fun p : FormulaSATInstance × ℕ => p.1.nodes.getD p.2 (0, [])) encP encFormulaNode :=
      (ComputableInPolyTime.listGetDWithInput (fallback := (0, [])) (hnodes.comp hI)
        (ComputableInPolyTime.binary_min_unary' (hm.comp hI) hc)).of_enc_eq fun p => by
          apply congrArg encFormulaNode
          dsimp only [Function.comp_apply]
          by_cases hlt : p.2 < p.1.nodes.length
          · rw [Nat.min_eq_right (le_of_lt hlt)]
          · rw [Nat.min_eq_left (Nat.le_of_not_lt hlt),
              List.getD_eq_default _ _ (le_refl _),
              List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]
    exact ComputableInPolyTime.ite'
      (poly_binary_beq ((ComputableInPolyTime.fst _ _).comp hcnd) (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.unary_add'
        ((ComputableInPolyTime.length_list encNat).comp ((ComputableInPolyTime.snd _ _).comp hcnd))
        (ComputableInPolyTime.const (encOut := encUnary) 1))
      (ComputableInPolyTime.const (encOut := encUnary) 2)
  have hconTree : ComputableInPolyTime
      (fun I : FormulaSATInstance =>
        let k := min I.numVars I.weight
        (List.range I.nodes.length).flatMap fun i =>
          let nd := I.nodes.getD i (0, [])
          if nd.1 == 0 then
            nd.2.flatMap fun c =>
              let cnd := I.nodes.getD c (0, [])
              let cmax := if cnd.1 == 1 then cnd.2.length + 1 else 2
              ((List.range cmax).map fun cv => ((k + i, k + c), (0, cv))) ++
              ((List.range cmax).filter (· != 0)).map fun cv => ((k + i, k + c), (1, cv))
          else if nd.1 == 1 then
            (List.range nd.2.length).flatMap fun j =>
              let c := nd.2.getD j 0
              let cnd := I.nodes.getD c (0, [])
              let cmax := if cnd.1 == 1 then cnd.2.length + 1 else 2
              (List.range (nd.2.length + 1)).flatMap fun pv =>
                ((List.range cmax).filter fun cv => pv != j + 1 || cv != 0).map fun cv =>
                  ((k + i, k + c), (pv, cv))
          else [])
      encFormulaSAT (encList (encPair (encPair encNat encNat) (encPair encNat encNat))) := by
    refine ComputableInPolyTime.flatMapWithInput hrm ?_
    let enc1 := encPair encFormulaSAT encUnary
    have hI1 : ComputableInPolyTime (fun x : FormulaSATInstance × ℕ => x.1) enc1 encFormulaSAT :=
      ComputableInPolyTime.fst _ _
    have hi1 : ComputableInPolyTime (fun x : FormulaSATInstance × ℕ => x.2) enc1 encUnary :=
      ComputableInPolyTime.snd _ _
    have hnd1 := ComputableInPolyTime.listGetDWithInput (fallback := (0, []))
      (hnodes.comp hI1) hi1
    have htag1 := (ComputableInPolyTime.fst _ _).comp hnd1
    have hcs1 := (ComputableInPolyTime.snd _ _).comp hnd1
    have handBranch : ComputableInPolyTime
        (fun x : FormulaSATInstance × ℕ =>
          let k := min x.1.numVars x.1.weight
          (x.1.nodes.getD x.2 (0, [])).2.flatMap fun c =>
            let cnd := x.1.nodes.getD c (0, [])
            let cmax := if cnd.1 == 1 then cnd.2.length + 1 else 2
            ((List.range cmax).map fun cv => ((k + x.2, k + c), (0, cv))) ++
            ((List.range cmax).filter (· != 0)).map fun cv => ((k + x.2, k + c), (1, cv)))
        enc1 (encList (encPair (encPair encNat encNat) (encPair encNat encNat))) := by
      refine ComputableInPolyTime.flatMapWithInput hcs1 ?_
      let enc2 := encPair enc1 encNat
      have h21 : ComputableInPolyTime (fun y : (FormulaSATInstance × ℕ) × ℕ => y.1) enc2 enc1 :=
        ComputableInPolyTime.fst _ _
      have hc2 : ComputableInPolyTime (fun y : (FormulaSATInstance × ℕ) × ℕ => y.2) enc2 encNat :=
        ComputableInPolyTime.snd _ _
      have hrcmax := ComputableInPolyTime.range.comp (hcmax_fn.comp ((hI1.comp h21).prod hc2))
      have hki2 := ComputableInPolyTime.binary_add' (hkb.comp (hI1.comp h21))
        (ComputableInPolyTime.unary_to_binary.comp (hi1.comp h21))
      have hkc2 := ComputableInPolyTime.binary_add' (hkb.comp (hI1.comp h21)) hc2
      have hpart0 : ComputableInPolyTime
          (fun y : (FormulaSATInstance × ℕ) × ℕ =>
            let k := min y.1.1.numVars y.1.1.weight
            let cnd := y.1.1.nodes.getD y.2 (0, [])
            let cmax := if cnd.1 == 1 then cnd.2.length + 1 else 2
            (List.range cmax).map fun cv => ((k + y.1.2, k + y.2), (0, cv)))
          enc2 (encList (encPair (encPair encNat encNat) (encPair encNat encNat))) := by
        refine ComputableInPolyTime.mapWithInput hrcmax ?_
        exact ((hki2.comp (ComputableInPolyTime.fst enc2 encUnary)).prod
          (hkc2.comp (ComputableInPolyTime.fst enc2 encUnary))).prod
          ((ComputableInPolyTime.const (encOut := encNat) 0).prod
            (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd enc2 encUnary)))
      have hpart1 : ComputableInPolyTime
          (fun y : (FormulaSATInstance × ℕ) × ℕ =>
            let k := min y.1.1.numVars y.1.1.weight
            let cnd := y.1.1.nodes.getD y.2 (0, [])
            let cmax := if cnd.1 == 1 then cnd.2.length + 1 else 2
            ((List.range cmax).filter (· != 0)).map fun cv => ((k + y.1.2, k + y.2), (1, cv)))
          enc2 (encList (encPair (encPair encNat encNat) (encPair encNat encNat))) := by
        have hfilt : ComputableInPolyTime
            (fun y : (FormulaSATInstance × ℕ) × ℕ =>
              let cnd := y.1.1.nodes.getD y.2 (0, [])
              (List.range (if cnd.1 == 1 then cnd.2.length + 1 else 2)).filter (· != 0))
            enc2 (encList encUnary) := by
          refine ComputableInPolyTime.filterWithInput hrcmax ?_
          exact (poly_bool_not (poly_binary_beq
            (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd enc2 encUnary))
            (ComputableInPolyTime.const 0))).of_enc_eq fun _ => congrArg encBool (by simp [bne])
        refine ComputableInPolyTime.mapWithInput hfilt ?_
        exact ((hki2.comp (ComputableInPolyTime.fst enc2 encUnary)).prod
          (hkc2.comp (ComputableInPolyTime.fst enc2 encUnary))).prod
          ((ComputableInPolyTime.const (encOut := encNat) 1).prod
            (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd enc2 encUnary)))
      exact hpart0.listAppend' hpart1
    have horBranch : ComputableInPolyTime
        (fun x : FormulaSATInstance × ℕ =>
          let k := min x.1.numVars x.1.weight
          let nd := x.1.nodes.getD x.2 (0, [])
          (List.range nd.2.length).flatMap fun j =>
            let c := nd.2.getD j 0
            let cnd := x.1.nodes.getD c (0, [])
            let cmax := if cnd.1 == 1 then cnd.2.length + 1 else 2
            (List.range (nd.2.length + 1)).flatMap fun pv =>
              ((List.range cmax).filter fun cv => pv != j + 1 || cv != 0).map fun cv =>
                ((k + x.2, k + c), (pv, cv)))
        enc1 (encList (encPair (encPair encNat encNat) (encPair encNat encNat))) := by
      have hdeg := (ComputableInPolyTime.length_list encNat).comp hcs1
      refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hdeg) ?_
      let enc2 := encPair enc1 encUnary
      have h21 : ComputableInPolyTime (fun y : (FormulaSATInstance × ℕ) × ℕ => y.1) enc2 enc1 :=
        ComputableInPolyTime.fst _ _
      have hj2 : ComputableInPolyTime (fun y : (FormulaSATInstance × ℕ) × ℕ => y.2) enc2 encUnary :=
        ComputableInPolyTime.snd _ _
      have hc2 : ComputableInPolyTime
          (fun y : (FormulaSATInstance × ℕ) × ℕ => (y.1.1.nodes.getD y.1.2 (0, [])).2.getD y.2 0)
          enc2 encNat :=
        ComputableInPolyTime.listGetDWithInput (fallback := 0) (hcs1.comp h21) hj2
      have hrcmax := ComputableInPolyTime.range.comp (hcmax_fn.comp ((hI1.comp h21).prod hc2))
      have hrpv := ComputableInPolyTime.range.comp (ComputableInPolyTime.unary_add'
        (hdeg.comp h21) (ComputableInPolyTime.const (encOut := encUnary) 1))
      refine ComputableInPolyTime.flatMapWithInput hrpv ?_
      let enc3 := encPair enc2 encUnary
      have h32 : ComputableInPolyTime (fun z : ((FormulaSATInstance × ℕ) × ℕ) × ℕ => z.1)
          enc3 enc2 := ComputableInPolyTime.fst _ _
      have hpv3 : ComputableInPolyTime (fun z : ((FormulaSATInstance × ℕ) × ℕ) × ℕ => z.2)
          enc3 encUnary := ComputableInPolyTime.snd _ _
      have hfiltCV : ComputableInPolyTime
          (fun z : ((FormulaSATInstance × ℕ) × ℕ) × ℕ =>
            let c := (z.1.1.1.nodes.getD z.1.1.2 (0, [])).2.getD z.1.2 0
            let cnd := z.1.1.1.nodes.getD c (0, [])
            let cmax := if cnd.1 == 1 then cnd.2.length + 1 else 2
            (List.range cmax).filter fun cv => z.2 != z.1.2 + 1 || cv != 0)
          enc3 (encList encUnary) := by
        refine ComputableInPolyTime.filterWithInput (hrcmax.comp h32) ?_
        let enc4 := encPair enc3 encUnary
        have h43 : ComputableInPolyTime (fun w : _ × ℕ => w.1) enc4 enc3 :=
          ComputableInPolyTime.fst _ _
        have hpv := ComputableInPolyTime.unary_to_binary.comp (hpv3.comp h43)
        have hj := ComputableInPolyTime.unary_to_binary.comp (hj2.comp (h32.comp h43))
        have hcv := ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.snd enc3 encUnary)
        have hne1 := poly_bool_not (poly_binary_beq hpv
          (ComputableInPolyTime.binary_add' hj (ComputableInPolyTime.const 1)))
        have hne2 := poly_bool_not (poly_binary_beq hcv (ComputableInPolyTime.const 0))
        exact (poly_bool_or hne1 hne2).of_enc_eq fun _ => congrArg encBool (by simp [bne])
      refine ComputableInPolyTime.mapWithInput hfiltCV ?_
      let enc4 := encPair enc3 encUnary
      have h43 : ComputableInPolyTime (fun w : _ × ℕ => w.1) enc4 enc3 :=
        ComputableInPolyTime.fst _ _
      have hkb4 := hkb.comp (hI1.comp (h21.comp (h32.comp h43)))
      have hi4 := ComputableInPolyTime.unary_to_binary.comp (hi1.comp (h21.comp (h32.comp h43)))
      have hc4 := hc2.comp (h32.comp h43)
      have hpv4 := ComputableInPolyTime.unary_to_binary.comp (hpv3.comp h43)
      have hcv4 := ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.snd enc3 encUnary)
      exact ((ComputableInPolyTime.binary_add' hkb4 hi4).prod
        (ComputableInPolyTime.binary_add' hkb4 hc4)).prod (hpv4.prod hcv4)
    exact ComputableInPolyTime.ite' (poly_binary_beq htag1 (ComputableInPolyTime.const 0))
      handBranch
      (ComputableInPolyTime.ite' (poly_binary_beq htag1 (ComputableInPolyTime.const 1))
        horBranch
        (ComputableInPolyTime.const
          (encOut := encList (encPair (encPair encNat encNat) (encPair encNat encNat))) []))
  have hconLit : ComputableInPolyTime
      (fun I : FormulaSATInstance =>
        let k := min I.numVars I.weight
        let n := I.numVars
        ((List.range I.nodes.length).filter fun i =>
            decide (3 ≤ (I.nodes.getD i (0, [])).1)).flatMap fun i =>
          let v := ((I.nodes.getD i (0, [])).1 - 3) / 2
          (List.range k).flatMap fun w =>
            ((List.range n).map fun a => ((k + i, w), (0, a))) ++
            ((List.range n).filter (· != v)).map fun a => ((k + i, w), (1, a)))
      encFormulaSAT (encList (encPair (encPair encNat encNat) (encPair encNat encNat))) := by
    refine ComputableInPolyTime.flatMapWithInput hlitIdx ?_
    refine ComputableInPolyTime.flatMapWithInput
      (hrk.comp (ComputableInPolyTime.fst encFormulaSAT encUnary)) ?_
    let enc2 := encPair (encPair encFormulaSAT encUnary) encUnary
    have hI2 : ComputableInPolyTime (fun x : _ × ℕ => x.1.1) enc2 encFormulaSAT :=
      (ComputableInPolyTime.fst encFormulaSAT encUnary).comp (ComputableInPolyTime.fst _ _)
    have hi2 : ComputableInPolyTime (fun x : _ × ℕ => x.1.2) enc2 encUnary :=
      (ComputableInPolyTime.snd encFormulaSAT encUnary).comp (ComputableInPolyTime.fst _ _)
    have hw2 : ComputableInPolyTime (fun x : _ × ℕ => x.2) enc2 encUnary :=
      ComputableInPolyTime.snd _ _
    have hki2 := ComputableInPolyTime.binary_add' (hkb.comp hI2)
      (ComputableInPolyTime.unary_to_binary.comp hi2)
    have hnd2 := ComputableInPolyTime.listGetDWithInput (fallback := (0, []))
      (hnodes.comp hI2) hi2
    have hv2 : ComputableInPolyTime
        (fun x : (FormulaSATInstance × ℕ) × ℕ => ((x.1.1.nodes.getD x.1.2 (0, [])).1 - 3) / 2)
        enc2 encNat :=
      ComputableInPolyTime.binary_div'
        (ComputableInPolyTime.binary_sub' ((ComputableInPolyTime.fst _ _).comp hnd2)
          (ComputableInPolyTime.const 3))
        (ComputableInPolyTime.const 2)
    have hpart0 : ComputableInPolyTime
        (fun x : (FormulaSATInstance × ℕ) × ℕ =>
          (List.range x.1.1.numVars).map fun a =>
            ((min x.1.1.numVars x.1.1.weight + x.1.2, x.2), (0, a)))
        enc2 (encList (encPair (encPair encNat encNat) (encPair encNat encNat))) := by
      refine ComputableInPolyTime.mapWithInput (hrn.comp hI2) ?_
      exact ((hki2.comp (ComputableInPolyTime.fst enc2 encUnary)).prod
        (ComputableInPolyTime.unary_to_binary.comp
          (hw2.comp (ComputableInPolyTime.fst enc2 encUnary)))).prod
        ((ComputableInPolyTime.const (encOut := encNat) 0).prod
          (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd enc2 encUnary)))
    have hpart1 : ComputableInPolyTime
        (fun x : (FormulaSATInstance × ℕ) × ℕ =>
          let v := ((x.1.1.nodes.getD x.1.2 (0, [])).1 - 3) / 2
          ((List.range x.1.1.numVars).filter (· != v)).map fun a =>
            ((min x.1.1.numVars x.1.1.weight + x.1.2, x.2), (1, a)))
        enc2 (encList (encPair (encPair encNat encNat) (encPair encNat encNat))) := by
      have hfilt : ComputableInPolyTime
          (fun x : (FormulaSATInstance × ℕ) × ℕ =>
            (List.range x.1.1.numVars).filter (· != ((x.1.1.nodes.getD x.1.2 (0, [])).1 - 3) / 2))
          enc2 (encList encUnary) := by
        refine ComputableInPolyTime.filterWithInput (hrn.comp hI2) ?_
        exact (poly_bool_not (poly_binary_beq
          (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd enc2 encUnary))
          (hv2.comp (ComputableInPolyTime.fst enc2 encUnary)))).of_enc_eq fun _ =>
            congrArg encBool (by simp [bne])
      refine ComputableInPolyTime.mapWithInput hfilt ?_
      exact ((hki2.comp (ComputableInPolyTime.fst enc2 encUnary)).prod
        (ComputableInPolyTime.unary_to_binary.comp
          (hw2.comp (ComputableInPolyTime.fst enc2 encUnary)))).prod
        ((ComputableInPolyTime.const (encOut := encNat) 1).prod
          (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd enc2 encUnary)))
    exact hpart0.listAppend' hpart1
  have hgraph : ComputableInPolyTime
      (fun I : FormulaSATInstance =>
        (⟨List.range (min I.numVars I.weight + I.nodes.length),
          ((List.range (min I.numVars I.weight)).flatMap fun w₁ =>
            ((List.range (min I.numVars I.weight)).filter (· != w₁)).map fun w₂ => (w₁, w₂)) ++
          ((List.range I.nodes.length).flatMap fun i =>
            let nd := I.nodes.getD i (0, [])
            if nd.1 == 0 || nd.1 == 1 then
              nd.2.map fun c => (min I.numVars I.weight + i, min I.numVars I.weight + c)
            else []) ++
          (((List.range I.nodes.length).filter fun i =>
            decide (3 ≤ (I.nodes.getD i (0, [])).1)).flatMap fun i =>
              (List.range (min I.numVars I.weight)).map fun w =>
                (min I.numVars I.weight + i, w))⟩ : Cslib.Complexity.Graph))
      encFormulaSAT encGraph :=
    (hverts.prod ((hcliqueEdges.listAppend' htreeEdges).listAppend' hlitEdges)).of_enc_eq
      fun _ => rfl
  have hmain := computableInPolyTime_binCSPMk hgraph (hdomW.listAppend' hdomF)
    ((hconWW.listAppend' hconTree).listAppend' hconLit)
  exact (ComputableInPolyTime.ite' hbad
    (ComputableInPolyTime.const (encOut := encBinCSP) unsatBinCSP) hmain).of_enc_eq fun _ =>
    congrArg encBinCSP rfl

/-! ### Main hardness theorem (`lemma:fvs-hardness`) -/

/-- **Lemma `lemma:fvs-hardness`** (`arXiv:2208.12543` Appendix A.1):
`BinCSP` parameterized by the feedback vertex number `graphFeedbackVertexNum` is `W[SAT]`-hard. -/
theorem lemma_fvs_hardness :
    WSATHard encBinCSP (fun I => graphFeedbackVertexNum I.graph) BinCSP :=
  WeightedAntiMonotoneSAT_wSATHard.trans
    (FPTReducible.of_computableInPolyTime computableInPolyTime_antiFormulaToBinCSP
      (h := fun k => k + 1) antiFormulaToBinCSP_fvs_le antiFormulaToBinCSP_mem_iff)

end

end Papers.arxiv_2208_12543
