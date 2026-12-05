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
import Mathlib.Data.List.GetD

/-!
# `W[2d+1]`-Hardness of `BinCSP` Parameterized by Modulators to Depth-`d` Forests and Treedepth `d`

Formalizes Appendix A.1 (`Lemma lemma:w2d+1hard` and `Corollary cor:w2d+1hard-treedepth`) of
Bodlaender, Groenland, and Pilipczuk (`arXiv:2208.12543`):
for every `d ≥ 2`, `BinCSP` parameterized by the modulator size to a depth-`d` forest (and hence
also by the modulator size to treedepth `d`) is `W[2d+1]`-hard, via a polynomial-time reduction
from `WeightedAntiMonotoneNormSAT (2 * d + 1)`.
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing.MultiTapeTM SimpleGraph

public section

/-! ### Level-by-level forest flattening of anti-monotone `(2m + 3)`-normalized formulas -/

/-- A flattened forest node record:
`((isRoot, isLeaf), numBranches, ((parentIdx, parentBranch), leafClauses))`. -/
abbrev ForestRec := ((Bool × Bool) × ℕ) × ((ℕ × ℕ) × List (List ℕ))

/-- Default fallback record for `List.getD`. -/
@[expose] def defaultForestRec : ForestRec := (((true, false), 0), ((0, 0), []))

/-- Binary encoding of `ForestRec` (with `numBranches` in unary for polynomial-time ranges). -/
@[expose] def encForestRec : ForestRec ↪ List Bool :=
  encPair (encPair (encPair encBool encBool) encUnary)
    (encPair (encPair encNat encNat) (encList (encList encNat)))

/-- Level-by-level BFS flattening of a list of `(isRoot, (parentIdx, parentBranch), ψ)` items
where each `ψ : PureNormFormula (2 * m + 2)` represents a disjunction at height `m + 1`. -/
@[expose] def flattenLevel : (m : ℕ) → ℕ →
    List ((Bool × (ℕ × ℕ)) × PureNormFormula (2 * m + 2)) → List ForestRec
  | 0, _, L =>
    L.map fun item => (((item.1.1, true), item.2.length), (item.1.2, item.2))
  | m + 1, base, L =>
    let cur : List ForestRec :=
      L.map fun item => (((item.1.1, false), item.2.length), (item.1.2, []))
    let children : List ((Bool × (ℕ × ℕ)) × PureNormFormula (2 * m + 2)) :=
      (List.range L.length).flatMap fun idx =>
        let psi := (L.getD idx ((true, (0, 0)), [])).2
        (List.range psi.length).flatMap fun a =>
          (psi.getD a []).map fun sub => ((false, (base + idx, a)), sub)
    cur ++ flattenLevel m (base + L.length) children

/-- Children list produced at one step of `flattenLevel (m + 1)`. -/
@[expose] def flattenChildren (m base : ℕ)
    (L : List ((Bool × (ℕ × ℕ)) × PureNormFormula (2 * m + 4))) :
    List ((Bool × (ℕ × ℕ)) × PureNormFormula (2 * m + 2)) :=
  (List.range L.length).flatMap fun idx =>
    let psi := (L.getD idx ((true, (0, 0)), [])).2
    (List.range psi.length).flatMap fun a =>
      (psi.getD a []).map fun sub => ((false, (base + idx, a)), sub)

theorem flattenChildren_eq (m base : ℕ)
    (L : List ((Bool × (ℕ × ℕ)) × PureNormFormula (2 * m + 4))) :
    flattenChildren m base L = (
  (List.range L.length).flatMap fun idx =>
    let psi := (L.getD idx ((true, (0, 0)), [])).2
    (List.range psi.length).flatMap fun a =>
      (psi.getD a []).map fun sub => ((false, (base + idx, a)), sub)
    ) := rfl

theorem flattenLevel_succ (m base : ℕ)
    (L : List ((Bool × (ℕ × ℕ)) × PureNormFormula (2 * m + 4))) :
    flattenLevel (m + 1) base L =
      (L.map fun item => (((item.1.1, false), item.2.length), (item.1.2, []))) ++
      flattenLevel m (base + L.length) (flattenChildren m base L) := rfl

theorem flattenLevel_succ_length (m base : ℕ)
    (L : List ((Bool × (ℕ × ℕ)) × PureNormFormula (2 * m + 4))) :
    (flattenLevel (m + 1) base L).length =
      L.length + (flattenLevel m (base + L.length) (flattenChildren m base L)).length := by
  rw [flattenLevel_succ, List.length_append, List.length_map]

theorem flattenLevel_succ_getD_left {m base : ℕ}
    {L : List ((Bool × (ℕ × ℕ)) × PureNormFormula (2 * m + 4))} {idx : ℕ} (hidx : idx < L.length) :
    (flattenLevel (m + 1) base L).getD idx defaultForestRec =
      ((((L[idx]'hidx).1.1, false), (L[idx]'hidx).2.length), ((L[idx]'hidx).1.2, [])) := by
  rw [flattenLevel_succ,
    List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_map]; omega),
    List.getElem_append_left (by simp only [List.length_map]; exact hidx), List.getElem_map]

theorem flattenLevel_succ_getD_right {m base : ℕ}
    {L : List ((Bool × (ℕ × ℕ)) × PureNormFormula (2 * m + 4))} {idx : ℕ}
    (hge : L.length ≤ idx) (hlt : idx < (flattenLevel (m + 1) base L).length) :
    (flattenLevel (m + 1) base L).getD idx defaultForestRec =
      (flattenLevel m (base + L.length) (flattenChildren m base L)).getD (idx - L.length)
        defaultForestRec := by
  have hlt' :
      idx - L.length < (flattenLevel m (base + L.length) (flattenChildren m base L)).length := by
    rw [flattenLevel_succ_length] at hlt; omega
  rw [flattenLevel_succ, List.getD_eq_getElem _ _ (by rw [← flattenLevel_succ]; exact hlt),
    List.getElem_append_right (by simp only [List.length_map]; exact hge),
    List.getD_eq_getElem _ _ hlt']
  simp only [List.length_map]

theorem length_le_flattenLevel : ∀ (m base : ℕ)
    (L : List ((Bool × (ℕ × ℕ)) × PureNormFormula (2 * m + 2))),
    L.length ≤ (flattenLevel m base L).length
  | 0, _, L => by simp [flattenLevel]
  | m + 1, base, L => by simp [flattenLevel]

theorem mem_flattenChildren_iff {m base : ℕ}
    {L : List ((Bool × (ℕ × ℕ)) × PureNormFormula (2 * m + 4))}
    {it : (Bool × (ℕ × ℕ)) × PureNormFormula (2 * m + 2)} :
    it ∈ flattenChildren m base L ↔
      ∃ idx < L.length, ∃ a < (L.getD idx ((true, (0, 0)), [])).2.length,
        ∃ sub ∈ (L.getD idx ((true, (0, 0)), [])).2.getD a [],
          it = ((false, (base + idx, a)), sub) := by
  simp only [flattenChildren, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨idx, hidx, a, ha, sub, hsub, rfl⟩
    exact ⟨idx, hidx, a, ha, sub, hsub, rfl⟩
  · rintro ⟨idx, hidx, a, ha, sub, hsub, rfl⟩
    exact ⟨idx, hidx, a, ha, sub, hsub, rfl⟩

/-- Structural level invariant of `flattenLevel m base L`:
nodes at depth `≤ m`, strict parent ordering, and exact head/tail properties. -/
theorem flattenLevel_struct : ∀ (m base : ℕ)
    (L : List ((Bool × (ℕ × ℕ)) × PureNormFormula (2 * m + 2))),
    let recs := flattenLevel m base L
    ∃ lvl : ℕ → ℕ,
      (∀ idx < L.length,
        lvl idx = 0 ∧
        (recs.getD idx defaultForestRec).1.1.1 = (L.getD idx ((true, (0, 0)), [])).1.1 ∧
        (recs.getD idx defaultForestRec).1.2 = (L.getD idx ((true, (0, 0)), [])).2.length ∧
        (recs.getD idx defaultForestRec).2.1 = (L.getD idx ((true, (0, 0)), [])).1.2) ∧
      (∀ idx < recs.length, lvl idx ≤ m) ∧
      (∀ idx < recs.length, L.length ≤ idx →
        (recs.getD idx defaultForestRec).1.1.1 = false ∧
        base ≤ (recs.getD idx defaultForestRec).2.1.1 ∧
        (recs.getD idx defaultForestRec).2.1.1 < base + idx ∧
        lvl ((recs.getD idx defaultForestRec).2.1.1 - base) + 1 = lvl idx) ∧
      (∀ idx < recs.length, (recs.getD idx defaultForestRec).1.1.2 = true →
        (recs.getD idx defaultForestRec).2.2.length = (recs.getD idx defaultForestRec).1.2)
  | 0, base, L => by
    refine ⟨fun _ => 0, ?_, ?_, ?_, ?_⟩
    · intro idx hidx
      have hlen : idx < (flattenLevel 0 base L).length := by simpa [flattenLevel] using hidx
      rw [List.getD_eq_getElem _ _ hlen, List.getD_eq_getElem _ _ hidx]
      simp [flattenLevel]
    · intro _ _; exact le_refl 0
    · intro idx hidx hge; simp [flattenLevel] at hidx; omega
    · intro idx hidx _
      have hidx' : idx < L.length := by simpa [flattenLevel] using hidx
      rw [List.getD_eq_getElem _ _ hidx]
      simp [flattenLevel]
  | m + 1, base, L => by
    obtain ⟨lvl', hhead', hle', htail', hleaf'⟩ :=
      flattenLevel_struct m (base + L.length) (flattenChildren m base L)
    have hlen := flattenLevel_succ_length m base L
    refine ⟨fun idx => if idx < L.length then 0 else lvl' (idx - L.length) + 1, ?_, ?_, ?_, ?_⟩
    · intro idx hidx
      simp only [hidx, ↓reduceIte, flattenLevel_succ_getD_left hidx, List.getD_eq_getElem _ _ hidx]
      exact ⟨trivial, trivial, trivial, trivial⟩
    · intro idx hidx
      by_cases hlt : idx < L.length
      · simp [hlt]
      · simp only [hlt, ↓reduceIte]
        have := hle' (idx - L.length) (by omega); omega
    · intro idx hidx hge
      rw [flattenLevel_succ_getD_right hge hidx]
      have hc_lt :
          idx - L.length < (flattenLevel m (base + L.length) (flattenChildren m base L)).length :=
        by omega
      by_cases hch : idx - L.length < (flattenChildren m base L).length
      · obtain ⟨hl0, hroot, _, hpar⟩ := hhead' (idx - L.length) hch
        have hmem : (flattenChildren m base L).getD (idx - L.length) ((true, (0, 0)), []) ∈
            flattenChildren m base L := by
          rw [List.getD_eq_getElem _ _ hch]; exact List.getElem_mem hch
        obtain ⟨pidx, hpidx, a, _, sub, _, heq⟩ := mem_flattenChildren_iff.1 hmem
        rw [hroot, hpar, heq]
        dsimp only
        have hnot : ¬(idx < L.length) := by omega
        have hsub_lt : base + pidx - base < L.length := by omega
        simp only [hnot, hsub_lt, ↓reduceIte, hl0]
        exact ⟨trivial, by omega, by omega, trivial⟩
      · obtain ⟨hroot, hlo, hhi, hlvl⟩ := htail' (idx - L.length) hc_lt (by omega)
        have hnot : ¬(idx < L.length) := by omega
        have hpar_ge : ¬(((flattenLevel m (base + L.length) (flattenChildren m base L)).getD
            (idx - L.length) defaultForestRec).2.1.1 - base < L.length) := by omega
        have heq_sub : ((flattenLevel m (base + L.length) (flattenChildren m base L)).getD
            (idx - L.length) defaultForestRec).2.1.1 - base - L.length =
            ((flattenLevel m (base + L.length) (flattenChildren m base L)).getD (idx - L.length)
              defaultForestRec).2.1.1 - (base + L.length) := by omega
        simp only [hnot, hpar_ge, ↓reduceIte, heq_sub]
        exact ⟨hroot, by omega, by omega, by omega⟩
    · intro idx hidx hlf
      by_cases hlt : idx < L.length
      · rw [flattenLevel_succ_getD_left hlt] at hlf; exact Bool.noConfusion hlf
      · rw [flattenLevel_succ_getD_right (by omega) hidx] at hlf ⊢
        exact hleaf' (idx - L.length) (by omega) hlf

/-! ### Reduction `oddAntiToBinCSP` -/

/-- Polynomial-time reduction from `WeightedAntiMonotoneNormSAT (2 * m + 3)` to `BinCSP`
producing a Gaifman graph with a modulator of size `≤ I.weight` to a depth-`(m + 1)` forest. -/
@[expose] def oddAntiToBinCSP (m : ℕ) (I : PureNormSATInstance (2 * m + 3)) : BinCSPInstance :=
  if decide (I.numVars < I.weight) then
    unsatBinCSP
  else
    let k := min I.numVars I.weight
    let n := I.numVars
    let initL : List ((Bool × (ℕ × ℕ)) × PureNormFormula (2 * m + 2)) :=
      I.formula.map fun psi => ((true, (0, 0)), psi)
    let recs := flattenLevel m 0 initL
    let R := recs.length
    let cliqueEdges : List (ℕ × ℕ) :=
      (List.range k).flatMap fun w₁ =>
        ((List.range k).filter (· != w₁)).map fun w₂ => (w₁, w₂)
    let forestEdges : List (ℕ × ℕ) :=
      ((List.range R).filter fun idx => !(recs.getD idx defaultForestRec).1.1.1).map fun idx =>
        (k + (recs.getD idx defaultForestRec).2.1.1, k + idx)
    let leafEdges : List (ℕ × ℕ) :=
      ((List.range R).filter fun idx => (recs.getD idx defaultForestRec).1.1.2).flatMap fun idx =>
        (List.range k).map fun w => (k + idx, w)
    let domW : List (ℕ × ℕ) :=
      (List.range k).flatMap fun w => (List.range n).map fun a => (w, a)
    let domF : List (ℕ × ℕ) :=
      (List.range R).flatMap fun idx =>
        let r := recs.getD idx defaultForestRec
        (if r.1.1.1 then [] else [(k + idx, 0)]) ++
        (List.range r.1.2).map fun b => (k + idx, b + 1)
    let conWW : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
      (List.range k).flatMap fun w₁ =>
        ((List.range k).filter (· != w₁)).flatMap fun w₂ =>
          (List.range n).flatMap fun a =>
            ((List.range n).filter (· != a)).map fun b => ((w₁, w₂), (a, b))
    let conFF : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
      ((List.range R).filter fun idx => !(recs.getD idx defaultForestRec).1.1.1).flatMap fun idx =>
        let r := recs.getD idx defaultForestRec
        let pidx := r.2.1.1
        let pbr := r.2.1.2
        let pr := recs.getD pidx defaultForestRec
        (List.range (pr.1.2 + 1)).flatMap fun pv =>
          ((List.range (r.1.2 + 1)).filter fun cv => pv != pbr + 1 || cv != 0).map fun cv =>
            ((k + pidx, k + idx), (pv, cv))
    let conLW : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
      ((List.range R).filter fun idx => (recs.getD idx defaultForestRec).1.1.2).flatMap fun idx =>
        let r := recs.getD idx defaultForestRec
        (List.range k).flatMap fun w =>
          ((List.range n).map fun a => ((k + idx, w), (0, a))) ++
          (List.range r.2.2.length).flatMap fun b =>
            ((List.range n).filter fun a => (r.2.2.getD b []).all (· != a)).map fun a =>
              ((k + idx, w), (b + 1, a))
    { graph := ⟨List.range (k + R), cliqueEdges ++ forestEdges ++ leafEdges⟩
      domains := domW ++ domF
      constraints := conWW ++ conFF ++ conLW }

/-- Parameter bound: `graphModToDepthForest (m + 1) (oddAntiToBinCSP m I).graph ≤ I.weight + 1`. -/
theorem oddAntiToBinCSP_mod_le (m : ℕ) (I : PureNormSATInstance (2 * m + 3)) :
    graphModToDepthForest (m + 1) (oddAntiToBinCSP m I).graph ≤ I.weight + 1 := by
  dsimp only [oddAntiToBinCSP]
  split_ifs with hlt
  · -- `unsatBinCSP` has 1 vertex `{0}`, so modulator `{0}` of size 1 works
    rw [graphModToDepthForest_eq, modToDepthForestNum_le_iff]
    refine ⟨Set.univ, ?_, isModToDepthForest_univ (m + 1) _⟩
    have hcard : (Set.univ : Set {v : ℕ // v ∈ unsatBinCSP.graph.vertices}).ncard ≤ 1 := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card]
      have : Fintype.card {v : ℕ // v ∈ ([0] : List ℕ)} = 1 := by
        rw [Fintype.card_eq_one_iff]
        exact ⟨⟨0, by simp⟩, fun ⟨x, hx⟩ => Subtype.ext (by simpa using hx)⟩
      exact le_of_eq this
    omega
  · have hle : I.weight ≤ I.numVars := Nat.le_of_not_lt (by simpa using hlt)
    have hk : min I.numVars I.weight = I.weight := Nat.min_eq_right hle
    simp only [hk]
    set k := I.weight
    set initL : List ((Bool × (ℕ × ℕ)) × PureNormFormula (2 * m + 2)) :=
      I.formula.map fun psi => ((true, (0, 0)), psi)
    set recs := flattenLevel m 0 initL
    set R := recs.length
    set G : Cslib.Complexity.Graph :=
      ⟨List.range (k + R),
        ((List.range k).flatMap fun w₁ =>
          ((List.range k).filter (· != w₁)).map fun w₂ => (w₁, w₂)) ++
        (((List.range R).filter fun idx => !(recs.getD idx defaultForestRec).1.1.1).map fun idx =>
          (k + (recs.getD idx defaultForestRec).2.1.1, k + idx)) ++
        (((List.range R).filter fun idx => (recs.getD idx defaultForestRec).1.1.2).flatMap
          fun idx => (List.range k).map fun w => (k + idx, w))⟩
    obtain ⟨lvl, hhead, hle_m, htail, _⟩ := flattenLevel_struct m 0 initL
    have hinit_root : ∀ idx < initL.length, (initL.getD idx ((true, (0, 0)), [])).1.1 = true := by
      intro idx hidx
      rw [List.getD_eq_getElem _ _ hidx]
      simp [initL]
    have hisRoot_iff : ∀ idx < R, (recs.getD idx defaultForestRec).1.1.1 = true ↔
        idx < initL.length := by
      intro idx hidx
      by_cases hlt' : idx < initL.length
      · have := (hhead idx hlt').2.1
        rw [this, hinit_root idx hlt']
        simp [hlt']
      · rw [(htail idx hidx (by omega)).1]
        simp [hlt']
    rw [graphModToDepthForest_eq, modToDepthForestNum_le_iff]
    let W : Set {v : ℕ // v ∈ G.vertices} := {v | v.val < k}
    refine ⟨W, ?_, ?_⟩
    · -- `W.ncard ≤ k ≤ k + 1`
      have hcard : W.ncard ≤ k := by
        have hsub : W ⊆ Set.range (fun i : Fin k => (⟨i.val, List.mem_range.2 (by omega)⟩ :
            {v : ℕ // v ∈ G.vertices})) := by
          rintro ⟨v, hv⟩ hvk
          exact ⟨⟨v, hvk⟩, rfl⟩
        calc W.ncard
            ≤ (Set.range (fun i : Fin k => (⟨i.val, List.mem_range.2 (by omega)⟩ :
                {v : ℕ // v ∈ G.vertices}))).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
          _ ≤ (Set.univ : Set (Fin k)).ncard := by
              rw [← Set.image_univ]; exact Set.ncard_image_le (Set.toFinite _)
          _ = k := by rw [Set.ncard_univ, Nat.card_fin]
      omega
    · -- Construct `RootedForest Wᶜ` of depth `m + 1` matching `G.induced.induce Wᶜ`
      have hWc_bounds : ∀ u : (Wᶜ : Set {v : ℕ // v ∈ G.vertices}),
          k ≤ u.val.val ∧ u.val.val - k < R := by
        intro u
        have hmem : u.val.val < k + R := List.mem_range.1 u.val.property
        have hnot : ¬(u.val.val < k) := u.property
        omega
      let par : (Wᶜ : Set {v : ℕ // v ∈ G.vertices}) →
          (Wᶜ : Set {v : ℕ // v ∈ G.vertices}) := fun u =>
        let idx := u.val.val - k
        let r := recs.getD idx defaultForestRec
        if h : r.1.1.1 = true then u
        else
          have hltR : idx < R := (hWc_bounds u).2
          have hge : initL.length ≤ idx := by
            by_contra hlt'; exact h ((hisRoot_iff idx hltR).2 (by omega))
          have hpar_lt : r.2.1.1 < idx := by
            have := (htail idx hltR hge).2.2.1; simp only [Nat.zero_add] at this; omega
          ⟨⟨k + r.2.1.1, List.mem_range.2 (by omega)⟩, by change ¬(k + r.2.1.1 < k); omega⟩
      have hpar_step : ∀ u : (Wᶜ : Set {v : ℕ // v ∈ G.vertices}),
          (lvl (u.val.val - k) = 0 ∧ par u = u) ∨
          (lvl ((par u).val.val - k) + 1 = lvl (u.val.val - k)) := by
        intro u
        have hltR : u.val.val - k < R := (hWc_bounds u).2
        by_cases hr : (recs.getD (u.val.val - k) defaultForestRec).1.1.1 = true
        · left
          refine ⟨(hhead (u.val.val - k) ((hisRoot_iff _ hltR).1 hr)).1, ?_⟩
          dsimp only [par]; rw [dite_eq_left hr]
        · right
          have hge : initL.length ≤ u.val.val - k := by
            by_contra hlt'; exact hr ((hisRoot_iff _ hltR).2 (by omega))
          have hlvl := (htail _ hltR hge).2.2.2
          have hval : (par u).val.val - k =
              (recs.getD (u.val.val - k) defaultForestRec).2.1.1 := by
            dsimp only [par]; rw [dite_eq_right hr]; dsimp only; omega
          rw [hval]
          simpa using hlvl
      have hreach_aux : ∀ s (u : (Wᶜ : Set {v : ℕ // v ∈ G.vertices})),
          lvl (u.val.val - k) ≤ s →
          ∃ t ≤ s, par (par^[t] u) = par^[t] u := by
        intro s
        induction s with
        | zero =>
          intro u h0
          rcases hpar_step u with ⟨_, hfix⟩ | hdec
          · exact ⟨0, le_refl 0, hfix⟩
          · omega
        | succ s ih =>
          intro u hs
          rcases hpar_step u with ⟨_, hfix⟩ | hdec
          · exact ⟨0, Nat.zero_le _, hfix⟩
          · obtain ⟨t, ht, hfix⟩ := ih (par u) (by omega)
            refine ⟨t + 1, by omega, ?_⟩
            simpa [Function.iterate_succ_apply] using hfix
      let F : RootedForest (Wᶜ : Set {v : ℕ // v ∈ G.vertices}) :=
        { parent := par
          depthBound := m + 1
          reachesRoot := fun u => by
            obtain ⟨t, ht, hfix⟩ := hreach_aux m u (hle_m _ (hWc_bounds u).2)
            exact ⟨t, by omega, hfix⟩ }
      refine ⟨F, le_refl (m + 1), ?_⟩
      ext u v
      simp only [SimpleGraph.induce_adj, Cslib.Complexity.Graph.induced,
        Cslib.Complexity.Graph.toSimpleGraph_adj, RootedForest.toSimpleGraph_adj, F]
      have hu := hWc_bounds u
      have hv := hWc_bounds v
      have hne_iff : u.val.val ≠ v.val.val ↔ u ≠ v := by
        constructor
        · intro h heq; exact h (congrArg (fun z => z.val.val) heq)
        · intro h heq; exact h (Subtype.ext (Subtype.ext heq))
      rw [hne_iff]
      refine and_congr_right fun hne => ?_
      have hpar_iff : ∀ a b : (Wᶜ : Set {v : ℕ // v ∈ G.vertices}),
          (a.val.val, b.val.val) ∈ G.edges ↔ par b = a ∧ b ≠ a := by
        intro a b
        have ha := hWc_bounds a
        have hb := hWc_bounds b
        constructor
        · intro hedge
          rcases List.mem_append.1 hedge with h1 | h3
          · rcases List.mem_append.1 h1 with h1a | h2
            · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
                Prod.mk.injEq] at h1a
              obtain ⟨w₁, hw₁, _, _, heq1, _⟩ := h1a; omega
            · simp only [List.mem_map, List.mem_filter, List.mem_range, Bool.not_eq_true',
                Prod.mk.injEq] at h2
              obtain ⟨idx, ⟨hidx, hrfalse⟩, heqa, heqb⟩ := h2
              have hidx_eq : b.val.val - k = idx := by omega
              have hrnot : ¬((recs.getD (b.val.val - k) defaultForestRec).1.1.1 = true) := by
                rw [hidx_eq, hrfalse]; exact Bool.false_ne_true
              have hge : initL.length ≤ idx := by
                by_contra hlt'; exact hrnot (hidx_eq ▸ (hisRoot_iff idx hidx).2 (by omega))
              have hpar_lt : (recs.getD idx defaultForestRec).2.1.1 < idx := by
                have := (htail idx hidx hge).2.2.1; simp only [Nat.zero_add] at this; omega
              constructor
              · apply Subtype.ext; apply Subtype.ext
                dsimp only [par]; rw [dite_eq_right hrnot]; dsimp only; rw [hidx_eq]
                exact heqa
              · intro heq
                have := congrArg (fun z => z.val.val) heq; omega
          · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
              Prod.mk.injEq] at h3
            obtain ⟨_, _, w, hw, _, heqb⟩ := h3; omega
        · rintro ⟨hpar_eq, hba⟩
          have hrnot : ¬((recs.getD (b.val.val - k) defaultForestRec).1.1.1 = true) := by
            intro hr
            have : par b = b := by dsimp only [par]; rw [dite_eq_left hr]
            exact hba (this.symm.trans hpar_eq)
          have hval : a.val.val = k + (recs.getD (b.val.val - k) defaultForestRec).2.1.1 := by
            have := congrArg (fun z => z.val.val) hpar_eq
            dsimp only [par] at this; rw [dite_eq_right hrnot] at this
            exact this.symm
          apply List.mem_append_left
          apply List.mem_append_right
          simp only [List.mem_map, List.mem_filter, List.mem_range, Bool.not_eq_true',
            Prod.mk.injEq]
          exact ⟨b.val.val - k, ⟨hb.2, Bool.eq_false_iff.2 hrnot⟩, hval.symm, by omega⟩
      rw [hpar_iff u v, hpar_iff v u]
      constructor
      · rintro (⟨h1, _⟩ | ⟨h2, _⟩)
        · exact Or.inr h1
        · exact Or.inl h2
      · rintro (h1 | h2)
        · exact Or.inr ⟨h1, hne⟩
        · exact Or.inl ⟨h2, hne.symm⟩

/-! ### Correctness of `oddAntiToBinCSP` -/

private theorem flattenLevel_sound_forward : ∀ (m base : ℕ)
    (L : List ((Bool × (ℕ × ℕ)) × PureNormFormula (2 * m + 2)))
    (α : ℕ → Bool) (req : ℕ → Bool),
    (∀ idx < L.length, (L.getD idx ((true, (0, 0)), [])).1.1 = true → req idx = true) →
    (∀ idx < L.length, req idx = true →
      evalPureNorm false false (L.getD idx ((true, (0, 0)), [])).2 α = true) →
    let recs := flattenLevel m base L
    ∃ η : ℕ → ℕ,
      (∀ idx < L.length, req idx = true → η (base + idx) ≠ 0) ∧
      (∀ idx < recs.length,
        let r := recs.getD idx defaultForestRec
        η (base + idx) ≤ r.1.2 ∧ (r.1.1.1 = true → η (base + idx) ≠ 0)) ∧
      (∀ idx < recs.length, L.length ≤ idx →
        let r := recs.getD idx defaultForestRec
        η r.2.1.1 = r.2.1.2 + 1 → η (base + idx) ≠ 0) ∧
      (∀ idx < recs.length,
        let r := recs.getD idx defaultForestRec
        r.1.1.2 = true → η (base + idx) ≠ 0 →
          ∃ b < r.2.2.length, η (base + idx) = b + 1 ∧
            ∀ v ∈ r.2.2.getD b [], α v = false)
  | 0, base, L, α, req, hroot_req, hsat => by
    classical
    have hex : ∀ idx, ∃ val : ℕ,
        (idx < L.length →
          val ≤ (L.getD idx ((true, (0, 0)), [])).2.length ∧
          (req idx = true → ∃ b < (L.getD idx ((true, (0, 0)), [])).2.length,
            val = b + 1 ∧ ∀ v ∈ (L.getD idx ((true, (0, 0)), [])).2.getD b [], α v = false) ∧
          (req idx = false → val = 0)) := by
      intro idx
      by_cases hidx : idx < L.length
      · by_cases hr : req idx = true
        · have hev := hsat idx hidx hr
          simp only [evalPureNorm_zero, evalPureNorm_succ, Bool.false_eq_true, ↓reduceIte,
            List.any_eq_true,
            List.all_eq_true, Bool.not_eq_true'] at hev
          obtain ⟨conj, hconj, hall⟩ := hev
          obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.1 hconj
          refine ⟨b + 1, fun _ => ⟨by omega, fun _ => ⟨b, hb, rfl, ?_⟩, fun hf => by
            rw [hr] at hf; exact Bool.noConfusion hf⟩⟩
          intro v hv
          rw [List.getD_eq_getElem _ _ hb] at hv
          exact hall v hv
        · have hrf : req idx = false := Bool.eq_false_iff.2 hr
          exact ⟨0, fun _ => ⟨Nat.zero_le _, fun h => (hr h).elim, fun _ => rfl⟩⟩
      · exact ⟨0, fun h => (hidx h).elim⟩
    choose val hval using hex
    refine ⟨fun u => val (u - base), ?_, ?_, ?_, ?_⟩
    · intro idx hidx hr
      obtain ⟨_, hact, _⟩ := hval idx hidx
      obtain ⟨b, _, hveq, _⟩ := hact hr
      dsimp only; rw [Nat.add_sub_cancel_left, hveq]; omega
    · intro idx hidx
      have hidx' : idx < L.length := by simpa [flattenLevel] using hidx
      dsimp only
      rw [List.getD_eq_getElem _ _ hidx]
      simp only [flattenLevel, List.getElem_map]
      rw [Nat.add_sub_cancel_left]
      obtain ⟨hle, hact, _⟩ := hval idx hidx'
      rw [List.getD_eq_getElem _ _ hidx'] at hle hact
      refine ⟨hle, fun hrt => ?_⟩
      have hreq : req idx = true :=
        hroot_req idx hidx' (by rw [List.getD_eq_getElem _ _ hidx']; exact hrt)
      obtain ⟨b, _, hveq, _⟩ := hact hreq
      rw [hveq]; omega
    · intro idx hidx hge; simp [flattenLevel] at hidx; omega
    · intro idx hidx; dsimp only; intro _ hne0
      have hidx' : idx < L.length := by simpa [flattenLevel] using hidx
      rw [List.getD_eq_getElem _ _ hidx]
      simp only [flattenLevel, List.getElem_map]
      rw [Nat.add_sub_cancel_left] at hne0 ⊢
      obtain ⟨_, hact, h0⟩ := hval idx hidx'
      have hreq : req idx = true := by
        by_contra hnr
        exact hne0 (h0 (Bool.eq_false_iff.2 hnr))
      obtain ⟨b, hb, hveq, hall⟩ := hact hreq
      rw [List.getD_eq_getElem _ _ hidx'] at hb hall
      exact ⟨b, hb, hveq, hall⟩
  | m + 1, base, L, α, req, hroot_req, hsat => by
    classical
    have hlen := flattenLevel_succ_length m base L
    have hex : ∀ idx, ∃ val : ℕ,
        (idx < L.length →
          val ≤ (L.getD idx ((true, (0, 0)), [])).2.length ∧
          (req idx = true → ∃ a < (L.getD idx ((true, (0, 0)), [])).2.length,
            val = a + 1 ∧
            ∀ sub ∈ (L.getD idx ((true, (0, 0)), [])).2.getD a [],
              evalPureNorm false false sub α = true) ∧
          (req idx = false → val = 0)) := by
      intro idx
      by_cases hidx : idx < L.length
      · by_cases hr : req idx = true
        · have hev := hsat idx hidx hr
          rw [evalPureNorm_succ] at hev
          simp only [Bool.false_eq_true, ↓reduceIte, List.any_eq_true] at hev
          obtain ⟨conj, hconj, hall⟩ := hev
          rw [evalPureNorm_succ] at hall
          simp only [↓reduceIte, List.all_eq_true] at hall
          obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.1 hconj
          refine ⟨a + 1, fun _ => ⟨by omega, fun _ => ⟨a, ha, rfl, ?_⟩, fun hf => by
            rw [hr] at hf; exact Bool.noConfusion hf⟩⟩
          intro sub hsub
          rw [List.getD_eq_getElem _ _ ha] at hsub
          exact hall sub hsub
        · have hrf : req idx = false := Bool.eq_false_iff.2 hr
          exact ⟨0, fun _ => ⟨Nat.zero_le _, fun h => (hr h).elim, fun _ => rfl⟩⟩
      · exact ⟨0, fun h => (hidx h).elim⟩
    choose val hval using hex
    let req' : ℕ → Bool := fun c =>
      let item := (flattenChildren m base L).getD c ((true, (0, 0)), [])
      decide (val (item.1.2.1 - base) = item.1.2.2 + 1)
    have hroot_req' : ∀ c < (flattenChildren m base L).length,
        ((flattenChildren m base L).getD c ((true, (0, 0)), [])).1.1 = true → req' c = true := by
      intro c hc hrt
      have hmem : (flattenChildren m base L).getD c ((true, (0, 0)), []) ∈
          flattenChildren m base L := by
        rw [List.getD_eq_getElem _ _ hc]; exact List.getElem_mem hc
      obtain ⟨_, _, _, _, _, _, heq⟩ := mem_flattenChildren_iff.1 hmem
      rw [heq] at hrt; exact Bool.noConfusion hrt
    have hsat' : ∀ c < (flattenChildren m base L).length, req' c = true →
        evalPureNorm false false
          ((flattenChildren m base L).getD c ((true, (0, 0)), [])).2 α = true := by
      intro c hc hrc
      have hmem : (flattenChildren m base L).getD c ((true, (0, 0)), []) ∈
          flattenChildren m base L := by
        rw [List.getD_eq_getElem _ _ hc]; exact List.getElem_mem hc
      obtain ⟨idx, hidx, a, ha, sub, hsub, heq⟩ := mem_flattenChildren_iff.1 hmem
      simp only [req', heq, Nat.add_sub_cancel_left, decide_eq_true_eq] at hrc
      obtain ⟨_, hact, h0⟩ := hval idx hidx
      have hreq_idx : req idx = true := by
        by_contra hnr
        have := h0 (Bool.eq_false_iff.2 hnr); omega
      obtain ⟨a', _, hveq, hall⟩ := hact hreq_idx
      have ha_eq : a' = a := by omega
      subst ha_eq
      rw [heq]
      exact hall sub hsub
    obtain ⟨η', hη'_req, hη'_dom, hη'_par, hη'_leaf⟩ :=
      flattenLevel_sound_forward m (base + L.length) (flattenChildren m base L) α req'
        hroot_req' hsat'
    obtain ⟨_, hhead', _, htail', _⟩ :=
      flattenLevel_struct m (base + L.length) (flattenChildren m base L)
    let η : ℕ → ℕ := fun u => if u < base + L.length then val (u - base) else η' u
    refine ⟨η, ?_, ?_, ?_, ?_⟩
    · intro idx hidx hr
      simp only [η, show base + idx < base + L.length by omega, ↓reduceIte, Nat.add_sub_cancel_left]
      obtain ⟨_, hact, _⟩ := hval idx hidx
      obtain ⟨a, _, hveq, _⟩ := hact hr
      rw [hveq]; omega
    · intro idx hidx
      dsimp only
      by_cases hlt : idx < L.length
      · rw [flattenLevel_succ_getD_left hlt]
        simp only [η, show base + idx < base + L.length by omega, ↓reduceIte,
          Nat.add_sub_cancel_left]
        obtain ⟨hle, hact, _⟩ := hval idx hlt
        rw [List.getD_eq_getElem _ _ hlt] at hle hact
        refine ⟨hle, fun hrt => ?_⟩
        have hreq := hroot_req idx hlt (by rw [List.getD_eq_getElem _ _ hlt]; exact hrt)
        obtain ⟨a, _, hveq, _⟩ := hact hreq
        rw [hveq]; omega
      · rw [flattenLevel_succ_getD_right (by omega) hidx]
        have hc_lt : idx - L.length <
            (flattenLevel m (base + L.length) (flattenChildren m base L)).length := by omega
        have heq_u : base + idx = (base + L.length) + (idx - L.length) := by omega
        have hnot_u : ¬(base + idx < base + L.length) := by omega
        have hdom_c := hη'_dom (idx - L.length) hc_lt
        dsimp only at hdom_c
        rw [show η (base + idx) = η' (base + L.length + (idx - L.length)) by
          simp only [η, hnot_u, ↓reduceIte]; rw [heq_u]]
        exact hdom_c
    · intro idx hidx hge
      dsimp only
      rw [flattenLevel_succ_getD_right hge hidx]
      have hc_lt : idx - L.length <
          (flattenLevel m (base + L.length) (flattenChildren m base L)).length := by omega
      have heq_u : base + idx = (base + L.length) + (idx - L.length) := by omega
      have hnot_u : ¬(base + idx < base + L.length) := by omega
      by_cases hch : idx - L.length < (flattenChildren m base L).length
      · have hpar := (hhead' (idx - L.length) hch).2.2.2
        have hmem : (flattenChildren m base L).getD (idx - L.length) ((true, (0, 0)), []) ∈
            flattenChildren m base L := by
          rw [List.getD_eq_getElem _ _ hch]; exact List.getElem_mem hch
        obtain ⟨pidx, hpidx, a, _, _, _, heq⟩ := mem_flattenChildren_iff.1 hmem
        intro hact_p
        have hlt_p : ((flattenLevel m (base + L.length) (flattenChildren m base L)).getD
            (idx - L.length) defaultForestRec).2.1.1 < base + L.length := by
          rw [hpar, heq]; dsimp only; omega
        simp only [η, hlt_p, ↓reduceIte] at hact_p
        have hreq_c : req' (idx - L.length) = true := by
          simp only [req', decide_eq_true_eq]
          rw [← hpar]; exact hact_p
        rw [show η (base + idx) = η' (base + L.length + (idx - L.length)) by
          simp only [η, hnot_u, ↓reduceIte]; rw [heq_u]]
        exact hη'_req (idx - L.length) hch hreq_c
      · have hlo := (htail' (idx - L.length) hc_lt (by omega)).2.1
        intro hact_p
        have hnot_p : ¬(((flattenLevel m (base + L.length) (flattenChildren m base L)).getD
            (idx - L.length) defaultForestRec).2.1.1 < base + L.length) := by omega
        simp only [η, hnot_p, ↓reduceIte] at hact_p
        rw [show η (base + idx) = η' (base + L.length + (idx - L.length)) by
          simp only [η, hnot_u, ↓reduceIte]; rw [heq_u]]
        exact hη'_par (idx - L.length) hc_lt (by omega) hact_p
    · intro idx hidx; dsimp only; intro hlf hne0
      by_cases hlt : idx < L.length
      · rw [flattenLevel_succ_getD_left hlt] at hlf; exact Bool.noConfusion hlf
      · rw [flattenLevel_succ_getD_right (by omega) hidx] at hlf ⊢
        have hc_lt : idx - L.length <
            (flattenLevel m (base + L.length) (flattenChildren m base L)).length := by omega
        have heq_u : base + idx = (base + L.length) + (idx - L.length) := by omega
        have hnot_u : ¬(base + idx < base + L.length) := by omega
        have hη_eq : η (base + idx) = η' (base + L.length + (idx - L.length)) := by
          simp only [η, hnot_u, ↓reduceIte]; rw [heq_u]
        rw [hη_eq] at hne0 ⊢
        exact hη'_leaf (idx - L.length) hc_lt hlf hne0

private theorem flattenLevel_sound_backward : ∀ (m base : ℕ)
    (L : List ((Bool × (ℕ × ℕ)) × PureNormFormula (2 * m + 2)))
    (α : ℕ → Bool) (η : ℕ → ℕ),
    let recs := flattenLevel m base L
    (∀ idx < recs.length, η (base + idx) ≤ (recs.getD idx defaultForestRec).1.2) →
    (∀ idx < recs.length, L.length ≤ idx →
      let r := recs.getD idx defaultForestRec
      η r.2.1.1 = r.2.1.2 + 1 → η (base + idx) ≠ 0) →
    (∀ idx < recs.length,
      let r := recs.getD idx defaultForestRec
      r.1.1.2 = true → η (base + idx) ≠ 0 →
        ∀ v ∈ r.2.2.getD (η (base + idx) - 1) [], α v = false) →
    ∀ idx < L.length, η (base + idx) ≠ 0 →
      evalPureNorm false false (L.getD idx ((true, (0, 0)), [])).2 α = true
  | 0, base, L, α, η, hdom, _, hleaf, idx, hidx, hne0 => by
    have hidxR : idx < (flattenLevel 0 base L).length := by simpa [flattenLevel] using hidx
    have hrec : (flattenLevel 0 base L).getD idx defaultForestRec =
        ((((L[idx]'hidx).1.1, true), (L[idx]'hidx).2.length),
          ((L[idx]'hidx).1.2, (L[idx]'hidx).2)) := by
      rw [List.getD_eq_getElem _ _ hidxR]; simp [flattenLevel]
    have hle := hdom idx hidxR
    have hall := hleaf idx hidxR (by rw [hrec]) hne0
    rw [hrec] at hle hall
    dsimp only at hle hall
    have hb : η (base + idx) - 1 < (L[idx]'hidx).2.length := by omega
    rw [List.getD_eq_getElem _ _ hidx]
    simp only [evalPureNorm_zero, evalPureNorm_succ, Bool.false_eq_true, ↓reduceIte,
      List.any_eq_true,
      List.all_eq_true, Bool.not_eq_true']
    refine ⟨(L[idx]'hidx).2[η (base + idx) - 1]'hb, List.getElem_mem hb, fun v hv => ?_⟩
    rw [List.getD_eq_getElem _ _ hb] at hall
    exact hall v hv
  | m + 1, base, L, α, η, hdom, hpar, hleaf, idx, hidx, hne0 => by
    have hlen := flattenLevel_succ_length m base L
    have hle := hdom idx (by omega)
    rw [flattenLevel_succ_getD_left hidx] at hle
    dsimp only at hle
    have ha : η (base + idx) - 1 < (L[idx]'hidx).2.length := by omega
    have hih : ∀ c < (flattenChildren m base L).length, η ((base + L.length) + c) ≠ 0 →
        evalPureNorm false false
          ((flattenChildren m base L).getD c ((true, (0, 0)), [])).2 α = true := by
      apply flattenLevel_sound_backward m (base + L.length) (flattenChildren m base L) α η
      · intro c hc
        have hlt_c : L.length + c < (flattenLevel (m + 1) base L).length := by omega
        have h1 := hdom (L.length + c) hlt_c
        rw [flattenLevel_succ_getD_right (by omega) hlt_c, Nat.add_sub_cancel_left,
          show base + (L.length + c) = (base + L.length) + c by omega] at h1
        exact h1
      · intro c hc hge
        have hlt_c : L.length + c < (flattenLevel (m + 1) base L).length := by omega
        have h1 := hpar (L.length + c) hlt_c (by omega)
        dsimp only at h1 ⊢
        rw [flattenLevel_succ_getD_right (by omega) hlt_c, Nat.add_sub_cancel_left,
          show base + (L.length + c) = (base + L.length) + c by omega] at h1
        exact h1
      · intro c hc
        have hlt_c : L.length + c < (flattenLevel (m + 1) base L).length := by omega
        have h1 := hleaf (L.length + c) hlt_c
        dsimp only at h1 ⊢
        rw [flattenLevel_succ_getD_right (by omega) hlt_c, Nat.add_sub_cancel_left,
          show base + (L.length + c) = (base + L.length) + c by omega] at h1
        exact h1
    obtain ⟨_, hhead', _, _, _⟩ :=
      flattenLevel_struct m (base + L.length) (flattenChildren m base L)
    rw [List.getD_eq_getElem _ _ hidx]
    rw [evalPureNorm_succ]
    simp only [Bool.false_eq_true, ↓reduceIte, List.any_eq_true]
    refine ⟨(L[idx]'hidx).2[η (base + idx) - 1]'ha, List.getElem_mem ha, ?_⟩
    rw [evalPureNorm_succ]
    simp only [↓reduceIte, List.all_eq_true]
    intro sub hsub
    have hmem : ((false, (base + idx, η (base + idx) - 1)), sub) ∈ flattenChildren m base L := by
      rw [mem_flattenChildren_iff]
      refine ⟨idx, hidx, η (base + idx) - 1, ?_, sub, ?_, rfl⟩
      · rw [List.getD_eq_getElem _ _ hidx]; exact ha
      · rw [List.getD_eq_getElem _ _ hidx, List.getD_eq_getElem _ _ ha]; exact hsub
    obtain ⟨c, hc, hcelem⟩ := List.mem_iff_getElem.1 hmem
    have hclt_rest : c < (flattenLevel m (base + L.length) (flattenChildren m base L)).length :=
      lt_of_lt_of_le hc (length_le_flattenLevel m _ _)
    have hpar_c := (hhead' c hc).2.2.2
    rw [List.getD_eq_getElem _ _ hc, hcelem] at hpar_c
    have hact_c : η ((base + L.length) + c) ≠ 0 := by
      have hlt_c : L.length + c < (flattenLevel (m + 1) base L).length := by omega
      have h1 := hpar (L.length + c) hlt_c (by omega)
      dsimp only at h1
      rw [flattenLevel_succ_getD_right (by omega) hlt_c, Nat.add_sub_cancel_left,
        show base + (L.length + c) = (base + L.length) + c by omega] at h1
      apply h1
      rw [hpar_c]; dsimp only; omega
    have hev_c := hih c hc hact_c
    rw [List.getD_eq_getElem _ _ hc, hcelem] at hev_c
    exact hev_c

theorem oddAntiToBinCSP_mem_iff (m : ℕ) (I : PureNormSATInstance (2 * m + 3)) :
    I ∈ WeightedAntiMonotoneNormSAT (2 * m + 3) ↔ oddAntiToBinCSP m I ∈ BinCSP := by
  dsimp only [oddAntiToBinCSP]
  split_ifs with hlt
  · have hlt' : I.numVars < I.weight := by simpa using hlt
    constructor
    · rintro ⟨x, hwx, _⟩
      have hcard := Cslib.BitString.weight_le x; rw [Fintype.card_fin] at hcard; omega
    · exact fun h => (unsatBinCSP_not_mem h).elim
  · have hle : I.weight ≤ I.numVars := Nat.le_of_not_lt (by simpa using hlt)
    have hk : min I.numVars I.weight = I.weight := Nat.min_eq_right hle
    simp only [hk]
    set k := I.weight
    set n := I.numVars
    set initL : List ((Bool × (ℕ × ℕ)) × PureNormFormula (2 * m + 2)) :=
      I.formula.map fun psi => ((true, (0, 0)), psi)
    set recs := flattenLevel m 0 initL
    set R := recs.length
    obtain ⟨_, hhead, _, htail, hleaf_len⟩ := flattenLevel_struct m 0 initL
    have hinit_root : ∀ idx < initL.length, (initL.getD idx ((true, (0, 0)), [])).1.1 = true := by
      intro idx hidx
      rw [List.getD_eq_getElem _ _ hidx]; simp [initL]
    have hisRoot_iff : ∀ idx < R, (recs.getD idx defaultForestRec).1.1.1 = true ↔
        idx < initL.length := by
      intro idx hidx
      by_cases hlt' : idx < initL.length
      · rw [(hhead idx hlt').2.1, hinit_root idx hlt']; simp [hlt']
      · rw [(htail idx hidx (by omega)).1]; simp [hlt']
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
      have hsat_init : ∀ idx < initL.length, (fun _ => true) idx = true →
          evalPureNorm false false (initL.getD idx ((true, (0, 0)), [])).2
            (bitAssign x) = true := by
        intro idx hidx _
        have hidx' : idx < I.formula.length := by simpa [initL] using hidx
        rw [List.getD_eq_getElem _ _ hidx]
        simp only [initL, List.getElem_map]
        rw [evalPureNorm_succ] at hev
        simp only [↓reduceIte, List.all_eq_true] at hev
        exact hev I.formula[idx] (List.getElem_mem hidx')
      obtain ⟨ηF, _, hηF_dom, hηF_par, hηF_leaf⟩ :=
        flattenLevel_sound_forward m 0 initL (bitAssign x) (fun _ => true)
          (fun _ _ _ => rfl) hsat_init
      let η : ℕ → ℕ := fun u => if u < k then L.getD u 0 else ηF (u - k)
      refine ⟨η, ?_, ?_⟩
      · intro u hu
        have hu_lt : u < k + R := List.mem_range.1 hu
        by_cases huk : u < k
        · apply List.mem_append_left
          simp only [List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq, η, huk,
            ↓reduceIte]
          exact ⟨u, huk, L.getD u 0, (hLmem u huk).1, rfl, rfl⟩
        · apply List.mem_append_right
          have hidx : u - k < R := by omega
          simp only [List.mem_flatMap, List.mem_range, η, huk, ↓reduceIte]
          refine ⟨u - k, hidx, ?_⟩
          obtain ⟨hle_b, hne_root⟩ := hηF_dom (u - k) hidx
          rw [Nat.zero_add] at hle_b hne_root
          change ηF (u - k) ≤ (recs.getD (u - k) defaultForestRec).1.2 at hle_b
          by_cases hval0 : ηF (u - k) = 0
          · apply List.mem_append_left
            have hrfalse : (recs.getD (u - k) defaultForestRec).1.1.1 = false :=
              Bool.eq_false_iff.2 fun hrt => hne_root hrt hval0
            simp only [hrfalse, Bool.false_eq_true, ↓reduceIte, hval0, List.mem_singleton,
              Prod.mk.injEq]
            exact ⟨by omega, trivial⟩
          · apply List.mem_append_right
            simp only [List.mem_map, List.mem_range, Prod.mk.injEq]
            exact ⟨ηF (u - k) - 1, by omega, by omega, by omega⟩
      · have hcon_dir : ∀ u v,
            (u, v) ∈ ((List.range k).flatMap fun w₁ =>
              ((List.range k).filter (· != w₁)).map fun w₂ => (w₁, w₂)) ++
              (((List.range R).filter fun idx => !(recs.getD idx defaultForestRec).1.1.1).map
                fun idx => (k + (recs.getD idx defaultForestRec).2.1.1, k + idx)) ++
              (((List.range R).filter fun idx => (recs.getD idx defaultForestRec).1.1.2).flatMap
                fun idx => (List.range k).map fun w => (k + idx, w)) →
            ((u, v), (η u, η v)) ∈
              ((List.range k).flatMap fun w₁ =>
                ((List.range k).filter (· != w₁)).flatMap fun w₂ =>
                  (List.range n).flatMap fun a =>
                    ((List.range n).filter (· != a)).map fun b => ((w₁, w₂), (a, b))) ++
              (((List.range R).filter fun idx => !(recs.getD idx defaultForestRec).1.1.1).flatMap
                fun idx =>
                  let r := recs.getD idx defaultForestRec
                  let pidx := r.2.1.1
                  let pbr := r.2.1.2
                  let pr := recs.getD pidx defaultForestRec
                  (List.range (pr.1.2 + 1)).flatMap fun pv =>
                    ((List.range (r.1.2 + 1)).filter fun cv => pv != pbr + 1 || cv != 0).map
                      fun cv => ((k + pidx, k + idx), (pv, cv))) ++
              (((List.range R).filter fun idx => (recs.getD idx defaultForestRec).1.1.2).flatMap
                fun idx =>
                  let r := recs.getD idx defaultForestRec
                  (List.range k).flatMap fun w =>
                    ((List.range n).map fun a => ((k + idx, w), (0, a))) ++
                    (List.range r.2.2.length).flatMap fun b =>
                      ((List.range n).filter fun a => (r.2.2.getD b []).all (· != a)).map
                        fun a => ((k + idx, w), (b + 1, a))) := by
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
            · -- Forest edge `(k + pidx, k + idx)`
              simp only [List.mem_map, List.mem_filter, List.mem_range, Bool.not_eq_true',
                Prod.mk.injEq] at h2
              obtain ⟨idx, ⟨hidx, hrfalse⟩, rfl, rfl⟩ := h2
              have hge : initL.length ≤ idx := by
                by_contra hlt'; exact Bool.noConfusion
                  (hrfalse.symm.trans ((hisRoot_iff idx hidx).2 (by omega)))
              have hpidx_lt : (recs.getD idx defaultForestRec).2.1.1 < idx := by
                have := (htail idx hidx hge).2.2.1; simp only [Nat.zero_add] at this; omega
              have hpidx_R : (recs.getD idx defaultForestRec).2.1.1 < R := lt_trans hpidx_lt hidx
              have hdom_p := (hηF_dom (recs.getD idx defaultForestRec).2.1.1 hpidx_R).1
              have hdom_c := (hηF_dom idx hidx).1
              rw [Nat.zero_add] at hdom_p hdom_c
              change ηF (recs.getD idx defaultForestRec).2.1.1 ≤
                (recs.getD (recs.getD idx defaultForestRec).2.1.1 defaultForestRec).1.2 at hdom_p
              change ηF idx ≤ (recs.getD idx defaultForestRec).1.2 at hdom_c
              apply List.mem_append_left; apply List.mem_append_right
              simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
                Bool.not_eq_true', Bool.or_eq_true, bne_iff_ne, Prod.mk.injEq, η,
                show ¬(k + (recs.getD idx defaultForestRec).2.1.1 < k) by omega,
                show ¬(k + idx < k) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
              refine ⟨idx, ⟨hidx, hrfalse⟩, ηF (recs.getD idx defaultForestRec).2.1.1,
                by omega, ηF idx, ⟨by omega, ?_⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
              by_cases hact : ηF (recs.getD idx defaultForestRec).2.1.1 =
                  (recs.getD idx defaultForestRec).2.1.2 + 1
              · right; simpa using hηF_par idx hidx hge hact
              · left; exact hact
          · -- Leaf-to-`W` edge `(k + idx, w)`
            simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
              Prod.mk.injEq] at h3
            obtain ⟨idx, ⟨hidx, hlf⟩, w, hw, rfl, rfl⟩ := h3
            apply List.mem_append_right
            simp only [List.mem_flatMap, List.mem_filter, List.mem_range, η,
              show ¬(k + idx < k) by omega, hw, ↓reduceIte, Nat.add_sub_cancel_left]
            refine ⟨idx, ⟨hidx, hlf⟩, w, hw, ?_⟩
            by_cases h0 : ηF idx = 0
            · apply List.mem_append_left
              simp only [List.mem_map, List.mem_range, Prod.mk.injEq, true_and]
              exact ⟨L.getD w 0, (hLmem w hw).1, h0.symm, rfl⟩
            · apply List.mem_append_right
              obtain ⟨b, hb, hveq, hall⟩ := hηF_leaf idx hidx hlf (by simpa using h0)
              rw [Nat.zero_add] at hveq
              simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
                List.all_eq_true, bne_iff_ne, Prod.mk.injEq, true_and]
              refine ⟨b, hb, L.getD w 0, ⟨(hLmem w hw).1, fun a ha heq => ?_⟩, hveq.symm, rfl⟩
              have hax := hall a ha
              rw [heq, (hLmem w hw).2] at hax; exact Bool.noConfusion hax
        intro u _ v _ huv
        rw [Graph.toSimpleGraph_adj] at huv
        obtain ⟨_, hedge | hedge⟩ := huv
        · exact Or.inl (hcon_dir u v hedge)
        · exact Or.inr (hcon_dir v u hedge)
    · -- Backward direction: valid `BinCSP` solution `η` yields weight-`k` satisfying `x`
      rintro ⟨η, hdom, hcon⟩
      have hdomW : ∀ w < k, η w < n := by
        intro w hw
        have hm := hdom w (List.mem_range.2 (by omega))
        rcases List.mem_append.1 hm with h1 | h2
        · simp only [List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq] at h1
          obtain ⟨_, _, a, ha, _, rfl⟩ := h1; exact ha
        · simp only [List.mem_flatMap, List.mem_range] at h2
          obtain ⟨idx, _, h2'⟩ := h2
          rcases List.mem_append.1 h2' with h2a | h2b
          · split_ifs at h2a
            · simp at h2a
            · simp only [List.mem_singleton, Prod.mk.injEq] at h2a; omega
          · simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at h2b
            obtain ⟨_, _, heq, _⟩ := h2b; omega
      have hdomF : ∀ idx < R, η (k + idx) ≤ (recs.getD idx defaultForestRec).1.2 ∧
          ((recs.getD idx defaultForestRec).1.1.1 = true → η (k + idx) ≠ 0) := by
        intro idx hidx
        have hm := hdom (k + idx) (List.mem_range.2 (by omega))
        rcases List.mem_append.1 hm with h1 | h2
        · simp only [List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq] at h1
          obtain ⟨w, hw, _, _, heq, _⟩ := h1; omega
        · simp only [List.mem_flatMap, List.mem_range] at h2
          obtain ⟨idx', _, h2'⟩ := h2
          rcases List.mem_append.1 h2' with h2a | h2b
          · split_ifs at h2a with hrt
            · simp at h2a
            · simp only [List.mem_singleton, Prod.mk.injEq] at h2a
              have hi : idx' = idx := by omega
              subst hi
              exact ⟨by omega, fun h => (hrt h).elim⟩
          · simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at h2b
            obtain ⟨b, hb, heq1, heq2⟩ := h2b
            have hi : idx' = idx := by omega
            subst hi
            exact ⟨by omega, fun _ => by omega⟩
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
              obtain ⟨_, _, _, _, a, _, b, ⟨_, hneb⟩, _, ⟨rfl, rfl⟩⟩ := h1a
              exact hneb heq.symm
            · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
                Prod.mk.injEq] at h2
              obtain ⟨_, _, _, _, _, _, ⟨heq1, _⟩, _⟩ := h2; omega
          · simp only [List.mem_flatMap, List.mem_filter, List.mem_range] at h3
            obtain ⟨idx, _, _, _, h3'⟩ := h3
            rcases List.mem_append.1 h3' with h3a | h3b
            · simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at h3a
              obtain ⟨_, _, ⟨heq1, _⟩, _⟩ := h3a; omega
            · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
                Prod.mk.injEq] at h3b
              obtain ⟨_, _, _, _, ⟨heq1, _⟩, _⟩ := h3b; omega
        · rcases List.mem_append.1 h with h1 | h3
          · rcases List.mem_append.1 h1 with h1a | h2
            · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
                bne_iff_ne, Prod.mk.injEq] at h1a
              obtain ⟨_, _, _, _, a, _, b, ⟨_, hneb⟩, _, ⟨rfl, rfl⟩⟩ := h1a
              exact hneb heq
            · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
                Prod.mk.injEq] at h2
              obtain ⟨_, _, _, _, _, _, ⟨heq1, _⟩, _⟩ := h2; omega
          · simp only [List.mem_flatMap, List.mem_filter, List.mem_range] at h3
            obtain ⟨idx, _, _, _, h3'⟩ := h3
            rcases List.mem_append.1 h3' with h3a | h3b
            · simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at h3a
              obtain ⟨_, _, ⟨heq1, _⟩, _⟩ := h3a; omega
            · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
                Prod.mk.injEq] at h3b
              obtain ⟨_, _, _, _, ⟨heq1, _⟩, _⟩ := h3b; omega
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
      have hpar_sat : ∀ idx < R, initL.length ≤ idx →
          let r := recs.getD idx defaultForestRec
          η (k + r.2.1.1) = r.2.1.2 + 1 → η (k + idx) ≠ 0 := by
        intro idx hidx hge; dsimp only; intro hact
        obtain ⟨hrfalse, _, hpidx_lt, _⟩ := htail idx hidx hge
        simp only [Nat.zero_add] at hpidx_lt
        change (recs.getD idx defaultForestRec).2.1.1 < idx at hpidx_lt
        have hall := hcon (k + (recs.getD idx defaultForestRec).2.1.1)
          (List.mem_range.2 (by omega)) (k + idx) (List.mem_range.2 (by omega)) (by
            rw [Graph.toSimpleGraph_adj]
            refine ⟨by omega, Or.inl ?_⟩
            apply List.mem_append_left; apply List.mem_append_right
            simp only [List.mem_map, List.mem_filter, List.mem_range, Bool.not_eq_true',
              Prod.mk.injEq]
            exact ⟨idx, ⟨hidx, hrfalse⟩, rfl, rfl⟩)
        rcases hall with h | h
        · rcases List.mem_append.1 h with h1 | h3
          · rcases List.mem_append.1 h1 with h1a | h2
            · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
                Prod.mk.injEq] at h1a
              obtain ⟨w₁, hw₁, _, _, _, _, _, _, ⟨heq1, _⟩, _⟩ := h1a; omega
            · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
                Bool.or_eq_true, bne_iff_ne, Prod.mk.injEq] at h2
              obtain ⟨idx', _, pv, _, cv, ⟨_, hcond⟩, ⟨_, heq2⟩, ⟨heqpv, heqcv⟩⟩ := h2
              have hi : idx' = idx := by omega
              subst hi
              rcases hcond with hne1 | hne2
              · exact (hne1 (heqpv.trans hact)).elim
              · exact fun h0 => hne2 (heqcv.trans h0)
          · simp only [List.mem_flatMap, List.mem_filter, List.mem_range] at h3
            obtain ⟨_, _, w, hw, h3'⟩ := h3
            rcases List.mem_append.1 h3' with h3a | h3b
            · simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at h3a
              obtain ⟨_, _, ⟨_, heq2⟩, _⟩ := h3a; omega
            · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
                Prod.mk.injEq] at h3b
              obtain ⟨_, _, _, _, ⟨_, heq2⟩, _⟩ := h3b; omega
        · rcases List.mem_append.1 h with h1 | h3
          · rcases List.mem_append.1 h1 with h1a | h2
            · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
                Prod.mk.injEq] at h1a
              obtain ⟨w₁, hw₁, _, _, _, _, _, _, ⟨heq1, _⟩, _⟩ := h1a; omega
            · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
                Bool.not_eq_true', Prod.mk.injEq] at h2
              obtain ⟨idx', ⟨hidx', hrf'⟩, _, _, _, _, ⟨heq1, heq2⟩, _⟩ := h2
              have hge' : initL.length ≤ idx' := by
                by_contra hlt'; exact Bool.noConfusion
                  (hrf'.symm.trans ((hisRoot_iff idx' hidx').2 (by omega)))
              have hlt' : (recs.getD idx' defaultForestRec).2.1.1 < idx' := by
                have := (htail idx' hidx' hge').2.2.1; simp only [Nat.zero_add] at this; exact this
              omega
          · simp only [List.mem_flatMap, List.mem_filter, List.mem_range] at h3
            obtain ⟨_, _, w, hw, h3'⟩ := h3
            rcases List.mem_append.1 h3' with h3a | h3b
            · simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at h3a
              obtain ⟨_, _, ⟨_, heq2⟩, _⟩ := h3a; omega
            · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
                Prod.mk.injEq] at h3b
              obtain ⟨_, _, _, _, ⟨_, heq2⟩, _⟩ := h3b; omega
      have hleaf_sat : ∀ idx < R,
          let r := recs.getD idx defaultForestRec
          r.1.1.2 = true → η (k + idx) ≠ 0 →
            ∀ v ∈ r.2.2.getD (η (k + idx) - 1) [], bitAssign x v = false := by
        intro idx hidx; dsimp only; intro hlf hne0 v hv
        by_cases hvn : v < n
        · simp only [bitAssign_eq, hvn, ↓reduceDIte, x, decide_eq_false_iff_not, not_exists,
          not_and]
          intro w hw hηw
          have hall := hcon (k + idx) (List.mem_range.2 (by omega)) w
            (List.mem_range.2 (by omega)) (by
              rw [Graph.toSimpleGraph_adj]
              refine ⟨by omega, Or.inl ?_⟩
              apply List.mem_append_right
              simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
                Prod.mk.injEq]
              exact ⟨idx, ⟨hidx, hlf⟩, w, hw, rfl, rfl⟩)
          rcases hall with h | h
          · rcases List.mem_append.1 h with h1 | h3
            · rcases List.mem_append.1 h1 with h1a | h2
              · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
                  Prod.mk.injEq] at h1a
                obtain ⟨w₁, hw₁, _, _, _, _, _, _, ⟨heq1, _⟩, _⟩ := h1a; omega
              · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
                  Prod.mk.injEq] at h2
                obtain ⟨_, _, _, _, _, _, ⟨_, heq2⟩, _⟩ := h2; omega
            · simp only [List.mem_flatMap, List.mem_filter, List.mem_range] at h3
              obtain ⟨idx', _, _, _, h3'⟩ := h3
              rcases List.mem_append.1 h3' with h3a | h3b
              · simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at h3a
                obtain ⟨_, _, _, ⟨heq0, _⟩⟩ := h3a; exact hne0 heq0.symm
              · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
                  List.all_eq_true, bne_iff_ne, Prod.mk.injEq] at h3b
                obtain ⟨b, _, a, ⟨_, hne_all⟩, ⟨heq1, _⟩, ⟨heqb, heqa⟩⟩ := h3b
                have hi : idx' = idx := by omega
                subst hi
                have hb_eq : b = η (k + idx') - 1 := by omega
                subst hb_eq
                exact hne_all v hv (heqa.trans hηw).symm
          · rcases List.mem_append.1 h with h1 | h3
            · rcases List.mem_append.1 h1 with h1a | h2
              · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
                  Prod.mk.injEq] at h1a
                obtain ⟨_, _, w₂, hw₂, _, _, _, _, ⟨_, heq2⟩, _⟩ := h1a; omega
              · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
                  Prod.mk.injEq] at h2
                obtain ⟨_, _, _, _, _, _, ⟨heq1, _⟩, _⟩ := h2; omega
            · simp only [List.mem_flatMap, List.mem_filter, List.mem_range] at h3
              obtain ⟨idx', _, _, _, h3'⟩ := h3
              rcases List.mem_append.1 h3' with h3a | h3b
              · simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at h3a
                obtain ⟨_, _, ⟨heq1, _⟩, _⟩ := h3a; omega
              · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
                  Prod.mk.injEq] at h3b
                obtain ⟨_, _, _, _, ⟨heq1, _⟩, _⟩ := h3b; omega
        · simp [bitAssign_eq, hvn]
      have hback := flattenLevel_sound_backward m 0 initL (bitAssign x) (fun u => η (k + u))
        (fun idx hidx => by simpa using (hdomF idx hidx).1)
        (fun idx hidx hge hact => by simpa using hpar_sat idx hidx hge hact)
        (fun idx hidx => by
          dsimp only; intro hlf hne0; rw [Nat.zero_add] at hne0 ⊢
          exact hleaf_sat idx hidx hlf hne0)
      rw [evalPureNorm_succ]
      simp only [↓reduceIte, List.all_eq_true]
      intro psi hpsi
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hpsi
      have hidx_init : idx < initL.length := by simpa [initL] using hidx
      have hidx_R : idx < R := lt_of_lt_of_le hidx_init (length_le_flattenLevel m 0 initL)
      have hrt : (recs.getD idx defaultForestRec).1.1.1 = true :=
        (hisRoot_iff idx hidx_R).2 hidx_init
      have hne0 : η (k + idx) ≠ 0 := (hdomF idx hidx_R).2 hrt
      have hev_i := hback idx hidx_init (by simpa using hne0)
      rw [List.getD_eq_getElem _ _ hidx_init] at hev_i
      simpa [initL] using hev_i


end

end Papers.arxiv_2208_12543
