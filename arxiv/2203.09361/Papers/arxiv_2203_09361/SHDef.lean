module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Borgwardt, Jörg Hoffmann, Alisa
   Kovtunova, Markus Krötzsch, Bernhard Nebel, Marcel Steinmetz, "Expressivity of Planning with
   Horn Description Logic Ontologies (Technical Report)", arXiv:2203.09361,
   https://arxiv.org/abs/2203.09361. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09361.DLATMSound
public import Papers.arxiv_2203_09361.DLATMModel
public import Papers.arxiv_2203_09361.HornSROIQHard
import Mathlib.Tactic.Linarith

/-!
# $\mathcal{SH}$ ATM Reduction: Definitions, Well-Formedness, and Soundness

This module defines the $\mathcal{SH}$ ATM reduction (`mkSHATMTBox`, `shMismatchCQ`, `shBadUCQ`,
`mkSHATMDomain`, `mkSHATMTask`) and proves TBox well-formedness (`mkSHATMTBox_wellFormed`) and
soundness (`sh_sound`). Completeness, polynomial encoding size, and `sh_no_poly_compilation` are
proved in `Papers.arxiv_2203_09361.SH`.
-/

public section

namespace Papers.arxiv_2203_09361

open Turing Turing.MultiTapeTM

/-! ### $\mathcal{SH}$ Roles, Concepts, Modalities, and TBox -/

/-- Base step/tree role `r` in the $\mathcal{SH}$ reduction. -/
@[expose] def shR : ℕ := 0

/-- Transitive super-role `t` (`r ⊑ t`, `trans(t)`) in the $\mathcal{SH}$ reduction. -/
@[expose] def shT : ℕ := 1

/-- Role signature of the $\mathcal{SH}$ ATM TBox. -/
@[expose] def shRoles : List ℕ := [shR, shT]

/-- Bridge midpoint concept between consecutive configurations (`u -r-> br -r-> v`). -/
@[expose] def shCfg0 : ℕ := cId 25 0

/-- First leaf-tail concept (`x -r-> tail1`). -/
@[expose] def shTail1 : ℕ := cId 27 0

/-- Second leaf-tail concept (`tail1 -r-> tail2`). -/
@[expose] def shTail2 : ℕ := cId 28 0

/-- Bit-`d` tail marker for the source leaf `x`. -/
@[expose] def shP (d : ℕ) : ℕ := cId 29 d

/-- Bit-`d` tail marker for the target leaf `y`. -/
@[expose] def shQ (d : ℕ) : ℕ := cId 30 d

/-- Positive witness concept for `dLevel D ∧ ¬ dCurBit`. -/
@[expose] def shNotCurBit : ℕ := cId 31 0

/-- Positive witness concept for `dLevel D ∧ ¬ dExpBit`. -/
@[expose] def shNotExpBit : ℕ := cId 32 0

/-- Extra concept names used by the $\mathcal{SH}$ ATM TBox beyond `atmDLConcepts`. -/
@[expose] def shExtraConcepts (D : ℕ) : List ℕ :=
  [shCfg0, shTail1, shTail2, shNotCurBit, shNotExpBit] ++
  (List.range D).map shP ++ (List.range D).map shQ

/-- $\mathcal{SH}$ modality instantiation for `atmDLGCIs`. -/
@[expose] def shMod : DLMod where
  treeEx d C := .existsR shR (.and (.atom (dLevel (d + 1))) C)
  treeAll d C := .forallR shR (.imp (.atom (dLevel (d + 1))) C)
  stepEx C := .existsR shR (.and (.atom shCfg0) (.existsR shR (.and (.atom dCfg) C)))
  stepAll C := .forallR shR (.imp (.atom shCfg0) (.forallR shR (.imp (.atom dCfg) C)))

/-- Extra $\mathcal{SH}$ GCIs: root-to-initial-configuration bridge, leaf tails, and
`shP`/`shQ`/`shNotCurBit`/`shNotExpBit` propagation. -/
@[expose] def shExtraGCIs (n B tapeBits : ℕ) : List DLGCI :=
  let D := B + tapeBits + 1
  [ (.atom cInitRoot, .existsR shR (.and (.atom dCfg) (.atom dInitNode))),
    (.atom (dLevel D), .existsR shR (.and (.atom shTail1) (.existsR shR (.atom shTail2)))),
    (.and (.atom (dLevel D)) (.neg (.atom dCurBit)), .atom shNotCurBit),
    (.and (.atom (dLevel D)) (.neg (.atom dExpBit)), .atom shNotExpBit) ] ++
  ((List.range (n + 2)).flatMap fun m =>
    (List.range 3).map fun s =>
      (.and (.atom cInitRoot) (.atom (cInSym m s)),
        .forallR shR (.imp (.atom dCfg) (.atom (cInSym m s))))) ++
  ((List.range D).flatMap fun d =>
    [ (.and (.atom (dLevel D)) (.atom (dAddrBit d)),
        .forallR shR (.imp (.atom shTail1) (.atom (shP d)))),
      (.and (.atom (dLevel D)) (.neg (.atom (dAddrBit d))),
        .forallR shR (.imp (.atom shTail1) (.forallR shR (.imp (.atom shTail2) (.atom (shP d)))))),
      (.and (.atom (dLevel D)) (.atom (dAddrBit d)),
        .forallR shR (.imp (.atom shTail1) (.atom (shQ d)))),
      (.and (.atom (dLevel D)) (.neg (.atom (dAddrBit d))),
        .forallR shR (.imp (.atom shTail1)
          (.forallR shR (.imp (.atom shTail2) (.atom (shQ d)))))) ])

/-- Complete $\mathcal{SH}$ TBox encoding the ATM `tbl` for input length `n` and depth `B`. -/
@[expose] def mkSHATMTBox (tbl : ATMTable) (n B : ℕ) : SHTBox :=
  let D := B + tapeBitsOf tbl.kT + 1
  { concepts := atmDLConcepts tbl n B ++ shExtraConcepts D
    roles := shRoles
    gcis := atmDLGCIs tbl n B shMod ++ shExtraGCIs n B (tapeBitsOf tbl.kT)
    roleSubs := [(shR, shT)]
    transRoles := [shT] }

/-! ### $\mathcal{SH}$ Mismatch CQs and eKAB Task -/

/-- Variable ID for step `j` along the `u → x` chain (`vX 0 = 0`, `vX (j+1) = 3 + j`). -/
@[expose] def shVarX (j : ℕ) : ℕ := if j = 0 then 0 else 2 + j

/-- Variable ID for step `j` along the `v → y` chain (`vY 0 = 2`, `vY (j+1) = 3 + D + j`). -/
@[expose] def shVarY (D j : ℕ) : ℕ := if j = 0 then 2 else 2 + D + j

/-- Start variable ID of the bit-`d` comparison block (`2*D + 8` variables per bit). -/
@[expose] def shBitBlk (D d : ℕ) : ℕ := 3 + 2 * D + d * (2 * D + 8)

/-- Variable ID for step `j` along the left leg `z_d → w_d` (length `D + 2`). -/
@[expose] def shVarL (D d j : ℕ) : ℕ := shBitBlk D d + j

/-- Variable ID for step `j` along the right leg `z_d → w'_d` (length `D + 4`). -/
@[expose] def shVarR (D d j : ℕ) : ℕ :=
  if j = 0 then shBitBlk D d else shBitBlk D d + (D + 2) + j

/-- Boolean CQ detecting a leaf-bit discrepancy (`flip = false`: `Exp ∧ ¬Cur`;
`flip = true`: `¬Exp ∧ Cur`) between leaves `x` and `y` at identical address across `u → v`. -/
@[expose] def shMismatchCQ (D : ℕ) (flip : Bool) : CQ :=
  let totalVars := 3 + 2 * D + D * (2 * D + 8)
  let xLeaf := shVarX D
  let yLeaf := shVarY D D
  let bridgeAtoms : List CQAtom :=
    [ .concept dCfg (.var 0), .role shR (.var 0) (.var 1), .concept shCfg0 (.var 1),
      .role shR (.var 1) (.var 2), .concept dCfg (.var 2) ]
  let xAtoms : List CQAtom :=
    (List.range D).flatMap fun j =>
      [ .role shR (.var (shVarX j)) (.var (shVarX (j + 1))),
        .concept (dLevel (j + 1)) (.var (shVarX (j + 1))) ]
  let yAtoms : List CQAtom :=
    (List.range D).flatMap fun j =>
      [ .role shR (.var (shVarY D j)) (.var (shVarY D (j + 1))),
        .concept (dLevel (j + 1)) (.var (shVarY D (j + 1))) ]
  let valAtoms : List CQAtom :=
    if flip then [ .concept shNotExpBit (.var xLeaf), .concept dCurBit (.var yLeaf) ]
    else [ .concept dExpBit (.var xLeaf), .concept shNotCurBit (.var yLeaf) ]
  let bitAtoms : List CQAtom :=
    (List.range D).flatMap fun d =>
      let wL := shVarL D d (D + 2)
      let wR := shVarR D d (D + 4)
      [ .role shT (.var xLeaf) (.var wL), .concept (shP d) (.var wL),
        .role shT (.var yLeaf) (.var wR), .concept (shQ d) (.var wR) ] ++
      ((List.range (D + 2)).map fun j =>
        .role shR (.var (shVarL D d j)) (.var (shVarL D d (j + 1)))) ++
      ((List.range (D + 4)).map fun j =>
        .role shR (.var (shVarR D d j)) (.var (shVarR D d (j + 1))))
  ⟨List.range totalVars, bridgeAtoms ++ xAtoms ++ yAtoms ++ valAtoms ++ bitAtoms⟩

/-- UCQ of all bad witnesses (tape mismatch or rejecting halting state). -/
@[expose] def shBadUCQ (D : ℕ) : UCQ :=
  [shMismatchCQ D false, shMismatchCQ D true, dlRejectCQ]

/-- Single 0-parameter eKAB action firing iff the $\mathcal{SH}$ KB does NOT entail `shBadUCQ D`. -/
@[expose] def shAcceptAction (D : ℕ) : EKABAction :=
  ⟨[], .not (.ucq (shBadUCQ D) []),
    [⟨[], .not (.atom ⟨atmGoalPred, []⟩), [⟨atmGoalPred, []⟩], []⟩]⟩

/-- $\mathcal{SH}$ eKAB domain description for ATM `tbl`, input length `n`, and depth `B`. -/
@[expose] def mkSHATMDomain (tbl : ATMTable) (n B : ℕ) : EKABDomain :=
  let T := mkSHATMTBox tbl n B
  let D := B + tapeBitsOf tbl.kT + 1
  { preds := atmGoalPred :: T.concepts.map conceptPred ++ T.roles.map rolePred
    actions := [shAcceptAction D]
    tbox := T.toTBox }

/-- 1-step $\mathcal{SH}$ eKAB planning task for ATM `tbl`, depth `B`, and word `w`. -/
@[expose] def mkSHATMTask (tbl : ATMTable) (B : ℕ) (w : List Bool) : EKABTask :=
  { domain := mkSHATMDomain tbl w.length B
    objs := [0]
    init := mkATMSROIQInit w
    goal := ⟨atmGoalPred, []⟩ }

/-! ### TBox Well-Formedness and `DLModBounds` -/

theorem shModBounds (tbl : ATMTable) (n B : ℕ) :
    let D := B + tapeBitsOf tbl.kT + 1
    let T := mkSHATMTBox tbl n B
    DLModBounds T.concepts T.roles D shMod 10 (64 * (D + 2) + 64) := by
  intro D T
  have hC : ∀ c ∈ atmDLConcepts tbl n B, c ∈ T.concepts :=
    fun c hc => List.mem_append_left _ hc
  have hCfg : dCfg ∈ T.concepts := hC _ (by simp [atmDLConcepts_def])
  have hLev : ∀ d ≤ D, dLevel d ∈ T.concepts := fun d hd =>
    hC _ (by
      simp only [atmDLConcepts_def, List.mem_append, List.mem_map, List.mem_range]
      left; left; left; left; left; left; left; left; left; left; left; left; left; left; left;
      left; right; exact ⟨d, by omega, rfl⟩)
  have hCfg0 : shCfg0 ∈ T.concepts :=
    List.mem_append_right _ (by simp [shExtraConcepts])
  have hR : shR ∈ T.roles := by simp [T, mkSHATMTBox, shRoles]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd C hC1 hR1; exact ⟨⟨hLev (d + 1) (by omega), hC1⟩, ⟨hR, trivial, hR1⟩⟩
  · intro d hd C hC1 hR1; exact ⟨⟨hLev (d + 1) (by omega), hC1⟩, ⟨hR, trivial, hR1⟩⟩
  · intro C hC1 hR1; exact ⟨⟨hCfg0, hCfg, hC1⟩, ⟨hR, trivial, hR, trivial, hR1⟩⟩
  · intro C hC1 hR1; exact ⟨⟨hCfg0, hCfg, hC1⟩, ⟨hR, trivial, hR, trivial, hR1⟩⟩
  · intro d hd C
    refine ⟨by simp [shMod, DLConcept.astSize_eq3,
      DLConcept.astSize_eq5, DLConcept.astSize_eq7]; omega, ?_⟩
    simp only [shMod, DLConcept.maxId_eq3, DLConcept.maxId_eq5, DLConcept.maxId_eq7,
      shR, dLevel_def, cId_def]; omega
  · intro d hd C
    refine ⟨by simp [shMod, DLConcept.imp_def,
      DLConcept.astSize_eq3, DLConcept.astSize_eq4, DLConcept.astSize_eq6,
      DLConcept.astSize_eq8]; omega, ?_⟩
    simp only [shMod, DLConcept.imp_def,
      DLConcept.maxId_eq3, DLConcept.maxId_eq4, DLConcept.maxId_eq6,
      DLConcept.maxId_eq8, shR, dLevel_def, cId_def]; omega
  · intro C
    refine ⟨by simp [shMod, DLConcept.astSize_eq3,
      DLConcept.astSize_eq5, DLConcept.astSize_eq7]; omega, ?_⟩
    simp only [shMod, DLConcept.maxId_eq3, DLConcept.maxId_eq5, DLConcept.maxId_eq7,
      shR, shCfg0, dCfg_def, cId_def]; omega
  · intro C
    refine ⟨by simp [shMod, DLConcept.imp_def,
      DLConcept.astSize_eq3, DLConcept.astSize_eq4, DLConcept.astSize_eq6,
      DLConcept.astSize_eq8]; omega, ?_⟩
    simp only [shMod, DLConcept.imp_def,
      DLConcept.maxId_eq3, DLConcept.maxId_eq4, DLConcept.maxId_eq6,
      DLConcept.maxId_eq8, shR, shCfg0, dCfg_def, cId_def]; omega

theorem mkSHATMTBox_wellFormed {tbl : ATMTable} {n B : ℕ}
    (hval : tbl.Valid)
    (hNextQ : ∀ r ∈ tbl.rows, ∀ b : Bool, r.nextQ b ≤ tbl.numStates) :
    (mkSHATMTBox tbl n B).WellFormed := by
  set D := B + tapeBitsOf tbl.kT + 1
  set T := mkSHATMTBox tbl n B
  have hC : ∀ c ∈ atmDLConcepts tbl n B, c ∈ T.concepts :=
    fun c hc => List.mem_append_left _ hc
  have hE : ∀ c ∈ shExtraConcepts D, c ∈ T.concepts :=
    fun c hc => List.mem_append_right _ hc
  have hR : shR ∈ T.roles := by simp [T, mkSHATMTBox, shRoles]
  have hT_r : shT ∈ T.roles := by simp [T, mkSHATMTBox, shRoles]
  have hInitRoot : cInitRoot ∈ T.concepts := hC _ (by simp [atmDLConcepts_def])
  have hCfg : dCfg ∈ T.concepts := hC _ (by simp [atmDLConcepts_def])
  have hInit : dInitNode ∈ T.concepts := hC _ (by simp [atmDLConcepts_def])
  have hCur : dCurBit ∈ T.concepts := hC _ (by simp [atmDLConcepts_def])
  have hExp : dExpBit ∈ T.concepts := hC _ (by simp [atmDLConcepts_def])
  have hLevD : dLevel D ∈ T.concepts := hC _ (by
    simp only [atmDLConcepts_def, List.mem_append, List.mem_map, List.mem_range]
    left; left; left; left; left; left; left; left; left; left; left; left; left; left; left;
    left; right; exact ⟨D, by omega, rfl⟩)
  have hAddr : ∀ d < D, dAddrBit d ∈ T.concepts := fun d hd => hC _ (by
    simp only [atmDLConcepts_def, List.mem_append, List.mem_map, List.mem_range]
    left; left; left; left; left; left; left; left; left; left; left; left; left; left; left;
    right; exact ⟨d, hd, rfl⟩)
  have hInSym : ∀ m < n + 2, ∀ s < 3, cInSym m s ∈ T.concepts := fun m hm s hs => hC _ (by
    simp only [atmDLConcepts_def, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
    left; left; left; left; left; left; left; left; left; left; right
    exact ⟨m, hm, s, hs, rfl⟩)
  have hT1 : shTail1 ∈ T.concepts := hE _ (by simp [shExtraConcepts])
  have hT2 : shTail2 ∈ T.concepts := hE _ (by simp [shExtraConcepts])
  have hNC : shNotCurBit ∈ T.concepts := hE _ (by simp [shExtraConcepts])
  have hNE : shNotExpBit ∈ T.concepts := hE _ (by simp [shExtraConcepts])
  have hP : ∀ d < D, shP d ∈ T.concepts := fun d hd =>
    hE _ (by simp only [shExtraConcepts, List.mem_append, List.mem_map, List.mem_range]
             left; right; exact ⟨d, hd, rfl⟩)
  have hQ : ∀ d < D, shQ d ∈ T.concepts := fun d hd =>
    hE _ (by simp only [shExtraConcepts, List.mem_append, List.mem_map, List.mem_range]
             right; exact ⟨d, hd, rfl⟩)
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    simp only [T, mkSHATMTBox, List.mem_append] at hg
    rcases hg with hg | hg
    · exact atmDLGCIs_wellFormed hval hNextQ hC (shModBounds tbl n B) g hg
    · simp only [shExtraGCIs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_flatMap, List.mem_map, List.mem_range] at hg
      rcases hg with ((rfl | rfl | rfl | rfl) | ⟨m, hm, s, hs, rfl⟩) |
        ⟨d, hd, rfl | rfl | rfl | rfl⟩
      · exact ⟨hInitRoot, ⟨hCfg, hInit⟩, trivial, ⟨hR, trivial, trivial⟩⟩
      · exact ⟨hLevD, ⟨hT1, hT2⟩, trivial, ⟨hR, trivial, hR, trivial⟩⟩
      · exact ⟨⟨hLevD, hCur⟩, hNC, ⟨trivial, trivial⟩, trivial⟩
      · exact ⟨⟨hLevD, hExp⟩, hNE, ⟨trivial, trivial⟩, trivial⟩
      · exact ⟨⟨hInitRoot, hInSym m hm s hs⟩, ⟨hCfg, hInSym m hm s hs⟩,
          ⟨trivial, trivial⟩, ⟨hR, trivial, trivial⟩⟩
      · exact ⟨⟨hLevD, hAddr d hd⟩, ⟨hT1, hP d hd⟩,
          ⟨trivial, trivial⟩, ⟨hR, trivial, trivial⟩⟩
      · exact ⟨⟨hLevD, hAddr d hd⟩, ⟨hT1, hT2, hP d hd⟩,
          ⟨trivial, trivial⟩, ⟨hR, trivial, hR, trivial, trivial⟩⟩
      · exact ⟨⟨hLevD, hAddr d hd⟩, ⟨hT1, hQ d hd⟩,
          ⟨trivial, trivial⟩, ⟨hR, trivial, trivial⟩⟩
      · exact ⟨⟨hLevD, hAddr d hd⟩, ⟨hT1, hT2, hQ d hd⟩,
          ⟨trivial, trivial⟩, ⟨hR, trivial, hR, trivial, trivial⟩⟩
  · intro p hp; simp only [T, mkSHATMTBox, List.mem_singleton] at hp; subst hp; exact ⟨hR, hT_r⟩
  · intro r hr; simp only [T, mkSHATMTBox, List.mem_singleton] at hr; subst hr; exact hT_r

/-! ### Soundness: Non-Entailment of `shBadUCQ` Implies `atm.Accepts w` -/

/-- $\mathcal{SH}$ step relation between configurations. -/
@[expose] def shCfgStep {Δ : Type*} (I : Interpretation Δ) (u v : Δ) : Prop :=
  ∃ br, I.interp (rolePred shR) [u, br] ∧ I.interp (conceptPred shCfg0) [br] ∧
    I.interp (rolePred shR) [br, v] ∧ I.interp (conceptPred dCfg) [v]

/-- $\mathcal{SH}$ tree-edge relation at depth `d`. -/
@[expose] def shTreeStep {Δ : Type*} (I : Interpretation Δ) (d : ℕ) (x y : Δ) : Prop :=
  I.interp (rolePred shR) [x, y] ∧ I.interp (conceptPred (dLevel (d + 1))) [y]

theorem shModSpec {Δ : Type*} (I : Interpretation Δ) :
    DLModSpec I shMod (shCfgStep I) (shTreeStep I) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d C x
    simp only [shMod, DLConcept.eval_eq3, DLConcept.eval_eq5, DLConcept.eval_eq7,
      shTreeStep, and_assoc]
  · intro d C x
    simp only [shMod, DLConcept.eval_eq3,
      DLConcept.eval_eq8, DLConcept.eval_imp, shTreeStep, and_imp]
  · intro C x _
    simp only [shMod, DLConcept.eval_eq3, DLConcept.eval_eq5, DLConcept.eval_eq7, shCfgStep]
    constructor
    · rintro ⟨br, h1, h2, v, h3, h4, h5⟩; exact ⟨v, ⟨br, h1, h2, h3, h4⟩, h5⟩
    · rintro ⟨v, ⟨br, h1, h2, h3, h4⟩, h5⟩; exact ⟨br, h1, h2, v, h3, h4, h5⟩
  · intro C x _
    simp only [shMod, DLConcept.eval_eq3, DLConcept.eval_eq8, DLConcept.eval_imp, shCfgStep]
    constructor
    · intro h v ⟨br, h1, h2, h3, h4⟩; exact h br h1 h2 v h3 h4
    · intro h br h1 h2 v h3 h4; exact h v ⟨br, h1, h2, h3, h4⟩

private theorem sh_tapePath_chain {Δ : Type*} {I : Interpretation Δ} {D : ℕ}
    {u x : Δ} {p : List Bool} (hp : TapePath (shTreeStep I) I D u p x) :
    ∃ f : ℕ → Δ, f 0 = u ∧ f p.length = x ∧
      (∀ j < p.length, I.interp (rolePred shR) [f j, f (j + 1)] ∧
        I.interp (conceptPred (dLevel (j + 1))) [f (j + 1)]) := by
  induction hp with
  | nil u => exact ⟨fun _ => u, rfl, rfl, fun j hj => by simp at hj⟩
  | @snoc d u y z p b hrest hstep _ ih =>
    have hplen : p.length = d := hrest.length_eq
    obtain ⟨f, hf0, hfn, hchain⟩ := ih
    refine ⟨fun j => if j ≤ p.length then f j else z, by simp [hf0], by simp, fun j hj => ?_⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at hj
    by_cases hlt : j < p.length
    · have h1 : j ≤ p.length := le_of_lt hlt
      have h2 : j + 1 ≤ p.length := hlt
      simp only [h1, h2, ↓reduceIte]; exact hchain j hlt
    · have hjeq : j = p.length := by omega
      subst hjeq
      have h1 : p.length ≤ p.length := le_rfl
      have h2 : ¬ (p.length + 1 ≤ p.length) := by omega
      simp only [h1, h2, ↓reduceIte, hfn]
      rw [hplen]; exact hstep

private theorem sh_tapePath_addr {Δ : Type*} {I : Interpretation Δ} {tbl : ATMTable}
    {n B : ℕ} (hgcis : ∀ g ∈ atmDLGCIs tbl n B shMod, ∀ x : Δ, g.1.eval I x → g.2.eval I x)
    {k : ℕ} {u x : Δ} {p : List Bool}
    (hp : TapePath (shTreeStep I) I k u p x)
    (hk : k ≤ B + tapeBitsOf tbl.kT + 1)
    (hu : I.interp (conceptPred dCfg) [u]) :
    I.interp (conceptPred (dLevel p.length)) [x] ∧
    ∀ d < p.length, I.interp (conceptPred (dAddrBit d)) [x] ↔ p.getD d false = true := by
  set D := B + tapeBitsOf tbl.kT + 1
  have htree : ∀ g ∈ atmTreeGenGCIs tbl B shMod, ∀ z : Δ, g.1.eval I z → g.2.eval I z :=
    fun g hg => hgcis g (by
      simp only [atmDLGCIs_def, List.mem_append]; left; left; left; left; left; right; exact hg)
  have hLev0 : I.interp (conceptPred (dLevel 0)) [u] :=
    hgcis (.atom dCfg, .atom (dLevel 0)) (by
      simp only [atmDLGCIs_def, List.mem_append]; left; left; left; left; left; left; left; left
      simp only [atmInitGCIs_def, List.mem_append]; left; simp) u hu
  induction hp with
  | nil u => exact ⟨hLev0, fun d hd => by simp at hd⟩
  | @snoc d0 u y z p b hrest hstep hbit ih =>
    have hplen : p.length = d0 := hrest.length_eq
    obtain ⟨hlvy, haddr_y⟩ := ih hu (by omega) hLev0
    refine ⟨?_, fun d hd => ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil, hplen]; exact hstep.2
    · simp only [List.length_append, List.length_cons, List.length_nil] at hd
      rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hlt | rfl
      · have hget : (p ++ [b]).getD d false = p.getD d false := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
        rw [hget, ← haddr_y d hlt]
        have hmemP : (.and (.atom (dLevel d0)) (.atom (dAddrBit d)),
            shMod.treeAll d0 (.atom (dAddrBit d))) ∈ atmTreeGenGCIs tbl B shMod := by
          simp only [atmTreeGenGCIs_def, List.mem_flatMap, List.mem_range]
          refine ⟨d0, by omega, ?_⟩
          simp only [List.mem_append]; left; right
          simp only [List.mem_flatMap, List.mem_range]; exact ⟨d, by omega, by simp⟩
        have hmemN : (.and (.atom (dLevel d0)) (.neg (.atom (dAddrBit d))),
            shMod.treeAll d0 (.neg (.atom (dAddrBit d)))) ∈ atmTreeGenGCIs tbl B shMod := by
          simp only [atmTreeGenGCIs_def, List.mem_flatMap, List.mem_range]
          refine ⟨d0, by omega, ?_⟩
          simp only [List.mem_append]; left; right
          simp only [List.mem_flatMap, List.mem_range]; exact ⟨d, by omega, by simp⟩
        rw [hplen] at hlvy
        constructor
        · intro hz; by_contra hny
          exact ((shModSpec I).treeAll_iff d0 (.neg (.atom (dAddrBit d))) y).mp
            (htree _ hmemN y ⟨hlvy, hny⟩) z hstep hz
        · intro hy
          exact ((shModSpec I).treeAll_iff d0 (.atom (dAddrBit d)) y).mp
            (htree _ hmemP y ⟨hlvy, hy⟩) z hstep
      · have hget : (p ++ [b]).getD p.length false = b := by
          simp [List.getD_eq_getElem?_getD]
        rw [hget, hplen]; exact hbit

/-- Soundness of the $\mathcal{SH}$ reduction: any model of `(mkATMSROIQInit w, mkSHATMTBox)`
that avoids `shBadUCQ D` witnesses `atm.Accepts w`. -/
theorem sh_sound {kT numStates : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (eS : QState ≃ Fin numStates)
    (w : List Bool) {B S t : ℕ} (hB : 2 ≤ B)
    (hS : atm.toPTM.toNTM.RunsInSpace w S)
    (hSB : S + 2 ≤ 2 ^ (B - 1))
    (hT : atm.toPTM.toNTM.RunsInTime w t)
    {Δ : Type} [Nonempty Δ] (I : Interpretation Δ)
    (hinit : I.satisfiesState (mkATMSROIQInit w))
    (htbox : I.satisfiesTBox (mkSHATMTBox (compileATM atm eS) w.length B).toTBox)
    (hnobad : ¬ (shBadUCQ (B + tapeBitsOf kT + 1)).evalOW I (fun _ => 0)) :
    atm.Accepts w := by
  set tbl := compileATM atm eS
  set D := B + tapeBitsOf kT + 1
  obtain ⟨hAllGCI, hRoleSub, hRoleTrans⟩ := (SHTBox.satisfiesTBox_iff I _).mp htbox
  have hATM : ∀ g ∈ atmDLGCIs tbl w.length B shMod, ∀ x : Δ, g.1.eval I x → g.2.eval I x :=
    fun g hg => hAllGCI g (List.mem_append_left _ hg)
  have hExt : ∀ g ∈ shExtraGCIs w.length B (tapeBitsOf kT), ∀ x : Δ, g.1.eval I x → g.2.eval I x :=
    fun g hg => hAllGCI g (List.mem_append_right _ hg)
  have hSubRT : ∀ x y : Δ, I.interp (rolePred shR) [x, y] → I.interp (rolePred shT) [x, y] :=
    hRoleSub (shR, shT) (by simp [mkSHATMTBox])
  have hTransT : ∀ x y z : Δ, I.interp (rolePred shT) [x, y] →
      I.interp (rolePred shT) [y, z] → I.interp (rolePred shT) [x, z] :=
    hRoleTrans shT (by simp [mkSHATMTBox])
  have hr0 : I.interp (conceptPred cInitRoot) [I.const 0] :=
    hinit ⟨conceptPred cInitRoot, [0]⟩ (by simp [mkATMSROIQInit_def])
  have hr0_in : ∀ m < w.length + 2,
      I.interp (conceptPred (cInSym m (inputSymAt w m))) [I.const 0] := fun m hm =>
    hinit ⟨conceptPred (cInSym m (inputSymAt w m)), [0]⟩ (by
      simp only [mkATMSROIQInit_def, List.mem_cons, List.mem_map, List.mem_range]
      right; exact ⟨m, hm, rfl⟩)
  have hRootEx : (.atom cInitRoot, .existsR shR (.and (.atom dCfg) (.atom dInitNode))) ∈
      shExtraGCIs w.length B (tapeBitsOf kT) := by
    simp only [shExtraGCIs, List.mem_append]; left; left; simp
  obtain ⟨u₀, hr0_u0, hu0_cfg, hu0_init⟩ := hExt _ hRootEx (I.const 0) hr0
  have hu0_in : ∀ m < w.length + 2, I.interp (conceptPred (cInSym m (inputSymAt w m))) [u₀] := by
    intro m hm
    have hlt3 : inputSymAt w m < 3 := by
      dsimp only [inputSymAt_def]; split_ifs <;> omega
    have hmem : (.and (.atom cInitRoot) (.atom (cInSym m (inputSymAt w m))),
        .forallR shR (.imp (.atom dCfg) (.atom (cInSym m (inputSymAt w m))))) ∈
        shExtraGCIs w.length B (tapeBitsOf kT) := by
      simp only [shExtraGCIs, List.mem_append]; left; right
      simp only [List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨m, hm, inputSymAt w m, hlt3, rfl⟩
    exact (DLConcept.eval_imp _ _ _ _).mp
      (hExt _ hmem (I.const 0) ⟨hr0, hr0_in m hm⟩ u₀ hr0_u0) hu0_cfg
  have hnoRej : ∀ x : Δ, ¬ I.interp (conceptPred dReject) [x] := by
    intro x hrej; apply hnobad
    refine ⟨dlRejectCQ, by simp [shBadUCQ], fun v => if v = 0 then x else I.const 0, ?_, ?_⟩
    · intro v hv
      have hne : v ≠ 0 := fun h => hv (by simp [dlRejectCQ_def, h])
      simp [hne]
    · intro a ha; simp only [dlRejectCQ_def, List.mem_singleton] at ha; subst ha
      simpa [CQAtom.evalOW_eq1, CQAtom.evalOW_eq2, CQAtom.evalOW_eq3, CQAtom.evalOW_eq4,
        Term.evalOW_eq1, Term.evalOW_eq2] using hrej
  have hcopy : ∀ u v, Relation.ReflTransGen (shCfgStep I) u₀ u →
      I.interp (conceptPred dCfg) [u] → shCfgStep I u v →
      ∀ p : List Bool, p.length = D →
      ∀ x y, TapePath (shTreeStep I) I D u p x → TapePath (shTreeStep I) I D v p y →
      (I.interp (conceptPred dExpBit) [x] ↔ I.interp (conceptPred dCurBit) [y]) := by
    intro u v hreach hu_cfg ⟨br, hu_br, hbr_c, hbr_v, hv_cfg⟩ p hplen x y hpx hpy
    have hPred : ∃ uMid, I.interp (rolePred shR) [uMid, u] := by
      cases Relation.ReflTransGen.cases_tail hreach with
      | inl heq => subst heq; exact ⟨I.const 0, hr0_u0⟩
      | inr h => obtain ⟨_, _, br', _, _, hbr'_u, _⟩ := h; exact ⟨br', hbr'_u⟩
    obtain ⟨uMid, huMid_u⟩ := hPred
    obtain ⟨fx, hfx0, hfxD, hfx_ch⟩ := sh_tapePath_chain hpx
    obtain ⟨fy, hfy0, hfyD, hfy_ch⟩ := sh_tapePath_chain hpy
    rw [hplen] at hfxD hfyD
    obtain ⟨hlvx, haddrx⟩ := sh_tapePath_addr hATM hpx le_rfl hu_cfg
    obtain ⟨hlvy, haddry⟩ := sh_tapePath_addr hATM hpy le_rfl hv_cfg
    rw [hplen] at hlvx hlvy haddrx haddry
    have hTailMem : (.atom (dLevel D),
        .existsR shR (.and (.atom shTail1) (.existsR shR (.atom shTail2)))) ∈
        shExtraGCIs w.length B (tapeBitsOf kT) := by
      simp only [shExtraGCIs, List.mem_append]; left; left; simp [D]
    obtain ⟨t1x, hx_t1, ht1x, t2x, ht1_t2x, ht2x⟩ := hExt _ hTailMem x hlvx
    obtain ⟨t1y, hy_t1, ht1y, t2y, ht1_t2y, ht2y⟩ := hExt _ hTailMem y hlvy
    have hbitLeg : ∀ d < D, ∃ (fL fR : ℕ → Δ),
        fL 0 = fR 0 ∧
        I.interp (rolePred shT) [x, fL (D + 2)] ∧ I.interp (conceptPred (shP d)) [fL (D + 2)] ∧
        I.interp (rolePred shT) [y, fR (D + 4)] ∧ I.interp (conceptPred (shQ d)) [fR (D + 4)] ∧
        (∀ j < D + 2, I.interp (rolePred shR) [fL j, fL (j + 1)]) ∧
        (∀ j < D + 4, I.interp (rolePred shR) [fR j, fR (j + 1)]) := by
      intro d hd
      by_cases hpd : p.getD d false = true
      · have hax := (haddrx d hd).mpr hpd
        have hay := (haddry d hd).mpr hpd
        have hP1 : I.interp (conceptPred (shP d)) [t1x] := by
          have hmem : (.and (.atom (dLevel D)) (.atom (dAddrBit d)),
              .forallR shR (.imp (.atom shTail1) (.atom (shP d)))) ∈
              shExtraGCIs w.length B (tapeBitsOf kT) := by
            simp only [shExtraGCIs, List.mem_append]; right
            simp only [List.mem_flatMap, List.mem_range]; exact ⟨d, hd, by simp [D]⟩
          exact (DLConcept.eval_imp _ _ _ _).mp (hExt _ hmem x ⟨hlvx, hax⟩ t1x hx_t1) ht1x
        have hQ1 : I.interp (conceptPred (shQ d)) [t1y] := by
          have hmem : (.and (.atom (dLevel D)) (.atom (dAddrBit d)),
              .forallR shR (.imp (.atom shTail1) (.atom (shQ d)))) ∈
              shExtraGCIs w.length B (tapeBitsOf kT) := by
            simp only [shExtraGCIs, List.mem_append]; right
            simp only [List.mem_flatMap, List.mem_range]; exact ⟨d, hd, by simp [D]⟩
          exact (DLConcept.eval_imp _ _ _ _).mp (hExt _ hmem y ⟨hlvy, hay⟩ t1y hy_t1) ht1y
        let fL : ℕ → Δ := fun j =>
          if j = 0 then uMid else if j ≤ D + 1 then fx (j - 1) else t1x
        let fR : ℕ → Δ := fun j =>
          if j = 0 then uMid else if j = 1 then u else if j = 2 then br
          else if j ≤ D + 3 then fy (j - 3) else t1y
        refine ⟨fL, fR, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have : fL (D + 2) = t1x := by simp [fL]
          rw [this]; exact hSubRT _ _ hx_t1
        · have : fL (D + 2) = t1x := by simp [fL]
          rw [this]; exact hP1
        · have : fR (D + 4) = t1y := by simp [fR]
          rw [this]; exact hSubRT _ _ hy_t1
        · have : fR (D + 4) = t1y := by simp [fR]
          rw [this]; exact hQ1
        · intro j hj
          dsimp only [fL]
          by_cases hj0 : j = 0
          · subst hj0; simp [hfx0, huMid_u]
          · by_cases hjD : j ≤ D
            · have h1 : j ≤ D + 1 := by omega
              have h2 : j + 1 ≤ D + 1 := by omega
              have h3 : j + 1 - 1 = (j - 1) + 1 := by omega
              simp only [hj0, h1, h2, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, h3]
              exact (hfx_ch (j - 1) (by omega)).1
            · have hjeq : j = D + 1 := by omega
              subst hjeq
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, le_refl, ↓reduceIte,
                Nat.add_sub_cancel, hfxD, show ¬ (D + 1 + 1 ≤ D + 1) by omega]
              exact hx_t1
        · intro j hj
          dsimp only [fR]
          by_cases hj0 : j = 0
          · subst hj0; simp [huMid_u]
          · by_cases hj1 : j = 1
            · subst hj1; simp [hu_br]
            · by_cases hj2 : j = 2
              · subst hj2; simp [hfy0, hbr_v]
              · by_cases hjD : j ≤ D + 2
                · have h1 : j ≤ D + 3 := by omega
                  have h2 : j + 1 ≤ D + 3 := by omega
                  have h3 : j + 1 - 3 = (j - 3) + 1 := by omega
                  have hn1 : j + 1 ≠ 1 := by omega
                  have hn2 : j + 1 ≠ 2 := by omega
                  simp only [hj0, hj1, hj2, h1, h2, hn1, hn2, Nat.add_eq_zero_iff, one_ne_zero,
                    and_false, ↓reduceIte, h3]
                  exact (hfy_ch (j - 3) (by omega)).1
                · have hjeq : j = D + 3 := by omega
                  subst hjeq
                  have hn0 : D + 3 ≠ 0 := by omega
                  have hn1 : D + 3 ≠ 1 := by omega
                  have hn2 : D + 3 ≠ 2 := by omega
                  have hn0' : D + 3 + 1 ≠ 0 := by omega
                  have hn1' : D + 3 + 1 ≠ 1 := by omega
                  have hn2' : D + 3 + 1 ≠ 2 := by omega
                  have hle' : ¬ (D + 3 + 1 ≤ D + 3) := by omega
                  simp only [hn0, hn1, hn2, hn0', hn1', hn2', le_refl, hle', ↓reduceIte,
                    Nat.add_sub_cancel, hfyD]
                  exact hy_t1
      · have hnax : ¬ I.interp (conceptPred (dAddrBit d)) [x] := fun h => hpd ((haddrx d hd).mp h)
        have hnay : ¬ I.interp (conceptPred (dAddrBit d)) [y] := fun h => hpd ((haddry d hd).mp h)
        have hP2 : I.interp (conceptPred (shP d)) [t2x] := by
          have hmem : (.and (.atom (dLevel D)) (.neg (.atom (dAddrBit d))),
              .forallR shR (.imp (.atom shTail1)
                (.forallR shR (.imp (.atom shTail2) (.atom (shP d)))))) ∈
              shExtraGCIs w.length B (tapeBitsOf kT) := by
            simp only [shExtraGCIs, List.mem_append]; right
            simp only [List.mem_flatMap, List.mem_range]; exact ⟨d, hd, by simp [D]⟩
          exact (DLConcept.eval_imp _ _ _ _).mp
            ((DLConcept.eval_imp _ _ _ _).mp
              (hExt _ hmem x ⟨hlvx, hnax⟩ t1x hx_t1) ht1x t2x ht1_t2x) ht2x
        have hQ2 : I.interp (conceptPred (shQ d)) [t2y] := by
          have hmem : (.and (.atom (dLevel D)) (.neg (.atom (dAddrBit d))),
              .forallR shR (.imp (.atom shTail1)
                (.forallR shR (.imp (.atom shTail2) (.atom (shQ d)))))) ∈
              shExtraGCIs w.length B (tapeBitsOf kT) := by
            simp only [shExtraGCIs, List.mem_append]; right
            simp only [List.mem_flatMap, List.mem_range]; exact ⟨d, hd, by simp [D]⟩
          exact (DLConcept.eval_imp _ _ _ _).mp
            ((DLConcept.eval_imp _ _ _ _).mp
              (hExt _ hmem y ⟨hlvy, hnay⟩ t1y hy_t1) ht1y t2y ht1_t2y) ht2y
        let fL : ℕ → Δ := fun j =>
          if j ≤ D then fx j else if j = D + 1 then t1x else t2x
        let fR : ℕ → Δ := fun j =>
          if j = 0 then u else if j = 1 then br
          else if j ≤ D + 2 then fy (j - 2) else if j = D + 3 then t1y else t2y
        refine ⟨fL, fR, by simp [fL, fR, hfx0], ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have : fL (D + 2) = t2x := by simp [fL]
          rw [this]; exact hTransT _ _ _ (hSubRT _ _ hx_t1) (hSubRT _ _ ht1_t2x)
        · have : fL (D + 2) = t2x := by simp [fL]
          rw [this]; exact hP2
        · have : fR (D + 4) = t2y := by simp [fR]
          rw [this]; exact hTransT _ _ _ (hSubRT _ _ hy_t1) (hSubRT _ _ ht1_t2y)
        · have : fR (D + 4) = t2y := by simp [fR]
          rw [this]; exact hQ2
        · intro j hj
          dsimp only [fL]
          by_cases hjD : j < D
          · have h1 : j ≤ D := le_of_lt hjD
            have h2 : j + 1 ≤ D := hjD
            simp only [h1, h2, ↓reduceIte]; exact (hfx_ch j (by omega)).1
          · by_cases hjeq : j = D
            · subst hjeq
              simp only [le_refl, show ¬ (D + 1 ≤ D) by omega, ↓reduceIte, hfxD]; exact hx_t1
            · have hjeq2 : j = D + 1 := by omega
              subst hjeq2
              simp only [show ¬ (D + 1 ≤ D) by omega, show ¬ (D + 1 + 1 ≤ D) by omega,
                show D + 1 + 1 ≠ D + 1 by omega, ↓reduceIte]
              exact ht1_t2x
        · intro j hj
          dsimp only [fR]
          by_cases hj0 : j = 0
          · subst hj0; simp [hu_br]
          · by_cases hj1 : j = 1
            · subst hj1; simp [hfy0, hbr_v]
            · by_cases hjD : j < D + 2
              · have h1 : j ≤ D + 2 := le_of_lt hjD
                have h2 : j + 1 ≤ D + 2 := hjD
                have h3 : j + 1 - 2 = (j - 2) + 1 := by omega
                have hn1' : j + 1 ≠ 1 := by omega
                simp only [hj0, hj1, h1, h2, hn1', Nat.add_eq_zero_iff, one_ne_zero, and_false,
                  ↓reduceIte, h3]
                exact (hfy_ch (j - 2) (by omega)).1
              · by_cases hjeq : j = D + 2
                · subst hjeq
                  have hn0 : D + 2 ≠ 0 := by omega
                  have hn1 : D + 2 ≠ 1 := by omega
                  have hn0' : D + 2 + 1 ≠ 0 := by omega
                  have hn1' : D + 2 + 1 ≠ 1 := by omega
                  have hle' : ¬ (D + 2 + 1 ≤ D + 2) := by omega
                  simp only [hn0, hn1, hn0', hn1', le_refl, hle', ↓reduceIte,
                    Nat.add_sub_cancel, hfyD]
                  exact hy_t1
                · have hjeq2 : j = D + 3 := by omega
                  subst hjeq2
                  have hn0 : D + 3 ≠ 0 := by omega
                  have hn1 : D + 3 ≠ 1 := by omega
                  have hle : ¬ (D + 3 ≤ D + 2) := by omega
                  have hn0' : D + 3 + 1 ≠ 0 := by omega
                  have hn1' : D + 3 + 1 ≠ 1 := by omega
                  have hle' : ¬ (D + 3 + 1 ≤ D + 2) := by omega
                  have hne' : D + 3 + 1 ≠ D + 3 := by omega
                  simp only [hn0, hn1, hle, hn0', hn1', hle', hne', ↓reduceIte]
                  exact ht1_t2y
    have hBuild : ∀ flip : Bool,
        (if flip then I.interp (conceptPred shNotExpBit) [x] ∧ I.interp (conceptPred dCurBit) [y]
         else I.interp (conceptPred dExpBit) [x] ∧ I.interp (conceptPred shNotCurBit) [y]) →
        (shMismatchCQ D flip).evalOW I (fun _ => 0) := by
      intro flip hval
      let legL : ℕ → ℕ → Δ := fun d =>
        if hd : d < D then Classical.choose (hbitLeg d hd) else fun _ => I.const 0
      let legR : ℕ → ℕ → Δ := fun d =>
        if hd : d < D then Classical.choose (Classical.choose_spec (hbitLeg d hd))
        else fun _ => I.const 0
      let tot := 3 + 2 * D + D * (2 * D + 8)
      let σ' : ℕ → Δ := fun var =>
        if var ≥ tot then I.const 0
        else if var = 0 then u
        else if var = 1 then br
        else if var = 2 then v
        else if var ≤ 2 + D then fx (var - 2)
        else if var ≤ 2 + 2 * D then fy (var - (2 + D))
        else
          let idx := var - (3 + 2 * D)
          let d := idx / (2 * D + 8)
          let rem := idx % (2 * D + 8)
          if rem ≤ D + 2 then legL d rem else legR d (rem - (D + 2))
      have hDpos : 0 < D := by omega
      have htot_gt : 2 + 2 * D < tot := by dsimp only [tot]; omega
      have hσ0 : σ' 0 = u := by simp [σ', show ¬ (0 ≥ tot) by omega]
      have hσ1 : σ' 1 = br := by simp [σ', show ¬ (1 ≥ tot) by omega]
      have hσ2 : σ' 2 = v := by simp [σ', show ¬ (2 ≥ tot) by omega]
      have hσX : ∀ j ≤ D, σ' (shVarX j) = fx j := by
        intro j hj
        by_cases hj0 : j = 0
        · subst hj0; simpa [shVarX, hfx0] using hσ0
        · have h1 : shVarX j = 2 + j := by simp [shVarX, hj0]
          rw [h1]; dsimp only [σ']
          have hlt : ¬ (2 + j ≥ tot) := by omega
          have hn0 : 2 + j ≠ 0 := by omega
          have hn1 : 2 + j ≠ 1 := by omega
          have hn2 : 2 + j ≠ 2 := by omega
          have hle : 2 + j ≤ 2 + D := by omega
          simp only [hlt, hn0, hn1, hn2, hle, ↓reduceIte, Nat.add_sub_cancel_left]
      have hσY : ∀ j ≤ D, σ' (shVarY D j) = fy j := by
        intro j hj
        by_cases hj0 : j = 0
        · subst hj0; simpa [shVarY, hfy0] using hσ2
        · have h1 : shVarY D j = 2 + D + j := by simp [shVarY, hj0]
          rw [h1]; dsimp only [σ']
          have hlt : ¬ (2 + D + j ≥ tot) := by omega
          have hn0 : 2 + D + j ≠ 0 := by omega
          have hn1 : 2 + D + j ≠ 1 := by omega
          have hn2 : 2 + D + j ≠ 2 := by omega
          have hgt : ¬ (2 + D + j ≤ 2 + D) := by omega
          have hle : 2 + D + j ≤ 2 + 2 * D := by omega
          simp only [hlt, hn0, hn1, hn2, hgt, hle, ↓reduceIte, Nat.add_sub_cancel_left]
      have hσL : ∀ d (hd : d < D) j, j ≤ D + 2 →
          σ' (shVarL D d j) = Classical.choose (hbitLeg d hd) j := by
        intro d hd j hj
        have hv : shVarL D d j = 3 + 2 * D + (d * (2 * D + 8) + j) := by
          simp only [shVarL, shBitBlk]; omega
        rw [hv]; dsimp only [σ']
        have hpos : 0 < 2 * D + 8 := by omega
        have hjlt : j < 2 * D + 8 := by omega
        have hblk : d * (2 * D + 8) + j < D * (2 * D + 8) := by
          have : (d + 1) * (2 * D + 8) ≤ D * (2 * D + 8) := Nat.mul_le_mul_right _ hd
          nlinarith
        have hlt : ¬ (3 + 2 * D + (d * (2 * D + 8) + j) ≥ tot) := by dsimp only [tot]; omega
        have hn0 : 3 + 2 * D + (d * (2 * D + 8) + j) ≠ 0 := by omega
        have hn1 : 3 + 2 * D + (d * (2 * D + 8) + j) ≠ 1 := by omega
        have hn2 : 3 + 2 * D + (d * (2 * D + 8) + j) ≠ 2 := by omega
        have hgt1 : ¬ (3 + 2 * D + (d * (2 * D + 8) + j) ≤ 2 + D) := by omega
        have hgt2 : ¬ (3 + 2 * D + (d * (2 * D + 8) + j) ≤ 2 + 2 * D) := by omega
        have hdiv : (d * (2 * D + 8) + j) / (2 * D + 8) = d := by
          rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hjlt, Nat.add_zero]
        have hmod : (d * (2 * D + 8) + j) % (2 * D + 8) = j := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hjlt]
        simp only [hlt, hn0, hn1, hn2, hgt1, hgt2, ↓reduceIte, Nat.add_sub_cancel_left, hdiv, hmod,
          hj, legL, hd, ↓reduceDIte]
      have hσR : ∀ d (hd : d < D) j, j ≤ D + 4 →
          σ' (shVarR D d j) = Classical.choose (Classical.choose_spec (hbitLeg d hd)) j := by
        intro d hd j hj
        by_cases hj0 : j = 0
        · subst hj0
          have heq : shVarR D d 0 = shVarL D d 0 := by simp [shVarR, shVarL]
          rw [heq, hσL d hd 0 (by omega)]
          exact (Classical.choose_spec (Classical.choose_spec (hbitLeg d hd))).1
        · have hv : shVarR D d j = 3 + 2 * D + (d * (2 * D + 8) + (D + 2 + j)) := by
            simp only [shVarR, shBitBlk, hj0, ↓reduceIte]; omega
          rw [hv]; dsimp only [σ']
          have hpos : 0 < 2 * D + 8 := by omega
          have hjlt : D + 2 + j < 2 * D + 8 := by omega
          have hblk : d * (2 * D + 8) + (D + 2 + j) < D * (2 * D + 8) := by
            have : (d + 1) * (2 * D + 8) ≤ D * (2 * D + 8) := Nat.mul_le_mul_right _ hd
            nlinarith
          have hlt : ¬ (3 + 2 * D + (d * (2 * D + 8) + (D + 2 + j)) ≥ tot) := by
            dsimp only [tot]; omega
          have hn0 : 3 + 2 * D + (d * (2 * D + 8) + (D + 2 + j)) ≠ 0 := by omega
          have hn1 : 3 + 2 * D + (d * (2 * D + 8) + (D + 2 + j)) ≠ 1 := by omega
          have hn2 : 3 + 2 * D + (d * (2 * D + 8) + (D + 2 + j)) ≠ 2 := by omega
          have hgt1 : ¬ (3 + 2 * D + (d * (2 * D + 8) + (D + 2 + j)) ≤ 2 + D) := by omega
          have hgt2 : ¬ (3 + 2 * D + (d * (2 * D + 8) + (D + 2 + j)) ≤ 2 + 2 * D) := by omega
          have hdiv : (d * (2 * D + 8) + (D + 2 + j)) / (2 * D + 8) = d := by
            rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hjlt, Nat.add_zero]
          have hmod : (d * (2 * D + 8) + (D + 2 + j)) % (2 * D + 8) = D + 2 + j := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hjlt]
          have hgtL : ¬ (D + 2 + j ≤ D + 2) := by omega
          simp only [hlt, hn0, hn1, hn2, hgt1, hgt2, ↓reduceIte, Nat.add_sub_cancel_left, hdiv,
            hmod, hgtL, Nat.add_sub_cancel_left, legR, hd, ↓reduceDIte]
      refine ⟨σ', fun var hnot => ?_, fun a ha => ?_⟩
      · have hge : var ≥ tot := by
          simp only [shMismatchCQ, List.mem_range, not_lt] at hnot; exact hnot
        simp [σ', hge]
      · simp only [shMismatchCQ, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_flatMap, List.mem_map, List.mem_range] at ha
        rcases ha with ((((rfl | rfl | rfl | rfl | rfl) | ⟨j, hj, rfl | rfl⟩) |
          ⟨j, hj, rfl | rfl⟩) | hvalA) | ⟨d, hd, hbitA⟩
        · simpa [CQAtom.evalOW_eq1, CQAtom.evalOW_eq2, CQAtom.evalOW_eq3, CQAtom.evalOW_eq4,
            Term.evalOW_eq1, Term.evalOW_eq2, hσ0] using hu_cfg
        · simpa [CQAtom.evalOW_eq1, CQAtom.evalOW_eq2, CQAtom.evalOW_eq3, CQAtom.evalOW_eq4,
            Term.evalOW_eq1, Term.evalOW_eq2, hσ0, hσ1] using hu_br
        · simpa [CQAtom.evalOW_eq1, CQAtom.evalOW_eq2, CQAtom.evalOW_eq3, CQAtom.evalOW_eq4,
            Term.evalOW_eq1, Term.evalOW_eq2, hσ1] using hbr_c
        · simpa [CQAtom.evalOW_eq1, CQAtom.evalOW_eq2, CQAtom.evalOW_eq3, CQAtom.evalOW_eq4,
            Term.evalOW_eq1, Term.evalOW_eq2, hσ1, hσ2] using hbr_v
        · simpa [CQAtom.evalOW_eq1, CQAtom.evalOW_eq2, CQAtom.evalOW_eq3, CQAtom.evalOW_eq4,
            Term.evalOW_eq1, Term.evalOW_eq2, hσ2] using hv_cfg
        · simp only [CQAtom.evalOW_eq4, Term.evalOW_eq1, hσX j (le_of_lt hj), hσX (j + 1) hj]
          exact (hfx_ch j (by omega)).1
        · simp only [CQAtom.evalOW_eq3, Term.evalOW_eq1, hσX (j + 1) hj]
          exact (hfx_ch j (by omega)).2
        · simp only [CQAtom.evalOW_eq4, Term.evalOW_eq1, hσY j (le_of_lt hj), hσY (j + 1) hj]
          exact (hfy_ch j (by omega)).1
        · simp only [CQAtom.evalOW_eq3, Term.evalOW_eq1, hσY (j + 1) hj]
          exact (hfy_ch j (by omega)).2
        · cases flip with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
              or_false] at hvalA hval
            rcases hvalA with rfl | rfl
            · simpa [CQAtom.evalOW_eq1, CQAtom.evalOW_eq2, CQAtom.evalOW_eq3, CQAtom.evalOW_eq4,
                Term.evalOW_eq1, Term.evalOW_eq2, hσX D le_rfl, hfxD] using hval.1
            · simpa [CQAtom.evalOW_eq1, CQAtom.evalOW_eq2, CQAtom.evalOW_eq3, CQAtom.evalOW_eq4,
                Term.evalOW_eq1, Term.evalOW_eq2, hσY D le_rfl, hfyD] using hval.2
          | true =>
            simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hvalA hval
            rcases hvalA with rfl | rfl
            · simpa [CQAtom.evalOW_eq1, CQAtom.evalOW_eq2, CQAtom.evalOW_eq3, CQAtom.evalOW_eq4,
                Term.evalOW_eq1, Term.evalOW_eq2, hσX D le_rfl, hfxD] using hval.1
            · simpa [CQAtom.evalOW_eq1, CQAtom.evalOW_eq2, CQAtom.evalOW_eq3, CQAtom.evalOW_eq4,
                Term.evalOW_eq1, Term.evalOW_eq2, hσY D le_rfl, hfyD] using hval.2
        · have hsp := Classical.choose_spec (Classical.choose_spec (hbitLeg d hd))
          rcases hbitA with ((rfl | rfl | rfl | rfl) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
          · simp only [CQAtom.evalOW_eq4,
              Term.evalOW_eq1, hσX D le_rfl, hfxD, hσL d hd (D + 2) le_rfl]
            exact hsp.2.1
          · simp only [CQAtom.evalOW_eq3, Term.evalOW_eq1, hσL d hd (D + 2) le_rfl]
            exact hsp.2.2.1
          · simp only [CQAtom.evalOW_eq4,
              Term.evalOW_eq1, hσY D le_rfl, hfyD, hσR d hd (D + 4) le_rfl]
            exact hsp.2.2.2.1
          · simp only [CQAtom.evalOW_eq3, Term.evalOW_eq1, hσR d hd (D + 4) le_rfl]
            exact hsp.2.2.2.2.1
          · simp only [CQAtom.evalOW_eq4,
              Term.evalOW_eq1, hσL d hd j (le_of_lt hj), hσL d hd (j + 1) hj]
            exact hsp.2.2.2.2.2.1 j hj
          · simp only [CQAtom.evalOW_eq4,
              Term.evalOW_eq1, hσR d hd j (le_of_lt hj), hσR d hd (j + 1) hj]
            exact hsp.2.2.2.2.2.2 j hj
    constructor
    · intro hexp
      by_contra hncur
      have hnc : I.interp (conceptPred shNotCurBit) [y] :=
        hExt (.and (.atom (dLevel D)) (.neg (.atom dCurBit)), .atom shNotCurBit) (by
          simp only [shExtraGCIs, List.mem_append]; left; left; simp [D]) y ⟨hlvy, hncur⟩
      exact hnobad ⟨shMismatchCQ D false, by simp [shBadUCQ], hBuild false ⟨hexp, hnc⟩⟩
    · intro hcur
      by_contra hnexp
      have hne : I.interp (conceptPred shNotExpBit) [x] :=
        hExt (.and (.atom (dLevel D)) (.neg (.atom dExpBit)), .atom shNotExpBit) (by
          simp only [shExtraGCIs, List.mem_append]; left; left; simp [D]) x ⟨hlvx, hnexp⟩
      exact hnobad ⟨shMismatchCQ D true, by simp [shBadUCQ], hBuild true ⟨hne, hcur⟩⟩
  exact dlATM_sound_abstract atm eS w hB hS hSB hT I shMod (shCfgStep I) (shTreeStep I)
    (shModSpec I) hATM u₀ hcopy hu0_cfg hu0_init hu0_in hnoRej

theorem mkSHATMDomain_def (tbl : ATMTable) (n B : ℕ) :
    mkSHATMDomain tbl n B = (
  let T := mkSHATMTBox tbl n B
  let D := B + tapeBitsOf tbl.kT + 1
  { preds := atmGoalPred :: T.concepts.map conceptPred ++ T.roles.map rolePred
    actions := [shAcceptAction D]
    tbox := T.toTBox }
) := rfl

theorem mkSHATMTBox_def (tbl : ATMTable) (n B : ℕ) :
    mkSHATMTBox tbl n B = (
  let D := B + tapeBitsOf tbl.kT + 1
  { concepts := atmDLConcepts tbl n B ++ shExtraConcepts D
    roles := shRoles
    gcis := atmDLGCIs tbl n B shMod ++ shExtraGCIs n B (tapeBitsOf tbl.kT)
    roleSubs := [(shR, shT)]
    transRoles := [shT] }
) := rfl

theorem mkSHATMTask_def (tbl : ATMTable) (B : ℕ) (w : List Bool) :
    mkSHATMTask tbl B w = (
  { domain := mkSHATMDomain tbl w.length B
    objs := [0]
    init := mkATMSROIQInit w
    goal := ⟨atmGoalPred, []⟩ }
) := rfl

theorem shAcceptAction_def (D : ℕ) :
    shAcceptAction D = (
  ⟨[], .not (.ucq (shBadUCQ D) []),
    [⟨[], .not (.atom ⟨atmGoalPred, []⟩), [⟨atmGoalPred, []⟩], []⟩]⟩
) := rfl

theorem shBadUCQ_def (D : ℕ) :
    shBadUCQ D = [shMismatchCQ D false, shMismatchCQ D true, dlRejectCQ] := rfl

theorem shBitBlk_def (D d : ℕ) : shBitBlk D d = 3 + 2 * D + d * (2 * D + 8) := rfl

theorem shCfg0_def : shCfg0 = cId 25 0 := rfl

theorem shExtraConcepts_def (D : ℕ) :
    shExtraConcepts D = (
  [shCfg0, shTail1, shTail2, shNotCurBit, shNotExpBit] ++
  (List.range D).map shP ++ (List.range D).map shQ
) := rfl

theorem shExtraGCIs_def (n B tapeBits : ℕ) :
    shExtraGCIs n B tapeBits = (
  let D := B + tapeBits + 1
  [ (.atom cInitRoot, .existsR shR (.and (.atom dCfg) (.atom dInitNode))),
    (.atom (dLevel D), .existsR shR (.and (.atom shTail1) (.existsR shR (.atom shTail2)))),
    (.and (.atom (dLevel D)) (.neg (.atom dCurBit)), .atom shNotCurBit),
    (.and (.atom (dLevel D)) (.neg (.atom dExpBit)), .atom shNotExpBit) ] ++
  ((List.range (n + 2)).flatMap fun m =>
    (List.range 3).map fun s =>
      (.and (.atom cInitRoot) (.atom (cInSym m s)),
        .forallR shR (.imp (.atom dCfg) (.atom (cInSym m s))))) ++
  ((List.range D).flatMap fun d =>
    [ (.and (.atom (dLevel D)) (.atom (dAddrBit d)),
        .forallR shR (.imp (.atom shTail1) (.atom (shP d)))),
      (.and (.atom (dLevel D)) (.neg (.atom (dAddrBit d))),
        .forallR shR (.imp (.atom shTail1) (.forallR shR (.imp (.atom shTail2) (.atom (shP d)))))),
      (.and (.atom (dLevel D)) (.atom (dAddrBit d)),
        .forallR shR (.imp (.atom shTail1) (.atom (shQ d)))),
      (.and (.atom (dLevel D)) (.neg (.atom (dAddrBit d))),
        .forallR shR (.imp (.atom shTail1)
          (.forallR shR (.imp (.atom shTail2) (.atom (shQ d)))))) ])
) := rfl

theorem shMismatchCQ_def (D : ℕ) (flip : Bool) :
    shMismatchCQ D flip = (
  let totalVars := 3 + 2 * D + D * (2 * D + 8)
  let xLeaf := shVarX D
  let yLeaf := shVarY D D
  let bridgeAtoms : List CQAtom :=
    [ .concept dCfg (.var 0), .role shR (.var 0) (.var 1), .concept shCfg0 (.var 1),
      .role shR (.var 1) (.var 2), .concept dCfg (.var 2) ]
  let xAtoms : List CQAtom :=
    (List.range D).flatMap fun j =>
      [ .role shR (.var (shVarX j)) (.var (shVarX (j + 1))),
        .concept (dLevel (j + 1)) (.var (shVarX (j + 1))) ]
  let yAtoms : List CQAtom :=
    (List.range D).flatMap fun j =>
      [ .role shR (.var (shVarY D j)) (.var (shVarY D (j + 1))),
        .concept (dLevel (j + 1)) (.var (shVarY D (j + 1))) ]
  let valAtoms : List CQAtom :=
    if flip then [ .concept shNotExpBit (.var xLeaf), .concept dCurBit (.var yLeaf) ]
    else [ .concept dExpBit (.var xLeaf), .concept shNotCurBit (.var yLeaf) ]
  let bitAtoms : List CQAtom :=
    (List.range D).flatMap fun d =>
      let wL := shVarL D d (D + 2)
      let wR := shVarR D d (D + 4)
      [ .role shT (.var xLeaf) (.var wL), .concept (shP d) (.var wL),
        .role shT (.var yLeaf) (.var wR), .concept (shQ d) (.var wR) ] ++
      ((List.range (D + 2)).map fun j =>
        .role shR (.var (shVarL D d j)) (.var (shVarL D d (j + 1)))) ++
      ((List.range (D + 4)).map fun j =>
        .role shR (.var (shVarR D d j)) (.var (shVarR D d (j + 1))))
  ⟨List.range totalVars, bridgeAtoms ++ xAtoms ++ yAtoms ++ valAtoms ++ bitAtoms⟩
) := rfl

theorem shNotCurBit_def : shNotCurBit = cId 31 0 := rfl

theorem shNotExpBit_def : shNotExpBit = cId 32 0 := rfl

theorem shP_def (d : ℕ) : shP d = cId 29 d := rfl

theorem shQ_def (d : ℕ) : shQ d = cId 30 d := rfl

theorem shR_def : shR = 0 := rfl

theorem shRoles_def : shRoles = [shR, shT] := rfl

theorem shT_def : shT = 1 := rfl

theorem shTail1_def : shTail1 = cId 27 0 := rfl

theorem shTail2_def : shTail2 = cId 28 0 := rfl

theorem shVarL_def (D d j : ℕ) : shVarL D d j = shBitBlk D d + j := rfl

theorem shVarR_def (D d j : ℕ) :
    shVarR D d j = (
  if j = 0 then shBitBlk D d else shBitBlk D d + (D + 2) + j
) := rfl

theorem shVarX_def (j : ℕ) :
    shVarX j = (
 if j = 0 then 0 else 2 + j
) := rfl

theorem shVarY_def (D j : ℕ) :
    shVarY D j = (
 if j = 0 then 2 else 2 + D + j
) := rfl

end Papers.arxiv_2203_09361
