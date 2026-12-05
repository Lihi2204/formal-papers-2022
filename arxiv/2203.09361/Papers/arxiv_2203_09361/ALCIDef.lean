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

public import Papers.arxiv_2203_09361.SHDef
import Mathlib.Tactic.Linarith

/-!
# $\mathcal{ALCI}$ ATM Reduction: Definitions, Well-Formedness, and Soundness

This module defines the $\mathcal{ALCI}$ ATM reduction (`mkALCIATMTBox`, `alciMismatchCQ`,
`alciBadUCQ`, `mkALCIATMDomain`, `mkALCIATMTask`) and proves TBox well-formedness
(`mkALCIATMTBox_wellFormed`) and soundness (`alci_sound`). Completeness, polynomial encoding size,
and `alci_no_poly_compilation` are proved in `Papers.arxiv_2203_09361.ALCI`.

## V-Step Construction
Using a single base role `alciS := 0` and its inverse `alciSInv := invRole alciS = 1`, every
logical edge `(a, b)` is encoded as a V-step `∃ m, s(a, m) ∧ s(b, m)` via a tagged midpoint concept.
Each configuration transition uses a 2-V-step bridge `u — bridge — v`, and each leaf `x` spawns a
2-V-step tail `x — tail1 — tail2`. Two complementary marker copies (`A` and `B`) enforce
`p₁[d] = p₂[d]` via `V^{2D+9}` chains from `x` to `y` (`V^2` to `w`, `V^{2D+5}` to `w'`, `V^2` to
`y`), since `treeDist(tail2(x), tail2(y)) = 2D + 6 > 2D + 5`.
-/

public section

namespace Papers.arxiv_2203_09361

open Turing Turing.MultiTapeTM

/-! ### $\mathcal{ALCI}$ Roles, Concepts, Modalities, and TBox -/

/-- Base role `s` in the $\mathcal{ALCI}$ reduction. -/
@[expose] def alciS : ℕ := 0

/-- Inverse role `s⁻` in the $\mathcal{ALCI}$ reduction (`invRole 0 = 1`). -/
@[expose] def alciSInv : ℕ := invRole alciS

/-- Role signature of the $\mathcal{ALCI}$ ATM TBox (closed under `invRole`). -/
@[expose] def alciRoles : List ℕ := [alciS, alciSInv]

/-- Midpoint concept for the root-to-initial-configuration V-step. -/
@[expose] def alciInitMid : ℕ := cId 33 0

/-- Midpoint concept for depth-`d` tree V-steps (`d < D`). -/
@[expose] def alciTreeMid (d : ℕ) : ℕ := cId 34 d

/-- First bridge midpoint concept (`u — mid1 — bridge`). -/
@[expose] def alciCfgMid1 : ℕ := cId 35 0

/-- Bridge main-node concept between consecutive configurations (`u — bridge — v`). -/
@[expose] def alciCfgBridge : ℕ := cId 36 0

/-- Second bridge midpoint concept (`bridge — mid2 — v`). -/
@[expose] def alciCfgMid2 : ℕ := cId 37 0

/-- First tail midpoint concept (`x — tailMid1 — tail1`). -/
@[expose] def alciTailMid1 : ℕ := cId 38 0

/-- First leaf-tail main-node concept. -/
@[expose] def alciTail1 : ℕ := cId 39 0

/-- Second tail midpoint concept (`tail1 — tailMid2 — tail2`). -/
@[expose] def alciTailMid2 : ℕ := cId 40 0

/-- Second leaf-tail main-node concept. -/
@[expose] def alciTail2 : ℕ := cId 41 0

/-- Positive witness concept for `dLevel D ∧ ¬ dCurBit`. -/
@[expose] def alciNotCurBit : ℕ := cId 42 0

/-- Positive witness concept for `dLevel D ∧ ¬ dExpBit`. -/
@[expose] def alciNotExpBit : ℕ := cId 43 0

/-- Copy-A bit-`d` marker for source leaf `x` (`tail1` if bit=1, `tail2` if bit=0). -/
@[expose] def alciPA (d : ℕ) : ℕ := cId 44 d

/-- Copy-A bit-`d` marker for target leaf `y` (`tail2` if bit=1, `tail1` if bit=0). -/
@[expose] def alciQA (d : ℕ) : ℕ := cId 45 d

/-- Copy-B bit-`d` marker for source leaf `x` (`tail2` if bit=1, `tail1` if bit=0). -/
@[expose] def alciPB (d : ℕ) : ℕ := cId 46 d

/-- Copy-B bit-`d` marker for target leaf `y` (`tail1` if bit=1, `tail2` if bit=0). -/
@[expose] def alciQB (d : ℕ) : ℕ := cId 47 d

/-- Extra concept names used by the $\mathcal{ALCI}$ ATM TBox beyond `atmDLConcepts`. -/
@[expose] def alciExtraConcepts (D : ℕ) : List ℕ :=
  [alciInitMid, alciCfgMid1, alciCfgBridge, alciCfgMid2, alciTailMid1, alciTail1,
   alciTailMid2, alciTail2, alciNotCurBit, alciNotExpBit] ++
  (List.range D).map alciTreeMid ++
  (List.range D).map alciPA ++ (List.range D).map alciQA ++
  (List.range D).map alciPB ++ (List.range D).map alciQB

/-- Existential V-step modality `∃s.(mid ∧ ∃s⁻.(tgt ∧ C))`. -/
@[expose] def alciVEx (mid tgt : ℕ) (C : DLConcept) : DLConcept :=
  .existsR alciS (.and (.atom mid) (.existsR alciSInv (.and (.atom tgt) C)))

/-- Universal V-step modality `∀s.(mid → ∀s⁻.(tgt → C))`. -/
@[expose] def alciVAll (mid tgt : ℕ) (C : DLConcept) : DLConcept :=
  .forallR alciS (.imp (.atom mid) (.forallR alciSInv (.imp (.atom tgt) C)))

/-- $\mathcal{ALCI}$ modality instantiation for `atmDLGCIs`. -/
@[expose] def alciMod : DLMod where
  treeEx d C := alciVEx (alciTreeMid d) (dLevel (d + 1)) C
  treeAll d C := alciVAll (alciTreeMid d) (dLevel (d + 1)) C
  stepEx C := alciVEx alciCfgMid1 alciCfgBridge (alciVEx alciCfgMid2 dCfg C)
  stepAll C := alciVAll alciCfgMid1 alciCfgBridge (alciVAll alciCfgMid2 dCfg C)

/-- Extra $\mathcal{ALCI}$ GCIs: root-to-initial-configuration V-step, leaf tails, and
Copy-A / Copy-B bit markers. -/
@[expose] def alciExtraGCIs (n B tapeBits : ℕ) : List DLGCI :=
  let D := B + tapeBits + 1
  [ (.atom cInitRoot, alciVEx alciInitMid dCfg (.atom dInitNode)),
    (.atom (dLevel D), alciVEx alciTailMid1 alciTail1 (alciVEx alciTailMid2 alciTail2 .top)),
    (.and (.atom (dLevel D)) (.neg (.atom dCurBit)), .atom alciNotCurBit),
    (.and (.atom (dLevel D)) (.neg (.atom dExpBit)), .atom alciNotExpBit) ] ++
  ((List.range (n + 2)).flatMap fun m =>
    (List.range 3).map fun s =>
      (.and (.atom cInitRoot) (.atom (cInSym m s)),
        alciVAll alciInitMid dCfg (.atom (cInSym m s)))) ++
  ((List.range D).flatMap fun d =>
    [ (.and (.atom (dLevel D)) (.atom (dAddrBit d)),
        alciVAll alciTailMid1 alciTail1 (.atom (alciPA d))),
      (.and (.atom (dLevel D)) (.neg (.atom (dAddrBit d))),
        alciVAll alciTailMid1 alciTail1 (alciVAll alciTailMid2 alciTail2 (.atom (alciPA d)))),
      (.and (.atom (dLevel D)) (.atom (dAddrBit d)),
        alciVAll alciTailMid1 alciTail1 (alciVAll alciTailMid2 alciTail2 (.atom (alciQA d)))),
      (.and (.atom (dLevel D)) (.neg (.atom (dAddrBit d))),
        alciVAll alciTailMid1 alciTail1 (.atom (alciQA d))),
      (.and (.atom (dLevel D)) (.atom (dAddrBit d)),
        alciVAll alciTailMid1 alciTail1 (alciVAll alciTailMid2 alciTail2 (.atom (alciPB d)))),
      (.and (.atom (dLevel D)) (.neg (.atom (dAddrBit d))),
        alciVAll alciTailMid1 alciTail1 (.atom (alciPB d))),
      (.and (.atom (dLevel D)) (.atom (dAddrBit d)),
        alciVAll alciTailMid1 alciTail1 (.atom (alciQB d))),
      (.and (.atom (dLevel D)) (.neg (.atom (dAddrBit d))),
        alciVAll alciTailMid1 alciTail1 (alciVAll alciTailMid2 alciTail2 (.atom (alciQB d)))) ])

/-- Complete $\mathcal{ALCI}$ TBox encoding the ATM `tbl` for input length `n` and depth `B`. -/
@[expose] def mkALCIATMTBox (tbl : ATMTable) (n B : ℕ) : ALCITBox :=
  let D := B + tapeBitsOf tbl.kT + 1
  { concepts := atmDLConcepts tbl n B ++ alciExtraConcepts D
    roles := alciRoles
    gcis := atmDLGCIs tbl n B alciMod ++ alciExtraGCIs n B (tapeBitsOf tbl.kT) }

/-! ### $\mathcal{ALCI}$ Mismatch CQs and eKAB Task -/

/-- Node variable `j` (`0 ≤ j ≤ D`) along the `u → x` V-chain (`j=0` is `0`). -/
@[expose] def alciVarX (j : ℕ) : ℕ := if j = 0 then 0 else 4 + 2 * j

/-- Midpoint variable `j` (`0 ≤ j < D`) along the `u → x` V-chain. -/
@[expose] def alciMidX (j : ℕ) : ℕ := 5 + 2 * j

/-- Node variable `j` (`0 ≤ j ≤ D`) along the `v → y` V-chain (`j=0` is `4`). -/
@[expose] def alciVarY (D j : ℕ) : ℕ := if j = 0 then 4 else 4 + 2 * D + 2 * j

/-- Midpoint variable `j` (`0 ≤ j < D`) along the `v → y` V-chain. -/
@[expose] def alciMidY (D j : ℕ) : ℕ := 5 + 2 * D + 2 * j

/-- Length (`2D + 9`) of each bit-copy V-chain from `x` to `y`. -/
@[expose] def alciChainLen (D : ℕ) : ℕ := 2 * D + 9

/-- Start variable ID of bit-copy block `idx` (`0 ≤ idx < 2D`). -/
@[expose] def alciChainBlk (D idx : ℕ) : ℕ := 5 + 4 * D + idx * (2 * alciChainLen D)

/-- Node variable `j` (`0 ≤ j ≤ alciChainLen D`) along bit-copy block `idx`. -/
@[expose] def alciChainNode (D idx j : ℕ) : ℕ :=
  if j = 0 then alciVarX D
  else if j = alciChainLen D then alciVarY D D
  else alciChainBlk D idx + 2 * j

/-- Midpoint variable `j` (`0 ≤ j < alciChainLen D`) along bit-copy block `idx`. -/
@[expose] def alciChainMid (D idx j : ℕ) : ℕ := alciChainBlk D idx + 2 * j + 1

/-- Boolean CQ detecting a leaf-bit discrepancy (`flip = false`: `Exp ∧ ¬Cur`;
`flip = true`: `¬Exp ∧ Cur`) between leaves `x` and `y` at identical address across `u → v`. -/
@[expose] def alciMismatchCQ (D : ℕ) (flip : Bool) : CQ :=
  let L := alciChainLen D
  let totalVars := 5 + 4 * D + (2 * D) * (2 * L)
  let xLeaf := alciVarX D
  let yLeaf := alciVarY D D
  let bridgeAtoms : List CQAtom :=
    [ .concept dCfg (.var 0),
      .role alciS (.var 0) (.var 1), .concept alciCfgMid1 (.var 1), .role alciS (.var 2) (.var 1),
      .concept alciCfgBridge (.var 2),
      .role alciS (.var 2) (.var 3), .concept alciCfgMid2 (.var 3), .role alciS (.var 4) (.var 3),
      .concept dCfg (.var 4) ]
  let xAtoms : List CQAtom :=
    (List.range D).flatMap fun j =>
      [ .role alciS (.var (alciVarX j)) (.var (alciMidX j)),
        .concept (alciTreeMid j) (.var (alciMidX j)),
        .role alciS (.var (alciVarX (j + 1))) (.var (alciMidX j)),
        .concept (dLevel (j + 1)) (.var (alciVarX (j + 1))) ]
  let yAtoms : List CQAtom :=
    (List.range D).flatMap fun j =>
      [ .role alciS (.var (alciVarY D j)) (.var (alciMidY D j)),
        .concept (alciTreeMid j) (.var (alciMidY D j)),
        .role alciS (.var (alciVarY D (j + 1))) (.var (alciMidY D j)),
        .concept (dLevel (j + 1)) (.var (alciVarY D (j + 1))) ]
  let valAtoms : List CQAtom :=
    if flip then [ .concept alciNotExpBit (.var xLeaf), .concept dCurBit (.var yLeaf) ]
    else [ .concept dExpBit (.var xLeaf), .concept alciNotCurBit (.var yLeaf) ]
  let mkCopyAtoms (idx pC qC : ℕ) : List CQAtom :=
    [ .concept pC (.var (alciChainNode D idx 2)),
      .concept qC (.var (alciChainNode D idx (2 * D + 7))) ] ++
    ((List.range L).flatMap fun j =>
      [ .role alciS (.var (alciChainNode D idx j)) (.var (alciChainMid D idx j)),
        .role alciS (.var (alciChainNode D idx (j + 1))) (.var (alciChainMid D idx j)) ])
  let bitAtoms : List CQAtom :=
    (List.range D).flatMap fun d =>
      mkCopyAtoms (2 * d) (alciPA d) (alciQA d) ++
      mkCopyAtoms (2 * d + 1) (alciPB d) (alciQB d)
  ⟨List.range totalVars, bridgeAtoms ++ xAtoms ++ yAtoms ++ valAtoms ++ bitAtoms⟩

/-- UCQ of all bad witnesses (tape mismatch or rejecting halting state). -/
@[expose] def alciBadUCQ (D : ℕ) : UCQ :=
  [alciMismatchCQ D false, alciMismatchCQ D true, dlRejectCQ]

/-- Single 0-parameter eKAB action firing iff the $\mathcal{ALCI}$ KB does NOT entail
`alciBadUCQ D`. -/
@[expose] def alciAcceptAction (D : ℕ) : EKABAction :=
  ⟨[], .not (.ucq (alciBadUCQ D) []),
    [⟨[], .not (.atom ⟨atmGoalPred, []⟩), [⟨atmGoalPred, []⟩], []⟩]⟩

/-- $\mathcal{ALCI}$ eKAB domain description for ATM `tbl`, input length `n`, and depth `B`. -/
@[expose] def mkALCIATMDomain (tbl : ATMTable) (n B : ℕ) : EKABDomain :=
  let T := mkALCIATMTBox tbl n B
  let D := B + tapeBitsOf tbl.kT + 1
  { preds := atmGoalPred :: T.concepts.map conceptPred ++ T.roles.map rolePred
    actions := [alciAcceptAction D]
    tbox := T.toTBox }

/-- 1-step $\mathcal{ALCI}$ eKAB planning task for ATM `tbl`, depth `B`, and word `w`. -/
@[expose] def mkALCIATMTask (tbl : ATMTable) (B : ℕ) (w : List Bool) : EKABTask :=
  { domain := mkALCIATMDomain tbl w.length B
    objs := [0]
    init := mkATMSROIQInit w
    goal := ⟨atmGoalPred, []⟩ }

/-! ### TBox Well-Formedness and `DLModBounds` -/
theorem alciModBounds (tbl : ATMTable) (n B : ℕ) :
    let D := B + tapeBitsOf tbl.kT + 1
    let T := mkALCIATMTBox tbl n B
    DLModBounds T.concepts T.roles D alciMod 20 (64 * (D + 2) + 64) := by
  intro D T
  have hC : ∀ c ∈ atmDLConcepts tbl n B, c ∈ T.concepts :=
    fun c hc => List.mem_append_left _ hc
  have hE : ∀ c ∈ alciExtraConcepts D, c ∈ T.concepts :=
    fun c hc => List.mem_append_right _ hc
  have hCfg : dCfg ∈ T.concepts := hC _ (by simp [atmDLConcepts_def])
  have hLev : ∀ d ≤ D, dLevel d ∈ T.concepts := fun d hd =>
    hC _ (by
      simp only [atmDLConcepts_def, List.mem_append, List.mem_map, List.mem_range]
      left; left; left; left; left; left; left; left; left; left; left; left; left; left; left;
      left; right; exact ⟨d, by omega, rfl⟩)
  have hTM : ∀ d < D, alciTreeMid d ∈ T.concepts := fun d hd =>
    hE _ (by
      simp only [alciExtraConcepts, List.mem_append, List.mem_map, List.mem_range]
      left; left; left; left; right; exact ⟨d, hd, rfl⟩)
  have hM1 : alciCfgMid1 ∈ T.concepts := hE _ (by simp [alciExtraConcepts])
  have hBr : alciCfgBridge ∈ T.concepts := hE _ (by simp [alciExtraConcepts])
  have hM2 : alciCfgMid2 ∈ T.concepts := hE _ (by simp [alciExtraConcepts])
  have hS : alciS ∈ T.roles := by simp [T, mkALCIATMTBox, alciRoles]
  have hSi : alciSInv ∈ T.roles := by simp [T, mkALCIATMTBox, alciRoles]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd C hC1 hR1
    exact ⟨⟨hTM d hd, hLev (d + 1) (by omega), hC1⟩, ⟨hS, trivial, hSi, trivial, hR1⟩⟩
  · intro d hd C hC1 hR1
    exact ⟨⟨hTM d hd, hLev (d + 1) (by omega), hC1⟩, ⟨hS, trivial, hSi, trivial, hR1⟩⟩
  · intro C hC1 hR1
    exact ⟨⟨hM1, hBr, hM2, hCfg, hC1⟩,
      ⟨hS, trivial, hSi, trivial, hS, trivial, hSi, trivial, hR1⟩⟩
  · intro C hC1 hR1
    exact ⟨⟨hM1, hBr, hM2, hCfg, hC1⟩,
      ⟨hS, trivial, hSi, trivial, hS, trivial, hSi, trivial, hR1⟩⟩
  · intro d hd C
    refine ⟨by simp [alciMod, alciVEx, DLConcept.astSize_eq3, DLConcept.astSize_eq5,
      DLConcept.astSize_eq7]; omega, ?_⟩
    simp only [alciMod, alciVEx, DLConcept.maxId_eq3, DLConcept.maxId_eq5, DLConcept.maxId_eq7,
      alciS, alciSInv, invRole_def, alciTreeMid, dLevel_def,
      cId_def, ↓reduceIte]
    omega
  · intro d hd C
    refine ⟨by simp [alciMod, alciVAll, DLConcept.imp_def,
      DLConcept.astSize_eq3, DLConcept.astSize_eq4,
      DLConcept.astSize_eq6, DLConcept.astSize_eq8]; omega, ?_⟩
    simp only [alciMod, alciVAll, DLConcept.imp_def,
      DLConcept.maxId_eq3, DLConcept.maxId_eq4, DLConcept.maxId_eq6,
      DLConcept.maxId_eq8, alciS, alciSInv, invRole_def,
      alciTreeMid, dLevel_def, cId_def, ↓reduceIte]
    omega
  · intro C
    refine ⟨by simp [alciMod, alciVEx, DLConcept.astSize_eq3, DLConcept.astSize_eq5,
      DLConcept.astSize_eq7]; omega, ?_⟩
    simp only [alciMod, alciVEx, DLConcept.maxId_eq3, DLConcept.maxId_eq5, DLConcept.maxId_eq7,
      alciS, alciSInv, invRole_def, alciCfgMid1,
      alciCfgBridge, alciCfgMid2, dCfg_def, cId_def, ↓reduceIte]
    omega
  · intro C
    refine ⟨by simp [alciMod, alciVAll, DLConcept.imp_def,
      DLConcept.astSize_eq3, DLConcept.astSize_eq4,
      DLConcept.astSize_eq6, DLConcept.astSize_eq8]; omega, ?_⟩
    simp only [alciMod, alciVAll, DLConcept.imp_def,
      DLConcept.maxId_eq3, DLConcept.maxId_eq4, DLConcept.maxId_eq6,
      DLConcept.maxId_eq8, alciS, alciSInv, invRole_def,
      alciCfgMid1, alciCfgBridge, alciCfgMid2, dCfg_def, cId_def, ↓reduceIte]
    omega
theorem mkALCIATMTBox_wellFormed {tbl : ATMTable} {n B : ℕ}
    (hval : tbl.Valid)
    (hNextQ : ∀ r ∈ tbl.rows, ∀ b : Bool, r.nextQ b ≤ tbl.numStates) :
    (mkALCIATMTBox tbl n B).WellFormed := by
  set D := B + tapeBitsOf tbl.kT + 1
  set T := mkALCIATMTBox tbl n B
  have hC : ∀ c ∈ atmDLConcepts tbl n B, c ∈ T.concepts :=
    fun c hc => List.mem_append_left _ hc
  have hE : ∀ c ∈ alciExtraConcepts D, c ∈ T.concepts :=
    fun c hc => List.mem_append_right _ hc
  have hS : alciS ∈ T.roles := by simp [T, mkALCIATMTBox, alciRoles]
  have hSi : alciSInv ∈ T.roles := by simp [T, mkALCIATMTBox, alciRoles]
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
    left; left; left; left; left; left; left; left; left; left; right; exact ⟨m, hm, s, hs, rfl⟩)
  have hIM : alciInitMid ∈ T.concepts := hE _ (by simp [alciExtraConcepts])
  have hTM1 : alciTailMid1 ∈ T.concepts := hE _ (by simp [alciExtraConcepts])
  have hT1 : alciTail1 ∈ T.concepts := hE _ (by simp [alciExtraConcepts])
  have hTM2 : alciTailMid2 ∈ T.concepts := hE _ (by simp [alciExtraConcepts])
  have hT2 : alciTail2 ∈ T.concepts := hE _ (by simp [alciExtraConcepts])
  have hNC : alciNotCurBit ∈ T.concepts := hE _ (by simp [alciExtraConcepts])
  have hNE : alciNotExpBit ∈ T.concepts := hE _ (by simp [alciExtraConcepts])
  have hPA : ∀ d < D, alciPA d ∈ T.concepts := fun d hd =>
    hE _ (by simp only [alciExtraConcepts, List.mem_append, List.mem_map, List.mem_range]
             left; left; left; right; exact ⟨d, hd, rfl⟩)
  have hQA : ∀ d < D, alciQA d ∈ T.concepts := fun d hd =>
    hE _ (by simp only [alciExtraConcepts, List.mem_append, List.mem_map, List.mem_range]
             left; left; right; exact ⟨d, hd, rfl⟩)
  have hPB : ∀ d < D, alciPB d ∈ T.concepts := fun d hd =>
    hE _ (by simp only [alciExtraConcepts, List.mem_append, List.mem_map, List.mem_range]
             left; right; exact ⟨d, hd, rfl⟩)
  have hQB : ∀ d < D, alciQB d ∈ T.concepts := fun d hd =>
    hE _ (by simp only [alciExtraConcepts, List.mem_append, List.mem_map, List.mem_range]
             right; exact ⟨d, hd, rfl⟩)
  refine ⟨?_, ?_⟩
  · intro r hr
    simp only [T, mkALCIATMTBox, alciRoles, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with rfl | rfl
    · right; rfl
    · left; exact invRole_invRole alciS
  · intro g hg
    simp only [T, mkALCIATMTBox, List.mem_append] at hg; rcases hg with hg | hg
    · exact atmDLGCIs_wellFormed hval hNextQ hC (alciModBounds tbl n B) g hg
    · simp only [alciExtraGCIs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_flatMap, List.mem_map, List.mem_range] at hg
      rcases hg with ((rfl | rfl | rfl | rfl) | ⟨m, hm, s, hs, rfl⟩) |
        ⟨d, hd, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩
      · exact ⟨hInitRoot, ⟨hIM, hCfg, hInit⟩, trivial, ⟨hS, trivial, hSi, trivial, trivial⟩⟩
      · exact ⟨hLevD, ⟨hTM1, hT1, hTM2, hT2, trivial⟩, trivial,
          ⟨hS, trivial, hSi, trivial, hS, trivial, hSi, trivial, trivial⟩⟩
      · exact ⟨⟨hLevD, hCur⟩, hNC, ⟨trivial, trivial⟩, trivial⟩
      · exact ⟨⟨hLevD, hExp⟩, hNE, ⟨trivial, trivial⟩, trivial⟩
      · exact ⟨⟨hInitRoot, hInSym m hm s hs⟩, ⟨hIM, hCfg, hInSym m hm s hs⟩,
          ⟨trivial, trivial⟩, ⟨hS, trivial, hSi, trivial, trivial⟩⟩
      · exact ⟨⟨hLevD, hAddr d hd⟩, ⟨hTM1, hT1, hPA d hd⟩,
          ⟨trivial, trivial⟩, ⟨hS, trivial, hSi, trivial, trivial⟩⟩
      · exact ⟨⟨hLevD, hAddr d hd⟩, ⟨hTM1, hT1, hTM2, hT2, hPA d hd⟩,
          ⟨trivial, trivial⟩, ⟨hS, trivial, hSi, trivial, hS, trivial, hSi, trivial, trivial⟩⟩
      · exact ⟨⟨hLevD, hAddr d hd⟩, ⟨hTM1, hT1, hTM2, hT2, hQA d hd⟩,
          ⟨trivial, trivial⟩, ⟨hS, trivial, hSi, trivial, hS, trivial, hSi, trivial, trivial⟩⟩
      · exact ⟨⟨hLevD, hAddr d hd⟩, ⟨hTM1, hT1, hQA d hd⟩,
          ⟨trivial, trivial⟩, ⟨hS, trivial, hSi, trivial, trivial⟩⟩
      · exact ⟨⟨hLevD, hAddr d hd⟩, ⟨hTM1, hT1, hTM2, hT2, hPB d hd⟩,
          ⟨trivial, trivial⟩, ⟨hS, trivial, hSi, trivial, hS, trivial, hSi, trivial, trivial⟩⟩
      · exact ⟨⟨hLevD, hAddr d hd⟩, ⟨hTM1, hT1, hPB d hd⟩,
          ⟨trivial, trivial⟩, ⟨hS, trivial, hSi, trivial, trivial⟩⟩
      · exact ⟨⟨hLevD, hAddr d hd⟩, ⟨hTM1, hT1, hQB d hd⟩,
          ⟨trivial, trivial⟩, ⟨hS, trivial, hSi, trivial, trivial⟩⟩
      · exact ⟨⟨hLevD, hAddr d hd⟩, ⟨hTM1, hT1, hTM2, hT2, hQB d hd⟩,
          ⟨trivial, trivial⟩, ⟨hS, trivial, hSi, trivial, hS, trivial, hSi, trivial, trivial⟩⟩

/-! ### Soundness: Non-Entailment of `alciBadUCQ` Implies `atm.Accepts w` -/

/-- A single V-step in `I` via midpoint concept `mid` to target concept `tgt`. -/
@[expose] def alciVStep {Δ : Type*} (I : Interpretation Δ) (mid tgt : ℕ) (a b : Δ) : Prop :=
  ∃ m, I.interp (rolePred alciS) [a, m] ∧ I.interp (conceptPred mid) [m] ∧
    I.interp (rolePred alciS) [b, m] ∧ I.interp (conceptPred tgt) [b]

/-- Unlabeled V-step in `I` (`∃ m, s(a, m) ∧ s(b, m)`). -/
@[expose] def alciVRel {Δ : Type*} (I : Interpretation Δ) (a b : Δ) : Prop :=
  ∃ m, I.interp (rolePred alciS) [a, m] ∧ I.interp (rolePred alciS) [b, m]

/-- $\mathcal{ALCI}$ 2-V-step relation between configurations. -/
@[expose] def alciCfgStep {Δ : Type*} (I : Interpretation Δ) (u v : Δ) : Prop :=
  ∃ br, alciVStep I alciCfgMid1 alciCfgBridge u br ∧ alciVStep I alciCfgMid2 dCfg br v

/-- $\mathcal{ALCI}$ tree-edge relation at depth `d`. -/
@[expose] def alciTreeStep {Δ : Type*} (I : Interpretation Δ) (d : ℕ) (x y : Δ) : Prop :=
  alciVStep I (alciTreeMid d) (dLevel (d + 1)) x y
theorem alciVEx_eval_iff {Δ : Type*} (I : Interpretation Δ)
    (hInv : ∀ x y : Δ, I.interp (rolePred alciS) [x, y] ↔ I.interp (rolePred alciSInv) [y, x])
    (mid tgt : ℕ) (C : DLConcept) (x : Δ) :
    (alciVEx mid tgt C).eval I x ↔ ∃ y, alciVStep I mid tgt x y ∧ C.eval I y := by
  simp only [alciVEx, DLConcept.eval_eq3, DLConcept.eval_eq5, DLConcept.eval_eq7, alciVStep]
  constructor
  · rintro ⟨m, h1, h2, y, h3, h4, h5⟩
    exact ⟨y, ⟨m, h1, h2, (hInv y m).mpr h3, h4⟩, h5⟩
  · rintro ⟨y, ⟨m, h1, h2, h3, h4⟩, h5⟩
    exact ⟨m, h1, h2, y, (hInv y m).mp h3, h4, h5⟩
theorem alciVAll_eval_iff {Δ : Type*} (I : Interpretation Δ)
    (hInv : ∀ x y : Δ, I.interp (rolePred alciS) [x, y] ↔ I.interp (rolePred alciSInv) [y, x])
    (mid tgt : ℕ) (C : DLConcept) (x : Δ) :
    (alciVAll mid tgt C).eval I x ↔ ∀ y, alciVStep I mid tgt x y → C.eval I y := by
  simp only [alciVAll, DLConcept.eval_eq3, DLConcept.eval_eq8, DLConcept.eval_imp, alciVStep]
  constructor
  · intro h y ⟨m, h1, h2, h3, h4⟩; exact h m h1 h2 y ((hInv y m).mp h3) h4
  · intro h m h1 h2 y h3 h4; exact h y ⟨m, h1, h2, (hInv y m).mpr h3, h4⟩
theorem alciModSpec {Δ : Type*} (I : Interpretation Δ)
    (hInv : ∀ x y : Δ, I.interp (rolePred alciS) [x, y] ↔ I.interp (rolePred alciSInv) [y, x]) :
    DLModSpec I alciMod (alciCfgStep I) (alciTreeStep I) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d C x; exact alciVEx_eval_iff I hInv _ _ C x
  · intro d C x; exact alciVAll_eval_iff I hInv _ _ C x
  · intro C x _
    simp only [alciMod, alciVEx_eval_iff I hInv, alciCfgStep]; constructor
    · rintro ⟨br, h1, v, h2, hC⟩; exact ⟨v, ⟨br, h1, h2⟩, hC⟩
    · rintro ⟨v, ⟨br, h1, h2⟩, hC⟩; exact ⟨br, h1, v, h2, hC⟩
  · intro C x _
    simp only [alciMod, alciVAll_eval_iff I hInv, alciCfgStep]; constructor
    · intro h v ⟨br, h1, h2⟩; exact h br h1 v h2
    · intro h br h1 v h2; exact h v ⟨br, h1, h2⟩
private theorem alci_tapePath_chain {Δ : Type*} {I : Interpretation Δ} {D : ℕ}
    {u x : Δ} {p : List Bool} (hp : TapePath (alciTreeStep I) I D u p x) :
    ∃ (f fm : ℕ → Δ), f 0 = u ∧ f p.length = x ∧
      (∀ j < p.length,
        I.interp (rolePred alciS) [f j, fm j] ∧
        I.interp (conceptPred (alciTreeMid j)) [fm j] ∧
        I.interp (rolePred alciS) [f (j + 1), fm j] ∧
        I.interp (conceptPred (dLevel (j + 1))) [f (j + 1)]) := by
  induction hp with
  | nil u => exact ⟨fun _ => u, fun _ => u, rfl, rfl, fun j hj => by simp at hj⟩
  | @snoc d u y z p b hrest hstep _ ih =>
    have hplen : p.length = d := hrest.length_eq
    obtain ⟨f, fm, hf0, hfn, hchain⟩ := ih
    obtain ⟨m, hm1, hm2, hm3, hm4⟩ := hstep
    refine ⟨fun j => if j ≤ p.length then f j else z,
      fun j => if j < p.length then fm j else m,
      by simp [hf0], by simp, fun j hj => ?_⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at hj
    by_cases hlt : j < p.length
    · have h1 : j ≤ p.length := le_of_lt hlt
      have h2 : j + 1 ≤ p.length := hlt
      simp only [h1, h2, hlt, ↓reduceIte]; exact hchain j hlt
    · have hjeq : j = p.length := by omega
      subst hjeq
      have h1 : p.length ≤ p.length := le_rfl
      have h2 : ¬ (p.length + 1 ≤ p.length) := by omega
      have h3 : ¬ (p.length < p.length) := lt_irrefl _
      simp only [h1, h2, h3, ↓reduceIte, hfn]; rw [hplen]; exact ⟨hm1, hm2, hm3, hm4⟩
private theorem alci_tapePath_addr {Δ : Type*} {I : Interpretation Δ}
    (hInv : ∀ x y : Δ, I.interp (rolePred alciS) [x, y] ↔ I.interp (rolePred alciSInv) [y, x])
    {tbl : ATMTable} {n B : ℕ}
    (hgcis : ∀ g ∈ atmDLGCIs tbl n B alciMod, ∀ x : Δ, g.1.eval I x → g.2.eval I x)
    {k : ℕ} {u x : Δ} {p : List Bool}
    (hp : TapePath (alciTreeStep I) I k u p x)
    (hk : k ≤ B + tapeBitsOf tbl.kT + 1)
    (hu : I.interp (conceptPred dCfg) [u]) :
    I.interp (conceptPred (dLevel p.length)) [x] ∧
    ∀ d < p.length, I.interp (conceptPred (dAddrBit d)) [x] ↔ p.getD d false = true := by
  have htree : ∀ g ∈ atmTreeGenGCIs tbl B alciMod, ∀ z : Δ, g.1.eval I z → g.2.eval I z :=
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
    obtain ⟨hlvy, haddr_y⟩ := ih (by omega) hu hLev0
    refine ⟨?_, fun d hd => ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil, hplen]
      obtain ⟨_, _, _, _, hlv⟩ := hstep; exact hlv
    · simp only [List.length_append, List.length_cons, List.length_nil] at hd
      rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hlt | rfl
      · have hget : (p ++ [b]).getD d false = p.getD d false := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
        rw [hget, ← haddr_y d hlt]
        have hmemP : (.and (.atom (dLevel d0)) (.atom (dAddrBit d)),
            alciMod.treeAll d0 (.atom (dAddrBit d))) ∈ atmTreeGenGCIs tbl B alciMod := by
          simp only [atmTreeGenGCIs_def, List.mem_flatMap, List.mem_range]
          refine ⟨d0, by omega, ?_⟩
          simp only [List.mem_append]; left; right
          simp only [List.mem_flatMap, List.mem_range]; exact ⟨d, by omega, by simp⟩
        have hmemN : (.and (.atom (dLevel d0)) (.neg (.atom (dAddrBit d))),
            alciMod.treeAll d0 (.neg (.atom (dAddrBit d)))) ∈ atmTreeGenGCIs tbl B alciMod := by
          simp only [atmTreeGenGCIs_def, List.mem_flatMap, List.mem_range]
          refine ⟨d0, by omega, ?_⟩
          simp only [List.mem_append]; left; right
          simp only [List.mem_flatMap, List.mem_range]; exact ⟨d, by omega, by simp⟩
        rw [hplen] at hlvy; constructor
        · intro hz; by_contra hny
          exact ((alciModSpec I hInv).treeAll_iff d0 (.neg (.atom (dAddrBit d))) y).mp
            (htree _ hmemN y ⟨hlvy, hny⟩) z hstep hz
        · intro hy
          exact ((alciModSpec I hInv).treeAll_iff d0 (.atom (dAddrBit d)) y).mp
            (htree _ hmemP y ⟨hlvy, hy⟩) z hstep
      · have hget : (p ++ [b]).getD p.length false = b := by simp [List.getD_eq_getElem?_getD]
        rw [hget, hplen]; exact hbit

/-- Soundness of the $\mathcal{ALCI}$ reduction: any model of `(mkATMSROIQInit w, mkALCIATMTBox)`
that avoids `alciBadUCQ D` witnesses `atm.Accepts w`. -/
theorem alci_sound {kT numStates : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (eS : QState ≃ Fin numStates)
    (w : List Bool) {B S t : ℕ} (hB : 2 ≤ B)
    (hS : atm.toPTM.toNTM.RunsInSpace w S)
    (hSB : S + 2 ≤ 2 ^ (B - 1))
    (hT : atm.toPTM.toNTM.RunsInTime w t)
    {Δ : Type} [Nonempty Δ] (I : Interpretation Δ)
    (hinit : I.satisfiesState (mkATMSROIQInit w))
    (htbox : I.satisfiesTBox (mkALCIATMTBox (compileATM atm eS) w.length B).toTBox)
    (hnobad : ¬ (alciBadUCQ (B + tapeBitsOf kT + 1)).evalOW I (fun _ => 0)) :
    atm.Accepts w := by
  set tbl := compileATM atm eS
  set D := B + tapeBitsOf kT + 1
  obtain ⟨hAllGCI, hRoleInv⟩ := (ALCITBox.satisfiesTBox_iff I _).mp htbox
  have hInv : ∀ x y : Δ, I.interp (rolePred alciS) [x, y] ↔
      I.interp (rolePred alciSInv) [y, x] := fun x y =>
    ⟨hRoleInv alciS (by simp [mkALCIATMTBox, alciRoles]) x y,
     fun h => by
       have h2 := hRoleInv alciSInv (by simp [mkALCIATMTBox, alciRoles]) y x h
       rwa [show invRole alciSInv = alciS from invRole_invRole alciS] at h2⟩
  have hATM : ∀ g ∈ atmDLGCIs tbl w.length B alciMod, ∀ x : Δ, g.1.eval I x → g.2.eval I x :=
    fun g hg => hAllGCI g (List.mem_append_left _ hg)
  have hExt : ∀ g ∈ alciExtraGCIs w.length B (tapeBitsOf kT),
      ∀ x : Δ, g.1.eval I x → g.2.eval I x :=
    fun g hg => hAllGCI g (List.mem_append_right _ hg)
  have hr0 : I.interp (conceptPred cInitRoot) [I.const 0] :=
    hinit ⟨conceptPred cInitRoot, [0]⟩ (by simp [mkATMSROIQInit_def])
  have hr0_in : ∀ m < w.length + 2,
      I.interp (conceptPred (cInSym m (inputSymAt w m))) [I.const 0] := fun m hm =>
    hinit ⟨conceptPred (cInSym m (inputSymAt w m)), [0]⟩ (by
      simp only [mkATMSROIQInit_def, List.mem_cons, List.mem_map, List.mem_range]
      right; exact ⟨m, hm, rfl⟩)
  have hRootEx : (.atom cInitRoot, alciVEx alciInitMid dCfg (.atom dInitNode)) ∈
      alciExtraGCIs w.length B (tapeBitsOf kT) := by
    simp only [alciExtraGCIs, List.mem_append]; left; left; simp
  obtain ⟨u₀, hr0_u0, hu0_init⟩ :=
    (alciVEx_eval_iff I hInv _ _ _ _).mp (hExt _ hRootEx (I.const 0) hr0)
  have hu0_cfg : I.interp (conceptPred dCfg) [u₀] := by
    obtain ⟨_, _, _, _, h⟩ := hr0_u0; exact h
  have hu0_in : ∀ m < w.length + 2, I.interp (conceptPred (cInSym m (inputSymAt w m))) [u₀] := by
    intro m hm
    have hlt3 : inputSymAt w m < 3 := by dsimp only [inputSymAt_def]; split_ifs <;> omega
    have hmem : (.and (.atom cInitRoot) (.atom (cInSym m (inputSymAt w m))),
        alciVAll alciInitMid dCfg (.atom (cInSym m (inputSymAt w m)))) ∈
        alciExtraGCIs w.length B (tapeBitsOf kT) := by
      simp only [alciExtraGCIs, List.mem_append]; left; right
      simp only [List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨m, hm, inputSymAt w m, hlt3, rfl⟩
    exact (alciVAll_eval_iff I hInv _ _ _ _).mp
      (hExt _ hmem (I.const 0) ⟨hr0, hr0_in m hm⟩) u₀ hr0_u0
  have hnoRej : ∀ x : Δ, ¬ I.interp (conceptPred dReject) [x] := by
    intro x hrej; apply hnobad
    refine ⟨dlRejectCQ, by simp [alciBadUCQ], fun v => if v = 0 then x else I.const 0, ?_, ?_⟩
    · intro v hv
      have hne : v ≠ 0 := fun h => hv (by simp [dlRejectCQ_def, h])
      simp [hne]
    · intro a ha; simp only [dlRejectCQ_def, List.mem_singleton] at ha; subst ha
      simpa [CQAtom.evalOW_eq1, CQAtom.evalOW_eq2, CQAtom.evalOW_eq3, CQAtom.evalOW_eq4,
        Term.evalOW_eq1, Term.evalOW_eq2] using hrej
  have hcopy : ∀ u v, Relation.ReflTransGen (alciCfgStep I) u₀ u →
      I.interp (conceptPred dCfg) [u] → alciCfgStep I u v →
      ∀ p : List Bool, p.length = D →
      ∀ x y, TapePath (alciTreeStep I) I D u p x → TapePath (alciTreeStep I) I D v p y →
      (I.interp (conceptPred dExpBit) [x] ↔ I.interp (conceptPred dCurBit) [y]) := by
    intro u v _ hu_cfg ⟨br, ⟨m1, hu_m1, hm1_c, hbr_m1, hbr_c⟩,
      ⟨m2, hbr_m2, hm2_c, hv_m2, hv_c⟩⟩ p hplen x y hpx hpy
    obtain ⟨fx, fmx, hfx0, hfxD, hfx_ch⟩ := alci_tapePath_chain hpx
    obtain ⟨fy, fmy, hfy0, hfyD, hfy_ch⟩ := alci_tapePath_chain hpy
    rw [hplen] at hfxD hfyD; obtain ⟨hlvx, haddrx⟩ := alci_tapePath_addr hInv hATM hpx le_rfl hu_cfg
    obtain ⟨hlvy, haddry⟩ := alci_tapePath_addr hInv hATM hpy le_rfl hv_c
    rw [hplen] at hlvx hlvy haddrx haddry
    have hTailMem : (.atom (dLevel D),
        alciVEx alciTailMid1 alciTail1 (alciVEx alciTailMid2 alciTail2 .top)) ∈
        alciExtraGCIs w.length B (tapeBitsOf kT) := by
      simp only [alciExtraGCIs, List.mem_append]; left; left; simp [D]
    obtain ⟨t1x, hx_t1, hrestx⟩ :=
      (alciVEx_eval_iff I hInv _ _ _ _).mp (hExt _ hTailMem x hlvx)
    obtain ⟨t2x, ht1_t2x, -⟩ := (alciVEx_eval_iff I hInv _ _ _ _).mp hrestx
    obtain ⟨t1y, hy_t1, hresty⟩ :=
      (alciVEx_eval_iff I hInv _ _ _ _).mp (hExt _ hTailMem y hlvy)
    obtain ⟨t2y, ht1_t2y, -⟩ := (alciVEx_eval_iff I hInv _ _ _ _).mp hresty
    have ⟨mx1, hx_mx1, _, ht1x_mx1, _⟩ := hx_t1
    have ⟨mx2, ht1x_mx2, _, ht2x_mx2, _⟩ := ht1_t2x
    have ⟨my1, hy_my1, _, ht1y_my1, _⟩ := hy_t1
    have ⟨my2, ht1y_my2, _, ht2y_my2, _⟩ := ht1_t2y
    -- Build the `2D + 2`-step V-path from `x` to `y` through `u — br — v`:
    let coreNode : ℕ → Δ := fun j =>
      if j ≤ D then fx (D - j)
      else if j = D + 1 then br
      else fy (j - (D + 2))
    let coreMid : ℕ → Δ := fun j =>
      if j < D then fmx (D - 1 - j)
      else if j = D then m1
      else if j = D + 1 then m2
      else fmy (j - (D + 2))
    have hCore : coreNode 0 = x ∧ coreNode (2 * D + 2) = y ∧
        ∀ j < 2 * D + 2, I.interp (rolePred alciS) [coreNode j, coreMid j] ∧
          I.interp (rolePred alciS) [coreNode (j + 1), coreMid j] := by
      refine ⟨by simp [coreNode, hfxD], ?_, fun j hj => ?_⟩
      · dsimp only [coreNode]
        have h1 : ¬ (2 * D + 2 ≤ D) := by omega
        have h2 : 2 * D + 2 ≠ D + 1 := by omega
        have h3 : 2 * D + 2 - (D + 2) = D := by omega
        simp only [h1, h2, ↓reduceIte, h3, hfyD]
      · dsimp only [coreNode, coreMid]
        by_cases hjD : j < D
        · have h1 : j ≤ D := le_of_lt hjD
          have h2 : j + 1 ≤ D := hjD
          have hsub : D - j = (D - 1 - j) + 1 := by omega
          have hsub2 : D - (j + 1) = D - 1 - j := by omega
          simp only [hjD, h1, h2, ↓reduceIte, hsub, hsub2]
          have hc := hfx_ch (D - 1 - j) (by omega)
          exact ⟨hc.2.2.1, hc.1⟩
        · by_cases hjeq : j = D
          · subst hjeq
            simp only [lt_irrefl, le_refl, show ¬ (D + 1 ≤ D) by omega, ↓reduceIte,
              Nat.sub_self, hfx0]
            exact ⟨hu_m1, hbr_m1⟩
          · by_cases hjeq1 : j = D + 1
            · subst hjeq1
              have h1 : ¬ (D + 1 < D) := by omega
              have h2 : D + 1 ≠ D := by omega
              have h3 : ¬ (D + 1 ≤ D) := by omega
              have h4 : ¬ (D + 1 + 1 ≤ D) := by omega
              have h5 : D + 1 + 1 ≠ D + 1 := by omega
              have h6 : D + 1 + 1 - (D + 2) = 0 := by omega
              simp only [h1, h2, h3, h4, h5, ↓reduceIte, h6, hfy0]; exact ⟨hbr_m2, hv_m2⟩
            · have h1 : ¬ (j < D) := by omega
              have h2 : j ≠ D := by omega
              have h3 : j ≠ D + 1 := by omega
              have h4 : ¬ (j ≤ D) := by omega
              have h5 : ¬ (j + 1 ≤ D) := by omega
              have h6 : j + 1 ≠ D + 1 := by omega
              have h7 : j + 1 - (D + 2) = (j - (D + 2)) + 1 := by omega
              simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte, h7]
              have hc := hfy_ch (j - (D + 2)) (by omega)
              exact ⟨hc.1, hc.2.2.1⟩
    -- Build both `2D + 9`-step V-chains:
    -- Pattern `(1, 2)`: `w = t1x`, `w' = t2y` (`x-t1x-t1x-x-core-y-t1y-t2y-t1y-y`)
    -- Pattern `(2, 1)`: `w = t2x`, `w' = t1y` (`x-t1x-t2x-t1x-x-core-y-t1y-t1y-y`)
    let chain12N : ℕ → Δ := fun j =>
      if j = 0 then x else if j = 1 then t1x else if j = 2 then t1x
      else if j ≤ 2 * D + 5 then coreNode (j - 3)
      else if j = 2 * D + 6 then t1y else if j = 2 * D + 7 then t2y
      else if j = 2 * D + 8 then t1y else y
    let chain12M : ℕ → Δ := fun j =>
      if j = 0 then mx1 else if j = 1 then mx1 else if j = 2 then mx1
      else if j < 2 * D + 5 then coreMid (j - 3)
      else if j = 2 * D + 5 then my1 else if j = 2 * D + 6 then my2
      else if j = 2 * D + 7 then my2 else my1
    let chain21N : ℕ → Δ := fun j =>
      if j = 0 then x else if j = 1 then t1x else if j = 2 then t2x else if j = 3 then t1x
      else if j ≤ 2 * D + 6 then coreNode (j - 4)
      else if j = 2 * D + 7 then t1y else if j = 2 * D + 8 then t1y else y
    let chain21M : ℕ → Δ := fun j =>
      if j = 0 then mx1 else if j = 1 then mx2 else if j = 2 then mx2 else if j = 3 then mx1
      else if j < 2 * D + 6 then coreMid (j - 4)
      else if j = 2 * D + 6 then my1 else if j = 2 * D + 7 then my1 else my1
    have hCh12 : chain12N 0 = x ∧ chain12N 2 = t1x ∧ chain12N (2 * D + 7) = t2y ∧
        chain12N (alciChainLen D) = y ∧
        ∀ j < alciChainLen D, I.interp (rolePred alciS) [chain12N j, chain12M j] ∧
          I.interp (rolePred alciS) [chain12N (j + 1), chain12M j] := by
      refine ⟨rfl, rfl, ?_, ?_, fun j hj => ?_⟩
      · dsimp only [chain12N]
        have h1 : 2 * D + 7 ≠ 0 := by omega
        have h2 : 2 * D + 7 ≠ 1 := by omega
        have h3 : 2 * D + 7 ≠ 2 := by omega
        have h4 : ¬ (2 * D + 7 ≤ 2 * D + 5) := by omega
        have h5 : 2 * D + 7 ≠ 2 * D + 6 := by omega
        simp only [h1, h2, h3, h4, h5, ↓reduceIte]
      · dsimp only [chain12N, alciChainLen]
        have h1 : 2 * D + 9 ≠ 0 := by omega
        have h2 : 2 * D + 9 ≠ 1 := by omega
        have h3 : 2 * D + 9 ≠ 2 := by omega
        have h4 : ¬ (2 * D + 9 ≤ 2 * D + 5) := by omega
        have h5 : 2 * D + 9 ≠ 2 * D + 6 := by omega
        have h6 : 2 * D + 9 ≠ 2 * D + 7 := by omega
        have h7 : 2 * D + 9 ≠ 2 * D + 8 := by omega
        simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]
      · dsimp only [alciChainLen] at hj
        dsimp only [chain12N, chain12M]
        by_cases hj0 : j = 0
        · subst hj0; simp [hx_mx1, ht1x_mx1]
        · by_cases hj1 : j = 1
          · subst hj1; simp [ht1x_mx1]
          · by_cases hj2 : j = 2
            · subst hj2
              have hle : 3 ≤ 2 * D + 5 := by omega
              simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
                show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
                show (3 : ℕ) ≠ 2 by decide, hle, ↓reduceIte, Nat.sub_self, hCore.1]
              exact ⟨ht1x_mx1, hx_mx1⟩
            · by_cases hjC : j < 2 * D + 5
              · have hn0' : j + 1 ≠ 0 := by omega
                have hn1' : j + 1 ≠ 1 := by omega
                have hn2' : j + 1 ≠ 2 := by omega
                have hle : j ≤ 2 * D + 5 := le_of_lt hjC
                have hle' : j + 1 ≤ 2 * D + 5 := hjC
                have hsub : j + 1 - 3 = (j - 3) + 1 := by omega
                simp only [hj0, hj1, hj2, hn0', hn1', hn2', hle, hle', hjC, ↓reduceIte, hsub]
                exact hCore.2.2 (j - 3) (by omega)
              · by_cases hje5 : j = 2 * D + 5
                · subst hje5
                  have h1 : 2 * D + 5 ≠ 0 := by omega
                  have h2 : 2 * D + 5 ≠ 1 := by omega
                  have h3 : 2 * D + 5 ≠ 2 := by omega
                  have h4 : 2 * D + 5 + 1 ≠ 0 := by omega
                  have h5 : 2 * D + 5 + 1 ≠ 1 := by omega
                  have h6 : 2 * D + 5 + 1 ≠ 2 := by omega
                  have h7 : ¬ (2 * D + 5 + 1 ≤ 2 * D + 5) := by omega
                  have h8 : 2 * D + 5 + 1 = 2 * D + 6 := by omega
                  have h9 : 2 * D + 5 - 3 = 2 * D + 2 := by omega
                  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, le_refl, lt_irrefl, ↓reduceIte,
                    hCore.2.1]
                  exact ⟨hy_my1, ht1y_my1⟩
                · by_cases hje6 : j = 2 * D + 6
                  · subst hje6
                    have h1 : 2 * D + 6 ≠ 0 := by omega
                    have h2 : 2 * D + 6 ≠ 1 := by omega
                    have h3 : 2 * D + 6 ≠ 2 := by omega
                    have h4 : ¬ (2 * D + 6 ≤ 2 * D + 5) := by omega
                    have h5 : ¬ (2 * D + 6 < 2 * D + 5) := by omega
                    have h6 : 2 * D + 6 ≠ 2 * D + 5 := by omega
                    have h7 : 2 * D + 6 + 1 ≠ 0 := by omega
                    have h8 : 2 * D + 6 + 1 ≠ 1 := by omega
                    have h9 : 2 * D + 6 + 1 ≠ 2 := by omega
                    have h10 : ¬ (2 * D + 6 + 1 ≤ 2 * D + 5) := by omega
                    have h11 : 2 * D + 6 + 1 ≠ 2 * D + 6 := by omega
                    have h12 : 2 * D + 6 + 1 = 2 * D + 7 := by omega
                    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, ↓reduceIte]
                    exact ⟨ht1y_my2, ht2y_my2⟩
                  · by_cases hje7 : j = 2 * D + 7
                    · subst hje7
                      have h1 : 2 * D + 7 ≠ 0 := by omega
                      have h2 : 2 * D + 7 ≠ 1 := by omega
                      have h3 : 2 * D + 7 ≠ 2 := by omega
                      have h4 : ¬ (2 * D + 7 ≤ 2 * D + 5) := by omega
                      have h5 : ¬ (2 * D + 7 < 2 * D + 5) := by omega
                      have h6 : 2 * D + 7 ≠ 2 * D + 5 := by omega
                      have h7 : 2 * D + 7 ≠ 2 * D + 6 := by omega
                      have h8 : 2 * D + 7 + 1 ≠ 0 := by omega
                      have h9 : 2 * D + 7 + 1 ≠ 1 := by omega
                      have h10 : 2 * D + 7 + 1 ≠ 2 := by omega
                      have h11 : ¬ (2 * D + 7 + 1 ≤ 2 * D + 5) := by omega
                      have h12 : 2 * D + 7 + 1 ≠ 2 * D + 6 := by omega
                      have h13 : 2 * D + 7 + 1 ≠ 2 * D + 7 := by omega
                      have h14 : 2 * D + 7 + 1 = 2 * D + 8 := by omega
                      simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
                        ↓reduceIte]
                      exact ⟨ht2y_my2, ht1y_my2⟩
                    · have hje8 : j = 2 * D + 8 := by omega
                      subst hje8
                      have h1 : 2 * D + 8 ≠ 0 := by omega
                      have h2 : 2 * D + 8 ≠ 1 := by omega
                      have h3 : 2 * D + 8 ≠ 2 := by omega
                      have h4 : ¬ (2 * D + 8 ≤ 2 * D + 5) := by omega
                      have h5 : ¬ (2 * D + 8 < 2 * D + 5) := by omega
                      have h6 : 2 * D + 8 ≠ 2 * D + 5 := by omega
                      have h7 : 2 * D + 8 ≠ 2 * D + 6 := by omega
                      have h8 : 2 * D + 8 ≠ 2 * D + 7 := by omega
                      have h9 : 2 * D + 8 + 1 ≠ 0 := by omega
                      have h10 : 2 * D + 8 + 1 ≠ 1 := by omega
                      have h11 : 2 * D + 8 + 1 ≠ 2 := by omega
                      have h12 : ¬ (2 * D + 8 + 1 ≤ 2 * D + 5) := by omega
                      have h13 : 2 * D + 8 + 1 ≠ 2 * D + 6 := by omega
                      have h14 : 2 * D + 8 + 1 ≠ 2 * D + 7 := by omega
                      have h15 : 2 * D + 8 + 1 ≠ 2 * D + 8 := by omega
                      simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
                        ↓reduceIte]
                      exact ⟨ht1y_my1, hy_my1⟩
    have hCh21 : chain21N 0 = x ∧ chain21N 2 = t2x ∧ chain21N (2 * D + 7) = t1y ∧
        chain21N (alciChainLen D) = y ∧
        ∀ j < alciChainLen D, I.interp (rolePred alciS) [chain21N j, chain21M j] ∧
          I.interp (rolePred alciS) [chain21N (j + 1), chain21M j] := by
      refine ⟨rfl, rfl, ?_, ?_, fun j hj => ?_⟩
      · dsimp only [chain21N]
        have h1 : 2 * D + 7 ≠ 0 := by omega
        have h2 : 2 * D + 7 ≠ 1 := by omega
        have h3 : 2 * D + 7 ≠ 2 := by omega
        have h4 : 2 * D + 7 ≠ 3 := by omega
        have h5 : ¬ (2 * D + 7 ≤ 2 * D + 6) := by omega
        simp only [h1, h2, h3, h4, h5, ↓reduceIte]
      · dsimp only [chain21N, alciChainLen]
        have h1 : 2 * D + 9 ≠ 0 := by omega
        have h2 : 2 * D + 9 ≠ 1 := by omega
        have h3 : 2 * D + 9 ≠ 2 := by omega
        have h4 : 2 * D + 9 ≠ 3 := by omega
        have h5 : ¬ (2 * D + 9 ≤ 2 * D + 6) := by omega
        have h6 : 2 * D + 9 ≠ 2 * D + 7 := by omega
        have h7 : 2 * D + 9 ≠ 2 * D + 8 := by omega
        simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]
      · dsimp only [alciChainLen] at hj
        dsimp only [chain21N, chain21M]
        by_cases hj0 : j = 0
        · subst hj0; simp [hx_mx1, ht1x_mx1]
        · by_cases hj1 : j = 1
          · subst hj1; simp [ht1x_mx2, ht2x_mx2]
          · by_cases hj2 : j = 2
            · subst hj2; simp [ht2x_mx2, ht1x_mx2]
            · by_cases hj3 : j = 3
              · subst hj3
                have hle : 4 ≤ 2 * D + 6 := by omega
                simp only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
                  show (3 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 0 by decide,
                  show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide,
                  show (4 : ℕ) ≠ 3 by decide, hle, ↓reduceIte, Nat.sub_self, hCore.1]
                exact ⟨ht1x_mx1, hx_mx1⟩
              · by_cases hjC : j < 2 * D + 6
                · have hn0' : j + 1 ≠ 0 := by omega
                  have hn1' : j + 1 ≠ 1 := by omega
                  have hn2' : j + 1 ≠ 2 := by omega
                  have hn3' : j + 1 ≠ 3 := by omega
                  have hle : j ≤ 2 * D + 6 := le_of_lt hjC
                  have hle' : j + 1 ≤ 2 * D + 6 := hjC
                  have hsub : j + 1 - 4 = (j - 4) + 1 := by omega
                  simp only [hj0, hj1, hj2, hj3, hn0', hn1', hn2', hn3', hle, hle', hjC,
                    ↓reduceIte, hsub]
                  exact hCore.2.2 (j - 4) (by omega)
                · by_cases hje6 : j = 2 * D + 6
                  · subst hje6
                    have h1 : 2 * D + 6 ≠ 0 := by omega
                    have h2 : 2 * D + 6 ≠ 1 := by omega
                    have h3 : 2 * D + 6 ≠ 2 := by omega
                    have h4 : 2 * D + 6 ≠ 3 := by omega
                    have h5 : 2 * D + 6 + 1 ≠ 0 := by omega
                    have h6 : 2 * D + 6 + 1 ≠ 1 := by omega
                    have h7 : 2 * D + 6 + 1 ≠ 2 := by omega
                    have h8 : 2 * D + 6 + 1 ≠ 3 := by omega
                    have h9 : ¬ (2 * D + 6 + 1 ≤ 2 * D + 6) := by omega
                    have h10 : 2 * D + 6 + 1 = 2 * D + 7 := by omega
                    have h11 : 2 * D + 6 - 4 = 2 * D + 2 := by omega
                    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, le_refl, lt_irrefl,
                      ↓reduceIte, hCore.2.1]
                    exact ⟨hy_my1, ht1y_my1⟩
                  · by_cases hje7 : j = 2 * D + 7
                    · subst hje7
                      have h1 : 2 * D + 7 ≠ 0 := by omega
                      have h2 : 2 * D + 7 ≠ 1 := by omega
                      have h3 : 2 * D + 7 ≠ 2 := by omega
                      have h4 : 2 * D + 7 ≠ 3 := by omega
                      have h5 : ¬ (2 * D + 7 ≤ 2 * D + 6) := by omega
                      have h6 : ¬ (2 * D + 7 < 2 * D + 6) := by omega
                      have h7 : 2 * D + 7 ≠ 2 * D + 6 := by omega
                      have h8 : 2 * D + 7 + 1 ≠ 0 := by omega
                      have h9 : 2 * D + 7 + 1 ≠ 1 := by omega
                      have h10 : 2 * D + 7 + 1 ≠ 2 := by omega
                      have h11 : 2 * D + 7 + 1 ≠ 3 := by omega
                      have h12 : ¬ (2 * D + 7 + 1 ≤ 2 * D + 6) := by omega
                      have h13 : 2 * D + 7 + 1 ≠ 2 * D + 7 := by omega
                      have h14 : 2 * D + 7 + 1 = 2 * D + 8 := by omega
                      simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
                        ↓reduceIte]
                      exact ⟨ht1y_my1, ht1y_my1⟩
                    · have hje8 : j = 2 * D + 8 := by omega
                      subst hje8
                      have h1 : 2 * D + 8 ≠ 0 := by omega
                      have h2 : 2 * D + 8 ≠ 1 := by omega
                      have h3 : 2 * D + 8 ≠ 2 := by omega
                      have h4 : 2 * D + 8 ≠ 3 := by omega
                      have h5 : ¬ (2 * D + 8 ≤ 2 * D + 6) := by omega
                      have h6 : ¬ (2 * D + 8 < 2 * D + 6) := by omega
                      have h7 : 2 * D + 8 ≠ 2 * D + 6 := by omega
                      have h8 : 2 * D + 8 ≠ 2 * D + 7 := by omega
                      have h9 : 2 * D + 8 + 1 ≠ 0 := by omega
                      have h10 : 2 * D + 8 + 1 ≠ 1 := by omega
                      have h11 : 2 * D + 8 + 1 ≠ 2 := by omega
                      have h12 : 2 * D + 8 + 1 ≠ 3 := by omega
                      have h13 : ¬ (2 * D + 8 + 1 ≤ 2 * D + 6) := by omega
                      have h14 : 2 * D + 8 + 1 ≠ 2 * D + 7 := by omega
                      have h15 : 2 * D + 8 + 1 ≠ 2 * D + 8 := by omega
                      simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
                        ↓reduceIte]
                      exact ⟨ht1y_my1, hy_my1⟩
    -- Marker properties for Copy A (`2 * d`) and Copy B (`2 * d + 1`)
    have hMarks : ∀ d < D,
        (I.interp (conceptPred (alciPA d))
            [(if p.getD d false then chain12N else chain21N) 2] ∧
         I.interp (conceptPred (alciQA d))
            [(if p.getD d false then chain12N else chain21N) (2 * D + 7)]) ∧
        (I.interp (conceptPred (alciPB d))
            [(if p.getD d false then chain21N else chain12N) 2] ∧
         I.interp (conceptPred (alciQB d))
            [(if p.getD d false then chain21N else chain12N) (2 * D + 7)]) := by
      intro d hd
      cases hpd : p.getD d false with
      | true =>
        have hax := (haddrx d hd).mpr hpd
        have hay := (haddry d hd).mpr hpd
        simp only [↓reduceIte, hCh12.2.1, hCh12.2.2.1, hCh21.2.1, hCh21.2.2.1]
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · have hmem : (.and (.atom (dLevel D)) (.atom (dAddrBit d)),
              alciVAll alciTailMid1 alciTail1 (.atom (alciPA d))) ∈
              alciExtraGCIs w.length B (tapeBitsOf kT) := by
            simp only [alciExtraGCIs, List.mem_append]; right
            simp only [List.mem_flatMap, List.mem_range]; exact ⟨d, hd, by simp [D]⟩
          exact (alciVAll_eval_iff I hInv _ _ _ _).mp (hExt _ hmem x ⟨hlvx, hax⟩) t1x hx_t1
        · have hmem : (.and (.atom (dLevel D)) (.atom (dAddrBit d)),
              alciVAll alciTailMid1 alciTail1
                (alciVAll alciTailMid2 alciTail2 (.atom (alciQA d)))) ∈
              alciExtraGCIs w.length B (tapeBitsOf kT) := by
            simp only [alciExtraGCIs, List.mem_append]; right
            simp only [List.mem_flatMap, List.mem_range]; exact ⟨d, hd, by simp [D]⟩
          exact (alciVAll_eval_iff I hInv _ _ _ _).mp
            ((alciVAll_eval_iff I hInv _ _ _ _).mp (hExt _ hmem y ⟨hlvy, hay⟩) t1y hy_t1)
            t2y ht1_t2y
        · have hmem : (.and (.atom (dLevel D)) (.atom (dAddrBit d)),
              alciVAll alciTailMid1 alciTail1
                (alciVAll alciTailMid2 alciTail2 (.atom (alciPB d)))) ∈
              alciExtraGCIs w.length B (tapeBitsOf kT) := by
            simp only [alciExtraGCIs, List.mem_append]; right
            simp only [List.mem_flatMap, List.mem_range]; exact ⟨d, hd, by simp [D]⟩
          exact (alciVAll_eval_iff I hInv _ _ _ _).mp
            ((alciVAll_eval_iff I hInv _ _ _ _).mp (hExt _ hmem x ⟨hlvx, hax⟩) t1x hx_t1)
            t2x ht1_t2x
        · have hmem : (.and (.atom (dLevel D)) (.atom (dAddrBit d)),
              alciVAll alciTailMid1 alciTail1 (.atom (alciQB d))) ∈
              alciExtraGCIs w.length B (tapeBitsOf kT) := by
            simp only [alciExtraGCIs, List.mem_append]; right
            simp only [List.mem_flatMap, List.mem_range]; exact ⟨d, hd, by simp [D]⟩
          exact (alciVAll_eval_iff I hInv _ _ _ _).mp (hExt _ hmem y ⟨hlvy, hay⟩) t1y hy_t1
      | false =>
        have hnax : ¬ I.interp (conceptPred (dAddrBit d)) [x] := by
          intro h; have := (haddrx d hd).mp h; rw [hpd] at this; cases this
        have hnay : ¬ I.interp (conceptPred (dAddrBit d)) [y] := by
          intro h; have := (haddry d hd).mp h; rw [hpd] at this; cases this
        simp only [Bool.false_eq_true, ↓reduceIte, hCh12.2.1, hCh12.2.2.1, hCh21.2.1, hCh21.2.2.1]
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · have hmem : (.and (.atom (dLevel D)) (.neg (.atom (dAddrBit d))),
              alciVAll alciTailMid1 alciTail1
                (alciVAll alciTailMid2 alciTail2 (.atom (alciPA d)))) ∈
              alciExtraGCIs w.length B (tapeBitsOf kT) := by
            simp only [alciExtraGCIs, List.mem_append]; right
            simp only [List.mem_flatMap, List.mem_range]; exact ⟨d, hd, by simp [D]⟩
          exact (alciVAll_eval_iff I hInv _ _ _ _).mp
            ((alciVAll_eval_iff I hInv _ _ _ _).mp (hExt _ hmem x ⟨hlvx, hnax⟩) t1x hx_t1)
            t2x ht1_t2x
        · have hmem : (.and (.atom (dLevel D)) (.neg (.atom (dAddrBit d))),
              alciVAll alciTailMid1 alciTail1 (.atom (alciQA d))) ∈
              alciExtraGCIs w.length B (tapeBitsOf kT) := by
            simp only [alciExtraGCIs, List.mem_append]; right
            simp only [List.mem_flatMap, List.mem_range]; exact ⟨d, hd, by simp [D]⟩
          exact (alciVAll_eval_iff I hInv _ _ _ _).mp (hExt _ hmem y ⟨hlvy, hnay⟩) t1y hy_t1
        · have hmem : (.and (.atom (dLevel D)) (.neg (.atom (dAddrBit d))),
              alciVAll alciTailMid1 alciTail1 (.atom (alciPB d))) ∈
              alciExtraGCIs w.length B (tapeBitsOf kT) := by
            simp only [alciExtraGCIs, List.mem_append]; right
            simp only [List.mem_flatMap, List.mem_range]; exact ⟨d, hd, by simp [D]⟩
          exact (alciVAll_eval_iff I hInv _ _ _ _).mp (hExt _ hmem x ⟨hlvx, hnax⟩) t1x hx_t1
        · have hmem : (.and (.atom (dLevel D)) (.neg (.atom (dAddrBit d))),
              alciVAll alciTailMid1 alciTail1
                (alciVAll alciTailMid2 alciTail2 (.atom (alciQB d)))) ∈
              alciExtraGCIs w.length B (tapeBitsOf kT) := by
            simp only [alciExtraGCIs, List.mem_append]; right
            simp only [List.mem_flatMap, List.mem_range]; exact ⟨d, hd, by simp [D]⟩
          exact (alciVAll_eval_iff I hInv _ _ _ _).mp
            ((alciVAll_eval_iff I hInv _ _ _ _).mp (hExt _ hmem y ⟨hlvy, hnay⟩) t1y hy_t1)
            t2y ht1_t2y
    -- Assemble homomorphism for `alciMismatchCQ D flip`
    have hBuild : ∀ flip : Bool,
        (if flip then I.interp (conceptPred alciNotExpBit) [x] ∧ I.interp (conceptPred dCurBit) [y]
         else I.interp (conceptPred dExpBit) [x] ∧ I.interp (conceptPred alciNotCurBit) [y]) →
        (alciMismatchCQ D flip).evalOW I (fun _ => 0) := by
      intro flip hval
      let L := alciChainLen D
      let tot := 5 + 4 * D + (2 * D) * (2 * L)
      let σ : ℕ → Δ := fun var =>
        if var ≥ tot then I.const 0
        else if var = 0 then u
        else if var = 1 then m1
        else if var = 2 then br
        else if var = 3 then m2
        else if var = 4 then v
        else if var < 5 + 2 * D then
          let rel := var - 5
          if rel % 2 = 0 then fmx (rel / 2) else fx (rel / 2 + 1)
        else if var < 5 + 4 * D then
          let rel := var - (5 + 2 * D)
          if rel % 2 = 0 then fmy (rel / 2) else fy (rel / 2 + 1)
        else
          let off := var - (5 + 4 * D)
          let idx := off / (2 * L)
          let rem := off % (2 * L)
          let d := idx / 2
          let use12 : Bool := if idx % 2 = 0 then p.getD d false else !(p.getD d false)
          if rem % 2 = 0 then
            (if use12 then chain12N else chain21N) (rem / 2)
          else
            (if use12 then chain12M else chain21M) (rem / 2)
      have hLpos : 0 < 2 * L := by dsimp only [L, alciChainLen]; omega
      have hσ0 : σ 0 = u := by simp [σ, show ¬ (0 ≥ tot) by omega]
      have hσ1 : σ 1 = m1 := by simp [σ, show ¬ (1 ≥ tot) by omega]
      have hσ2 : σ 2 = br := by simp [σ, show ¬ (2 ≥ tot) by omega]
      have hσ3 : σ 3 = m2 := by simp [σ, show ¬ (3 ≥ tot) by omega]
      have hσ4 : σ 4 = v := by simp [σ, show ¬ (4 ≥ tot) by omega]
      have hσX : ∀ j ≤ D, σ (alciVarX j) = fx j := by
        intro j hj
        by_cases hj0 : j = 0
        · subst hj0; simpa [alciVarX, hfx0] using hσ0
        · have hv : alciVarX j = 4 + 2 * j := by simp [alciVarX, hj0]
          rw [hv]; dsimp only [σ]
          have h1 : ¬ (4 + 2 * j ≥ tot) := by dsimp only [tot]; omega
          have h2 : 4 + 2 * j ≠ 0 := by omega
          have h3 : 4 + 2 * j ≠ 1 := by omega
          have h4 : 4 + 2 * j ≠ 2 := by omega
          have h5 : 4 + 2 * j ≠ 3 := by omega
          have h6 : 4 + 2 * j ≠ 4 := by omega
          have h7 : 4 + 2 * j < 5 + 2 * D := by omega
          have h8 : (4 + 2 * j - 5) % 2 = 1 := by omega
          have h9 : (4 + 2 * j - 5) / 2 + 1 = j := by omega
          simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
      have hσMX : ∀ j < D, σ (alciMidX j) = fmx j := by
        intro j hj; dsimp only [alciMidX, σ]
        have h1 : ¬ (5 + 2 * j ≥ tot) := by dsimp only [tot]; omega
        have h2 : 5 + 2 * j ≠ 0 := by omega
        have h3 : 5 + 2 * j ≠ 1 := by omega
        have h4 : 5 + 2 * j ≠ 2 := by omega
        have h5 : 5 + 2 * j ≠ 3 := by omega
        have h6 : 5 + 2 * j ≠ 4 := by omega
        have h7 : 5 + 2 * j < 5 + 2 * D := by omega
        have h8 : (5 + 2 * j - 5) % 2 = 0 := by omega
        have h9 : (5 + 2 * j - 5) / 2 = j := by omega
        simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, ↓reduceIte]
      have hσY : ∀ j ≤ D, σ (alciVarY D j) = fy j := by
        intro j hj
        by_cases hj0 : j = 0
        · subst hj0; simpa [alciVarY, hfy0] using hσ4
        · have hv : alciVarY D j = 4 + 2 * D + 2 * j := by simp [alciVarY, hj0]
          rw [hv]; dsimp only [σ]
          have h1 : ¬ (4 + 2 * D + 2 * j ≥ tot) := by dsimp only [tot]; omega
          have h2 : 4 + 2 * D + 2 * j ≠ 0 := by omega
          have h3 : 4 + 2 * D + 2 * j ≠ 1 := by omega
          have h4 : 4 + 2 * D + 2 * j ≠ 2 := by omega
          have h5 : 4 + 2 * D + 2 * j ≠ 3 := by omega
          have h6 : 4 + 2 * D + 2 * j ≠ 4 := by omega
          have h7 : ¬ (4 + 2 * D + 2 * j < 5 + 2 * D) := by omega
          have h8 : 4 + 2 * D + 2 * j < 5 + 4 * D := by omega
          have h9 : (4 + 2 * D + 2 * j - (5 + 2 * D)) % 2 = 1 := by omega
          have h10 : (4 + 2 * D + 2 * j - (5 + 2 * D)) / 2 + 1 = j := by omega
          simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, show (1 : ℕ) ≠ 0 by decide,
            ↓reduceIte]
      have hσMY : ∀ j < D, σ (alciMidY D j) = fmy j := by
        intro j hj; dsimp only [alciMidY, σ]
        have h1 : ¬ (5 + 2 * D + 2 * j ≥ tot) := by dsimp only [tot]; omega
        have h2 : 5 + 2 * D + 2 * j ≠ 0 := by omega
        have h3 : 5 + 2 * D + 2 * j ≠ 1 := by omega
        have h4 : 5 + 2 * D + 2 * j ≠ 2 := by omega
        have h5 : 5 + 2 * D + 2 * j ≠ 3 := by omega
        have h6 : 5 + 2 * D + 2 * j ≠ 4 := by omega
        have h7 : ¬ (5 + 2 * D + 2 * j < 5 + 2 * D) := by omega
        have h8 : 5 + 2 * D + 2 * j < 5 + 4 * D := by omega
        have h9 : (5 + 2 * D + 2 * j - (5 + 2 * D)) % 2 = 0 := by omega
        have h10 : (5 + 2 * D + 2 * j - (5 + 2 * D)) / 2 = j := by omega
        simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ↓reduceIte]
      have hσCN : ∀ idx < 2 * D, ∀ j ≤ L,
          σ (alciChainNode D idx j) =
            (if (if idx % 2 = 0 then p.getD (idx / 2) false else !(p.getD (idx / 2) false))
             then chain12N else chain21N) j := by
        intro idx hidx j hj
        by_cases hj0 : j = 0
        · subst hj0
          simp only [alciChainNode, ↓reduceIte, hσX D le_rfl, hfxD]
          cases (if idx % 2 = 0 then p.getD (idx / 2) false else !(p.getD (idx / 2) false))
          · exact hCh21.1.symm
          · exact hCh12.1.symm
        · by_cases hjL : j = L
          · subst hjL
            simp only [alciChainNode, L, hj0, ↓reduceIte, hσY D le_rfl, hfyD]
            cases (if idx % 2 = 0 then p.getD (idx / 2) false else !(p.getD (idx / 2) false))
            · exact hCh21.2.2.2.1.symm
            · exact hCh12.2.2.2.1.symm
          · have hv : alciChainNode D idx j = 5 + 4 * D + (idx * (2 * L) + 2 * j) := by
              simp only [alciChainNode, alciChainBlk, hj0, hjL, ↓reduceIte, L]; omega
            rw [hv]; dsimp only [σ]
            have hrem : 2 * j < 2 * L := by omega
            have hblk : idx * (2 * L) + 2 * j < (2 * D) * (2 * L) := by
              have : (idx + 1) * (2 * L) ≤ (2 * D) * (2 * L) := Nat.mul_le_mul_right _ hidx
              nlinarith
            have h1 : ¬ (5 + 4 * D + (idx * (2 * L) + 2 * j) ≥ tot) := by dsimp only [tot]; omega
            have h2 : 5 + 4 * D + (idx * (2 * L) + 2 * j) ≠ 0 := by omega
            have h3 : 5 + 4 * D + (idx * (2 * L) + 2 * j) ≠ 1 := by omega
            have h4 : 5 + 4 * D + (idx * (2 * L) + 2 * j) ≠ 2 := by omega
            have h5 : 5 + 4 * D + (idx * (2 * L) + 2 * j) ≠ 3 := by omega
            have h6 : 5 + 4 * D + (idx * (2 * L) + 2 * j) ≠ 4 := by omega
            have h7 : ¬ (5 + 4 * D + (idx * (2 * L) + 2 * j) < 5 + 2 * D) := by omega
            have h8 : ¬ (5 + 4 * D + (idx * (2 * L) + 2 * j) < 5 + 4 * D) := by omega
            have hdiv : (idx * (2 * L) + 2 * j) / (2 * L) = idx := by
              rw [Nat.mul_comm, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hrem, Nat.add_zero]
            have hmod : (idx * (2 * L) + 2 * j) % (2 * L) = 2 * j := by
              rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
            simp only [h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte, Nat.add_sub_cancel_left,
              hdiv, hmod, show (2 * j) % 2 = 0 by omega, show (2 * j) / 2 = j by omega]
      have hσCM : ∀ idx < 2 * D, ∀ j < L,
          σ (alciChainMid D idx j) =
            (if (if idx % 2 = 0 then p.getD (idx / 2) false else !(p.getD (idx / 2) false))
             then chain12M else chain21M) j := by
        intro idx hidx j hj
        have hv : alciChainMid D idx j = 5 + 4 * D + (idx * (2 * L) + (2 * j + 1)) := by
          simp only [alciChainMid, alciChainBlk, L]; omega
        rw [hv]; dsimp only [σ]
        have hrem : 2 * j + 1 < 2 * L := by omega
        have hblk : idx * (2 * L) + (2 * j + 1) < (2 * D) * (2 * L) := by
          have : (idx + 1) * (2 * L) ≤ (2 * D) * (2 * L) := Nat.mul_le_mul_right _ hidx
          nlinarith
        have h1 : ¬ (5 + 4 * D + (idx * (2 * L) + (2 * j + 1)) ≥ tot) := by dsimp only [tot]; omega
        have h2 : 5 + 4 * D + (idx * (2 * L) + (2 * j + 1)) ≠ 0 := by omega
        have h3 : 5 + 4 * D + (idx * (2 * L) + (2 * j + 1)) ≠ 1 := by omega
        have h4 : 5 + 4 * D + (idx * (2 * L) + (2 * j + 1)) ≠ 2 := by omega
        have h5 : 5 + 4 * D + (idx * (2 * L) + (2 * j + 1)) ≠ 3 := by omega
        have h6 : 5 + 4 * D + (idx * (2 * L) + (2 * j + 1)) ≠ 4 := by omega
        have h7 : ¬ (5 + 4 * D + (idx * (2 * L) + (2 * j + 1)) < 5 + 2 * D) := by omega
        have h8 : ¬ (5 + 4 * D + (idx * (2 * L) + (2 * j + 1)) < 5 + 4 * D) := by omega
        have hdiv : (idx * (2 * L) + (2 * j + 1)) / (2 * L) = idx := by
          rw [Nat.mul_comm, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hrem, Nat.add_zero]
        have hmod : (idx * (2 * L) + (2 * j + 1)) % (2 * L) = 2 * j + 1 := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
        simp only [h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte, Nat.add_sub_cancel_left,
          hdiv, hmod, show (2 * j + 1) % 2 = 1 by omega, show (1 : ℕ) ≠ 0 by decide,
          show (2 * j + 1) / 2 = j by omega]
      refine ⟨σ, fun var hnot => ?_, fun a ha => ?_⟩
      · have hge : var ≥ tot := by
          simp only [alciMismatchCQ, List.mem_range, not_lt] at hnot; exact hnot
        simp [σ, hge]
      · simp only [alciMismatchCQ, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_flatMap, List.mem_range] at ha
        rcases ha with ((((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
          ⟨j, hj, rfl | rfl | rfl | rfl⟩) | ⟨j, hj, rfl | rfl | rfl | rfl⟩) | hvalA) |
          ⟨d, hd, hcopyA | hcopyB⟩
        · simpa [CQAtom.evalOW_eq1, CQAtom.evalOW_eq2, CQAtom.evalOW_eq3, CQAtom.evalOW_eq4,
            Term.evalOW_eq1, Term.evalOW_eq2, hσ0] using hu_cfg
        · simpa [CQAtom.evalOW_eq1, CQAtom.evalOW_eq2, CQAtom.evalOW_eq3, CQAtom.evalOW_eq4,
            Term.evalOW_eq1, Term.evalOW_eq2, hσ0, hσ1] using hu_m1
        · simpa [CQAtom.evalOW_eq1, CQAtom.evalOW_eq2, CQAtom.evalOW_eq3, CQAtom.evalOW_eq4,
            Term.evalOW_eq1, Term.evalOW_eq2, hσ1] using hm1_c
        · simpa [CQAtom.evalOW_eq1, CQAtom.evalOW_eq2, CQAtom.evalOW_eq3, CQAtom.evalOW_eq4,
            Term.evalOW_eq1, Term.evalOW_eq2, hσ2, hσ1] using hbr_m1
        · simpa [CQAtom.evalOW_eq1, CQAtom.evalOW_eq2, CQAtom.evalOW_eq3, CQAtom.evalOW_eq4,
            Term.evalOW_eq1, Term.evalOW_eq2, hσ2] using hbr_c
        · simpa [CQAtom.evalOW_eq1, CQAtom.evalOW_eq2, CQAtom.evalOW_eq3, CQAtom.evalOW_eq4,
            Term.evalOW_eq1, Term.evalOW_eq2, hσ2, hσ3] using hbr_m2
        · simpa [CQAtom.evalOW_eq1, CQAtom.evalOW_eq2, CQAtom.evalOW_eq3, CQAtom.evalOW_eq4,
            Term.evalOW_eq1, Term.evalOW_eq2, hσ3] using hm2_c
        · simpa [CQAtom.evalOW_eq1, CQAtom.evalOW_eq2, CQAtom.evalOW_eq3, CQAtom.evalOW_eq4,
            Term.evalOW_eq1, Term.evalOW_eq2, hσ4, hσ3] using hv_m2
        · simpa [CQAtom.evalOW_eq1, CQAtom.evalOW_eq2, CQAtom.evalOW_eq3, CQAtom.evalOW_eq4,
            Term.evalOW_eq1, Term.evalOW_eq2, hσ4] using hv_c
        · simp only [CQAtom.evalOW_eq4, Term.evalOW_eq1, hσX j (le_of_lt hj), hσMX j hj]
          exact (hfx_ch j (by omega)).1
        · simp only [CQAtom.evalOW_eq3, Term.evalOW_eq1, hσMX j hj]
          exact (hfx_ch j (by omega)).2.1
        · simp only [CQAtom.evalOW_eq4, Term.evalOW_eq1, hσX (j + 1) hj, hσMX j hj]
          exact (hfx_ch j (by omega)).2.2.1
        · simp only [CQAtom.evalOW_eq3, Term.evalOW_eq1, hσX (j + 1) hj]
          exact (hfx_ch j (by omega)).2.2.2
        · simp only [CQAtom.evalOW_eq4, Term.evalOW_eq1, hσY j (le_of_lt hj), hσMY j hj]
          exact (hfy_ch j (by omega)).1
        · simp only [CQAtom.evalOW_eq3, Term.evalOW_eq1, hσMY j hj]
          exact (hfy_ch j (by omega)).2.1
        · simp only [CQAtom.evalOW_eq4, Term.evalOW_eq1, hσY (j + 1) hj, hσMY j hj]
          exact (hfy_ch j (by omega)).2.2.1
        · simp only [CQAtom.evalOW_eq3, Term.evalOW_eq1, hσY (j + 1) hj]
          exact (hfy_ch j (by omega)).2.2.2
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
        · rcases hcopyA with (rfl | rfl) | ⟨j, hj, rfl | rfl⟩
          · simp only [CQAtom.evalOW_eq3, Term.evalOW_eq1, hσCN (2 * d) (by omega) 2
              (by dsimp [L, alciChainLen]; omega),
              show (2 * d) % 2 = 0 by omega, show (2 * d) / 2 = d by omega, ↓reduceIte]
            exact (hMarks d hd).1.1
          · simp only [CQAtom.evalOW_eq3, Term.evalOW_eq1, hσCN (2 * d) (by omega) (2 * D + 7)
              (by dsimp [L, alciChainLen]; omega),
              show (2 * d) % 2 = 0 by omega, show (2 * d) / 2 = d by omega, ↓reduceIte]
            exact (hMarks d hd).1.2
          · simp only [CQAtom.evalOW_eq4, Term.evalOW_eq1,
              hσCN (2 * d) (by omega) j (le_of_lt hj), hσCM (2 * d) (by omega) j hj,
              show (2 * d) % 2 = 0 by omega, ↓reduceIte]
            split_ifs
            · exact (hCh12.2.2.2.2 j hj).1
            · exact (hCh21.2.2.2.2 j hj).1
          · simp only [CQAtom.evalOW_eq4, Term.evalOW_eq1,
              hσCN (2 * d) (by omega) (j + 1) hj, hσCM (2 * d) (by omega) j hj,
              show (2 * d) % 2 = 0 by omega, ↓reduceIte]
            split_ifs
            · exact (hCh12.2.2.2.2 j hj).2
            · exact (hCh21.2.2.2.2 j hj).2
        · rcases hcopyB with (rfl | rfl) | ⟨j, hj, rfl | rfl⟩
          · simp only [CQAtom.evalOW_eq3, Term.evalOW_eq1, hσCN (2 * d + 1) (by omega) 2
              (by dsimp [L, alciChainLen]; omega),
              show (2 * d + 1) % 2 = 1 by omega, show (1 : ℕ) ≠ 0 by decide,
              show (2 * d + 1) / 2 = d by omega, ↓reduceIte]
            have hm := (hMarks d hd).2.1
            cases hpd : p.getD d false <;>
              (rw [hpd] at hm; simpa [Bool.not_true, Bool.not_false] using hm)
          · simp only [CQAtom.evalOW_eq3, Term.evalOW_eq1, hσCN (2 * d + 1) (by omega) (2 * D + 7)
              (by dsimp [L, alciChainLen]; omega),
              show (2 * d + 1) % 2 = 1 by omega, show (1 : ℕ) ≠ 0 by decide,
              show (2 * d + 1) / 2 = d by omega, ↓reduceIte]
            have hm := (hMarks d hd).2.2
            cases hpd : p.getD d false <;>
              (rw [hpd] at hm; simpa [Bool.not_true, Bool.not_false] using hm)
          · simp only [CQAtom.evalOW_eq4, Term.evalOW_eq1,
              hσCN (2 * d + 1) (by omega) j (le_of_lt hj), hσCM (2 * d + 1) (by omega) j hj,
              show (2 * d + 1) % 2 = 1 by omega, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
            split_ifs
            · exact (hCh12.2.2.2.2 j hj).1
            · exact (hCh21.2.2.2.2 j hj).1
          · simp only [CQAtom.evalOW_eq4, Term.evalOW_eq1,
              hσCN (2 * d + 1) (by omega) (j + 1) hj, hσCM (2 * d + 1) (by omega) j hj,
              show (2 * d + 1) % 2 = 1 by omega, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
            split_ifs
            · exact (hCh12.2.2.2.2 j hj).2
            · exact (hCh21.2.2.2.2 j hj).2
    constructor
    · intro hexp
      by_contra hncur
      have hnc : I.interp (conceptPred alciNotCurBit) [y] :=
        hExt (.and (.atom (dLevel D)) (.neg (.atom dCurBit)), .atom alciNotCurBit) (by
          simp only [alciExtraGCIs, List.mem_append]; left; left; simp [D]) y ⟨hlvy, hncur⟩
      exact hnobad ⟨alciMismatchCQ D false, by simp [alciBadUCQ], hBuild false ⟨hexp, hnc⟩⟩
    · intro hcur
      by_contra hnexp
      have hne : I.interp (conceptPred alciNotExpBit) [x] :=
        hExt (.and (.atom (dLevel D)) (.neg (.atom dExpBit)), .atom alciNotExpBit) (by
          simp only [alciExtraGCIs, List.mem_append]; left; left; simp [D]) x ⟨hlvx, hnexp⟩
      exact hnobad ⟨alciMismatchCQ D true, by simp [alciBadUCQ], hBuild true ⟨hne, hcur⟩⟩
  exact dlATM_sound_abstract atm eS w hB hS hSB hT I alciMod (alciCfgStep I) (alciTreeStep I)
    (alciModSpec I hInv) hATM u₀ hcopy hu0_cfg hu0_init hu0_in hnoRej

theorem alciAcceptAction_def (D : ℕ) :
    alciAcceptAction D = (
  ⟨[], .not (.ucq (alciBadUCQ D) []),
    [⟨[], .not (.atom ⟨atmGoalPred, []⟩), [⟨atmGoalPred, []⟩], []⟩]⟩
) := rfl

theorem alciBadUCQ_def (D : ℕ) :
    alciBadUCQ D = [alciMismatchCQ D false, alciMismatchCQ D true, dlRejectCQ] := rfl

theorem alciCfgBridge_def : alciCfgBridge = cId 36 0 := rfl

theorem alciCfgMid1_def : alciCfgMid1 = cId 35 0 := rfl

theorem alciCfgMid2_def : alciCfgMid2 = cId 37 0 := rfl

theorem alciChainBlk_def (D idx : ℕ) :
    alciChainBlk D idx = 5 + 4 * D + idx * (2 * alciChainLen D) := rfl

theorem alciChainLen_def (D : ℕ) : alciChainLen D = 2 * D + 9 := rfl

theorem alciChainMid_def (D idx j : ℕ) :
    alciChainMid D idx j = alciChainBlk D idx + 2 * j + 1 := rfl

theorem alciChainNode_def (D idx j : ℕ) :
    alciChainNode D idx j = (
  if j = 0 then alciVarX D
  else if j = alciChainLen D then alciVarY D D
  else alciChainBlk D idx + 2 * j
) := rfl

theorem alciExtraConcepts_def (D : ℕ) :
    alciExtraConcepts D = (
  [alciInitMid, alciCfgMid1, alciCfgBridge, alciCfgMid2, alciTailMid1, alciTail1,
   alciTailMid2, alciTail2, alciNotCurBit, alciNotExpBit] ++
  (List.range D).map alciTreeMid ++
  (List.range D).map alciPA ++ (List.range D).map alciQA ++
  (List.range D).map alciPB ++ (List.range D).map alciQB
) := rfl

theorem alciExtraGCIs_def (n B tapeBits : ℕ) :
    alciExtraGCIs n B tapeBits = (
  let D := B + tapeBits + 1
  [ (.atom cInitRoot, alciVEx alciInitMid dCfg (.atom dInitNode)),
    (.atom (dLevel D), alciVEx alciTailMid1 alciTail1 (alciVEx alciTailMid2 alciTail2 .top)),
    (.and (.atom (dLevel D)) (.neg (.atom dCurBit)), .atom alciNotCurBit),
    (.and (.atom (dLevel D)) (.neg (.atom dExpBit)), .atom alciNotExpBit) ] ++
  ((List.range (n + 2)).flatMap fun m =>
    (List.range 3).map fun s =>
      (.and (.atom cInitRoot) (.atom (cInSym m s)),
        alciVAll alciInitMid dCfg (.atom (cInSym m s)))) ++
  ((List.range D).flatMap fun d =>
    [ (.and (.atom (dLevel D)) (.atom (dAddrBit d)),
        alciVAll alciTailMid1 alciTail1 (.atom (alciPA d))),
      (.and (.atom (dLevel D)) (.neg (.atom (dAddrBit d))),
        alciVAll alciTailMid1 alciTail1 (alciVAll alciTailMid2 alciTail2 (.atom (alciPA d)))),
      (.and (.atom (dLevel D)) (.atom (dAddrBit d)),
        alciVAll alciTailMid1 alciTail1 (alciVAll alciTailMid2 alciTail2 (.atom (alciQA d)))),
      (.and (.atom (dLevel D)) (.neg (.atom (dAddrBit d))),
        alciVAll alciTailMid1 alciTail1 (.atom (alciQA d))),
      (.and (.atom (dLevel D)) (.atom (dAddrBit d)),
        alciVAll alciTailMid1 alciTail1 (alciVAll alciTailMid2 alciTail2 (.atom (alciPB d)))),
      (.and (.atom (dLevel D)) (.neg (.atom (dAddrBit d))),
        alciVAll alciTailMid1 alciTail1 (.atom (alciPB d))),
      (.and (.atom (dLevel D)) (.atom (dAddrBit d)),
        alciVAll alciTailMid1 alciTail1 (.atom (alciQB d))),
      (.and (.atom (dLevel D)) (.neg (.atom (dAddrBit d))),
        alciVAll alciTailMid1 alciTail1 (alciVAll alciTailMid2 alciTail2 (.atom (alciQB d)))) ])
) := rfl

theorem alciInitMid_def : alciInitMid = cId 33 0 := rfl

theorem alciMidX_def (j : ℕ) : alciMidX j = 5 + 2 * j := rfl

theorem alciMidY_def (D j : ℕ) : alciMidY D j = 5 + 2 * D + 2 * j := rfl

theorem alciMismatchCQ_def (D : ℕ) (flip : Bool) :
    alciMismatchCQ D flip = (
  let L := alciChainLen D
  let totalVars := 5 + 4 * D + (2 * D) * (2 * L)
  let xLeaf := alciVarX D
  let yLeaf := alciVarY D D
  let bridgeAtoms : List CQAtom :=
    [ .concept dCfg (.var 0),
      .role alciS (.var 0) (.var 1), .concept alciCfgMid1 (.var 1), .role alciS (.var 2) (.var 1),
      .concept alciCfgBridge (.var 2),
      .role alciS (.var 2) (.var 3), .concept alciCfgMid2 (.var 3), .role alciS (.var 4) (.var 3),
      .concept dCfg (.var 4) ]
  let xAtoms : List CQAtom :=
    (List.range D).flatMap fun j =>
      [ .role alciS (.var (alciVarX j)) (.var (alciMidX j)),
        .concept (alciTreeMid j) (.var (alciMidX j)),
        .role alciS (.var (alciVarX (j + 1))) (.var (alciMidX j)),
        .concept (dLevel (j + 1)) (.var (alciVarX (j + 1))) ]
  let yAtoms : List CQAtom :=
    (List.range D).flatMap fun j =>
      [ .role alciS (.var (alciVarY D j)) (.var (alciMidY D j)),
        .concept (alciTreeMid j) (.var (alciMidY D j)),
        .role alciS (.var (alciVarY D (j + 1))) (.var (alciMidY D j)),
        .concept (dLevel (j + 1)) (.var (alciVarY D (j + 1))) ]
  let valAtoms : List CQAtom :=
    if flip then [ .concept alciNotExpBit (.var xLeaf), .concept dCurBit (.var yLeaf) ]
    else [ .concept dExpBit (.var xLeaf), .concept alciNotCurBit (.var yLeaf) ]
  let mkCopyAtoms (idx pC qC : ℕ) : List CQAtom :=
    [ .concept pC (.var (alciChainNode D idx 2)),
      .concept qC (.var (alciChainNode D idx (2 * D + 7))) ] ++
    ((List.range L).flatMap fun j =>
      [ .role alciS (.var (alciChainNode D idx j)) (.var (alciChainMid D idx j)),
        .role alciS (.var (alciChainNode D idx (j + 1))) (.var (alciChainMid D idx j)) ])
  let bitAtoms : List CQAtom :=
    (List.range D).flatMap fun d =>
      mkCopyAtoms (2 * d) (alciPA d) (alciQA d) ++
      mkCopyAtoms (2 * d + 1) (alciPB d) (alciQB d)
  ⟨List.range totalVars, bridgeAtoms ++ xAtoms ++ yAtoms ++ valAtoms ++ bitAtoms⟩
) := rfl

theorem alciNotCurBit_def : alciNotCurBit = cId 42 0 := rfl

theorem alciNotExpBit_def : alciNotExpBit = cId 43 0 := rfl

theorem alciPA_def (d : ℕ) : alciPA d = cId 44 d := rfl

theorem alciPB_def (d : ℕ) : alciPB d = cId 46 d := rfl

theorem alciQA_def (d : ℕ) : alciQA d = cId 45 d := rfl

theorem alciQB_def (d : ℕ) : alciQB d = cId 47 d := rfl

theorem alciRoles_def : alciRoles = [alciS, alciSInv] := rfl

theorem alciS_def : alciS = 0 := rfl

theorem alciSInv_def : alciSInv = invRole alciS := rfl

theorem alciTail1_def : alciTail1 = cId 39 0 := rfl

theorem alciTail2_def : alciTail2 = cId 41 0 := rfl

theorem alciTailMid1_def : alciTailMid1 = cId 38 0 := rfl

theorem alciTailMid2_def : alciTailMid2 = cId 40 0 := rfl

theorem alciTreeMid_def (d : ℕ) : alciTreeMid d = cId 34 d := rfl

theorem alciVAll_def (mid tgt : ℕ) (C : DLConcept) :
    alciVAll mid tgt C =
    .forallR alciS (.imp (.atom mid) (.forallR alciSInv (.imp (.atom tgt) C))) := rfl

theorem alciVEx_def (mid tgt : ℕ) (C : DLConcept) :
    alciVEx mid tgt C =
    .existsR alciS (.and (.atom mid) (.existsR alciSInv (.and (.atom tgt) C))) := rfl

theorem alciVarX_def (j : ℕ) :
    alciVarX j = (
 if j = 0 then 0 else 4 + 2 * j
) := rfl

theorem alciVarY_def (D j : ℕ) :
    alciVarY D j = (
 if j = 0 then 4 else 4 + 2 * D + 2 * j
) := rfl

theorem mkALCIATMDomain_def (tbl : ATMTable) (n B : ℕ) :
    mkALCIATMDomain tbl n B = (
  let T := mkALCIATMTBox tbl n B
  let D := B + tapeBitsOf tbl.kT + 1
  { preds := atmGoalPred :: T.concepts.map conceptPred ++ T.roles.map rolePred
    actions := [alciAcceptAction D]
    tbox := T.toTBox }
) := rfl

theorem mkALCIATMTBox_def (tbl : ATMTable) (n B : ℕ) :
    mkALCIATMTBox tbl n B = (
  let D := B + tapeBitsOf tbl.kT + 1
  { concepts := atmDLConcepts tbl n B ++ alciExtraConcepts D
    roles := alciRoles
    gcis := atmDLGCIs tbl n B alciMod ++ alciExtraGCIs n B (tapeBitsOf tbl.kT) }
) := rfl

theorem mkALCIATMTask_def (tbl : ATMTable) (B : ℕ) (w : List Bool) :
    mkALCIATMTask tbl B w = (
  { domain := mkALCIATMDomain tbl w.length B
    objs := [0]
    init := mkATMSROIQInit w
    goal := ⟨atmGoalPred, []⟩ }
) := rfl

end Papers.arxiv_2203_09361
