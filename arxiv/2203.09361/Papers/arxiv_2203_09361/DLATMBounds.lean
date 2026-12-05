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

public import Papers.arxiv_2203_09361.DLBase
public import Papers.arxiv_2203_09361.DLBaseAPI
import Mathlib.Tactic.Linarith

/-!
# Shared Well-Formedness and Size Bounds for `atmDLGCIs`

This module proves well-formedness (`atmDLGCIs_wellFormed`), constant-in-`(n, B)` AST-size bounds,
and polynomial list-length and ID bounds (`atmDLGCIs_astSize_and_length`, `atmDLConcepts_le`)
for `atmDLGCIs`, shared by `SH.lean` and `ALCI.lean` in **Theorem 6**.
-/

public section

namespace Papers.arxiv_2203_09361

open Turing

/-- Bounds satisfied by a concrete `DLMod` implementation (`SH` or `ALCI`). -/
structure DLModBounds (concepts roles : List ℕ) (D : ℕ) (mod : DLMod)
    (astAdd maxIdBound : ℕ) : Prop where
  treeEx_wf : ∀ d < D, ∀ C, C.UsesConcepts concepts → C.UsesRoles roles →
    (mod.treeEx d C).UsesConcepts concepts ∧ (mod.treeEx d C).UsesRoles roles
  treeAll_wf : ∀ d < D, ∀ C, C.UsesConcepts concepts → C.UsesRoles roles →
    (mod.treeAll d C).UsesConcepts concepts ∧ (mod.treeAll d C).UsesRoles roles
  stepEx_wf : ∀ C, C.UsesConcepts concepts → C.UsesRoles roles →
    (mod.stepEx C).UsesConcepts concepts ∧ (mod.stepEx C).UsesRoles roles
  stepAll_wf : ∀ C, C.UsesConcepts concepts → C.UsesRoles roles →
    (mod.stepAll C).UsesConcepts concepts ∧ (mod.stepAll C).UsesRoles roles
  treeEx_size : ∀ d < D, ∀ C, (mod.treeEx d C).astSize ≤ C.astSize + astAdd ∧
    (mod.treeEx d C).maxId ≤ max C.maxId maxIdBound
  treeAll_size : ∀ d < D, ∀ C, (mod.treeAll d C).astSize ≤ C.astSize + astAdd ∧
    (mod.treeAll d C).maxId ≤ max C.maxId maxIdBound
  stepEx_size : ∀ C, (mod.stepEx C).astSize ≤ C.astSize + astAdd ∧
    (mod.stepEx C).maxId ≤ max C.maxId maxIdBound
  stepAll_size : ∀ C, (mod.stepAll C).astSize ≤ C.astSize + astAdd ∧
    (mod.stepAll C).maxId ≤ max C.maxId maxIdBound

theorem compileATM_nextQ_le {kT numStates : ℕ} {State : Type}
    (atm : MultiTapeATM kT Bool State) (eS : State ≃ Fin numStates) :
    ∀ r ∈ (compileATM atm eS).rows, ∀ b : Bool, r.nextQ b ≤ (compileATM atm eS).numStates := by
  intro r hr b
  obtain ⟨_, _, _, _, _, hbr⟩ := atm_row_spec atm eS r hr
  have h1 := (hbr b).1
  dsimp only [compileATM_def] at h1 ⊢
  rw [h1]
  cases (atm.action _ _ _ b).state with
  | none => exact le_rfl
  | some q' => exact le_of_lt (eS q').isLt

/-- Well-formedness of all GCIs in `atmDLGCIs` under `tbl.Valid`, `hNextQ`, and `DLModBounds`. -/
theorem atmDLGCIs_wellFormed {tbl : ATMTable} {n B astAdd maxIdBound : ℕ}
    {concepts roles : List ℕ} {mod : DLMod}
    (hval : tbl.Valid)
    (hNextQ : ∀ r ∈ tbl.rows, ∀ b : Bool, r.nextQ b ≤ tbl.numStates)
    (hsub : ∀ c ∈ atmDLConcepts tbl n B, c ∈ concepts)
    (hbnd : DLModBounds concepts roles (B + tapeBitsOf tbl.kT + 1) mod astAdd maxIdBound) :
    ∀ g ∈ atmDLGCIs tbl n B mod,
      g.1.UsesConcepts concepts ∧ g.2.UsesConcepts concepts ∧
      g.1.UsesRoles roles ∧ g.2.UsesRoles roles := by
  set tapeBits := tapeBitsOf tbl.kT
  set D := B + tapeBits + 1
  have hC : ∀ c ∈ atmDLConcepts tbl n B, c ∈ concepts := hsub
  have hcCfg : dCfg ∈ concepts := hC _ (by simp [atmDLConcepts_def])
  have hcInit : dInitNode ∈ concepts := hC _ (by simp [atmDLConcepts_def])
  have hcCur : dCurBit ∈ concepts := hC _ (by simp [atmDLConcepts_def])
  have hcExp : dExpBit ∈ concepts := hC _ (by simp [atmDLConcepts_def])
  have hcCl : dClone ∈ concepts := hC _ (by simp [atmDLConcepts_def])
  have hcFr : dFresh ∈ concepts := hC _ (by simp [atmDLConcepts_def])
  have hcRej : dReject ∈ concepts := hC _ (by simp [atmDLConcepts_def])
  have hcEx : ∀ b, dExec b ∈ concepts :=
    fun b => by cases b <;> exact hC _ (by simp [atmDLConcepts_def])
  have hcLev : ∀ d ≤ D, dLevel d ∈ concepts := fun d hd =>
    hC _ (by
      simp only [atmDLConcepts_def, List.mem_append, List.mem_map, List.mem_range]
      left; left; left; left; left; left; left; left; left; left; left; left; left; left; left;
      left; right; exact ⟨d, by omega, rfl⟩)
  have hcAddr : ∀ d < D, dAddrBit d ∈ concepts := fun d hd =>
    hC _ (by
      simp only [atmDLConcepts_def, List.mem_append, List.mem_map, List.mem_range]
      left; left; left; left; left; left; left; left; left; left; left; left; left; left; left;
      right; exact ⟨d, hd, rfl⟩)
  have hcSt : ∀ q ≤ tbl.numStates, dState q ∈ concepts := fun q hq =>
    hC _ (by
      simp only [atmDLConcepts_def, List.mem_append, List.mem_map, List.mem_range]
      left; left; left; left; left; left; left; left; left; left; left; left; left; left; right;
      exact ⟨q, by omega, rfl⟩)
  have hcOut : ∀ o < 3, dOut o ∈ concepts := fun o ho =>
    hC _ (by
      simp only [atmDLConcepts_def, List.mem_append, List.mem_map, List.mem_range]
      left; left; left; left; left; left; left; left; left; left; left; left; left; right;
      exact ⟨o, ho, rfl⟩)
  have hcInP : ∀ m < n + 2, dInPos m ∈ concepts := fun m hm =>
    hC _ (by
      simp only [atmDLConcepts_def, List.mem_append, List.mem_map, List.mem_range]
      left; left; left; left; left; left; left; left; left; left; left; left; right;
      exact ⟨m, hm, rfl⟩)
  have hcCurIn : ∀ s < 3, dCurInSym s ∈ concepts := fun s hs =>
    hC _ (by
      simp only [atmDLConcepts_def, List.mem_append, List.mem_map, List.mem_range]
      left; left; left; left; left; left; left; left; left; left; left; right;
      exact ⟨s, hs, rfl⟩)
  have hcInS : ∀ m < n + 2, ∀ s < 3, cInSym m s ∈ concepts := fun m hm s hs =>
    hC _ (by
      simp only [atmDLConcepts_def, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
      left; left; left; left; left; left; left; left; left; left; right
      exact ⟨m, hm, s, hs, rfl⟩)
  have hcWH : ∀ i < tbl.kT, ∀ j < B, dWorkHead B i j ∈ concepts := fun i hi j hj =>
    hC _ (by
      simp only [atmDLConcepts_def, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
      left; left; left; left; left; left; left; left; left; right
      exact ⟨i, hi, j, hj, rfl⟩)
  have hcNWH : ∀ i < tbl.kT, ∀ j < B, dNextWorkHead B i j ∈ concepts := fun i hi j hj =>
    hC _ (by
      simp only [atmDLConcepts_def, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
      left; left; left; left; left; left; left; left; right
      exact ⟨i, hi, j, hj, rfl⟩)
  have hcCar : ∀ i < tbl.kT, ∀ j ≤ B, dCarry B i j ∈ concepts := fun i hi j hj =>
    hC _ (by
      simp only [atmDLConcepts_def, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
      left; left; left; left; left; left; left; right
      exact ⟨i, hi, j, by omega, rfl⟩)
  have hcBor : ∀ i < tbl.kT, ∀ j ≤ B, dBorrow B i j ∈ concepts := fun i hi j hj =>
    hC _ (by
      simp only [atmDLConcepts_def, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
      left; left; left; left; left; left; right
      exact ⟨i, hi, j, by omega, rfl⟩)
  have hcHM : ∀ i < tbl.kT, ∀ j ≤ B, dHeadMatch B i j ∈ concepts := fun i hi j hj =>
    hC _ (by
      simp only [atmDLConcepts_def, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
      left; left; left; left; left; right
      exact ⟨i, hi, j, by omega, rfl⟩)
  have hcRd : ∀ i < tbl.kT, ∀ s < 3, dReadSym i s ∈ concepts := fun i hi s hs =>
    hC _ (by
      simp only [atmDLConcepts_def, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
      left; left; left; left; right
      exact ⟨i, hi, s, hs, rfl⟩)
  have hcWr : ∀ i < tbl.kT, ∀ s < 3, dWriteSym i s ∈ concepts := fun i hi s hs =>
    hC _ (by
      simp only [atmDLConcepts_def, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
      left; left; left; right
      exact ⟨i, hi, s, hs, rfl⟩)
  have hcMv : ∀ i < tbl.kT, ∀ mv < 3, dMove i mv ∈ concepts := fun i hi mv hmv =>
    hC _ (by
      simp only [atmDLConcepts_def, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
      left; left; right
      exact ⟨i, hi, mv, hmv, rfl⟩)
  have hcInMv : ∀ mv < 3, dInMove mv ∈ concepts := fun mv hmv =>
    hC _ (by
      simp only [atmDLConcepts_def, List.mem_append, List.mem_map, List.mem_range]
      left; right; exact ⟨mv, hmv, rfl⟩)
  have hcRow : ∀ idx < tbl.rows.length, dRow idx ∈ concepts := fun idx hidx =>
    hC _ (by
      simp only [atmDLConcepts_def, List.mem_append, List.mem_map, List.mem_range]
      right; exact ⟨idx, hidx, rfl⟩)
  have hTM_wf : ∀ i, (dlTapeMatch B tapeBits i).UsesConcepts concepts ∧
      (dlTapeMatch B tapeBits i).UsesRoles roles := fun i =>
    ⟨DLConcept.usesConcepts_bigAnd (by
      simp only [List.mem_map, List.mem_range]; rintro _ ⟨t, ht, rfl⟩
      exact DLConcept.usesConcepts_dlBitLit (hcAddr (B + t) (by omega))),
     DLConcept.usesRoles_bigAnd (by
      simp only [List.mem_map, List.mem_range]; rintro _ ⟨t, _, rfl⟩
      exact DLConcept.usesRoles_dlBitLit _ _)⟩
  have hAny_wf : (dlAnyHeadCell tbl.kT B tapeBits).UsesConcepts concepts ∧
      (dlAnyHeadCell tbl.kT B tapeBits).UsesRoles roles :=
    ⟨DLConcept.usesConcepts_bigOr (by
      simp only [List.mem_map, List.mem_range]; rintro _ ⟨i, hi, rfl⟩
      exact ⟨(hTM_wf i).1, hcHM i hi B le_rfl⟩),
     DLConcept.usesRoles_bigOr (by
      simp only [List.mem_map, List.mem_range]; rintro _ ⟨i, _, rfl⟩
      exact ⟨(hTM_wf i).2, trivial⟩)⟩
  intro g hg
  simp only [atmDLGCIs_def, List.mem_append] at hg
  rcases hg with (((((((hg | hg) | hg) | hg) | hg) | hg) | hg) | hg) | hg
  · simp only [atmInitGCIs_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_map, List.mem_range] at hg
    rcases hg with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨i, hi, j, hj, rfl⟩
    · exact ⟨⟨hcCfg, hcInit⟩, hcSt _ (le_of_lt hval.2.1), ⟨trivial, trivial⟩, trivial⟩
    · exact ⟨⟨hcCfg, hcInit⟩, hcOut 0 (by omega), ⟨trivial, trivial⟩, trivial⟩
    · exact ⟨⟨hcCfg, hcInit⟩, hcInP 1 (by omega), ⟨trivial, trivial⟩, trivial⟩
    · exact ⟨⟨hcCfg, hcInit⟩, hcFr, ⟨trivial, trivial⟩, trivial⟩
    · exact ⟨hcCfg, hcLev 0 (by omega), trivial, trivial⟩
    · exact ⟨⟨hcOut 0 (by omega), hcOut 1 (by omega)⟩, trivial, ⟨trivial, trivial⟩, trivial⟩
    · exact ⟨⟨hcOut 2 (by omega), hcOut 1 (by omega)⟩, trivial, ⟨trivial, trivial⟩, trivial⟩
    · exact ⟨⟨hcCfg, hcSt _ le_rfl, hcOut 1 (by omega)⟩, hcRej,
        ⟨trivial, trivial, trivial⟩, trivial⟩
    · exact ⟨⟨hcCfg, hcInit⟩, DLConcept.usesConcepts_dlBitLit (hcWH i hi j hj),
        ⟨trivial, trivial⟩, DLConcept.usesRoles_dlBitLit _ _⟩
  · simp only [atmInputGCIs_def, List.mem_append, List.mem_flatMap, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with ⟨m, hm, s, hs, rfl | rfl⟩ | ⟨m, hm, rfl | rfl | rfl | rfl⟩
    · have h1 := hbnd.stepAll_wf (.atom (cInSym m s)) (hcInS m hm s hs) trivial
      exact ⟨⟨hcCfg, hcInS m hm s hs⟩, h1.1, ⟨trivial, trivial⟩, h1.2⟩
    · exact ⟨⟨hcCfg, hcInP m hm, hcInS m hm s hs⟩, hcCurIn s hs,
        ⟨trivial, trivial, trivial⟩, trivial⟩
    · have h1 := hbnd.stepAll_wf (.atom (dInPos m)) (hcInP m hm) trivial
      exact ⟨⟨hcCfg, hcCl, hcInP m hm⟩, h1.1, ⟨trivial, trivial, trivial⟩, h1.2⟩
    · have h1 := hbnd.stepAll_wf (.atom (dInPos (if m = 0 then 0 else m - 1)))
        (hcInP _ (by split_ifs <;> omega)) trivial
      exact ⟨⟨hcCfg, hcInP m hm, hcInMv 0 (by omega)⟩, h1.1, ⟨trivial, trivial, trivial⟩, h1.2⟩
    · have h1 := hbnd.stepAll_wf (.atom (dInPos m)) (hcInP m hm) trivial
      exact ⟨⟨hcCfg, hcInP m hm, hcInMv 1 (by omega)⟩, h1.1, ⟨trivial, trivial, trivial⟩, h1.2⟩
    · have h1 := hbnd.stepAll_wf (.atom (dInPos (if m + 1 < n + 2 then m + 1 else n + 1)))
        (hcInP _ (by split_ifs <;> omega)) trivial
      exact ⟨⟨hcCfg, hcInP m hm, hcInMv 2 (by omega)⟩, h1.1, ⟨trivial, trivial, trivial⟩, h1.2⟩
  · simp only [atmReadGuessGCIs_def, List.mem_map, List.mem_range] at hg
    obtain ⟨i, hi, rfl⟩ := hg
    exact ⟨hcCfg, ⟨hcRd i hi 0 (by omega), hcRd i hi 1 (by omega), hcRd i hi 2 (by omega)⟩,
      trivial, ⟨trivial, trivial, trivial⟩⟩
  · simp only [atmTreeGenGCIs_def, List.mem_flatMap, List.mem_range, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at hg
    obtain ⟨d, hd, ((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨j, hj, rfl | rfl⟩) |
      ⟨i, hi, s, hs, rfl | rfl⟩⟩ := hg
    · have h1 := hbnd.treeAll_wf d hd (.atom (dLevel (d + 1))) (hcLev (d + 1) (by omega)) trivial
      exact ⟨hcLev d (by omega), h1.1, trivial, h1.2⟩
    · have h1 := hbnd.treeEx_wf d hd (.neg (.atom (dAddrBit d))) (hcAddr d hd) trivial
      exact ⟨hcLev d (by omega), h1.1, trivial, h1.2⟩
    · have h1 := hbnd.treeEx_wf d hd (.atom (dAddrBit d)) (hcAddr d hd) trivial
      exact ⟨hcLev d (by omega), h1.1, trivial, h1.2⟩
    · have h1 := hbnd.treeAll_wf d hd (.atom dInitNode) hcInit trivial
      exact ⟨⟨hcLev d (by omega), hcInit⟩, h1.1, ⟨trivial, trivial⟩, h1.2⟩
    · have h1 := hbnd.treeAll_wf d hd (.atom dClone) hcCl trivial
      exact ⟨⟨hcLev d (by omega), hcCl⟩, h1.1, ⟨trivial, trivial⟩, h1.2⟩
    · have h1 := hbnd.treeAll_wf d hd (.atom (dExec false)) (hcEx false) trivial
      exact ⟨⟨hcLev d (by omega), hcEx false⟩, h1.1, ⟨trivial, trivial⟩, h1.2⟩
    · have h1 := hbnd.treeAll_wf d hd (.atom (dExec true)) (hcEx true) trivial
      exact ⟨⟨hcLev d (by omega), hcEx true⟩, h1.1, ⟨trivial, trivial⟩, h1.2⟩
    · have h1 := hbnd.treeAll_wf d hd (.atom (dAddrBit j)) (hcAddr j (by omega)) trivial
      exact ⟨⟨hcLev d (by omega), hcAddr j (by omega)⟩, h1.1, ⟨trivial, trivial⟩, h1.2⟩
    · have h1 := hbnd.treeAll_wf d hd (.neg (.atom (dAddrBit j))) (hcAddr j (by omega)) trivial
      exact ⟨⟨hcLev d (by omega), hcAddr j (by omega)⟩, h1.1, ⟨trivial, trivial⟩, h1.2⟩
    · have h1 := hbnd.treeAll_wf d hd (.atom (dReadSym i s)) (hcRd i hi s hs) trivial
      exact ⟨⟨hcLev d (by omega), hcRd i hi s hs⟩, h1.1, ⟨trivial, trivial⟩, h1.2⟩
    · have h1 := hbnd.treeAll_wf d hd (.atom (dWriteSym i s)) (hcWr i hi s hs) trivial
      exact ⟨⟨hcLev d (by omega), hcWr i hi s hs⟩, h1.1, ⟨trivial, trivial⟩, h1.2⟩
  · simp only [atmHeadMatchGCIs_def, List.mem_flatMap, List.mem_range, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at hg
    obtain ⟨i, hi, (rfl | ⟨d, hd, ⟨j, hj, hif⟩ | (rfl | rfl | rfl | rfl | rfl)⟩) |
      ⟨t, ht, rfl | rfl⟩⟩ := hg
    · exact ⟨hcCfg, hcHM i hi 0 (by omega), trivial, trivial⟩
    · split_ifs at hif with hlt
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hif
        rcases hif with rfl | rfl
        · have h1 := hbnd.treeAll_wf d (by omega) (.atom (dWorkHead B i j))
            (hcWH i hi j hj) trivial
          exact ⟨⟨hcLev d (by omega), hcWH i hi j hj⟩, h1.1, ⟨trivial, trivial⟩, h1.2⟩
        · have h1 := hbnd.treeAll_wf d (by omega) (.neg (.atom (dWorkHead B i j)))
            (hcWH i hi j hj) trivial
          exact ⟨⟨hcLev d (by omega), hcWH i hi j hj⟩, h1.1, ⟨trivial, trivial⟩, h1.2⟩
      · simp at hif
    · have h1 := hbnd.treeAll_wf d (by omega)
        (.imp (.atom (dAddrBit d)) (.atom (dHeadMatch B i (d + 1))))
        ⟨hcAddr d (by omega), hcHM i hi (d + 1) (by omega)⟩ ⟨trivial, trivial⟩
      exact ⟨⟨hcLev d (by omega), hcHM i hi d (by omega), hcWH i hi d hd⟩, h1.1,
        ⟨trivial, trivial, trivial⟩, h1.2⟩
    · have h1 := hbnd.treeAll_wf d (by omega)
        (.imp (.neg (.atom (dAddrBit d))) (.atom (dHeadMatch B i (d + 1))))
        ⟨hcAddr d (by omega), hcHM i hi (d + 1) (by omega)⟩ ⟨trivial, trivial⟩
      exact ⟨⟨hcLev d (by omega), hcHM i hi d (by omega), hcWH i hi d hd⟩, h1.1,
        ⟨trivial, trivial, trivial⟩, h1.2⟩
    · have h1 := hbnd.treeAll_wf d (by omega) (.neg (.atom (dHeadMatch B i (d + 1))))
        (hcHM i hi (d + 1) (by omega)) trivial
      exact ⟨⟨hcLev d (by omega), hcHM i hi d (by omega)⟩, h1.1, ⟨trivial, trivial⟩, h1.2⟩
    · have h1 := hbnd.treeAll_wf d (by omega)
        (.imp (.neg (.atom (dAddrBit d))) (.neg (.atom (dHeadMatch B i (d + 1)))))
        ⟨hcAddr d (by omega), hcHM i hi (d + 1) (by omega)⟩ ⟨trivial, trivial⟩
      exact ⟨⟨hcLev d (by omega), hcWH i hi d hd⟩, h1.1, ⟨trivial, trivial⟩, h1.2⟩
    · have h1 := hbnd.treeAll_wf d (by omega)
        (.imp (.atom (dAddrBit d)) (.neg (.atom (dHeadMatch B i (d + 1)))))
        ⟨hcAddr d (by omega), hcHM i hi (d + 1) (by omega)⟩ ⟨trivial, trivial⟩
      exact ⟨⟨hcLev d (by omega), hcWH i hi d hd⟩, h1.1, ⟨trivial, trivial⟩, h1.2⟩
    · have h1 := hbnd.treeAll_wf (B + t) (by omega) (.atom (dHeadMatch B i B))
        (hcHM i hi B le_rfl) trivial
      exact ⟨⟨hcLev (B + t) (by omega), hcHM i hi B le_rfl⟩, h1.1, ⟨trivial, trivial⟩, h1.2⟩
    · have h1 := hbnd.treeAll_wf (B + t) (by omega) (.neg (.atom (dHeadMatch B i B)))
        (hcHM i hi B le_rfl) trivial
      exact ⟨⟨hcLev (B + t) (by omega), hcHM i hi B le_rfl⟩, h1.1, ⟨trivial, trivial⟩, h1.2⟩
  · simp only [atmLeafGCIs_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_range] at hg
    rcases hg with (rfl | rfl | rfl | rfl | rfl) | ⟨i, hi, s, hs, rfl | rfl | rfl | rfl⟩
    · exact ⟨⟨hcLev D le_rfl, hcInit⟩, hcCur, ⟨trivial, trivial⟩, trivial⟩
    · exact ⟨⟨hcLev D le_rfl, hcCl, hcCur⟩, hcExp, ⟨trivial, trivial, trivial⟩, trivial⟩
    · exact ⟨⟨hcLev D le_rfl, hcCl, hcCur⟩, hcExp, ⟨trivial, trivial, trivial⟩, trivial⟩
    · exact ⟨⟨hcLev D le_rfl, ⟨hcEx false, hcEx true⟩, hAny_wf.1, hcCur⟩, hcExp,
        ⟨trivial, ⟨trivial, trivial⟩, hAny_wf.2, trivial⟩, trivial⟩
    · exact ⟨⟨hcLev D le_rfl, ⟨hcEx false, hcEx true⟩, hAny_wf.1, hcCur⟩, hcExp,
        ⟨trivial, ⟨trivial, trivial⟩, hAny_wf.2, trivial⟩, trivial⟩
    · exact ⟨⟨hcLev D le_rfl, hcHM i hi B le_rfl, (hTM_wf i).1, hcRd i hi s hs,
        hcAddr (B + tapeBits) (by omega)⟩,
        DLConcept.usesConcepts_dlBitLit hcCur,
        ⟨trivial, trivial, (hTM_wf i).2, trivial, trivial⟩, DLConcept.usesRoles_dlBitLit _ _⟩
    · exact ⟨⟨hcLev D le_rfl, hcHM i hi B le_rfl, (hTM_wf i).1, hcRd i hi s hs,
        hcAddr (B + tapeBits) (by omega)⟩,
        DLConcept.usesConcepts_dlBitLit hcCur,
        ⟨trivial, trivial, (hTM_wf i).2, trivial, trivial⟩, DLConcept.usesRoles_dlBitLit _ _⟩
    · exact ⟨⟨hcLev D le_rfl, hcHM i hi B le_rfl, (hTM_wf i).1, hcWr i hi s hs,
        hcAddr (B + tapeBits) (by omega)⟩,
        DLConcept.usesConcepts_dlBitLit hcExp,
        ⟨trivial, trivial, (hTM_wf i).2, trivial, trivial⟩, DLConcept.usesRoles_dlBitLit _ _⟩
    · exact ⟨⟨hcLev D le_rfl, hcHM i hi B le_rfl, (hTM_wf i).1, hcWr i hi s hs,
        hcAddr (B + tapeBits) (by omega)⟩,
        DLConcept.usesConcepts_dlBitLit hcExp,
        ⟨trivial, trivial, (hTM_wf i).2, trivial, trivial⟩, DLConcept.usesRoles_dlBitLit _ _⟩
  · simp only [atmHeadUpdGCIs_def, List.mem_flatMap, List.mem_range, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at hg
    obtain ⟨i, hi, (rfl | rfl) | ⟨d, hd, hlist⟩⟩ := hg
    · exact ⟨hcCfg, hcCar i hi B le_rfl, trivial, trivial⟩
    · exact ⟨hcCfg, hcBor i hi B le_rfl, trivial, trivial⟩
    · rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨⟨hcCfg, hcWH i hi d hd, hcCar i hi (d + 1) (by omega)⟩, hcCar i hi d (by omega),
          ⟨trivial, trivial, trivial⟩, trivial⟩
      · exact ⟨⟨hcCfg, hcWH i hi d hd⟩, hcCar i hi d (by omega), ⟨trivial, trivial⟩, trivial⟩
      · exact ⟨⟨hcCfg, hcCar i hi (d + 1) (by omega)⟩, hcCar i hi d (by omega),
          ⟨trivial, trivial⟩, trivial⟩
      · exact ⟨⟨hcCfg, hcWH i hi d hd, hcBor i hi (d + 1) (by omega)⟩, hcBor i hi d (by omega),
          ⟨trivial, trivial, trivial⟩, trivial⟩
      · exact ⟨⟨hcCfg, hcWH i hi d hd⟩, hcBor i hi d (by omega), ⟨trivial, trivial⟩, trivial⟩
      · exact ⟨⟨hcCfg, hcBor i hi (d + 1) (by omega)⟩, hcBor i hi d (by omega),
          ⟨trivial, trivial⟩, trivial⟩
      · exact ⟨⟨hcCfg, hcMv i hi 1 (by omega), hcWH i hi d hd⟩, hcNWH i hi d hd,
          ⟨trivial, trivial, trivial⟩, trivial⟩
      · exact ⟨⟨hcCfg, hcMv i hi 1 (by omega), hcWH i hi d hd⟩, hcNWH i hi d hd,
          ⟨trivial, trivial, trivial⟩, trivial⟩
      · exact ⟨⟨hcCfg, hcMv i hi 2 (by omega), hcWH i hi d hd, hcCar i hi (d + 1) (by omega)⟩,
          hcNWH i hi d hd, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
      · exact ⟨⟨hcCfg, hcMv i hi 2 (by omega), hcWH i hi d hd, hcCar i hi (d + 1) (by omega)⟩,
          hcNWH i hi d hd, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
      · exact ⟨⟨hcCfg, hcMv i hi 2 (by omega), hcWH i hi d hd, hcCar i hi (d + 1) (by omega)⟩,
          hcNWH i hi d hd, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
      · exact ⟨⟨hcCfg, hcMv i hi 2 (by omega), hcWH i hi d hd, hcCar i hi (d + 1) (by omega)⟩,
          hcNWH i hi d hd, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
      · exact ⟨⟨hcCfg, hcMv i hi 0 (by omega), hcWH i hi d hd, hcBor i hi (d + 1) (by omega)⟩,
          hcNWH i hi d hd, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
      · exact ⟨⟨hcCfg, hcMv i hi 0 (by omega), hcWH i hi d hd, hcBor i hi (d + 1) (by omega)⟩,
          hcNWH i hi d hd, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
      · exact ⟨⟨hcCfg, hcMv i hi 0 (by omega), hcWH i hi d hd, hcBor i hi (d + 1) (by omega)⟩,
          hcNWH i hi d hd, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
      · exact ⟨⟨hcCfg, hcMv i hi 0 (by omega), hcWH i hi d hd, hcBor i hi (d + 1) (by omega)⟩,
          hcNWH i hi d hd, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
      · have h1 := hbnd.stepAll_wf (.atom (dWorkHead B i d)) (hcWH i hi d hd) trivial
        exact ⟨⟨hcCfg, hcCl, hcWH i hi d hd⟩, h1.1, ⟨trivial, trivial, trivial⟩, h1.2⟩
      · have h1 := hbnd.stepAll_wf (.neg (.atom (dWorkHead B i d))) (hcWH i hi d hd) trivial
        exact ⟨⟨hcCfg, hcCl, hcWH i hi d hd⟩, h1.1, ⟨trivial, trivial, trivial⟩, h1.2⟩
      · have h1 := hbnd.stepAll_wf (.atom (dWorkHead B i d)) (hcWH i hi d hd) trivial
        exact ⟨⟨hcCfg, ⟨hcEx false, hcEx true⟩, hcNWH i hi d hd⟩, h1.1,
          ⟨trivial, ⟨trivial, trivial⟩, trivial⟩, h1.2⟩
      · have h1 := hbnd.stepAll_wf (.neg (.atom (dWorkHead B i d))) (hcWH i hi d hd) trivial
        exact ⟨⟨hcCfg, ⟨hcEx false, hcEx true⟩, hcNWH i hi d hd⟩, h1.1,
          ⟨trivial, ⟨trivial, trivial⟩, trivial⟩, h1.2⟩
  · simp only [atmModeGCIs_def, List.mem_flatMap, List.mem_range] at hg
    obtain ⟨q, hq, hif⟩ := hg
    split_ifs at hif
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_range] at hif
      rcases hif with (rfl | rfl) | ⟨o, ho, rfl⟩
      · exact ⟨⟨hcCfg, hcFr, hcSt q (le_of_lt hq)⟩, hcCl, ⟨trivial, trivial, trivial⟩, trivial⟩
      · have hf := hbnd.stepEx_wf
          (.and (.atom dCfg) (.and (.atom (dState q)) (.atom (dExec false))))
          ⟨hcCfg, hcSt q (le_of_lt hq), hcEx false⟩ ⟨trivial, trivial, trivial⟩
        have ht := hbnd.stepEx_wf
          (.and (.atom dCfg) (.and (.atom (dState q)) (.atom (dExec true))))
          ⟨hcCfg, hcSt q (le_of_lt hq), hcEx true⟩ ⟨trivial, trivial, trivial⟩
        exact ⟨⟨hcCfg, hcCl, hcSt q (le_of_lt hq)⟩, ⟨hf.1, ht.1⟩,
          ⟨trivial, trivial, trivial⟩, ⟨hf.2, ht.2⟩⟩
      · have h1 := hbnd.stepAll_wf (.atom (dOut o)) (hcOut o ho) trivial
        exact ⟨⟨hcCfg, hcCl, hcOut o ho⟩, h1.1, ⟨trivial, trivial, trivial⟩, h1.2⟩
    · simp only [List.mem_singleton] at hif; subst hif
      exact ⟨⟨hcCfg, hcFr, hcSt q (le_of_lt hq)⟩, ⟨hcEx false, hcEx true⟩,
        ⟨trivial, trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  · simp only [atmRowGCIs_def, List.mem_flatMap] at hg
    obtain ⟨row, hrow, hr⟩ := hg
    have hrv := hval.2.2 row hrow
    simp only [List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_range,
      List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | (rfl | ⟨i, hi, rfl | rfl⟩)) | (rfl | ⟨i, hi, rfl | rfl⟩)
    · refine ⟨DLConcept.usesConcepts_bigAnd ?_, hcRow _ hrv.1,
        DLConcept.usesRoles_bigAnd ?_, trivial⟩
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map, List.mem_range]
        rintro _ ((rfl | rfl | rfl | rfl) | ⟨i, hi, rfl⟩)
        · exact hcCfg
        · exact hcSt _ (le_of_lt hrv.2.1)
        · exact hcOut _ hrv.2.2.1
        · exact hcCurIn _ hrv.2.2.2.1
        · exact hcRd i hi _ (hrv.2.2.2.2.1 i hi)
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map, List.mem_range]
        rintro _ ((rfl | rfl | rfl | rfl) | ⟨_, _, rfl⟩) <;> trivial
    · have h1 := hbnd.stepEx_wf (.and (.atom dCfg) (.and (.atom (dState (row.nextQ false)))
          (.and (.atom (dOut (row.nextOut false))) (.atom dFresh))))
        ⟨hcCfg, hcSt _ (hNextQ row hrow false), hcOut _ (hrv.2.2.2.2.2 false).1, hcFr⟩
        ⟨trivial, trivial, trivial, trivial⟩
      exact ⟨⟨hcRow _ hrv.1, hcEx false⟩, ⟨h1.1, hcInMv _ (hrv.2.2.2.2.2 false).2.1⟩,
        ⟨trivial, trivial⟩, ⟨h1.2, trivial⟩⟩
    · exact ⟨⟨hcRow _ hrv.1, hcEx false⟩, hcWr i hi _ ((hrv.2.2.2.2.2 false).2.2.1 i hi),
        ⟨trivial, trivial⟩, trivial⟩
    · exact ⟨⟨hcRow _ hrv.1, hcEx false⟩, hcMv i hi _ ((hrv.2.2.2.2.2 false).2.2.2 i hi),
        ⟨trivial, trivial⟩, trivial⟩
    · have h1 := hbnd.stepEx_wf (.and (.atom dCfg) (.and (.atom (dState (row.nextQ true)))
          (.and (.atom (dOut (row.nextOut true))) (.atom dFresh))))
        ⟨hcCfg, hcSt _ (hNextQ row hrow true), hcOut _ (hrv.2.2.2.2.2 true).1, hcFr⟩
        ⟨trivial, trivial, trivial, trivial⟩
      exact ⟨⟨hcRow _ hrv.1, hcEx true⟩, ⟨h1.1, hcInMv _ (hrv.2.2.2.2.2 true).2.1⟩,
        ⟨trivial, trivial⟩, ⟨h1.2, trivial⟩⟩
    · exact ⟨⟨hcRow _ hrv.1, hcEx true⟩, hcWr i hi _ ((hrv.2.2.2.2.2 true).2.2.1 i hi),
        ⟨trivial, trivial⟩, trivial⟩
    · exact ⟨⟨hcRow _ hrv.1, hcEx true⟩, hcMv i hi _ ((hrv.2.2.2.2.2 true).2.2.2 i hi),
        ⟨trivial, trivial⟩, trivial⟩

/-- Helper: bound `maxId` of a `DLConcept` via upper bounds on all concepts and roles it uses. -/
theorem DLConcept.maxId_le_of_uses {cs rs : List ℕ} {M : ℕ}
    (hcs : ∀ c ∈ cs, c ≤ M) (hrs : ∀ r ∈ rs, r ≤ M) {C : DLConcept}
    (hC : C.UsesConcepts cs) (hR : C.UsesRoles rs) : C.maxId ≤ M := by
  induction C with
  | top | bot => exact Nat.zero_le M
  | atom c => exact hcs c hC
  | neg C ih => exact ih hC hR
  | and C D ihC ihD => exact Nat.max_le.mpr ⟨ihC hC.1 hR.1, ihD hC.2 hR.2⟩
  | or C D ihC ihD => exact Nat.max_le.mpr ⟨ihC hC.1 hR.1, ihD hC.2 hR.2⟩
  | existsR r C ih => exact Nat.max_le.mpr ⟨hrs r hR.1, ih hC hR.2⟩
  | forallR r C ih => exact Nat.max_le.mpr ⟨hrs r hR.1, ih hC hR.2⟩

/-- Upper bound on all concept IDs in `atmDLConcepts tbl n B`. -/
theorem atmDLConcepts_le (tbl : ATMTable) (n B : ℕ) :
    ∀ c ∈ atmDLConcepts tbl n B,
      c ≤ 64 * (3 * n + B + tapeBitsOf tbl.kT + tbl.numStates + tbl.rows.length +
        tbl.kT * (B + 4) + 10) + 64 := by
  set M := 64 * (3 * n + B + tapeBitsOf tbl.kT + tbl.numStates + tbl.rows.length +
    tbl.kT * (B + 4) + 10) + 64
  intro c hc
  simp only [atmDLConcepts_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_flatMap, List.mem_range] at hc
  rcases hc with (((((((((((((((((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
    ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩) | ⟨q, hq, rfl⟩) | ⟨o, ho, rfl⟩) | ⟨m, hm, rfl⟩) |
    ⟨s, hs, rfl⟩) | ⟨m, hm, s, hs, rfl⟩) | ⟨i, hi, j, hj, rfl⟩) | ⟨i, hi, j, hj, rfl⟩) |
    ⟨i, hi, j, hj, rfl⟩) | ⟨i, hi, j, hj, rfl⟩) | ⟨i, hi, j, hj, rfl⟩) | ⟨i, hi, s, hs, rfl⟩) |
    ⟨i, hi, s, hs, rfl⟩) | ⟨i, hi, mv, hmv, rfl⟩) | ⟨mv, hmv, rfl⟩) | ⟨idx, hidx, rfl⟩
  all_goals
    simp only [cInitRoot_def, dCfg_def, dInitNode_def, dCurBit_def, dExpBit_def, dClone_def,
      dFresh_def, dReject_def, dExec_def,
      dLevel_def, dAddrBit_def, dState_def, dOut_def, dInPos_def, dCurInSym_def, cInSym_def,
        dWorkHead_def, dNextWorkHead_def,
      dCarry_def, dBorrow_def, dHeadMatch_def, dReadSym_def, dWriteSym_def, dMove_def, dInMove_def,
        dRow_def, cId_def, M,
      Bool.false_eq_true, ↓reduceIte]
    nlinarith

private theorem list_flatMap_length_le {α β : Type} (l : List α) (f : α → List β) (k : ℕ)
    (hk : ∀ x ∈ l, (f x).length ≤ k) : (l.flatMap f).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have ha := hk a List.mem_cons_self
    have hr := ih fun x hx => hk x (List.mem_cons_of_mem _ hx)
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    nlinarith

/-- Constant-in-`(n, B)` AST-size bound and polynomial length bound on `atmDLGCIs`. -/
theorem atmDLGCIs_astSize_and_length {tbl : ATMTable} {n B astAdd maxIdBound : ℕ}
    {concepts roles : List ℕ} {mod : DLMod}
    (hbnd : DLModBounds concepts roles (B + tapeBitsOf tbl.kT + 1) mod astAdd maxIdBound) :
    (∀ g ∈ atmDLGCIs tbl n B mod,
      g.1.astSize ≤ (tbl.kT + 2) * (3 * tapeBitsOf tbl.kT + 10) + 20 ∧
      g.2.astSize ≤ 2 * astAdd + 20) ∧
    (atmDLGCIs tbl n B mod).length ≤
      (tbl.kT + 1) * (B + tapeBitsOf tbl.kT + 2) * (B + tapeBitsOf tbl.kT + 2) * 40 +
      (n + 2) * 12 + tbl.numStates * 6 + tbl.rows.length * (4 * tbl.kT + 4) + 30 := by
  set tapeBits := tapeBitsOf tbl.kT
  set D := B + tapeBits + 1
  set A1 := (tbl.kT + 2) * (3 * tapeBits + 10) + 20
  set A2 := 2 * astAdd + 20
  have hTM_sz : ∀ i, (dlTapeMatch B tapeBits i).astSize ≤ 3 * tapeBits + 1 := fun i => by
    dsimp only [dlTapeMatch_def]
    have h := DLConcept.astSize_bigAnd_le (k := 2) (cs := (List.range tapeBits).map fun t =>
      dlBitLit (dAddrBit (B + t)) (msbBit tapeBits i t)) (by
      simp only [List.mem_map, List.mem_range]; rintro _ ⟨_, _, rfl⟩
      exact DLConcept.astSize_dlBitLit_le _ _)
    simp only [List.length_map, List.length_range] at h; omega
  have hAny_sz : (dlAnyHeadCell tbl.kT B tapeBits).astSize ≤
      tbl.kT * (3 * tapeBits + 4) + 1 := by
    dsimp only [dlAnyHeadCell_def]
    have h := DLConcept.astSize_bigOr_le (k := 3 * tapeBits + 3)
      (cs := (List.range tbl.kT).map fun i => .and (dlTapeMatch B tapeBits i)
        (.atom (dHeadMatch B i B)))
      (by
        simp only [List.mem_map, List.mem_range]; rintro _ ⟨i, _, rfl⟩
        simp only [DLConcept.astSize_eq3, DLConcept.astSize_eq7]; have := hTM_sz i; omega)
    simp only [List.length_map, List.length_range] at h; omega
  constructor
  · intro g hg
    simp only [atmDLGCIs_def, List.mem_append] at hg
    rcases hg with (((((((hg | hg) | hg) | hg) | hg) | hg) | hg) | hg) | hg
    · simp only [atmInitGCIs_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_flatMap, List.mem_map, List.mem_range] at hg
      rcases hg with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨_, _, _, _, rfl⟩
      · exact ⟨by simp [DLConcept.astSize_eq3, DLConcept.astSize_eq7, A1], by simp [
          DLConcept.astSize_eq3,
          A2]⟩
      · exact ⟨by simp [DLConcept.astSize_eq3, DLConcept.astSize_eq7, A1], by simp [
          DLConcept.astSize_eq3,
          A2]⟩
      · exact ⟨by simp [DLConcept.astSize_eq3, DLConcept.astSize_eq7, A1], by simp [
          DLConcept.astSize_eq3,
          A2]⟩
      · exact ⟨by simp [DLConcept.astSize_eq3, DLConcept.astSize_eq7, A1], by simp [
          DLConcept.astSize_eq3,
          A2]⟩
      · exact ⟨by simp [DLConcept.astSize_eq3, A1], by simp [DLConcept.astSize_eq3, A2]⟩
      · exact ⟨by simp [DLConcept.astSize_eq3, DLConcept.astSize_eq7, A1], by simp [
          DLConcept.astSize_eq2,
          A2]⟩
      · exact ⟨by simp [DLConcept.astSize_eq3, DLConcept.astSize_eq7, A1], by simp [
          DLConcept.astSize_eq2,
          A2]⟩
      · exact ⟨by simp [DLConcept.astSize_eq3, DLConcept.astSize_eq4,
          DLConcept.astSize_eq7, A1], by simp [DLConcept.astSize_eq3, A2]⟩
      · exact ⟨by simp [DLConcept.astSize_eq3, DLConcept.astSize_eq7, A1],
          (DLConcept.astSize_dlBitLit_le _ _).trans (by omega)⟩
    · simp only [atmInputGCIs_def, List.mem_append, List.mem_flatMap, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with ⟨_, _, _, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl | rfl | rfl⟩
      · exact ⟨by simp [DLConcept.astSize_eq3, DLConcept.astSize_eq7, A1],
          (hbnd.stepAll_size _).1.trans (by simp [DLConcept.astSize_eq3, A2]; omega)⟩
      · simp [DLConcept.astSize_eq3, DLConcept.astSize_eq7, A1, A2]
      · exact ⟨by simp [DLConcept.astSize_eq3, DLConcept.astSize_eq7, A1],
          (hbnd.stepAll_size _).1.trans (by simp [DLConcept.astSize_eq3, A2]; omega)⟩
      · exact ⟨by simp [DLConcept.astSize_eq3, DLConcept.astSize_eq7, A1],
          (hbnd.stepAll_size _).1.trans (by simp [DLConcept.astSize_eq3, A2]; omega)⟩
      · exact ⟨by simp [DLConcept.astSize_eq3, DLConcept.astSize_eq7, A1],
          (hbnd.stepAll_size _).1.trans (by simp [DLConcept.astSize_eq3, A2]; omega)⟩
      · exact ⟨by simp [DLConcept.astSize_eq3, DLConcept.astSize_eq7, A1],
          (hbnd.stepAll_size _).1.trans (by simp [DLConcept.astSize_eq3, A2]; omega)⟩
    · simp only [atmReadGuessGCIs_def, List.mem_map, List.mem_range] at hg
      obtain ⟨_, _, rfl⟩ := hg; simp [DLConcept.astSize_eq3, DLConcept.astSize_eq8, A1, A2]
    · simp only [atmTreeGenGCIs_def, List.mem_flatMap, List.mem_range, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false] at hg
      obtain ⟨d, hd, ((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨_, _, rfl | rfl⟩) |
        ⟨_, _, _, _, rfl | rfl⟩⟩ := hg
      · exact ⟨by simp [DLConcept.astSize_eq3, A1],
          (hbnd.treeAll_size d hd _).1.trans (by simp [DLConcept.astSize_eq3, A2]; omega)⟩
      · exact ⟨by simp [DLConcept.astSize_eq3, A1],
          (hbnd.treeEx_size d hd _).1.trans
            (by simp [DLConcept.astSize_eq3, DLConcept.astSize_eq4, A2]; omega)⟩
      · exact ⟨by simp [DLConcept.astSize_eq3, A1],
          (hbnd.treeEx_size d hd _).1.trans (by simp [DLConcept.astSize_eq3, A2]; omega)⟩
      · exact ⟨by simp [DLConcept.astSize_eq3, DLConcept.astSize_eq7, A1],
          (hbnd.treeAll_size d hd _).1.trans (by simp [DLConcept.astSize_eq3, A2]; omega)⟩
      · exact ⟨by simp [DLConcept.astSize_eq3, DLConcept.astSize_eq7, A1],
          (hbnd.treeAll_size d hd _).1.trans (by simp [DLConcept.astSize_eq3, A2]; omega)⟩
      · exact ⟨by simp [DLConcept.astSize_eq3, DLConcept.astSize_eq7, A1],
          (hbnd.treeAll_size d hd _).1.trans (by simp [DLConcept.astSize_eq3, A2]; omega)⟩
      · exact ⟨by simp [DLConcept.astSize_eq3, DLConcept.astSize_eq7, A1],
          (hbnd.treeAll_size d hd _).1.trans (by simp [DLConcept.astSize_eq3, A2]; omega)⟩
      · exact ⟨by simp [DLConcept.astSize_eq3, DLConcept.astSize_eq7, A1],
          (hbnd.treeAll_size d hd _).1.trans (by simp [DLConcept.astSize_eq3, A2]; omega)⟩
      · exact ⟨by simp [DLConcept.astSize_eq3, DLConcept.astSize_eq4, DLConcept.astSize_eq7, A1],
          (hbnd.treeAll_size d hd _).1.trans (by
            simp [DLConcept.astSize_eq3, DLConcept.astSize_eq4, A2]; omega)⟩
      · exact ⟨by simp [DLConcept.astSize_eq3, DLConcept.astSize_eq7, A1],
          (hbnd.treeAll_size d hd _).1.trans (by simp [DLConcept.astSize_eq3, A2]; omega)⟩
      · exact ⟨by simp [DLConcept.astSize_eq3, DLConcept.astSize_eq7, A1],
          (hbnd.treeAll_size d hd _).1.trans (by simp [DLConcept.astSize_eq3, A2]; omega)⟩
    · simp only [atmHeadMatchGCIs_def, List.mem_flatMap, List.mem_range, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false] at hg
      obtain ⟨_, _, (rfl | ⟨d, hd, ⟨_, _, hif⟩ | (rfl | rfl | rfl | rfl | rfl)⟩) |
        ⟨t, ht, rfl | rfl⟩⟩ := hg
      · simp [DLConcept.astSize_eq3, A1, A2]
      · split_ifs at hif
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hif
          rcases hif with rfl | rfl
          · exact ⟨by simp [DLConcept.astSize_eq3, DLConcept.astSize_eq7, A1],
              (hbnd.treeAll_size d (by omega) _).1.trans (by
                simp [DLConcept.astSize_eq3, A2]; omega)⟩
          · exact ⟨by simp [DLConcept.astSize_eq3, DLConcept.astSize_eq4,
              DLConcept.astSize_eq7, A1],
              (hbnd.treeAll_size d (by omega) _).1.trans (by
                simp [DLConcept.astSize_eq3, DLConcept.astSize_eq4, A2]; omega)⟩
        · simp at hif
      · exact ⟨by simp [DLConcept.astSize_eq3, DLConcept.astSize_eq7, A1],
          (hbnd.treeAll_size d (by omega) _).1.trans
            (by
              simp [DLConcept.astSize_eq3, DLConcept.astSize_eq4,
              DLConcept.astSize_eq8, DLConcept.imp_def, A2]; omega)⟩
      · exact ⟨by simp [DLConcept.astSize_eq3, DLConcept.astSize_eq4, DLConcept.astSize_eq7, A1],
          (hbnd.treeAll_size d (by omega) _).1.trans
            (by
              simp [DLConcept.astSize_eq3, DLConcept.astSize_eq4,
              DLConcept.astSize_eq8, DLConcept.imp_def, A2]; omega)⟩
      · exact ⟨by simp [DLConcept.astSize_eq3, DLConcept.astSize_eq4, DLConcept.astSize_eq7, A1],
          (hbnd.treeAll_size d (by omega) _).1.trans (by
            simp [DLConcept.astSize_eq3, DLConcept.astSize_eq4, A2]; omega)⟩
      · exact ⟨by simp [DLConcept.astSize_eq3, DLConcept.astSize_eq7, A1],
          (hbnd.treeAll_size d (by omega) _).1.trans
            (by
              simp [DLConcept.astSize_eq3, DLConcept.astSize_eq4,
              DLConcept.astSize_eq8, DLConcept.imp_def, A2]; omega)⟩
      · exact ⟨by simp [DLConcept.astSize_eq3, DLConcept.astSize_eq4, DLConcept.astSize_eq7, A1],
          (hbnd.treeAll_size d (by omega) _).1.trans
            (by
              simp [DLConcept.astSize_eq3, DLConcept.astSize_eq4,
              DLConcept.astSize_eq8, DLConcept.imp_def, A2]; omega)⟩
      · exact ⟨by simp [DLConcept.astSize_eq3, DLConcept.astSize_eq7, A1],
          (hbnd.treeAll_size (B + t) (by omega) _).1.trans
            (by
              simp [DLConcept.astSize_eq3, A2]; omega)⟩
      · exact ⟨by simp [DLConcept.astSize_eq3, DLConcept.astSize_eq4, DLConcept.astSize_eq7, A1],
          (hbnd.treeAll_size (B + t) (by omega) _).1.trans
            (by
              simp [DLConcept.astSize_eq3, DLConcept.astSize_eq4, A2]; omega)⟩
    · simp only [atmLeafGCIs_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_flatMap, List.mem_range] at hg
      rcases hg with (rfl | rfl | rfl | rfl | rfl) | ⟨i, _, s, _, rfl | rfl | rfl | rfl⟩
      · simp [DLConcept.astSize_eq3, DLConcept.astSize_eq4, DLConcept.astSize_eq7, A1, A2]
      · simp [DLConcept.astSize_eq3, DLConcept.astSize_eq7, A1, A2]
      · simp [DLConcept.astSize_eq3, DLConcept.astSize_eq4, DLConcept.astSize_eq7, A1, A2]
      · simp only [DLConcept.astSize_eq3, DLConcept.astSize_eq4,
          DLConcept.astSize_eq7, DLConcept.astSize_eq8]; constructor
        · dsimp only [A1]; nlinarith
        · omega
      · simp only [DLConcept.astSize_eq3, DLConcept.astSize_eq4,
          DLConcept.astSize_eq7, DLConcept.astSize_eq8]; constructor
        · dsimp only [A1]; nlinarith
        · omega
      · have ht := hTM_sz i; have hb := DLConcept.astSize_dlBitLit_le dCurBit (symBit s false)
        simp only [DLConcept.astSize_eq3, DLConcept.astSize_eq4,
          DLConcept.astSize_eq7] at hb ⊢; dsimp only [A1, A2]; constructor <;> nlinarith
      · have ht := hTM_sz i; have hb := DLConcept.astSize_dlBitLit_le dCurBit (symBit s true)
        simp only [DLConcept.astSize_eq3, DLConcept.astSize_eq7] at hb ⊢; dsimp only [A1,
          A2]; constructor <;> nlinarith
      · have ht := hTM_sz i; have hb := DLConcept.astSize_dlBitLit_le dExpBit (symBit s false)
        simp only [DLConcept.astSize_eq3, DLConcept.astSize_eq4,
          DLConcept.astSize_eq7] at hb ⊢; dsimp only [A1, A2]; constructor <;> nlinarith
      · have ht := hTM_sz i; have hb := DLConcept.astSize_dlBitLit_le dExpBit (symBit s true)
        simp only [DLConcept.astSize_eq3, DLConcept.astSize_eq7] at hb ⊢; dsimp only [A1,
          A2]; constructor <;> nlinarith
    · simp only [atmHeadUpdGCIs_def, List.mem_flatMap, List.mem_range, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false] at hg
      obtain ⟨_, _, (rfl | rfl) | ⟨_, _, hlist⟩⟩ := hg
      · simp [DLConcept.astSize_eq3, A1, A2]
      · simp [DLConcept.astSize_eq3, A1, A2]
      · rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp [DLConcept.astSize_eq3, DLConcept.astSize_eq7, A1, A2]
        · simp [DLConcept.astSize_eq3, DLConcept.astSize_eq4, DLConcept.astSize_eq7, A1, A2]
        · simp [DLConcept.astSize_eq3, DLConcept.astSize_eq4, DLConcept.astSize_eq7, A1, A2]
        · simp [DLConcept.astSize_eq3, DLConcept.astSize_eq4, DLConcept.astSize_eq7, A1, A2]
        · simp [DLConcept.astSize_eq3, DLConcept.astSize_eq4, DLConcept.astSize_eq7, A1, A2]
        · simp [DLConcept.astSize_eq3, DLConcept.astSize_eq4, DLConcept.astSize_eq7, A1, A2]
        · simp [DLConcept.astSize_eq3, DLConcept.astSize_eq7, A1, A2]
        · simp [DLConcept.astSize_eq3, DLConcept.astSize_eq4, DLConcept.astSize_eq7, A1, A2]
        · simp [DLConcept.astSize_eq3, DLConcept.astSize_eq4, DLConcept.astSize_eq7, A1, A2]
        · simp [DLConcept.astSize_eq3, DLConcept.astSize_eq4, DLConcept.astSize_eq7, A1, A2]
        · simp [DLConcept.astSize_eq3, DLConcept.astSize_eq4, DLConcept.astSize_eq7, A1, A2]
        · simp [DLConcept.astSize_eq3, DLConcept.astSize_eq4, DLConcept.astSize_eq7, A1, A2]
        · simp [DLConcept.astSize_eq3, DLConcept.astSize_eq4, DLConcept.astSize_eq7, A1, A2]
        · simp [DLConcept.astSize_eq3, DLConcept.astSize_eq4, DLConcept.astSize_eq7, A1, A2]
        · simp [DLConcept.astSize_eq3, DLConcept.astSize_eq4, DLConcept.astSize_eq7, A1, A2]
        · simp [DLConcept.astSize_eq3, DLConcept.astSize_eq4, DLConcept.astSize_eq7, A1, A2]
        · exact ⟨by simp [DLConcept.astSize_eq3, DLConcept.astSize_eq7, A1],
            (hbnd.stepAll_size _).1.trans (by
              simp [DLConcept.astSize_eq3, A2]; omega)⟩
        · exact ⟨by simp [DLConcept.astSize_eq3, DLConcept.astSize_eq4, DLConcept.astSize_eq7, A1],
            (hbnd.stepAll_size _).1.trans (by
              simp [DLConcept.astSize_eq3, DLConcept.astSize_eq4, A2]; omega)⟩
        · exact ⟨by simp [DLConcept.astSize_eq3, DLConcept.astSize_eq7, DLConcept.astSize_eq8, A1],
            (hbnd.stepAll_size _).1.trans (by
              simp [DLConcept.astSize_eq3, A2]; omega)⟩
        · exact ⟨by simp [DLConcept.astSize_eq3, DLConcept.astSize_eq4,
            DLConcept.astSize_eq7, DLConcept.astSize_eq8, A1],
            (hbnd.stepAll_size _).1.trans (by
              simp [DLConcept.astSize_eq3, DLConcept.astSize_eq4, A2]; omega)⟩
    · simp only [atmModeGCIs_def, List.mem_flatMap, List.mem_range] at hg
      obtain ⟨q, _, hif⟩ := hg
      split_ifs at hif
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map, List.mem_range] at hif
        rcases hif with (rfl | rfl) | ⟨_, _, rfl⟩
        · simp [DLConcept.astSize_eq3, DLConcept.astSize_eq7, A1, A2]
        · refine ⟨by simp [DLConcept.astSize_eq3, DLConcept.astSize_eq7, A1], ?_⟩
          simp only [DLConcept.astSize_eq7]
          have hf := (hbnd.stepEx_size (.and (.atom dCfg)
            (.and (.atom (dState q)) (.atom (dExec false))))).1
          have ht := (hbnd.stepEx_size (.and (.atom dCfg)
            (.and (.atom (dState q)) (.atom (dExec true))))).1
          simp only [DLConcept.astSize_eq3, DLConcept.astSize_eq7] at hf ht; dsimp only [A2]; omega
        · exact ⟨by simp [DLConcept.astSize_eq3, DLConcept.astSize_eq7, A1],
            (hbnd.stepAll_size _).1.trans (by
              simp [DLConcept.astSize_eq3, A2]; omega)⟩
      · simp only [List.mem_singleton] at hif; subst hif
        simp [DLConcept.astSize_eq3, DLConcept.astSize_eq7, DLConcept.astSize_eq8, A1, A2]
    · simp only [atmRowGCIs_def, List.mem_flatMap] at hg
      obtain ⟨row, _, hr⟩ := hg
      simp only [List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_range,
        List.not_mem_nil, or_false] at hr
      rcases hr with (rfl | (rfl | ⟨_, _, rfl | rfl⟩)) | (rfl | ⟨_, _, rfl | rfl⟩)
      · have h := DLConcept.astSize_bigAnd_le (k := 1) (cs :=
          [.atom dCfg, .atom (dState row.q), .atom (dOut row.out), .atom (dCurInSym row.inSym)] ++
          (List.range tbl.kT).map fun i => .atom (dReadSym i (row.wReads.getD i 0))) (by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_map, List.mem_range]
          rintro _ ((rfl | rfl | rfl | rfl) | ⟨_, _, rfl⟩) <;> simp [DLConcept.astSize_eq3])
        simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
          List.length_range] at h
        dsimp only [A1, A2]; simp only [DLConcept.astSize_eq3]
        constructor <;> nlinarith
      · refine ⟨by simp [DLConcept.astSize_eq3, DLConcept.astSize_eq7, A1], ?_⟩
        simp only [DLConcept.astSize_eq3, DLConcept.astSize_eq7]
        have h := (hbnd.stepEx_size (.and (.atom dCfg)
          (.and (.atom (dState (row.nextQ false)))
            (.and (.atom (dOut (row.nextOut false))) (.atom dFresh))))).1
        simp only [DLConcept.astSize_eq3, DLConcept.astSize_eq7] at h; dsimp only [A2]; omega
      · simp [DLConcept.astSize_eq3, DLConcept.astSize_eq7, A1, A2]
      · simp [DLConcept.astSize_eq3, DLConcept.astSize_eq7, A1, A2]
      · refine ⟨by simp [DLConcept.astSize_eq3, DLConcept.astSize_eq7, A1], ?_⟩
        simp only [DLConcept.astSize_eq3, DLConcept.astSize_eq7]
        have h := (hbnd.stepEx_size (.and (.atom dCfg)
          (.and (.atom (dState (row.nextQ true)))
            (.and (.atom (dOut (row.nextOut true))) (.atom dFresh))))).1
        simp only [DLConcept.astSize_eq3, DLConcept.astSize_eq7] at h; dsimp only [A2]; omega
      · simp [DLConcept.astSize_eq3, DLConcept.astSize_eq7, A1, A2]
      · simp [DLConcept.astSize_eq3, DLConcept.astSize_eq7, A1, A2]
  · have h1 : (atmInitGCIs tbl B).length ≤ 8 + tbl.kT * B := by
      dsimp only [atmInitGCIs_def]; simp only [List.length_append, List.length_cons,
        List.length_nil]
      have hsub : ((List.range tbl.kT).flatMap fun i => (List.range B).map fun j =>
          ((.and (.atom dCfg) (.atom dInitNode) : DLConcept),
            dlBitLit (dWorkHead B i j) (decide (j = 0)))).length ≤ tbl.kT * B :=
        (list_flatMap_length_le _ _ B fun _ _ => by simp).trans (by simp)
      omega
    have h2 : (atmInputGCIs n mod).length ≤ (n + 2) * 10 := by
      dsimp only [atmInputGCIs_def]; simp only [List.length_append]
      have ha : ((List.range (n + 2)).flatMap fun m =>
          (List.range 3).flatMap fun s =>
            [ ((.and (.atom dCfg) (.atom (cInSym m s)) : DLConcept),
                mod.stepAll (.atom (cInSym m s))),
              ((.and (.atom dCfg) (.and (.atom (dInPos m)) (.atom (cInSym m s))) : DLConcept),
                .atom (dCurInSym s)) ]).length ≤ (n + 2) * 6 :=
        (list_flatMap_length_le _ _ 6 fun m _ =>
          (list_flatMap_length_le _ _ 2 fun _ _ => by simp).trans (by simp)).trans (by simp)
      have hb : ((List.range (n + 2)).flatMap fun m =>
          [ ((.and (.atom dCfg) (.and (.atom dClone) (.atom (dInPos m))) : DLConcept),
              mod.stepAll (.atom (dInPos m))),
            (.and (.atom dCfg) (.and (.atom (dInPos m)) (.atom (dInMove 0))),
              mod.stepAll (.atom (dInPos (if m = 0 then 0 else m - 1)))),
            (.and (.atom dCfg) (.and (.atom (dInPos m)) (.atom (dInMove 1))),
              mod.stepAll (.atom (dInPos m))),
            (.and (.atom dCfg) (.and (.atom (dInPos m)) (.atom (dInMove 2))),
              mod.stepAll (.atom (dInPos (if m + 1 < n + 2 then m + 1 else n + 1)))) ]).length ≤
          (n + 2) * 4 :=
        (list_flatMap_length_le _ _ 4 fun _ _ => by simp).trans (by simp)
      omega
    have h3 : (atmReadGuessGCIs tbl).length = tbl.kT := by simp [atmReadGuessGCIs_def]
    have h4 : (atmTreeGenGCIs tbl B mod).length ≤ D * (7 + 2 * D + 6 * tbl.kT) := by
      dsimp only [atmTreeGenGCIs_def]
      refine (list_flatMap_length_le _ _ (7 + 2 * D + 6 * tbl.kT) fun d hd => ?_).trans
        (by simp [D, tapeBits])
      simp only [List.mem_range] at hd
      simp only [List.length_append, List.length_cons, List.length_nil]
      have ha : ((List.range d).flatMap fun j =>
          [ ((.and (.atom (dLevel d)) (.atom (dAddrBit j)) : DLConcept),
              mod.treeAll d (.atom (dAddrBit j))),
            (.and (.atom (dLevel d)) (.neg (.atom (dAddrBit j))),
              mod.treeAll d (.neg (.atom (dAddrBit j)))) ]).length ≤ d * 2 :=
        (list_flatMap_length_le _ _ 2 fun _ _ => by simp).trans (by simp)
      have hb : ((List.range tbl.kT).flatMap fun i =>
          (List.range 3).flatMap fun s =>
            [ ((.and (.atom (dLevel d)) (.atom (dReadSym i s)) : DLConcept),
                mod.treeAll d (.atom (dReadSym i s))),
              (.and (.atom (dLevel d)) (.atom (dWriteSym i s)),
                mod.treeAll d (.atom (dWriteSym i s))) ]).length ≤ tbl.kT * 6 :=
        (list_flatMap_length_le _ _ 6 fun _ _ =>
          (list_flatMap_length_le _ _ 2 fun _ _ => by simp).trans (by simp)).trans (by simp)
      omega
    have h5 : (atmHeadMatchGCIs tbl B mod).length ≤
        tbl.kT * (1 + B * (2 * B + 5) + 2 * (tapeBits + 1)) := by
      dsimp only [atmHeadMatchGCIs_def]
      refine (list_flatMap_length_le _ _ (1 + B * (2 * B + 5) + 2 * (tapeBits + 1))
        fun i _ => ?_).trans (by simp)
      simp only [List.length_append, List.length_cons, List.length_nil]
      have ha : ((List.range B).flatMap fun d =>
          ((List.range B).flatMap fun j =>
            if d < j then
              [ ((.and (.atom (dLevel d)) (.atom (dWorkHead B i j)) : DLConcept),
                  mod.treeAll d (.atom (dWorkHead B i j))),
                (.and (.atom (dLevel d)) (.neg (.atom (dWorkHead B i j))),
                  mod.treeAll d (.neg (.atom (dWorkHead B i j)))) ]
            else []) ++
          [ (.and (.atom (dLevel d)) (.and (.atom (dHeadMatch B i d)) (.atom (dWorkHead B i d))),
              mod.treeAll d (.imp (.atom (dAddrBit d)) (.atom (dHeadMatch B i (d + 1))))),
            (.and (.atom (dLevel d))
              (.and (.atom (dHeadMatch B i d)) (.neg (.atom (dWorkHead B i d)))),
              mod.treeAll d (.imp (.neg (.atom (dAddrBit d))) (.atom (dHeadMatch B i (d + 1))))),
            (.and (.atom (dLevel d)) (.neg (.atom (dHeadMatch B i d))),
              mod.treeAll d (.neg (.atom (dHeadMatch B i (d + 1))))),
            (.and (.atom (dLevel d)) (.atom (dWorkHead B i d)),
              mod.treeAll d (.imp (.neg (.atom (dAddrBit d)))
                (.neg (.atom (dHeadMatch B i (d + 1)))))),
            (.and (.atom (dLevel d)) (.neg (.atom (dWorkHead B i d))),
              mod.treeAll d (.imp (.atom (dAddrBit d))
                (.neg (.atom (dHeadMatch B i (d + 1)))))) ]).length ≤ B * (2 * B + 5) := by
        refine (list_flatMap_length_le _ _ (2 * B + 5) fun d _ => ?_).trans (by simp)
        simp only [List.length_append, List.length_cons, List.length_nil]
        have h1 : ((List.range B).flatMap fun j =>
            if d < j then
              [ ((.and (.atom (dLevel d)) (.atom (dWorkHead B i j)) : DLConcept),
                  mod.treeAll d (.atom (dWorkHead B i j))),
                (.and (.atom (dLevel d)) (.neg (.atom (dWorkHead B i j))),
                  mod.treeAll d (.neg (.atom (dWorkHead B i j)))) ]
            else []).length ≤ B * 2 :=
          (list_flatMap_length_le _ _ 2 fun j _ => by split_ifs <;> simp).trans (by simp)
        omega
      have hb : ((List.range (tapeBits + 1)).flatMap fun t =>
          [ ((.and (.atom (dLevel (B + t))) (.atom (dHeadMatch B i B)) : DLConcept),
              mod.treeAll (B + t) (.atom (dHeadMatch B i B))),
            (.and (.atom (dLevel (B + t))) (.neg (.atom (dHeadMatch B i B))),
              mod.treeAll (B + t) (.neg (.atom (dHeadMatch B i B)))) ]).length ≤
          (tapeBits + 1) * 2 :=
        (list_flatMap_length_le _ _ 2 fun _ _ => by simp).trans (by simp)
      dsimp only [tapeBits] at hb
      omega
    have h6 : (atmLeafGCIs tbl B).length ≤ 5 + 12 * tbl.kT := by
      dsimp only [atmLeafGCIs_def]; simp only [List.length_append, List.length_cons,
        List.length_nil]
      have hsub : ((List.range tbl.kT).flatMap fun i =>
          (List.range 3).flatMap fun s =>
            [ ((.and (.atom (dLevel D)) (.and (.atom (dHeadMatch B i B))
                (.and (dlTapeMatch B tapeBits i)
                  (.and (.atom (dReadSym i s)) (.neg (.atom (dAddrBit (B + tapeBits))))))) :
                  DLConcept),
                dlBitLit dCurBit (symBit s false)),
              (.and (.atom (dLevel D)) (.and (.atom (dHeadMatch B i B))
                (.and (dlTapeMatch B tapeBits i)
                  (.and (.atom (dReadSym i s)) (.atom (dAddrBit (B + tapeBits)))))),
                dlBitLit dCurBit (symBit s true)),
              (.and (.atom (dLevel D)) (.and (.atom (dHeadMatch B i B))
                (.and (dlTapeMatch B tapeBits i)
                  (.and (.atom (dWriteSym i s)) (.neg (.atom (dAddrBit (B + tapeBits))))))),
                dlBitLit dExpBit (symBit s false)),
              (.and (.atom (dLevel D)) (.and (.atom (dHeadMatch B i B))
                (.and (dlTapeMatch B tapeBits i)
                  (.and (.atom (dWriteSym i s)) (.atom (dAddrBit (B + tapeBits)))))),
                dlBitLit dExpBit (symBit s true)) ]).length ≤ tbl.kT * 12 :=
        (list_flatMap_length_le _ _ 12 fun _ _ =>
          (list_flatMap_length_le _ _ 4 fun _ _ => by simp).trans (by simp)).trans (by simp)
      dsimp only [D, tapeBits] at hsub
      omega
    have h7 : (atmHeadUpdGCIs tbl B mod).length ≤ tbl.kT * (2 + 20 * B) := by
      dsimp only [atmHeadUpdGCIs_def]
      refine (list_flatMap_length_le _ _ (2 + 20 * B) fun i _ => ?_).trans (by simp)
      simp only [List.length_append, List.length_cons, List.length_nil]
      have hsub : ((List.range B).flatMap fun d =>
          [ ((.and (.atom dCfg) (.and (.atom (dWorkHead B i d)) (.atom (dCarry B i (d + 1)))) :
                DLConcept), .atom (dCarry B i d)),
            (.and (.atom dCfg) (.neg (.atom (dWorkHead B i d))), .neg (.atom (dCarry B i d))),
            (.and (.atom dCfg) (.neg (.atom (dCarry B i (d + 1)))), .neg (.atom (dCarry B i d))),
            (.and (.atom dCfg) (.and (.neg (.atom (dWorkHead B i d))) (.atom (dBorrow B i (d +
              1)))),
              .atom (dBorrow B i d)),
            (.and (.atom dCfg) (.atom (dWorkHead B i d)), .neg (.atom (dBorrow B i d))),
            (.and (.atom dCfg) (.neg (.atom (dBorrow B i (d + 1)))), .neg (.atom (dBorrow B i d))),
            (.and (.atom dCfg) (.and (.atom (dMove i 1)) (.atom (dWorkHead B i d))),
              .atom (dNextWorkHead B i d)),
            (.and (.atom dCfg) (.and (.atom (dMove i 1)) (.neg (.atom (dWorkHead B i d)))),
              .neg (.atom (dNextWorkHead B i d))),
            (.and (.atom dCfg) (.and (.atom (dMove i 2))
              (.and (.atom (dWorkHead B i d)) (.neg (.atom (dCarry B i (d + 1)))))),
              .atom (dNextWorkHead B i d)),
            (.and (.atom dCfg) (.and (.atom (dMove i 2))
              (.and (.neg (.atom (dWorkHead B i d))) (.atom (dCarry B i (d + 1))))),
              .atom (dNextWorkHead B i d)),
            (.and (.atom dCfg) (.and (.atom (dMove i 2))
              (.and (.atom (dWorkHead B i d)) (.atom (dCarry B i (d + 1))))),
              .neg (.atom (dNextWorkHead B i d))),
            (.and (.atom dCfg) (.and (.atom (dMove i 2))
              (.and (.neg (.atom (dWorkHead B i d))) (.neg (.atom (dCarry B i (d + 1)))))),
              .neg (.atom (dNextWorkHead B i d))),
            (.and (.atom dCfg) (.and (.atom (dMove i 0))
              (.and (.atom (dWorkHead B i d)) (.neg (.atom (dBorrow B i (d + 1)))))),
              .atom (dNextWorkHead B i d)),
            (.and (.atom dCfg) (.and (.atom (dMove i 0))
              (.and (.neg (.atom (dWorkHead B i d))) (.atom (dBorrow B i (d + 1))))),
              .atom (dNextWorkHead B i d)),
            (.and (.atom dCfg) (.and (.atom (dMove i 0))
              (.and (.atom (dWorkHead B i d)) (.atom (dBorrow B i (d + 1))))),
              .neg (.atom (dNextWorkHead B i d))),
            (.and (.atom dCfg) (.and (.atom (dMove i 0))
              (.and (.neg (.atom (dWorkHead B i d))) (.neg (.atom (dBorrow B i (d + 1)))))),
              .neg (.atom (dNextWorkHead B i d))),
            (.and (.atom dCfg) (.and (.atom dClone) (.atom (dWorkHead B i d))),
              mod.stepAll (.atom (dWorkHead B i d))),
            (.and (.atom dCfg) (.and (.atom dClone) (.neg (.atom (dWorkHead B i d)))),
              mod.stepAll (.neg (.atom (dWorkHead B i d)))),
            (.and (.atom dCfg) (.and (.or (.atom (dExec false)) (.atom (dExec true)))
              (.atom (dNextWorkHead B i d))),
              mod.stepAll (.atom (dWorkHead B i d))),
            (.and (.atom dCfg) (.and (.or (.atom (dExec false)) (.atom (dExec true)))
              (.neg (.atom (dNextWorkHead B i d)))),
              mod.stepAll (.neg (.atom (dWorkHead B i d)))) ]).length ≤ B * 20 :=
        (list_flatMap_length_le _ _ 20 fun _ _ => by simp).trans (by simp)
      omega
    have h8 : (atmModeGCIs tbl mod).length ≤ tbl.numStates * 5 := by
      dsimp only [atmModeGCIs_def]
      refine (list_flatMap_length_le _ _ 5 fun q _ => ?_).trans (by simp)
      split_ifs <;> simp
    have h9 : (atmRowGCIs tbl mod).length ≤ tbl.rows.length * (3 + 4 * tbl.kT) := by
      dsimp only [atmRowGCIs_def]
      refine list_flatMap_length_le _ _ (3 + 4 * tbl.kT) fun row _ => ?_
      simp only [List.length_cons, List.length_append, List.length_nil]
      have hf : ((List.range tbl.kT).flatMap fun i =>
          ([ (.and (.atom (dRow row.rowIdx)) (.atom (dExec false)),
              .atom (dWriteSym i ((row.wWrites false).getD i 0))),
            (.and (.atom (dRow row.rowIdx)) (.atom (dExec false)),
              .atom (dMove i ((row.wMoves false).getD i 1))) ] : List DLGCI)).length ≤
          tbl.kT * 2 :=
        (list_flatMap_length_le _ _ 2 fun _ _ => by simp).trans (by simp)
      have ht : ((List.range tbl.kT).flatMap fun i =>
          ([ (.and (.atom (dRow row.rowIdx)) (.atom (dExec true)),
              .atom (dWriteSym i ((row.wWrites true).getD i 0))),
            (.and (.atom (dRow row.rowIdx)) (.atom (dExec true)),
              .atom (dMove i ((row.wMoves true).getD i 1))) ] : List DLGCI)).length ≤
          tbl.kT * 2 :=
        (list_flatMap_length_le _ _ 2 fun _ _ => by simp).trans (by simp)
      omega
    dsimp only [atmDLGCIs_def]
    simp only [List.length_append]
    have hBD : B ≤ B + tapeBits + 2 := by omega
    have hDD : D ≤ B + tapeBits + 2 := by omega
    nlinarith

end Papers.arxiv_2203_09361
