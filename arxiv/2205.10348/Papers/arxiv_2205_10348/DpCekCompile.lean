module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Norman Danner, James S. Royer, "General
   Ramified Recurrence and Polynomial-time Completeness", arXiv:2205.10348,
   https://arxiv.org/abs/2205.10348. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2205_10348.DpCekStepNonVal
public import Papers.arxiv_2205_10348.DpCekStepValL

/-!
# Compiled DP-CEK Right-Frame Handler (`eDpStepValR`) and Full Step (`eDpCekStep`)

This module compiles the `.val`-control transitions for right-half continuation frames
(`.apInj`, `.apPair1`, `.apPair2`, `.foldFinish`, `.foldStore`, `.foldExit`) into `eDpStepValR`
and assembles the complete single-step sequential `RS₁⁻` transition function `eDpCekStep`.

## Main definitions
- `eDpStepValR`, `eDpCekStep`.

## Main results
- `seq_eDpStepValR`, `hasTypeRS1_eDpStepValR`, `evalVal_eDpStepValR`.
- `seq_eDpCekStep`, `hasTypeRS1_eDpCekStep`, `evalVal_eDpCekStep_some`,
  `evalVal_eDpCekStep_final`.
-/

public section

namespace Papers.arxiv_2205_10348

/-! ### Compiled Sub-Step 5: `.val` with Right Frames (`eDpStepValR`) -/

/-- Compiled `.val` + right-frame (`apInj`, `apPair1`, `apPair2`, `foldFinish`, `foldStore`,
`foldExit`) handler. -/
@[expose] def eDpStepValR (tbl : DpTables) : Expr :=
  let E := tbl.exprs.length - 1
  let F := tbl.folds.length - 1
  let P := tbl.polys.length - 1
  let kTail := Expr.proj false (.var 6)
  .lam 0 (.case eDpCtrl 1 eDpSt 2 (.case (.var 2)
    3 (.case (.destrS (polyList (tyDpFrame E F P)) eDpKont)
      5 eDpSt
      6 (.case (.proj true (.var 6))
        10 eDpSt
        11 (.case (.var 11)
          12 (.case (.var 12)
            14 (eCaseFinS P 99 (.proj false (.var 14)) fun i ↦
                match tbl.polys[i.val]? with
                | some (.sum F₁ F₂, γ) =>
                  let sE := eStringLitS (NormTy.sum (F₁.applyNorm γ) (F₂.applyNorm γ)).encodeBits
                  .case (.proj true (.var 14))
                    20 (eMkDpState (eConsS tyVertex (eVertInj1S sE (.var 3)) eDpHeap)
                        (eCtrlVal E F P (.app (eLenS tyVertex) (.pair eDpB eDpHeap)))
                        eDpEnv kTail eDpMemos)
                    21 (eMkDpState (eConsS tyVertex (eVertInj2S sE (.var 3)) eDpHeap)
                        (eCtrlVal E F P (.app (eLenS tyVertex) (.pair eDpB eDpHeap)))
                        eDpEnv kTail eDpMemos)
                | _ => eDpSt)
            15 (.case (.var 15)
              16 (eCaseFinS P 99 (.proj true (.proj false (.var 16))) fun i ↦
                  match tbl.polys[i.val]? with
                  | some (.prod _ F₂, γ) =>
                    eMkDpState eDpHeap
                      (eCtrlApplyP E F P (.proj true (.var 16))
                        (eValFinS P (idxOfPoly tbl.polys (F₂, γ)))
                        (.proj false (.proj false (.var 16))))
                      eDpEnv
                      (eConsS (tyDpFrame E F P)
                        (eFrApPair2 E F P (.proj true (.proj false (.var 16))) (.var 3)) kTail)
                      eDpMemos
                  | _ => eDpSt)
              17 (eCaseFinS P 99 (.proj true (.var 17)) fun i ↦
                  match tbl.polys[i.val]? with
                  | some (.prod F₁ F₂, γ) =>
                    let sE := eStringLitS (NormTy.prod (F₁.applyNorm γ) (F₂.applyNorm γ)).encodeBits
                    eMkDpState
                      (eConsS tyVertex (eVertPairS sE (.proj false (.var 17)) (.var 3)) eDpHeap)
                      (eCtrlVal E F P (.app (eLenS tyVertex) (.pair eDpB eDpHeap)))
                      eDpEnv kTail eDpMemos
                  | _ => eDpSt)))
          13 (.case (.var 13)
            18 (eCaseFinS F 99 (.proj true (.var 18)) fun i ↦
                match tbl.folds[i.val]? with
                | some fd =>
                  eMkDpState eDpHeap
                    (eCtrlExpr E F P (idxOfExpr tbl.exprs fd.body))
                    (eConsS (.prod tyNat tyNat)
                      (.pair (eNumeralS (idxOfVar tbl.vars fd.z)) (.var 3)) eDpEnv)
                    (eConsS (tyDpFrame E F P) (eFrFoldStore E F P (.proj false (.var 18))) kTail)
                    eDpMemos
                | none => eDpSt)
            19 (.case (.var 19)
              22 (.case (.destrS (polyList tyDpMemo) eDpMemos)
                24 eDpSt
                25 (eMkDpState eDpHeap (eCtrlVal E F P (.var 3))
                    (.app (eTailS (.prod tyNat tyNat)) eDpEnv) kTail
                    (eConsS tyDpMemo
                      (eConsS (.prod tyNat tyNat) (.pair (.var 22) (.var 3)) (.proj true (.var 25)))
                      (.proj false (.var 25)))))
              23 (eMkDpState eDpHeap (eCtrlVal E F P (.var 3)) eDpEnv kTail
                  (.app (eTailS tyDpMemo) eDpMemos)))))))
    4 eDpSt))

/-- `eDpStepValR tbl` has sequential folds after erasure. -/
theorem seq_eDpStepValR (tbl : DpTables) :
    (eDpStepValR tbl).eraseRS1.allFoldsSequential = true := by
  simp only [eDpStepValR, seq_eDpCtrl, seq_eDpSt, seq_eDpKont, seq_eDpHeap, seq_eDpEnv,
    seq_eDpMemos, seq_eMkDpState, seq_eCtrlVal, seq_eConsS_eq, Expr.eraseRS1_var,
    Expr.eraseRS1_lam, Expr.eraseRS1_app, Expr.eraseRS1_pair, Expr.eraseRS1_proj,
    Expr.eraseRS1_case, Expr.eraseRS1_destrS, Expr.allFoldsSequential_var,
    Expr.allFoldsSequential_lam, Expr.allFoldsSequential_app, Expr.allFoldsSequential_pair,
    Expr.allFoldsSequential_proj, Expr.allFoldsSequential_case, Expr.allFoldsSequential_destr,
    Bool.and_eq_true, seq_eTailS, true_and, and_true]
  refine ⟨⟨seq_eCaseFinS _ 99 rfl fun i ↦ ?_, ⟨seq_eCaseFinS _ 99 rfl fun i ↦ ?_,
      seq_eCaseFinS _ 99 rfl fun i ↦ ?_⟩⟩, seq_eCaseFinS _ 99 rfl fun i ↦ ?_⟩
  · cases tbl.polys[i.val]? with
    | none => rfl
    | some p =>
      rcases p with ⟨G, γ⟩
      cases G <;>
        simp [seq_eStringLitS, seq_eLenS]
  · cases tbl.polys[i.val]? with
    | none => rfl
    | some p =>
      rcases p with ⟨G, γ⟩
      cases G <;>
        simp [seq_eValFinS]
  · cases tbl.polys[i.val]? with
    | none => rfl
    | some p =>
      rcases p with ⟨G, γ⟩
      cases G <;>
        simp [seq_eStringLitS, seq_eLenS]
  · cases tbl.folds[i.val]? with
    | none => rfl
    | some fd =>
      simp [seq_eNumeralS]

private theorem hasTypeRS1_eDpApInjBr (tbl : DpTables) (p : Option (PolyF × NormTy)) {Γ' : Ctx RTy}
    (h0 : Γ'.lookup 0 = some (.prod (.normMu polyNat)
      (safeTy (tyDpState (tbl.exprs.length - 1) (tbl.folds.length - 1) (tbl.polys.length - 1)))))
    (h3 : Γ'.lookup 3 = some (safeTy tyNat))
    (h6 : Γ'.lookup 6 = some (.prod
      (safeTy (tyDpFrame (tbl.exprs.length - 1) (tbl.folds.length - 1) (tbl.polys.length - 1)))
      (safeTy (tyDpKont (tbl.exprs.length - 1) (tbl.folds.length - 1) (tbl.polys.length - 1)))))
    (h14 : Γ'.lookup 14 = some (safeTy (.prod tyBool (tyFin (tbl.polys.length - 1))))) :
    let E := tbl.exprs.length - 1
    let F := tbl.folds.length - 1
    let P := tbl.polys.length - 1
    HasTypeRS1 Γ' (match p with
      | some (.sum F₁ F₂, γ) =>
        let sE := eStringLitS (NormTy.sum (F₁.applyNorm γ) (F₂.applyNorm γ)).encodeBits
        .case (.proj true (.var 14))
          20 (eMkDpState (eConsS tyVertex (eVertInj1S sE (.var 3)) eDpHeap)
              (eCtrlVal E F P (.app (eLenS tyVertex) (.pair eDpB eDpHeap)))
              eDpEnv (.proj false (.var 6)) eDpMemos)
          21 (eMkDpState (eConsS tyVertex (eVertInj2S sE (.var 3)) eDpHeap)
              (eCtrlVal E F P (.app (eLenS tyVertex) (.pair eDpB eDpHeap)))
              eDpEnv (.proj false (.var 6)) eDpMemos)
      | _ => eDpSt) (.ground (safeTy (tyDpState E F P))) := by
  intro E F P
  cases p with
  | none => exact (hasTypeRS1_eDpProj (E := E) (F := F) (P := P) h0).2.1
  | some q =>
    rcases q with ⟨G, γ⟩
    cases G with
    | sum F₁ F₂ =>
      refine .case (Or.inr (by simp)) (.proj (b := true)
        (hasTypeRS1_var_safe (.prod tyBool (tyFin P)) rfl h14 (by simp [NormTy.isInhabited])))
        ?_ ?_
      · let Γ₂₀ := Γ'.extend 20 (safeTy .unit)
        change HasTypeRS1 Γ₂₀ _ _
        have hP20 := hasTypeRS1_eDpProj (Γ := Γ₂₀) (E := E) (F := F) (P := P)
          (by simp [Γ₂₀, h0, E, F, P])
        exact hasTypeRS1_eMkDpState
          (hasTypeRS1_eConsS isInhabited_tyVertex
            (hasTypeRS1_eVertInj1S (hasTypeRS1_eStringLitS Γ₂₀ _)
              (hasTypeRS1_var_safe tyNat rfl (by simp [Γ₂₀, h3])
                isInhabited_tyNat)) hP20.2.2.1)
          (hasTypeRS1_injS (b := false) (isInhabited_tyFin E) (isInhabited_tyDpCtrlT1 F P)
            (hasTypeRS1_injS (b := true) isInhabited_tyNat (isInhabited_tyDpCtrlT2 F P)
              (.app (hasTypeRS1_eLenS isInhabited_tyVertex Γ₂₀) (.pair hP20.1 hP20.2.2.1))))
          hP20.2.2.2.2.1 (.proj (b := false)
            (hasTypeRS1_var_safe (.prod (tyDpFrame E F P) (tyDpKont E F P)) rfl
              (by simp [Γ₂₀, h6, E, F, P, safeTy_prod])
              (by simp [NormTy.isInhabited, isInhabited_tyDpFrame])))
          hP20.2.2.2.2.2.2
      · let Γ₂₁ := Γ'.extend 21 (safeTy .unit)
        change HasTypeRS1 Γ₂₁ _ _
        have hP21 := hasTypeRS1_eDpProj (Γ := Γ₂₁) (E := E) (F := F) (P := P)
          (by simp [Γ₂₁, h0, E, F, P])
        exact hasTypeRS1_eMkDpState
          (hasTypeRS1_eConsS isInhabited_tyVertex
            (hasTypeRS1_eVertInj2S (hasTypeRS1_eStringLitS Γ₂₁ _)
              (hasTypeRS1_var_safe tyNat rfl (by simp [Γ₂₁, h3])
                isInhabited_tyNat)) hP21.2.2.1)
          (hasTypeRS1_injS (b := false) (isInhabited_tyFin E) (isInhabited_tyDpCtrlT1 F P)
            (hasTypeRS1_injS (b := true) isInhabited_tyNat (isInhabited_tyDpCtrlT2 F P)
              (.app (hasTypeRS1_eLenS isInhabited_tyVertex Γ₂₁) (.pair hP21.1 hP21.2.2.1))))
          hP21.2.2.2.2.1 (.proj (b := false)
            (hasTypeRS1_var_safe (.prod (tyDpFrame E F P) (tyDpKont E F P)) rfl
              (by simp [Γ₂₁, h6, E, F, P, safeTy_prod])
              (by simp [NormTy.isInhabited, isInhabited_tyDpFrame])))
          hP21.2.2.2.2.2.2
    | _ => exact (hasTypeRS1_eDpProj (E := E) (F := F) (P := P) h0).2.1

private theorem hasTypeRS1_eDpApPair1Br (tbl : DpTables) (p : Option (PolyF × NormTy))
    {Γ' : Ctx RTy}
    (h0 : Γ'.lookup 0 = some (.prod (.normMu polyNat)
      (safeTy (tyDpState (tbl.exprs.length - 1) (tbl.folds.length - 1) (tbl.polys.length - 1)))))
    (h3 : Γ'.lookup 3 = some (safeTy tyNat))
    (h6 : Γ'.lookup 6 = some (.prod
      (safeTy (tyDpFrame (tbl.exprs.length - 1) (tbl.folds.length - 1) (tbl.polys.length - 1)))
      (safeTy (tyDpKont (tbl.exprs.length - 1) (tbl.folds.length - 1) (tbl.polys.length - 1)))))
    (h16 : Γ'.lookup 16 = some (safeTy (.prod (tyFin (tbl.folds.length - 1))
      (.prod (tyFin (tbl.polys.length - 1)) tyNat)))) :
    let E := tbl.exprs.length - 1
    let F := tbl.folds.length - 1
    let P := tbl.polys.length - 1
    HasTypeRS1 Γ' (match p with
      | some (.prod _ F₂, γ) =>
        eMkDpState eDpHeap
          (eCtrlApplyP E F P (.proj true (.var 16)) (eValFinS P (idxOfPoly tbl.polys (F₂, γ)))
            (.proj false (.proj false (.var 16))))
          eDpEnv
          (eConsS (tyDpFrame E F P)
            (eFrApPair2 E F P (.proj true (.proj false (.var 16))) (.var 3)) (.proj false (.var 6)))
          eDpMemos
      | _ => eDpSt) (.ground (safeTy (tyDpState E F P))) := by
  intro E F P
  have hP := hasTypeRS1_eDpProj (Γ := Γ') (E := E) (F := F) (P := P) h0
  cases p with
  | none => exact hP.2.1
  | some q =>
    rcases q with ⟨G, γ⟩
    cases G with
    | prod F₁ F₂ =>
      have hv16 : HasTypeRS1 Γ' (.var 16)
          (.ground (.prod (safeTy (tyFin F)) (.prod (safeTy (tyFin P)) (safeTy tyNat)))) :=
        hasTypeRS1_var_safe (.prod (tyFin F) (.prod (tyFin P) tyNat)) rfl h16
          (by simp [NormTy.isInhabited])
      exact hasTypeRS1_eMkDpState hP.2.2.1
        (hasTypeRS1_injS (b := false) (isInhabited_tyFin E) (isInhabited_tyDpCtrlT1 F P)
          (hasTypeRS1_injS (b := false) isInhabited_tyNat (isInhabited_tyDpCtrlT2 F P)
            (hasTypeRS1_injS (b := false) (by simp [NormTy.isInhabited])
              (by simp [NormTy.isInhabited])
              (.pair (.proj (b := true) hv16)
                (.pair (hasTypeRS1_eValFinS P _ Γ')
                  (.proj (b := false) (.proj (b := false) hv16)))))))
        hP.2.2.2.2.1
        (hasTypeRS1_eConsS (isInhabited_tyDpFrame E F P)
          (hasTypeRS1_injS (b := false) (isInhabited_tyDpFrameL E) (isInhabited_tyDpFrameR F P)
            (hasTypeRS1_injS (b := true) (isInhabited_tyDpFrameRL F P) (isInhabited_tyDpFrameRR F)
              (hasTypeRS1_injS (b := false) (by simp [NormTy.isInhabited])
                (isInhabited_tyDpFrameRLR F P)
                (hasTypeRS1_injS (b := false) (by simp [NormTy.isInhabited])
                  (by simp [NormTy.isInhabited])
                  (.pair (.proj (b := true) (.proj (b := false) hv16))
                    (hasTypeRS1_var_safe tyNat rfl h3 isInhabited_tyNat))))))
          (.proj (b := false)
            (hasTypeRS1_var_safe (.prod (tyDpFrame E F P) (tyDpKont E F P)) rfl h6
              (by simp [NormTy.isInhabited, isInhabited_tyDpFrame]))))
        hP.2.2.2.2.2.2
    | _ => exact hP.2.1

private theorem hasTypeRS1_eDpApPair2Br (tbl : DpTables) (p : Option (PolyF × NormTy))
    {Γ' : Ctx RTy}
    (h0 : Γ'.lookup 0 = some (.prod (.normMu polyNat)
      (safeTy (tyDpState (tbl.exprs.length - 1) (tbl.folds.length - 1) (tbl.polys.length - 1)))))
    (h3 : Γ'.lookup 3 = some (safeTy tyNat))
    (h6 : Γ'.lookup 6 = some (.prod
      (safeTy (tyDpFrame (tbl.exprs.length - 1) (tbl.folds.length - 1) (tbl.polys.length - 1)))
      (safeTy (tyDpKont (tbl.exprs.length - 1) (tbl.folds.length - 1) (tbl.polys.length - 1)))))
    (h17 : Γ'.lookup 17 = some (safeTy (.prod (tyFin (tbl.polys.length - 1)) tyNat))) :
    let E := tbl.exprs.length - 1
    let F := tbl.folds.length - 1
    let P := tbl.polys.length - 1
    HasTypeRS1 Γ' (match p with
      | some (.prod F₁ F₂, γ) =>
        let sE := eStringLitS (NormTy.prod (F₁.applyNorm γ) (F₂.applyNorm γ)).encodeBits
        eMkDpState (eConsS tyVertex (eVertPairS sE (.proj false (.var 17)) (.var 3)) eDpHeap)
          (eCtrlVal E F P (.app (eLenS tyVertex) (.pair eDpB eDpHeap)))
          eDpEnv (.proj false (.var 6)) eDpMemos
      | _ => eDpSt) (.ground (safeTy (tyDpState E F P))) := by
  intro E F P
  have hP := hasTypeRS1_eDpProj (Γ := Γ') (E := E) (F := F) (P := P) h0
  cases p with
  | none => exact hP.2.1
  | some q =>
    rcases q with ⟨G, γ⟩
    cases G with
    | prod F₁ F₂ =>
      have hv17 : HasTypeRS1 Γ' (.var 17) (.ground (.prod (safeTy (tyFin P)) (safeTy tyNat))) :=
        hasTypeRS1_var_safe (.prod (tyFin P) tyNat) rfl h17 (by simp [NormTy.isInhabited])
      exact hasTypeRS1_eMkDpState
        (hasTypeRS1_eConsS isInhabited_tyVertex
          (hasTypeRS1_eVertPairS (hasTypeRS1_eStringLitS Γ' _)
            (.proj (b := false) hv17)
            (hasTypeRS1_var_safe tyNat rfl h3 isInhabited_tyNat)) hP.2.2.1)
        (hasTypeRS1_injS (b := false) (isInhabited_tyFin E) (isInhabited_tyDpCtrlT1 F P)
          (hasTypeRS1_injS (b := true) isInhabited_tyNat (isInhabited_tyDpCtrlT2 F P)
            (.app (hasTypeRS1_eLenS isInhabited_tyVertex Γ') (.pair hP.1 hP.2.2.1))))
        hP.2.2.2.2.1
        (.proj (b := false)
          (hasTypeRS1_var_safe (.prod (tyDpFrame E F P) (tyDpKont E F P)) rfl h6
            (by simp [NormTy.isInhabited, isInhabited_tyDpFrame]))) hP.2.2.2.2.2.2
    | _ => exact hP.2.1

private theorem hasTypeRS1_eDpFoldFinishBr (tbl : DpTables) (fo : Option FoldDesc) {Γ' : Ctx RTy}
    (h0 : Γ'.lookup 0 = some (.prod (.normMu polyNat)
      (safeTy (tyDpState (tbl.exprs.length - 1) (tbl.folds.length - 1) (tbl.polys.length - 1)))))
    (h3 : Γ'.lookup 3 = some (safeTy tyNat))
    (h6 : Γ'.lookup 6 = some (.prod
      (safeTy (tyDpFrame (tbl.exprs.length - 1) (tbl.folds.length - 1) (tbl.polys.length - 1)))
      (safeTy (tyDpKont (tbl.exprs.length - 1) (tbl.folds.length - 1) (tbl.polys.length - 1)))))
    (h18 : Γ'.lookup 18 = some (safeTy (.prod (tyFin (tbl.folds.length - 1)) tyNat))) :
    let E := tbl.exprs.length - 1
    let F := tbl.folds.length - 1
    let P := tbl.polys.length - 1
    HasTypeRS1 Γ' (match fo with
      | some fd =>
        eMkDpState eDpHeap (eCtrlExpr E F P (idxOfExpr tbl.exprs fd.body))
          (eConsS (.prod tyNat tyNat)
            (.pair (eNumeralS (idxOfVar tbl.vars fd.z)) (.var 3)) eDpEnv)
          (eConsS (tyDpFrame E F P) (eFrFoldStore E F P (.proj false (.var 18)))
            (.proj false (.var 6)))
          eDpMemos
      | none => eDpSt) (.ground (safeTy (tyDpState E F P))) := by
  intro E F P
  have hP := hasTypeRS1_eDpProj (Γ := Γ') (E := E) (F := F) (P := P) h0
  cases fo with
  | none => exact hP.2.1
  | some fd =>
    have hv18 : HasTypeRS1 Γ' (.var 18) (.ground (.prod (safeTy (tyFin F)) (safeTy tyNat))) :=
      hasTypeRS1_var_safe (.prod (tyFin F) tyNat) rfl h18 (by simp [NormTy.isInhabited])
    exact hasTypeRS1_eMkDpState hP.2.2.1
      (hasTypeRS1_injS (b := true) (isInhabited_tyFin E) (isInhabited_tyDpCtrlT1 F P)
        (hasTypeRS1_eValFinS E _ Γ'))
      (hasTypeRS1_eConsS (by simp [NormTy.isInhabited])
        (.pair (hasTypeRS1_eNumeralS Γ' _) (hasTypeRS1_var_safe tyNat rfl h3 isInhabited_tyNat))
        hP.2.2.2.2.1)
      (hasTypeRS1_eConsS (isInhabited_tyDpFrame E F P)
        (hasTypeRS1_injS (b := false) (isInhabited_tyDpFrameL E) (isInhabited_tyDpFrameR F P)
          (hasTypeRS1_injS (b := false) (isInhabited_tyDpFrameRL F P) (isInhabited_tyDpFrameRR F)
            (hasTypeRS1_injS (b := false) (by simp [NormTy.isInhabited]) isInhabited_tyDpFrameRRR
              (hasTypeRS1_injS (b := true) isInhabited_tyNat rfl (.proj (b := false) hv18)))))
        (.proj (b := false)
          (hasTypeRS1_var_safe (.prod (tyDpFrame E F P) (tyDpKont E F P)) rfl h6
            (by simp [NormTy.isInhabited, isInhabited_tyDpFrame]))))
      hP.2.2.2.2.2.2

/-- Typing of `eDpStepValR tbl`. -/
theorem hasTypeRS1_eDpStepValR (tbl : DpTables) (Γ : Ctx RTy) :
    let E := tbl.exprs.length - 1
    let F := tbl.folds.length - 1
    let P := tbl.polys.length - 1
    HasTypeRS1 Γ (eDpStepValR tbl)
      (.arrow (.prod (.normMu polyNat) (safeTy (tyDpState E F P))) (safeTy (tyDpState E F P))) := by
  intro E F P
  have hDom : (RTy.prod (.normMu polyNat) (safeTy (tyDpState E F P))).isInhabited = true := by
    simp [show (RTy.normMu polyNat).isInhabited = true from isInhabited_tyNat]
  refine .lam hDom ?_
  let Γ₀ := Γ.extend 0 (.prod (.normMu polyNat) (safeTy (tyDpState E F P)))
  change HasTypeRS1 Γ₀ _ _
  have hP0 := hasTypeRS1_eDpProj (Γ := Γ₀) (E := E) (F := F) (P := P) (by simp [Γ₀])
  refine .case (Or.inr (by simp)) hP0.2.2.2.1
    ((hasTypeRS1_eDpProj (E := E) (F := F) (P := P) (by simp [Γ₀])).2.1) ?_
  let Γ₂ := Γ₀.extend 2 (safeTy (tyDpCtrlT1 F P))
  change HasTypeRS1 Γ₂ _ _
  refine .case (Or.inr (by simp))
    (hasTypeRS1_var_safe (tyDpCtrlT1 F P) (τ := .sum (safeTy tyNat) (safeTy (tyDpCtrlT2 F P)))
      rfl (by simp [Γ₂]) (isInhabited_tyDpCtrlT1 F P)) ?_
    ((hasTypeRS1_eDpProj (E := E) (F := F) (P := P) (by simp [Γ₂, Γ₀])).2.1)
  let Γ₃ := Γ₂.extend 3 (safeTy tyNat)
  change HasTypeRS1 Γ₃ _ _
  have hP3 := hasTypeRS1_eDpProj (Γ := Γ₃) (E := E) (F := F) (P := P) (by simp [Γ₃, Γ₂, Γ₀])
  have hdk : HasTypeRS1 Γ₃ (.destrS (polyList (tyDpFrame E F P)) eDpKont)
      (.ground (.sum (safeTy .unit)
        (.prod (safeTy (tyDpFrame E F P)) (safeTy (tyDpKont E F P))))) :=
    HasTypeRSExt.destrS (I := primNone) (P := polyList (tyDpFrame E F P)) hP3.2.2.2.2.2.1
  refine .case (Or.inr (by simp)) hdk
    ((hasTypeRS1_eDpProj (E := E) (F := F) (P := P) (by simp [Γ₃, Γ₂, Γ₀])).2.1) ?_
  let Γ₆ := Γ₃.extend 6 (.prod (safeTy (tyDpFrame E F P)) (safeTy (tyDpKont E F P)))
  change HasTypeRS1 Γ₆ _ _
  have hv6 : HasTypeRS1 Γ₆ (.var 6)
      (.ground (.prod (safeTy (tyDpFrame E F P)) (safeTy (tyDpKont E F P)))) :=
    .var (by simp [Γ₆]) (by simp)
  refine .case (Or.inr (by simp))
    (HasTypeRSExt.proj (b := true) (γ₁ := .sum (safeTy (tyDpFrameL E)) (safeTy (tyDpFrameR F P)))
      hv6) ((hasTypeRS1_eDpProj (E := E) (F := F) (P := P) (by simp [Γ₆, Γ₃, Γ₂, Γ₀])).2.1) ?_
  let Γ₁₁ := Γ₆.extend 11 (safeTy (tyDpFrameR F P))
  change HasTypeRS1 Γ₁₁ _ _
  refine .case (Or.inr (by simp))
    (hasTypeRS1_var_safe (tyDpFrameR F P)
      (τ := .sum (safeTy (tyDpFrameRL F P)) (safeTy (tyDpFrameRR F)))
      rfl (by simp [Γ₁₁]) (isInhabited_tyDpFrameR F P)) ?_ ?_
  · let Γ₁₂ := Γ₁₁.extend 12 (safeTy (tyDpFrameRL F P))
    change HasTypeRS1 Γ₁₂ _ _
    refine .case (Or.inr (by simp))
      (hasTypeRS1_var_safe (tyDpFrameRL F P)
        (τ := .sum (safeTy (.prod tyBool (tyFin P))) (safeTy (tyDpFrameRLR F P)))
        rfl (by simp [Γ₁₂]) (isInhabited_tyDpFrameRL F P)) ?_ ?_
    · let Γ₁₄ := Γ₁₂.extend 14 (safeTy (.prod tyBool (tyFin P)))
      change HasTypeRS1 Γ₁₄ _ _
      have hfv : ∀ i : Fin (P + 1), 99 ∉ _ := fun i ↦ by
        let Γf : Ctx RTy := [(0, .prod (.normMu polyNat) (safeTy (tyDpState E F P))),
          (3, safeTy tyNat), (6, .prod (safeTy (tyDpFrame E F P)) (safeTy (tyDpKont E F P))),
          (14, safeTy (.prod tyBool (tyFin P)))]
        exact not_mem_fv_of_hasTypeRS1 (τ := .ground (safeTy (tyDpState E F P))) (Γ := Γf)
          (hasTypeRS1_eDpApInjBr tbl tbl.polys[i.val]?
            (by simp [Γf, E, F, P]) (by simp [Γf])
            (by simp [Γf, E, F, P]) (by simp [Γf, P])) (by simp [Γf])
      exact hasTypeRS1_eCaseFinS P 99 (by simp) hfv
        (.proj (b := false) (hasTypeRS1_var_safe (.prod tyBool (tyFin P)) rfl
          (by simp [Γ₁₄]) (by simp [NormTy.isInhabited])))
        fun i ↦ hasTypeRS1_eDpApInjBr tbl tbl.polys[i.val]?
          (by simp [Γ₁₄, Γ₁₂, Γ₁₁, Γ₆, Γ₃, Γ₂, Γ₀, E, F, P]) (by simp [Γ₁₄, Γ₁₂, Γ₁₁, Γ₆, Γ₃])
          (by simp [Γ₁₄, Γ₁₂, Γ₁₁, Γ₆, E, F, P]) (by simp [Γ₁₄, P])
    · let Γ₁₅ := Γ₁₂.extend 15 (safeTy (tyDpFrameRLR F P))
      change HasTypeRS1 Γ₁₅ _ _
      refine .case (Or.inr (by simp))
        (hasTypeRS1_var_safe (tyDpFrameRLR F P)
          (τ := .sum (safeTy (.prod (tyFin F) (.prod (tyFin P) tyNat)))
            (safeTy (.prod (tyFin P) tyNat)))
          rfl (by simp [Γ₁₅]) (isInhabited_tyDpFrameRLR F P)) ?_ ?_
      · let Γ₁₆ := Γ₁₅.extend 16 (safeTy (.prod (tyFin F) (.prod (tyFin P) tyNat)))
        change HasTypeRS1 Γ₁₆ _ _
        have hfv : ∀ i : Fin (P + 1), 99 ∉ _ := fun i ↦ by
          let Γf : Ctx RTy := [(0, .prod (.normMu polyNat) (safeTy (tyDpState E F P))),
            (3, safeTy tyNat), (6, .prod (safeTy (tyDpFrame E F P)) (safeTy (tyDpKont E F P))),
            (16, safeTy (.prod (tyFin F) (.prod (tyFin P) tyNat)))]
          exact not_mem_fv_of_hasTypeRS1 (τ := .ground (safeTy (tyDpState E F P))) (Γ := Γf)
            (hasTypeRS1_eDpApPair1Br tbl tbl.polys[i.val]?
              (by simp [Γf, E, F, P]) (by simp [Γf])
              (by simp [Γf, E, F, P]) (by simp [Γf, F, P])) (by simp [Γf])
        exact hasTypeRS1_eCaseFinS P 99 (by simp) hfv
          (.proj (b := true) (.proj (b := false)
            (hasTypeRS1_var_safe (.prod (tyFin F) (.prod (tyFin P) tyNat)) rfl
              (by simp [Γ₁₆]) (by simp [NormTy.isInhabited]))))
          fun i ↦ hasTypeRS1_eDpApPair1Br tbl tbl.polys[i.val]?
            (by simp [Γ₁₆, Γ₁₅, Γ₁₂, Γ₁₁, Γ₆, Γ₃, Γ₂, Γ₀, E, F, P])
            (by simp [Γ₁₆, Γ₁₅, Γ₁₂, Γ₁₁, Γ₆, Γ₃])
            (by simp [Γ₁₆, Γ₁₅, Γ₁₂, Γ₁₁, Γ₆, E, F, P]) (by simp [Γ₁₆, F, P])
      · let Γ₁₇ := Γ₁₅.extend 17 (safeTy (.prod (tyFin P) tyNat))
        change HasTypeRS1 Γ₁₇ _ _
        have hfv : ∀ i : Fin (P + 1), 99 ∉ _ := fun i ↦ by
          let Γf : Ctx RTy := [(0, .prod (.normMu polyNat) (safeTy (tyDpState E F P))),
            (3, safeTy tyNat), (6, .prod (safeTy (tyDpFrame E F P)) (safeTy (tyDpKont E F P))),
            (17, safeTy (.prod (tyFin P) tyNat))]
          exact not_mem_fv_of_hasTypeRS1 (τ := .ground (safeTy (tyDpState E F P))) (Γ := Γf)
            (hasTypeRS1_eDpApPair2Br tbl tbl.polys[i.val]?
              (by simp [Γf, E, F, P]) (by simp [Γf])
              (by simp [Γf, E, F, P]) (by simp [Γf, P])) (by simp [Γf])
        exact hasTypeRS1_eCaseFinS P 99 (by simp) hfv
          (.proj (b := true) (hasTypeRS1_var_safe (.prod (tyFin P) tyNat) rfl
            (by simp [Γ₁₇]) (by simp [NormTy.isInhabited])))
          fun i ↦ hasTypeRS1_eDpApPair2Br tbl tbl.polys[i.val]?
            (by simp [Γ₁₇, Γ₁₅, Γ₁₂, Γ₁₁, Γ₆, Γ₃, Γ₂, Γ₀, E, F, P])
            (by simp [Γ₁₇, Γ₁₅, Γ₁₂, Γ₁₁, Γ₆, Γ₃])
            (by simp [Γ₁₇, Γ₁₅, Γ₁₂, Γ₁₁, Γ₆, E, F, P]) (by simp [Γ₁₇, P])
  · let Γ₁₃ := Γ₁₁.extend 13 (safeTy (tyDpFrameRR F))
    change HasTypeRS1 Γ₁₃ _ _
    refine .case (Or.inr (by simp))
      (hasTypeRS1_var_safe (tyDpFrameRR F)
        (τ := .sum (safeTy (.prod (tyFin F) tyNat)) (safeTy tyDpFrameRRR))
        rfl (by simp [Γ₁₃]) (isInhabited_tyDpFrameRR F)) ?_ ?_
    · let Γ₁₈ := Γ₁₃.extend 18 (safeTy (.prod (tyFin F) tyNat))
      change HasTypeRS1 Γ₁₈ _ _
      have hfv : ∀ i : Fin (F + 1), 99 ∉ _ := fun i ↦ by
        let Γf : Ctx RTy := [(0, .prod (.normMu polyNat) (safeTy (tyDpState E F P))),
          (3, safeTy tyNat), (6, .prod (safeTy (tyDpFrame E F P)) (safeTy (tyDpKont E F P))),
          (18, safeTy (.prod (tyFin F) tyNat))]
        exact not_mem_fv_of_hasTypeRS1 (τ := .ground (safeTy (tyDpState E F P))) (Γ := Γf)
          (hasTypeRS1_eDpFoldFinishBr tbl tbl.folds[i.val]?
            (by simp [Γf, E, F, P]) (by simp [Γf])
            (by simp [Γf, E, F, P]) (by simp [Γf, F])) (by simp [Γf])
      exact hasTypeRS1_eCaseFinS F 99 (by simp) hfv
        (.proj (b := true) (hasTypeRS1_var_safe (.prod (tyFin F) tyNat) rfl
          (by simp [Γ₁₈]) (by simp [NormTy.isInhabited])))
        fun i ↦ hasTypeRS1_eDpFoldFinishBr tbl tbl.folds[i.val]?
          (by simp [Γ₁₈, Γ₁₃, Γ₁₁, Γ₆, Γ₃, Γ₂, Γ₀, E, F, P]) (by simp [Γ₁₈, Γ₁₃, Γ₁₁, Γ₆, Γ₃])
          (by simp [Γ₁₈, Γ₁₃, Γ₁₁, Γ₆, E, F, P]) (by simp [Γ₁₈, F])
    · let Γ₁₉ := Γ₁₃.extend 19 (safeTy tyDpFrameRRR)
      change HasTypeRS1 Γ₁₉ _ _
      refine .case (Or.inr (by simp))
        (hasTypeRS1_var_safe tyDpFrameRRR (τ := .sum (safeTy tyNat) (safeTy .unit))
          rfl (by simp [Γ₁₉]) isInhabited_tyDpFrameRRR) ?_ ?_
      · let Γ₂₂ := Γ₁₉.extend 22 (safeTy tyNat)
        change HasTypeRS1 Γ₂₂ _ _
        have hP22 := hasTypeRS1_eDpProj (Γ := Γ₂₂) (E := E) (F := F) (P := P)
          (by simp [Γ₂₂, Γ₁₉, Γ₁₃, Γ₁₁, Γ₆, Γ₃, Γ₂, Γ₀])
        have hdm : HasTypeRS1 Γ₂₂ (.destrS (polyList tyDpMemo) eDpMemos)
            (.ground (.sum (safeTy .unit) (.prod (safeTy tyDpMemo) (safeTy tyDpMemos)))) :=
          HasTypeRSExt.destrS (I := primNone) (P := polyList tyDpMemo) hP22.2.2.2.2.2.2
        refine .case (Or.inr (by simp)) hdm
          ((hasTypeRS1_eDpProj (E := E) (F := F) (P := P)
            (by simp [Γ₂₂, Γ₁₉, Γ₁₃, Γ₁₁, Γ₆, Γ₃, Γ₂, Γ₀])).2.1) ?_
        let Γ₂₅ := Γ₂₂.extend 25 (.prod (safeTy tyDpMemo) (safeTy tyDpMemos))
        change HasTypeRS1 Γ₂₅ _ _
        have hP25 := hasTypeRS1_eDpProj (Γ := Γ₂₅) (E := E) (F := F) (P := P)
          (by simp [Γ₂₅, Γ₂₂, Γ₁₉, Γ₁₃, Γ₁₁, Γ₆, Γ₃, Γ₂, Γ₀])
        have hv25 : HasTypeRS1 Γ₂₅ (.var 25)
            (.ground (.prod (safeTy tyDpMemo) (safeTy tyDpMemos))) :=
          .var (by simp [Γ₂₅]) (by simp)
        exact hasTypeRS1_eMkDpState hP25.2.2.1
          (hasTypeRS1_injS (b := false) (isInhabited_tyFin E) (isInhabited_tyDpCtrlT1 F P)
            (hasTypeRS1_injS (b := true) isInhabited_tyNat (isInhabited_tyDpCtrlT2 F P)
              (hasTypeRS1_var_safe tyNat rfl (by simp [Γ₂₅, Γ₂₂, Γ₁₉, Γ₁₃, Γ₁₁, Γ₆, Γ₃])
                isInhabited_tyNat)))
          (.app (hasTypeRS1_eTailS (by simp [NormTy.isInhabited]) Γ₂₅) hP25.2.2.2.2.1)
          (.proj (b := false)
            (hasTypeRS1_var_safe (.prod (tyDpFrame E F P) (tyDpKont E F P)) rfl
              (by simp [Γ₂₅, Γ₂₂, Γ₁₉, Γ₁₃, Γ₁₁, Γ₆, safeTy_prod])
              (by simp [NormTy.isInhabited, isInhabited_tyDpFrame])))
          (hasTypeRS1_eConsS isInhabited_tyDpMemo
            (hasTypeRS1_eConsS (by simp [NormTy.isInhabited])
              (.pair (hasTypeRS1_var_safe tyNat rfl (by simp [Γ₂₅, Γ₂₂]) isInhabited_tyNat)
                (hasTypeRS1_var_safe tyNat rfl (by simp [Γ₂₅, Γ₂₂, Γ₁₉, Γ₁₃, Γ₁₁, Γ₆, Γ₃])
                  isInhabited_tyNat))
              (.proj (b := true) hv25))
            (.proj (b := false) hv25))
      · let Γ₂₃ := Γ₁₉.extend 23 (safeTy .unit)
        change HasTypeRS1 Γ₂₃ _ _
        have hP23 := hasTypeRS1_eDpProj (Γ := Γ₂₃) (E := E) (F := F) (P := P)
          (by simp [Γ₂₃, Γ₁₉, Γ₁₃, Γ₁₁, Γ₆, Γ₃, Γ₂, Γ₀])
        exact hasTypeRS1_eMkDpState hP23.2.2.1
          (hasTypeRS1_injS (b := false) (isInhabited_tyFin E) (isInhabited_tyDpCtrlT1 F P)
            (hasTypeRS1_injS (b := true) isInhabited_tyNat (isInhabited_tyDpCtrlT2 F P)
              (hasTypeRS1_var_safe tyNat rfl (by simp [Γ₂₃, Γ₁₉, Γ₁₃, Γ₁₁, Γ₆, Γ₃])
                isInhabited_tyNat)))
          hP23.2.2.2.2.1
          (.proj (b := false)
            (hasTypeRS1_var_safe (.prod (tyDpFrame E F P) (tyDpKont E F P)) rfl
              (by simp [Γ₂₃, Γ₁₉, Γ₁₃, Γ₁₁, Γ₆, safeTy_prod])
              (by simp [NormTy.isInhabited, isInhabited_tyDpFrame])))
          (.app (hasTypeRS1_eTailS isInhabited_tyDpMemo Γ₂₃) hP23.2.2.2.2.2.2)

private theorem evalVal_dpValDispatch {tbl : DpTables} {ρ0 : ValEnv} {b : ℕ}
    {H : List VNode} {a : ℕ} {env : List (ℕ × ℕ)} {k : List DpCekFrame}
    {ms : List (List (ℕ × ℕ))} {x4 : ℕ} {e1 e3 e4 : Expr} {out : ValTree}
    (h0 : ρ0.lookup 0 = some (.pair tyNat
      (tyDpState (tbl.exprs.length - 1) (tbl.folds.length - 1) (tbl.polys.length - 1))
      (ValTree.ofNat b) (encDpState tbl ⟨H, .val a, env, k, ms⟩)))
    (he3 : EvalVal e3
      ((ρ0.extend 2 (.inj true tyNat
        (tyDpCtrlT2 (tbl.folds.length - 1) (tbl.polys.length - 1)) (ValTree.ofNat a))).extend 3
        (ValTree.ofNat a)) out) :
    EvalVal (.case eDpCtrl 1 e1 2 (.case (.var 2) 3 e3 x4 e4)) ρ0 out := by
  have hP0 := evalVal_eDpProj (EvalVal.var h0)
  exact evalVal_case_false hP0.2.2.2.1 (evalVal_case_true (.var rfl) he3)

/-- Exact `EvalVal` semantics of `eDpStepValR tbl` on active `.val` steps with right-half frames
(`.apInj`, `.apPair1`, `.apPair2`, `.foldFinish`, `.foldStore`, `.foldExit`). -/
theorem evalVal_eDpStepValR {tbl : DpTables} {U_all : Finset NormTy}
    {eArg : Expr} {ρ : ValEnv} {b : ℕ} {H : List VNode} {a : ℕ}
    {env : List (ℕ × ℕ)} {fr : DpCekFrame} {k' : List DpCekFrame}
    {ms : List (List (ℕ × ℕ))} {s' : DpCekState}
    (hfrR : (∃ b_u F₁ F₂ γ, fr = .apInj b_u F₁ F₂ γ) ∨
      (∃ fd F₁ F₂ c₂, fr = .apPair1 fd F₁ F₂ c₂) ∨
      (∃ F₁ F₂ γ r₁, fr = .apPair2 F₁ F₂ γ r₁) ∨
      (∃ fd w, fr = .foldFinish fd w) ∨
      (∃ w, fr = .foldStore w) ∨
      fr = .foldExit)
    (hIn : (⟨H, .val a, env, fr :: k', ms⟩ : DpCekState).InTable tbl U_all)
    (hstep : dpCekStep ⟨H, .val a, env, fr :: k', ms⟩ = some s')
    (hb_H : H.length ≤ b)
    (heArg : EvalVal eArg ρ
      (.pair tyNat (tyDpState (tbl.exprs.length - 1) (tbl.folds.length - 1) (tbl.polys.length - 1))
        (ValTree.ofNat b) (encDpState tbl ⟨H, .val a, env, fr :: k', ms⟩))) :
    EvalVal (.app (eDpStepValR tbl) eArg) ρ (encDpState tbl s') := by
  let E := tbl.exprs.length - 1
  let F := tbl.folds.length - 1
  let P := tbl.polys.length - 1
  let s : DpCekState := ⟨H, .val a, env, fr :: k', ms⟩
  let arg0 := ValTree.pair tyNat (tyDpState E F P) (ValTree.ofNat b) (encDpState tbl s)
  have hfr_in : fr.InTable tbl H.length := hIn.2.2.2.1 fr List.mem_cons_self
  refine .app heArg ?_
  let ρ0 := ρ.extend 0 arg0
  change EvalVal _ ρ0 _
  refine evalVal_dpValDispatch rfl ?_
  let v2 := ValTree.inj true tyNat (tyDpCtrlT2 F P) (ValTree.ofNat a)
  let ρ3 := (ρ0.extend 2 v2).extend 3 (ValTree.ofNat a)
  change EvalVal _ ρ3 _
  have hP3 := evalVal_eDpProj (EvalVal.var (x := 0) (ρ := ρ3) (v := arg0) (by simp [ρ3, ρ0, arg0]))
  refine evalVal_case_false (.destrS hP3.2.2.2.2.2.1) ?_
  let v6 := ValTree.pair (tyDpFrame E F P) (tyDpKont E F P) (encDpFrame tbl fr) (encDpKont tbl k')
  let ρ6 := ρ3.extend 6 v6
  change EvalVal _ ρ6 _
  have hv6 : EvalVal (.var 6) ρ6 v6 := EvalVal.var (by simp [ρ6, v6])
  rcases hfrR with ⟨b_u, F₁, F₂, γ, rfl⟩ | ⟨fd, F₁, F₂, c₂, rfl⟩ | ⟨F₁, F₂, γ, r₁, rfl⟩ |
    ⟨fd, w, rfl⟩ | ⟨w, rfl⟩ | rfl
  · -- `.apInj b_u F₁ F₂ γ`
    simp only [
      dpCekStep_val_apInj,
      Option.some.injEq] at hstep; subst hstep
    refine evalVal_case_false (evalVal_proj_true hv6) ?_
    refine evalVal_case_true (.var rfl) ?_
    refine evalVal_case_true (.var rfl) ?_
    let v14 := ValTree.pair tyBool (tyFin P) (ValTree.ofBool b_u)
      (valFin P (idxOfPoly tbl.polys (.sum F₁ F₂, γ)))
    let v12 := ValTree.inj true (.prod tyBool (tyFin P)) (tyDpFrameRLR F P) v14
    let v11 := ValTree.inj true (tyDpFrameRL F P) (tyDpFrameRR F) v12
    let ρ14 := ((ρ6.extend 11 v11).extend 12 v12).extend 14 v14
    change EvalVal _ ρ14 _
    obtain ⟨hlt_p, hget_p⟩ := idxOfPoly_spec hfr_in
    have hfv : ∀ i : Fin (P + 1), 99 ∉ _ := fun i ↦ by
      let Γf : Ctx RTy := [(0, .prod (.normMu polyNat) (safeTy (tyDpState E F P))),
        (3, safeTy tyNat), (6, .prod (safeTy (tyDpFrame E F P)) (safeTy (tyDpKont E F P))),
        (14, safeTy (.prod tyBool (tyFin P)))]
      exact not_mem_fv_of_hasTypeRS1 (τ := .ground (safeTy (tyDpState E F P))) (Γ := Γf)
        (hasTypeRS1_eDpApInjBr tbl tbl.polys[i.val]?
          (by simp [Γf, E, F, P]) (by simp [Γf])
          (by simp [Γf, E, F, P]) (by simp [Γf, P])) (by simp [Γf])
    have hv14 : EvalVal (.var 14) ρ14 v14 := EvalVal.var (by simp [ρ14, v14])
    refine evalVal_eCaseFinS P 99 (k := idxOfPoly tbl.polys (.sum F₁ F₂, γ)) (by omega) hfv
      (evalVal_proj_false hv14) ?_
    simp only [List.getElem?_eq_getElem hlt_p, hget_p]
    cases b_u with
    | true =>
      refine evalVal_case_true (evalVal_proj_true hv14) ?_
      let ρ20 := ρ14.extend 20 .unit
      change EvalVal _ ρ20 _
      have hP20 := evalVal_eDpProj (EvalVal.var (x := 0) (ρ := ρ20) (v := arg0)
        (by simp [ρ20, ρ14, ρ6, ρ3, ρ0, arg0]))
      have hv3_20 : EvalVal (.var 3) ρ20 (ValTree.ofNat a) :=
        EvalVal.var (by simp [ρ20, ρ14, ρ6, ρ3])
      have hkT_20 : EvalVal (.proj false (.var 6)) ρ20 (encDpKont tbl k') :=
        evalVal_proj_false (EvalVal.var (x := 6) (ρ := ρ20) (v := v6) (by simp [ρ20, ρ14, ρ6, v6]))
      have hH_ev : EvalVal (eConsS tyVertex
            (eVertInj1S (eStringLitS (NormTy.sum (F₁.applyNorm γ) (F₂.applyNorm γ)).encodeBits)
              (.var 3)) eDpHeap) ρ20
          (encVtgNodes (H ++ [.inj true (F₁.applyNorm γ) (F₂.applyNorm γ) a])) := by
        rw [← encVtgNodes_append_singleton]
        exact evalVal_eConsS (hasType_encVNode _)
          (fun u hu ↦ by obtain ⟨nd, _, rfl⟩ := List.mem_map.mp hu; exact hasType_encVNode nd)
          (evalVal_eVertInj1S (evalVal_eStringLitS ρ20 _) hv3_20) hP20.2.2.1
      have hlen_ev : EvalVal (.app (eLenS tyVertex) (.pair eDpB eDpHeap)) ρ20
          (ValTree.ofNat H.length) := by
        have h1 := evalVal_eLenS (α := tyVertex) (vs := H.reverse.map encVNode)
          (fun u hu ↦ by obtain ⟨nd, _, rfl⟩ := List.mem_map.mp hu; exact hasType_encVNode nd)
          (by simpa using hb_H)
          (evalVal_pair' (ValTree.hasType_ofNat b) (hasType_encVtgNodes H) hP20.1 hP20.2.2.1)
        simpa using h1
      exact evalVal_eMkDpState hH_ev (.inj (.inj hlen_ev)) hP20.2.2.2.2.1 hkT_20 hP20.2.2.2.2.2.2
    | false =>
      refine evalVal_case_false (evalVal_proj_true hv14) ?_
      let ρ21 := ρ14.extend 21 .unit
      change EvalVal _ ρ21 _
      have hP21 := evalVal_eDpProj (EvalVal.var (x := 0) (ρ := ρ21) (v := arg0)
        (by simp [ρ21, ρ14, ρ6, ρ3, ρ0, arg0]))
      have hv3_21 : EvalVal (.var 3) ρ21 (ValTree.ofNat a) :=
        EvalVal.var (by simp [ρ21, ρ14, ρ6, ρ3])
      have hkT_21 : EvalVal (.proj false (.var 6)) ρ21 (encDpKont tbl k') :=
        evalVal_proj_false (EvalVal.var (x := 6) (ρ := ρ21) (v := v6) (by simp [ρ21, ρ14, ρ6, v6]))
      have hH_ev : EvalVal (eConsS tyVertex
            (eVertInj2S (eStringLitS (NormTy.sum (F₁.applyNorm γ) (F₂.applyNorm γ)).encodeBits)
              (.var 3)) eDpHeap) ρ21
          (encVtgNodes (H ++ [.inj false (F₁.applyNorm γ) (F₂.applyNorm γ) a])) := by
        rw [← encVtgNodes_append_singleton]
        exact evalVal_eConsS (hasType_encVNode _)
          (fun u hu ↦ by obtain ⟨nd, _, rfl⟩ := List.mem_map.mp hu; exact hasType_encVNode nd)
          (evalVal_eVertInj2S (evalVal_eStringLitS ρ21 _) hv3_21) hP21.2.2.1
      have hlen_ev : EvalVal (.app (eLenS tyVertex) (.pair eDpB eDpHeap)) ρ21
          (ValTree.ofNat H.length) := by
        have h1 := evalVal_eLenS (α := tyVertex) (vs := H.reverse.map encVNode)
          (fun u hu ↦ by obtain ⟨nd, _, rfl⟩ := List.mem_map.mp hu; exact hasType_encVNode nd)
          (by simpa using hb_H)
          (evalVal_pair' (ValTree.hasType_ofNat b) (hasType_encVtgNodes H) hP21.1 hP21.2.2.1)
        simpa using h1
      exact evalVal_eMkDpState hH_ev (.inj (.inj hlen_ev)) hP21.2.2.2.2.1 hkT_21 hP21.2.2.2.2.2.2
  · -- `.apPair1 fd F₁ F₂ c₂`
    simp only [
      dpCekStep_val_apPair1,
      Option.some.injEq] at hstep; subst hstep
    refine evalVal_case_false (evalVal_proj_true hv6) ?_
    refine evalVal_case_true (.var rfl) ?_
    refine evalVal_case_false (.var rfl) ?_
    refine evalVal_case_true (.var rfl) ?_
    let v16 := ValTree.pair (tyFin F) (.prod (tyFin P) tyNat) (valFin F (idxOfFold tbl.folds fd))
      (.pair (tyFin P) tyNat (valFin P (idxOfPoly tbl.polys (.prod F₁ F₂, fd.γ)))
        (ValTree.ofNat c₂))
    let v15 := ValTree.inj true (.prod (tyFin F) (.prod (tyFin P) tyNat))
      (.prod (tyFin P) tyNat) v16
    let v12 := ValTree.inj false (.prod tyBool (tyFin P)) (tyDpFrameRLR F P) v15
    let v11 := ValTree.inj true (tyDpFrameRL F P) (tyDpFrameRR F) v12
    let ρ16 := (((ρ6.extend 11 v11).extend 12 v12).extend 15 v15).extend 16 v16
    change EvalVal _ ρ16 _
    obtain ⟨hlt_p, hget_p⟩ := idxOfPoly_spec hfr_in.2.1
    have hfv : ∀ i : Fin (P + 1), 99 ∉ _ := fun i ↦ by
      let Γf : Ctx RTy := [(0, .prod (.normMu polyNat) (safeTy (tyDpState E F P))),
        (3, safeTy tyNat), (6, .prod (safeTy (tyDpFrame E F P)) (safeTy (tyDpKont E F P))),
        (16, safeTy (.prod (tyFin F) (.prod (tyFin P) tyNat)))]
      exact not_mem_fv_of_hasTypeRS1 (τ := .ground (safeTy (tyDpState E F P))) (Γ := Γf)
        (hasTypeRS1_eDpApPair1Br tbl tbl.polys[i.val]?
          (by simp [Γf, E, F, P]) (by simp [Γf])
          (by simp [Γf, E, F, P]) (by simp [Γf, F, P])) (by simp [Γf])
    have hv16 : EvalVal (.var 16) ρ16 v16 := EvalVal.var (by simp [ρ16, v16])
    refine evalVal_eCaseFinS P 99 (k := idxOfPoly tbl.polys (.prod F₁ F₂, fd.γ)) (by omega) hfv
      (evalVal_proj_true (evalVal_proj_false hv16)) ?_
    simp only [List.getElem?_eq_getElem hlt_p, hget_p]
    have hP16 := evalVal_eDpProj (EvalVal.var (x := 0) (ρ := ρ16) (v := arg0)
      (by simp [ρ16, ρ6, ρ3, ρ0, arg0]))
    have hv3_16 : EvalVal (.var 3) ρ16 (ValTree.ofNat a) := EvalVal.var (by simp [ρ16, ρ6, ρ3])
    have hkT_16 : EvalVal (.proj false (.var 6)) ρ16 (encDpKont tbl k') :=
      evalVal_proj_false (EvalVal.var (x := 6) (ρ := ρ16) (v := v6) (by simp [ρ16, ρ6, v6]))
    exact evalVal_eMkDpState hP16.2.2.1
      (.inj (.inj (.inj (evalVal_pair' (hasType_valFin F _)
        (.pair (hasType_valFin P _) (ValTree.hasType_ofNat c₂))
        (evalVal_proj_true hv16)
        (evalVal_pair' (hasType_valFin P _) (ValTree.hasType_ofNat c₂)
          (evalVal_eValFinS P _ ρ16) (evalVal_proj_false (evalVal_proj_false hv16)))))))
      hP16.2.2.2.2.1
      (evalVal_eConsS (hasType_encDpFrame tbl (.apPair2 F₁ F₂ fd.γ a))
        (fun u hu ↦ by obtain ⟨x, _, rfl⟩ := List.mem_map.mp hu; exact hasType_encDpFrame tbl x)
        (.inj (.inj (.inj (.inj (evalVal_pair' (hasType_valFin P _) (ValTree.hasType_ofNat a)
          (evalVal_proj_true (evalVal_proj_false hv16)) hv3_16))))) hkT_16)
      hP16.2.2.2.2.2.2
  · -- `.apPair2 F₁ F₂ γ r₁`
    simp only [
      dpCekStep_val_apPair2,
      Option.some.injEq] at hstep; subst hstep
    refine evalVal_case_false (evalVal_proj_true hv6) ?_
    refine evalVal_case_true (.var rfl) ?_
    refine evalVal_case_false (.var rfl) ?_
    refine evalVal_case_false (.var rfl) ?_
    let v17 := ValTree.pair (tyFin P) tyNat
      (valFin P (idxOfPoly tbl.polys (.prod F₁ F₂, γ))) (ValTree.ofNat r₁)
    let v15 := ValTree.inj false (.prod (tyFin F) (.prod (tyFin P) tyNat))
      (.prod (tyFin P) tyNat) v17
    let v12 := ValTree.inj false (.prod tyBool (tyFin P)) (tyDpFrameRLR F P) v15
    let v11 := ValTree.inj true (tyDpFrameRL F P) (tyDpFrameRR F) v12
    let ρ17 := (((ρ6.extend 11 v11).extend 12 v12).extend 15 v15).extend 17 v17
    change EvalVal _ ρ17 _
    obtain ⟨hlt_p, hget_p⟩ := idxOfPoly_spec hfr_in.1
    have hfv : ∀ i : Fin (P + 1), 99 ∉ _ := fun i ↦ by
      let Γf : Ctx RTy := [(0, .prod (.normMu polyNat) (safeTy (tyDpState E F P))),
        (3, safeTy tyNat), (6, .prod (safeTy (tyDpFrame E F P)) (safeTy (tyDpKont E F P))),
        (17, safeTy (.prod (tyFin P) tyNat))]
      exact not_mem_fv_of_hasTypeRS1 (τ := .ground (safeTy (tyDpState E F P))) (Γ := Γf)
        (hasTypeRS1_eDpApPair2Br tbl tbl.polys[i.val]?
          (by simp [Γf, E, F, P]) (by simp [Γf])
          (by simp [Γf, E, F, P]) (by simp [Γf, P])) (by simp [Γf])
    have hv17 : EvalVal (.var 17) ρ17 v17 := EvalVal.var (by simp [ρ17, v17])
    refine evalVal_eCaseFinS P 99 (k := idxOfPoly tbl.polys (.prod F₁ F₂, γ)) (by omega) hfv
      (evalVal_proj_true hv17) ?_
    simp only [List.getElem?_eq_getElem hlt_p, hget_p]
    have hP17 := evalVal_eDpProj (EvalVal.var (x := 0) (ρ := ρ17) (v := arg0)
      (by simp [ρ17, ρ6, ρ3, ρ0, arg0]))
    have hv3_17 : EvalVal (.var 3) ρ17 (ValTree.ofNat a) := EvalVal.var (by simp [ρ17, ρ6, ρ3])
    have hkT_17 : EvalVal (.proj false (.var 6)) ρ17 (encDpKont tbl k') :=
      evalVal_proj_false (EvalVal.var (x := 6) (ρ := ρ17) (v := v6) (by simp [ρ17, ρ6, v6]))
    have hH_ev : EvalVal (eConsS tyVertex
          (eVertPairS (eStringLitS (NormTy.prod (F₁.applyNorm γ) (F₂.applyNorm γ)).encodeBits)
            (.proj false (.var 17)) (.var 3)) eDpHeap) ρ17
        (encVtgNodes (H ++ [.pair (F₁.applyNorm γ) (F₂.applyNorm γ) r₁ a])) := by
      rw [← encVtgNodes_append_singleton]
      exact evalVal_eConsS (hasType_encVNode _)
        (fun u hu ↦ by obtain ⟨nd, _, rfl⟩ := List.mem_map.mp hu; exact hasType_encVNode nd)
        (evalVal_eVertPairS (evalVal_eStringLitS ρ17 _) (evalVal_proj_false hv17) hv3_17)
        hP17.2.2.1
    have hlen_ev : EvalVal (.app (eLenS tyVertex) (.pair eDpB eDpHeap)) ρ17
        (ValTree.ofNat H.length) := by
      have h1 := evalVal_eLenS (α := tyVertex) (vs := H.reverse.map encVNode)
        (fun u hu ↦ by obtain ⟨nd, _, rfl⟩ := List.mem_map.mp hu; exact hasType_encVNode nd)
        (by simpa using hb_H)
        (evalVal_pair' (ValTree.hasType_ofNat b) (hasType_encVtgNodes H) hP17.1 hP17.2.2.1)
      simpa using h1
    exact evalVal_eMkDpState hH_ev (.inj (.inj hlen_ev)) hP17.2.2.2.2.1 hkT_17 hP17.2.2.2.2.2.2
  · -- `.foldFinish fd w`
    simp only [
      dpCekStep_val_foldFinish,
      Option.some.injEq] at hstep; subst hstep
    refine evalVal_case_false (evalVal_proj_true hv6) ?_
    refine evalVal_case_false (.var rfl) ?_
    refine evalVal_case_true (.var rfl) ?_
    let v18 := ValTree.pair (tyFin F) tyNat (valFin F (idxOfFold tbl.folds fd)) (ValTree.ofNat w)
    let v13 := ValTree.inj true (.prod (tyFin F) tyNat) tyDpFrameRRR v18
    let v11 := ValTree.inj false (tyDpFrameRL F P) (tyDpFrameRR F) v13
    let ρ18 := ((ρ6.extend 11 v11).extend 13 v13).extend 18 v18
    change EvalVal _ ρ18 _
    obtain ⟨hlt_fd, hget_fd⟩ := idxOfFold_spec hfr_in.1
    have hfv : ∀ i : Fin (F + 1), 99 ∉ _ := fun i ↦ by
      let Γf : Ctx RTy := [(0, .prod (.normMu polyNat) (safeTy (tyDpState E F P))),
        (3, safeTy tyNat), (6, .prod (safeTy (tyDpFrame E F P)) (safeTy (tyDpKont E F P))),
        (18, safeTy (.prod (tyFin F) tyNat))]
      exact not_mem_fv_of_hasTypeRS1 (τ := .ground (safeTy (tyDpState E F P))) (Γ := Γf)
        (hasTypeRS1_eDpFoldFinishBr tbl tbl.folds[i.val]?
          (by simp [Γf, E, F, P]) (by simp [Γf])
          (by simp [Γf, E, F, P]) (by simp [Γf, F])) (by simp [Γf])
    have hv18 : EvalVal (.var 18) ρ18 v18 := EvalVal.var (by simp [ρ18, v18])
    refine evalVal_eCaseFinS F 99 (k := idxOfFold tbl.folds fd) (by omega) hfv
      (evalVal_proj_true hv18) ?_
    simp only [List.getElem?_eq_getElem hlt_fd, hget_fd]
    have hP18 := evalVal_eDpProj (EvalVal.var (x := 0) (ρ := ρ18) (v := arg0)
      (by simp [ρ18, ρ6, ρ3, ρ0, arg0]))
    have hv3_18 : EvalVal (.var 3) ρ18 (ValTree.ofNat a) := EvalVal.var (by simp [ρ18, ρ6, ρ3])
    have hkT_18 : EvalVal (.proj false (.var 6)) ρ18 (encDpKont tbl k') :=
      evalVal_proj_false (EvalVal.var (x := 6) (ρ := ρ18) (v := v6) (by simp [ρ18, ρ6, v6]))
    exact evalVal_eMkDpState hP18.2.2.1 (.inj (evalVal_eValFinS E _ ρ18))
      (evalVal_eConsS (.pair (ValTree.hasType_ofNat _) (ValTree.hasType_ofNat a))
        (fun u hu ↦ by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp hq
          exact .pair (ValTree.hasType_ofNat _) (ValTree.hasType_ofNat _))
        (evalVal_pair' (ValTree.hasType_ofNat _) (ValTree.hasType_ofNat a)
          (evalVal_eNumeralS ρ18 _) hv3_18) hP18.2.2.2.2.1)
      (evalVal_eConsS (hasType_encDpFrame tbl (.foldStore w))
        (fun u hu ↦ by obtain ⟨x, _, rfl⟩ := List.mem_map.mp hu; exact hasType_encDpFrame tbl x)
        (.inj (.inj (.inj (.inj (evalVal_proj_false hv18))))) hkT_18)
      hP18.2.2.2.2.2.2
  · -- `.foldStore w`
    cases env with
    | nil => cases hstep
    | cons p env' =>
      cases ms with
      | nil => cases hstep
      | cons m ms' =>
        simp only [
          dpCekStep_val_foldStore,
            Option.some.injEq] at hstep; subst hstep
        refine evalVal_case_false (evalVal_proj_true hv6) ?_
        refine evalVal_case_false (.var rfl) ?_
        refine evalVal_case_false (.var rfl) ?_
        refine evalVal_case_true (.var rfl) ?_
        let v19 := ValTree.inj true tyNat .unit (ValTree.ofNat w)
        let v13 := ValTree.inj false (.prod (tyFin F) tyNat) tyDpFrameRRR v19
        let v11 := ValTree.inj false (tyDpFrameRL F P) (tyDpFrameRR F) v13
        let ρ22 := (((ρ6.extend 11 v11).extend 13 v13).extend 19 v19).extend 22 (ValTree.ofNat w)
        change EvalVal _ ρ22 _
        have hP22 := evalVal_eDpProj (EvalVal.var (x := 0) (ρ := ρ22) (v := arg0)
          (by simp [ρ22, ρ6, ρ3, ρ0, arg0]))
        refine evalVal_case_false (.destrS hP22.2.2.2.2.2.2) ?_
        let v25 := ValTree.pair tyDpMemo tyDpMemos (encDpMemo m) (encDpMemos ms')
        let ρ25 := ρ22.extend 25 v25
        change EvalVal _ ρ25 _
        have hP25 := evalVal_eDpProj (EvalVal.var (x := 0) (ρ := ρ25) (v := arg0)
          (by simp [ρ25, ρ22, ρ6, ρ3, ρ0, arg0]))
        have hv22 : EvalVal (.var 22) ρ25 (ValTree.ofNat w) := EvalVal.var (by simp [ρ25, ρ22])
        have hv3_25 : EvalVal (.var 3) ρ25 (ValTree.ofNat a) :=
          EvalVal.var (by simp [ρ25, ρ22, ρ6, ρ3])
        have hkT_25 : EvalVal (.proj false (.var 6)) ρ25 (encDpKont tbl k') :=
          evalVal_proj_false
            (EvalVal.var (x := 6) (ρ := ρ25) (v := v6) (by simp [ρ25, ρ22, ρ6, v6]))
        have hv25 : EvalVal (.var 25) ρ25 v25 := EvalVal.var (by simp [ρ25, v25])
        have hm_new : EvalVal (eConsS (.prod tyNat tyNat) (.pair (.var 22) (.var 3))
              (.proj true (.var 25))) ρ25 (encDpMemo ((w, a) :: m)) :=
          evalVal_eConsS (.pair (ValTree.hasType_ofNat w) (ValTree.hasType_ofNat a))
            (fun u hu ↦ by
              obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu
              obtain ⟨r, _, rfl⟩ := List.mem_map.mp hq
              exact .pair (ValTree.hasType_ofNat _) (ValTree.hasType_ofNat _))
            (evalVal_pair' (ValTree.hasType_ofNat w) (ValTree.hasType_ofNat a) hv22 hv3_25)
            (evalVal_proj_true hv25)
        exact evalVal_eMkDpState hP25.2.2.1 (.inj (.inj hv3_25))
          (evalVal_eTailS_cons hP25.2.2.2.2.1) hkT_25
          (evalVal_eConsS (hasType_encDpMemo ((w, a) :: m))
            (fun u hu ↦ by obtain ⟨x, _, rfl⟩ := List.mem_map.mp hu; exact hasType_encDpMemo x)
            hm_new (evalVal_proj_false hv25))
  · -- `.foldExit`
    cases ms with
    | nil => cases hstep
    | cons m ms' =>
      simp only [
        dpCekStep_val_foldExit,
          Option.some.injEq] at hstep; subst hstep
      refine evalVal_case_false (evalVal_proj_true hv6) ?_
      refine evalVal_case_false (.var rfl) ?_
      refine evalVal_case_false (.var rfl) ?_
      refine evalVal_case_false (.var rfl) ?_
      let v19 := ValTree.inj false tyNat .unit .unit
      let v13 := ValTree.inj false (.prod (tyFin F) tyNat) tyDpFrameRRR v19
      let v11 := ValTree.inj false (tyDpFrameRL F P) (tyDpFrameRR F) v13
      let ρ23 := (((ρ6.extend 11 v11).extend 13 v13).extend 19 v19).extend 23 .unit
      change EvalVal _ ρ23 _
      have hP23 := evalVal_eDpProj (EvalVal.var (x := 0) (ρ := ρ23) (v := arg0)
        (by simp [ρ23, ρ6, ρ3, ρ0, arg0]))
      have hv3_23 : EvalVal (.var 3) ρ23 (ValTree.ofNat a) :=
        EvalVal.var (by simp [ρ23, ρ6, ρ3])
      have hkT_23 : EvalVal (.proj false (.var 6)) ρ23 (encDpKont tbl k') :=
        evalVal_proj_false (EvalVal.var (x := 6) (ρ := ρ23) (v := v6) (by simp [ρ23, ρ6, v6]))
      exact evalVal_eMkDpState hP23.2.2.1 (.inj (.inj hv3_23)) hP23.2.2.2.2.1 hkT_23
        (evalVal_eTailS_cons hP23.2.2.2.2.2.2)

/-! ### Complete Compiled DP-CEK Step Function (`eDpCekStep`) -/

/-- Complete compiled single-step sequential `RS₁⁻` transition function for the DP-CEK machine:
`eDpCekStep tbl : tyNat × safe(tyDpState E F P) → safe(tyDpState E F P)`. -/
@[expose] def eDpCekStep (tbl : DpTables) : Expr :=
  let E := tbl.exprs.length - 1
  let F := tbl.folds.length - 1
  let P := tbl.polys.length - 1
  .lam 0 (.case eDpCtrl
    1 (.app (eDpStepExpr tbl) (.var 0))
    2 (.case (.var 2)
      3 (.case (.destrS (polyList (tyDpFrame E F P)) eDpKont)
        4 eDpSt
        5 (.case (.proj true (.var 5))
          6 (.app (eDpStepValL tbl) (.var 0))
          7 (.app (eDpStepValR tbl) (.var 0))))
      8 (.case (.var 8)
        9 (.app (eDpStepFoldCall tbl) (.var 0))
        10 (.app (eDpStepApplyP tbl) (.var 0)))))

/-- `eDpCekStep tbl` has sequential folds after erasure. -/
theorem seq_eDpCekStep (tbl : DpTables) :
    (eDpCekStep tbl).eraseRS1.allFoldsSequential = true := by
  simp [eDpCekStep, seq_eDpStepExpr, seq_eDpStepValL, seq_eDpStepValR, seq_eDpStepFoldCall,
    seq_eDpStepApplyP]

/-- Typing of `eDpCekStep tbl`. -/
theorem hasTypeRS1_eDpCekStep (tbl : DpTables) (Γ : Ctx RTy) :
    let E := tbl.exprs.length - 1
    let F := tbl.folds.length - 1
    let P := tbl.polys.length - 1
    HasTypeRS1 Γ (eDpCekStep tbl)
      (.arrow (.prod (.normMu polyNat) (safeTy (tyDpState E F P))) (safeTy (tyDpState E F P))) := by
  intro E F P
  have hDom : (RTy.prod (.normMu polyNat) (safeTy (tyDpState E F P))).isInhabited = true := by
    simp [show (RTy.normMu polyNat).isInhabited = true from isInhabited_tyNat]
  refine .lam hDom ?_
  let Γ₀ := Γ.extend 0 (.prod (.normMu polyNat) (safeTy (tyDpState E F P)))
  change HasTypeRS1 Γ₀ _ _
  have hP0 := hasTypeRS1_eDpProj (Γ := Γ₀) (E := E) (F := F) (P := P) (by simp [Γ₀])
  refine .case (Or.inr (by simp)) hP0.2.2.2.1
    (.app (hasTypeRS1_eDpStepExpr tbl _) (.var (by simp [Γ₀, E, F, P]) hDom)) ?_
  let Γ₂ := Γ₀.extend 2 (safeTy (tyDpCtrlT1 F P))
  change HasTypeRS1 Γ₂ _ _
  refine .case (Or.inr (by simp))
    (hasTypeRS1_var_safe (tyDpCtrlT1 F P) (τ := .sum (safeTy tyNat) (safeTy (tyDpCtrlT2 F P)))
      rfl (by simp [Γ₂]) (isInhabited_tyDpCtrlT1 F P)) ?_ ?_
  · let Γ₃ := Γ₂.extend 3 (safeTy tyNat)
    change HasTypeRS1 Γ₃ _ _
    have hP3 := hasTypeRS1_eDpProj (Γ := Γ₃) (E := E) (F := F) (P := P) (by simp [Γ₃, Γ₂, Γ₀])
    have hdk : HasTypeRS1 Γ₃ (.destrS (polyList (tyDpFrame E F P)) eDpKont)
        (.ground (.sum (safeTy .unit)
          (.prod (safeTy (tyDpFrame E F P)) (safeTy (tyDpKont E F P))))) :=
      HasTypeRSExt.destrS (I := primNone) (P := polyList (tyDpFrame E F P)) hP3.2.2.2.2.2.1
    refine .case (Or.inr (by simp)) hdk
      ((hasTypeRS1_eDpProj (E := E) (F := F) (P := P) (by simp [Γ₃, Γ₂, Γ₀])).2.1) ?_
    let Γ₅ := Γ₃.extend 5 (.prod (safeTy (tyDpFrame E F P)) (safeTy (tyDpKont E F P)))
    change HasTypeRS1 Γ₅ _ _
    have hv5 : HasTypeRS1 Γ₅ (.var 5)
        (.ground (.prod (safeTy (tyDpFrame E F P)) (safeTy (tyDpKont E F P)))) :=
      .var (by simp [Γ₅]) (by simp)
    exact .case (Or.inr (by simp))
      (HasTypeRSExt.proj (b := true) (γ₁ := .sum (safeTy (tyDpFrameL E)) (safeTy (tyDpFrameR F P)))
        hv5)
      (.app (hasTypeRS1_eDpStepValL tbl _) (.var (by simp [Γ₅, Γ₃, Γ₂, Γ₀, E, F, P]) hDom))
      (.app (hasTypeRS1_eDpStepValR tbl _) (.var (by simp [Γ₅, Γ₃, Γ₂, Γ₀, E, F, P]) hDom))
  · let Γ₈ := Γ₂.extend 8 (safeTy (tyDpCtrlT2 F P))
    change HasTypeRS1 Γ₈ _ _
    exact .case (Or.inr (by simp))
      (hasTypeRS1_var_safe (tyDpCtrlT2 F P)
        (τ := .sum (safeTy (.prod (tyFin F) tyNat))
          (safeTy (.prod (tyFin F) (.prod (tyFin P) tyNat))))
        rfl (by simp [Γ₈]) (isInhabited_tyDpCtrlT2 F P))
      (.app (hasTypeRS1_eDpStepFoldCall tbl _) (.var (by simp [Γ₈, Γ₂, Γ₀, E, F, P]) hDom))
      (.app (hasTypeRS1_eDpStepApplyP tbl _) (.var (by simp [Γ₈, Γ₂, Γ₀, E, F, P]) hDom))

/-- Exact `EvalVal` semantics of `eDpCekStep tbl` on any active `dpCekStep s = some s'`. -/
theorem evalVal_eDpCekStep_some {tbl : DpTables} {U_all : Finset NormTy}
    (hvars_sub : ∀ e ∈ tbl.exprs, ∀ x ∈ exprVars e, x ∈ tbl.vars)
    {eArg : Expr} {ρ : ValEnv} {b : ℕ} {s s' : DpCekState}
    (hIn : s.InTable tbl U_all)
    (hstep : dpCekStep s = some s')
    (hb_vars : tbl.vars.length ≤ b) (hb_ty : maxTyBits U_all ≤ b)
    (hb_H : s.heap.length ≤ b) (hb_env : s.env.length ≤ b) (hb_ms : maxMemoLen s.memos ≤ b)
    (heArg : EvalVal eArg ρ
      (.pair tyNat (tyDpState (tbl.exprs.length - 1) (tbl.folds.length - 1) (tbl.polys.length - 1))
        (ValTree.ofNat b) (encDpState tbl s))) :
    EvalVal (.app (eDpCekStep tbl) eArg) ρ (encDpState tbl s') := by
  let E := tbl.exprs.length - 1
  let F := tbl.folds.length - 1
  let P := tbl.polys.length - 1
  let arg0 := ValTree.pair tyNat (tyDpState E F P) (ValTree.ofNat b) (encDpState tbl s)
  refine .app heArg ?_
  let ρ0 := ρ.extend 0 arg0
  change EvalVal _ ρ0 _
  have hP0 := evalVal_eDpProj (EvalVal.var (x := 0) (ρ := ρ0) (v := arg0) (by simp [ρ0, arg0]))
  rcases s with ⟨H, ctrl, env, k, ms⟩
  cases ctrl with
  | expr e =>
    refine evalVal_case_true hP0.2.2.2.1 ?_
    exact evalVal_eDpStepExpr hvars_sub hIn hstep hb_vars hb_H hb_env
      (EvalVal.var (x := 0) (v := arg0) (by simp [ρ0, arg0]))
  | foldCall fd w =>
    refine evalVal_case_false hP0.2.2.2.1 ?_
    refine evalVal_case_false (.var rfl) ?_
    refine evalVal_case_true (.var rfl) ?_
    exact evalVal_eDpStepFoldCall hIn hstep hb_H hb_ms
      (EvalVal.var (x := 0) (v := arg0) (by simp [ρ0, arg0]))
  | applyP fd G u =>
    refine evalVal_case_false hP0.2.2.2.1 ?_
    refine evalVal_case_false (.var rfl) ?_
    refine evalVal_case_false (.var rfl) ?_
    exact evalVal_eDpStepApplyP hIn hstep hb_H
      (EvalVal.var (x := 0) (v := arg0) (by simp [ρ0, arg0]))
  | val a =>
    cases k with
    | nil => cases hstep
    | cons fr k' =>
      refine evalVal_dpValDispatch rfl ?_
      let v2 := ValTree.inj true tyNat (tyDpCtrlT2 F P) (ValTree.ofNat a)
      let ρ3 := (ρ0.extend 2 v2).extend 3 (ValTree.ofNat a)
      change EvalVal _ ρ3 _
      have hP3 := evalVal_eDpProj (EvalVal.var (x := 0) (ρ := ρ3) (v := arg0)
        (by simp [ρ3, ρ0, arg0]))
      refine evalVal_case_false (.destrS hP3.2.2.2.2.2.1) ?_
      let v5 := ValTree.pair (tyDpFrame E F P) (tyDpKont E F P)
        (encDpFrame tbl fr) (encDpKont tbl k')
      let ρ5 := ρ3.extend 5 v5
      change EvalVal _ ρ5 _
      have hv5 : EvalVal (.var 5) ρ5 v5 := EvalVal.var (by simp [ρ5, v5])
      cases fr with
      | exprFrame e =>
        refine evalVal_case_true (evalVal_proj_true hv5) ?_
        exact evalVal_eDpStepValL (Or.inl ⟨e, rfl⟩) hIn hstep hb_H hb_ty
          (EvalVal.var (x := 0) (v := arg0) (by simp [ρ5, ρ3, ρ0, arg0]))
      | pair₂ a₁ =>
        refine evalVal_case_true (evalVal_proj_true hv5) ?_
        exact evalVal_eDpStepValL (Or.inr (Or.inl ⟨a₁, rfl⟩)) hIn hstep hb_H hb_ty
          (EvalVal.var (x := 0) (v := arg0) (by simp [ρ5, ρ3, ρ0, arg0]))
      | popEnv =>
        refine evalVal_case_true (evalVal_proj_true hv5) ?_
        exact evalVal_eDpStepValL (Or.inr (Or.inr rfl)) hIn hstep hb_H hb_ty
          (EvalVal.var (x := 0) (v := arg0) (by simp [ρ5, ρ3, ρ0, arg0]))
      | apInj b_u F₁ F₂ γ =>
        refine evalVal_case_false (evalVal_proj_true hv5) ?_
        exact evalVal_eDpStepValR (Or.inl ⟨b_u, F₁, F₂, γ, rfl⟩) hIn hstep hb_H
          (EvalVal.var (x := 0) (v := arg0) (by simp [ρ5, ρ3, ρ0, arg0]))
      | apPair1 fd F₁ F₂ c₂ =>
        refine evalVal_case_false (evalVal_proj_true hv5) ?_
        exact evalVal_eDpStepValR (Or.inr (Or.inl ⟨fd, F₁, F₂, c₂, rfl⟩)) hIn hstep hb_H
          (EvalVal.var (x := 0) (v := arg0) (by simp [ρ5, ρ3, ρ0, arg0]))
      | apPair2 F₁ F₂ γ r₁ =>
        refine evalVal_case_false (evalVal_proj_true hv5) ?_
        exact evalVal_eDpStepValR (Or.inr (Or.inr (Or.inl ⟨F₁, F₂, γ, r₁, rfl⟩))) hIn hstep hb_H
          (EvalVal.var (x := 0) (v := arg0) (by simp [ρ5, ρ3, ρ0, arg0]))
      | foldFinish fd w =>
        refine evalVal_case_false (evalVal_proj_true hv5) ?_
        exact evalVal_eDpStepValR (Or.inr (Or.inr (Or.inr (Or.inl ⟨fd, w, rfl⟩)))) hIn hstep hb_H
          (EvalVal.var (x := 0) (v := arg0) (by simp [ρ5, ρ3, ρ0, arg0]))
      | foldStore w =>
        refine evalVal_case_false (evalVal_proj_true hv5) ?_
        exact evalVal_eDpStepValR (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨w, rfl⟩))))) hIn hstep
          hb_H (EvalVal.var (x := 0) (v := arg0) (by simp [ρ5, ρ3, ρ0, arg0]))
      | foldExit =>
        refine evalVal_case_false (evalVal_proj_true hv5) ?_
        exact evalVal_eDpStepValR (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) hIn hstep hb_H
          (EvalVal.var (x := 0) (v := arg0) (by simp [ρ5, ρ3, ρ0, arg0]))

/-- Final value states `(H, .val a, env, [], ms)` are fixed points of `eDpCekStep tbl`. -/
theorem evalVal_eDpCekStep_final {tbl : DpTables} {eArg : Expr} {ρ : ValEnv} {b : ℕ}
    {H : List VNode} {a : ℕ} {env : List (ℕ × ℕ)} {ms : List (List (ℕ × ℕ))}
    (heArg : EvalVal eArg ρ
      (.pair tyNat (tyDpState (tbl.exprs.length - 1) (tbl.folds.length - 1) (tbl.polys.length - 1))
        (ValTree.ofNat b) (encDpState tbl ⟨H, .val a, env, [], ms⟩))) :
    EvalVal (.app (eDpCekStep tbl) eArg) ρ (encDpState tbl ⟨H, .val a, env, [], ms⟩) := by
  let E := tbl.exprs.length - 1
  let F := tbl.folds.length - 1
  let P := tbl.polys.length - 1
  let s : DpCekState := ⟨H, .val a, env, [], ms⟩
  let arg0 := ValTree.pair tyNat (tyDpState E F P) (ValTree.ofNat b) (encDpState tbl s)
  refine .app heArg ?_
  let ρ0 := ρ.extend 0 arg0
  change EvalVal _ ρ0 _
  refine evalVal_dpValDispatch rfl ?_
  let v2 := ValTree.inj true tyNat (tyDpCtrlT2 F P) (ValTree.ofNat a)
  let ρ3 := (ρ0.extend 2 v2).extend 3 (ValTree.ofNat a)
  change EvalVal _ ρ3 _
  have hP3 := evalVal_eDpProj (EvalVal.var (x := 0) (ρ := ρ3) (v := arg0) (by simp [ρ3, ρ0, arg0]))
  refine evalVal_case_true (.destrS hP3.2.2.2.2.2.1) ?_
  exact (evalVal_eDpProj (EvalVal.var (x := 0) (v := arg0) (by simp [ρ3, ρ0, arg0]))).2.1

end Papers.arxiv_2205_10348
