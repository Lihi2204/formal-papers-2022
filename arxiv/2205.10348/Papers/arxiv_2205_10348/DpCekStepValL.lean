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


public import Papers.arxiv_2205_10348.DpCekEnc

/-!
# Compiled DP-CEK Left-Frame Value Step Handler (`eDpStepValL`)

This module compiles the `.val`-control transitions for left-half continuation frames
(`.exprFrame`, `.pair₂`, `.popEnv`) into the sequential safe-tier `RS₁⁻` function `eDpStepValL`.

## Main definitions
- `eDpStepValExprFrameBranch`, `eDpStepValL`.

## Main results
- `seq_eDpStepValL`, `hasTypeRS1_eDpStepValL`, `evalVal_eDpStepValL`.
-/

public section

namespace Papers.arxiv_2205_10348

/-! ### Compiled Sub-Step 4: `.val` with Left Frames (`eDpStepValL`) -/

/-- Branch expression for `.val a` popping `.exprFrame e` (uses `.var 0 = (b, st)`,
`.var 3 = a`, `.var 6 = (fr, k')`). -/
@[expose] def eDpStepValExprFrameBranch (tbl : DpTables) (e : Expr) : Expr :=
  let E := tbl.exprs.length - 1
  let F := tbl.folds.length - 1
  let P := tbl.polys.length - 1
  let kTail := Expr.proj false (.var 6)
  match e with
  | .app (.lam z body) _ =>
    eMkDpState eDpHeap (eCtrlExpr E F P (idxOfExpr tbl.exprs body))
      (eConsS (.prod tyNat tyNat) (.pair (eNumeralS (idxOfVar tbl.vars z)) (.var 3)) eDpEnv)
      (eConsS (tyDpFrame E F P) (eFrPopEnv E F P) kTail) eDpMemos
  | .pair _ e₂ =>
    eMkDpState eDpHeap (eCtrlExpr E F P (idxOfExpr tbl.exprs e₂)) eDpEnv
      (eConsS (tyDpFrame E F P) (eFrPair2 E F P (.var 3)) kTail) eDpMemos
  | .proj fst _ =>
    let sel := if fst then eVertChild1S else eVertChild2S
    eMkDpState eDpHeap
      (eCtrlVal E F P (.app sel (.app eVtgGetS (.pair eDpB (.pair eDpHeap (.var 3))))))
      eDpEnv kTail eDpMemos
  | .inj left t₁ t₂ _ =>
    let sE := eStringLitS (NormTy.sum t₁ t₂).encodeBits
    let ndE := if left then eVertInj1S sE (.var 3) else eVertInj2S sE (.var 3)
    eMkDpState (eConsS tyVertex ndE eDpHeap)
      (eCtrlVal E F P (.app (eLenS tyVertex) (.pair eDpB eDpHeap))) eDpEnv kTail eDpMemos
  | .case _ x₁ e₁ x₂ e₂ =>
    .app (.lam 7 (.case (.app eVertIsInj1S (.var 7))
      8 (eMkDpState eDpHeap (eCtrlExpr E F P (idxOfExpr tbl.exprs e₁))
          (eConsS (.prod tyNat tyNat)
            (.pair (eNumeralS (idxOfVar tbl.vars x₁)) (.app eVertChild1S (.var 7))) eDpEnv)
          (eConsS (tyDpFrame E F P) (eFrPopEnv E F P) kTail) eDpMemos)
      9 (eMkDpState eDpHeap (eCtrlExpr E F P (idxOfExpr tbl.exprs e₂))
          (eConsS (.prod tyNat tyNat)
            (.pair (eNumeralS (idxOfVar tbl.vars x₂)) (.app eVertChild1S (.var 7))) eDpEnv)
          (eConsS (tyDpFrame E F P) (eFrPopEnv E F P) kTail) eDpMemos)))
      (.app eVtgGetS (.pair eDpB (.pair eDpHeap (.var 3))))
  | .constr P' _ =>
    let ndE := eVertMuS (eStringLitS (NormTy.mu P').encodeBits) (.var 3)
    eMkDpState (eConsS tyVertex ndE eDpHeap)
      (eCtrlVal E F P (.app (eLenS tyVertex) (.pair eDpB eDpHeap))) eDpEnv kTail eDpMemos
  | .destr _ _ =>
    eMkDpState eDpHeap
      (eCtrlVal E F P (.app eVertChild1S (.app eVtgGetS (.pair eDpB (.pair eDpHeap (.var 3))))))
      eDpEnv kTail eDpMemos
  | .fold P' γ (.lam z body) _ =>
    eMkDpState eDpHeap
      (eCtrlFoldCall E F P (eValFinS F (idxOfFold tbl.folds ⟨P', γ, z, body⟩)) (.var 3))
      eDpEnv
      (eConsS (tyDpFrame E F P) (eFrFoldExit E F P) kTail)
      (eConsS tyDpMemo (eNilS (.prod tyNat tyNat)) eDpMemos)
  | _ => eDpSt

/-- Compiled `.val` + left-frame (`exprFrame`, `pair₂`, `popEnv`) handler. -/
@[expose] def eDpStepValL (tbl : DpTables) : Expr :=
  let E := tbl.exprs.length - 1
  let F := tbl.folds.length - 1
  let P := tbl.polys.length - 1
  let kTail := Expr.proj false (.var 6)
  .lam 0 (.case eDpCtrl 1 eDpSt 2 (.case (.var 2)
    3 (.case (.destrS (polyList (tyDpFrame E F P)) eDpKont)
      5 eDpSt
      6 (.case (.proj true (.var 6))
        10 (.case (.var 10)
          12 (eCaseFinS E 99 (.var 12) fun i ↦
              match tbl.exprs[i.val]? with
              | some e => eDpStepValExprFrameBranch tbl e
              | none => eDpSt)
          13 (.case (.var 13)
            14 (let sPair := eConsS tyBool (eBoolS true) (eConsS tyBool (eBoolS true)
                  (.app (eAppendS tyBool) (.pair eDpB
                    (.pair (.app eVertTyStrS (.app eVtgGetS (.pair eDpB (.pair eDpHeap (.var 14)))))
                      (.app eVertTyStrS (.app eVtgGetS (.pair eDpB (.pair eDpHeap (.var 3)))))))))
                eMkDpState (eConsS tyVertex (eVertPairS sPair (.var 14) (.var 3)) eDpHeap)
                  (eCtrlVal E F P (.app (eLenS tyVertex) (.pair eDpB eDpHeap)))
                  eDpEnv kTail eDpMemos)
            15 (eMkDpState eDpHeap (eCtrlVal E F P (.var 3))
                  (.app (eTailS (.prod tyNat tyNat)) eDpEnv) kTail eDpMemos)))
        11 eDpSt))
    4 eDpSt))

/-- `eDpStepValL tbl` has sequential folds after erasure. -/
theorem seq_eDpStepValL (tbl : DpTables) :
    (eDpStepValL tbl).eraseRS1.allFoldsSequential = true := by
  have hbr : ∀ e, (eDpStepValExprFrameBranch tbl e).eraseRS1.allFoldsSequential = true := by
    intro e
    cases e with
    | app f _ =>
      cases f <;>
        simp [eDpStepValExprFrameBranch, seq_eNumeralS]
    | pair _ _ =>
      simp [eDpStepValExprFrameBranch]
    | proj fst _ =>
      cases fst <;>
        simp [eDpStepValExprFrameBranch, seq_eVertOps.2.1, seq_eVertOps.2.2.1, seq_eVtgGetS]
    | inj left _ _ _ =>
      cases left <;>
        simp [eDpStepValExprFrameBranch, seq_eStringLitS, seq_eLenS]
    | case _ _ _ _ _ =>
      simp [eDpStepValExprFrameBranch, seq_eNumeralS, seq_eVertOps.2.1,
        seq_eVertOps.2.2.2, seq_eVtgGetS]
    | constr _ _ =>
      simp [eDpStepValExprFrameBranch, seq_eStringLitS, seq_eLenS]
    | destr _ _ =>
      simp [eDpStepValExprFrameBranch, seq_eVertOps.2.1, seq_eVtgGetS]
    | fold _ _ f _ =>
      cases f <;>
        simp [eDpStepValExprFrameBranch, seq_eValFinS]
    | _ => rfl
  have hcf : (eCaseFinS (tbl.exprs.length - 1) 99 (.var 12) fun i ↦
      match tbl.exprs[i.val]? with
      | some e => eDpStepValExprFrameBranch tbl e
      | none => eDpSt).eraseRS1.allFoldsSequential = true :=
    seq_eCaseFinS (tbl.exprs.length - 1) 99 rfl fun i ↦ by
      cases tbl.exprs[i.val]? with
      | none => rfl
      | some e => exact hbr e
  simp [eDpStepValL, seq_eDpCtrl, seq_eDpSt, seq_eDpKont, seq_eDpHeap, seq_eDpEnv,
    seq_eDpMemos, seq_eMkDpState, seq_eTailS, seq_eVertOps.1, seq_eAppendS, seq_eLenS,
    seq_eVtgGetS, hcf]

private theorem hasTypeRS1_eDpValExprFrameBr (tbl : DpTables) (e : Expr) {Γ' : Ctx RTy}
    (h0 : Γ'.lookup 0 = some (.prod (.normMu polyNat)
      (safeTy (tyDpState (tbl.exprs.length - 1) (tbl.folds.length - 1) (tbl.polys.length - 1)))))
    (h3 : Γ'.lookup 3 = some (safeTy tyNat))
    (h6 : Γ'.lookup 6 = some (.prod
      (safeTy (tyDpFrame (tbl.exprs.length - 1) (tbl.folds.length - 1) (tbl.polys.length - 1)))
      (safeTy (tyDpKont (tbl.exprs.length - 1) (tbl.folds.length - 1) (tbl.polys.length - 1))))) :
    let E := tbl.exprs.length - 1
    let F := tbl.folds.length - 1
    let P := tbl.polys.length - 1
    HasTypeRS1 Γ' (eDpStepValExprFrameBranch tbl e) (.ground (safeTy (tyDpState E F P))) := by
  intro E F P
  have hP := hasTypeRS1_eDpProj (Γ := Γ') (E := E) (F := F) (P := P) h0
  have hv3 : HasTypeRS1 Γ' (.var 3) (.ground (safeTy tyNat)) :=
    hasTypeRS1_var_safe tyNat rfl h3 isInhabited_tyNat
  have hkT : ∀ Γ'', Γ''.lookup 6 = some (.prod (safeTy (tyDpFrame E F P))
        (safeTy (tyDpKont E F P))) →
      HasTypeRS1 Γ'' (.proj false (.var 6)) (.ground (safeTy (tyDpKont E F P))) :=
    fun _ h ↦ .proj (b := false)
      (hasTypeRS1_var_safe (.prod (tyDpFrame E F P) (tyDpKont E F P)) rfl h
        (by simp [NormTy.isInhabited, isInhabited_tyDpFrame]))
  have hPop : ∀ Γ'', HasTypeRS1 Γ'' (eFrPopEnv E F P) (.ground (safeTy (tyDpFrame E F P))) :=
    fun Γ'' ↦ hasTypeRS1_injS (b := true) (isInhabited_tyDpFrameL E) (isInhabited_tyDpFrameR F P)
      (hasTypeRS1_injS (b := false) (isInhabited_tyFin E) isInhabited_tyDpFrameLR
        (hasTypeRS1_injS (b := false) isInhabited_tyNat rfl (hasTypeRS1_eUnitS Γ'')))
  have hce : ∀ Γ'' idx, HasTypeRS1 Γ'' (eCtrlExpr E F P idx) (.ground (safeTy (tyDpCtrl E F P))) :=
    fun Γ'' idx ↦ hasTypeRS1_injS (b := true) (isInhabited_tyFin E) (isInhabited_tyDpCtrlT1 F P)
      (hasTypeRS1_eValFinS E idx Γ'')
  have hcv : ∀ Γ'' aE, HasTypeRS1 Γ'' aE (.ground (safeTy tyNat)) →
      HasTypeRS1 Γ'' (eCtrlVal E F P aE) (.ground (safeTy (tyDpCtrl E F P))) :=
    fun _ _ ha ↦ hasTypeRS1_injS (b := false) (isInhabited_tyFin E) (isInhabited_tyDpCtrlT1 F P)
      (hasTypeRS1_injS (b := true) isInhabited_tyNat (isInhabited_tyDpCtrlT2 F P) ha)
  cases e with
  | app f _ =>
    cases f with
    | lam z body =>
      exact hasTypeRS1_eMkDpState hP.2.2.1 (hce Γ' _)
        (hasTypeRS1_eConsS (by simp [NormTy.isInhabited])
          (.pair (hasTypeRS1_eNumeralS Γ' _) hv3) hP.2.2.2.2.1)
        (hasTypeRS1_eConsS (isInhabited_tyDpFrame E F P) (hPop Γ') (hkT Γ' h6)) hP.2.2.2.2.2.2
    | _ => exact hP.2.1
  | pair _ _ =>
    exact hasTypeRS1_eMkDpState hP.2.2.1 (hce Γ' _) hP.2.2.2.2.1
      (hasTypeRS1_eConsS (isInhabited_tyDpFrame E F P)
        (hasTypeRS1_injS (b := true) (isInhabited_tyDpFrameL E) (isInhabited_tyDpFrameR F P)
          (hasTypeRS1_injS (b := false) (isInhabited_tyFin E) isInhabited_tyDpFrameLR
            (hasTypeRS1_injS (b := true) isInhabited_tyNat rfl hv3))) (hkT Γ' h6))
      hP.2.2.2.2.2.2
  | proj fst _ =>
    have hsel : HasTypeRS1 Γ' (if fst then eVertChild1S else eVertChild2S)
        (.arrow (safeTy tyVertex) (safeTy tyNat)) := by
      cases fst
      · exact hasTypeRS1_eVertChild2S Γ'
      · exact hasTypeRS1_eVertChild1S Γ'
    exact hasTypeRS1_eMkDpState hP.2.2.1
      (hcv Γ' _ (.app hsel (.app (hasTypeRS1_eVtgGetS Γ') (.pair hP.1 (.pair hP.2.2.1 hv3)))))
      hP.2.2.2.2.1 (hkT Γ' h6) hP.2.2.2.2.2.2
  | inj left t₁ t₂ _ =>
    have hnd : HasTypeRS1 Γ'
        (if left then eVertInj1S (eStringLitS (NormTy.sum t₁ t₂).encodeBits) (.var 3)
          else eVertInj2S (eStringLitS (NormTy.sum t₁ t₂).encodeBits) (.var 3))
        (.ground (safeTy tyVertex)) := by
      cases left
      · exact hasTypeRS1_eVertInj2S (hasTypeRS1_eStringLitS Γ' _) hv3
      · exact hasTypeRS1_eVertInj1S (hasTypeRS1_eStringLitS Γ' _) hv3
    exact hasTypeRS1_eMkDpState (hasTypeRS1_eConsS isInhabited_tyVertex hnd hP.2.2.1)
      (hcv Γ' _ (.app (hasTypeRS1_eLenS isInhabited_tyVertex Γ') (.pair hP.1 hP.2.2.1)))
      hP.2.2.2.2.1 (hkT Γ' h6) hP.2.2.2.2.2.2
  | case _ x₁ e₁ x₂ e₂ =>
    refine .app (.lam (by simp) ?_)
      (.app (hasTypeRS1_eVtgGetS Γ') (.pair hP.1 (.pair hP.2.2.1 hv3)))
    let Γ₇ := Γ'.extend 7 (safeTy tyVertex)
    change HasTypeRS1 Γ₇ _ _
    have hv7 : ∀ Γ'', Γ''.lookup 7 = some (safeTy tyVertex) →
        HasTypeRS1 Γ'' (.var 7) (.ground (safeTy tyVertex)) :=
      fun _ h ↦ hasTypeRS1_var_safe tyVertex rfl h isInhabited_tyVertex
    refine .case (Or.inr (by simp)) (.app (hasTypeRS1_eVertIsInj1S Γ₇) (hv7 Γ₇ (by simp [Γ₇])))
      ?_ ?_
    · let Γ₈ := Γ₇.extend 8 (safeTy .unit)
      have hP8 := hasTypeRS1_eDpProj (Γ := Γ₈) (E := E) (F := F) (P := P)
        (by simp [Γ₈, Γ₇, h0, E, F, P])
      exact hasTypeRS1_eMkDpState hP8.2.2.1 (hce Γ₈ _)
        (hasTypeRS1_eConsS (by simp [NormTy.isInhabited])
          (.pair (hasTypeRS1_eNumeralS Γ₈ _)
            (.app (hasTypeRS1_eVertChild1S Γ₈) (hv7 Γ₈ (by simp [Γ₈, Γ₇])))) hP8.2.2.2.2.1)
        (hasTypeRS1_eConsS (isInhabited_tyDpFrame E F P) (hPop Γ₈)
          (hkT Γ₈ (by simp [Γ₈, Γ₇, h6, E, F, P]))) hP8.2.2.2.2.2.2
    · let Γ₉ := Γ₇.extend 9 (safeTy .unit)
      have hP9 := hasTypeRS1_eDpProj (Γ := Γ₉) (E := E) (F := F) (P := P)
        (by simp [Γ₉, Γ₇, h0, E, F, P])
      exact hasTypeRS1_eMkDpState hP9.2.2.1 (hce Γ₉ _)
        (hasTypeRS1_eConsS (by simp [NormTy.isInhabited])
          (.pair (hasTypeRS1_eNumeralS Γ₉ _)
            (.app (hasTypeRS1_eVertChild1S Γ₉) (hv7 Γ₉ (by simp [Γ₉, Γ₇])))) hP9.2.2.2.2.1)
        (hasTypeRS1_eConsS (isInhabited_tyDpFrame E F P) (hPop Γ₉)
          (hkT Γ₉ (by simp [Γ₉, Γ₇, h6, E, F, P]))) hP9.2.2.2.2.2.2
  | constr P' _ =>
    exact hasTypeRS1_eMkDpState
      (hasTypeRS1_eConsS isInhabited_tyVertex
        (hasTypeRS1_eVertMuS (hasTypeRS1_eStringLitS Γ' _) hv3) hP.2.2.1)
      (hcv Γ' _ (.app (hasTypeRS1_eLenS isInhabited_tyVertex Γ') (.pair hP.1 hP.2.2.1)))
      hP.2.2.2.2.1 (hkT Γ' h6) hP.2.2.2.2.2.2
  | destr _ _ =>
    exact hasTypeRS1_eMkDpState hP.2.2.1
      (hcv Γ' _ (.app (hasTypeRS1_eVertChild1S Γ')
        (.app (hasTypeRS1_eVtgGetS Γ') (.pair hP.1 (.pair hP.2.2.1 hv3)))))
      hP.2.2.2.2.1 (hkT Γ' h6) hP.2.2.2.2.2.2
  | fold P' γ f _ =>
    cases f with
    | lam z body =>
      exact hasTypeRS1_eMkDpState hP.2.2.1
        (hasTypeRS1_injS (b := false) (isInhabited_tyFin E) (isInhabited_tyDpCtrlT1 F P)
          (hasTypeRS1_injS (b := false) isInhabited_tyNat (isInhabited_tyDpCtrlT2 F P)
            (hasTypeRS1_injS (b := true) (by simp [NormTy.isInhabited])
              (by simp [NormTy.isInhabited]) (.pair (hasTypeRS1_eValFinS F _ Γ') hv3))))
        hP.2.2.2.2.1
        (hasTypeRS1_eConsS (isInhabited_tyDpFrame E F P)
          (hasTypeRS1_injS (b := false) (isInhabited_tyDpFrameL E) (isInhabited_tyDpFrameR F P)
            (hasTypeRS1_injS (b := false) (isInhabited_tyDpFrameRL F P) (isInhabited_tyDpFrameRR F)
              (hasTypeRS1_injS (b := false) (by simp [NormTy.isInhabited]) isInhabited_tyDpFrameRRR
                (hasTypeRS1_injS (b := false) isInhabited_tyNat rfl (hasTypeRS1_eUnitS Γ')))))
          (hkT Γ' h6))
        (hasTypeRS1_eConsS isInhabited_tyDpMemo
          (hasTypeRS1_eNilS (by simp [NormTy.isInhabited]) Γ') hP.2.2.2.2.2.2)
    | _ => exact hP.2.1
  | _ => exact hP.2.1

/-- Typing of `eDpStepValL tbl`. -/
theorem hasTypeRS1_eDpStepValL (tbl : DpTables) (Γ : Ctx RTy) :
    let E := tbl.exprs.length - 1
    let F := tbl.folds.length - 1
    let P := tbl.polys.length - 1
    HasTypeRS1 Γ (eDpStepValL tbl)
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
      hv6) ?_ ((hasTypeRS1_eDpProj (E := E) (F := F) (P := P) (by simp [Γ₆, Γ₃, Γ₂, Γ₀])).2.1)
  let Γ₁₀ := Γ₆.extend 10 (safeTy (tyDpFrameL E))
  change HasTypeRS1 Γ₁₀ _ _
  refine .case (Or.inr (by simp))
    (hasTypeRS1_var_safe (tyDpFrameL E) (τ := .sum (safeTy (tyFin E)) (safeTy tyDpFrameLR))
      rfl (by simp [Γ₁₀]) (isInhabited_tyDpFrameL E)) ?_ ?_
  · let Γ₁₂ := Γ₁₀.extend 12 (safeTy (tyFin E))
    change HasTypeRS1 Γ₁₂ _ _
    have hfv : ∀ i : Fin (E + 1),
        99 ∉ (match tbl.exprs[i.val]? with
          | some e => eDpStepValExprFrameBranch tbl e | none => eDpSt).fv := by
      intro i
      let Γf : Ctx RTy := [(0, .prod (.normMu polyNat) (safeTy (tyDpState E F P))),
        (3, safeTy tyNat), (6, .prod (safeTy (tyDpFrame E F P)) (safeTy (tyDpKont E F P)))]
      refine not_mem_fv_of_hasTypeRS1 (τ := .ground (safeTy (tyDpState E F P))) (Γ := Γf) ?_
        (by simp [Γf])
      cases tbl.exprs[i.val]? with
      | none =>
        exact (hasTypeRS1_eDpProj (E := E) (F := F) (P := P) (by simp [Γf])).2.1
      | some e =>
        exact hasTypeRS1_eDpValExprFrameBr tbl e
          (by simp [Γf, E, F, P]) (by simp [Γf])
          (by simp [Γf, E, F, P])
    refine hasTypeRS1_eCaseFinS E 99 (by simp) hfv
      (hasTypeRS1_var_safe (tyFin E) rfl (by simp [Γ₁₂]) (isInhabited_tyFin E))
      fun i ↦ ?_
    cases tbl.exprs[i.val]? with
    | none =>
      exact (hasTypeRS1_eDpProj (E := E) (F := F) (P := P)
        (by simp [Γ₁₂, Γ₁₀, Γ₆, Γ₃, Γ₂, Γ₀])).2.1
    | some e =>
      exact hasTypeRS1_eDpValExprFrameBr tbl e
        (by simp [Γ₁₂, Γ₁₀, Γ₆, Γ₃, Γ₂, Γ₀, E, F, P]) (by simp [Γ₁₂, Γ₁₀, Γ₆, Γ₃])
        (by simp [Γ₁₂, Γ₁₀, Γ₆, E, F, P])
  · let Γ₁₃ := Γ₁₀.extend 13 (safeTy tyDpFrameLR)
    change HasTypeRS1 Γ₁₃ _ _
    refine .case (Or.inr (by simp))
      (hasTypeRS1_var_safe tyDpFrameLR (τ := .sum (safeTy tyNat) (safeTy .unit))
        rfl (by simp [Γ₁₃]) isInhabited_tyDpFrameLR) ?_ ?_
    · let Γ₁₄ := Γ₁₃.extend 14 (safeTy tyNat)
      change HasTypeRS1 Γ₁₄ _ _
      have hP14 := hasTypeRS1_eDpProj (Γ := Γ₁₄) (E := E) (F := F) (P := P)
        (by simp [Γ₁₄, Γ₁₃, Γ₁₀, Γ₆, Γ₃, Γ₂, Γ₀])
      have hv14 : HasTypeRS1 Γ₁₄ (.var 14) (.ground (safeTy tyNat)) :=
        hasTypeRS1_var_safe tyNat rfl (by simp [Γ₁₄]) isInhabited_tyNat
      have hv3 : HasTypeRS1 Γ₁₄ (.var 3) (.ground (safeTy tyNat)) :=
        hasTypeRS1_var_safe tyNat rfl (by simp [Γ₁₄, Γ₁₃, Γ₁₀, Γ₆, Γ₃]) isInhabited_tyNat
      have hkT : HasTypeRS1 Γ₁₄ (.proj false (.var 6)) (.ground (safeTy (tyDpKont E F P))) :=
        .proj (b := false) (hasTypeRS1_var_safe (.prod (tyDpFrame E F P) (tyDpKont E F P)) rfl
          (by simp [Γ₁₄, Γ₁₃, Γ₁₀, Γ₆, safeTy_prod])
          ((Bool.and_eq_true _ _).mpr ⟨isInhabited_tyDpFrame E F P, isInhabited_tyDpKont E F P⟩))
      have hs1 : HasTypeRS1 Γ₁₄ (.app eVertTyStrS (.app eVtgGetS
            (.pair eDpB (.pair eDpHeap (.var 14))))) (.ground (safeTy tyString)) :=
        .app (hasTypeRS1_eVertTyStrS Γ₁₄)
          (.app (hasTypeRS1_eVtgGetS Γ₁₄) (.pair hP14.1 (.pair hP14.2.2.1 hv14)))
      have hs2 : HasTypeRS1 Γ₁₄ (.app eVertTyStrS (.app eVtgGetS
            (.pair eDpB (.pair eDpHeap (.var 3))))) (.ground (safeTy tyString)) :=
        .app (hasTypeRS1_eVertTyStrS Γ₁₄)
          (.app (hasTypeRS1_eVtgGetS Γ₁₄) (.pair hP14.1 (.pair hP14.2.2.1 hv3)))
      have hsP : HasTypeRS1 Γ₁₄ (eConsS tyBool (eBoolS true) (eConsS tyBool (eBoolS true)
            (.app (eAppendS tyBool) (.pair eDpB (.pair
              (.app eVertTyStrS (.app eVtgGetS (.pair eDpB (.pair eDpHeap (.var 14)))))
              (.app eVertTyStrS (.app eVtgGetS (.pair eDpB (.pair eDpHeap (.var 3))))))))))
          (.ground (safeTy tyString)) :=
        hasTypeRS1_eConsS isInhabited_tyBool (hasTypeRS1_eBoolS true Γ₁₄)
          (hasTypeRS1_eConsS isInhabited_tyBool (hasTypeRS1_eBoolS true Γ₁₄)
            (.app (hasTypeRS1_eAppendS isInhabited_tyBool Γ₁₄) (.pair hP14.1 (.pair hs1 hs2))))
      exact hasTypeRS1_eMkDpState
        (hasTypeRS1_eConsS isInhabited_tyVertex (hasTypeRS1_eVertPairS hsP hv14 hv3) hP14.2.2.1)
        (hasTypeRS1_injS (b := false) (isInhabited_tyFin E) (isInhabited_tyDpCtrlT1 F P)
          (hasTypeRS1_injS (b := true) isInhabited_tyNat (isInhabited_tyDpCtrlT2 F P)
            (.app (hasTypeRS1_eLenS isInhabited_tyVertex Γ₁₄) (.pair hP14.1 hP14.2.2.1))))
        hP14.2.2.2.2.1 hkT hP14.2.2.2.2.2.2
    · let Γ₁₅ := Γ₁₃.extend 15 (safeTy .unit)
      have hP15 := hasTypeRS1_eDpProj (Γ := Γ₁₅) (E := E) (F := F) (P := P)
        (by simp [Γ₁₅, Γ₁₃, Γ₁₀, Γ₆, Γ₃, Γ₂, Γ₀])
      have hv3 : HasTypeRS1 Γ₁₅ (.var 3) (.ground (safeTy tyNat)) :=
        hasTypeRS1_var_safe tyNat rfl (by simp [Γ₁₅, Γ₁₃, Γ₁₀, Γ₆, Γ₃]) isInhabited_tyNat
      have hkT : HasTypeRS1 Γ₁₅ (.proj false (.var 6)) (.ground (safeTy (tyDpKont E F P))) :=
        .proj (b := false) (hasTypeRS1_var_safe (.prod (tyDpFrame E F P) (tyDpKont E F P)) rfl
          (by simp [Γ₁₅, Γ₁₃, Γ₁₀, Γ₆, safeTy_prod])
          ((Bool.and_eq_true _ _).mpr ⟨isInhabited_tyDpFrame E F P, isInhabited_tyDpKont E F P⟩))
      exact hasTypeRS1_eMkDpState hP15.2.2.1
        (hasTypeRS1_injS (b := false) (isInhabited_tyFin E) (isInhabited_tyDpCtrlT1 F P)
          (hasTypeRS1_injS (b := true) isInhabited_tyNat (isInhabited_tyDpCtrlT2 F P) hv3))
        (.app (hasTypeRS1_eTailS (by simp [NormTy.isInhabited]) Γ₁₅) hP15.2.2.2.2.1)
        hkT hP15.2.2.2.2.2.2

/-- Exact `EvalVal` semantics of `eDpStepValL tbl` on active `.val` steps with left-half frames
(`.exprFrame`, `.pair₂`, `.popEnv`). -/
theorem evalVal_eDpStepValL {tbl : DpTables} {U_all : Finset NormTy}
    {eArg : Expr} {ρ : ValEnv} {b : ℕ} {H : List VNode} {a : ℕ}
    {env : List (ℕ × ℕ)} {fr : DpCekFrame} {k' : List DpCekFrame}
    {ms : List (List (ℕ × ℕ))} {s' : DpCekState}
    (hfrL : (∃ e, fr = .exprFrame e) ∨ (∃ a₁, fr = .pair₂ a₁) ∨ fr = .popEnv)
    (hIn : (⟨H, .val a, env, fr :: k', ms⟩ : DpCekState).InTable tbl U_all)
    (hstep : dpCekStep ⟨H, .val a, env, fr :: k', ms⟩ = some s')
    (hb_H : H.length ≤ b) (hb_ty : maxTyBits U_all ≤ b)
    (heArg : EvalVal eArg ρ
      (.pair tyNat (tyDpState (tbl.exprs.length - 1) (tbl.folds.length - 1) (tbl.polys.length - 1))
        (ValTree.ofNat b) (encDpState tbl ⟨H, .val a, env, fr :: k', ms⟩))) :
    EvalVal (.app (eDpStepValL tbl) eArg) ρ (encDpState tbl s') := by
  let E := tbl.exprs.length - 1
  let F := tbl.folds.length - 1
  let P := tbl.polys.length - 1
  let s : DpCekState := ⟨H, .val a, env, fr :: k', ms⟩
  let arg0 := ValTree.pair tyNat (tyDpState E F P) (ValTree.ofNat b) (encDpState tbl s)
  have ha_lt : a < H.length := hIn.2.1
  have hfr_in : fr.InTable tbl H.length := hIn.2.2.2.1 fr List.mem_cons_self
  refine .app heArg ?_
  let ρ0 := ρ.extend 0 arg0
  change EvalVal _ ρ0 _
  have hP0 := evalVal_eDpProj (EvalVal.var (x := 0) (ρ := ρ0) (v := arg0) (by simp [ρ0, arg0]))
  refine evalVal_case_false hP0.2.2.2.1 ?_
  refine evalVal_case_true (.var rfl) ?_
  let v2 := ValTree.inj true tyNat (tyDpCtrlT2 F P) (ValTree.ofNat a)
  let ρ3 := (ρ0.extend 2 v2).extend 3 (ValTree.ofNat a)
  change EvalVal _ ρ3 _
  have hP3 := evalVal_eDpProj (EvalVal.var (x := 0) (ρ := ρ3) (v := arg0) (by simp [ρ3, ρ0, arg0]))
  refine evalVal_case_false (.destrS hP3.2.2.2.2.2.1) ?_
  let v6 := ValTree.pair (tyDpFrame E F P) (tyDpKont E F P) (encDpFrame tbl fr) (encDpKont tbl k')
  let ρ6 := ρ3.extend 6 v6
  change EvalVal _ ρ6 _
  have hv6 : EvalVal (.var 6) ρ6 v6 := EvalVal.var (by simp [ρ6, v6])
  rcases hfrL with ⟨e, rfl⟩ | ⟨a₁, rfl⟩ | rfl
  · -- `.exprFrame e`
    refine evalVal_case_true (evalVal_proj_true hv6) ?_
    refine evalVal_case_true (.var rfl) ?_
    let v10 := ValTree.inj true (tyFin E) tyDpFrameLR (valFin E (idxOfExpr tbl.exprs e))
    let ρ12 := (ρ6.extend 10 v10).extend 12 (valFin E (idxOfExpr tbl.exprs e))
    change EvalVal _ ρ12 _
    obtain ⟨hlt_e, hget_e⟩ := idxOfExpr_spec hfr_in
    have hfv : ∀ i : Fin (E + 1),
        99 ∉ (match tbl.exprs[i.val]? with
          | some e' => eDpStepValExprFrameBranch tbl e' | none => eDpSt).fv := by
      intro i
      let Γf : Ctx RTy := [(0, .prod (.normMu polyNat) (safeTy (tyDpState E F P))),
        (3, safeTy tyNat), (6, .prod (safeTy (tyDpFrame E F P)) (safeTy (tyDpKont E F P)))]
      refine not_mem_fv_of_hasTypeRS1 (τ := .ground (safeTy (tyDpState E F P))) (Γ := Γf) ?_
        (by simp [Γf])
      cases tbl.exprs[i.val]? with
      | none =>
        exact (hasTypeRS1_eDpProj (E := E) (F := F) (P := P) (by simp [Γf])).2.1
      | some e' =>
        exact hasTypeRS1_eDpValExprFrameBr tbl e'
          (by simp [Γf, E, F, P]) (by simp [Γf])
          (by simp [Γf, E, F, P])
    refine evalVal_eCaseFinS E 99 (k := idxOfExpr tbl.exprs e) (by omega) hfv
      (.var (by simp [ρ12])) ?_
    simp only [List.getElem?_eq_getElem hlt_e, hget_e]
    have hP12 := evalVal_eDpProj (EvalVal.var (x := 0) (ρ := ρ12) (v := arg0)
      (by simp [ρ12, ρ6, ρ3, ρ0, arg0]))
    have hv3_12 : EvalVal (.var 3) ρ12 (ValTree.ofNat a) :=
      EvalVal.var (by simp [ρ12, ρ6, ρ3])
    have hkT_12 : EvalVal (.proj false (.var 6)) ρ12 (encDpKont tbl k') :=
      evalVal_proj_false (EvalVal.var (x := 6) (ρ := ρ12) (v := v6) (by simp [ρ12, ρ6, v6]))
    have hlen_ev : EvalVal (.app (eLenS tyVertex) (.pair eDpB eDpHeap)) ρ12
        (ValTree.ofNat H.length) := by
      have h1 := evalVal_eLenS (α := tyVertex) (vs := H.reverse.map encVNode)
        (fun u hu ↦ by obtain ⟨nd, _, rfl⟩ := List.mem_map.mp hu; exact hasType_encVNode nd)
        (by simpa using hb_H)
        (evalVal_pair' (ValTree.hasType_ofNat b) (hasType_encVtgNodes H) hP12.1 hP12.2.2.1)
      simpa using h1
    cases e with
    | app f _ =>
      cases f with
      | lam z body =>
        simp only [
          dpCekStep_val_app,
          Option.some.injEq] at hstep; subst hstep
        have henv_ev : EvalVal (eConsS (.prod tyNat tyNat)
              (.pair (eNumeralS (idxOfVar tbl.vars z)) (.var 3)) eDpEnv) ρ12
            (encDpEnv tbl ((z, a) :: env)) :=
          evalVal_eConsS (.pair (ValTree.hasType_ofNat _) (ValTree.hasType_ofNat a))
            (fun u hu ↦ by
              obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu
              obtain ⟨r, _, rfl⟩ := List.mem_map.mp hq
              exact .pair (ValTree.hasType_ofNat _) (ValTree.hasType_ofNat _))
            (evalVal_pair' (ValTree.hasType_ofNat _) (ValTree.hasType_ofNat a)
              (evalVal_eNumeralS ρ12 _) hv3_12) hP12.2.2.2.2.1
        have hk_ev : EvalVal (eConsS (tyDpFrame E F P) (eFrPopEnv E F P) (.proj false (.var 6)))
            ρ12 (encDpKont tbl (.popEnv :: k')) :=
          evalVal_eConsS (hasType_encDpFrame tbl .popEnv)
            (fun u hu ↦ by obtain ⟨x, _, rfl⟩ := List.mem_map.mp hu; exact hasType_encDpFrame tbl x)
            (.inj (.inj (.inj (evalVal_eUnitS ρ12)))) hkT_12
        exact evalVal_eMkDpState hP12.2.2.1 (.inj (evalVal_eValFinS E _ ρ12)) henv_ev hk_ev
          hP12.2.2.2.2.2.2
      | _ => cases hstep
    | pair _ e₂ =>
      simp only [
        dpCekStep_val_pair,
        Option.some.injEq] at hstep; subst hstep
      have hk_ev : EvalVal (eConsS (tyDpFrame E F P) (eFrPair2 E F P (.var 3))
            (.proj false (.var 6))) ρ12 (encDpKont tbl (.pair₂ a :: k')) :=
        evalVal_eConsS (hasType_encDpFrame tbl (.pair₂ a))
          (fun u hu ↦ by obtain ⟨x, _, rfl⟩ := List.mem_map.mp hu; exact hasType_encDpFrame tbl x)
          (.inj (.inj (.inj hv3_12))) hkT_12
      exact evalVal_eMkDpState hP12.2.2.1 (.inj (evalVal_eValFinS E _ ρ12)) hP12.2.2.2.2.1
        hk_ev hP12.2.2.2.2.2.2
    | proj fst _ =>
      simp only [
        dpCekStep_val_proj] at hstep
      cases hnd : H[a]? with
      | none => simp [hnd] at hstep
      | some nd =>
        cases nd with
        | pair t₁ t₂ c₁ c₂ =>
          simp only [hnd, Option.some.injEq] at hstep; subst hstep
          have hget_nd : H[a]'ha_lt = .pair t₁ t₂ c₁ c₂ := by
            rw [List.getElem?_eq_getElem ha_lt, Option.some.injEq] at hnd; exact hnd
          have hg := evalVal_eVtgGetS ha_lt hb_H
            (evalVal_pair' (ValTree.hasType_ofNat b)
              (.pair (hasType_encVtgNodes H) (ValTree.hasType_ofNat a))
              hP12.1 (evalVal_pair' (hasType_encVtgNodes H) (ValTree.hasType_ofNat a)
                hP12.2.2.1 hv3_12))
          rw [hget_nd] at hg
          have hc_ev : EvalVal (.app (if fst then eVertChild1S else eVertChild2S)
                (.app eVtgGetS (.pair eDpB (.pair eDpHeap (.var 3))))) ρ12
              (ValTree.ofNat (if fst then c₁ else c₂)) := by
            cases fst
            · exact evalVal_eVertChild2S_pair hg
            · exact evalVal_eVertChild1S_pair hg
          exact evalVal_eMkDpState hP12.2.2.1 (.inj (.inj hc_ev)) hP12.2.2.2.2.1
            hkT_12 hP12.2.2.2.2.2.2
        | _ => simp [hnd] at hstep
    | inj left t₁ t₂ _ =>
      simp only [
        dpCekStep_val_inj,
        Option.some.injEq] at hstep; subst hstep
      have hnd_ev : EvalVal (if left then eVertInj1S (eStringLitS (NormTy.sum t₁ t₂).encodeBits)
            (.var 3) else eVertInj2S (eStringLitS (NormTy.sum t₁ t₂).encodeBits) (.var 3))
          ρ12 (encVNode (.inj left t₁ t₂ a)) := by
        cases left
        · exact evalVal_eVertInj2S (evalVal_eStringLitS ρ12 _) hv3_12
        · exact evalVal_eVertInj1S (evalVal_eStringLitS ρ12 _) hv3_12
      have hH_ev : EvalVal (eConsS tyVertex
            (if left then eVertInj1S (eStringLitS (NormTy.sum t₁ t₂).encodeBits) (.var 3)
              else eVertInj2S (eStringLitS (NormTy.sum t₁ t₂).encodeBits) (.var 3)) eDpHeap) ρ12
          (encVtgNodes (H ++ [.inj left t₁ t₂ a])) := by
        rw [← encVtgNodes_append_singleton]
        exact evalVal_eConsS (hasType_encVNode _)
          (fun u hu ↦ by obtain ⟨nd, _, rfl⟩ := List.mem_map.mp hu; exact hasType_encVNode nd)
          hnd_ev hP12.2.2.1
      exact evalVal_eMkDpState hH_ev (.inj (.inj hlen_ev)) hP12.2.2.2.2.1 hkT_12 hP12.2.2.2.2.2.2
    | case _ x₁ e₁ x₂ e₂ =>
      simp only [
        dpCekStep_val_case] at hstep
      cases hnd : H[a]? with
      | none => simp [hnd] at hstep
      | some nd =>
        cases nd with
        | inj b_u t₁ t₂ c =>
          simp only [hnd, Option.some.injEq] at hstep; subst hstep
          have hget_nd : H[a]'ha_lt = .inj b_u t₁ t₂ c := by
            rw [List.getElem?_eq_getElem ha_lt, Option.some.injEq] at hnd; exact hnd
          have hg := evalVal_eVtgGetS ha_lt hb_H
            (evalVal_pair' (ValTree.hasType_ofNat b)
              (.pair (hasType_encVtgNodes H) (ValTree.hasType_ofNat a))
              hP12.1 (evalVal_pair' (hasType_encVtgNodes H) (ValTree.hasType_ofNat a)
                hP12.2.2.1 hv3_12))
          rw [hget_nd] at hg
          refine .app hg ?_
          let ρ7 := ρ12.extend 7 (encVNode (.inj b_u t₁ t₂ c))
          change EvalVal _ ρ7 _
          have his_ev := evalVal_eVertIsInj1S_inj (EvalVal.var (x := 7) (ρ := ρ7)
            (v := encVNode (.inj b_u t₁ t₂ c)) (by simp [ρ7]))
          cases b_u with
          | true =>
            simp only [↓reduceIte]
            refine evalVal_case_true his_ev ?_
            let ρ8 := ρ7.extend 8 .unit
            change EvalVal _ ρ8 _
            have hP8 := evalVal_eDpProj (EvalVal.var (x := 0) (ρ := ρ8) (v := arg0)
              (by simp [ρ8, ρ7, ρ12, ρ6, ρ3, ρ0, arg0]))
            have hkT_8 : EvalVal (.proj false (.var 6)) ρ8 (encDpKont tbl k') :=
              evalVal_proj_false (EvalVal.var (x := 6) (ρ := ρ8) (v := v6)
                (by simp [ρ8, ρ7, ρ12, ρ6, v6]))
            have hc_ev := evalVal_eVertChild1S_inj (EvalVal.var (x := 7) (ρ := ρ8)
              (v := encVNode (.inj true t₁ t₂ c)) (by simp [ρ8, ρ7]))
            exact evalVal_eMkDpState hP8.2.2.1 (.inj (evalVal_eValFinS E _ ρ8))
              (evalVal_eConsS (.pair (ValTree.hasType_ofNat _) (ValTree.hasType_ofNat c))
                (fun u hu ↦ by
                  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu
                  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hq
                  exact .pair (ValTree.hasType_ofNat _) (ValTree.hasType_ofNat _))
                (evalVal_pair' (ValTree.hasType_ofNat _) (ValTree.hasType_ofNat c)
                  (evalVal_eNumeralS ρ8 _) hc_ev) hP8.2.2.2.2.1)
              (evalVal_eConsS (hasType_encDpFrame tbl .popEnv)
                (fun u hu ↦ by
                  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hu; exact hasType_encDpFrame tbl x)
                (.inj (.inj (.inj (evalVal_eUnitS ρ8)))) hkT_8)
              hP8.2.2.2.2.2.2
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine evalVal_case_false his_ev ?_
            let ρ9 := ρ7.extend 9 .unit
            change EvalVal _ ρ9 _
            have hP9 := evalVal_eDpProj (EvalVal.var (x := 0) (ρ := ρ9) (v := arg0)
              (by simp [ρ9, ρ7, ρ12, ρ6, ρ3, ρ0, arg0]))
            have hkT_9 : EvalVal (.proj false (.var 6)) ρ9 (encDpKont tbl k') :=
              evalVal_proj_false (EvalVal.var (x := 6) (ρ := ρ9) (v := v6)
                (by simp [ρ9, ρ7, ρ12, ρ6, v6]))
            have hc_ev := evalVal_eVertChild1S_inj (EvalVal.var (x := 7) (ρ := ρ9)
              (v := encVNode (.inj false t₁ t₂ c)) (by simp [ρ9, ρ7]))
            exact evalVal_eMkDpState hP9.2.2.1 (.inj (evalVal_eValFinS E _ ρ9))
              (evalVal_eConsS (.pair (ValTree.hasType_ofNat _) (ValTree.hasType_ofNat c))
                (fun u hu ↦ by
                  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu
                  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hq
                  exact .pair (ValTree.hasType_ofNat _) (ValTree.hasType_ofNat _))
                (evalVal_pair' (ValTree.hasType_ofNat _) (ValTree.hasType_ofNat c)
                  (evalVal_eNumeralS ρ9 _) hc_ev) hP9.2.2.2.2.1)
              (evalVal_eConsS (hasType_encDpFrame tbl .popEnv)
                (fun u hu ↦ by
                  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hu; exact hasType_encDpFrame tbl x)
                (.inj (.inj (.inj (evalVal_eUnitS ρ9)))) hkT_9)
              hP9.2.2.2.2.2.2
        | _ => simp [hnd] at hstep
    | constr P' _ =>
      simp only [
        dpCekStep_val_constr,
        Option.some.injEq] at hstep; subst hstep
      have hH_ev : EvalVal (eConsS tyVertex
            (eVertMuS (eStringLitS (NormTy.mu P').encodeBits) (.var 3)) eDpHeap) ρ12
          (encVtgNodes (H ++ [.constr P' a])) := by
        rw [← encVtgNodes_append_singleton]
        exact evalVal_eConsS (hasType_encVNode _)
          (fun u hu ↦ by obtain ⟨nd, _, rfl⟩ := List.mem_map.mp hu; exact hasType_encVNode nd)
          (evalVal_eVertMuS (evalVal_eStringLitS ρ12 _) hv3_12) hP12.2.2.1
      exact evalVal_eMkDpState hH_ev (.inj (.inj hlen_ev)) hP12.2.2.2.2.1 hkT_12 hP12.2.2.2.2.2.2
    | destr _ _ =>
      simp only [
        dpCekStep_val_destr] at hstep
      cases hnd : H[a]? with
      | none => simp [hnd] at hstep
      | some nd =>
        cases nd with
        | constr P' c =>
          simp only [hnd, Option.some.injEq] at hstep; subst hstep
          have hget_nd : H[a]'ha_lt = .constr P' c := by
            rw [List.getElem?_eq_getElem ha_lt, Option.some.injEq] at hnd; exact hnd
          have hg := evalVal_eVtgGetS ha_lt hb_H
            (evalVal_pair' (ValTree.hasType_ofNat b)
              (.pair (hasType_encVtgNodes H) (ValTree.hasType_ofNat a))
              hP12.1 (evalVal_pair' (hasType_encVtgNodes H) (ValTree.hasType_ofNat a)
                hP12.2.2.1 hv3_12))
          rw [hget_nd] at hg
          exact evalVal_eMkDpState hP12.2.2.1 (.inj (.inj (evalVal_eVertChild1S_constr hg)))
            hP12.2.2.2.2.1 hkT_12 hP12.2.2.2.2.2.2
        | _ => simp [hnd] at hstep
    | fold P' γ f _ =>
      cases f with
      | lam z body =>
        simp only [
          dpCekStep_val_fold,
          Option.some.injEq] at hstep; subst hstep
        exact evalVal_eMkDpState hP12.2.2.1
          (.inj (.inj (.inj (evalVal_pair' (hasType_valFin F _) (ValTree.hasType_ofNat a)
            (evalVal_eValFinS F _ ρ12) hv3_12))))
          hP12.2.2.2.2.1
          (evalVal_eConsS (hasType_encDpFrame tbl .foldExit)
            (fun u hu ↦ by obtain ⟨x, _, rfl⟩ := List.mem_map.mp hu; exact hasType_encDpFrame tbl x)
            (.inj (.inj (.inj (.inj (evalVal_eUnitS ρ12))))) hkT_12)
          (evalVal_eConsS (hasType_encDpMemo [])
            (fun u hu ↦ by obtain ⟨m, _, rfl⟩ := List.mem_map.mp hu; exact hasType_encDpMemo m)
            (evalVal_eNilS (.prod tyNat tyNat) ρ12) hP12.2.2.2.2.2.2)
      | _ => cases hstep
    | _ => cases hstep
  · -- `.pair₂ a₁`
    simp only [
      dpCekStep_val_pair2] at hstep
    have ha₁_lt : a₁ < H.length := hfr_in
    rw [List.getElem?_eq_getElem ha₁_lt, List.getElem?_eq_getElem ha_lt] at hstep
    simp only [Option.some.injEq] at hstep; subst hstep
    refine evalVal_case_true (evalVal_proj_true hv6) ?_
    refine evalVal_case_false (.var rfl) ?_
    refine evalVal_case_true (.var rfl) ?_
    let v13 := ValTree.inj true tyNat .unit (ValTree.ofNat a₁)
    let v10 := ValTree.inj false (tyFin E) tyDpFrameLR v13
    let ρ14 := ((ρ6.extend 10 v10).extend 13 v13).extend 14 (ValTree.ofNat a₁)
    change EvalVal _ ρ14 _
    have hP14 := evalVal_eDpProj (EvalVal.var (x := 0) (ρ := ρ14) (v := arg0)
      (by simp [ρ14, ρ6, ρ3, ρ0, arg0]))
    have hv14 : EvalVal (.var 14) ρ14 (ValTree.ofNat a₁) := EvalVal.var (by simp [ρ14])
    have hv3_14 : EvalVal (.var 3) ρ14 (ValTree.ofNat a) := EvalVal.var (by simp [ρ14, ρ6, ρ3])
    have hkT_14 : EvalVal (.proj false (.var 6)) ρ14 (encDpKont tbl k') :=
      evalVal_proj_false (EvalVal.var (x := 6) (ρ := ρ14) (v := v6) (by simp [ρ14, ρ6, v6]))
    set nd₁ := H[a₁]'ha₁_lt
    set nd₂ := H[a]'ha_lt
    have hs1_ev : EvalVal (.app eVertTyStrS (.app eVtgGetS
          (.pair eDpB (.pair eDpHeap (.var 14))))) ρ14 (ValTree.ofBits nd₁.ty.encodeBits) :=
      evalVal_eVertTyStrS (evalVal_eVtgGetS ha₁_lt hb_H
        (evalVal_pair' (ValTree.hasType_ofNat b)
          (.pair (hasType_encVtgNodes H) (ValTree.hasType_ofNat a₁))
          hP14.1 (evalVal_pair' (hasType_encVtgNodes H) (ValTree.hasType_ofNat a₁)
            hP14.2.2.1 hv14)))
    have hs2_ev : EvalVal (.app eVertTyStrS (.app eVtgGetS
          (.pair eDpB (.pair eDpHeap (.var 3))))) ρ14 (ValTree.ofBits nd₂.ty.encodeBits) :=
      evalVal_eVertTyStrS (evalVal_eVtgGetS ha_lt hb_H
        (evalVal_pair' (ValTree.hasType_ofNat b)
          (.pair (hasType_encVtgNodes H) (ValTree.hasType_ofNat a))
          hP14.1 (evalVal_pair' (hasType_encVtgNodes H) (ValTree.hasType_ofNat a)
            hP14.2.2.1 hv3_14)))
    obtain ⟨_, _, hH_U⟩ := hIn.1
    have hnd1_len : nd₁.ty.encodeBits.length ≤ b :=
      le_trans (encodeBits_length_le_maxTyBits (hH_U nd₁ (List.getElem_mem ha₁_lt))) hb_ty
    have happ_ev : EvalVal (.app (eAppendS tyBool) (.pair eDpB (.pair
          (.app eVertTyStrS (.app eVtgGetS (.pair eDpB (.pair eDpHeap (.var 14)))))
          (.app eVertTyStrS (.app eVtgGetS (.pair eDpB (.pair eDpHeap (.var 3)))))))) ρ14
        (ValTree.ofBits (nd₁.ty.encodeBits ++ nd₂.ty.encodeBits)) := by
      have h1 := evalVal_eAppendS (α := tyBool)
        (xs := nd₁.ty.encodeBits.map ValTree.ofBool) (ys := nd₂.ty.encodeBits.map ValTree.ofBool)
        (fun u hu ↦ by obtain ⟨b', _, rfl⟩ := List.mem_map.mp hu; exact hasType_ofBool b')
        (fun u hu ↦ by obtain ⟨b', _, rfl⟩ := List.mem_map.mp hu; exact hasType_ofBool b')
        (by simpa using hnd1_len)
        (evalVal_pair' (ValTree.hasType_ofNat b)
          (.pair (hasType_ofBits _) (hasType_ofBits _))
          hP14.1 (evalVal_pair' (hasType_ofBits _) (hasType_ofBits _) hs1_ev hs2_ev))
      simpa [ValTree.ofBits_eq, List.map_append] using h1
    have hsPair_ev : EvalVal (eConsS tyBool (eBoolS true) (eConsS tyBool (eBoolS true)
          (.app (eAppendS tyBool) (.pair eDpB (.pair
            (.app eVertTyStrS (.app eVtgGetS (.pair eDpB (.pair eDpHeap (.var 14)))))
            (.app eVertTyStrS (.app eVtgGetS (.pair eDpB (.pair eDpHeap (.var 3)))))))))) ρ14
        (ValTree.ofBits (NormTy.prod nd₁.ty nd₂.ty).encodeBits) := by
      have h1 := evalVal_eConsS (hasType_ofBool true)
        (fun u hu ↦ by obtain ⟨b', _, rfl⟩ := List.mem_map.mp hu; exact hasType_ofBool b')
        (evalVal_eBoolS true ρ14) happ_ev
      have h2 := evalVal_eConsS (hasType_ofBool true)
        (fun u hu ↦ by
          rcases List.mem_cons.mp hu with rfl | hm
          · exact hasType_ofBool true
          · obtain ⟨b', _, rfl⟩ := List.mem_map.mp hm; exact hasType_ofBool b')
        (evalVal_eBoolS true ρ14) h1
      simpa [NormTy.encodeBits, ValTree.ofBits_eq, List.map_append] using h2
    have hH_ev : EvalVal (eConsS tyVertex
          (eVertPairS (eConsS tyBool (eBoolS true) (eConsS tyBool (eBoolS true)
            (.app (eAppendS tyBool) (.pair eDpB (.pair
              (.app eVertTyStrS (.app eVtgGetS (.pair eDpB (.pair eDpHeap (.var 14)))))
              (.app eVertTyStrS (.app eVtgGetS (.pair eDpB (.pair eDpHeap (.var 3))))))))))
            (.var 14) (.var 3)) eDpHeap) ρ14
        (encVtgNodes (H ++ [.pair nd₁.ty nd₂.ty a₁ a])) := by
      rw [← encVtgNodes_append_singleton]
      exact evalVal_eConsS (hasType_encVNode _)
        (fun u hu ↦ by obtain ⟨nd, _, rfl⟩ := List.mem_map.mp hu; exact hasType_encVNode nd)
        (evalVal_eVertPairS hsPair_ev hv14 hv3_14) hP14.2.2.1
    have hlen_ev : EvalVal (.app (eLenS tyVertex) (.pair eDpB eDpHeap)) ρ14
        (ValTree.ofNat H.length) := by
      have h1 := evalVal_eLenS (α := tyVertex) (vs := H.reverse.map encVNode)
        (fun u hu ↦ by obtain ⟨nd, _, rfl⟩ := List.mem_map.mp hu; exact hasType_encVNode nd)
        (by simpa using hb_H)
        (evalVal_pair' (ValTree.hasType_ofNat b) (hasType_encVtgNodes H) hP14.1 hP14.2.2.1)
      simpa using h1
    exact evalVal_eMkDpState hH_ev (.inj (.inj hlen_ev)) hP14.2.2.2.2.1 hkT_14 hP14.2.2.2.2.2.2
  · -- `.popEnv`
    cases env with
    | nil => cases hstep
    | cons p env' =>
      simp only [
        dpCekStep_val_popEnv,
        Option.some.injEq] at hstep; subst hstep
      refine evalVal_case_true (evalVal_proj_true hv6) ?_
      refine evalVal_case_false (.var rfl) ?_
      refine evalVal_case_false (.var rfl) ?_
      let v13 := ValTree.inj false tyNat .unit .unit
      let v10 := ValTree.inj false (tyFin E) tyDpFrameLR v13
      let ρ15 := ((ρ6.extend 10 v10).extend 13 v13).extend 15 .unit
      change EvalVal _ ρ15 _
      have hP15 := evalVal_eDpProj (EvalVal.var (x := 0) (ρ := ρ15) (v := arg0)
        (by simp [ρ15, ρ6, ρ3, ρ0, arg0]))
      have hv3_15 : EvalVal (.var 3) ρ15 (ValTree.ofNat a) := EvalVal.var (by simp [ρ15, ρ6, ρ3])
      have hkT_15 : EvalVal (.proj false (.var 6)) ρ15 (encDpKont tbl k') :=
        evalVal_proj_false (EvalVal.var (x := 6) (ρ := ρ15) (v := v6) (by simp [ρ15, ρ6, v6]))
      exact evalVal_eMkDpState hP15.2.2.1 (.inj (.inj hv3_15))
        (evalVal_eTailS_cons hP15.2.2.2.2.1) hkT_15 hP15.2.2.2.2.2.2

end Papers.arxiv_2205_10348
