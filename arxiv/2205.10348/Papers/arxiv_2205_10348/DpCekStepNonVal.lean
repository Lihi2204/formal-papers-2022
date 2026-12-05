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
# Compiled DP-CEK Non-Value Step Handlers (`expr`, `foldCall`, `applyP`)

This module compiles the `.expr`, `.foldCall`, and `.applyP` transitions of the DP-CEK machine
into closed sequential safe-tier `RS₁⁻` functions (`eDpStepExpr`, `eDpStepFoldCall`,
`eDpStepApplyP`) with sequentiality, `RS₁⁻` typing, and exact `EvalVal` proofs.

## Main definitions
- `eDpStepExprBranch`, `eDpStepExpr`, `eDpStepFoldCall`, `eDpStepApplyPBranch`, `eDpStepApplyP`.

## Main results
- `seq_eDpStepExpr`, `hasTypeRS1_eDpStepExpr`, `evalVal_eDpStepExpr`.
- `seq_eDpStepFoldCall`, `hasTypeRS1_eDpStepFoldCall`, `evalVal_eDpStepFoldCall`.
- `seq_eDpStepApplyP`, `hasTypeRS1_eDpStepApplyP`, `evalVal_eDpStepApplyP`.
-/

public section

namespace Papers.arxiv_2205_10348

/-! ### Compiled Sub-Step 1: `.expr` Control (`eDpStepExpr`) -/

/-- Branch expression for `.expr e` (uses `.var 0 = (b, st)` and internal binders `1..3`). -/
@[expose] def eDpStepExprBranch (tbl : DpTables) (e : Expr) : Expr :=
  let E := tbl.exprs.length - 1
  let F := tbl.folds.length - 1
  let P := tbl.polys.length - 1
  let kPush := eConsS (tyDpFrame E F P) (eFrExpr E F P (idxOfExpr tbl.exprs e)) eDpKont
  match e with
  | .var x =>
    .app (.lam 1 (.case (.proj true (.var 1))
      2 (eMkDpState eDpHeap (eCtrlVal E F P (.proj false (.var 1))) eDpEnv eDpKont eDpMemos)
      3 eDpSt))
      (.app (eLookupNatS tyNat)
        (.pair eDpB (.pair (eNumeralS (idxOfVar tbl.vars x)) eDpEnv)))
  | .app (.lam _ _) e₁ =>
    eMkDpState eDpHeap (eCtrlExpr E F P (idxOfExpr tbl.exprs e₁)) eDpEnv kPush eDpMemos
  | .unit =>
    eMkDpState (eConsS tyVertex eVertUnitS eDpHeap)
      (eCtrlVal E F P (.app (eLenS tyVertex) (.pair eDpB eDpHeap))) eDpEnv eDpKont eDpMemos
  | .pair e₁ _ =>
    eMkDpState eDpHeap (eCtrlExpr E F P (idxOfExpr tbl.exprs e₁)) eDpEnv kPush eDpMemos
  | .proj _ e₀ =>
    eMkDpState eDpHeap (eCtrlExpr E F P (idxOfExpr tbl.exprs e₀)) eDpEnv kPush eDpMemos
  | .inj _ _ _ e₀ =>
    eMkDpState eDpHeap (eCtrlExpr E F P (idxOfExpr tbl.exprs e₀)) eDpEnv kPush eDpMemos
  | .case e₀ _ _ _ _ =>
    eMkDpState eDpHeap (eCtrlExpr E F P (idxOfExpr tbl.exprs e₀)) eDpEnv kPush eDpMemos
  | .constr _ e₀ =>
    eMkDpState eDpHeap (eCtrlExpr E F P (idxOfExpr tbl.exprs e₀)) eDpEnv kPush eDpMemos
  | .destr _ e₀ =>
    eMkDpState eDpHeap (eCtrlExpr E F P (idxOfExpr tbl.exprs e₀)) eDpEnv kPush eDpMemos
  | .fold _ _ (.lam _ _) e₁ =>
    eMkDpState eDpHeap (eCtrlExpr E F P (idxOfExpr tbl.exprs e₁)) eDpEnv kPush eDpMemos
  | _ => eDpSt

/-- Compiled `.expr` handler `eDpStepExpr tbl : tyNat × safe(tyDpState) → safe(tyDpState)`. -/
@[expose] def eDpStepExpr (tbl : DpTables) : Expr :=
  let E := tbl.exprs.length - 1
  .lam 0 (.case eDpCtrl
    1 (eCaseFinS E 99 (.var 1) fun i ↦
        match tbl.exprs[i.val]? with
        | some e => eDpStepExprBranch tbl e
        | none => eDpSt)
    2 eDpSt)

/-- `eDpStepExpr tbl` has sequential folds after erasure. -/
theorem seq_eDpStepExpr (tbl : DpTables) :
    (eDpStepExpr tbl).eraseRS1.allFoldsSequential = true := by
  have hbr : ∀ e : Expr, (eDpStepExprBranch tbl e).eraseRS1.allFoldsSequential = true := by
    intro e
    cases e with
    | var x =>
      simp [eDpStepExprBranch, seq_eLookupNatS, seq_eNumeralS]
    | app f _ =>
      cases f <;>
        simp [eDpStepExprBranch]
    | unit =>
      simp [eDpStepExprBranch, seq_eLenS]
    | fold _ _ f _ =>
      cases f <;>
        simp [eDpStepExprBranch]
    | _ =>
      simp [eDpStepExprBranch]
  simp only [eDpStepExpr, Expr.eraseRS1_lam,
    Expr.eraseRS1_case,
    Expr.allFoldsSequential_lam,
    Expr.allFoldsSequential_case,
    Bool.and_eq_true]
  refine ⟨⟨rfl, seq_eCaseFinS _ 99 rfl fun i ↦ ?_⟩, rfl⟩
  cases tbl.exprs[i.val]? with
  | none => rfl
  | some e => exact hbr e

private theorem hasTypeRS1_eDpStepExprBranch (tbl : DpTables) (e : Expr) {Γ' : Ctx RTy}
    (h0 : Γ'.lookup 0 = some (.prod (.normMu polyNat)
      (safeTy (tyDpState (tbl.exprs.length - 1) (tbl.folds.length - 1) (tbl.polys.length - 1))))) :
    let E := tbl.exprs.length - 1
    let F := tbl.folds.length - 1
    let P := tbl.polys.length - 1
    HasTypeRS1 Γ' (eDpStepExprBranch tbl e) (.ground (safeTy (tyDpState E F P))) := by
  intro E F P
  have hP1 := hasTypeRS1_eDpProj (Γ := Γ') (E := E) (F := F) (P := P) h0
  have hkPush : HasTypeRS1 Γ'
      (eConsS (tyDpFrame E F P) (eFrExpr E F P (idxOfExpr tbl.exprs e)) eDpKont)
      (.ground (safeTy (tyDpKont E F P))) :=
    hasTypeRS1_eConsS (isInhabited_tyDpFrame E F P)
      (hasTypeRS1_injS (b := true) (isInhabited_tyDpFrameL E) (isInhabited_tyDpFrameR F P)
        (hasTypeRS1_injS (b := true) (isInhabited_tyFin E) isInhabited_tyDpFrameLR
          (hasTypeRS1_eValFinS E _ Γ'))) hP1.2.2.2.2.2.1
  have hce : ∀ idx, HasTypeRS1 Γ' (eCtrlExpr E F P idx) (.ground (safeTy (tyDpCtrl E F P))) :=
    fun idx ↦ hasTypeRS1_injS (b := true) (isInhabited_tyFin E) (isInhabited_tyDpCtrlT1 F P)
      (hasTypeRS1_eValFinS E idx Γ')
  cases e with
  | var x =>
    dsimp only [eDpStepExprBranch]
    refine .app (.lam (by simp) ?_)
      (.app (hasTypeRS1_eLookupNatS isInhabited_tyNat Γ')
        (.pair hP1.1 (.pair (hasTypeRS1_eNumeralS Γ' _) hP1.2.2.2.2.1)))
    let Γ₂ := Γ'.extend 1 (safeTy (.prod tyBool tyNat))
    change HasTypeRS1 Γ₂ _ _
    have h0_2 : Γ₂.lookup 0 = some (.prod (.normMu polyNat) (safeTy (tyDpState E F P))) := by
      simp [Γ₂, h0, E, F, P]
    have hv1 : ∀ Γ'', Γ''.lookup 1 = some (safeTy (.prod tyBool tyNat)) →
        HasTypeRS1 Γ'' (.var 1) (.ground (.prod (safeTy tyBool) (safeTy tyNat))) :=
      fun _ h1 ↦ hasTypeRS1_var_safe (.prod tyBool tyNat) rfl h1 (by simp [NormTy.isInhabited])
    refine .case (Or.inr (by simp)) (.proj (b := true) (hv1 Γ₂ (by simp [Γ₂]))) ?_ ?_
    · let Γ₃ := Γ₂.extend 2 (safeTy .unit)
      have hP3 := hasTypeRS1_eDpProj (Γ := Γ₃) (E := E) (F := F) (P := P)
        (by simp [Γ₃, h0_2])
      exact hasTypeRS1_eMkDpState hP3.2.2.1
        (hasTypeRS1_injS (b := false) (isInhabited_tyFin E) (isInhabited_tyDpCtrlT1 F P)
          (hasTypeRS1_injS (b := true) isInhabited_tyNat (isInhabited_tyDpCtrlT2 F P)
            (.proj (b := false) (hv1 Γ₃ (by simp [Γ₃, Γ₂])))))
        hP3.2.2.2.2.1 hP3.2.2.2.2.2.1 hP3.2.2.2.2.2.2
    · exact (hasTypeRS1_eDpProj (E := E) (F := F) (P := P)
        (by simp [h0_2])).2.1
  | app f _ =>
    cases f with
    | lam _ _ =>
      exact hasTypeRS1_eMkDpState hP1.2.2.1 (hce _) hP1.2.2.2.2.1 hkPush hP1.2.2.2.2.2.2
    | _ => exact hP1.2.1
  | unit =>
    exact hasTypeRS1_eMkDpState
      (hasTypeRS1_eConsS isInhabited_tyVertex (hasTypeRS1_eVertUnitS Γ') hP1.2.2.1)
      (hasTypeRS1_injS (b := false) (isInhabited_tyFin E) (isInhabited_tyDpCtrlT1 F P)
        (hasTypeRS1_injS (b := true) isInhabited_tyNat (isInhabited_tyDpCtrlT2 F P)
          (.app (hasTypeRS1_eLenS isInhabited_tyVertex Γ') (.pair hP1.1 hP1.2.2.1))))
      hP1.2.2.2.2.1 hP1.2.2.2.2.2.1 hP1.2.2.2.2.2.2
  | fold _ _ f _ =>
    cases f with
    | lam _ _ =>
      exact hasTypeRS1_eMkDpState hP1.2.2.1 (hce _) hP1.2.2.2.2.1 hkPush hP1.2.2.2.2.2.2
    | _ => exact hP1.2.1
  | pair _ _ | proj _ _ | inj _ _ _ _ | case _ _ _ _ _ | constr _ _ | destr _ _ =>
    exact hasTypeRS1_eMkDpState hP1.2.2.1 (hce _) hP1.2.2.2.2.1 hkPush hP1.2.2.2.2.2.2
  | _ => exact hP1.2.1

private theorem hasTypeRS1_dpStepLam {Γ : Ctx RTy} {E F P : ℕ} {body : Expr}
    (hbody : HasTypeRS1 (Γ.extend 0 (.prod (.normMu polyNat) (safeTy (tyDpState E F P)))) body
      (.ground (safeTy (tyDpState E F P)))) :
    HasTypeRS1 Γ (.lam 0 body)
      (.arrow (.prod (.normMu polyNat) (safeTy (tyDpState E F P))) (safeTy (tyDpState E F P))) :=
  .lam (by simp [show (RTy.normMu polyNat).isInhabited = true from isInhabited_tyNat]) hbody

/-- Typing of `eDpStepExpr tbl`. -/
theorem hasTypeRS1_eDpStepExpr (tbl : DpTables) (Γ : Ctx RTy) :
    let E := tbl.exprs.length - 1
    let F := tbl.folds.length - 1
    let P := tbl.polys.length - 1
    HasTypeRS1 Γ (eDpStepExpr tbl)
      (.arrow (.prod (.normMu polyNat) (safeTy (tyDpState E F P))) (safeTy (tyDpState E F P))) := by
  intro E F P
  refine hasTypeRS1_dpStepLam ?_
  have hDom : (RTy.prod (.normMu polyNat) (safeTy (tyDpState E F P))).isInhabited = true := by
    simp [show (RTy.normMu polyNat).isInhabited = true from isInhabited_tyNat]
  let Γ₀ := Γ.extend 0 (.prod (.normMu polyNat) (safeTy (tyDpState E F P)))
  change HasTypeRS1 Γ₀ _ _
  have hP0 := hasTypeRS1_eDpProj (Γ := Γ₀) (E := E) (F := F) (P := P) (by simp [Γ₀])
  refine .case (Or.inr (by simp)) hP0.2.2.2.1 ?_ ?_
  · let Γ₁ := Γ₀.extend 1 (safeTy (tyFin E))
    change HasTypeRS1 Γ₁ _ _
    have hfv : ∀ i : Fin (E + 1),
        99 ∉ (match tbl.exprs[i.val]? with
          | some e => eDpStepExprBranch tbl e | none => eDpSt).fv := by
      intro i
      refine not_mem_fv_of_hasTypeRS1 (τ := .ground (safeTy (tyDpState E F P)))
        (Γ := [(0, .prod (.normMu polyNat) (safeTy (tyDpState E F P)))]) ?_ (by simp)
      cases tbl.exprs[i.val]? with
      | none => exact (hasTypeRS1_eDpProj (E := E) (F := F) (P := P) (by simp)).2.1
      | some e => exact hasTypeRS1_eDpStepExprBranch tbl e (by simp [E, F, P])
    refine hasTypeRS1_eCaseFinS E 99 (by simp) hfv
      (hasTypeRS1_var_safe (tyFin E) rfl (by simp [Γ₁]) (isInhabited_tyFin E))
      fun i ↦ ?_
    cases tbl.exprs[i.val]? with
    | none => exact (hasTypeRS1_eDpProj (E := E) (F := F) (P := P) (by simp [Γ₁, Γ₀])).2.1
    | some e => exact hasTypeRS1_eDpStepExprBranch tbl e (by simp [Γ₁, Γ₀, E, F, P])
  · exact (hasTypeRS1_eDpProj (E := E) (F := F) (P := P) (by simp [Γ₀])).2.1

/-- Exact `EvalVal` semantics of `eDpStepExpr tbl` on any active `.expr` step. -/
theorem evalVal_eDpStepExpr {tbl : DpTables} {U_all : Finset NormTy}
    (hvars_sub : ∀ e ∈ tbl.exprs, ∀ x ∈ exprVars e, x ∈ tbl.vars)
    {eArg : Expr} {ρ : ValEnv} {b : ℕ} {H : List VNode} {e : Expr}
    {env : List (ℕ × ℕ)} {k : List DpCekFrame} {ms : List (List (ℕ × ℕ))} {s' : DpCekState}
    (hIn : (⟨H, .expr e, env, k, ms⟩ : DpCekState).InTable tbl U_all)
    (hstep : dpCekStep ⟨H, .expr e, env, k, ms⟩ = some s')
    (hb_vars : tbl.vars.length ≤ b) (hb_H : H.length ≤ b) (hb_env : env.length ≤ b)
    (heArg : EvalVal eArg ρ
      (.pair tyNat (tyDpState (tbl.exprs.length - 1) (tbl.folds.length - 1) (tbl.polys.length - 1))
        (ValTree.ofNat b) (encDpState tbl ⟨H, .expr e, env, k, ms⟩))) :
    EvalVal (.app (eDpStepExpr tbl) eArg) ρ (encDpState tbl s') := by
  let E := tbl.exprs.length - 1
  let F := tbl.folds.length - 1
  let P := tbl.polys.length - 1
  let s : DpCekState := ⟨H, .expr e, env, k, ms⟩
  let arg0 := ValTree.pair tyNat (tyDpState E F P) (ValTree.ofNat b) (encDpState tbl s)
  refine .app heArg ?_
  let ρ0 := ρ.extend 0 arg0
  change EvalVal _ ρ0 _
  have hv0 : EvalVal (.var 0) ρ0 arg0 := EvalVal.var (by simp [ρ0, arg0])
  have hP0 := evalVal_eDpProj hv0
  refine evalVal_case_true hP0.2.2.2.1 ?_
  let ρ1 := ρ0.extend 1 (valFin E (idxOfExpr tbl.exprs e))
  change EvalVal _ ρ1 _
  obtain ⟨hlt_e, hget_e⟩ := idxOfExpr_spec hIn.2.1
  have hfv : ∀ i : Fin (E + 1),
      99 ∉ (match tbl.exprs[i.val]? with
        | some e' => eDpStepExprBranch tbl e' | none => eDpSt).fv := by
    intro i
    refine not_mem_fv_of_hasTypeRS1 (τ := .ground (safeTy (tyDpState E F P)))
      (Γ := [(0, .prod (.normMu polyNat) (safeTy (tyDpState E F P)))]) ?_ (by simp)
    cases tbl.exprs[i.val]? with
    | none => exact (hasTypeRS1_eDpProj (E := E) (F := F) (P := P) (by simp)).2.1
    | some e' => exact hasTypeRS1_eDpStepExprBranch tbl e' (by simp [E, F, P])
  refine evalVal_eCaseFinS E 99 (k := idxOfExpr tbl.exprs e) (by omega) hfv
    (.var (by simp [ρ1])) ?_
  simp only [List.getElem?_eq_getElem hlt_e, hget_e]
  have hv0_1 : EvalVal (.var 0) ρ1 arg0 := EvalVal.var (by simp [ρ1, ρ0, arg0])
  have hP1 := evalVal_eDpProj hv0_1
  have hkPush_ev : EvalVal
      (eConsS (tyDpFrame E F P) (eFrExpr E F P (idxOfExpr tbl.exprs e)) eDpKont) ρ1
      (encDpKont tbl (.exprFrame e :: k)) := by
    exact evalVal_eConsS (hasType_encDpFrame tbl (.exprFrame e))
      (fun u hu ↦ by obtain ⟨fr, _, rfl⟩ := List.mem_map.mp hu; exact hasType_encDpFrame tbl fr)
      (.inj (.inj (evalVal_eValFinS E _ ρ1))) hP1.2.2.2.2.2.1
  have hce_ev : ∀ e', EvalVal (eCtrlExpr E F P (idxOfExpr tbl.exprs e')) ρ1
      (encDpCtrl tbl (.expr e')) := fun e' ↦ .inj (evalVal_eValFinS E _ ρ1)
  cases e with
  | var x =>
    simp only [dpCekStep_var] at hstep
    cases hlu : dpLookup env x with
    | none => simp [hlu] at hstep
    | some a =>
      simp only [hlu, Option.map_some, Option.some.injEq] at hstep; subst hstep
      have hx_in : x ∈ tbl.vars := hvars_sub _ hIn.2.1 x (by simp)
      obtain ⟨hlt_x, _⟩ := idxOfVar_spec hx_in
      have hlu_ev := evalVal_eLookupNatS isInhabited_tyNat
        (b := b) (k := idxOfVar tbl.vars x)
        (as := env.map fun p : ℕ × ℕ ↦ (idxOfVar tbl.vars p.1, ValTree.ofNat p.2))
        (by omega) (by simpa using hb_env)
        (fun p hp ↦ by obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp; exact ValTree.hasType_ofNat q.2)
        (evalVal_pair' (ValTree.hasType_ofNat b)
          (.pair (ValTree.hasType_ofNat _) (hasType_encDpEnv tbl env))
          hP1.1 (evalVal_pair' (ValTree.hasType_ofNat _) (hasType_encDpEnv tbl env)
            (evalVal_eNumeralS ρ1 _) hP1.2.2.2.2.1))
      rw [find?_encDpEnv hx_in (fun p hp ↦ (hIn.2.2.1 p hp).1), hlu] at hlu_ev
      refine .app hlu_ev ?_
      let ρ2 := ρ1.extend 1 (.pair tyBool tyNat (ValTree.ofBool true) (ValTree.ofNat a))
      change EvalVal _ ρ2 _
      refine evalVal_case_true (evalVal_proj_true (.var rfl)) ?_
      let ρ3 := ρ2.extend 2 .unit
      change EvalVal _ ρ3 _
      have hP3 := evalVal_eDpProj (EvalVal.var (x := 0) (ρ := ρ3) (v := arg0)
        (by simp [ρ3, ρ2, ρ1, ρ0, arg0]))
      have hv1_3 : EvalVal (.var 1) ρ3
          (.pair tyBool tyNat (ValTree.ofBool true) (ValTree.ofNat a)) :=
        EvalVal.var (by simp [ρ3, ρ2])
      exact evalVal_eMkDpState hP3.2.2.1 (.inj (.inj (evalVal_proj_false hv1_3)))
        hP3.2.2.2.2.1 hP3.2.2.2.2.2.1 hP3.2.2.2.2.2.2
  | app f e₁ =>
    cases f with
    | lam z body =>
      simp only [dpCekStep_app, Option.some.injEq] at hstep; subst hstep
      exact evalVal_eMkDpState hP1.2.2.1 (hce_ev e₁) hP1.2.2.2.2.1 hkPush_ev hP1.2.2.2.2.2.2
    | _ => cases hstep
  | unit =>
    simp only [dpCekStep_unit, Option.some.injEq] at hstep; subst hstep
    have hH_ev : EvalVal (eConsS tyVertex eVertUnitS eDpHeap) ρ1 (encVtgNodes (H ++ [.unit])) := by
      rw [← encVtgNodes_append_singleton]
      exact evalVal_eConsS (hasType_encVNode .unit)
        (fun u hu ↦ by obtain ⟨nd, _, rfl⟩ := List.mem_map.mp hu; exact hasType_encVNode nd)
        (evalVal_eVertUnitS ρ1) hP1.2.2.1
    have hlen_ev : EvalVal (.app (eLenS tyVertex) (.pair eDpB eDpHeap)) ρ1
        (ValTree.ofNat H.length) := by
      have h1 := evalVal_eLenS (α := tyVertex) (vs := H.reverse.map encVNode)
        (fun u hu ↦ by obtain ⟨nd, _, rfl⟩ := List.mem_map.mp hu; exact hasType_encVNode nd)
        (by simpa using hb_H)
        (evalVal_pair' (ValTree.hasType_ofNat b) (hasType_encVtgNodes H) hP1.1 hP1.2.2.1)
      simpa using h1
    exact evalVal_eMkDpState hH_ev (.inj (.inj hlen_ev)) hP1.2.2.2.2.1
      hP1.2.2.2.2.2.1 hP1.2.2.2.2.2.2
  | pair e₁ e₂ =>
    simp only [dpCekStep_pair, Option.some.injEq] at hstep; subst hstep
    exact evalVal_eMkDpState hP1.2.2.1 (hce_ev e₁) hP1.2.2.2.2.1 hkPush_ev hP1.2.2.2.2.2.2
  | proj b' e₀ =>
    simp only [dpCekStep_proj, Option.some.injEq] at hstep; subst hstep
    exact evalVal_eMkDpState hP1.2.2.1 (hce_ev e₀) hP1.2.2.2.2.1 hkPush_ev hP1.2.2.2.2.2.2
  | inj b' t₁ t₂ e₀ =>
    simp only [dpCekStep_inj, Option.some.injEq] at hstep; subst hstep
    exact evalVal_eMkDpState hP1.2.2.1 (hce_ev e₀) hP1.2.2.2.2.1 hkPush_ev hP1.2.2.2.2.2.2
  | case e₀ x₁ e₁ x₂ e₂ =>
    simp only [dpCekStep_case, Option.some.injEq] at hstep; subst hstep
    exact evalVal_eMkDpState hP1.2.2.1 (hce_ev e₀) hP1.2.2.2.2.1 hkPush_ev hP1.2.2.2.2.2.2
  | constr P' e₀ =>
    simp only [dpCekStep_constr, Option.some.injEq] at hstep; subst hstep
    exact evalVal_eMkDpState hP1.2.2.1 (hce_ev e₀) hP1.2.2.2.2.1 hkPush_ev hP1.2.2.2.2.2.2
  | destr P' e₀ =>
    simp only [dpCekStep_destr, Option.some.injEq] at hstep; subst hstep
    exact evalVal_eMkDpState hP1.2.2.1 (hce_ev e₀) hP1.2.2.2.2.1 hkPush_ev hP1.2.2.2.2.2.2
  | fold P' γ f e₁ =>
    cases f with
    | lam z body =>
      simp only [dpCekStep_fold, Option.some.injEq] at hstep; subst hstep
      exact evalVal_eMkDpState hP1.2.2.1 (hce_ev e₁) hP1.2.2.2.2.1 hkPush_ev hP1.2.2.2.2.2.2
    | _ => cases hstep
  | _ => cases hstep

/-! ### Compiled Sub-Step 2: `.foldCall` Control (`eDpStepFoldCall`) -/

/-- Compiled `.foldCall` handler
`eDpStepFoldCall tbl : tyNat × safe(tyDpState) → safe(tyDpState)`. -/
@[expose] def eDpStepFoldCall (tbl : DpTables) : Expr :=
  let E := tbl.exprs.length - 1
  let F := tbl.folds.length - 1
  let P := tbl.polys.length - 1
  .lam 0 (.case eDpCtrl 1 eDpSt 2 (.case (.var 2) 3 eDpSt 4 (.case (.var 4)
    5 (.case (.destrS (polyList tyDpMemo) eDpMemos)
      7 eDpSt
      8 (.app (.lam 9 (.case (.proj true (.var 9))
          10 (eMkDpState eDpHeap (eCtrlVal E F P (.proj false (.var 9))) eDpEnv eDpKont eDpMemos)
          11 (.app (.lam 12 (eCaseFinS F 99 (.proj true (.var 5)) fun i ↦
              match tbl.folds[i.val]? with
              | some fd =>
                eMkDpState eDpHeap
                  (eCtrlApplyP E F P (.proj true (.var 5))
                    (eValFinS P (idxOfPoly tbl.polys (fd.P, fd.γ))) (.var 12))
                  eDpEnv
                  (eConsS (tyDpFrame E F P)
                    (eFrFoldFinish E F P (.proj true (.var 5)) (.proj false (.var 5))) eDpKont)
                  eDpMemos
              | none => eDpSt))
            (.app eVertChild1S
              (.app eVtgGetS (.pair eDpB (.pair eDpHeap (.proj false (.var 5)))))))))
        (.app (eLookupNatS tyNat)
          (.pair eDpB (.pair (.proj false (.var 5)) (.proj true (.var 8)))))))
    6 eDpSt)))

/-- `eDpStepFoldCall tbl` has sequential folds after erasure. -/
theorem seq_eDpStepFoldCall (tbl : DpTables) :
    (eDpStepFoldCall tbl).eraseRS1.allFoldsSequential = true := by
  simpa [eDpStepFoldCall, seq_eDpCtrl, seq_eDpSt, seq_eDpMemos, seq_eDpHeap, seq_eDpEnv,
    seq_eDpKont, seq_eDpB, seq_eMkDpState, seq_eLookupNatS, seq_eVertOps.2.1, seq_eVtgGetS] using
    seq_eCaseFinS (tbl.folds.length - 1) 99 (scrut := .proj true (.var 5)) rfl fun i ↦ by
      cases tbl.folds[i.val]? with
      | none => rfl
      | some fd => simp [seq_eValFinS]

private theorem hasTypeRS1_eDpFoldCallMissBr (tbl : DpTables) (fd : FoldDesc) {Γ' : Ctx RTy}
    (h0 : Γ'.lookup 0 = some (.prod (.normMu polyNat)
      (safeTy (tyDpState (tbl.exprs.length - 1) (tbl.folds.length - 1) (tbl.polys.length - 1)))))
    (h5 : Γ'.lookup 5 = some (safeTy (.prod (tyFin (tbl.folds.length - 1)) tyNat)))
    (h12 : Γ'.lookup 12 = some (safeTy tyNat)) :
    let E := tbl.exprs.length - 1
    let F := tbl.folds.length - 1
    let P := tbl.polys.length - 1
    HasTypeRS1 Γ'
      (eMkDpState eDpHeap
        (eCtrlApplyP E F P (.proj true (.var 5))
          (eValFinS P (idxOfPoly tbl.polys (fd.P, fd.γ))) (.var 12))
        eDpEnv
        (eConsS (tyDpFrame E F P)
          (eFrFoldFinish E F P (.proj true (.var 5)) (.proj false (.var 5))) eDpKont)
        eDpMemos)
      (.ground (safeTy (tyDpState E F P))) := by
  intro E F P
  have hP := hasTypeRS1_eDpProj (Γ := Γ') (E := E) (F := F) (P := P) h0
  have hv5 : HasTypeRS1 Γ' (.var 5) (.ground (.prod (safeTy (tyFin F)) (safeTy tyNat))) :=
    hasTypeRS1_var_safe (.prod (tyFin F) tyNat) rfl h5 (by simp [NormTy.isInhabited])
  have hv12 : HasTypeRS1 Γ' (.var 12) (.ground (safeTy tyNat)) :=
    hasTypeRS1_var_safe tyNat rfl h12 isInhabited_tyNat
  exact hasTypeRS1_eMkDpState hP.2.2.1
    (hasTypeRS1_injS (b := false) (isInhabited_tyFin E) (isInhabited_tyDpCtrlT1 F P)
      (hasTypeRS1_injS (b := false) isInhabited_tyNat (isInhabited_tyDpCtrlT2 F P)
        (hasTypeRS1_injS (b := false) (by simp [NormTy.isInhabited]) (by simp [NormTy.isInhabited])
          (.pair (.proj (b := true) hv5) (.pair (hasTypeRS1_eValFinS P _ Γ') hv12)))))
    hP.2.2.2.2.1
    (hasTypeRS1_eConsS (isInhabited_tyDpFrame E F P)
      (hasTypeRS1_injS (b := false) (isInhabited_tyDpFrameL E) (isInhabited_tyDpFrameR F P)
        (hasTypeRS1_injS (b := false) (isInhabited_tyDpFrameRL F P) (isInhabited_tyDpFrameRR F)
          (hasTypeRS1_injS (b := true) (by simp [NormTy.isInhabited]) isInhabited_tyDpFrameRRR
            (.pair (.proj (b := true) hv5) (.proj (b := false) hv5)))))
      hP.2.2.2.2.2.1)
    hP.2.2.2.2.2.2

/-- Typing of `eDpStepFoldCall tbl`. -/
theorem hasTypeRS1_eDpStepFoldCall (tbl : DpTables) (Γ : Ctx RTy) :
    let E := tbl.exprs.length - 1
    let F := tbl.folds.length - 1
    let P := tbl.polys.length - 1
    HasTypeRS1 Γ (eDpStepFoldCall tbl)
      (.arrow (.prod (.normMu polyNat) (safeTy (tyDpState E F P))) (safeTy (tyDpState E F P))) := by
  intro E F P
  refine hasTypeRS1_dpStepLam ?_
  let Γ₀ := Γ.extend 0 (.prod (.normMu polyNat) (safeTy (tyDpState E F P)))
  change HasTypeRS1 Γ₀ _ _
  have hDom : (RTy.prod (.normMu polyNat) (safeTy (tyDpState E F P))).isInhabited = true := by
    simp [show (RTy.normMu polyNat).isInhabited = true from isInhabited_tyNat]
  have hP0 := hasTypeRS1_eDpProj (Γ := Γ₀) (E := E) (F := F) (P := P) (by simp [Γ₀])
  refine .case (Or.inr (by simp)) hP0.2.2.2.1
    ((hasTypeRS1_eDpProj (E := E) (F := F) (P := P) (by simp [Γ₀])).2.1) ?_
  let Γ₂ := Γ₀.extend 2 (safeTy (tyDpCtrlT1 F P))
  change HasTypeRS1 Γ₂ _ _
  refine .case (Or.inr (by simp))
    (hasTypeRS1_var_safe (tyDpCtrlT1 F P) (τ := .sum (safeTy tyNat) (safeTy (tyDpCtrlT2 F P)))
      rfl (by simp [Γ₂]) (isInhabited_tyDpCtrlT1 F P))
    ((hasTypeRS1_eDpProj (E := E) (F := F) (P := P) (by simp [Γ₂, Γ₀])).2.1) ?_
  let Γ₄ := Γ₂.extend 4 (safeTy (tyDpCtrlT2 F P))
  change HasTypeRS1 Γ₄ _ _
  refine .case (Or.inr (by simp))
    (hasTypeRS1_var_safe (tyDpCtrlT2 F P)
      (τ := .sum (safeTy (.prod (tyFin F) tyNat))
        (safeTy (.prod (tyFin F) (.prod (tyFin P) tyNat))))
      rfl (by simp [Γ₄]) (isInhabited_tyDpCtrlT2 F P)) ?_
    ((hasTypeRS1_eDpProj (E := E) (F := F) (P := P) (by simp [Γ₄, Γ₂, Γ₀])).2.1)
  let Γ₅ := Γ₄.extend 5 (safeTy (.prod (tyFin F) tyNat))
  change HasTypeRS1 Γ₅ _ _
  have hP5 := hasTypeRS1_eDpProj (Γ := Γ₅) (E := E) (F := F) (P := P) (by simp [Γ₅, Γ₄, Γ₂, Γ₀])
  have hdm : HasTypeRS1 Γ₅ (.destrS (polyList tyDpMemo) eDpMemos)
      (.ground (.sum (safeTy .unit) (.prod (safeTy tyDpMemo) (safeTy tyDpMemos)))) :=
    HasTypeRSExt.destrS (I := primNone) (P := polyList tyDpMemo) hP5.2.2.2.2.2.2
  refine .case (Or.inr (by simp)) hdm
    ((hasTypeRS1_eDpProj (E := E) (F := F) (P := P) (by simp [Γ₅, Γ₄, Γ₂, Γ₀])).2.1) ?_
  let Γ₈ := Γ₅.extend 8 (.prod (safeTy tyDpMemo) (safeTy tyDpMemos))
  change HasTypeRS1 Γ₈ _ _
  have hP8 := hasTypeRS1_eDpProj (Γ := Γ₈) (E := E) (F := F) (P := P)
    (by simp [Γ₈, Γ₅, Γ₄, Γ₂, Γ₀])
  have hv5_8 : HasTypeRS1 Γ₈ (.var 5) (.ground (.prod (safeTy (tyFin F)) (safeTy tyNat))) :=
    hasTypeRS1_var_safe (.prod (tyFin F) tyNat) rfl (by simp [Γ₈, Γ₅])
      (by simp [NormTy.isInhabited])
  have hv8_8 : HasTypeRS1 Γ₈ (.var 8) (.ground (.prod (safeTy tyDpMemo) (safeTy tyDpMemos))) :=
    .var (by simp [Γ₈]) (by simp)
  refine .app (.lam (by simp) ?_)
    (.app (hasTypeRS1_eLookupNatS isInhabited_tyNat Γ₈)
      (.pair hP8.1 (.pair (.proj (b := false) hv5_8) (.proj (b := true) hv8_8))))
  let Γ₉ := Γ₈.extend 9 (safeTy (.prod tyBool tyNat))
  change HasTypeRS1 Γ₉ _ _
  have hv9 : ∀ Γ', Γ'.lookup 9 = some (safeTy (.prod tyBool tyNat)) →
      HasTypeRS1 Γ' (.var 9) (.ground (.prod (safeTy tyBool) (safeTy tyNat))) :=
    fun _ h9 ↦ hasTypeRS1_var_safe (.prod tyBool tyNat) rfl h9 (by simp [NormTy.isInhabited])
  refine .case (Or.inr (by simp)) (.proj (b := true) (hv9 Γ₉ (by simp [Γ₉]))) ?_ ?_
  · let Γ₁₀ := Γ₉.extend 10 (safeTy .unit)
    have hP10 := hasTypeRS1_eDpProj (Γ := Γ₁₀) (E := E) (F := F) (P := P)
      (by simp [Γ₁₀, Γ₉, Γ₈, Γ₅, Γ₄, Γ₂, Γ₀])
    exact hasTypeRS1_eMkDpState hP10.2.2.1
      (hasTypeRS1_injS (b := false) (isInhabited_tyFin E) (isInhabited_tyDpCtrlT1 F P)
        (hasTypeRS1_injS (b := true) isInhabited_tyNat (isInhabited_tyDpCtrlT2 F P)
          (.proj (b := false) (hv9 Γ₁₀ (by simp [Γ₁₀, Γ₉])))))
      hP10.2.2.2.2.1 hP10.2.2.2.2.2.1 hP10.2.2.2.2.2.2
  · let Γ₁₁ := Γ₉.extend 11 (safeTy .unit)
    change HasTypeRS1 Γ₁₁ _ _
    have hP11 := hasTypeRS1_eDpProj (Γ := Γ₁₁) (E := E) (F := F) (P := P)
      (by simp [Γ₁₁, Γ₉, Γ₈, Γ₅, Γ₄, Γ₂, Γ₀])
    have hv5_11 : HasTypeRS1 Γ₁₁ (.var 5) (.ground (.prod (safeTy (tyFin F)) (safeTy tyNat))) :=
      hasTypeRS1_var_safe (.prod (tyFin F) tyNat) rfl (by simp [Γ₁₁, Γ₉, Γ₈, Γ₅])
        (by simp [NormTy.isInhabited])
    refine .app (.lam (by simp) ?_)
      (.app (hasTypeRS1_eVertChild1S Γ₁₁)
        (.app (hasTypeRS1_eVtgGetS Γ₁₁)
          (.pair hP11.1 (.pair hP11.2.2.1 (.proj (b := false) hv5_11)))))
    let Γ₁₂ := Γ₁₁.extend 12 (safeTy tyNat)
    change HasTypeRS1 Γ₁₂ _ _
    have hv5_12 : HasTypeRS1 Γ₁₂ (.var 5) (.ground (.prod (safeTy (tyFin F)) (safeTy tyNat))) :=
      hasTypeRS1_var_safe (.prod (tyFin F) tyNat) rfl (by simp [Γ₁₂, Γ₁₁, Γ₉, Γ₈, Γ₅])
        (by simp [NormTy.isInhabited])
    have hfv : ∀ i : Fin (F + 1), 99 ∉ (match tbl.folds[i.val]? with
        | some fd =>
          eMkDpState eDpHeap (eCtrlApplyP E F P (.proj true (.var 5))
            (eValFinS P (idxOfPoly tbl.polys (fd.P, fd.γ))) (.var 12)) eDpEnv
            (eConsS (tyDpFrame E F P)
              (eFrFoldFinish E F P (.proj true (.var 5)) (.proj false (.var 5))) eDpKont) eDpMemos
        | none => eDpSt).fv := by
      intro i
      let Γf : Ctx RTy := [(0, .prod (.normMu polyNat) (safeTy (tyDpState E F P))),
        (5, safeTy (.prod (tyFin F) tyNat)), (12, safeTy tyNat)]
      refine not_mem_fv_of_hasTypeRS1 (τ := .ground (safeTy (tyDpState E F P))) (Γ := Γf) ?_
        (by simp [Γf])
      cases tbl.folds[i.val]? with
      | none =>
        exact (hasTypeRS1_eDpProj (E := E) (F := F) (P := P) (by simp [Γf])).2.1
      | some fd =>
        exact hasTypeRS1_eDpFoldCallMissBr tbl fd
          (by simp [Γf, E, F, P]) (by simp [Γf, F])
          (by simp [Γf])
    refine hasTypeRS1_eCaseFinS F 99 (by simp) hfv (.proj (b := true) hv5_12) fun i ↦ ?_
    cases tbl.folds[i.val]? with
    | none =>
      exact (hasTypeRS1_eDpProj (E := E) (F := F) (P := P)
        (by simp [Γ₁₂, Γ₁₁, Γ₉, Γ₈, Γ₅, Γ₄, Γ₂, Γ₀])).2.1
    | some fd =>
      exact hasTypeRS1_eDpFoldCallMissBr tbl fd
        (by simp [Γ₁₂, Γ₁₁, Γ₉, Γ₈, Γ₅, Γ₄, Γ₂, Γ₀, E, F, P])
        (by simp [Γ₁₂, Γ₁₁, Γ₉, Γ₈, Γ₅, F]) (by simp [Γ₁₂])

/-- Exact `EvalVal` semantics of `eDpStepFoldCall tbl` on any active `.foldCall` step. -/
theorem evalVal_eDpStepFoldCall {tbl : DpTables} {U_all : Finset NormTy}
    {eArg : Expr} {ρ : ValEnv} {b : ℕ} {H : List VNode} {fd : FoldDesc} {w : ℕ}
    {env : List (ℕ × ℕ)} {k : List DpCekFrame} {ms : List (List (ℕ × ℕ))} {s' : DpCekState}
    (hIn : (⟨H, .foldCall fd w, env, k, ms⟩ : DpCekState).InTable tbl U_all)
    (hstep : dpCekStep ⟨H, .foldCall fd w, env, k, ms⟩ = some s')
    (hb_H : H.length ≤ b) (hb_ms : maxMemoLen ms ≤ b)
    (heArg : EvalVal eArg ρ
      (.pair tyNat (tyDpState (tbl.exprs.length - 1) (tbl.folds.length - 1) (tbl.polys.length - 1))
        (ValTree.ofNat b) (encDpState tbl ⟨H, .foldCall fd w, env, k, ms⟩))) :
    EvalVal (.app (eDpStepFoldCall tbl) eArg) ρ (encDpState tbl s') := by
  let E := tbl.exprs.length - 1
  let F := tbl.folds.length - 1
  let P := tbl.polys.length - 1
  let s : DpCekState := ⟨H, .foldCall fd w, env, k, ms⟩
  let arg0 := ValTree.pair tyNat (tyDpState E F P) (ValTree.ofNat b) (encDpState tbl s)
  cases ms with
  | nil => cases hstep
  | cons m ms' =>
    have hw_lt : w < H.length := hIn.2.1.2
    have hm_le : m.length ≤ b := le_trans (le_max_left _ _) hb_ms
    refine .app heArg ?_
    let ρ0 := ρ.extend 0 arg0
    change EvalVal _ ρ0 _
    have hP0 := evalVal_eDpProj (EvalVal.var (x := 0) (ρ := ρ0) (v := arg0) (by simp [ρ0, arg0]))
    refine evalVal_case_false hP0.2.2.2.1 ?_
    refine evalVal_case_false (.var rfl) ?_
    refine evalVal_case_true (.var rfl) ?_
    let v5 := ValTree.pair (tyFin F) tyNat (valFin F (idxOfFold tbl.folds fd)) (ValTree.ofNat w)
    let v4 := ValTree.inj true (.prod (tyFin F) tyNat) (.prod (tyFin F) (.prod (tyFin P) tyNat)) v5
    let v2 := ValTree.inj false tyNat (tyDpCtrlT2 F P) v4
    let ρ5 := ((ρ0.extend 2 v2).extend 4 v4).extend 5 v5
    change EvalVal _ ρ5 _
    have hP5 := evalVal_eDpProj
      (EvalVal.var (x := 0) (ρ := ρ5) (v := arg0) (by simp [ρ5, ρ0, arg0]))
    refine evalVal_case_false (.destrS hP5.2.2.2.2.2.2) ?_
    let v8 := ValTree.pair tyDpMemo tyDpMemos (encDpMemo m) (encDpMemos ms')
    let ρ8 := ρ5.extend 8 v8
    change EvalVal _ ρ8 _
    have hP8 := evalVal_eDpProj (EvalVal.var (x := 0) (ρ := ρ8) (v := arg0)
      (by simp [ρ8, ρ5, ρ0, arg0]))
    have hv5_8 : EvalVal (.var 5) ρ8 v5 := EvalVal.var (by simp [ρ8, ρ5, v5])
    have hv8_8 : EvalVal (.var 8) ρ8 v8 := EvalVal.var (by simp [ρ8, v8])
    have hlu_ev := evalVal_eLookupNatS isInhabited_tyNat
      (b := b) (k := w) (as := m.map fun p : ℕ × ℕ ↦ (p.1, ValTree.ofNat p.2))
      (by omega) (by simpa using hm_le)
      (fun p hp ↦ by obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp; exact ValTree.hasType_ofNat q.2)
      (evalVal_pair' (ValTree.hasType_ofNat b)
        (.pair (ValTree.hasType_ofNat w) (hasType_encDpMemo m))
        hP8.1 (evalVal_pair' (ValTree.hasType_ofNat w) (hasType_encDpMemo m)
          (evalVal_proj_false hv5_8) (evalVal_proj_true hv8_8)))
    rw [find?_encDpMemo m w] at hlu_ev
    simp only [dpCekStep_foldCall] at hstep
    cases hlu : dpLookup m w with
    | some res =>
      simp only [hlu, Option.some.injEq] at hstep; subst hstep
      rw [hlu] at hlu_ev
      refine .app hlu_ev ?_
      let ρ9 := ρ8.extend 9 (.pair tyBool tyNat (ValTree.ofBool true) (ValTree.ofNat res))
      change EvalVal _ ρ9 _
      refine evalVal_case_true (evalVal_proj_true (.var rfl)) ?_
      let ρ10 := ρ9.extend 10 .unit
      change EvalVal _ ρ10 _
      have hP10 := evalVal_eDpProj (EvalVal.var (x := 0) (ρ := ρ10) (v := arg0)
        (by simp [ρ10, ρ9, ρ8, ρ5, ρ0, arg0]))
      have hv9_10 : EvalVal (.var 9) ρ10
          (.pair tyBool tyNat (ValTree.ofBool true) (ValTree.ofNat res)) :=
        EvalVal.var (by simp [ρ10, ρ9])
      exact evalVal_eMkDpState hP10.2.2.1 (.inj (.inj (evalVal_proj_false hv9_10)))
        hP10.2.2.2.2.1 hP10.2.2.2.2.2.1 hP10.2.2.2.2.2.2
    | none =>
      simp only [hlu] at hstep
      cases hnd : H[w]? with
      | none => simp [hnd] at hstep
      | some nd =>
        cases nd with
        | constr P' c_w =>
          simp only [hnd, Option.some.injEq] at hstep; subst hstep
          rw [hlu] at hlu_ev
          refine .app hlu_ev ?_
          let ρ9 := ρ8.extend 9 (.pair tyBool tyNat (ValTree.ofBool false) (defaultValS tyNat))
          change EvalVal _ ρ9 _
          refine evalVal_case_false (evalVal_proj_true (.var rfl)) ?_
          let ρ11 := ρ9.extend 11 .unit
          change EvalVal _ ρ11 _
          have hP11 := evalVal_eDpProj (EvalVal.var (x := 0) (ρ := ρ11) (v := arg0)
            (by simp [ρ11, ρ9, ρ8, ρ5, ρ0, arg0]))
          have hv5_11 : EvalVal (.var 5) ρ11 v5 := EvalVal.var (by simp [ρ11, ρ9, ρ8, ρ5, v5])
          have hget_nd : H[w]'hw_lt = .constr P' c_w := by
            rw [List.getElem?_eq_getElem hw_lt, Option.some.injEq] at hnd; exact hnd
          have hc_ev : EvalVal (.app eVertChild1S (.app eVtgGetS
                (.pair eDpB (.pair eDpHeap (.proj false (.var 5)))))) ρ11 (ValTree.ofNat c_w) := by
            have hg := evalVal_eVtgGetS hw_lt hb_H
              (evalVal_pair' (ValTree.hasType_ofNat b)
                (.pair (hasType_encVtgNodes H) (ValTree.hasType_ofNat w))
                hP11.1 (evalVal_pair' (hasType_encVtgNodes H) (ValTree.hasType_ofNat w)
                  hP11.2.2.1 (evalVal_proj_false hv5_11)))
            rw [hget_nd] at hg
            exact evalVal_eVertChild1S_constr hg
          refine .app hc_ev ?_
          let ρ12 := ρ11.extend 12 (ValTree.ofNat c_w)
          change EvalVal _ ρ12 _
          obtain ⟨hlt_fd, hget_fd⟩ := idxOfFold_spec hIn.2.1.1
          have hfv : ∀ i : Fin (F + 1), 99 ∉ (match tbl.folds[i.val]? with
              | some fd' =>
                eMkDpState eDpHeap (eCtrlApplyP E F P (.proj true (.var 5))
                  (eValFinS P (idxOfPoly tbl.polys (fd'.P, fd'.γ))) (.var 12)) eDpEnv
                  (eConsS (tyDpFrame E F P)
                    (eFrFoldFinish E F P (.proj true (.var 5)) (.proj false (.var 5))) eDpKont)
                  eDpMemos
              | none => eDpSt).fv := by
            intro i
            let Γf : Ctx RTy := [(0, .prod (.normMu polyNat) (safeTy (tyDpState E F P))),
              (5, safeTy (.prod (tyFin F) tyNat)), (12, safeTy tyNat)]
            refine not_mem_fv_of_hasTypeRS1 (τ := .ground (safeTy (tyDpState E F P))) (Γ := Γf) ?_
              (by simp [Γf])
            cases tbl.folds[i.val]? with
            | none =>
              exact (hasTypeRS1_eDpProj (E := E) (F := F) (P := P)
                (by simp [Γf])).2.1
            | some fd' =>
              exact hasTypeRS1_eDpFoldCallMissBr tbl fd'
                (by simp [Γf, E, F, P]) (by simp [Γf, F])
                (by simp [Γf])
          have hv5_12 : EvalVal (.var 5) ρ12 v5 := EvalVal.var (by simp [ρ12, ρ11, ρ9, ρ8, ρ5, v5])
          refine evalVal_eCaseFinS F 99 (k := idxOfFold tbl.folds fd) (by omega) hfv
            (evalVal_proj_true hv5_12) ?_
          simp only [List.getElem?_eq_getElem hlt_fd, hget_fd]
          have hP12 := evalVal_eDpProj (EvalVal.var (x := 0) (ρ := ρ12) (v := arg0)
            (by simp [ρ12, ρ11, ρ9, ρ8, ρ5, ρ0, arg0]))
          have hv12 : EvalVal (.var 12) ρ12 (ValTree.ofNat c_w) := EvalVal.var (by simp [ρ12])
          have hctrl_ev : EvalVal (eCtrlApplyP E F P (.proj true (.var 5))
                (eValFinS P (idxOfPoly tbl.polys (fd.P, fd.γ))) (.var 12)) ρ12
              (encDpCtrl tbl (.applyP fd fd.P c_w)) :=
            .inj (.inj (.inj (evalVal_pair' (hasType_valFin F _)
              (.pair (hasType_valFin P _) (ValTree.hasType_ofNat c_w))
              (evalVal_proj_true hv5_12)
              (evalVal_pair' (hasType_valFin P _) (ValTree.hasType_ofNat c_w)
                (evalVal_eValFinS P _ ρ12) hv12))))
          have hfr_ev : EvalVal (eFrFoldFinish E F P (.proj true (.var 5)) (.proj false (.var 5)))
              ρ12 (encDpFrame tbl (.foldFinish fd w)) :=
            .inj (.inj (.inj (evalVal_pair' (hasType_valFin F _) (ValTree.hasType_ofNat w)
              (evalVal_proj_true hv5_12) (evalVal_proj_false hv5_12))))
          have hk_ev : EvalVal (eConsS (tyDpFrame E F P)
                (eFrFoldFinish E F P (.proj true (.var 5)) (.proj false (.var 5))) eDpKont)
              ρ12 (encDpKont tbl (.foldFinish fd w :: k)) :=
            evalVal_eConsS (hasType_encDpFrame tbl (.foldFinish fd w))
              (fun u hu ↦ by
                obtain ⟨fr, _, rfl⟩ := List.mem_map.mp hu; exact hasType_encDpFrame tbl fr)
              hfr_ev hP12.2.2.2.2.2.1
          exact evalVal_eMkDpState hP12.2.2.1 hctrl_ev hP12.2.2.2.2.1 hk_ev hP12.2.2.2.2.2.2
        | _ => simp [hnd] at hstep

/-! ### Compiled Sub-Step 3: `.applyP` Control (`eDpStepApplyP`) -/

/-- Branch expression for `.applyP fd G u` at `(G, γ)` (uses `.var 0 = (b, st)` and
`.var 6 = (fIdx, (pIdx, u))`). -/
@[expose] def eDpStepApplyPBranch (tbl : DpTables) (p : PolyF × NormTy) : Expr :=
  let E := tbl.exprs.length - 1
  let F := tbl.folds.length - 1
  let P := tbl.polys.length - 1
  let fE := Expr.proj true (.var 6)
  let uE := Expr.proj false (.proj false (.var 6))
  match p with
  | (.id, _) =>
    eMkDpState eDpHeap (eCtrlFoldCall E F P fE uE) eDpEnv eDpKont eDpMemos
  | (.const _, _) =>
    eMkDpState eDpHeap (eCtrlVal E F P uE) eDpEnv eDpKont eDpMemos
  | (.sum F₁ F₂, γ) =>
    .app (.lam 7 (.case (.app eVertIsInj1S (.var 7))
      8 (eMkDpState eDpHeap
          (eCtrlApplyP E F P fE (eValFinS P (idxOfPoly tbl.polys (F₁, γ)))
            (.app eVertChild1S (.var 7)))
          eDpEnv
          (eConsS (tyDpFrame E F P)
            (eFrApInj E F P (eBoolS true) (idxOfPoly tbl.polys (.sum F₁ F₂, γ))) eDpKont)
          eDpMemos)
      9 (eMkDpState eDpHeap
          (eCtrlApplyP E F P fE (eValFinS P (idxOfPoly tbl.polys (F₂, γ)))
            (.app eVertChild1S (.var 7)))
          eDpEnv
          (eConsS (tyDpFrame E F P)
            (eFrApInj E F P (eBoolS false) (idxOfPoly tbl.polys (.sum F₁ F₂, γ))) eDpKont)
          eDpMemos)))
      (.app eVtgGetS (.pair eDpB (.pair eDpHeap uE)))
  | (.prod F₁ F₂, γ) =>
    .app (.lam 7 (eMkDpState eDpHeap
      (eCtrlApplyP E F P fE (eValFinS P (idxOfPoly tbl.polys (F₁, γ)))
        (.app eVertChild1S (.var 7)))
      eDpEnv
      (eConsS (tyDpFrame E F P)
        (eFrApPair1 E F P fE (idxOfPoly tbl.polys (.prod F₁ F₂, γ)) (.app eVertChild2S (.var 7)))
        eDpKont)
      eDpMemos))
      (.app eVtgGetS (.pair eDpB (.pair eDpHeap uE)))

/-- Compiled `.applyP` handler `eDpStepApplyP tbl : tyNat × safe(tyDpState) → safe(tyDpState)`. -/
@[expose] def eDpStepApplyP (tbl : DpTables) : Expr :=
  let P := tbl.polys.length - 1
  .lam 0 (.case eDpCtrl 1 eDpSt 2 (.case (.var 2) 3 eDpSt 4 (.case (.var 4)
    5 eDpSt
    6 (eCaseFinS P 99 (.proj true (.proj false (.var 6))) fun i ↦
        match tbl.polys[i.val]? with
        | some p => eDpStepApplyPBranch tbl p
        | none => eDpSt))))

/-- `eDpStepApplyP tbl` has sequential folds after erasure. -/
theorem seq_eDpStepApplyP (tbl : DpTables) :
    (eDpStepApplyP tbl).eraseRS1.allFoldsSequential = true := by
  have hbr : ∀ p, (eDpStepApplyPBranch tbl p).eraseRS1.allFoldsSequential = true := by
    rintro ⟨G, γ⟩
    cases G with
    | id =>
      simp [eDpStepApplyPBranch]
    | const _ =>
      simp [eDpStepApplyPBranch]
    | sum F₁ F₂ =>
      simp [eDpStepApplyPBranch, seq_eValFinS, seq_eVertOps.2.1, seq_eVertOps.2.2.2, seq_eVtgGetS]
    | prod F₁ F₂ =>
      simp [eDpStepApplyPBranch, seq_eValFinS, seq_eVertOps.2.1, seq_eVertOps.2.2.1, seq_eVtgGetS]
  simp only [eDpStepApplyP, seq_eDpCtrl, seq_eDpSt, Expr.eraseRS1_var, Expr.eraseRS1_lam,
    Expr.eraseRS1_case,
    Expr.allFoldsSequential_var,
    Expr.allFoldsSequential_lam,
    Expr.allFoldsSequential_case,
    Bool.and_eq_true, true_and,
    and_true]
  refine seq_eCaseFinS _ 99 rfl fun i ↦ ?_
  cases tbl.polys[i.val]? with
  | none => rfl
  | some p => exact hbr p

private theorem hasTypeRS1_eDpStepApplyPBranch (tbl : DpTables) (p : PolyF × NormTy) {Γ' : Ctx RTy}
    (h0 : Γ'.lookup 0 = some (.prod (.normMu polyNat)
      (safeTy (tyDpState (tbl.exprs.length - 1) (tbl.folds.length - 1) (tbl.polys.length - 1)))))
    (h6 : Γ'.lookup 6 = some (safeTy (.prod (tyFin (tbl.folds.length - 1))
      (.prod (tyFin (tbl.polys.length - 1)) tyNat)))) :
    let E := tbl.exprs.length - 1
    let F := tbl.folds.length - 1
    let P := tbl.polys.length - 1
    HasTypeRS1 Γ' (eDpStepApplyPBranch tbl p) (.ground (safeTy (tyDpState E F P))) := by
  intro E F P
  have hP := hasTypeRS1_eDpProj (Γ := Γ') (E := E) (F := F) (P := P) h0
  have hv6 : ∀ Γ'', Γ''.lookup 6 = some (safeTy (.prod (tyFin F) (.prod (tyFin P) tyNat))) →
      HasTypeRS1 Γ'' (.var 6)
        (.ground (.prod (safeTy (tyFin F)) (.prod (safeTy (tyFin P)) (safeTy tyNat)))) :=
    fun _ h ↦ hasTypeRS1_var_safe (.prod (tyFin F) (.prod (tyFin P) tyNat)) rfl h
      (by simp [NormTy.isInhabited])
  rcases p with ⟨G, γ⟩
  cases G with
  | id =>
    exact hasTypeRS1_eMkDpState hP.2.2.1
      (hasTypeRS1_injS (b := false) (isInhabited_tyFin E) (isInhabited_tyDpCtrlT1 F P)
        (hasTypeRS1_injS (b := false) isInhabited_tyNat (isInhabited_tyDpCtrlT2 F P)
          (hasTypeRS1_injS (b := true) (by simp [NormTy.isInhabited]) (by simp [NormTy.isInhabited])
            (.pair (.proj (b := true) (hv6 Γ' h6))
              (.proj (b := false) (.proj (b := false) (hv6 Γ' h6)))))))
      hP.2.2.2.2.1 hP.2.2.2.2.2.1 hP.2.2.2.2.2.2
  | const _ =>
    exact hasTypeRS1_eMkDpState hP.2.2.1
      (hasTypeRS1_injS (b := false) (isInhabited_tyFin E) (isInhabited_tyDpCtrlT1 F P)
        (hasTypeRS1_injS (b := true) isInhabited_tyNat (isInhabited_tyDpCtrlT2 F P)
          (.proj (b := false) (.proj (b := false) (hv6 Γ' h6)))))
      hP.2.2.2.2.1 hP.2.2.2.2.2.1 hP.2.2.2.2.2.2
  | sum F₁ F₂ =>
    refine .app (.lam (by simp) ?_)
      (.app (hasTypeRS1_eVtgGetS Γ') (.pair hP.1 (.pair hP.2.2.1
        (.proj (b := false) (.proj (b := false) (hv6 Γ' h6))))))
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
      exact hasTypeRS1_eMkDpState hP8.2.2.1
        (hasTypeRS1_injS (b := false) (isInhabited_tyFin E) (isInhabited_tyDpCtrlT1 F P)
          (hasTypeRS1_injS (b := false) isInhabited_tyNat (isInhabited_tyDpCtrlT2 F P)
            (hasTypeRS1_injS (b := false) (by simp [NormTy.isInhabited])
              (by simp [NormTy.isInhabited])
              (.pair (.proj (b := true)
                  (hv6 Γ₈ (by simp [Γ₈, Γ₇, h6, F, P])))
                (.pair (hasTypeRS1_eValFinS P _ Γ₈)
                  (.app (hasTypeRS1_eVertChild1S Γ₈) (hv7 Γ₈ (by simp [Γ₈, Γ₇]))))))))
        hP8.2.2.2.2.1
        (hasTypeRS1_eConsS (isInhabited_tyDpFrame E F P)
          (hasTypeRS1_injS (b := false) (isInhabited_tyDpFrameL E) (isInhabited_tyDpFrameR F P)
            (hasTypeRS1_injS (b := true) (isInhabited_tyDpFrameRL F P) (isInhabited_tyDpFrameRR F)
              (hasTypeRS1_injS (b := true) (by simp [NormTy.isInhabited])
                (isInhabited_tyDpFrameRLR F P)
                (.pair (hasTypeRS1_eBoolS true Γ₈) (hasTypeRS1_eValFinS P _ Γ₈)))))
          hP8.2.2.2.2.2.1)
        hP8.2.2.2.2.2.2
    · let Γ₉ := Γ₇.extend 9 (safeTy .unit)
      have hP9 := hasTypeRS1_eDpProj (Γ := Γ₉) (E := E) (F := F) (P := P)
        (by simp [Γ₉, Γ₇, h0, E, F, P])
      exact hasTypeRS1_eMkDpState hP9.2.2.1
        (hasTypeRS1_injS (b := false) (isInhabited_tyFin E) (isInhabited_tyDpCtrlT1 F P)
          (hasTypeRS1_injS (b := false) isInhabited_tyNat (isInhabited_tyDpCtrlT2 F P)
            (hasTypeRS1_injS (b := false) (by simp [NormTy.isInhabited])
              (by simp [NormTy.isInhabited])
              (.pair (.proj (b := true)
                  (hv6 Γ₉ (by simp [Γ₉, Γ₇, h6, F, P])))
                (.pair (hasTypeRS1_eValFinS P _ Γ₉)
                  (.app (hasTypeRS1_eVertChild1S Γ₉) (hv7 Γ₉ (by simp [Γ₉, Γ₇]))))))))
        hP9.2.2.2.2.1
        (hasTypeRS1_eConsS (isInhabited_tyDpFrame E F P)
          (hasTypeRS1_injS (b := false) (isInhabited_tyDpFrameL E) (isInhabited_tyDpFrameR F P)
            (hasTypeRS1_injS (b := true) (isInhabited_tyDpFrameRL F P) (isInhabited_tyDpFrameRR F)
              (hasTypeRS1_injS (b := true) (by simp [NormTy.isInhabited])
                (isInhabited_tyDpFrameRLR F P)
                (.pair (hasTypeRS1_eBoolS false Γ₉) (hasTypeRS1_eValFinS P _ Γ₉)))))
          hP9.2.2.2.2.2.1)
        hP9.2.2.2.2.2.2
  | prod F₁ F₂ =>
    refine .app (.lam (by simp) ?_)
      (.app (hasTypeRS1_eVtgGetS Γ') (.pair hP.1 (.pair hP.2.2.1
        (.proj (b := false) (.proj (b := false) (hv6 Γ' h6))))))
    let Γ₇ := Γ'.extend 7 (safeTy tyVertex)
    have hP7 := hasTypeRS1_eDpProj (Γ := Γ₇) (E := E) (F := F) (P := P)
      (by simp [Γ₇, h0, E, F, P])
    have hv7 : HasTypeRS1 Γ₇ (.var 7) (.ground (safeTy tyVertex)) :=
      hasTypeRS1_var_safe tyVertex rfl (by simp [Γ₇]) isInhabited_tyVertex
    exact hasTypeRS1_eMkDpState hP7.2.2.1
      (hasTypeRS1_injS (b := false) (isInhabited_tyFin E) (isInhabited_tyDpCtrlT1 F P)
        (hasTypeRS1_injS (b := false) isInhabited_tyNat (isInhabited_tyDpCtrlT2 F P)
          (hasTypeRS1_injS (b := false) (by simp [NormTy.isInhabited])
            (by simp [NormTy.isInhabited])
            (.pair (.proj (b := true) (hv6 Γ₇ (by simp [Γ₇, h6, F, P])))
              (.pair (hasTypeRS1_eValFinS P _ Γ₇) (.app (hasTypeRS1_eVertChild1S Γ₇) hv7))))))
      hP7.2.2.2.2.1
      (hasTypeRS1_eConsS (isInhabited_tyDpFrame E F P)
        (hasTypeRS1_injS (b := false) (isInhabited_tyDpFrameL E) (isInhabited_tyDpFrameR F P)
          (hasTypeRS1_injS (b := true) (isInhabited_tyDpFrameRL F P) (isInhabited_tyDpFrameRR F)
            (hasTypeRS1_injS (b := false) (by simp [NormTy.isInhabited])
              (isInhabited_tyDpFrameRLR F P)
              (hasTypeRS1_injS (b := true) (by simp [NormTy.isInhabited])
                (by simp [NormTy.isInhabited])
                (.pair (.proj (b := true)
                    (hv6 Γ₇ (by simp [Γ₇, h6, F, P])))
                  (.pair (hasTypeRS1_eValFinS P _ Γ₇) (.app (hasTypeRS1_eVertChild2S Γ₇) hv7)))))))
        hP7.2.2.2.2.2.1)
      hP7.2.2.2.2.2.2

/-- Typing of `eDpStepApplyP tbl`. -/
theorem hasTypeRS1_eDpStepApplyP (tbl : DpTables) (Γ : Ctx RTy) :
    let E := tbl.exprs.length - 1
    let F := tbl.folds.length - 1
    let P := tbl.polys.length - 1
    HasTypeRS1 Γ (eDpStepApplyP tbl)
      (.arrow (.prod (.normMu polyNat) (safeTy (tyDpState E F P))) (safeTy (tyDpState E F P))) := by
  intro E F P
  refine hasTypeRS1_dpStepLam ?_
  let Γ₀ := Γ.extend 0 (.prod (.normMu polyNat) (safeTy (tyDpState E F P)))
  change HasTypeRS1 Γ₀ _ _
  have hDom : (RTy.prod (.normMu polyNat) (safeTy (tyDpState E F P))).isInhabited = true := by
    simp [show (RTy.normMu polyNat).isInhabited = true from isInhabited_tyNat]
  have hP0 := hasTypeRS1_eDpProj (Γ := Γ₀) (E := E) (F := F) (P := P) (by simp [Γ₀])
  refine .case (Or.inr (by simp)) hP0.2.2.2.1
    ((hasTypeRS1_eDpProj (E := E) (F := F) (P := P) (by simp [Γ₀])).2.1) ?_
  let Γ₂ := Γ₀.extend 2 (safeTy (tyDpCtrlT1 F P))
  change HasTypeRS1 Γ₂ _ _
  refine .case (Or.inr (by simp))
    (hasTypeRS1_var_safe (tyDpCtrlT1 F P) (τ := .sum (safeTy tyNat) (safeTy (tyDpCtrlT2 F P)))
      rfl (by simp [Γ₂]) (isInhabited_tyDpCtrlT1 F P))
    ((hasTypeRS1_eDpProj (E := E) (F := F) (P := P) (by simp [Γ₂, Γ₀])).2.1) ?_
  let Γ₄ := Γ₂.extend 4 (safeTy (tyDpCtrlT2 F P))
  change HasTypeRS1 Γ₄ _ _
  refine .case (Or.inr (by simp))
    (hasTypeRS1_var_safe (tyDpCtrlT2 F P)
      (τ := .sum (safeTy (.prod (tyFin F) tyNat))
        (safeTy (.prod (tyFin F) (.prod (tyFin P) tyNat))))
      rfl (by simp [Γ₄]) (isInhabited_tyDpCtrlT2 F P))
    ((hasTypeRS1_eDpProj (E := E) (F := F) (P := P) (by simp [Γ₄, Γ₂, Γ₀])).2.1) ?_
  let Γ₆ := Γ₄.extend 6 (safeTy (.prod (tyFin F) (.prod (tyFin P) tyNat)))
  change HasTypeRS1 Γ₆ _ _
  have hv6 : HasTypeRS1 Γ₆ (.var 6)
      (.ground (.prod (safeTy (tyFin F)) (.prod (safeTy (tyFin P)) (safeTy tyNat)))) :=
    hasTypeRS1_var_safe (.prod (tyFin F) (.prod (tyFin P) tyNat)) rfl (by simp [Γ₆])
      (by simp [NormTy.isInhabited])
  have hfv : ∀ i : Fin (P + 1),
      99 ∉ (match tbl.polys[i.val]? with
        | some p => eDpStepApplyPBranch tbl p | none => eDpSt).fv := by
    intro i
    let Γf : Ctx RTy := [(0, .prod (.normMu polyNat) (safeTy (tyDpState E F P))),
      (6, safeTy (.prod (tyFin F) (.prod (tyFin P) tyNat)))]
    refine not_mem_fv_of_hasTypeRS1 (τ := .ground (safeTy (tyDpState E F P))) (Γ := Γf) ?_
      (by simp [Γf])
    cases tbl.polys[i.val]? with
    | none =>
      exact (hasTypeRS1_eDpProj (E := E) (F := F) (P := P) (by simp [Γf])).2.1
    | some p =>
      exact hasTypeRS1_eDpStepApplyPBranch tbl p
        (by simp [Γf, E, F, P]) (by simp [Γf, F, P])
  refine hasTypeRS1_eCaseFinS P 99 (by simp) hfv (.proj (b := true) (.proj (b := false) hv6))
    fun i ↦ ?_
  cases tbl.polys[i.val]? with
  | none =>
    exact (hasTypeRS1_eDpProj (E := E) (F := F) (P := P) (by simp [Γ₆, Γ₄, Γ₂, Γ₀])).2.1
  | some p =>
    exact hasTypeRS1_eDpStepApplyPBranch tbl p
      (by simp [Γ₆, Γ₄, Γ₂, Γ₀, E, F, P]) (by simp [Γ₆, F, P])

/-- Exact `EvalVal` semantics of `eDpStepApplyP tbl` on any active `.applyP` step. -/
theorem evalVal_eDpStepApplyP {tbl : DpTables} {U_all : Finset NormTy}
    {eArg : Expr} {ρ : ValEnv} {b : ℕ} {H : List VNode} {fd : FoldDesc} {G : PolyF} {u : ℕ}
    {env : List (ℕ × ℕ)} {k : List DpCekFrame} {ms : List (List (ℕ × ℕ))} {s' : DpCekState}
    (hIn : (⟨H, .applyP fd G u, env, k, ms⟩ : DpCekState).InTable tbl U_all)
    (hstep : dpCekStep ⟨H, .applyP fd G u, env, k, ms⟩ = some s')
    (hb_H : H.length ≤ b)
    (heArg : EvalVal eArg ρ
      (.pair tyNat (tyDpState (tbl.exprs.length - 1) (tbl.folds.length - 1) (tbl.polys.length - 1))
        (ValTree.ofNat b) (encDpState tbl ⟨H, .applyP fd G u, env, k, ms⟩))) :
    EvalVal (.app (eDpStepApplyP tbl) eArg) ρ (encDpState tbl s') := by
  let E := tbl.exprs.length - 1
  let F := tbl.folds.length - 1
  let P := tbl.polys.length - 1
  let s : DpCekState := ⟨H, .applyP fd G u, env, k, ms⟩
  let arg0 := ValTree.pair tyNat (tyDpState E F P) (ValTree.ofNat b) (encDpState tbl s)
  have hu_lt : u < H.length := hIn.2.1.2.2
  refine .app heArg ?_
  let ρ0 := ρ.extend 0 arg0
  change EvalVal _ ρ0 _
  have hP0 := evalVal_eDpProj (EvalVal.var (x := 0) (ρ := ρ0) (v := arg0) (by simp [ρ0, arg0]))
  refine evalVal_case_false hP0.2.2.2.1 ?_
  refine evalVal_case_false (.var rfl) ?_
  refine evalVal_case_false (.var rfl) ?_
  let v6 := ValTree.pair (tyFin F) (.prod (tyFin P) tyNat) (valFin F (idxOfFold tbl.folds fd))
    (.pair (tyFin P) tyNat (valFin P (idxOfPoly tbl.polys (G, fd.γ))) (ValTree.ofNat u))
  let v4 := ValTree.inj false (.prod (tyFin F) tyNat) (.prod (tyFin F) (.prod (tyFin P) tyNat)) v6
  let v2 := ValTree.inj false tyNat (tyDpCtrlT2 F P) v4
  let ρ6 := ((ρ0.extend 2 v2).extend 4 v4).extend 6 v6
  change EvalVal _ ρ6 _
  obtain ⟨hlt_p, hget_p⟩ := idxOfPoly_spec hIn.2.1.2.1
  have hfv : ∀ i : Fin (P + 1),
      99 ∉ (match tbl.polys[i.val]? with
        | some p => eDpStepApplyPBranch tbl p | none => eDpSt).fv := by
    intro i
    let Γf : Ctx RTy := [(0, .prod (.normMu polyNat) (safeTy (tyDpState E F P))),
      (6, safeTy (.prod (tyFin F) (.prod (tyFin P) tyNat)))]
    refine not_mem_fv_of_hasTypeRS1 (τ := .ground (safeTy (tyDpState E F P))) (Γ := Γf) ?_
      (by simp [Γf])
    cases tbl.polys[i.val]? with
    | none =>
      exact (hasTypeRS1_eDpProj (E := E) (F := F) (P := P) (by simp [Γf])).2.1
    | some p =>
      exact hasTypeRS1_eDpStepApplyPBranch tbl p
        (by simp [Γf, E, F, P]) (by simp [Γf, F, P])
  have hv6 : EvalVal (.var 6) ρ6 v6 := EvalVal.var (by simp [ρ6, v6])
  refine evalVal_eCaseFinS P 99 (k := idxOfPoly tbl.polys (G, fd.γ)) (by omega) hfv
    (evalVal_proj_true (evalVal_proj_false hv6)) ?_
  simp only [List.getElem?_eq_getElem hlt_p, hget_p]
  have hP6 := evalVal_eDpProj (EvalVal.var (x := 0) (ρ := ρ6) (v := arg0) (by simp [ρ6, ρ0, arg0]))
  cases G with
  | id =>
    simp only [dpCekStep_applyP_id, Option.some.injEq] at hstep; subst hstep
    exact evalVal_eMkDpState hP6.2.2.1
      (.inj (.inj (.inj (evalVal_pair' (hasType_valFin F _) (ValTree.hasType_ofNat u)
        (evalVal_proj_true hv6) (evalVal_proj_false (evalVal_proj_false hv6))))))
      hP6.2.2.2.2.1 hP6.2.2.2.2.2.1 hP6.2.2.2.2.2.2
  | const A =>
    simp only [dpCekStep_applyP_const, Option.some.injEq] at hstep; subst hstep
    exact evalVal_eMkDpState hP6.2.2.1
      (.inj (.inj (evalVal_proj_false (evalVal_proj_false hv6))))
      hP6.2.2.2.2.1 hP6.2.2.2.2.2.1 hP6.2.2.2.2.2.2
  | sum F₁ F₂ =>
    simp only [dpCekStep_applyP_sum] at hstep
    cases hnd : H[u]? with
    | none => simp [hnd] at hstep
    | some nd =>
      cases nd with
      | inj b_u t₁ t₂ c =>
        simp only [hnd, Option.some.injEq] at hstep; subst hstep
        have hget_nd : H[u]'hu_lt = .inj b_u t₁ t₂ c := by
          rw [List.getElem?_eq_getElem hu_lt, Option.some.injEq] at hnd; exact hnd
        have hg := evalVal_eVtgGetS hu_lt hb_H
          (evalVal_pair' (ValTree.hasType_ofNat b)
            (.pair (hasType_encVtgNodes H) (ValTree.hasType_ofNat u))
            hP6.1 (evalVal_pair' (hasType_encVtgNodes H) (ValTree.hasType_ofNat u)
              hP6.2.2.1 (evalVal_proj_false (evalVal_proj_false hv6))))
        rw [hget_nd] at hg
        refine .app hg ?_
        let ρ7 := ρ6.extend 7 (encVNode (.inj b_u t₁ t₂ c))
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
            (by simp [ρ8, ρ7, ρ6, ρ0, arg0]))
          have hv6_8 : EvalVal (.var 6) ρ8 v6 := EvalVal.var (by simp [ρ8, ρ7, ρ6, v6])
          have hc_ev := evalVal_eVertChild1S_inj (EvalVal.var (x := 7) (ρ := ρ8)
            (v := encVNode (.inj true t₁ t₂ c)) (by simp [ρ8, ρ7]))
          have hfr_ev : EvalVal (eFrApInj E F P (eBoolS true)
                (idxOfPoly tbl.polys (.sum F₁ F₂, fd.γ))) ρ8
              (encDpFrame tbl (.apInj true F₁ F₂ fd.γ)) :=
            .inj (.inj (.inj (evalVal_pair' (hasType_ofBool true) (hasType_valFin P _)
              (evalVal_eBoolS true ρ8) (evalVal_eValFinS P _ ρ8))))
          exact evalVal_eMkDpState hP8.2.2.1
            (.inj (.inj (.inj (evalVal_pair' (hasType_valFin F _)
              (.pair (hasType_valFin P _) (ValTree.hasType_ofNat c))
              (evalVal_proj_true hv6_8)
              (evalVal_pair' (hasType_valFin P _) (ValTree.hasType_ofNat c)
                (evalVal_eValFinS P _ ρ8) hc_ev)))))
            hP8.2.2.2.2.1
            (evalVal_eConsS (hasType_encDpFrame tbl (.apInj true F₁ F₂ fd.γ))
              (fun x hx ↦ by
                obtain ⟨fr, _, rfl⟩ := List.mem_map.mp hx; exact hasType_encDpFrame tbl fr)
              hfr_ev hP8.2.2.2.2.2.1)
            hP8.2.2.2.2.2.2
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine evalVal_case_false his_ev ?_
          let ρ9 := ρ7.extend 9 .unit
          change EvalVal _ ρ9 _
          have hP9 := evalVal_eDpProj (EvalVal.var (x := 0) (ρ := ρ9) (v := arg0)
            (by simp [ρ9, ρ7, ρ6, ρ0, arg0]))
          have hv6_9 : EvalVal (.var 6) ρ9 v6 := EvalVal.var (by simp [ρ9, ρ7, ρ6, v6])
          have hc_ev := evalVal_eVertChild1S_inj (EvalVal.var (x := 7) (ρ := ρ9)
            (v := encVNode (.inj false t₁ t₂ c)) (by simp [ρ9, ρ7]))
          have hfr_ev : EvalVal (eFrApInj E F P (eBoolS false)
                (idxOfPoly tbl.polys (.sum F₁ F₂, fd.γ))) ρ9
              (encDpFrame tbl (.apInj false F₁ F₂ fd.γ)) :=
            .inj (.inj (.inj (evalVal_pair' (hasType_ofBool false) (hasType_valFin P _)
              (evalVal_eBoolS false ρ9) (evalVal_eValFinS P _ ρ9))))
          exact evalVal_eMkDpState hP9.2.2.1
            (.inj (.inj (.inj (evalVal_pair' (hasType_valFin F _)
              (.pair (hasType_valFin P _) (ValTree.hasType_ofNat c))
              (evalVal_proj_true hv6_9)
              (evalVal_pair' (hasType_valFin P _) (ValTree.hasType_ofNat c)
                (evalVal_eValFinS P _ ρ9) hc_ev)))))
            hP9.2.2.2.2.1
            (evalVal_eConsS (hasType_encDpFrame tbl (.apInj false F₁ F₂ fd.γ))
              (fun x hx ↦ by
                obtain ⟨fr, _, rfl⟩ := List.mem_map.mp hx; exact hasType_encDpFrame tbl fr)
              hfr_ev hP9.2.2.2.2.2.1)
            hP9.2.2.2.2.2.2
      | _ => simp [hnd] at hstep
  | prod F₁ F₂ =>
    simp only [dpCekStep_applyP_prod] at hstep
    cases hnd : H[u]? with
    | none => simp [hnd] at hstep
    | some nd =>
      cases nd with
      | pair t₁ t₂ c₁ c₂ =>
        simp only [hnd, Option.some.injEq] at hstep; subst hstep
        have hget_nd : H[u]'hu_lt = .pair t₁ t₂ c₁ c₂ := by
          rw [List.getElem?_eq_getElem hu_lt, Option.some.injEq] at hnd; exact hnd
        have hg := evalVal_eVtgGetS hu_lt hb_H
          (evalVal_pair' (ValTree.hasType_ofNat b)
            (.pair (hasType_encVtgNodes H) (ValTree.hasType_ofNat u))
            hP6.1 (evalVal_pair' (hasType_encVtgNodes H) (ValTree.hasType_ofNat u)
              hP6.2.2.1 (evalVal_proj_false (evalVal_proj_false hv6))))
        rw [hget_nd] at hg
        refine .app hg ?_
        let ρ7 := ρ6.extend 7 (encVNode (.pair t₁ t₂ c₁ c₂))
        change EvalVal _ ρ7 _
        have hP7 := evalVal_eDpProj (EvalVal.var (x := 0) (ρ := ρ7) (v := arg0)
          (by simp [ρ7, ρ6, ρ0, arg0]))
        have hv6_7 : EvalVal (.var 6) ρ7 v6 := EvalVal.var (by simp [ρ7, ρ6, v6])
        have hv7 : EvalVal (.var 7) ρ7 (encVNode (.pair t₁ t₂ c₁ c₂)) := EvalVal.var (by simp [ρ7])
        have hc1_ev := evalVal_eVertChild1S_pair hv7
        have hc2_ev := evalVal_eVertChild2S_pair hv7
        have hfr_ev : EvalVal (eFrApPair1 E F P (.proj true (.var 6))
              (idxOfPoly tbl.polys (.prod F₁ F₂, fd.γ)) (.app eVertChild2S (.var 7))) ρ7
            (encDpFrame tbl (.apPair1 fd F₁ F₂ c₂)) :=
          .inj (.inj (.inj (.inj (evalVal_pair' (hasType_valFin F _)
            (.pair (hasType_valFin P _) (ValTree.hasType_ofNat c₂))
            (evalVal_proj_true hv6_7)
            (evalVal_pair' (hasType_valFin P _) (ValTree.hasType_ofNat c₂)
              (evalVal_eValFinS P _ ρ7) hc2_ev)))))
        exact evalVal_eMkDpState hP7.2.2.1
          (.inj (.inj (.inj (evalVal_pair' (hasType_valFin F _)
            (.pair (hasType_valFin P _) (ValTree.hasType_ofNat c₁))
            (evalVal_proj_true hv6_7)
            (evalVal_pair' (hasType_valFin P _) (ValTree.hasType_ofNat c₁)
              (evalVal_eValFinS P _ ρ7) hc1_ev)))))
          hP7.2.2.2.2.1
          (evalVal_eConsS (hasType_encDpFrame tbl (.apPair1 fd F₁ F₂ c₂))
            (fun x hx ↦ by
              obtain ⟨fr, _, rfl⟩ := List.mem_map.mp hx; exact hasType_encDpFrame tbl fr)
            hfr_ev hP7.2.2.2.2.2.1)
          hP7.2.2.2.2.2.2
      | _ => simp [hnd] at hstep

end Papers.arxiv_2205_10348
