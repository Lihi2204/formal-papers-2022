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

public import Papers.arxiv_2205_10348.DpCekCompile
public import Papers.arxiv_2205_10348.Serialization

/-!
# The Factorization Theorem (`t:dp:byhand`)

This module wraps the compiled single-step sequential `RS₁⁻` DP-CEK transition function
`eDpCekStep` (`DpCekCompile.lean`) in a polynomially clocked safe iterator `eDpCekRS1` followed by
maximal-sharing hash-consing compression (`eVtgCompressS`), establishing **Theorem `t:dp:byhand`**
(`ms.tex:2596-2637`): every DP-poly-cost `S₁⁻`-function `f : γ₁ → γ₀` factors as
`f = deserialize_{γ₀} ∘ f̂ ∘ serialize_{γ₁}`, where `f̂ : tyVtg → tyVtg` is both a closed
sequential `RS₁⁻`-function and (after erasure) a closed TD-poly-cost `S₁⁻`-function.

## Main definitions
- `eDpCekStepWrap`: adapter of `eDpCekStep` for `eIterCtxS` with dummy safe context `unit`.
- `eDpExtractRoot`: extracts `(H_fin, r_fin)` from a final DP-CEK state.
- `eDpCekRS1`: closed sequential `RS₁⁻` DP-CEK simulator `tyVtg → tyVtg`.

## Main results
- `seq_eDpCekRS1`, `hasTypeRS1_eDpCekRS1`, `evalVal_eDpCekRS1`.
- `theorem_dp_byhand` (Theorem `t:dp:byhand`).
-/

public section

namespace Papers.arxiv_2205_10348

/-! ### Iterator Step Wrapper and Final-Root Extractor -/

/-- Adapter of `eDpCekStep tbl` for `eIterCtxS` with dummy safe context `unit`:
`eDpCekStepWrap tbl : ((tyNat × safe(unit)) × safe(tyDpState)) → safe(tyDpState)`. -/
@[expose] def eDpCekStepWrap (tbl : DpTables) : Expr :=
  .lam 0 (.app (eDpCekStep tbl) (.pair (.proj true (.proj true (.var 0))) (.proj false (.var 0))))

/-- `eDpCekStepWrap tbl` has sequential folds after erasure. -/
theorem seq_eDpCekStepWrap (tbl : DpTables) :
    (eDpCekStepWrap tbl).eraseRS1.allFoldsSequential = true := by
  simp [eDpCekStepWrap, seq_eDpCekStep]

/-- Typing of `eDpCekStepWrap tbl`. -/
theorem hasTypeRS1_eDpCekStepWrap (tbl : DpTables) (Γ : Ctx RTy) :
    let E := tbl.exprs.length - 1
    let F := tbl.folds.length - 1
    let P := tbl.polys.length - 1
    HasTypeRS1 Γ (eDpCekStepWrap tbl)
      (.arrow (.prod (.prod (.normMu polyNat) (safeTy .unit)) (safeTy (tyDpState E F P)))
        (safeTy (tyDpState E F P))) := by
  intro E F P
  have hDom : (RTy.prod (.prod (.normMu polyNat) (safeTy .unit))
      (safeTy (tyDpState E F P))).isInhabited = true := by
    simp [show (RTy.normMu polyNat).isInhabited = true from isInhabited_tyNat]
  refine .lam hDom ?_
  let Γ₀ := Γ.extend 0 (.prod (.prod (.normMu polyNat) (safeTy .unit)) (safeTy (tyDpState E F P)))
  change HasTypeRS1 Γ₀ _ _
  have hv0 : HasTypeRS1 Γ₀ (.var 0)
      (.ground (.prod (.prod (.normMu polyNat) (safeTy .unit)) (safeTy (tyDpState E F P)))) :=
    .var (by simp [Γ₀]) hDom
  exact .app (hasTypeRS1_eDpCekStep tbl Γ₀)
    (.pair (.proj (b := true) (.proj (b := true) hv0)) (.proj (b := false) hv0))

/-- Safe extractor `(H_fin, r_fin)` from a DP-CEK state `st : safe(tyDpState E F P)`
(returns `0` as fallback root if `ctrl` is not `.val`). -/
@[expose] def eDpExtractRoot : Expr :=
  .lam 0 (.pair (.proj true (.var 0))
    (.case (.proj true (.proj false (.var 0)))
      1 eZeroS
      2 (.case (.var 2) 3 (.var 3) 4 eZeroS)))

/-- `eDpExtractRoot` has sequential folds after erasure. -/
theorem seq_eDpExtractRoot :
    eDpExtractRoot.eraseRS1.allFoldsSequential = true := rfl

/-- Typing of `eDpExtractRoot`. -/
theorem hasTypeRS1_eDpExtractRoot (E F P : ℕ) (Γ : Ctx RTy) :
    HasTypeRS1 Γ eDpExtractRoot
      (.arrow (safeTy (tyDpState E F P)) (safeTy (.prod tyVtg tyNat))) := by
  refine .lam (by simp) ?_
  let Γ₀ := Γ.extend 0 (safeTy (tyDpState E F P))
  change HasTypeRS1 Γ₀ _ _
  have hv0 : HasTypeRS1 Γ₀ (.var 0)
      (.ground (.prod (safeTy tyVtg) (.prod (safeTy (tyDpCtrl E F P))
        (.prod (safeTy tyDpEnv) (.prod (safeTy (tyDpKont E F P)) (safeTy tyDpMemos)))))) :=
    hasTypeRS1_var_safe (tyDpState E F P) rfl (by simp [Γ₀]) (isInhabited_tyDpState E F P)
  refine .pair (.proj (b := true) hv0) ?_
  have hctrl : HasTypeRS1 Γ₀ (.proj true (.proj false (.var 0)))
      (.ground (.sum (safeTy (tyFin E)) (safeTy (tyDpCtrlT1 F P)))) :=
    .proj (b := true) (.proj (b := false) hv0)
  refine .case (Or.inr (by simp)) hctrl (hasTypeRS1_eZeroS _) ?_
  let Γ₂ := Γ₀.extend 2 (safeTy (tyDpCtrlT1 F P))
  change HasTypeRS1 Γ₂ _ _
  exact .case (Or.inr (by simp))
    (hasTypeRS1_var_safe (tyDpCtrlT1 F P) (τ := .sum (safeTy tyNat) (safeTy (tyDpCtrlT2 F P)))
      rfl (by simp [Γ₂]) (isInhabited_tyDpCtrlT1 F P))
    (hasTypeRS1_var_safe tyNat rfl (by simp) isInhabited_tyNat) (hasTypeRS1_eZeroS _)

/-- Exact `EvalVal` semantics of `eDpExtractRoot` on a `.val r` state. -/
theorem evalVal_eDpExtractRoot {tbl : DpTables} {e : Expr} {ρ : ValEnv}
    {H : List VNode} {r : ℕ} {env : List (ℕ × ℕ)} {k : List DpCekFrame}
    {ms : List (List (ℕ × ℕ))}
    (he : EvalVal e ρ (encDpState tbl ⟨H, .val r, env, k, ms⟩)) :
    EvalVal (.app eDpExtractRoot e) ρ (.pair tyVtg tyNat (encVtgNodes H) (ValTree.ofNat r)) := by
  let st := encDpState tbl ⟨H, .val r, env, k, ms⟩
  refine .app he ?_
  let ρ0 := ρ.extend 0 st
  change EvalVal _ ρ0 _
  have hv0 : EvalVal (.var 0) ρ0 st := EvalVal.var (by simp [ρ0, st])
  have hH : EvalVal (.proj true (.var 0)) ρ0 (encVtgNodes H) :=
    evalVal_proj_true hv0
  have hctrl : EvalVal (.proj true (.proj false (.var 0))) ρ0 (encDpCtrl tbl (.val r)) :=
    evalVal_proj_true (evalVal_proj_false hv0)
  refine evalVal_pair' (hasType_encVtgNodes H) (ValTree.hasType_ofNat r) hH ?_
  refine evalVal_case_false hctrl ?_
  exact evalVal_case_true (.var rfl) (EvalVal.var (by simp))

/-! ### Complete Compiled DP-CEK Simulator (`eDpCekRS1`) -/

/-- Closed sequential `RS₁⁻` simulator `eDpCekRS1 tbl q_clock : tyVtg → tyVtg`:
given an encoded acyclic input heap `L` of length `≥ 1`, computes clock
`b = q_clock(size(L))`, runs `b` steps of `eDpCekStep tbl` from the initial DP-CEK state
`(H_init, .expr exprs[0], [(vars[0], H_init.len - 1)], [], [])`, extracts `(H_fin, r_fin)`, and
compresses the result via `eVtgCompressS`. -/
@[expose] def eDpCekRS1 (tbl : DpTables) (q_clock : Polynomial ℕ) : Expr :=
  let E := tbl.exprs.length - 1
  let F := tbl.folds.length - 1
  let P := tbl.polys.length - 1
  let bE := Expr.app (ePoly q_clock) (.app (treeSizeExpr tyVtg) (.var 0))
  let st0 := eMkDpState (.toSafe (.var 0)) (eCtrlExpr E F P 0)
    (eConsS (.prod tyNat tyNat)
      (.pair eZeroS (.app ePredS (.app (eLenS tyVertex) (.pair (.var 1) (.toSafe (.var 0))))))
      (eNilS (.prod tyNat tyNat)))
    (eNilS (tyDpFrame E F P)) (eNilS tyDpMemo)
  let stFin := Expr.app (eIterCtxS (tyDpState E F P) (eDpCekStepWrap tbl))
    (.pair (.pair (.var 1) eUnitS) st0)
  .lam 0 (.app (.lam 1 (.toNorm (.app eVtgCompressS
    (.pair (.var 1) (.app eDpExtractRoot stFin))))) bE)

/-- `eDpCekRS1 tbl q_clock` has sequential folds after erasure. -/
theorem seq_eDpCekRS1 (tbl : DpTables) (q_clock : Polynomial ℕ) :
    (eDpCekRS1 tbl q_clock).eraseRS1.allFoldsSequential = true := by
  simp [eDpCekRS1, seq_ePoly, seq_treeSizeExpr isHSeq_tyVtg, seq_eVtgCompressS,
    seq_eDpExtractRoot, seq_eIterCtxS _ (seq_eDpCekStepWrap tbl), seq_ePredS,
    seq_eLenS]

/-- Typing of `eDpCekRS1 tbl q_clock : tyVtg → tyVtg`. -/
theorem hasTypeRS1_eDpCekRS1 (tbl : DpTables) (q_clock : Polynomial ℕ) (Γ : Ctx RTy) :
    HasTypeRS1 Γ (eDpCekRS1 tbl q_clock)
      (.arrow (RTy.ofNorm tyVtg) (RTy.ofNorm tyVtg)) := by
  let E := tbl.exprs.length - 1
  let F := tbl.folds.length - 1
  let P := tbl.polys.length - 1
  have hbody : ∀ Γ' : Ctx RTy,
      Γ'.lookup 0 = some (RTy.ofNorm tyVtg) →
      Γ'.lookup 1 = some (.normMu polyNat) →
      HasTypeRS1 Γ'
        (.app eVtgCompressS (.pair (.var 1) (.app eDpExtractRoot
          (.app (eIterCtxS (tyDpState E F P) (eDpCekStepWrap tbl))
            (.pair (.pair (.var 1) eUnitS)
              (eMkDpState (.toSafe (.var 0)) (eCtrlExpr E F P 0)
                (eConsS (.prod tyNat tyNat)
                  (.pair eZeroS
                    (.app ePredS (.app (eLenS tyVertex) (.pair (.var 1) (.toSafe (.var 0))))))
                  (eNilS (.prod tyNat tyNat)))
                (eNilS (tyDpFrame E F P)) (eNilS tyDpMemo)))))))
        (.ground (safeTy tyVtg)) := fun Γ' h0 h1 ↦ by
    have hv0 : HasTypeRS1 Γ' (.var 0) (.ground (RTy.ofNorm tyVtg)) :=
      .var h0 (by simp)
    have hv1 : HasTypeRS1 Γ' (.var 1) (.ground (.normMu polyNat)) :=
      .var h1 isInhabited_tyNat
    have hts0 : HasTypeRS1 Γ' (.toSafe (.var 0)) (.ground (safeTy tyVtg)) := .toSafe hv0
    have hst0 : HasTypeRS1 Γ'
        (eMkDpState (.toSafe (.var 0)) (eCtrlExpr E F P 0)
          (eConsS (.prod tyNat tyNat)
            (.pair eZeroS (.app ePredS (.app (eLenS tyVertex) (.pair (.var 1) (.toSafe (.var 0))))))
            (eNilS (.prod tyNat tyNat)))
          (eNilS (tyDpFrame E F P)) (eNilS tyDpMemo))
        (.ground (safeTy (tyDpState E F P))) :=
      hasTypeRS1_eMkDpState hts0
        (hasTypeRS1_injS (b := true) (isInhabited_tyFin E) (isInhabited_tyDpCtrlT1 F P)
          (hasTypeRS1_eValFinS E 0 Γ'))
        (hasTypeRS1_eConsS (by simp [NormTy.isInhabited])
          (.pair (hasTypeRS1_eZeroS Γ')
            (.app (hasTypeRS1_ePredS Γ')
              (.app (hasTypeRS1_eLenS isInhabited_tyVertex Γ') (.pair hv1 hts0))))
          (hasTypeRS1_eNilS (by simp [NormTy.isInhabited]) Γ'))
        (hasTypeRS1_eNilS (isInhabited_tyDpFrame E F P) Γ')
        (hasTypeRS1_eNilS isInhabited_tyDpMemo Γ')
    have hit : HasTypeRS1 Γ'
        (.app (eIterCtxS (tyDpState E F P) (eDpCekStepWrap tbl))
          (.pair (.pair (.var 1) eUnitS) _))
        (.ground (safeTy (tyDpState E F P))) :=
      .app (hasTypeRS1_eIterCtxS rfl (isInhabited_tyDpState E F P)
          (hasTypeRS1_eDpCekStepWrap tbl) Γ')
        (.pair (.pair hv1 (hasTypeRS1_eUnitS Γ')) hst0)
    exact .app (hasTypeRS1_eVtgCompressS Γ')
      (.pair hv1 (.app (hasTypeRS1_eDpExtractRoot E F P Γ') hit))
  refine .lam (by simp) ?_
  let Γ₀ := Γ.extend 0 (RTy.ofNorm tyVtg)
  change HasTypeRS1 Γ₀ _ _
  have hbE : HasTypeRS1 Γ₀ (.app (ePoly q_clock) (.app (treeSizeExpr tyVtg) (.var 0)))
      (.ground (.normMu polyNat)) :=
    .app (hasTypeRS1_ePoly Γ₀ q_clock)
      (.app (hasTypeRS1_treeSizeExpr tyVtg Γ₀ isHSeq_tyVtg isInhabited_tyVtg)
        (.var (by simp [Γ₀]) (by simp)))
  refine .app (.lam (show (RTy.normMu polyNat).isInhabited = true from isInhabited_tyNat) ?_) hbE
  let Γ₁ := Γ₀.extend 1 (.normMu polyNat)
  change HasTypeRS1 Γ₁ _ _
  have htn : (safeTy tyVtg).toNormRTy = RTy.ofNorm tyVtg := by simp
  rw [← htn]
  refine .toNorm ?_ (hbody Γ₁ (by simp [Γ₁, Γ₀]) (by simp [Γ₁]))
  intro x hfv
  obtain ⟨_, hlu⟩ := hasTypeRS1_fv_mem
    (hbody [(0, RTy.ofNorm tyVtg), (1, .normMu polyNat)] (by simp)
      (by simp)) x hfv
  simp only [Ctx.lookup_nil, Ctx.lookup_cons] at hlu
  split_ifs at hlu with hx0 hx1
  · subst hx0; exact ⟨RTy.ofNorm tyVtg, by simp [Γ₁, Γ₀], by simp⟩
  · subst hx1; exact ⟨.normMu polyNat, by simp [Γ₁], by simp⟩

private theorem idxOfExpr_exprSub_self (e : Expr) : idxOfExpr (exprSub e) e = 0 := by
  have ⟨tl, htl⟩ : ∃ tl, exprSub e = e :: tl := by cases e <;> exact ⟨_, rfl⟩
  simp [idxOfExpr_eq, htl, List.idxOf?_cons]

private theorem idxOfVar_varClosure_self (x : ℕ) (es : List Expr) :
    idxOfVar (varClosure x es) x = 0 := by
  simp [varClosure_eq, idxOfVar_eq, List.idxOf?_cons]

private theorem boundSize_le_of_acyclic_and_U {H : Heap} {U_all : Finset NormTy}
    (hU : ∀ nd ∈ H.nodes, nd.ty ∈ U_all) :
    ∀ i (hi : i < H.len), (H.nodes[i]'hi).boundSize ≤ max (maxTyBits U_all) H.len := by
  intro i hi
  have hty : (H.nodes[i]'hi).ty ∈ U_all := hU _ (List.getElem_mem hi)
  have hbits := encodeBits_length_le_maxTyBits hty
  cases hnd : H.nodes[i]'hi with
  | unit => simp
  | inj b t₁ t₂ c =>
    have hc : c < i := H.acyclic i hi c (by simp [hnd])
    rw [hnd] at hbits
    simp only [VNode.boundSize_inj,
      VNode.ty_inj] at hbits ⊢
    omega
  | pair t₁ t₂ c₁ c₂ =>
    have hc₁ : c₁ < i := H.acyclic i hi c₁ (by simp [hnd])
    have hc₂ : c₂ < i := H.acyclic i hi c₂ (by simp [hnd])
    rw [hnd] at hbits
    simp only [VNode.boundSize_pair,
      VNode.ty_pair] at hbits ⊢
    omega
  | constr P c =>
    have hc : c < i := H.acyclic i hi c (by simp [hnd])
    rw [hnd] at hbits
    simp only [
      VNode.boundSize_constr,
        VNode.ty_constr] at hbits ⊢
    omega

/-- Exact `EvalVal` semantics of `eDpCekRS1` along any terminating DP-CEK simulation:
when `q_clock` exceeds all table, length, step, and compression bounds, `eDpCekRS1` evaluates on
`encVtgNodes H_init.nodes` to `encVtgNodes (compressNodes H_fin.nodes r_fin)`. -/
theorem evalVal_eDpCekRS1 {x₁ : ℕ} {body : Expr} {U_all : Finset NormTy}
    {q_clock : Polynomial ℕ} {H_init H_fin : Heap} {n r_fin : ℕ} {e : Expr} {ρ : ValEnv}
    (hrun : dpCekRun n ⟨H_init.nodes, .expr body, [(x₁, H_init.len - 1)], [], []⟩ =
      ⟨H_fin.nodes, .val r_fin, [(x₁, H_init.len - 1)], [], []⟩)
    (hinv : ∀ t ≤ n,
      (dpCekRun t ⟨H_init.nodes, .expr body, [(x₁, H_init.len - 1)], [], []⟩).InTable
        (mkDpTables x₁ body) U_all)
    (hrf_lt : r_fin < H_fin.len)
    (hb_vars : (mkDpTables x₁ body).vars.length ≤ q_clock.eval (encVtgNodes H_init.nodes).cSize)
    (hb_ty : maxTyBits U_all ≤ q_clock.eval (encVtgNodes H_init.nodes).cSize)
    (hb_n : n ≤ q_clock.eval (encVtgNodes H_init.nodes).cSize)
    (hb_fin : 2 * (H_init.len + n) + 1 ≤ q_clock.eval (encVtgNodes H_init.nodes).cSize)
    (he : EvalVal e ρ (encVtgNodes H_init.nodes)) :
    EvalVal (.app (eDpCekRS1 (mkDpTables x₁ body) q_clock) e) ρ
      (encVtgNodes (compressNodes H_fin.nodes r_fin)) := by
  let tbl := mkDpTables x₁ body
  let E := tbl.exprs.length - 1
  let F := tbl.folds.length - 1
  let P := tbl.polys.length - 1
  let b := q_clock.eval (encVtgNodes H_init.nodes).cSize
  let s₀ : DpCekState := ⟨H_init.nodes, .expr body, [(x₁, H_init.len - 1)], [], []⟩
  have hvars_sub : ∀ ex ∈ tbl.exprs, ∀ x ∈ exprVars ex, x ∈ tbl.vars := fun ex hex x hx ↦
    List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨ex, hex, hx⟩)
  refine .app he ?_
  let ρ0 := ρ.extend 0 (encVtgNodes H_init.nodes)
  change EvalVal _ ρ0 _
  have hv0 : EvalVal (.var 0) ρ0 (encVtgNodes H_init.nodes) := EvalVal.var (by simp [ρ0])
  have hts := evalVal_treeSizeExpr tyVtg isHSeq_tyVtg (hasType_encVtgNodes H_init.nodes) hv0
  have hb_ev : EvalVal (.app (ePoly q_clock) (.app (treeSizeExpr tyVtg) (.var 0))) ρ0
      (ValTree.ofNat b) := evalVal_ePoly q_clock hts
  refine .app hb_ev ?_
  let ρ1 := ρ0.extend 1 (ValTree.ofNat b)
  change EvalVal _ ρ1 _
  have hv0_1 : EvalVal (.var 0) ρ1 (encVtgNodes H_init.nodes) := EvalVal.var (by simp [ρ1, ρ0])
  have hv1_1 : EvalVal (.var 1) ρ1 (ValTree.ofNat b) := EvalVal.var (by simp [ρ1])
  have hlen_ev : EvalVal (.app (eLenS tyVertex) (.pair (.var 1) (.toSafe (.var 0)))) ρ1
      (ValTree.ofNat H_init.len) := by
    have h1 := evalVal_eLenS (α := tyVertex) (vs := H_init.nodes.reverse.map encVNode)
      (fun u hu ↦ by obtain ⟨nd, _, rfl⟩ := List.mem_map.mp hu; exact hasType_encVNode nd)
      (by simp only [List.length_map, List.length_reverse]; change H_init.len ≤ b; omega)
      (evalVal_pair' (ValTree.hasType_ofNat b) (hasType_encVtgNodes H_init.nodes)
        hv1_1 (.toSafe hv0_1))
    simpa [Heap.len_eq_length] using h1
  let st0E := eMkDpState (.toSafe (.var 0)) (eCtrlExpr E F P 0)
    (eConsS (.prod tyNat tyNat)
      (.pair eZeroS (.app ePredS (.app (eLenS tyVertex) (.pair (.var 1) (.toSafe (.var 0))))))
      (eNilS (.prod tyNat tyNat)))
    (eNilS (tyDpFrame E F P)) (eNilS tyDpMemo)
  have hst0_ev : EvalVal st0E ρ1 (encDpState tbl s₀) := by
    have hctrl0 : EvalVal (eCtrlExpr E F P 0) ρ1 (encDpCtrl tbl (.expr body)) := by
      have hidx : idxOfExpr tbl.exprs body = 0 := idxOfExpr_exprSub_self body
      change EvalVal (eCtrlExpr E F P 0) ρ1
        (.inj true (tyFin E) (tyDpCtrlT1 F P) (valFin E (idxOfExpr tbl.exprs body)))
      rw [hidx]
      exact EvalVal.inj (evalVal_eValFinS E 0 ρ1)
    have henv0 : EvalVal (eConsS (.prod tyNat tyNat)
          (.pair eZeroS (.app ePredS (.app (eLenS tyVertex) (.pair (.var 1) (.toSafe (.var 0))))))
          (eNilS (.prod tyNat tyNat))) ρ1 (encDpEnv tbl [(x₁, H_init.len - 1)]) := by
      have hidx : idxOfVar tbl.vars x₁ = 0 := idxOfVar_varClosure_self x₁ tbl.exprs
      have h1 := evalVal_eConsS (.pair (ValTree.hasType_ofNat 0)
          (ValTree.hasType_ofNat (H_init.len - 1)))
        (fun _ h ↦ by simp at h)
        (evalVal_pair' (ValTree.hasType_ofNat 0) (ValTree.hasType_ofNat (H_init.len - 1))
          (evalVal_eZeroS ρ1) (evalVal_ePredS hlen_ev))
        (evalVal_eNilS (.prod tyNat tyNat) ρ1)
      simpa [encDpEnv_eq, encNatAlist_eq, hidx] using h1
    exact evalVal_eMkDpState (.toSafe hv0_1) hctrl0 henv0
      (evalVal_eNilS (tyDpFrame E F P) ρ1) (evalVal_eNilS tyDpMemo ρ1)
  have hiter : EvalVal (.app (eIterCtxS (tyDpState E F P) (eDpCekStepWrap tbl))
        (.pair (.pair (.var 1) eUnitS) st0E)) ρ1
      (encDpState tbl (dpCekRun b s₀)) := by
    refine evalVal_eIterCtxS (C := .unit) (S := tyDpState E F P) (b := b) (cV := .unit)
      (F := fun t ↦ encDpState tbl (dpCekRun t s₀)) .unit
      (fun t _ ↦ hasType_encDpState tbl (dpCekRun t s₀)) ?_ ?_
    · intro t ht e' ρ' he'
      refine .app he' ?_
      let v0 := ValTree.pair (.prod tyNat .unit) (tyDpState E F P)
        (.pair tyNat .unit (ValTree.ofNat b) .unit) (encDpState tbl (dpCekRun t s₀))
      let ρ'0 := ρ'.extend 0 v0
      change EvalVal _ ρ'0 _
      have hv0' : EvalVal (.var 0) ρ'0 v0 := EvalVal.var (by simp [ρ'0, v0])
      have harg_ev : EvalVal (.pair (.proj true (.proj true (.var 0))) (.proj false (.var 0))) ρ'0
          (.pair tyNat (tyDpState E F P) (ValTree.ofNat b) (encDpState tbl (dpCekRun t s₀))) :=
        evalVal_pair' (ValTree.hasType_ofNat b) (hasType_encDpState tbl _)
          (evalVal_proj_true (evalVal_proj_true hv0')) (evalVal_proj_false hv0')
      rcases dpCekRun_step_or_final hrun t with ⟨htn, hst⟩ | hfin
      · obtain ⟨hbH, hbEnv, hbMs⟩ := dpCekRun_bounds_le t s₀
        have hlen_t : (dpCekRun t s₀).heap.length ≤ b := by
          have hsH : s₀.heap.length = H_init.len := rfl
          rw [hsH] at hbH; omega
        have henv_t : (dpCekRun t s₀).env.length ≤ b := by
          have hsE : s₀.env.length = 1 := rfl
          rw [hsE] at hbEnv; omega
        have hms_t : maxMemoLen (dpCekRun t s₀).memos ≤ b := by
          have hsM : maxMemoLen s₀.memos = 0 := rfl
          rw [hsM, Nat.zero_add] at hbMs; omega
        exact evalVal_eDpCekStep_some hvars_sub (hinv t (by omega)) hst hb_vars hb_ty
          hlen_t henv_t hms_t harg_ev
      · have hsucc : dpCekRun (t + 1) s₀ =
            ⟨H_fin.nodes, .val r_fin, [(x₁, H_init.len - 1)], [], []⟩ := by
          rw [dpCekRun_add, hfin]; rfl
        rw [hsucc]
        rw [hfin] at harg_ev
        exact evalVal_eDpCekStep_final harg_ev
    · exact evalVal_pair' (.pair (ValTree.hasType_ofNat b) .unit) (hasType_encDpState tbl s₀)
        (evalVal_pair' (ValTree.hasType_ofNat b) .unit hv1_1 (evalVal_eUnitS ρ1)) hst0_ev
  have hb_run : dpCekRun b s₀ = ⟨H_fin.nodes, .val r_fin, [(x₁, H_init.len - 1)], [], []⟩ := by
    have hsplit : b = n + (b - n) := by omega
    rw [hsplit, dpCekRun_add, hrun, dpCekRun_final]
  rw [hb_run] at hiter
  have hextr := evalVal_eDpExtractRoot hiter
  have hH_fin_len : H_fin.len ≤ H_init.len + n := by
    have h1 := (dpCekRun_bounds_le n s₀).1
    rw [hrun] at h1
    exact h1
  have hH_fin_U : ∀ nd ∈ H_fin.nodes, nd.ty ∈ U_all := by
    obtain ⟨_, _, hU'⟩ := (hinv n (le_refl n)).1
    rw [hrun] at hU'
    exact hU'
  have hnd_bd : ∀ i (hi : i < H_fin.len), (H_fin.nodes[i]'hi).boundSize ≤ b := fun i hi ↦ by
    have h1 := boundSize_le_of_acyclic_and_U hH_fin_U i hi
    omega
  exact .toNorm (evalVal_eVtgCompressS hrf_lt (by omega) hnd_bd
    (evalVal_pair' (ValTree.hasType_ofNat b)
      (.pair (hasType_encVtgNodes H_fin.nodes) (ValTree.hasType_ofNat r_fin)) hv1_1 hextr))

/-! ### Theorem `t:dp:byhand` (Factorization Theorem) -/

/-- **Theorem `t:dp:byhand` (Factorization Theorem)** (`ms.tex:2596-2637`):
for every closed DP-poly-cost `S₁⁻`-function `f : γ₁ → γ₀` computing `F : ValTree → ValTree`,
there exists a closed sequential `RS₁⁻`-function `fHatRS1 : tyVtg → tyVtg` whose erased
`S₁⁻`-form `fHat := fHatRS1.eraseRS1` is a TD-poly-cost `S₁⁻`-function computing a map
`FHat : ValTree → ValTree` such that:
1. `FHat` maps every `tyVtg` representation `L` of a type-`γ₁` value `v` to a compressed `tyVtg`
   representation of `F v.unfold`.
2. Extensional factorization: `F_deser (FHat (F_ser t)) = F t` for all `t : γ₁`.
3. Operational `EvalDP` factorization: `deserialize_{γ₀} (fHat (serialize_{γ₁} x₁))` computes `F`
   on every type-`γ₁` VTG. -/
theorem theorem_dp_byhand {f : Expr} {γ₁ γ₀ : NormTy} {F : ValTree → ValTree}
    (hf : HasTypeS1 [] f (.arrow γ₁ γ₀))
    (hcomp : ComputesFun f γ₁ γ₀ F)
    (hdp : IsPolyCostDP f γ₁) :
    ∃ (fHatRS1 : Expr) (FHat : ValTree → ValTree),
      HasTypeRS1 [] fHatRS1 (.arrow (RTy.ofNorm tyVtg) (RTy.ofNorm tyVtg)) ∧
      fHatRS1.eraseRS1.allFoldsSequential = true ∧
      HasTypeS1 [] fHatRS1.eraseRS1 (.arrow tyVtg tyVtg) ∧
      IsPolyCostTD fHatRS1.eraseRS1 tyVtg ∧
      ComputesFun fHatRS1 tyVtg tyVtg FHat ∧
      ComputesFun fHatRS1.eraseRS1 tyVtg tyVtg FHat ∧
      (∀ (v : Vtg), v.ty = γ₁ → ∀ (L : ValTree), VtgRepresents L v →
        IsCompressedRepOf (FHat L) (F v.unfold) γ₀) ∧
      (∀ (t : ValTree), t.HasType γ₁ →
        ∀ {L_ser : ValTree}, EvalVal (.app (serializeExpr γ₁) (.var 0)) [(0, t)] L_ser →
          EvalVal (.app (deserializeExpr γ₀) (.app fHatRS1.eraseRS1 (.var 0)))
            [(0, L_ser)] (F t)) ∧
      ComputesFun
        (.lam 0 (.app (deserializeExpr γ₀)
          (.app fHatRS1.eraseRS1 (.app (serializeExpr γ₁) (.var 0)))))
        γ₁ γ₀ F := by
  obtain ⟨x₁, body, rfl, hbody⟩ := hf.arrow_eq_lam
  have hγ₁ : γ₁.isInhabited = true := hf.inhabited.1
  have hγ₀ : γ₀.isInhabited = true := hf.inhabited.2
  obtain ⟨q_DP, hq_DP⟩ := hdp
  obtain ⟨U_all, K, hK, hsim⟩ := evalDP_to_dpCekRun hf
  let tbl := mkDpTables x₁ body
  let q_clock : Polynomial ℕ :=
    Polynomial.C (tbl.vars.length + maxTyBits U_all + 10) +
      Polynomial.C 3 * Polynomial.X + Polynomial.C (3 * K) * q_DP
  let fHatRS1 : Expr := eDpCekRS1 tbl q_clock
  have hty_rs : HasTypeRS1 [] fHatRS1 (.arrow (RTy.ofNorm tyVtg) (RTy.ofNorm tyVtg)) :=
    hasTypeRS1_eDpCekRS1 tbl q_clock []
  have hseq : fHatRS1.eraseRS1.allFoldsSequential = true := seq_eDpCekRS1 tbl q_clock
  let FHat : ValTree → ValTree := evalFunOfRS1 fHatRS1 tyVtg tyVtg hty_rs
  have hcomp_rs : ComputesFun fHatRS1 tyVtg tyVtg FHat := evalFunOfRS1_computesFun hty_rs
  obtain ⟨hty_s1, hcomp_s1, htd⟩ := rs1_seq_td_poly_of_typed hty_rs hseq
  have hFHat_rep : ∀ (v : Vtg), v.ty = γ₁ → ∀ (L : ValTree), VtgRepresents L v →
      IsCompressedRepOf (FHat L) (F v.unfold) γ₀ := by
    intro v hv L hrep
    subst hv
    obtain ⟨H_init, rfl, hpos, _, hunf_init, hty_init, hall_init⟩ := hrep.heap_spec
    obtain ⟨r_DP, H_DP', c_DP, hdp_app, _, hunf_DP⟩ :=
      hcomp H_init x₁ (H_init.len - 1) hty_init
    have hc_DP : c_DP ≤ q_DP.eval (H_init.size (H_init.len - 1)) :=
      hq_DP H_init x₁ (H_init.len - 1) hty_init r_DP H_DP' c_DP hdp_app
    cases hdp_app with
    | app hvar hbody_dp =>
      cases hvar with
      | var hlu _ =>
        simp only [Env.lookup_cons, ↓reduceIte, Option.some.injEq] at hlu
        subst hlu
        have hbody_dp' := by
          have hfv_sub : ∀ y ∈ body.fv, y = x₁ := by
            intro y hy
            obtain ⟨_, hl⟩ := hasTypeS1_fv_mem hbody y hy
            simp only [Ctx.lookup_extend, Ctx.lookup_nil] at hl
            split_ifs at hl with hyx
            exact hyx
          exact EvalDP.env_congr_mutual.1 (θ₂ := [(x₁, H_init.len - 1)]) hbody_dp fun y hy ↦ by
            have hyx := hfv_sub y hy; subst hyx; simp [Env.extend_eq_cons]
        obtain ⟨n, H_fin, r_fin, _, hrun, hinv, hrf_lt, hunf_fin, hty_fin, hn_le⟩ :=
          hsim hpos hty_init hall_init hbody_dp'
        let m := (encVtgNodes H_init.nodes).cSize
        have hm_ge : 2 * H_init.len ≤ m := by
          have h := cSize_encVtgNodes_ge_two_mul H_init.nodes
          change 2 * H_init.len + 1 ≤ m at h; omega
        have hsz_le_len : H_init.size (H_init.len - 1) ≤ H_init.len := by
          change (H_init.cVerts (H_init.len - 1)).card ≤ H_init.len
          have hsub : H_init.cVerts (H_init.len - 1) ⊆ Finset.range H_init.len := by
            intro u hu
            exact Finset.mem_range.mpr
              (H_init.reach_lt_len (by omega) (Finset.mem_filter.mp hu).1)
          simpa using Finset.card_le_card hsub
        have hq_le : q_DP.eval (H_init.size (H_init.len - 1)) ≤ q_DP.eval m :=
          Polynomial.eval_mono_nat q_DP (by omega)
        have hn_q : n ≤ K * q_DP.eval m :=
          le_trans hn_le (Nat.mul_le_mul_left K (le_trans (by omega) hq_le))
        have hq_eval : q_clock.eval m =
            (mkDpTables x₁ body).vars.length + maxTyBits U_all + 10 +
              3 * m + 3 * (K * q_DP.eval m) := by
          simp [q_clock, tbl, mul_assoc]
        have hev_hat : EvalVal (.app fHatRS1 (.var 0)) [(0, encVtgNodes H_init.nodes)]
            (encVtgNodes (compressNodes H_fin.nodes r_fin)) :=
          evalVal_eDpCekRS1 hrun hinv hrf_lt
            (by rw [hq_eval]; omega) (by rw [hq_eval]; omega)
            (by rw [hq_eval]; omega) (by rw [hq_eval]; omega)
            (EvalVal.var (by simp))
        have hFHat_eq : FHat (encVtgNodes H_init.nodes) =
            encVtgNodes (compressNodes H_fin.nodes r_fin) :=
          evalFunOfRS1_eq_of_evalVal hty_rs (hasType_encVtgNodes H_init.nodes) hev_hat
        rw [hFHat_eq]
        have hrep_c := vtgCompressedRep_of_compressNodes ⟨H_fin, r_fin, γ₀, hty_fin⟩
        have hrep_is := isCompressedRepOf_iff_vtgCompressedRep.mpr hrep_c
        change IsCompressedRepOf (encVtgNodes (compressNodes H_fin.nodes r_fin))
          (H_fin.unfold r_fin) γ₀ at hrep_is
        rwa [hunf_fin, hunf_DP, hunf_init] at hrep_is
  have hwk : ∀ {e' : Expr} {τ' : S1Ty}, HasTypeS1 [] e' τ' → ∀ Γ', HasTypeS1 Γ' e' τ' :=
    fun h Γ' ↦ h.ctx_congr fun x hx ↦ by
      obtain ⟨_, hlu⟩ := hasTypeS1_fv_mem h x hx; simp at hlu
  obtain ⟨hty_des, _, ⟨F_des, hcomp_des, hF_des⟩, _⟩ := lemma_deser hγ₀
  have hdes_eval_var0 : ∀ (v : Vtg), v.ty = γ₀ → ∀ (L : ValTree), VtgRepresents L v →
      EvalVal (.app (deserializeExpr γ₀) (.var 0)) [(0, L)] v.unfold := by
    intro v hv L hrep
    obtain ⟨H_L, rfl, hpos_L, _, _, _, _⟩ := hrep.heap_spec
    let vL := Vtg.ofValTree (encVtgNodes H_L.nodes) tyVtg (hasType_encVtgNodes H_L.nodes)
    have hunf_vL : vL.heap.unfold vL.root = encVtgNodes H_L.nodes :=
      (Heap.allocTree_spec Heap.empty _).1
    obtain ⟨r_o, H_o, c_o, hdp_o, _, hunf_o⟩ := hcomp_des vL.heap 0 vL.root vL.well_typed
    have hty_app : HasTypeS1 [(0, tyVtg)] (.app (deserializeExpr γ₀) (.var 0)) (.ground γ₀) :=
      .app (hwk hty_des _) (.var (by simp) isInhabited_tyVtg)
    have hwt0 : Env.WellTyped vL.heap [(0, tyVtg)] [(0, vL.root)] := by
      intro y τ hlu
      simp only [Ctx.lookup_nil, Ctx.lookup_cons] at hlu
      split_ifs at hlu with hy
      subst hy; injection hlu with hτ; subst hτ
      exact ⟨vL.root, by simp, vL.well_typed⟩
    have hev_o := hdp_o.toEvalVal_S1 hty_app hwt0
    have heq_o : H_o.unfold r_o = v.unfold := by
      rw [hunf_o, hunf_vL, hF_des v hv (encVtgNodes H_L.nodes) hrep]
    simpa [hunf_vL, heq_o] using hev_o
  have hfactor_eval : ∀ (t : ValTree), t.HasType γ₁ →
      ∀ {L_ser : ValTree}, EvalVal (.app (serializeExpr γ₁) (.var 0)) [(0, t)] L_ser →
        EvalVal (.app (deserializeExpr γ₀) (.app fHatRS1.eraseRS1 (.var 0)))
          [(0, L_ser)] (F t) := by
    intro t ht L_ser hser_ev
    obtain ⟨_, hser_spec, _⟩ := serializeExpr_spec_mutual.1 γ₁ hγ₁
    obtain ⟨L', hser_ev', hrep_ser⟩ := hser_spec t ht
    have hL_eq : L_ser = L' := EvalVal.det hser_ev hser_ev'
    subst hL_eq
    let v₁ := Vtg.ofValTree t γ₁ ht
    have hunf_v₁ : v₁.unfold = t := (Heap.allocTree_spec Heap.empty t).1
    have hrep_v₁ : VtgCompressedRep L_ser v₁ :=
      isCompressedRepOf_iff_vtgCompressedRep.mp (by rwa [hunf_v₁])
    obtain ⟨H_s, rfl, hpos_s, hunf_s, hty_s, _, hall_s, _, _⟩ := hrep_v₁.heap_spec
    let v_s : Vtg := ⟨H_s, H_s.len - 1, γ₁, hty_s⟩
    have hrep_vs : VtgRepresents (encVtgNodes H_s.nodes) v_s :=
      vtgRepresents_self_of_all_reach H_s γ₁ hpos_s hty_s hall_s
    have hFHat_vs : IsCompressedRepOf (FHat (encVtgNodes H_s.nodes)) (F t) γ₀ := by
      have h1 := hFHat_rep v_s rfl (encVtgNodes H_s.nodes) hrep_vs
      rwa [show v_s.unfold = t by rw [← hunf_v₁]; exact hunf_s] at h1
    obtain ⟨w, _, hw_ev⟩ := exists_evalVal_of_hasTypeRS1 hty_rs (hasType_encVtgNodes H_s.nodes)
    have hw_eq : FHat (encVtgNodes H_s.nodes) = w :=
      evalFunOfRS1_eq_of_evalVal hty_rs (hasType_encVtgNodes H_s.nodes) hw_ev
    have hhat_ev : EvalVal (.app fHatRS1.eraseRS1 (.var 0)) [(0, encVtgNodes H_s.nodes)]
        (FHat (encVtgNodes H_s.nodes)) := by
      rw [hw_eq]; exact hw_ev.eraseRS1
    obtain ⟨H_o, hFHat_eq, hpos_o, hunf_o, hty_o, _, hall_o⟩ := hFHat_vs
    let v_o : Vtg := ⟨H_o, H_o.len - 1, γ₀, hty_o⟩
    have hrep_vo : VtgRepresents (FHat (encVtgNodes H_s.nodes)) v_o := by
      rw [hFHat_eq]
      exact vtgRepresents_self_of_all_reach H_o γ₀ hpos_o hty_o hall_o
    have hdes0 := hdes_eval_var0 v_o rfl (FHat (encVtgNodes H_s.nodes)) hrep_vo
    rw [show v_o.unfold = F t from hunf_o] at hdes0
    exact evalVal_app_closed_of_var0 hty_des hhat_ev hdes0
  have hcomp_full : ComputesFun
      (.lam 0 (.app (deserializeExpr γ₀)
        (.app fHatRS1.eraseRS1 (.app (serializeExpr γ₁) (.var 0)))))
      γ₁ γ₀ F := by
    have hty_ser := (serializeExpr_spec_mutual.1 γ₁ hγ₁).1
    have hty_comp : HasTypeS1 []
        (.lam 0 (.app (deserializeExpr γ₀)
          (.app fHatRS1.eraseRS1 (.app (serializeExpr γ₁) (.var 0)))))
        (.arrow γ₁ γ₀) :=
      .lam hγ₁ (.app (hwk hty_des _) (.app (hwk hty_s1 _) (.app (hwk hty_ser _)
        (.var (by simp) hγ₁))))
    refine computesFun_of_evalVal_S1 hty_comp fun t ht ↦ ?_
    obtain ⟨_, hser_spec, _⟩ := serializeExpr_spec_mutual.1 γ₁ hγ₁
    obtain ⟨L_ser, hser_ev, hrep_ser⟩ := hser_spec t ht
    let v₁ := Vtg.ofValTree t γ₁ ht
    have hunf_v₁ : v₁.unfold = t := (Heap.allocTree_spec Heap.empty t).1
    have hrep_v₁ : VtgCompressedRep L_ser v₁ :=
      isCompressedRepOf_iff_vtgCompressedRep.mp (by rwa [hunf_v₁])
    obtain ⟨H_s, rfl, hpos_s, hunf_s, hty_s, _, hall_s, _, _⟩ := hrep_v₁.heap_spec
    let v_s : Vtg := ⟨H_s, H_s.len - 1, γ₁, hty_s⟩
    have hrep_vs : VtgRepresents (encVtgNodes H_s.nodes) v_s :=
      vtgRepresents_self_of_all_reach H_s γ₁ hpos_s hty_s hall_s
    have hFHat_vs : IsCompressedRepOf (FHat (encVtgNodes H_s.nodes)) (F t) γ₀ := by
      have h1 := hFHat_rep v_s rfl (encVtgNodes H_s.nodes) hrep_vs
      rwa [show v_s.unfold = t by rw [← hunf_v₁]; exact hunf_s] at h1
    obtain ⟨w, _, hw_ev⟩ := exists_evalVal_of_hasTypeRS1 hty_rs (hasType_encVtgNodes H_s.nodes)
    have hw_eq : FHat (encVtgNodes H_s.nodes) = w :=
      evalFunOfRS1_eq_of_evalVal hty_rs (hasType_encVtgNodes H_s.nodes) hw_ev
    have hhat_ev : EvalVal (.app fHatRS1.eraseRS1 (.var 0)) [(0, encVtgNodes H_s.nodes)]
        (FHat (encVtgNodes H_s.nodes)) := by
      rw [hw_eq]; exact hw_ev.eraseRS1
    obtain ⟨H_o, hFHat_eq, hpos_o, hunf_o, hty_o, _, hall_o⟩ := hFHat_vs
    let v_o : Vtg := ⟨H_o, H_o.len - 1, γ₀, hty_o⟩
    have hrep_vo : VtgRepresents (FHat (encVtgNodes H_s.nodes)) v_o := by
      rw [hFHat_eq]
      exact vtgRepresents_self_of_all_reach H_o γ₀ hpos_o hty_o hall_o
    have hdes0 := hdes_eval_var0 v_o rfl (FHat (encVtgNodes H_s.nodes)) hrep_vo
    rw [show v_o.unfold = F t from hunf_o] at hdes0
    exact evalVal_app_closed_of_var0 hty_des
      (evalVal_app_closed_of_var0 hty_s1 hser_ev hhat_ev) hdes0
  exact ⟨fHatRS1, FHat, hty_rs, hseq, hty_s1, htd, hcomp_rs, hcomp_s1,
    hFHat_rep, hfactor_eval, hcomp_full⟩

end Papers.arxiv_2205_10348
