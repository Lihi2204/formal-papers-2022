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

public import Papers.arxiv_2205_10348.VtgCompressPure

/-!
# Sequential `RS₁⁻` Two-Pass VTG Compression Algorithm

This module implements the two-pass DAG reachability and bottom-up hash-consing compression
algorithm of `VtgCompressPure.lean` as closed sequential `RS₁⁻` safe-tier functions:
`eVtgReachS`, `eVtgHashConsS`, and `eVtgCompressS`.

## Main definitions
- `eVtgReachStep`, `eVtgReachS`: clocked downward reachability sweep over reverse-ordered `tyVtg`.
- `eRemapVertexBody`, `eVtgHashConsStep`, `eVtgHashConsS`: clocked bottom-up hash-consing sweep.
- `eVtgCompressS`: complete clocked safe `tyVtg` compression function.

## Main results
- `seq_eVtgReachS`, `hasTypeRS1_eVtgReachS`, `evalVal_eVtgReachS`.
- `seq_eVtgHashConsS`, `hasTypeRS1_eVtgHashConsS`, `evalVal_eVtgHashConsS`.
- `seq_eVtgCompressS`, `hasTypeRS1_eVtgCompressS`, `evalVal_eVtgCompressS`.
-/

public section

namespace Papers.arxiv_2205_10348

/-! ### Pass 1: Sequential `RS₁⁻` Downward Reachability (`eVtgReachS`) -/

/-- Step function for downward reachability over reverse-ordered `tyVtg`.
State `S = tyNat × (tyVtg × tyList tyNat)` represents `(idx, (rem, reach))`. -/
@[expose] def eVtgReachStep : Expr :=
  let bE := Expr.proj true (.proj true (.var 0))
  let stE := Expr.proj false (.var 0)
  let idxE := Expr.proj true stE
  let remE := Expr.proj true (.proj false stE)
  let rE := Expr.proj false (.proj false stE)
  .lam 0 (.case (.destrS (polyList tyVertex) remE)
    1 stE
    2 (.case (.app eMemNatS (.pair bE (.pair idxE rE)))
      3 (.pair (.app ePredS idxE) (.pair (.proj false (.var 2))
          (.case (.destrS (.const tyVertexBody) (.proj true (.var 2)))
            10 rE
            11 (.case (.var 11)
              12 (eConsS tyNat (.proj false (.var 12)) rE)
              13 (.case (.var 13)
                14 (eConsS tyNat (.proj false (.var 14)) rE)
                15 (.case (.var 15)
                  16 (eConsS tyNat (.proj true (.proj false (.var 16)))
                    (eConsS tyNat (.proj false (.proj false (.var 16))) rE))
                  17 (eConsS tyNat (.proj false (.var 17)) rE)))))))
      4 (.pair (.app ePredS idxE) (.pair (.proj false (.var 2)) rE))))

/-- Clocked safe downward reachability sweep
`eVtgReachS : tyNat × safe(tyVtg × tyNat) → safe(tyList tyNat)`. -/
@[expose] def eVtgReachS : Expr :=
  .lam 0 (.proj false (.proj false
    (.app (eIterCtxS (.prod tyNat (.prod tyVtg (tyList tyNat))) eVtgReachStep)
      (.pair (.pair (.proj true (.var 0)) eUnitS)
        (.pair (.app ePredS (.app (eLenS tyVertex)
            (.pair (.proj true (.var 0)) (.proj true (.proj false (.var 0))))))
          (.pair (.proj true (.proj false (.var 0)))
            (eConsS tyNat (.proj false (.proj false (.var 0))) (eNilS tyNat))))))))

/-- `eVtgReachS` has sequential folds after erasure. -/
theorem seq_eVtgReachS : eVtgReachS.eraseRS1.allFoldsSequential = true := by
  simp [eVtgReachS, eVtgReachStep, seq_eMemNatS, seq_ePredS, seq_eLenS]

/-- Typing of `eVtgReachS`. -/
theorem hasTypeRS1_eVtgReachS (Γ : Ctx RTy) :
    HasTypeRS1 Γ eVtgReachS
      (.arrow (.prod (.normMu polyNat) (safeTy (.prod tyVtg tyNat))) (safeTy (tyList tyNat))) := by
  have hLN := isInhabited_tyList isInhabited_tyNat
  let S := NormTy.prod tyNat (.prod tyVtg (tyList tyNat))
  have hS : S.isInhabited = true := by simp [S, NormTy.isInhabited, hLN]
  have hstep : ∀ Γ', HasTypeRS1 Γ' eVtgReachStep
      (.arrow (.prod (.prod (.normMu polyNat) (safeTy .unit)) (safeTy S)) (safeTy S)) := by
    intro Γ'
    have hDom : (RTy.prod (.prod (.normMu polyNat) (safeTy .unit)) (safeTy S)).isInhabited =
        true := by
      simp [hS,
        show (RTy.normMu polyNat).isInhabited = true from isInhabited_tyNat]
    refine .lam hDom ?_
    let Γ₀ := Γ'.extend 0 (.prod (.prod (.normMu polyNat) (safeTy .unit)) (safeTy S))
    change HasTypeRS1 Γ₀ _ _
    have hs : ∀ Γ'', Γ''.lookup 0 =
          some (.prod (.prod (.normMu polyNat) (safeTy .unit)) (safeTy S)) →
        HasTypeRS1 Γ'' (.proj false (.var 0))
          (.ground (.prod (safeTy tyNat) (.prod (safeTy tyVtg) (safeTy (tyList tyNat))))) :=
      fun _ h0 ↦ .proj (b := false) (.var h0 hDom)
    have hb0 : ∀ Γ'', Γ''.lookup 0 =
          some (.prod (.prod (.normMu polyNat) (safeTy .unit)) (safeTy S)) →
        HasTypeRS1 Γ'' (.proj true (.proj true (.var 0))) (.ground (.normMu polyNat)) :=
      fun _ h0 ↦ .proj (b := true) (.proj (b := true) (.var h0 hDom))
    have hidx : ∀ Γ'', Γ''.lookup 0 =
          some (.prod (.prod (.normMu polyNat) (safeTy .unit)) (safeTy S)) →
        HasTypeRS1 Γ'' (.proj true (.proj false (.var 0))) (.ground (safeTy tyNat)) :=
      fun _ h0 ↦ .proj (b := true) (hs _ h0)
    have hr : ∀ Γ'', Γ''.lookup 0 =
          some (.prod (.prod (.normMu polyNat) (safeTy .unit)) (safeTy S)) →
        HasTypeRS1 Γ'' (.proj false (.proj false (.proj false (.var 0))))
          (.ground (safeTy (tyList tyNat))) :=
      fun _ h0 ↦ .proj (b := false) (.proj (b := false) (hs _ h0))
    have hd : HasTypeRS1 Γ₀ (.destrS (polyList tyVertex)
          (.proj true (.proj false (.proj false (.var 0)))))
        (.ground (.sum (safeTy .unit) (.prod (safeTy tyVertex) (safeTy tyVtg)))) :=
      HasTypeRSExt.destrS (I := primNone) (P := polyList tyVertex)
        (.proj (b := true) (.proj (b := false) (hs Γ₀ (by simp [Γ₀]))))
    refine .case (Or.inr (by simp)) hd (hs _ (by simp [Γ₀])) ?_
    let Γ₂ := Γ₀.extend 2 (.prod (safeTy tyVertex) (safeTy tyVtg))
    change HasTypeRS1 Γ₂ _ _
    have hv2 : ∀ Γ'', Γ''.lookup 2 = some (.prod (safeTy tyVertex) (safeTy tyVtg)) →
        HasTypeRS1 Γ'' (.var 2) (.ground (.prod (safeTy tyVertex) (safeTy tyVtg))) :=
      fun _ h2 ↦ .var h2 (by simp)
    refine .case (Or.inr (by simp))
      (.app (hasTypeRS1_eMemNatS Γ₂)
        (.pair (hb0 Γ₂ (by simp [Γ₂, Γ₀]))
          (.pair (hidx Γ₂ (by simp [Γ₂, Γ₀])) (hr Γ₂ (by simp [Γ₂, Γ₀]))))) ?_ ?_
    · let Γ₃ := Γ₂.extend 3 (safeTy .unit)
      change HasTypeRS1 Γ₃ _ _
      refine .pair (.app (hasTypeRS1_ePredS Γ₃) (hidx Γ₃ (by simp [Γ₃, Γ₂, Γ₀])))
        (.pair (.proj (b := false) (hv2 Γ₃ (by simp [Γ₃, Γ₂]))) ?_)
      have hdv : HasTypeRS1 Γ₃ (.destrS (.const tyVertexBody) (.proj true (.var 2)))
          (.ground (.sum (safeTy .unit) (safeTy tyVertT1))) :=
        HasTypeRSExt.destrS (I := primNone) (P := .const tyVertexBody)
          (.proj (b := true) (hv2 Γ₃ (by simp [Γ₃, Γ₂])))
      refine .case (Or.inr (by simp)) hdv (hr _ (by simp [Γ₃, Γ₂, Γ₀])) ?_
      refine .case (Or.inr (by simp))
        (.var (γ := .sum (safeTy (.prod tyString tyNat)) (safeTy tyVertT2))
          (by simp [tyVertT1_eq, safeTy_sum]) (by simp)) ?_ ?_
      · have h12 : ∀ {Γ'' : Ctx RTy},
            Γ''.lookup 0 = some (.prod (.prod (.normMu polyNat) (safeTy .unit)) (safeTy S)) →
            Γ''.lookup 12 = some (safeTy (.prod tyString tyNat)) →
            HasTypeRS1 Γ'' (eConsS tyNat (.proj false (.var 12))
              (.proj false (.proj false (.proj false (.var 0)))))
              (.ground (safeTy (tyList tyNat))) := fun {Γ''} h0 h12 ↦
          hasTypeRS1_eConsS isInhabited_tyNat
            (.proj (b := false) (.var (γ := .prod (safeTy tyString) (safeTy tyNat))
              (by simpa [safeTy_prod] using h12) (by simp))) (hr Γ'' h0)
        exact h12 (by simp [Γ₃, Γ₂, Γ₀]) (by simp)
      · refine .case (Or.inr (by simp))
          (.var (γ := .sum (safeTy (.prod tyString tyNat)) (safeTy tyVertT3))
            (by simp [tyVertT2_eq, safeTy_sum]) (by simp)) ?_ ?_
        · have h14 : ∀ {Γ'' : Ctx RTy},
              Γ''.lookup 0 = some (.prod (.prod (.normMu polyNat) (safeTy .unit)) (safeTy S)) →
              Γ''.lookup 14 = some (safeTy (.prod tyString tyNat)) →
              HasTypeRS1 Γ'' (eConsS tyNat (.proj false (.var 14))
                (.proj false (.proj false (.proj false (.var 0)))))
                (.ground (safeTy (tyList tyNat))) := fun {Γ''} h0 h14 ↦
            hasTypeRS1_eConsS isInhabited_tyNat
              (.proj (b := false) (.var (γ := .prod (safeTy tyString) (safeTy tyNat))
                (by simpa [safeTy_prod] using h14) (by simp))) (hr Γ'' h0)
          exact h14 (by simp [Γ₃, Γ₂, Γ₀]) (by simp)
        · refine .case (Or.inr (by simp))
            (.var (γ := .sum (safeTy (.prod tyString (.prod tyNat tyNat)))
                (safeTy (.prod tyString tyNat)))
              (by simp [tyVertT3_eq, safeTy_sum]) (by simp)) ?_ ?_
          · have h16 : ∀ {Γ'' : Ctx RTy},
                Γ''.lookup 0 = some (.prod (.prod (.normMu polyNat) (safeTy .unit)) (safeTy S)) →
                Γ''.lookup 16 = some (safeTy (.prod tyString (.prod tyNat tyNat))) →
                HasTypeRS1 Γ'' (eConsS tyNat (.proj true (.proj false (.var 16)))
                  (eConsS tyNat (.proj false (.proj false (.var 16)))
                    (.proj false (.proj false (.proj false (.var 0))))))
                  (.ground (safeTy (tyList tyNat))) := fun {Γ''} h0 h16 ↦ by
              have hv16 : HasTypeRS1 Γ'' (.var 16)
                  (.ground (.prod (safeTy tyString) (.prod (safeTy tyNat) (safeTy tyNat)))) :=
                .var (by simpa [safeTy_prod] using h16) (by simp)
              exact hasTypeRS1_eConsS isInhabited_tyNat
                (.proj (b := true) (.proj (b := false) hv16))
                (hasTypeRS1_eConsS isInhabited_tyNat
                  (.proj (b := false) (.proj (b := false) hv16)) (hr Γ'' h0))
            exact h16 (by simp [Γ₃, Γ₂, Γ₀]) (by simp)
          · have h17 : ∀ {Γ'' : Ctx RTy},
                Γ''.lookup 0 = some (.prod (.prod (.normMu polyNat) (safeTy .unit)) (safeTy S)) →
                Γ''.lookup 17 = some (safeTy (.prod tyString tyNat)) →
                HasTypeRS1 Γ'' (eConsS tyNat (.proj false (.var 17))
                  (.proj false (.proj false (.proj false (.var 0)))))
                  (.ground (safeTy (tyList tyNat))) := fun {Γ''} h0 h17 ↦
              hasTypeRS1_eConsS isInhabited_tyNat
                (.proj (b := false) (.var (γ := .prod (safeTy tyString) (safeTy tyNat))
                  (by simpa [safeTy_prod] using h17) (by simp))) (hr Γ'' h0)
            exact h17 (by simp [Γ₃, Γ₂, Γ₀]) (by simp)
    · let Γ₄ := Γ₂.extend 4 (safeTy .unit)
      change HasTypeRS1 Γ₄ _ _
      exact .pair (.app (hasTypeRS1_ePredS Γ₄) (hidx Γ₄ (by simp [Γ₄, Γ₂, Γ₀])))
        (.pair (.proj (b := false) (hv2 Γ₄ (by simp [Γ₄, Γ₂]))) (hr Γ₄ (by simp [Γ₄, Γ₂, Γ₀])))
  have hDom : (RTy.prod (.normMu polyNat) (safeTy (.prod tyVtg tyNat))).isInhabited = true := by
    simp [show (RTy.normMu polyNat).isInhabited = true from isInhabited_tyNat]
  refine .lam hDom ?_
  let Γ₀ := Γ.extend 0 (.prod (.normMu polyNat) (safeTy (.prod tyVtg tyNat)))
  change HasTypeRS1 Γ₀ _ _
  have hp : HasTypeRS1 Γ₀ (.proj false (.var 0))
      (.ground (.prod (safeTy tyVtg) (safeTy tyNat))) :=
    .proj (b := false) (.var (by simp [Γ₀, safeTy_prod]) hDom)
  have hit : HasTypeRS1 Γ₀
      (.app (eIterCtxS S eVtgReachStep)
        (.pair (.pair (.proj true (.var 0)) eUnitS)
          (.pair (.app ePredS (.app (eLenS tyVertex)
              (.pair (.proj true (.var 0)) (.proj true (.proj false (.var 0))))))
            (.pair (.proj true (.proj false (.var 0)))
              (eConsS tyNat (.proj false (.proj false (.var 0))) (eNilS tyNat))))))
      (.ground (safeTy S)) :=
    .app (hasTypeRS1_eIterCtxS (by simp [NormTy.isInhabited]) hS hstep Γ₀)
      (.pair (.pair (.proj (b := true) (.var (by simp [Γ₀]) hDom)) (hasTypeRS1_eUnitS Γ₀))
        (.pair (.app (hasTypeRS1_ePredS Γ₀) (.app (hasTypeRS1_eLenS isInhabited_tyVertex Γ₀)
            (.pair (.proj (b := true) (.var (by simp [Γ₀]) hDom)) (.proj (b := true) hp))))
          (.pair (.proj (b := true) hp)
            (hasTypeRS1_eConsS isInhabited_tyNat (.proj (b := false) hp)
              (hasTypeRS1_eNilS isInhabited_tyNat Γ₀)))))
  have hp1 : HasTypeRS1 Γ₀ (.proj false (.app (eIterCtxS S eVtgReachStep) _))
      (.ground (safeTy (.prod tyVtg (tyList tyNat)))) :=
    .proj (b := false) (γ₁ := safeTy tyNat) (γ₂ := safeTy (.prod tyVtg (tyList tyNat))) hit
  exact .proj (b := false) (γ₁ := safeTy tyVtg) (γ₂ := safeTy (tyList tyNat)) hp1

/-- Helper: `reachStepFun` never increases its index component. -/
private theorem reachStepFun_idx_le (t : ℕ) (st : ℕ × (List VNode × List ℕ)) :
    (reachStepFun^[t] st).1 ≤ st.1 := by
  induction t generalizing st with
  | zero => exact le_refl _
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    have hstep : (reachStepFun st).1 ≤ st.1 := by
      rcases st with ⟨idx, ⟨xs, r⟩⟩
      cases xs with
      | nil => simp [reachStepFun_nil]
      | cons nd rest => simp only [reachStepFun_cons]; omega
    exact le_trans (ih _) hstep

/-- Helper: `reach` list length stays `≤ 2 * nodes.length + 1` at every iteration `t`. -/
private theorem reachStepFun_iter_len_bound (t : ℕ) (nodes : List VNode) (r : ℕ) :
    (reachStepFun^[t] (nodes.length - 1, (nodes.reverse, [r]))).2.2.length ≤
      2 * nodes.length + 1 := by
  by_cases ht : t ≤ nodes.length
  · have h := reachStepFun_iter_len_le t (nodes.length - 1, (nodes.reverse, [r]))
    simp only [List.length_singleton] at h; omega
  · have heq := reachStepFun_iter_eq t (nodes.length - 1) nodes.reverse [r] (by simp; omega)
    simp only [List.length_reverse] at heq
    rw [heq]; exact reachNodesList_length_le nodes r

/-- Exact `EvalVal` semantics of `eVtgReachS`. -/
theorem evalVal_eVtgReachS {e : Expr} {ρ : ValEnv} {b r : ℕ} {nodes : List VNode}
    (hbd : 2 * nodes.length + 1 ≤ b)
    (he : EvalVal e ρ (.pair tyNat (.prod tyVtg tyNat) (ValTree.ofNat b)
      (.pair tyVtg tyNat (encVtgNodes nodes) (ValTree.ofNat r)))) :
    EvalVal (.app eVtgReachS e) ρ
      (ValTree.ofList tyNat ((reachNodesList nodes r).map ValTree.ofNat)) := by
  let S := NormTy.prod tyNat (.prod tyVtg (tyList tyNat))
  let F : ℕ → ValTree := fun t ↦
    let st := reachStepFun^[t] (nodes.length - 1, (nodes.reverse, [r]))
    .pair tyNat (.prod tyVtg (tyList tyNat)) (ValTree.ofNat st.1)
      (.pair tyVtg (tyList tyNat) (ValTree.ofList tyVertex (st.2.1.map encVNode))
        (ValTree.ofList tyNat (st.2.2.map ValTree.ofNat)))
  have hty_v : ∀ l : List VNode, (ValTree.ofList tyVertex (l.map encVNode)).HasType tyVtg :=
    fun l ↦ hasType_ofList fun u hu ↦ by
      obtain ⟨nd, _, rfl⟩ := List.mem_map.mp hu; exact hasType_encVNode nd
  have hty_n : ∀ l : List ℕ,
      (ValTree.ofList tyNat (l.map ValTree.ofNat)).HasType (tyList tyNat) :=
    fun l ↦ hasType_ofList fun u hu ↦ by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hu; exact ValTree.hasType_ofNat a
  refine .app he ?_
  let arg0 := ValTree.pair tyNat (.prod tyVtg tyNat) (ValTree.ofNat b)
    (.pair tyVtg tyNat (encVtgNodes nodes) (ValTree.ofNat r))
  let ρ0 := ρ.extend 0 arg0
  change EvalVal _ ρ0 _
  have hiter : EvalVal
      (.app (eIterCtxS S eVtgReachStep)
        (.pair (.pair (.proj true (.var 0)) eUnitS)
          (.pair (.app ePredS (.app (eLenS tyVertex)
              (.pair (.proj true (.var 0)) (.proj true (.proj false (.var 0))))))
            (.pair (.proj true (.proj false (.var 0)))
              (eConsS tyNat (.proj false (.proj false (.var 0))) (eNilS tyNat))))))
      ρ0 (F b) := by
    refine evalVal_eIterCtxS (C := .unit) (S := S) (b := b) (cV := .unit) (F := F)
      .unit (fun _ _ ↦ .pair (ValTree.hasType_ofNat _) (.pair (hty_v _) (hty_n _))) ?_ ?_
    · intro t _ e' ρ' he'
      refine .app he' ?_
      rcases hs : reachStepFun^[t] (nodes.length - 1, (nodes.reverse, [r])) with ⟨idx, ⟨rem, rl⟩⟩
      have hidx_le : idx ≤ b := by
        have h := reachStepFun_idx_le t (nodes.length - 1, (nodes.reverse, [r]))
        rw [hs] at h; simp only at h; omega
      have hrl_le : rl.length ≤ b := by
        have h := reachStepFun_iter_len_bound t nodes r
        rw [hs] at h; simp only at h; omega
      have hFt : F t = .pair tyNat (.prod tyVtg (tyList tyNat)) (ValTree.ofNat idx)
          (.pair tyVtg (tyList tyNat) (ValTree.ofList tyVertex (rem.map encVNode))
            (ValTree.ofList tyNat (rl.map ValTree.ofNat))) := by simp [F, hs]
      have hFt1 : F (t + 1) =
          let st := reachStepFun (idx, (rem, rl))
          .pair tyNat (.prod tyVtg (tyList tyNat)) (ValTree.ofNat st.1)
            (.pair tyVtg (tyList tyNat) (ValTree.ofList tyVertex (st.2.1.map encVNode))
              (ValTree.ofList tyNat (st.2.2.map ValTree.ofNat))) := by
        simp [F, Function.iterate_succ_apply', hs]
      rw [hFt] at *; rw [hFt1]
      let v0 := ValTree.pair (.prod tyNat .unit) S
        (.pair tyNat .unit (ValTree.ofNat b) .unit)
        (.pair tyNat (.prod tyVtg (tyList tyNat)) (ValTree.ofNat idx)
          (.pair tyVtg (tyList tyNat) (ValTree.ofList tyVertex (rem.map encVNode))
            (ValTree.ofList tyNat (rl.map ValTree.ofNat))))
      cases rem with
      | nil =>
        refine evalVal_case_true (.destrS (evalVal_proj_true (evalVal_proj_false
          (evalVal_proj_false (EvalVal.var (x := 0) (v := v0) (by simp [v0]))))))
          (evalVal_proj_false (EvalVal.var (x := 0) (v := v0) (by simp [v0])))
      | cons nd rem' =>
        refine evalVal_case_false (.destrS (evalVal_proj_true (evalVal_proj_false
          (evalVal_proj_false (EvalVal.var (x := 0) (v := v0) (by simp [v0])))))) ?_
        let p2 := ValTree.pair tyVertex tyVtg (encVNode nd)
          (ValTree.ofList tyVertex (rem'.map encVNode))
        let ρs := (ρ'.extend 0 v0).extend 2 p2
        change EvalVal _ ρs _
        have hv0s : EvalVal (.var 0) ρs v0 := EvalVal.var (by simp [ρs, v0])
        have hmem : EvalVal (.app eMemNatS (.pair (.proj true (.proj true (.var 0)))
              (.pair (.proj true (.proj false (.var 0)))
                (.proj false (.proj false (.proj false (.var 0))))))) ρs
            (ValTree.ofBool (decide (idx ∈ rl))) :=
          evalVal_eMemNatS hidx_le hrl_le
            (evalVal_pair' (ValTree.hasType_ofNat b)
              (.pair (ValTree.hasType_ofNat idx) (hty_n rl))
              (evalVal_proj_true (evalVal_proj_true hv0s))
              (evalVal_pair' (ValTree.hasType_ofNat idx) (hty_n rl)
                (evalVal_proj_true (evalVal_proj_false hv0s))
                (evalVal_proj_false (evalVal_proj_false (evalVal_proj_false hv0s)))))
        by_cases hin : idx ∈ rl
        · simp only [reachStepFun_cons, hin, ↓reduceIte]
          refine evalVal_case_true (by simpa [hin, ValTree.ofBool_eq] using hmem) ?_
          let ρt := ρs.extend 3 .unit
          change EvalVal _ ρt _
          have hv0t : EvalVal (.var 0) ρt v0 := EvalVal.var (by simp [ρt, ρs, v0])
          have hv2t : EvalVal (.var 2) ρt p2 := EvalVal.var (by simp [ρt, ρs, p2])
          have hr_ev : ∀ {ρ'' : ValEnv}, ρ''.lookup 0 = some v0 →
              EvalVal (.proj false (.proj false (.proj false (.var 0)))) ρ''
                (ValTree.ofList tyNat (rl.map ValTree.ofNat)) := fun h0 ↦
            evalVal_proj_false (evalVal_proj_false (evalVal_proj_false (.var h0)))
          have hconsN : ∀ {ρ'' : ValEnv} {ea : Expr} {a : ℕ} {l : List ℕ} {el : Expr},
              EvalVal ea ρ'' (ValTree.ofNat a) →
              EvalVal el ρ'' (ValTree.ofList tyNat (l.map ValTree.ofNat)) →
              EvalVal (eConsS tyNat ea el) ρ''
                (ValTree.ofList tyNat ((a :: l).map ValTree.ofNat)) :=
            fun hea hel ↦ evalVal_eConsS (ValTree.hasType_ofNat _)
              (fun u hu ↦ by
                obtain ⟨x, _, rfl⟩ := List.mem_map.mp hu; exact ValTree.hasType_ofNat x)
              hea hel
          have hch : EvalVal (.case (.destrS (.const tyVertexBody) (.proj true (.var 2)))
                10 (.proj false (.proj false (.proj false (.var 0))))
                11 (.case (.var 11)
                  12 (eConsS tyNat (.proj false (.var 12))
                    (.proj false (.proj false (.proj false (.var 0)))))
                  13 (.case (.var 13)
                    14 (eConsS tyNat (.proj false (.var 14))
                      (.proj false (.proj false (.proj false (.var 0)))))
                    15 (.case (.var 15)
                      16 (eConsS tyNat (.proj true (.proj false (.var 16)))
                        (eConsS tyNat (.proj false (.proj false (.var 16)))
                          (.proj false (.proj false (.proj false (.var 0))))))
                      17 (eConsS tyNat (.proj false (.var 17))
                        (.proj false (.proj false (.proj false (.var 0)))))))))
              ρt (ValTree.ofList tyNat ((nd.children ++ rl).map ValTree.ofNat)) := by
            cases nd with
            | unit =>
              exact evalVal_case_true (.destrS (evalVal_proj_true hv2t))
                (hr_ev (by simp [ρt, ρs, v0]))
            | inj b₁ t₁ t₂ c =>
              cases b₁ with
              | true =>
                refine evalVal_case_false (.destrS (evalVal_proj_true hv2t)) ?_
                refine evalVal_case_true (.var rfl) ?_
                exact hconsN (evalVal_proj_false (.var rfl)) (hr_ev (by simp [ρt, ρs, v0]))
              | false =>
                refine evalVal_case_false (.destrS (evalVal_proj_true hv2t)) ?_
                refine evalVal_case_false (.var rfl) ?_
                refine evalVal_case_true (.var rfl) ?_
                exact hconsN (evalVal_proj_false (.var rfl)) (hr_ev (by simp [ρt, ρs, v0]))
            | pair t₁ t₂ c₁ c₂ =>
              refine evalVal_case_false (.destrS (evalVal_proj_true hv2t)) ?_
              refine evalVal_case_false (.var rfl) ?_
              refine evalVal_case_false (.var rfl) ?_
              refine evalVal_case_true (.var rfl) ?_
              exact hconsN (evalVal_proj_true (evalVal_proj_false (.var rfl)))
                (hconsN (evalVal_proj_false (evalVal_proj_false (.var rfl)))
                  (hr_ev (by simp [ρt, ρs, v0])))
            | constr P c =>
              refine evalVal_case_false (.destrS (evalVal_proj_true hv2t)) ?_
              refine evalVal_case_false (.var rfl) ?_
              refine evalVal_case_false (.var rfl) ?_
              refine evalVal_case_false (.var rfl) ?_
              exact hconsN (evalVal_proj_false (.var rfl)) (hr_ev (by simp [ρt, ρs, v0]))
          exact evalVal_pair' (ValTree.hasType_ofNat (idx - 1))
            (.pair (hty_v rem') (hty_n _))
            (evalVal_ePredS (evalVal_proj_true (evalVal_proj_false hv0t)))
            (evalVal_pair' (hty_v rem') (hty_n _) (evalVal_proj_false hv2t) hch)
        · simp only [reachStepFun_cons, hin, ↓reduceIte]
          refine evalVal_case_false (by simpa [hin, ValTree.ofBool_eq] using hmem) ?_
          let ρf := ρs.extend 4 .unit
          change EvalVal _ ρf _
          have hv0f : EvalVal (.var 0) ρf v0 := EvalVal.var (by simp [ρf, ρs, v0])
          have hv2f : EvalVal (.var 2) ρf p2 := EvalVal.var (by simp [ρf, ρs, p2])
          exact evalVal_pair' (ValTree.hasType_ofNat (idx - 1))
            (.pair (hty_v rem') (hty_n rl))
            (evalVal_ePredS (evalVal_proj_true (evalVal_proj_false hv0f)))
            (evalVal_pair' (hty_v rem') (hty_n rl) (evalVal_proj_false hv2f)
              (evalVal_proj_false (evalVal_proj_false (evalVal_proj_false hv0f))))
    · have hv0 : EvalVal (.var 0) ρ0 arg0 := EvalVal.var (by simp [ρ0, arg0])
      have hlen_ev : EvalVal (.app (eLenS tyVertex)
            (.pair (.proj true (.var 0)) (.proj true (.proj false (.var 0)))))
          ρ0 (ValTree.ofNat nodes.length) := by
        have h1 := evalVal_eLenS (α := tyVertex) (vs := nodes.reverse.map encVNode)
          (fun u hu ↦ by obtain ⟨nd, _, rfl⟩ := List.mem_map.mp hu; exact hasType_encVNode nd)
          (by simp; omega)
          (evalVal_pair' (ValTree.hasType_ofNat b) (hasType_encVtgNodes nodes)
            (evalVal_proj_true hv0) (evalVal_proj_true (evalVal_proj_false hv0)))
        simpa using h1
      have hrl0 : EvalVal (eConsS tyNat (.proj false (.proj false (.var 0))) (eNilS tyNat))
          ρ0 (ValTree.ofList tyNat ([r].map ValTree.ofNat)) :=
        evalVal_eConsS (ValTree.hasType_ofNat r) (fun _ h ↦ by simp at h)
          (evalVal_proj_false (evalVal_proj_false hv0)) (evalVal_eNilS tyNat ρ0)
      exact evalVal_pair' (.pair (ValTree.hasType_ofNat b) .unit)
        (.pair (ValTree.hasType_ofNat (nodes.length - 1))
          (.pair (hasType_encVtgNodes nodes) (hty_n [r])))
        (evalVal_pair' (ValTree.hasType_ofNat b) .unit
          (evalVal_proj_true hv0) (evalVal_eUnitS ρ0))
        (evalVal_pair' (ValTree.hasType_ofNat (nodes.length - 1))
          (.pair (hasType_encVtgNodes nodes) (hty_n [r]))
          (evalVal_ePredS hlen_ev)
          (evalVal_pair' (hasType_encVtgNodes nodes) (hty_n [r])
            (evalVal_proj_true (evalVal_proj_false hv0)) hrl0))
  have hres := reachStepFun_iter_eq b (nodes.length - 1) nodes.reverse [r] (by simp; omega)
  simp only [List.length_reverse] at hres
  have hp := evalVal_proj_false (evalVal_proj_false hiter)
  rw [hres] at hp
  exact hp

/-! ### Pass 2: Sequential `RS₁⁻` Bottom-Up Hash-Consing (`eVtgHashConsS`) -/

/-- Helper expression remapping child addresses inside `vExpr` via `eLookupNatS tyNat` against
`mapE = .proj false (.proj false (.proj false (.var 0)))` under clock
`bE = .proj true (.proj true (.var 0))`. -/
@[expose] def eRemapVertexBody (vExpr : Expr) : Expr :=
  let bE := Expr.proj true (.proj true (.var 0))
  let mapE := Expr.proj false (.proj false (.proj false (.var 0)))
  let lu := fun cE ↦ Expr.proj false (.app (eLookupNatS tyNat) (.pair bE (.pair cE mapE)))
  .case (.destrS (.const tyVertexBody) vExpr)
    10 eVertUnitS
    11 (.case (.var 11)
      12 (eVertInj1S (.proj true (.var 12)) (lu (.proj false (.var 12))))
      13 (.case (.var 13)
        14 (eVertInj2S (.proj true (.var 14)) (lu (.proj false (.var 14))))
        15 (.case (.var 15)
          16 (eVertPairS (.proj true (.var 16))
            (lu (.proj true (.proj false (.var 16))))
            (lu (.proj false (.proj false (.var 16)))))
          17 (eVertMuS (.proj true (.var 17)) (lu (.proj false (.var 17)))))))

/-- Step function for bottom-up hash-consing over forward-ordered `tyVtg`.
State `S = (tyNat × tyVtg) × (tyVtg × tyList (tyNat × tyNat))` = `((idx, rem), (out, remap))`. -/
@[expose] def eVtgHashConsStep : Expr :=
  let bE := Expr.proj true (.proj true (.var 0))
  let reachE := Expr.proj false (.proj true (.var 0))
  let stE := Expr.proj false (.var 0)
  let idxE := Expr.proj true (.proj true stE)
  let remE := Expr.proj false (.proj true stE)
  let outE := Expr.proj true (.proj false stE)
  let mapE := Expr.proj false (.proj false stE)
  .lam 0 (.case (.destrS (polyList tyVertex) remE)
    1 stE
    2 (.case (.app eMemNatS (.pair bE (.pair idxE reachE)))
      3 (.app (.lam 30
          (.app (.lam 31
            (.case (.proj true (.var 31))
              32 (.pair (.pair (eSuccS idxE) (.proj false (.var 2)))
                  (.pair outE (eConsS (.prod tyNat tyNat)
                    (.pair idxE (.proj false (.var 31))) mapE)))
              33 (.pair (.pair (eSuccS idxE) (.proj false (.var 2)))
                  (.pair (eConsS tyVertex (.var 30) outE)
                    (eConsS (.prod tyNat tyNat)
                      (.pair idxE (.app (eLenS tyVertex) (.pair bE outE))) mapE)))))
            (.app eVtgLookupIdxS (.pair bE (.pair (.var 30) outE)))))
          (eRemapVertexBody (.proj true (.var 2))))
      4 (.pair (.pair (eSuccS idxE) (.proj false (.var 2))) (.pair outE mapE))))

/-- Clocked safe bottom-up hash-consing sweep
`eVtgHashConsS : tyNat × safe(tyVtg × tyList tyNat) → safe(tyVtg)`. -/
@[expose] def eVtgHashConsS : Expr :=
  let S := NormTy.prod (.prod tyNat tyVtg) (.prod tyVtg (tyList (.prod tyNat tyNat)))
  .lam 0 (.proj true (.proj false
    (.app (eIterCtxS S eVtgHashConsStep)
      (.pair (.pair (.proj true (.var 0)) (.proj false (.proj false (.var 0))))
        (.pair (.pair eZeroS (.app (eRevS tyVertex)
            (.pair (.proj true (.var 0)) (.proj true (.proj false (.var 0))))))
          (.pair (eNilS tyVertex) (eNilS (.prod tyNat tyNat))))))))

/-- Complete clocked safe `tyVtg` compression function
`eVtgCompressS : tyNat × safe(tyVtg × tyNat) → safe(tyVtg)`. -/
@[expose] def eVtgCompressS : Expr :=
  .lam 0 (.app eVtgHashConsS (.pair (.proj true (.var 0))
    (.pair (.proj true (.proj false (.var 0))) (.app eVtgReachS (.var 0)))))

/-- `eVtgHashConsS` has sequential folds after erasure. -/
theorem seq_eVtgHashConsS : eVtgHashConsS.eraseRS1.allFoldsSequential = true := by
  simp [eVtgHashConsS, eVtgHashConsStep, eRemapVertexBody, seq_eMemNatS,
    seq_eLookupNatS, seq_eVtgLookupIdxS, seq_eLenS, seq_eRevS]

/-- `eVtgCompressS` has sequential folds after erasure. -/
theorem seq_eVtgCompressS : eVtgCompressS.eraseRS1.allFoldsSequential = true := by
  simp [eVtgCompressS, seq_eVtgHashConsS, seq_eVtgReachS]

/-- Typing of `eVtgHashConsS`. -/
theorem hasTypeRS1_eVtgHashConsS (Γ : Ctx RTy) :
    HasTypeRS1 Γ eVtgHashConsS
      (.arrow (.prod (.normMu polyNat) (safeTy (.prod tyVtg (tyList tyNat)))) (safeTy tyVtg)) := by
  have hLN := isInhabited_tyList isInhabited_tyNat
  have hNN : (NormTy.prod tyNat tyNat).isInhabited = true := by simp [NormTy.isInhabited]
  have hLNN := isInhabited_tyList hNN
  let S := NormTy.prod (.prod tyNat tyVtg) (.prod tyVtg (tyList (.prod tyNat tyNat)))
  have hS : S.isInhabited = true := by simp [S, NormTy.isInhabited, hLNN]
  have hstep : ∀ Γ', HasTypeRS1 Γ' eVtgHashConsStep
      (.arrow (.prod (.prod (.normMu polyNat) (safeTy (tyList tyNat))) (safeTy S))
        (safeTy S)) := by
    intro Γ'
    have hDom : (RTy.prod (.prod (.normMu polyNat) (safeTy (tyList tyNat))) (safeTy S)).isInhabited
        = true := by
      simp [hS, hLN, show (RTy.normMu polyNat).isInhabited = true from isInhabited_tyNat]
    refine .lam hDom ?_
    let Γ₀ := Γ'.extend 0 (.prod (.prod (.normMu polyNat) (safeTy (tyList tyNat))) (safeTy S))
    change HasTypeRS1 Γ₀ _ _
    have hs : ∀ Γ'', Γ''.lookup 0 =
          some (.prod (.prod (.normMu polyNat) (safeTy (tyList tyNat))) (safeTy S)) →
        HasTypeRS1 Γ'' (.proj false (.var 0))
          (.ground (.prod (.prod (safeTy tyNat) (safeTy tyVtg))
            (.prod (safeTy tyVtg) (safeTy (tyList (.prod tyNat tyNat)))))) :=
      fun _ h0 ↦ .proj (b := false) (.var h0 hDom)
    have hb0 : ∀ Γ'', Γ''.lookup 0 =
          some (.prod (.prod (.normMu polyNat) (safeTy (tyList tyNat))) (safeTy S)) →
        HasTypeRS1 Γ'' (.proj true (.proj true (.var 0))) (.ground (.normMu polyNat)) :=
      fun _ h0 ↦ .proj (b := true) (.proj (b := true) (.var h0 hDom))
    have hrc : ∀ Γ'', Γ''.lookup 0 =
          some (.prod (.prod (.normMu polyNat) (safeTy (tyList tyNat))) (safeTy S)) →
        HasTypeRS1 Γ'' (.proj false (.proj true (.var 0))) (.ground (safeTy (tyList tyNat))) :=
      fun _ h0 ↦ .proj (b := false) (.proj (b := true) (.var h0 hDom))
    have hidx : ∀ Γ'', Γ''.lookup 0 =
          some (.prod (.prod (.normMu polyNat) (safeTy (tyList tyNat))) (safeTy S)) →
        HasTypeRS1 Γ'' (.proj true (.proj true (.proj false (.var 0)))) (.ground (safeTy tyNat)) :=
      fun _ h0 ↦ .proj (b := true) (.proj (b := true) (hs _ h0))
    have hout : ∀ Γ'', Γ''.lookup 0 =
          some (.prod (.prod (.normMu polyNat) (safeTy (tyList tyNat))) (safeTy S)) →
        HasTypeRS1 Γ'' (.proj true (.proj false (.proj false (.var 0)))) (.ground (safeTy tyVtg)) :=
      fun _ h0 ↦ .proj (b := true) (.proj (b := false) (hs _ h0))
    have hmap : ∀ Γ'', Γ''.lookup 0 =
          some (.prod (.prod (.normMu polyNat) (safeTy (tyList tyNat))) (safeTy S)) →
        HasTypeRS1 Γ'' (.proj false (.proj false (.proj false (.var 0))))
          (.ground (safeTy (tyList (.prod tyNat tyNat)))) :=
      fun _ h0 ↦ .proj (b := false) (.proj (b := false) (hs _ h0))
    have hd : HasTypeRS1 Γ₀ (.destrS (polyList tyVertex)
          (.proj false (.proj true (.proj false (.var 0)))))
        (.ground (.sum (safeTy .unit) (.prod (safeTy tyVertex) (safeTy tyVtg)))) :=
      HasTypeRSExt.destrS (I := primNone) (P := polyList tyVertex)
        (.proj (b := false) (.proj (b := true) (hs Γ₀ (by simp [Γ₀]))))
    refine .case (Or.inr (by simp)) hd (hs _ (by simp [Γ₀])) ?_
    let Γ₂ := Γ₀.extend 2 (.prod (safeTy tyVertex) (safeTy tyVtg))
    change HasTypeRS1 Γ₂ _ _
    have hv2 : ∀ Γ'', Γ''.lookup 2 = some (.prod (safeTy tyVertex) (safeTy tyVtg)) →
        HasTypeRS1 Γ'' (.var 2) (.ground (.prod (safeTy tyVertex) (safeTy tyVtg))) :=
      fun _ h2 ↦ .var h2 (by simp)
    refine .case (Or.inr (by simp))
      (.app (hasTypeRS1_eMemNatS Γ₂)
        (.pair (hb0 Γ₂ (by simp [Γ₂, Γ₀]))
          (.pair (hidx Γ₂ (by simp [Γ₂, Γ₀])) (hrc Γ₂ (by simp [Γ₂, Γ₀]))))) ?_ ?_
    · let Γ₃ := Γ₂.extend 3 (safeTy .unit)
      change HasTypeRS1 Γ₃ _ _
      have hlu : ∀ {Γ'' : Ctx RTy} {ec : Expr},
          Γ''.lookup 0 = some (.prod (.prod (.normMu polyNat) (safeTy (tyList tyNat))) (safeTy S)) →
          HasTypeRS1 Γ'' ec (.ground (safeTy tyNat)) →
          HasTypeRS1 Γ'' (.proj false (.app (eLookupNatS tyNat)
            (.pair (.proj true (.proj true (.var 0)))
              (.pair ec (.proj false (.proj false (.proj false (.var 0))))))))
            (.ground (safeTy tyNat)) := fun {Γ'' ec} h0 hec ↦
        .proj (b := false) (γ₁ := safeTy tyBool) (γ₂ := safeTy tyNat)
          (.app (hasTypeRS1_eLookupNatS isInhabited_tyNat Γ'')
            (.pair (hb0 Γ'' h0) (.pair hec (hmap Γ'' h0))))
      have hremap : HasTypeRS1 Γ₃ (eRemapVertexBody (.proj true (.var 2)))
          (.ground (safeTy tyVertex)) := by
        have hdv : HasTypeRS1 Γ₃ (.destrS (.const tyVertexBody) (.proj true (.var 2)))
            (.ground (.sum (safeTy .unit) (safeTy tyVertT1))) :=
          HasTypeRSExt.destrS (I := primNone) (P := .const tyVertexBody)
            (.proj (b := true) (hv2 Γ₃ (by simp [Γ₃, Γ₂])))
        refine .case (Or.inr (by simp)) hdv (hasTypeRS1_eVertUnitS _) ?_
        refine .case (Or.inr (by simp))
          (.var (γ := .sum (safeTy (.prod tyString tyNat)) (safeTy tyVertT2))
            (by simp [tyVertT1_eq, safeTy_sum]) (by simp)) ?_ ?_
        · have h12 : ∀ {Γ'' : Ctx RTy},
              Γ''.lookup 0 =
                some (.prod (.prod (.normMu polyNat) (safeTy (tyList tyNat))) (safeTy S)) →
              Γ''.lookup 12 = some (safeTy (.prod tyString tyNat)) →
              HasTypeRS1 Γ'' (eVertInj1S (.proj true (.var 12))
                (.proj false (.app (eLookupNatS tyNat) (.pair (.proj true (.proj true (.var 0)))
                  (.pair (.proj false (.var 12))
                    (.proj false (.proj false (.proj false (.var 0)))))))))
                (.ground (safeTy tyVertex)) := fun {Γ''} h0 h12 ↦ by
            have hv12 : HasTypeRS1 Γ'' (.var 12)
                (.ground (.prod (safeTy tyString) (safeTy tyNat))) :=
              .var (by simpa [safeTy_prod] using h12) (by simp)
            exact hasTypeRS1_eVertInj1S (.proj (b := true) hv12) (hlu h0 (.proj (b := false) hv12))
          exact h12 (by simp [Γ₃, Γ₂, Γ₀]) (by simp)
        · refine .case (Or.inr (by simp))
            (.var (γ := .sum (safeTy (.prod tyString tyNat)) (safeTy tyVertT3))
              (by simp [tyVertT2_eq, safeTy_sum]) (by simp)) ?_ ?_
          · have h14 : ∀ {Γ'' : Ctx RTy},
                Γ''.lookup 0 =
                  some (.prod (.prod (.normMu polyNat) (safeTy (tyList tyNat))) (safeTy S)) →
                Γ''.lookup 14 = some (safeTy (.prod tyString tyNat)) →
                HasTypeRS1 Γ'' (eVertInj2S (.proj true (.var 14))
                  (.proj false (.app (eLookupNatS tyNat) (.pair (.proj true (.proj true (.var 0)))
                    (.pair (.proj false (.var 14))
                      (.proj false (.proj false (.proj false (.var 0)))))))))
                  (.ground (safeTy tyVertex)) := fun {Γ''} h0 h14 ↦ by
              have hv14 : HasTypeRS1 Γ'' (.var 14)
                  (.ground (.prod (safeTy tyString) (safeTy tyNat))) :=
                .var (by simpa [safeTy_prod] using h14) (by simp)
              exact hasTypeRS1_eVertInj2S (.proj (b := true) hv14)
                (hlu h0 (.proj (b := false) hv14))
            exact h14 (by simp [Γ₃, Γ₂, Γ₀]) (by simp)
          · refine .case (Or.inr (by simp))
              (.var (γ := .sum (safeTy (.prod tyString (.prod tyNat tyNat)))
                  (safeTy (.prod tyString tyNat)))
                (by simp [tyVertT3_eq, safeTy_sum]) (by simp)) ?_ ?_
            · have h16 : ∀ {Γ'' : Ctx RTy},
                  Γ''.lookup 0 =
                    some (.prod (.prod (.normMu polyNat) (safeTy (tyList tyNat))) (safeTy S)) →
                  Γ''.lookup 16 = some (safeTy (.prod tyString (.prod tyNat tyNat))) →
                  HasTypeRS1 Γ'' (eVertPairS (.proj true (.var 16))
                    (.proj false (.app (eLookupNatS tyNat) (.pair (.proj true (.proj true (.var 0)))
                      (.pair (.proj true (.proj false (.var 16)))
                        (.proj false (.proj false (.proj false (.var 0))))))))
                    (.proj false (.app (eLookupNatS tyNat) (.pair (.proj true (.proj true (.var 0)))
                      (.pair (.proj false (.proj false (.var 16)))
                        (.proj false (.proj false (.proj false (.var 0)))))))))
                    (.ground (safeTy tyVertex)) := fun {Γ''} h0 h16 ↦ by
                have hv16 : HasTypeRS1 Γ'' (.var 16)
                    (.ground (.prod (safeTy tyString) (.prod (safeTy tyNat) (safeTy tyNat)))) :=
                  .var (by simpa [safeTy_prod] using h16) (by simp)
                exact hasTypeRS1_eVertPairS (.proj (b := true) hv16)
                  (hlu h0 (.proj (b := true) (.proj (b := false) hv16)))
                  (hlu h0 (.proj (b := false) (.proj (b := false) hv16)))
              exact h16 (by simp [Γ₃, Γ₂, Γ₀]) (by simp)
            · have h17 : ∀ {Γ'' : Ctx RTy},
                  Γ''.lookup 0 =
                    some (.prod (.prod (.normMu polyNat) (safeTy (tyList tyNat))) (safeTy S)) →
                  Γ''.lookup 17 = some (safeTy (.prod tyString tyNat)) →
                  HasTypeRS1 Γ'' (eVertMuS (.proj true (.var 17))
                    (.proj false (.app (eLookupNatS tyNat) (.pair (.proj true (.proj true (.var 0)))
                      (.pair (.proj false (.var 17))
                        (.proj false (.proj false (.proj false (.var 0)))))))))
                    (.ground (safeTy tyVertex)) := fun {Γ''} h0 h17 ↦ by
                have hv17 : HasTypeRS1 Γ'' (.var 17)
                    (.ground (.prod (safeTy tyString) (safeTy tyNat))) :=
                  .var (by simpa [safeTy_prod] using h17) (by simp)
                exact hasTypeRS1_eVertMuS (.proj (b := true) hv17)
                  (hlu h0 (.proj (b := false) hv17))
              exact h17 (by simp [Γ₃, Γ₂, Γ₀]) (by simp)
      refine .app (.lam (by simp) ?_) hremap
      let Γ30 := Γ₃.extend 30 (safeTy tyVertex)
      change HasTypeRS1 Γ30 _ _
      refine .app (.lam (by simp) ?_)
        (.app (hasTypeRS1_eVtgLookupIdxS Γ30)
          (.pair (hb0 Γ30 (by simp [Γ30, Γ₃, Γ₂, Γ₀]))
            (.pair (.var (by simp [Γ30]) (by simp)) (hout Γ30 (by simp [Γ30, Γ₃, Γ₂, Γ₀])))))
      let Γ31 := Γ30.extend 31 (safeTy (.prod tyBool tyNat))
      change HasTypeRS1 Γ31 _ _
      have hv31 : ∀ Γ'', Γ''.lookup 31 = some (safeTy (.prod tyBool tyNat)) →
          HasTypeRS1 Γ'' (.var 31) (.ground (.prod (safeTy tyBool) (safeTy tyNat))) :=
        fun _ h31 ↦ .var (by simpa [safeTy_prod] using h31) (by simp)
      refine .case (Or.inr (by simp)) (.proj (b := true) (hv31 Γ31 (by simp [Γ31]))) ?_ ?_
      · let Γ32 := Γ31.extend 32 (safeTy .unit)
        change HasTypeRS1 Γ32 _ _
        exact .pair
          (.pair (hasTypeRS1_eSuccS (hidx Γ32 (by simp [Γ32, Γ31, Γ30, Γ₃, Γ₂, Γ₀])))
            (.proj (b := false) (hv2 Γ32 (by simp [Γ32, Γ31, Γ30, Γ₃, Γ₂]))))
          (.pair (hout Γ32 (by simp [Γ32, Γ31, Γ30, Γ₃, Γ₂, Γ₀]))
            (hasTypeRS1_eConsS hNN
              (.pair (hidx Γ32 (by simp [Γ32, Γ31, Γ30, Γ₃, Γ₂, Γ₀]))
                (.proj (b := false) (hv31 Γ32 (by simp [Γ32, Γ31]))))
              (hmap Γ32 (by simp [Γ32, Γ31, Γ30, Γ₃, Γ₂, Γ₀]))))
      · let Γ33 := Γ31.extend 33 (safeTy .unit)
        change HasTypeRS1 Γ33 _ _
        exact .pair
          (.pair (hasTypeRS1_eSuccS (hidx Γ33 (by simp [Γ33, Γ31, Γ30, Γ₃, Γ₂, Γ₀])))
            (.proj (b := false) (hv2 Γ33 (by simp [Γ33, Γ31, Γ30, Γ₃, Γ₂]))))
          (.pair (hasTypeRS1_eConsS isInhabited_tyVertex
              (.var (by simp [Γ33, Γ31, Γ30]) (by simp))
              (hout Γ33 (by simp [Γ33, Γ31, Γ30, Γ₃, Γ₂, Γ₀])))
            (hasTypeRS1_eConsS hNN
              (.pair (hidx Γ33 (by simp [Γ33, Γ31, Γ30, Γ₃, Γ₂, Γ₀]))
                (.app (hasTypeRS1_eLenS isInhabited_tyVertex Γ33)
                  (.pair (hb0 Γ33 (by simp [Γ33, Γ31, Γ30, Γ₃, Γ₂, Γ₀]))
                    (hout Γ33 (by simp [Γ33, Γ31, Γ30, Γ₃, Γ₂, Γ₀])))))
              (hmap Γ33 (by simp [Γ33, Γ31, Γ30, Γ₃, Γ₂, Γ₀]))))
    · let Γ₄ := Γ₂.extend 4 (safeTy .unit)
      change HasTypeRS1 Γ₄ _ _
      exact .pair
        (.pair (hasTypeRS1_eSuccS (hidx Γ₄ (by simp [Γ₄, Γ₂, Γ₀])))
          (.proj (b := false) (hv2 Γ₄ (by simp [Γ₄, Γ₂]))))
        (.pair (hout Γ₄ (by simp [Γ₄, Γ₂, Γ₀])) (hmap Γ₄ (by simp [Γ₄, Γ₂, Γ₀])))
  have hDom : (RTy.prod (.normMu polyNat) (safeTy (.prod tyVtg (tyList tyNat)))).isInhabited =
      true := by
    simp [hLN,
      show (RTy.normMu polyNat).isInhabited = true from isInhabited_tyNat]
  refine .lam hDom ?_
  let Γ₀ := Γ.extend 0 (.prod (.normMu polyNat) (safeTy (.prod tyVtg (tyList tyNat))))
  change HasTypeRS1 Γ₀ _ _
  have hp : HasTypeRS1 Γ₀ (.proj false (.var 0))
      (.ground (.prod (safeTy tyVtg) (safeTy (tyList tyNat)))) :=
    .proj (b := false) (.var (by simp [Γ₀, safeTy_prod]) hDom)
  have hit : HasTypeRS1 Γ₀
      (.app (eIterCtxS S eVtgHashConsStep)
        (.pair (.pair (.proj true (.var 0)) (.proj false (.proj false (.var 0))))
          (.pair (.pair eZeroS (.app (eRevS tyVertex)
              (.pair (.proj true (.var 0)) (.proj true (.proj false (.var 0))))))
            (.pair (eNilS tyVertex) (eNilS (.prod tyNat tyNat))))))
      (.ground (safeTy S)) :=
    .app (hasTypeRS1_eIterCtxS hLN hS hstep Γ₀)
      (.pair (.pair (.proj (b := true) (.var (by simp [Γ₀]) hDom)) (.proj (b := false) hp))
        (.pair (.pair (hasTypeRS1_eZeroS Γ₀) (.app (hasTypeRS1_eRevS isInhabited_tyVertex Γ₀)
            (.pair (.proj (b := true) (.var (by simp [Γ₀]) hDom)) (.proj (b := true) hp))))
          (.pair (hasTypeRS1_eNilS isInhabited_tyVertex Γ₀) (hasTypeRS1_eNilS hNN Γ₀))))
  have hp1 : HasTypeRS1 Γ₀ (.proj false (.app (eIterCtxS S eVtgHashConsStep) _))
      (.ground (safeTy (.prod tyVtg (tyList (.prod tyNat tyNat))))) :=
    .proj (b := false) (γ₁ := safeTy (.prod tyNat tyVtg))
      (γ₂ := safeTy (.prod tyVtg (tyList (.prod tyNat tyNat)))) hit
  exact .proj (b := true) (γ₁ := safeTy tyVtg) (γ₂ := safeTy (tyList (.prod tyNat tyNat))) hp1

/-- Typing of `eVtgCompressS`. -/
theorem hasTypeRS1_eVtgCompressS (Γ : Ctx RTy) :
    HasTypeRS1 Γ eVtgCompressS
      (.arrow (.prod (.normMu polyNat) (safeTy (.prod tyVtg tyNat))) (safeTy tyVtg)) := by
  have hDom : (RTy.prod (.normMu polyNat) (safeTy (.prod tyVtg tyNat))).isInhabited = true := by
    simp [show (RTy.normMu polyNat).isInhabited = true from isInhabited_tyNat]
  refine .lam hDom ?_
  let Γ₀ := Γ.extend 0 (.prod (.normMu polyNat) (safeTy (.prod tyVtg tyNat)))
  change HasTypeRS1 Γ₀ _ _
  have hp : HasTypeRS1 Γ₀ (.proj false (.var 0))
      (.ground (.prod (safeTy tyVtg) (safeTy tyNat))) :=
    .proj (b := false) (.var (by simp [Γ₀, safeTy_prod]) hDom)
  exact .app (hasTypeRS1_eVtgHashConsS Γ₀)
    (.pair (.proj (b := true) (.var (by simp [Γ₀]) hDom))
      (.pair (.proj (b := true) hp) (.app (hasTypeRS1_eVtgReachS Γ₀) (.var (by simp [Γ₀]) hDom))))

/-- Exact `EvalVal` semantics of `eVtgHashConsS` on any acyclic heap `H` with root `r < H.len`. -/
theorem evalVal_eVtgHashConsS {H : Heap} {r b : ℕ} {reach : List ℕ} {e : Expr} {ρ : ValEnv}
    (hr : r < H.len) (hreach : ∀ u, u ∈ reach ↔ u ∈ H.reach r)
    (hreach_len : reach.length ≤ b) (hlen : H.len ≤ b)
    (hnd_bd : ∀ i (hi : i < H.len), (H.nodes[i]'hi).boundSize ≤ b)
    (he : EvalVal e ρ (.pair tyNat (.prod tyVtg (tyList tyNat)) (ValTree.ofNat b)
      (.pair tyVtg (tyList tyNat) (encVtgNodes H.nodes)
        (ValTree.ofList tyNat (reach.map ValTree.ofNat))))) :
    EvalVal (.app eVtgHashConsS e) ρ
      (encVtgNodes ((hashConsStepFun reach)^[H.len] ((0, H.nodes), ([], []))).2.1) := by
  let S := NormTy.prod (.prod tyNat tyVtg) (.prod tyVtg (tyList (.prod tyNat tyNat)))
  let encMap : List (ℕ × ℕ) → ValTree := fun m ↦
    encNatAlist tyNat (m.map fun p ↦ (p.1, ValTree.ofNat p.2))
  let F : ℕ → ValTree := fun t ↦
    let st := (hashConsStepFun reach)^[t] ((0, H.nodes), ([], []))
    .pair (.prod tyNat tyVtg) (.prod tyVtg (tyList (.prod tyNat tyNat)))
      (.pair tyNat tyVtg (ValTree.ofNat st.1.1) (ValTree.ofList tyVertex (st.1.2.map encVNode)))
      (.pair tyVtg (tyList (.prod tyNat tyNat)) (encVtgNodes st.2.1) (encMap st.2.2))
  have hty_v : ∀ l : List VNode, (ValTree.ofList tyVertex (l.map encVNode)).HasType tyVtg :=
    fun l ↦ hasType_ofList fun u hu ↦ by
      obtain ⟨nd, _, rfl⟩ := List.mem_map.mp hu; exact hasType_encVNode nd
  have hty_n : ∀ l : List ℕ,
      (ValTree.ofList tyNat (l.map ValTree.ofNat)).HasType (tyList tyNat) :=
    fun l ↦ hasType_ofList fun u hu ↦ by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hu; exact ValTree.hasType_ofNat a
  have hty_m : ∀ m : List (ℕ × ℕ), (encMap m).HasType (tyList (.prod tyNat tyNat)) :=
    fun m ↦ hasType_encNatAlist fun p hp ↦ by
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp; exact ValTree.hasType_ofNat q.2
  refine .app he ?_
  let arg0 := ValTree.pair tyNat (.prod tyVtg (tyList tyNat)) (ValTree.ofNat b)
    (.pair tyVtg (tyList tyNat) (encVtgNodes H.nodes)
      (ValTree.ofList tyNat (reach.map ValTree.ofNat)))
  let ρ0 := ρ.extend 0 arg0
  change EvalVal _ ρ0 _
  have hiter : EvalVal
      (.app (eIterCtxS S eVtgHashConsStep)
        (.pair (.pair (.proj true (.var 0)) (.proj false (.proj false (.var 0))))
          (.pair (.pair eZeroS (.app (eRevS tyVertex)
              (.pair (.proj true (.var 0)) (.proj true (.proj false (.var 0))))))
            (.pair (eNilS tyVertex) (eNilS (.prod tyNat tyNat))))))
      ρ0 (F b) := by
    refine evalVal_eIterCtxS (C := tyList tyNat) (S := S) (b := b)
      (cV := ValTree.ofList tyNat (reach.map ValTree.ofNat)) (F := F)
      (hty_n reach)
      (fun _ _ ↦ .pair (.pair (ValTree.hasType_ofNat _) (hty_v _))
        (.pair (hasType_encVtgNodes _) (hty_m _))) ?_ ?_
    · intro t _ e' ρ' he'
      refine .app he' ?_
      rcases hs : (hashConsStepFun reach)^[t] ((0, H.nodes), ([], [])) with ⟨⟨idx, rem⟩, ⟨out, rm⟩⟩
      have hFt : F t = .pair (.prod tyNat tyVtg) (.prod tyVtg (tyList (.prod tyNat tyNat)))
          (.pair tyNat tyVtg (ValTree.ofNat idx) (ValTree.ofList tyVertex (rem.map encVNode)))
          (.pair tyVtg (tyList (.prod tyNat tyNat)) (encVtgNodes out) (encMap rm)) := by
        simp [F, hs]
      have hFt1 : F (t + 1) =
          let st := hashConsStepFun reach ((idx, rem), (out, rm))
          .pair (.prod tyNat tyVtg) (.prod tyVtg (tyList (.prod tyNat tyNat)))
            (.pair tyNat tyVtg (ValTree.ofNat st.1.1)
              (ValTree.ofList tyVertex (st.1.2.map encVNode)))
            (.pair tyVtg (tyList (.prod tyNat tyNat)) (encVtgNodes st.2.1) (encMap st.2.2)) := by
        simp [F, Function.iterate_succ_apply', hs]
      rw [hFt] at *; rw [hFt1]
      let v0 := ValTree.pair (.prod tyNat (tyList tyNat)) S
        (.pair tyNat (tyList tyNat) (ValTree.ofNat b)
          (ValTree.ofList tyNat (reach.map ValTree.ofNat)))
        (.pair (.prod tyNat tyVtg) (.prod tyVtg (tyList (.prod tyNat tyNat)))
          (.pair tyNat tyVtg (ValTree.ofNat idx) (ValTree.ofList tyVertex (rem.map encVNode)))
          (.pair tyVtg (tyList (.prod tyNat tyNat)) (encVtgNodes out) (encMap rm)))
      by_cases ht_lt : t < H.len
      · obtain ⟨hst1, inv⟩ := hashConsStepFun_inv H hr hreach t (by omega)
        simp only [hs] at hst1 inv
        rcases Prod.mk.inj hst1 with ⟨hidx_eq, hrem_eq⟩
        subst idx; subst rem
        have hdrop : H.nodes.drop t = H.nodes[t]'ht_lt :: H.nodes.drop (t + 1) :=
          List.drop_eq_getElem_cons ht_lt
        have ht_le_b : t ≤ b := by omega
        have hout_le : out.length ≤ b := by have := inv.len_le; omega
        have hrm_le : rm.length ≤ b := by have := inv.remap_len_le; omega
        let nd := H.nodes[t]'ht_lt
        let rem' := H.nodes.drop (t + 1)
        have hcons_eq : ValTree.ofList tyVertex ((H.nodes.drop t).map encVNode) =
            .constr (polyList tyVertex) (.inj false .unit (.prod tyVertex tyVtg)
              (.pair tyVertex tyVtg (encVNode nd)
                (ValTree.ofList tyVertex (rem'.map encVNode)))) := by
          rw [hdrop]; rfl
        have hrem_ev : EvalVal (.proj false (.proj true (.proj false (.var 0)))) (ρ'.extend 0 v0)
            (.constr (polyList tyVertex) (.inj false .unit (.prod tyVertex tyVtg)
              (.pair tyVertex tyVtg (encVNode nd)
                (ValTree.ofList tyVertex (rem'.map encVNode))))) := by
          rw [← hcons_eq]
          exact evalVal_proj_false (evalVal_proj_true (evalVal_proj_false
            (EvalVal.var (x := 0) (v := v0) (by simp [v0]))))
        refine evalVal_case_false (.destrS hrem_ev) ?_
        let p2 := ValTree.pair tyVertex tyVtg (encVNode nd)
          (ValTree.ofList tyVertex (rem'.map encVNode))
        let ρs := (ρ'.extend 0 v0).extend 2 p2
        change EvalVal _ ρs _
        have hv0s : EvalVal (.var 0) ρs v0 := EvalVal.var (by simp [ρs, v0])
        have hmem : EvalVal (.app eMemNatS (.pair (.proj true (.proj true (.var 0)))
              (.pair (.proj true (.proj true (.proj false (.var 0))))
                (.proj false (.proj true (.var 0)))))) ρs
            (ValTree.ofBool (decide (t ∈ reach))) :=
          evalVal_eMemNatS ht_le_b hreach_len
            (evalVal_pair' (ValTree.hasType_ofNat b)
              (.pair (ValTree.hasType_ofNat t) (hty_n reach))
              (evalVal_proj_true (evalVal_proj_true hv0s))
              (evalVal_pair' (ValTree.hasType_ofNat t) (hty_n reach)
                (evalVal_proj_true (evalVal_proj_true (evalVal_proj_false hv0s)))
                (evalVal_proj_false (evalVal_proj_true hv0s))))
        simp only [hdrop, hashConsStepFun_cons]
        by_cases hin : t ∈ reach
        · simp only [hin, ↓reduceIte]
          refine evalVal_case_true (by simpa [hin, ValTree.ofBool_eq] using hmem) ?_
          let ρt := ρs.extend 3 .unit
          change EvalVal _ ρt _
          have ht_r : t ∈ H.reach r := (hreach t).mp hin
          let f : ℕ → ℕ := fun c ↦ (lookupNatMap c rm).getD 0
          let nd' := nd.remapAddr f
          have hch_lu : ∀ c ∈ nd.children, c ≤ b ∧ ∃ j < out.length,
              lookupNatMap c rm = some j ∧ f c = j := by
            intro c hc
            have hclt : c < t := H.acyclic t ht_lt c hc
            have hcr : c ∈ H.reach r := H.child_mem_reach ht_r ht_lt hc
            obtain ⟨j, hj, hlu, _⟩ := inv.complete c hclt hcr
            exact ⟨by omega, j, hj, hlu, by simp [f, hlu]⟩
          have hlu_ev : ∀ {ρ'' : ValEnv} {ec : Expr} {c : ℕ},
              ρ''.lookup 0 = some v0 → c ∈ nd.children → EvalVal ec ρ'' (ValTree.ofNat c) →
              EvalVal (.proj false (.app (eLookupNatS tyNat)
                (.pair (.proj true (.proj true (.var 0)))
                  (.pair ec (.proj false (.proj false (.proj false (.var 0))))))))
                ρ'' (ValTree.ofNat (f c)) := by
            intro ρ'' ec c h0 hc hec
            obtain ⟨hc_le, j, _, hlu, hfc⟩ := hch_lu c hc
            have hev := evalVal_eLookupNatS (α := tyNat) isInhabited_tyNat
              (as := rm.map fun p ↦ (p.1, ValTree.ofNat p.2)) hc_le (by simpa using hrm_le)
              (fun p hp ↦ by
                obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp; exact ValTree.hasType_ofNat q.2)
              (evalVal_pair' (ValTree.hasType_ofNat b)
                (.pair (ValTree.hasType_ofNat c) (hty_m rm))
                (evalVal_proj_true (evalVal_proj_true (.var h0)))
                (evalVal_pair' (ValTree.hasType_ofNat c) (hty_m rm) hec
                  (evalVal_proj_false (evalVal_proj_false (evalVal_proj_false (.var h0))))))
            have hfind : (rm.map fun p ↦ (p.1, ValTree.ofNat p.2)).find? (fun p ↦ p.1 == c) =
                some (c, ValTree.ofNat j) := by
              rw [lookupNatMap_eq_find?] at hlu
              cases hf : rm.find? (fun p ↦ p.1 == c) with
              | none => simp [hf] at hlu
              | some p =>
                simp only [hf, Option.map_some, Option.some.injEq] at hlu
                have hp1 : p.1 = c := by
                  have := List.find?_some hf; simpa [beq_iff_eq] using this
                have hmap : ∀ l : List (ℕ × ℕ),
                    (l.map fun q ↦ (q.1, ValTree.ofNat q.2)).find? (fun q ↦ q.1 == c) =
                      (l.find? (fun q ↦ q.1 == c)).map (fun q ↦ (q.1, ValTree.ofNat q.2)) := by
                  intro l; induction l with
                  | nil => rfl
                  | cons q qs ih =>
                    simp only [List.map_cons, List.find?_cons]
                    cases q.1 == c <;> simp [ih]
                rw [hmap rm, hf, Option.map_some, hp1, hlu]
            rw [hfind] at hev
            rw [hfc]; exact evalVal_proj_false hev
          have hv2t : EvalVal (.var 2) ρt p2 := EvalVal.var (by simp [ρt, ρs, p2])
          have hremap_ev : EvalVal (eRemapVertexBody (.proj true (.var 2))) ρt (encVNode nd') := by
            have hv2_nd : EvalVal (.proj true (.var 2)) ρt (encVNode nd) := evalVal_proj_true hv2t
            cases hnd : nd with
            | unit =>
              rw [hnd] at hv2_nd
              have hnd' : nd' = .unit := by simp [nd', hnd]
              rw [hnd']
              exact evalVal_case_true (.destrS hv2_nd) (evalVal_eVertUnitS _)
            | inj b₁ t₁ t₂ c =>
              have hc : c ∈ nd.children := by simp [hnd]
              rw [hnd] at hv2_nd
              have hnd' : nd' = .inj b₁ t₁ t₂ (f c) := by simp [nd', hnd]
              rw [hnd']
              cases b₁ with
              | true =>
                refine evalVal_case_false (.destrS hv2_nd) ?_
                refine evalVal_case_true (.var rfl) ?_
                exact evalVal_eVertInj1S (evalVal_proj_true (.var rfl))
                  (hlu_ev (by simp [ρt, ρs, v0]) hc (evalVal_proj_false (.var rfl)))
              | false =>
                refine evalVal_case_false (.destrS hv2_nd) ?_
                refine evalVal_case_false (.var rfl) ?_
                refine evalVal_case_true (.var rfl) ?_
                exact evalVal_eVertInj2S (evalVal_proj_true (.var rfl))
                  (hlu_ev (by simp [ρt, ρs, v0]) hc (evalVal_proj_false (.var rfl)))
            | pair t₁ t₂ c₁ c₂ =>
              have hc₁ : c₁ ∈ nd.children := by simp [hnd]
              have hc₂ : c₂ ∈ nd.children := by simp [hnd]
              rw [hnd] at hv2_nd
              have hnd' : nd' = .pair t₁ t₂ (f c₁) (f c₂) := by simp [nd', hnd]
              rw [hnd']
              refine evalVal_case_false (.destrS hv2_nd) ?_
              refine evalVal_case_false (.var rfl) ?_
              refine evalVal_case_false (.var rfl) ?_
              refine evalVal_case_true (.var rfl) ?_
              exact evalVal_eVertPairS (evalVal_proj_true (.var rfl))
                (hlu_ev (by simp [ρt, ρs, v0]) hc₁
                  (evalVal_proj_true (evalVal_proj_false (.var rfl))))
                (hlu_ev (by simp [ρt, ρs, v0]) hc₂
                  (evalVal_proj_false (evalVal_proj_false (.var rfl))))
            | constr P c =>
              have hc : c ∈ nd.children := by simp [hnd]
              rw [hnd] at hv2_nd
              have hnd' : nd' = .constr P (f c) := by simp [nd', hnd]
              rw [hnd']
              refine evalVal_case_false (.destrS hv2_nd) ?_
              refine evalVal_case_false (.var rfl) ?_
              refine evalVal_case_false (.var rfl) ?_
              refine evalVal_case_false (.var rfl) ?_
              exact evalVal_eVertMuS (evalVal_proj_true (.var rfl))
                (hlu_ev (by simp [ρt, ρs, v0]) hc (evalVal_proj_false (.var rfl)))
          have hnd'_bd : nd'.boundSize ≤ b := by
            have hnb : nd.boundSize ≤ b := hnd_bd t ht_lt
            cases hnd : nd with
            | unit => simp [nd', hnd]
            | inj b₁ t₁ t₂ c =>
              obtain ⟨_, j, hj, _, hfc⟩ := hch_lu c (by simp [hnd])
              rw [hnd] at hnb
              simp only [nd', hnd, VNode.remapAddr_inj,
                VNode.boundSize_inj,
                  max_le_iff] at hnb ⊢
              exact ⟨hnb.1, by omega⟩
            | pair t₁ t₂ c₁ c₂ =>
              obtain ⟨_, j₁, hj₁, _, hfc₁⟩ := hch_lu c₁ (by simp [hnd])
              obtain ⟨_, j₂, hj₂, _, hfc₂⟩ := hch_lu c₂ (by simp [hnd])
              rw [hnd] at hnb
              simp only [nd', hnd,
                VNode.remapAddr_pair,
                VNode.boundSize_pair,
                  max_le_iff] at hnb ⊢
              exact ⟨hnb.1, by omega, by omega⟩
            | constr P c =>
              obtain ⟨_, j, hj, _, hfc⟩ := hch_lu c (by simp [hnd])
              rw [hnd] at hnb
              simp only [nd', hnd,
                VNode.remapAddr_constr,
                VNode.boundSize_constr,
                  max_le_iff] at hnb ⊢
              exact ⟨hnb.1, by omega⟩
          refine .app hremap_ev ?_
          let ρ30 := ρt.extend 30 (encVNode nd')
          change EvalVal _ ρ30 _
          have hv0_30 : EvalVal (.var 0) ρ30 v0 := EvalVal.var (by simp [ρ30, ρt, ρs, v0])
          have hv30 : EvalVal (.var 30) ρ30 (encVNode nd') := EvalVal.var (by simp [ρ30])
          have hfind_ev := evalVal_eVtgLookupIdxS hnd'_bd hout_le
            (evalVal_pair' (ValTree.hasType_ofNat b)
              (.pair (hasType_encVNode nd') (hasType_encVtgNodes out))
              (evalVal_proj_true (evalVal_proj_true hv0_30))
              (evalVal_pair' (hasType_encVNode nd') (hasType_encVtgNodes out) hv30
                (evalVal_proj_true (evalVal_proj_false (evalVal_proj_false hv0_30)))))
          have hconsM : ∀ {ρ'' : ValEnv} {ek ev em : Expr} {k v : ℕ} {m : List (ℕ × ℕ)},
              EvalVal ek ρ'' (ValTree.ofNat k) → EvalVal ev ρ'' (ValTree.ofNat v) →
              EvalVal em ρ'' (encMap m) →
              EvalVal (eConsS (.prod tyNat tyNat) (.pair ek ev) em) ρ''
                (encMap ((k, v) :: m)) := fun {ρ'' ek ev em k v m} hek hev hem ↦
            evalVal_eConsS (.pair (ValTree.hasType_ofNat k) (ValTree.hasType_ofNat v))
              (fun u hu ↦ by
                obtain ⟨p, _, rfl⟩ := List.mem_map.mp hu
                obtain ⟨q, _, rfl⟩ := List.mem_map.mp (by assumption : p ∈ _)
                exact .pair (ValTree.hasType_ofNat _) (ValTree.hasType_ofNat _))
              (evalVal_pair' (ValTree.hasType_ofNat k) (ValTree.hasType_ofNat v) hek hev) hem
          cases hf : findNodeIdx nd' 0 out with
          | some j =>
            simp only [hf] at hfind_ev ⊢
            refine .app hfind_ev ?_
            let v31 := ValTree.pair tyBool tyNat (ValTree.ofBool true) (ValTree.ofNat j)
            let ρ31 := ρ30.extend 31 v31
            change EvalVal _ ρ31 _
            refine evalVal_case_true (evalVal_proj_true (EvalVal.var (x := 31) (v := v31)
              (by simp [ρ31, v31]))) ?_
            let ρ32 := ρ31.extend 32 .unit
            change EvalVal _ ρ32 _
            have hv0_32 : EvalVal (.var 0) ρ32 v0 :=
              EvalVal.var (by simp [ρ32, ρ31, ρ30, ρt, ρs, v0])
            have hv2_32 : EvalVal (.var 2) ρ32 p2 :=
              EvalVal.var (by simp [ρ32, ρ31, ρ30, ρt, ρs, p2])
            have hv31_32 : EvalVal (.var 31) ρ32 v31 := EvalVal.var (by simp [ρ32, ρ31, v31])
            exact evalVal_pair' (.pair (ValTree.hasType_ofNat (t + 1)) (hty_v rem'))
              (.pair (hasType_encVtgNodes out) (hty_m ((t, j) :: rm)))
              (evalVal_pair' (ValTree.hasType_ofNat (t + 1)) (hty_v rem')
                (evalVal_eSuccS (evalVal_proj_true (evalVal_proj_true (evalVal_proj_false hv0_32))))
                (evalVal_proj_false hv2_32))
              (evalVal_pair' (hasType_encVtgNodes out) (hty_m ((t, j) :: rm))
                (evalVal_proj_true (evalVal_proj_false (evalVal_proj_false hv0_32)))
                (hconsM (evalVal_proj_true (evalVal_proj_true (evalVal_proj_false hv0_32)))
                  (evalVal_proj_false hv31_32)
                  (evalVal_proj_false (evalVal_proj_false (evalVal_proj_false hv0_32)))))
          | none =>
            simp only [hf] at hfind_ev ⊢
            refine .app hfind_ev ?_
            let v31 := ValTree.pair tyBool tyNat (ValTree.ofBool false) (ValTree.ofNat 0)
            let ρ31 := ρ30.extend 31 v31
            change EvalVal _ ρ31 _
            refine evalVal_case_false (evalVal_proj_true (EvalVal.var (x := 31) (v := v31)
              (by simp [ρ31, v31]))) ?_
            let ρ33 := ρ31.extend 33 .unit
            change EvalVal _ ρ33 _
            have hv0_33 : EvalVal (.var 0) ρ33 v0 :=
              EvalVal.var (by simp [ρ33, ρ31, ρ30, ρt, ρs, v0])
            have hv2_33 : EvalVal (.var 2) ρ33 p2 :=
              EvalVal.var (by simp [ρ33, ρ31, ρ30, ρt, ρs, p2])
            have hv30_33 : EvalVal (.var 30) ρ33 (encVNode nd') :=
              EvalVal.var (by simp [ρ33, ρ31, ρ30])
            have hcons_out : EvalVal (eConsS tyVertex (.var 30)
                  (.proj true (.proj false (.proj false (.var 0)))))
                ρ33 (encVtgNodes (out ++ [nd'])) := by
              have h1 := evalVal_eConsS (hasType_encVNode nd')
                (fun u hu ↦ by
                  obtain ⟨m, _, rfl⟩ := List.mem_map.mp hu; exact hasType_encVNode m)
                hv30_33 (evalVal_proj_true (evalVal_proj_false (evalVal_proj_false hv0_33)))
              simpa [encVtgNodes_eq_ofList] using h1
            have hlen_out : EvalVal (.app (eLenS tyVertex)
                  (.pair (.proj true (.proj true (.var 0)))
                    (.proj true (.proj false (.proj false (.var 0))))))
                ρ33 (ValTree.ofNat out.length) := by
              have h1 := evalVal_eLenS (α := tyVertex) (vs := out.reverse.map encVNode)
                (fun u hu ↦ by
                  obtain ⟨m, _, rfl⟩ := List.mem_map.mp hu; exact hasType_encVNode m)
                (by simpa using hout_le)
                (evalVal_pair' (ValTree.hasType_ofNat b) (hasType_encVtgNodes out)
                  (evalVal_proj_true (evalVal_proj_true hv0_33))
                  (evalVal_proj_true (evalVal_proj_false (evalVal_proj_false hv0_33))))
              simpa using h1
            exact evalVal_pair' (.pair (ValTree.hasType_ofNat (t + 1)) (hty_v rem'))
              (.pair (hasType_encVtgNodes (out ++ [nd'])) (hty_m ((t, out.length) :: rm)))
              (evalVal_pair' (ValTree.hasType_ofNat (t + 1)) (hty_v rem')
                (evalVal_eSuccS (evalVal_proj_true (evalVal_proj_true (evalVal_proj_false hv0_33))))
                (evalVal_proj_false hv2_33))
              (evalVal_pair' (hasType_encVtgNodes (out ++ [nd'])) (hty_m ((t, out.length) :: rm))
                hcons_out
                (hconsM (evalVal_proj_true (evalVal_proj_true (evalVal_proj_false hv0_33)))
                  hlen_out
                  (evalVal_proj_false (evalVal_proj_false (evalVal_proj_false hv0_33)))))
        · simp only [hin, ↓reduceIte]
          refine evalVal_case_false (by simpa [hin, ValTree.ofBool_eq] using hmem) ?_
          let ρf := ρs.extend 4 .unit
          change EvalVal _ ρf _
          have hv0f : EvalVal (.var 0) ρf v0 := EvalVal.var (by simp [ρf, ρs, v0])
          have hv2f : EvalVal (.var 2) ρf p2 := EvalVal.var (by simp [ρf, ρs, p2])
          exact evalVal_pair' (.pair (ValTree.hasType_ofNat (t + 1)) (hty_v rem'))
            (.pair (hasType_encVtgNodes out) (hty_m rm))
            (evalVal_pair' (ValTree.hasType_ofNat (t + 1)) (hty_v rem')
              (evalVal_eSuccS (evalVal_proj_true (evalVal_proj_true (evalVal_proj_false hv0f))))
              (evalVal_proj_false hv2f))
            (evalVal_pair' (hasType_encVtgNodes out) (hty_m rm)
              (evalVal_proj_true (evalVal_proj_false (evalVal_proj_false hv0f)))
              (evalVal_proj_false (evalVal_proj_false (evalVal_proj_false hv0f))))
      · have heq := hashConsStepFun_iter_eq reach t 0 H.nodes [] []
          (by simp only [Heap.len_eq_length] at ht_lt; omega)
        have hst1 := (hashConsStepFun_inv H hr hreach H.len (le_refl _)).1
        rw [heq] at hs
        rw [hs] at hst1
        have hrem_nil : rem = [] := by
          have := (Prod.mk.inj hst1).2
          simpa [Heap.len_eq_length] using this
        subst hrem_nil
        refine evalVal_case_true (.destrS (evalVal_proj_false (evalVal_proj_true
          (evalVal_proj_false (EvalVal.var (x := 0) (v := v0) (by simp [v0]))))))
          (evalVal_proj_false (EvalVal.var (x := 0) (v := v0) (by simp [v0])))
    · have hv0 : EvalVal (.var 0) ρ0 arg0 := EvalVal.var (by simp [ρ0, arg0])
      have hrev_ev : EvalVal (.app (eRevS tyVertex)
            (.pair (.proj true (.var 0)) (.proj true (.proj false (.var 0)))))
          ρ0 (ValTree.ofList tyVertex (H.nodes.map encVNode)) := by
        have h1 : EvalVal (.app (eRevS tyVertex)
            (.pair (.proj true (.var 0)) (.proj true (.proj false (.var 0)))))
            ρ0 (ValTree.ofList tyVertex (H.nodes.reverse.map encVNode).reverse) :=
          evalVal_eRevS (fun u hu ↦ by
              obtain ⟨nd, _, rfl⟩ := List.mem_map.mp hu; exact hasType_encVNode nd)
            (by simpa [Heap.len_eq_length] using hlen)
            (evalVal_pair' (ValTree.hasType_ofNat b) (hasType_encVtgNodes H.nodes)
              (evalVal_proj_true hv0) (evalVal_proj_true (evalVal_proj_false hv0)))
        simpa [List.map_reverse] using h1
      exact evalVal_pair' (.pair (ValTree.hasType_ofNat b) (hty_n reach))
        (.pair (.pair (ValTree.hasType_ofNat 0) (hty_v H.nodes))
          (.pair (hasType_encVtgNodes []) (hty_m [])))
        (evalVal_pair' (ValTree.hasType_ofNat b) (hty_n reach)
          (evalVal_proj_true hv0) (evalVal_proj_false (evalVal_proj_false hv0)))
        (evalVal_pair' (.pair (ValTree.hasType_ofNat 0) (hty_v H.nodes))
          (.pair (hasType_encVtgNodes []) (hty_m []))
          (evalVal_pair' (ValTree.hasType_ofNat 0) (hty_v H.nodes) (evalVal_eZeroS ρ0) hrev_ev)
          (evalVal_pair' (hasType_encVtgNodes []) (hty_m [])
            (evalVal_eNilS tyVertex ρ0) (evalVal_eNilS (.prod tyNat tyNat) ρ0)))
  have hres := hashConsStepFun_iter_eq reach b 0 H.nodes [] [] hlen
  have hp := evalVal_proj_true (evalVal_proj_false hiter)
  rw [hres] at hp
  exact hp

/-- Exact `EvalVal` semantics of `eVtgCompressS` on any acyclic heap `H` with root `r < H.len`. -/
theorem evalVal_eVtgCompressS {H : Heap} {r b : ℕ} {e : Expr} {ρ : ValEnv}
    (hr : r < H.len) (hbd : 2 * H.len + 1 ≤ b)
    (hnd_bd : ∀ i (hi : i < H.len), (H.nodes[i]'hi).boundSize ≤ b)
    (he : EvalVal e ρ (.pair tyNat (.prod tyVtg tyNat) (ValTree.ofNat b)
      (.pair tyVtg tyNat (encVtgNodes H.nodes) (ValTree.ofNat r)))) :
    EvalVal (.app eVtgCompressS e) ρ (encVtgNodes (compressNodes H.nodes r)) := by
  let arg0 := ValTree.pair tyNat (.prod tyVtg tyNat) (ValTree.ofNat b)
    (.pair tyVtg tyNat (encVtgNodes H.nodes) (ValTree.ofNat r))
  let ρ0 := ρ.extend 0 arg0
  refine .app he ?_
  change EvalVal _ ρ0 _
  have hv0 : EvalVal (.var 0) ρ0 arg0 := EvalVal.var (by simp [ρ0, arg0])
  have hreach_ev := evalVal_eVtgReachS hbd hv0
  have hty_r : (ValTree.ofList tyNat ((reachNodesList H.nodes r).map ValTree.ofNat)).HasType
      (tyList tyNat) :=
    hasType_ofList fun u hu ↦ by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hu; exact ValTree.hasType_ofNat a
  exact evalVal_eVtgHashConsS hr (mem_reachNodesList_iff H hr)
    (le_trans (reachNodesList_length_le H.nodes r) hbd) (by omega) hnd_bd
    (evalVal_pair' (ValTree.hasType_ofNat b) (.pair (hasType_encVtgNodes H.nodes) hty_r)
      (evalVal_proj_true hv0)
      (evalVal_pair' (hasType_encVtgNodes H.nodes) hty_r
        (evalVal_proj_true (evalVal_proj_false hv0)) hreach_ev))

end Papers.arxiv_2205_10348
