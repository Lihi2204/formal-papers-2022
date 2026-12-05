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

public import Papers.arxiv_2205_10348.VtgGadgets

/-!
# Safe `tyVtg` Indexing, Vertex Lookup, and Address-Shifting Operations

This module builds sequential `RS₁⁻` safe-tier operations on serialized `tyVtg` vertex lists:
indexed vertex fetch (`eVtgGetS`), forward-order linear vertex search (`eVtgLookupIdxS`), and
uniform child-address shifting (`eVtgShiftS`).

## Main definitions
- `eVtgGetS`, `eVtgLookupIdxStep`, `eVtgLookupIdxS`, `findNodeIdx`, `VNode.shiftAddr`,
  `eShiftVertexBody`, `eVtgShiftStep`, `eVtgShiftS`.

## Main results
- `findNodeIdx_spec`, plus sequentiality, `RS₁⁻` typing, and exact `EvalVal` specifications for
  `eVtgGetS`, `eVtgLookupIdxS`, and `eVtgShiftS`.
-/

public section

namespace Papers.arxiv_2205_10348

/-! ### Safe `tyVtg` Indexing, Search, and Address Shifting -/

/-- Clocked safe `tyVtg` vertex fetch `eVtgGetS : tyNat × safe(tyVtg × tyNat) → safe(tyVertex)`.
Given `(b, (L, idx))` where `L = encVtgNodes nodes` and `idx < nodes.length ≤ b`, returns
`encVNode nodes[idx]`. -/
@[expose] def eVtgGetS : Expr :=
  .lam 0 (.app (eNthS tyVertex) (.pair (.proj true (.var 0))
    (.pair (.proj false (.proj false (.var 0)))
      (.app (eRevS tyVertex) (.pair (.proj true (.var 0)) (.proj true (.proj false (.var 0))))))))

/-- `eVtgGetS` has sequential folds after erasure. -/
theorem seq_eVtgGetS : eVtgGetS.eraseRS1.allFoldsSequential = true := by
  simp [eVtgGetS, seq_eNthS, seq_eRevS]

/-- Typing of `eVtgGetS`. -/
theorem hasTypeRS1_eVtgGetS (Γ : Ctx RTy) :
    HasTypeRS1 Γ eVtgGetS
      (.arrow (.prod (.normMu polyNat) (safeTy (.prod tyVtg tyNat))) (safeTy tyVertex)) := by
  have hDom : (RTy.prod (.normMu polyNat) (safeTy (.prod tyVtg tyNat))).isInhabited = true := by
    simp [show (RTy.normMu polyNat).isInhabited = true from isInhabited_tyNat]
  refine .lam hDom ?_
  let Γ₀ := Γ.extend 0 (.prod (.normMu polyNat) (safeTy (.prod tyVtg tyNat)))
  change HasTypeRS1 Γ₀ _ _
  have hp : HasTypeRS1 Γ₀ (.proj false (.var 0))
      (.ground (.prod (safeTy tyVtg) (safeTy tyNat))) :=
    .proj (b := false) (.var (by simp [Γ₀, safeTy_prod]) hDom)
  exact .app (hasTypeRS1_eNthS isInhabited_tyVertex Γ₀)
    (.pair (.proj (b := true) (.var (by simp [Γ₀]) hDom))
      (.pair (.proj (b := false) hp)
        (.app (hasTypeRS1_eRevS isInhabited_tyVertex Γ₀)
          (.pair (.proj (b := true) (.var (by simp [Γ₀]) hDom)) (.proj (b := true) hp)))))

/-- Exact `EvalVal` semantics of `eVtgGetS`. -/
theorem evalVal_eVtgGetS {e : Expr} {ρ : ValEnv} {b idx : ℕ} {nodes : List VNode}
    (hidx : idx < nodes.length) (hbd : nodes.length ≤ b)
    (he : EvalVal e ρ (.pair tyNat (.prod tyVtg tyNat) (ValTree.ofNat b)
      (.pair tyVtg tyNat (encVtgNodes nodes) (ValTree.ofNat idx)))) :
    EvalVal (.app eVtgGetS e) ρ (encVNode (nodes[idx]'hidx)) := by
  let arg0 := ValTree.pair tyNat (.prod tyVtg tyNat) (ValTree.ofNat b)
    (.pair tyVtg tyNat (encVtgNodes nodes) (ValTree.ofNat idx))
  let ρ0 := ρ.extend 0 arg0
  refine .app he ?_
  change EvalVal _ ρ0 _
  have hv0 : EvalVal (.var 0) ρ0 arg0 := EvalVal.var (by simp [ρ0, arg0])
  have hty_fwd : (ValTree.ofList tyVertex (nodes.map encVNode)).HasType tyVtg :=
    hasType_ofList fun u hu ↦ by
      obtain ⟨nd, _, rfl⟩ := List.mem_map.mp hu; exact hasType_encVNode nd
  have hrev_ev : EvalVal (.app (eRevS tyVertex)
        (.pair (.proj true (.var 0)) (.proj true (.proj false (.var 0)))))
      ρ0 (ValTree.ofList tyVertex (nodes.map encVNode)) := by
    have h1 : EvalVal (.app (eRevS tyVertex)
        (.pair (.proj true (.var 0)) (.proj true (.proj false (.var 0)))))
        ρ0 (ValTree.ofList tyVertex (nodes.reverse.map encVNode).reverse) :=
      evalVal_eRevS (fun u hu ↦ by
          obtain ⟨nd, _, rfl⟩ := List.mem_map.mp hu; exact hasType_encVNode nd)
        (by simpa using hbd)
        (evalVal_pair' (ValTree.hasType_ofNat b) (hasType_encVtgNodes nodes)
          (evalVal_proj_true hv0) (evalVal_proj_true (evalVal_proj_false hv0)))
    simpa [List.map_reverse] using h1
  have hnth := evalVal_eNthS (α := tyVertex) (idx := idx) (vs := nodes.map encVNode)
    (fun u hu ↦ by obtain ⟨nd, _, rfl⟩ := List.mem_map.mp hu; exact hasType_encVNode nd)
    (by simpa using hidx) (by omega)
    (evalVal_pair' (ValTree.hasType_ofNat b) (.pair (ValTree.hasType_ofNat idx) hty_fwd)
      (evalVal_proj_true hv0)
      (evalVal_pair' (ValTree.hasType_ofNat idx) hty_fwd
        (evalVal_proj_false (evalVal_proj_false hv0)) hrev_ev))
  simpa using hnth

/-- Step function for finding the address of a vertex in a forward-ordered `tyVtg` list. -/
@[expose] def eVtgLookupIdxStep : Expr :=
  .lam 0
    (.case (.proj true (.proj true (.proj false (.var 0))))
      1 (.proj false (.var 0))
      2 (.case (.destrS (polyList tyVertex) (.proj false (.proj false (.proj false (.var 0)))))
          3 (.proj false (.var 0))
          4 (.case (.app eEqVertexS (.pair (.proj true (.proj true (.var 0)))
                (.pair (.proj false (.proj true (.var 0))) (.proj true (.var 4)))))
              5 (.pair (.pair (eBoolS true) (.proj true (.proj false (.proj false (.var 0)))))
                  (.pair (eSuccS (.proj true (.proj false (.proj false (.var 0)))))
                    (.proj false (.var 4))))
              6 (.pair (.pair (eBoolS false) eZeroS)
                  (.pair (eSuccS (.proj true (.proj false (.proj false (.var 0)))))
                    (.proj false (.var 4)))))))

/-- Clocked safe `tyVtg` vertex search
`eVtgLookupIdxS : tyNat × safe(tyVertex × tyVtg) → safe(tyBool × tyNat)`. -/
@[expose] def eVtgLookupIdxS : Expr :=
  .lam 0 (.proj true (.app (eIterCtxS (.prod (.prod tyBool tyNat) (.prod tyNat tyVtg))
      eVtgLookupIdxStep)
    (.pair (.pair (.proj true (.var 0)) (.proj true (.proj false (.var 0))))
      (.pair (.pair (eBoolS false) eZeroS)
        (.pair eZeroS (.app (eRevS tyVertex)
          (.pair (.proj true (.var 0)) (.proj false (.proj false (.var 0))))))))))

/-- `eVtgLookupIdxS` has sequential folds after erasure. -/
theorem seq_eVtgLookupIdxS : eVtgLookupIdxS.eraseRS1.allFoldsSequential = true := by
  simp [eVtgLookupIdxS, eVtgLookupIdxStep, seq_eEqVertexS, seq_eRevS]

/-- Typing of `eVtgLookupIdxS`. -/
theorem hasTypeRS1_eVtgLookupIdxS (Γ : Ctx RTy) :
    HasTypeRS1 Γ eVtgLookupIdxS
      (.arrow (.prod (.normMu polyNat) (safeTy (.prod tyVertex tyVtg)))
        (safeTy (.prod tyBool tyNat))) := by
  let S := NormTy.prod (.prod tyBool tyNat) (.prod tyNat tyVtg)
  have hS : S.isInhabited = true := by simp [S, NormTy.isInhabited]
  have hstep : ∀ Γ', HasTypeRS1 Γ' eVtgLookupIdxStep
      (.arrow (.prod (.prod (.normMu polyNat) (safeTy tyVertex)) (safeTy S)) (safeTy S)) := by
    intro Γ'
    have hDom : (RTy.prod (.prod (.normMu polyNat) (safeTy tyVertex)) (safeTy S)).isInhabited =
        true := by
      simp [hS, show (RTy.normMu polyNat).isInhabited = true from isInhabited_tyNat]
    refine .lam hDom ?_
    let Γ₀ := Γ'.extend 0 (.prod (.prod (.normMu polyNat) (safeTy tyVertex)) (safeTy S))
    change HasTypeRS1 Γ₀ _ _
    have hs : ∀ Γ'', Γ''.lookup 0 = some (.prod (.prod (.normMu polyNat) (safeTy tyVertex))
          (safeTy S)) →
        HasTypeRS1 Γ'' (.proj false (.var 0))
          (.ground (.prod (.prod (safeTy tyBool) (safeTy tyNat))
            (.prod (safeTy tyNat) (safeTy tyVtg)))) :=
      fun _ h0 ↦ .proj (b := false) (.var h0 hDom)
    refine .case (Or.inr (by simp))
      (.proj (b := true) (.proj (b := true) (hs Γ₀ (by simp [Γ₀]))))
      (hs _ (by simp [Γ₀])) ?_
    let Γ₂ := Γ₀.extend 2 (safeTy .unit)
    change HasTypeRS1 Γ₂ _ _
    have hd : HasTypeRS1 Γ₂ (.destrS (polyList tyVertex)
          (.proj false (.proj false (.proj false (.var 0)))))
        (.ground (.sum (safeTy .unit) (.prod (safeTy tyVertex) (safeTy tyVtg)))) :=
      HasTypeRSExt.destrS (I := primNone) (P := polyList tyVertex)
        (.proj (b := false) (.proj (b := false) (hs Γ₂ (by simp [Γ₂, Γ₀]))))
    refine .case (Or.inr (by simp)) hd (hs _ (by simp [Γ₂, Γ₀])) ?_
    let Γ₄ := Γ₂.extend 4 (.prod (safeTy tyVertex) (safeTy tyVtg))
    change HasTypeRS1 Γ₄ _ _
    have hv4 : ∀ Γ'', Γ''.lookup 4 = some (.prod (safeTy tyVertex) (safeTy tyVtg)) →
        HasTypeRS1 Γ'' (.var 4) (.ground (.prod (safeTy tyVertex) (safeTy tyVtg))) :=
      fun _ h4 ↦ .var h4 (by simp)
    have hc0 : HasTypeRS1 Γ₄ (.proj true (.var 0))
        (.ground (.prod (.normMu polyNat) (safeTy tyVertex))) :=
      .proj (b := true) (.var (by simp [Γ₄, Γ₂, Γ₀]) hDom)
    refine .case (Or.inr (by simp))
      (.app (hasTypeRS1_eEqVertexS Γ₄) (.pair (.proj (b := true) hc0)
        (.pair (.proj (b := false) hc0) (.proj (b := true) (hv4 Γ₄ (by simp [Γ₄])))))) ?_ ?_
    · exact .pair (.pair (hasTypeRS1_eBoolS true _)
        (.proj (b := true) (.proj (b := false) (hs _ (by simp [Γ₄, Γ₂, Γ₀])))))
        (.pair (hasTypeRS1_eSuccS
            (.proj (b := true) (.proj (b := false) (hs _ (by simp [Γ₄, Γ₂, Γ₀])))))
          (.proj (b := false) (hv4 _ (by simp [Γ₄]))))
    · exact .pair (.pair (hasTypeRS1_eBoolS false _) (hasTypeRS1_eZeroS _))
        (.pair (hasTypeRS1_eSuccS
            (.proj (b := true) (.proj (b := false) (hs _ (by simp [Γ₄, Γ₂, Γ₀])))))
          (.proj (b := false) (hv4 _ (by simp [Γ₄]))))
  have hDom : (RTy.prod (.normMu polyNat) (safeTy (.prod tyVertex tyVtg))).isInhabited =
      true := by
    simp [show (RTy.normMu polyNat).isInhabited = true from isInhabited_tyNat]
  refine .lam hDom ?_
  let Γ₀ := Γ.extend 0 (.prod (.normMu polyNat) (safeTy (.prod tyVertex tyVtg)))
  change HasTypeRS1 Γ₀ _ _
  have hp : HasTypeRS1 Γ₀ (.proj false (.var 0))
      (.ground (.prod (safeTy tyVertex) (safeTy tyVtg))) :=
    .proj (b := false) (.var (by simp [Γ₀, safeTy_prod]) hDom)
  have hit : HasTypeRS1 Γ₀ (.app (eIterCtxS S eVtgLookupIdxStep)
      (.pair (.pair (.proj true (.var 0)) (.proj true (.proj false (.var 0))))
        (.pair (.pair (eBoolS false) eZeroS)
          (.pair eZeroS (.app (eRevS tyVertex)
            (.pair (.proj true (.var 0)) (.proj false (.proj false (.var 0)))))))))
      (.ground (safeTy S)) :=
    .app (hasTypeRS1_eIterCtxS isInhabited_tyVertex hS hstep Γ₀)
      (.pair (.pair (.proj (b := true) (.var (by simp [Γ₀]) hDom)) (.proj (b := true) hp))
        (.pair (.pair (hasTypeRS1_eBoolS false Γ₀) (hasTypeRS1_eZeroS Γ₀))
          (.pair (hasTypeRS1_eZeroS Γ₀) (.app (hasTypeRS1_eRevS isInhabited_tyVertex Γ₀)
            (.pair (.proj (b := true) (.var (by simp [Γ₀]) hDom)) (.proj (b := false) hp))))))
  exact .proj (b := true) (γ₁ := safeTy (.prod tyBool tyNat))
    (γ₂ := safeTy (.prod tyNat tyVtg)) hit

/-- Pure index-search specification matching `eVtgLookupIdxS`. -/
@[expose] def findNodeIdx (nd : VNode) : ℕ → List VNode → Option ℕ
  | _, [] => none
  | idx, x :: xs => if nd = x then some idx else findNodeIdx nd (idx + 1) xs

/-- Correctness of `findNodeIdx`. -/
theorem findNodeIdx_spec {nd : VNode} : ∀ {idx : ℕ} {xs : List VNode},
    (∀ j, findNodeIdx nd idx xs = some j →
      ∃ h : j - idx < xs.length, idx ≤ j ∧ xs[j - idx]'h = nd) ∧
    (findNodeIdx nd idx xs = none → nd ∉ xs)
  | _, [] => ⟨fun _ h ↦ by simp [findNodeIdx] at h, fun _ ↦ by simp⟩
  | idx, x :: xs => by
    refine ⟨fun j hj ↦ ?_, fun hnone ↦ ?_⟩
    · simp only [findNodeIdx] at hj
      split_ifs at hj with heq
      · injection hj with hj'; subst hj'
        exact ⟨by simp, le_refl _, by simp [heq]⟩
      · obtain ⟨h1, h2, h3⟩ := (findNodeIdx_spec (nd := nd) (idx := idx + 1) (xs := xs)).1 j hj
        refine ⟨by simp; omega, by omega, ?_⟩
        have hget : (x :: xs)[j - idx]'(by simp; omega) = xs[j - (idx + 1)]'h1 := by
          have hsub : j - idx = (j - (idx + 1)) + 1 := by omega
          simp [hsub]
        rw [hget]; exact h3
    · simp only [findNodeIdx] at hnone
      split_ifs at hnone with heq
      have hnot := (findNodeIdx_spec (nd := nd) (idx := idx + 1) (xs := xs)).2 hnone
      simp [heq, hnot]

private def lookupIdxStepFun (u : VNode) :
    ((Bool × ℕ) × (ℕ × List VNode)) → ((Bool × ℕ) × (ℕ × List VNode))
  | ((true, r), st) => ((true, r), st)
  | ((false, r), (idx, [])) => ((false, r), (idx, []))
  | ((false, _), (idx, x :: xs)) =>
    if u = x then ((true, idx), (idx + 1, xs)) else ((false, 0), (idx + 1, xs))

private theorem lookupIdxStepFun_iter (u : VNode) :
    ∀ (k idx : ℕ) (xs : List VNode), xs.length ≤ k →
      ((lookupIdxStepFun u)^[k] ((false, 0), (idx, xs))).1 =
        match findNodeIdx u idx xs with
        | some j => (true, j)
        | none => (false, 0)
  | 0, _, [], _ => by simp [findNodeIdx]
  | 0, _, _ :: _, h => by simp at h
  | k + 1, idx, [], _ => by
    simp only [Function.iterate_succ_apply, lookupIdxStepFun, findNodeIdx]
    clear ‹_›
    induction k with
    | zero => rfl
    | succ k ih => simpa [Function.iterate_succ_apply, lookupIdxStepFun] using ih
  | k + 1, idx, x :: xs, h => by
    simp only [Function.iterate_succ_apply, lookupIdxStepFun, findNodeIdx]
    split_ifs with heq
    · clear h heq
      induction k with
      | zero => rfl
      | succ k ih => simpa [Function.iterate_succ_apply, lookupIdxStepFun] using ih
    · exact lookupIdxStepFun_iter u k (idx + 1) xs (by simp at h; omega)

/-- Exact `EvalVal` semantics of `eVtgLookupIdxS`. -/
theorem evalVal_eVtgLookupIdxS {e : Expr} {ρ : ValEnv} {b : ℕ} {u : VNode} {nodes : List VNode}
    (hu : u.boundSize ≤ b) (hlen : nodes.length ≤ b)
    (he : EvalVal e ρ (.pair tyNat (.prod tyVertex tyVtg) (ValTree.ofNat b)
      (.pair tyVertex tyVtg (encVNode u) (encVtgNodes nodes)))) :
    EvalVal (.app eVtgLookupIdxS e) ρ
      (match findNodeIdx u 0 nodes with
      | some j => .pair tyBool tyNat (ValTree.ofBool true) (ValTree.ofNat j)
      | none => .pair tyBool tyNat (ValTree.ofBool false) (ValTree.ofNat 0)) := by
  let S := NormTy.prod (.prod tyBool tyNat) (.prod tyNat tyVtg)
  let F : ℕ → ValTree := fun t ↦
    let st := (lookupIdxStepFun u)^[t] ((false, 0), (0, nodes))
    .pair (.prod tyBool tyNat) (.prod tyNat tyVtg)
      (.pair tyBool tyNat (ValTree.ofBool st.1.1) (ValTree.ofNat st.1.2))
      (.pair tyNat tyVtg (ValTree.ofNat st.2.1) (ValTree.ofList tyVertex (st.2.2.map encVNode)))
  have hty_list : ∀ l : List VNode, (ValTree.ofList tyVertex (l.map encVNode)).HasType tyVtg :=
    fun l ↦ hasType_ofList fun v hv ↦ by
      obtain ⟨nd, _, rfl⟩ := List.mem_map.mp hv; exact hasType_encVNode nd
  refine .app he ?_
  let arg0 := ValTree.pair tyNat (.prod tyVertex tyVtg) (ValTree.ofNat b)
    (.pair tyVertex tyVtg (encVNode u) (encVtgNodes nodes))
  let ρ0 := ρ.extend 0 arg0
  change EvalVal _ ρ0 _
  have hiter : EvalVal (.app (eIterCtxS S eVtgLookupIdxStep)
        (.pair (.pair (.proj true (.var 0)) (.proj true (.proj false (.var 0))))
          (.pair (.pair (eBoolS false) eZeroS)
            (.pair eZeroS (.app (eRevS tyVertex)
              (.pair (.proj true (.var 0)) (.proj false (.proj false (.var 0)))))))))
      ρ0 (F b) := by
    refine evalVal_eIterCtxS (C := tyVertex) (S := S) (b := b) (cV := encVNode u) (F := F)
      (hasType_encVNode u)
      (fun t _ ↦ .pair (.pair (hasType_ofBool _) (ValTree.hasType_ofNat _))
        (.pair (ValTree.hasType_ofNat _) (hty_list _))) ?_ ?_
    · intro t _ e' ρ' he'
      refine .app he' ?_
      rcases hs : (lookupIdxStepFun u)^[t] ((false, 0), (0, nodes)) with
        ⟨⟨fl, r⟩, ⟨idx, rem⟩⟩
      have hFt : F t = .pair (.prod tyBool tyNat) (.prod tyNat tyVtg)
          (.pair tyBool tyNat (ValTree.ofBool fl) (ValTree.ofNat r))
          (.pair tyNat tyVtg (ValTree.ofNat idx) (ValTree.ofList tyVertex (rem.map encVNode))) := by
        simp [F, hs]
      have hFt1 : F (t + 1) =
          let st := lookupIdxStepFun u ((fl, r), (idx, rem))
          .pair (.prod tyBool tyNat) (.prod tyNat tyVtg)
            (.pair tyBool tyNat (ValTree.ofBool st.1.1) (ValTree.ofNat st.1.2))
            (.pair tyNat tyVtg (ValTree.ofNat st.2.1)
              (ValTree.ofList tyVertex (st.2.2.map encVNode))) := by
        simp [F, Function.iterate_succ_apply', hs]
      rw [hFt] at *; rw [hFt1]
      let v0 := ValTree.pair (.prod tyNat tyVertex) S
        (.pair tyNat tyVertex (ValTree.ofNat b) (encVNode u))
        (.pair (.prod tyBool tyNat) (.prod tyNat tyVtg)
          (.pair tyBool tyNat (ValTree.ofBool fl) (ValTree.ofNat r))
          (.pair tyNat tyVtg (ValTree.ofNat idx) (ValTree.ofList tyVertex (rem.map encVNode))))
      cases fl with
      | true =>
        refine evalVal_case_true (evalVal_proj_true (evalVal_proj_true (evalVal_proj_false
          (EvalVal.var (x := 0) (v := v0) (by simp [v0])))))
          (evalVal_proj_false (EvalVal.var (x := 0) (v := v0) (by simp [v0])))
      | false =>
        refine evalVal_case_false (evalVal_proj_true (evalVal_proj_true (evalVal_proj_false
          (EvalVal.var (x := 0) (v := v0) (by simp [v0]))))) ?_
        cases rem with
        | nil =>
          refine evalVal_case_true (.destrS (evalVal_proj_false (evalVal_proj_false
            (evalVal_proj_false (EvalVal.var (x := 0) (v := v0) (by simp [v0]))))))
            (evalVal_proj_false (EvalVal.var (x := 0) (v := v0) (by simp [v0])))
        | cons nd rem' =>
          refine evalVal_case_false (.destrS (evalVal_proj_false (evalVal_proj_false
            (evalVal_proj_false (EvalVal.var (x := 0) (v := v0) (by simp [v0])))))) ?_
          let p4 := ValTree.pair tyVertex tyVtg (encVNode nd)
            (ValTree.ofList tyVertex (rem'.map encVNode))
          let ρs := ((ρ'.extend 0 v0).extend 2 .unit).extend 4 p4
          change EvalVal _ ρs _
          have hv0s : EvalVal (.var 0) ρs v0 := EvalVal.var (by simp [ρs, v0])
          have hv4s : EvalVal (.var 4) ρs p4 := EvalVal.var (by simp [ρs, p4])
          have heq : EvalVal (.app eEqVertexS (.pair (.proj true (.proj true (.var 0)))
                (.pair (.proj false (.proj true (.var 0))) (.proj true (.var 4))))) ρs
              (ValTree.ofBool (decide (u = nd))) :=
            evalVal_eEqVertexS hu
              (evalVal_pair' (ValTree.hasType_ofNat b)
                (.pair (hasType_encVNode u) (hasType_encVNode nd))
                (evalVal_proj_true (evalVal_proj_true hv0s))
                (evalVal_pair' (hasType_encVNode u) (hasType_encVNode nd)
                  (evalVal_proj_false (evalVal_proj_true hv0s)) (evalVal_proj_true hv4s)))
          have htail : ∀ ρ'', ρ''.lookup 0 = some v0 → ρ''.lookup 4 = some p4 →
              EvalVal (.pair (eSuccS (.proj true (.proj false (.proj false (.var 0)))))
                (.proj false (.var 4))) ρ''
                (.pair tyNat tyVtg (ValTree.ofNat (idx + 1))
                  (ValTree.ofList tyVertex (rem'.map encVNode))) := fun _ h0 h4 ↦
            evalVal_pair' (ValTree.hasType_ofNat (idx + 1)) (hty_list rem')
              (evalVal_eSuccS (evalVal_proj_true (evalVal_proj_false
                (evalVal_proj_false (.var h0)))))
              (evalVal_proj_false (.var h4))
          by_cases hund : u = nd
          · simp only [lookupIdxStepFun, hund, ↓reduceIte]
            refine evalVal_case_true (by simpa [hund, ValTree.ofBool_eq] using heq) ?_
            let ρt := ρs.extend 5 .unit
            change EvalVal _ ρt _
            have hv0t : EvalVal (.var 0) ρt v0 := EvalVal.var (by simp [ρt, ρs, v0])
            exact evalVal_pair' (.pair (hasType_ofBool true) (ValTree.hasType_ofNat idx))
              (.pair (ValTree.hasType_ofNat (idx + 1)) (hty_list rem'))
              (evalVal_pair' (hasType_ofBool true) (ValTree.hasType_ofNat idx)
                (evalVal_eBoolS true ρt)
                (evalVal_proj_true (evalVal_proj_false (evalVal_proj_false hv0t))))
              (htail ρt (by simp [ρt, ρs, v0]) (by simp [ρt, ρs, p4]))
          · simp only [lookupIdxStepFun, hund, ↓reduceIte]
            refine evalVal_case_false (by simpa [hund, ValTree.ofBool_eq] using heq) ?_
            let ρf := ρs.extend 6 .unit
            change EvalVal _ ρf _
            exact evalVal_pair' (.pair (hasType_ofBool false) (ValTree.hasType_ofNat 0))
              (.pair (ValTree.hasType_ofNat (idx + 1)) (hty_list rem'))
              (evalVal_pair' (hasType_ofBool false) (ValTree.hasType_ofNat 0)
                (evalVal_eBoolS false ρf) (evalVal_eZeroS ρf))
              (htail ρf (by simp [ρf, ρs, v0]) (by simp [ρf, ρs, p4]))
    · have hv0 : EvalVal (.var 0) ρ0 arg0 := EvalVal.var (by simp [ρ0, arg0])
      have hc1 : EvalVal (.pair (.proj true (.var 0)) (.proj true (.proj false (.var 0))))
          ρ0 (.pair tyNat tyVertex (ValTree.ofNat b) (encVNode u)) :=
        evalVal_pair' (ValTree.hasType_ofNat b) (hasType_encVNode u)
          (evalVal_proj_true hv0) (evalVal_proj_true (evalVal_proj_false hv0))
      have hrev_ev : EvalVal (.app (eRevS tyVertex)
            (.pair (.proj true (.var 0)) (.proj false (.proj false (.var 0)))))
          ρ0 (ValTree.ofList tyVertex (nodes.map encVNode)) := by
        have h1 : EvalVal (.app (eRevS tyVertex)
            (.pair (.proj true (.var 0)) (.proj false (.proj false (.var 0)))))
            ρ0 (ValTree.ofList tyVertex (nodes.reverse.map encVNode).reverse) :=
          evalVal_eRevS (fun v hv ↦ by
              obtain ⟨nd, _, rfl⟩ := List.mem_map.mp hv; exact hasType_encVNode nd)
            (by simpa using hlen)
            (evalVal_pair' (ValTree.hasType_ofNat b) (hasType_encVtgNodes nodes)
              (evalVal_proj_true hv0) (evalVal_proj_false (evalVal_proj_false hv0)))
        simpa [List.map_reverse] using h1
      have hs0 : EvalVal (.pair (.pair (eBoolS false) eZeroS)
            (.pair eZeroS (.app (eRevS tyVertex)
              (.pair (.proj true (.var 0)) (.proj false (.proj false (.var 0)))))))
          ρ0 (F 0) :=
        evalVal_pair' (.pair (hasType_ofBool false) (ValTree.hasType_ofNat 0))
          (.pair (ValTree.hasType_ofNat 0) (hty_list nodes))
          (evalVal_pair' (hasType_ofBool false) (ValTree.hasType_ofNat 0)
            (evalVal_eBoolS false ρ0) (evalVal_eZeroS ρ0))
          (evalVal_pair' (ValTree.hasType_ofNat 0) (hty_list nodes) (evalVal_eZeroS ρ0) hrev_ev)
      exact evalVal_pair' (.pair (ValTree.hasType_ofNat b) (hasType_encVNode u))
        (.pair (.pair (hasType_ofBool false) (ValTree.hasType_ofNat 0))
          (.pair (ValTree.hasType_ofNat 0) (hty_list nodes))) hc1 hs0
  have hres := lookupIdxStepFun_iter u b 0 nodes hlen
  have hp := evalVal_proj_true hiter
  rw [hres] at hp
  cases hf : findNodeIdx u 0 nodes with
  | none => simpa [hf] using hp
  | some j => simpa [hf] using hp

/-- Shift all child addresses inside a `VNode` by `+ δ`. -/
@[expose] def VNode.shiftAddr (δ : ℕ) : VNode → VNode
  | .unit => .unit
  | .inj b t₁ t₂ c => .inj b t₁ t₂ (c + δ)
  | .pair t₁ t₂ c₁ c₂ => .pair t₁ t₂ (c₁ + δ) (c₂ + δ)
  | .constr P c => .constr P (c + δ)

/-- Helper expression shifting a single `tyVertex` by `δ = .proj false (.proj true (.var 0))`
under clock `b = .proj true (.proj true (.var 0))`. -/
@[expose] def eShiftVertexBody (vExpr : Expr) : Expr :=
  let bE := Expr.proj true (.proj true (.var 0))
  let dE := Expr.proj false (.proj true (.var 0))
  .case (.destrS (.const tyVertexBody) vExpr)
    10 eVertUnitS
    11 (.case (.var 11)
      12 (eVertInj1S (.proj true (.var 12))
        (.app eAddNatS (.pair bE (.pair (.proj false (.var 12)) dE))))
      13 (.case (.var 13)
        14 (eVertInj2S (.proj true (.var 14))
          (.app eAddNatS (.pair bE (.pair (.proj false (.var 14)) dE))))
        15 (.case (.var 15)
          16 (eVertPairS (.proj true (.var 16))
            (.app eAddNatS (.pair bE (.pair (.proj true (.proj false (.var 16))) dE)))
            (.app eAddNatS (.pair bE (.pair (.proj false (.proj false (.var 16))) dE))))
          17 (eVertMuS (.proj true (.var 17))
            (.app eAddNatS (.pair bE (.pair (.proj false (.var 17)) dE)))))))

/-- Step function for clocked safe `tyVtg` address shifting. -/
@[expose] def eVtgShiftStep : Expr :=
  .lam 0 (.case (.destrS (polyList tyVertex) (.proj true (.proj false (.var 0))))
    1 (.proj false (.var 0))
    2 (.pair (.proj false (.var 2))
        (eConsS tyVertex (eShiftVertexBody (.proj true (.var 2)))
          (.proj false (.proj false (.var 0))))))

/-- Clocked safe `tyVtg` address shifter
`eVtgShiftS : tyNat × safe(tyNat × tyVtg) → safe(tyVtg)`.
Adds `δ` to every child address in `L` while preserving reverse topological order. -/
@[expose] def eVtgShiftS : Expr :=
  .lam 0 (.app (eRevS tyVertex) (.pair (.proj true (.var 0))
    (.proj false (.app (eIterCtxS (.prod tyVtg tyVtg) eVtgShiftStep)
      (.pair (.pair (.proj true (.var 0)) (.proj true (.proj false (.var 0))))
        (.pair (.proj false (.proj false (.var 0))) (eNilS tyVertex)))))))

/-- `eVtgShiftS` has sequential folds after erasure. -/
theorem seq_eVtgShiftS : eVtgShiftS.eraseRS1.allFoldsSequential = true := by
  simp [eVtgShiftS, eVtgShiftStep, eShiftVertexBody, seq_eAddNatS, seq_eRevS]

/-- Typing of `eVtgShiftS`. -/
theorem hasTypeRS1_eVtgShiftS (Γ : Ctx RTy) :
    HasTypeRS1 Γ eVtgShiftS
      (.arrow (.prod (.normMu polyNat) (safeTy (.prod tyNat tyVtg))) (safeTy tyVtg)) := by
  let S := NormTy.prod tyVtg tyVtg
  have hS : S.isInhabited = true := by simp [S, NormTy.isInhabited]
  have hstep : ∀ Γ', HasTypeRS1 Γ' eVtgShiftStep
      (.arrow (.prod (.prod (.normMu polyNat) (safeTy tyNat)) (safeTy S)) (safeTy S)) := by
    intro Γ'
    have hDom : (RTy.prod (.prod (.normMu polyNat) (safeTy tyNat)) (safeTy S)).isInhabited =
        true := by
      simp [hS, show (RTy.normMu polyNat).isInhabited = true from isInhabited_tyNat]
    refine .lam hDom ?_
    let Γ₀ := Γ'.extend 0 (.prod (.prod (.normMu polyNat) (safeTy tyNat)) (safeTy S))
    change HasTypeRS1 Γ₀ _ _
    have hs : ∀ Γ'', Γ''.lookup 0 = some (.prod (.prod (.normMu polyNat) (safeTy tyNat))
          (safeTy S)) →
        HasTypeRS1 Γ'' (.proj false (.var 0)) (.ground (.prod (safeTy tyVtg) (safeTy tyVtg))) :=
      fun _ h0 ↦ .proj (b := false) (.var h0 hDom)
    have hc0 : ∀ Γ'', Γ''.lookup 0 = some (.prod (.prod (.normMu polyNat) (safeTy tyNat))
          (safeTy S)) →
        HasTypeRS1 Γ'' (.proj true (.var 0)) (.ground (.prod (.normMu polyNat) (safeTy tyNat))) :=
      fun _ h0 ↦ .proj (b := true) (.var h0 hDom)
    have hd : HasTypeRS1 Γ₀ (.destrS (polyList tyVertex) (.proj true (.proj false (.var 0))))
        (.ground (.sum (safeTy .unit) (.prod (safeTy tyVertex) (safeTy tyVtg)))) :=
      HasTypeRSExt.destrS (I := primNone) (P := polyList tyVertex)
        (.proj (b := true) (hs Γ₀ (by simp [Γ₀])))
    refine .case (Or.inr (by simp)) hd (hs _ (by simp [Γ₀])) ?_
    let Γ₂ := Γ₀.extend 2 (.prod (safeTy tyVertex) (safeTy tyVtg))
    change HasTypeRS1 Γ₂ _ _
    have hv2 : HasTypeRS1 Γ₂ (.var 2) (.ground (.prod (safeTy tyVertex) (safeTy tyVtg))) :=
      .var (by simp [Γ₂]) (by simp)
    refine .pair (.proj (b := false) hv2)
      (hasTypeRS1_eConsS isInhabited_tyVertex ?_
        (.proj (b := false) (hs Γ₂ (by simp [Γ₂, Γ₀]))))
    have hdv : HasTypeRS1 Γ₂ (.destrS (.const tyVertexBody) (.proj true (.var 2)))
        (.ground (.sum (safeTy .unit) (safeTy tyVertT1))) :=
      HasTypeRSExt.destrS (I := primNone) (P := .const tyVertexBody) (.proj (b := true) hv2)
    refine .case (Or.inr (by simp)) hdv (hasTypeRS1_eVertUnitS _) ?_
    refine .case (Or.inr (by simp))
      (.var (γ := .sum (safeTy (.prod tyString tyNat)) (safeTy tyVertT2))
        (by simp [tyVertT1_eq, safeTy_sum]) (by simp)) ?_ ?_
    · have h12 : ∀ {Γ'' : Ctx RTy},
          Γ''.lookup 0 = some (.prod (.prod (.normMu polyNat) (safeTy tyNat)) (safeTy S)) →
          Γ''.lookup 12 = some (safeTy (.prod tyString tyNat)) →
          HasTypeRS1 Γ'' (eVertInj1S (.proj true (.var 12))
            (.app eAddNatS (.pair (.proj true (.proj true (.var 0)))
              (.pair (.proj false (.var 12)) (.proj false (.proj true (.var 0)))))))
            (.ground (safeTy tyVertex)) := fun {Γ''} h0 h12 ↦ by
        have hv12 : HasTypeRS1 Γ'' (.var 12) (.ground (.prod (safeTy tyString) (safeTy tyNat))) :=
          .var (by simpa [safeTy_prod] using h12) (by simp)
        exact hasTypeRS1_eVertInj1S (.proj (b := true) hv12)
          (.app (hasTypeRS1_eAddNatS Γ'') (.pair (.proj (b := true) (hc0 Γ'' h0))
            (.pair (.proj (b := false) hv12) (.proj (b := false) (hc0 Γ'' h0)))))
      exact h12 (by simp [Γ₂, Γ₀]) (by simp)
    · refine .case (Or.inr (by simp))
        (.var (γ := .sum (safeTy (.prod tyString tyNat)) (safeTy tyVertT3))
          (by simp [tyVertT2_eq, safeTy_sum]) (by simp)) ?_ ?_
      · have h14 : ∀ {Γ'' : Ctx RTy},
            Γ''.lookup 0 = some (.prod (.prod (.normMu polyNat) (safeTy tyNat)) (safeTy S)) →
            Γ''.lookup 14 = some (safeTy (.prod tyString tyNat)) →
            HasTypeRS1 Γ'' (eVertInj2S (.proj true (.var 14))
              (.app eAddNatS (.pair (.proj true (.proj true (.var 0)))
                (.pair (.proj false (.var 14)) (.proj false (.proj true (.var 0)))))))
              (.ground (safeTy tyVertex)) := fun {Γ''} h0 h14 ↦ by
          have hv14 : HasTypeRS1 Γ'' (.var 14)
              (.ground (.prod (safeTy tyString) (safeTy tyNat))) :=
            .var (by simpa [safeTy_prod] using h14) (by simp)
          exact hasTypeRS1_eVertInj2S (.proj (b := true) hv14)
            (.app (hasTypeRS1_eAddNatS Γ'') (.pair (.proj (b := true) (hc0 Γ'' h0))
              (.pair (.proj (b := false) hv14) (.proj (b := false) (hc0 Γ'' h0)))))
        exact h14 (by simp [Γ₂, Γ₀]) (by simp)
      · refine .case (Or.inr (by simp))
          (.var (γ := .sum (safeTy (.prod tyString (.prod tyNat tyNat)))
            (safeTy (.prod tyString tyNat)))
            (by simp [tyVertT3_eq, safeTy_sum]) (by simp)) ?_ ?_
        · have h16 : ∀ {Γ'' : Ctx RTy},
              Γ''.lookup 0 = some (.prod (.prod (.normMu polyNat) (safeTy tyNat)) (safeTy S)) →
              Γ''.lookup 16 = some (safeTy (.prod tyString (.prod tyNat tyNat))) →
              HasTypeRS1 Γ'' (eVertPairS (.proj true (.var 16))
                (.app eAddNatS (.pair (.proj true (.proj true (.var 0)))
                  (.pair (.proj true (.proj false (.var 16)))
                    (.proj false (.proj true (.var 0))))))
                (.app eAddNatS (.pair (.proj true (.proj true (.var 0)))
                  (.pair (.proj false (.proj false (.var 16)))
                    (.proj false (.proj true (.var 0)))))))
                (.ground (safeTy tyVertex)) := fun {Γ''} h0 h16 ↦ by
            have hv16 : HasTypeRS1 Γ'' (.var 16)
                (.ground (.prod (safeTy tyString) (.prod (safeTy tyNat) (safeTy tyNat)))) :=
              .var (by simpa [safeTy_prod] using h16) (by simp)
            exact hasTypeRS1_eVertPairS (.proj (b := true) hv16)
              (.app (hasTypeRS1_eAddNatS Γ'') (.pair (.proj (b := true) (hc0 Γ'' h0))
                (.pair (.proj (b := true) (.proj (b := false) hv16))
                  (.proj (b := false) (hc0 Γ'' h0)))))
              (.app (hasTypeRS1_eAddNatS Γ'') (.pair (.proj (b := true) (hc0 Γ'' h0))
                (.pair (.proj (b := false) (.proj (b := false) hv16))
                  (.proj (b := false) (hc0 Γ'' h0)))))
          exact h16 (by simp [Γ₂, Γ₀]) (by simp)
        · have h17 : ∀ {Γ'' : Ctx RTy},
              Γ''.lookup 0 = some (.prod (.prod (.normMu polyNat) (safeTy tyNat)) (safeTy S)) →
              Γ''.lookup 17 = some (safeTy (.prod tyString tyNat)) →
              HasTypeRS1 Γ'' (eVertMuS (.proj true (.var 17))
                (.app eAddNatS (.pair (.proj true (.proj true (.var 0)))
                  (.pair (.proj false (.var 17)) (.proj false (.proj true (.var 0)))))))
                (.ground (safeTy tyVertex)) := fun {Γ''} h0 h17 ↦ by
            have hv17 : HasTypeRS1 Γ'' (.var 17)
                (.ground (.prod (safeTy tyString) (safeTy tyNat))) :=
              .var (by simpa [safeTy_prod] using h17) (by simp)
            exact hasTypeRS1_eVertMuS (.proj (b := true) hv17)
              (.app (hasTypeRS1_eAddNatS Γ'') (.pair (.proj (b := true) (hc0 Γ'' h0))
                (.pair (.proj (b := false) hv17) (.proj (b := false) (hc0 Γ'' h0)))))
          exact h17 (by simp [Γ₂, Γ₀]) (by simp)
  have hDom : (RTy.prod (.normMu polyNat) (safeTy (.prod tyNat tyVtg))).isInhabited = true := by
    simp [show (RTy.normMu polyNat).isInhabited = true from isInhabited_tyNat]
  refine .lam hDom ?_
  let Γ₀ := Γ.extend 0 (.prod (.normMu polyNat) (safeTy (.prod tyNat tyVtg)))
  change HasTypeRS1 Γ₀ _ _
  have hp : HasTypeRS1 Γ₀ (.proj false (.var 0))
      (.ground (.prod (safeTy tyNat) (safeTy tyVtg))) :=
    .proj (b := false) (.var (by simp [Γ₀, safeTy_prod]) hDom)
  exact .app (hasTypeRS1_eRevS isInhabited_tyVertex Γ₀)
    (.pair (.proj (b := true) (.var (by simp [Γ₀]) hDom))
      (.proj (b := false) (γ₁ := safeTy tyVtg) (γ₂ := safeTy tyVtg)
        (.app (hasTypeRS1_eIterCtxS isInhabited_tyNat hS hstep Γ₀)
          (.pair (.pair (.proj (b := true) (.var (by simp [Γ₀]) hDom)) (.proj (b := true) hp))
            (.pair (.proj (b := false) hp) (hasTypeRS1_eNilS isInhabited_tyVertex Γ₀))))))

private def shiftStepFun (δ : ℕ) : (List VNode × List VNode) → (List VNode × List VNode)
  | ([], acc) => ([], acc)
  | (nd :: rest, acc) => (rest, nd.shiftAddr δ :: acc)

private theorem shiftStepFun_iter (δ : ℕ) : ∀ (k : ℕ) (xs acc : List VNode),
    xs.length ≤ k →
      ((shiftStepFun δ)^[k] (xs, acc)).2 = (xs.map (VNode.shiftAddr δ)).reverse ++ acc
  | 0, [], acc, _ => by simp
  | 0, _ :: _, _, h => by simp at h
  | k + 1, [], acc, _ => by
    simp only [Function.iterate_succ_apply, shiftStepFun, List.map_nil, List.reverse_nil,
      List.nil_append]
    clear ‹_›
    induction k with
    | zero => rfl
    | succ k ih => simpa [Function.iterate_succ_apply, shiftStepFun] using ih
  | k + 1, nd :: rest, acc, h => by
    simp only [Function.iterate_succ_apply, shiftStepFun, List.map_cons, List.reverse_cons,
      List.append_assoc, List.singleton_append]
    exact shiftStepFun_iter δ k rest (nd.shiftAddr δ :: acc) (by simp at h; omega)

/-- Exact `EvalVal` semantics of `eVtgShiftS`: shifts every child address in `nodes` by `+ δ`
whenever `δ ≤ b` and `nodes.length ≤ b`. -/
theorem evalVal_eVtgShiftS {e : Expr} {ρ : ValEnv} {b δ : ℕ} {nodes : List VNode}
    (hδ : δ ≤ b) (hlen : nodes.length ≤ b)
    (he : EvalVal e ρ (.pair tyNat (.prod tyNat tyVtg) (ValTree.ofNat b)
      (.pair tyNat tyVtg (ValTree.ofNat δ) (encVtgNodes nodes)))) :
    EvalVal (.app eVtgShiftS e) ρ (encVtgNodes (nodes.map (VNode.shiftAddr δ))) := by
  let S := NormTy.prod tyVtg tyVtg
  let F : ℕ → ValTree := fun t ↦
    let st := (shiftStepFun δ)^[t] (nodes.reverse, [])
    .pair tyVtg tyVtg (ValTree.ofList tyVertex (st.1.map encVNode))
      (ValTree.ofList tyVertex (st.2.map encVNode))
  have hty_list : ∀ l : List VNode, (ValTree.ofList tyVertex (l.map encVNode)).HasType tyVtg :=
    fun l ↦ hasType_ofList fun v hv ↦ by
      obtain ⟨nd, _, rfl⟩ := List.mem_map.mp hv; exact hasType_encVNode nd
  refine .app he ?_
  let arg0 := ValTree.pair tyNat (.prod tyNat tyVtg) (ValTree.ofNat b)
    (.pair tyNat tyVtg (ValTree.ofNat δ) (encVtgNodes nodes))
  let ρ0 := ρ.extend 0 arg0
  change EvalVal _ ρ0 _
  have hiter : EvalVal (.app (eIterCtxS S eVtgShiftStep)
        (.pair (.pair (.proj true (.var 0)) (.proj true (.proj false (.var 0))))
          (.pair (.proj false (.proj false (.var 0))) (eNilS tyVertex))))
      ρ0 (F b) := by
    refine evalVal_eIterCtxS (C := tyNat) (S := S) (b := b) (cV := ValTree.ofNat δ) (F := F)
      (ValTree.hasType_ofNat δ) (fun _ _ ↦ .pair (hty_list _) (hty_list _)) ?_ ?_
    · intro t _ e' ρ' he'
      refine .app he' ?_
      rcases hs : (shiftStepFun δ)^[t] (nodes.reverse, []) with ⟨xs, acc⟩
      have hFt : F t = .pair tyVtg tyVtg (ValTree.ofList tyVertex (xs.map encVNode))
          (ValTree.ofList tyVertex (acc.map encVNode)) := by simp [F, hs]
      have hFt1 : F (t + 1) =
          let st := shiftStepFun δ (xs, acc)
          .pair tyVtg tyVtg (ValTree.ofList tyVertex (st.1.map encVNode))
            (ValTree.ofList tyVertex (st.2.map encVNode)) := by
        simp [F, Function.iterate_succ_apply', hs]
      rw [hFt] at *; rw [hFt1]
      let v0 := ValTree.pair (.prod tyNat tyNat) S
        (.pair tyNat tyNat (ValTree.ofNat b) (ValTree.ofNat δ))
        (.pair tyVtg tyVtg (ValTree.ofList tyVertex (xs.map encVNode))
          (ValTree.ofList tyVertex (acc.map encVNode)))
      cases xs with
      | nil =>
        refine evalVal_case_true (.destrS (evalVal_proj_true (evalVal_proj_false
          (EvalVal.var (x := 0) (v := v0) (by simp [v0])))))
          (evalVal_proj_false (EvalVal.var (x := 0) (v := v0) (by simp [v0])))
      | cons nd xs' =>
        refine evalVal_case_false (.destrS (evalVal_proj_true (evalVal_proj_false
          (EvalVal.var (x := 0) (v := v0) (by simp [v0]))))) ?_
        let p2 := ValTree.pair tyVertex tyVtg (encVNode nd)
          (ValTree.ofList tyVertex (xs'.map encVNode))
        let ρs := (ρ'.extend 0 v0).extend 2 p2
        change EvalVal _ ρs _
        have hv0s : EvalVal (.var 0) ρs v0 := EvalVal.var (by simp [ρs, v0])
        have hv2s : EvalVal (.var 2) ρs p2 := EvalVal.var (by simp [ρs, p2])
        have hsh : EvalVal (eShiftVertexBody (.proj true (.var 2))) ρs
            (encVNode (nd.shiftAddr δ)) := by
          have hadd : ∀ {ρ'' : ValEnv} {ea : Expr} {a : ℕ},
              ρ''.lookup 0 = some v0 → EvalVal ea ρ'' (ValTree.ofNat a) →
              EvalVal (.app eAddNatS (.pair (.proj true (.proj true (.var 0)))
                (.pair ea (.proj false (.proj true (.var 0)))))) ρ'' (ValTree.ofNat (a + δ)) :=
            fun {ρ'' ea a} h0 hea ↦ evalVal_eAddNatS hδ
              (evalVal_pair' (ValTree.hasType_ofNat b)
                (.pair (ValTree.hasType_ofNat a) (ValTree.hasType_ofNat δ))
                (evalVal_proj_true (evalVal_proj_true (.var h0)))
                (evalVal_pair' (ValTree.hasType_ofNat a) (ValTree.hasType_ofNat δ)
                  hea (evalVal_proj_false (evalVal_proj_true (.var h0)))))
          cases nd with
          | unit =>
            exact evalVal_case_true (.destrS (evalVal_proj_true hv2s)) (evalVal_eVertUnitS _)
          | inj b₁ t₁ t₂ c =>
            cases b₁ with
            | true =>
              refine evalVal_case_false (.destrS (evalVal_proj_true hv2s)) ?_
              refine evalVal_case_true (.var rfl) ?_
              exact evalVal_eVertInj1S (evalVal_proj_true (.var rfl))
                (hadd (by simp [ρs, v0]) (evalVal_proj_false (.var rfl)))
            | false =>
              refine evalVal_case_false (.destrS (evalVal_proj_true hv2s)) ?_
              refine evalVal_case_false (.var rfl) ?_
              refine evalVal_case_true (.var rfl) ?_
              exact evalVal_eVertInj2S (evalVal_proj_true (.var rfl))
                (hadd (by simp [ρs, v0]) (evalVal_proj_false (.var rfl)))
          | pair t₁ t₂ c₁ c₂ =>
            refine evalVal_case_false (.destrS (evalVal_proj_true hv2s)) ?_
            refine evalVal_case_false (.var rfl) ?_
            refine evalVal_case_false (.var rfl) ?_
            refine evalVal_case_true (.var rfl) ?_
            exact evalVal_eVertPairS (evalVal_proj_true (.var rfl))
              (hadd (by simp [ρs, v0]) (evalVal_proj_true (evalVal_proj_false (.var rfl))))
              (hadd (by simp [ρs, v0]) (evalVal_proj_false (evalVal_proj_false (.var rfl))))
          | constr P c =>
            refine evalVal_case_false (.destrS (evalVal_proj_true hv2s)) ?_
            refine evalVal_case_false (.var rfl) ?_
            refine evalVal_case_false (.var rfl) ?_
            refine evalVal_case_false (.var rfl) ?_
            exact evalVal_eVertMuS (evalVal_proj_true (.var rfl))
              (hadd (by simp [ρs, v0]) (evalVal_proj_false (.var rfl)))
        have hcons := evalVal_eConsS (hasType_encVNode (nd.shiftAddr δ))
          (fun v hv ↦ by obtain ⟨m, _, rfl⟩ := List.mem_map.mp hv; exact hasType_encVNode m)
          hsh (evalVal_proj_false (evalVal_proj_false hv0s))
        exact evalVal_pair' (hty_list xs') (hty_list (nd.shiftAddr δ :: acc))
          (evalVal_proj_false hv2s) hcons
    · have hv0 : EvalVal (.var 0) ρ0 arg0 := EvalVal.var (by simp [ρ0, arg0])
      have hc1 : EvalVal (.pair (.proj true (.var 0)) (.proj true (.proj false (.var 0))))
          ρ0 (.pair tyNat tyNat (ValTree.ofNat b) (ValTree.ofNat δ)) :=
        evalVal_pair' (ValTree.hasType_ofNat b) (ValTree.hasType_ofNat δ)
          (evalVal_proj_true hv0) (evalVal_proj_true (evalVal_proj_false hv0))
      have hs0 : EvalVal (.pair (.proj false (.proj false (.var 0))) (eNilS tyVertex))
          ρ0 (F 0) :=
        evalVal_pair' (hasType_encVtgNodes nodes) (hty_list [])
          (evalVal_proj_false (evalVal_proj_false hv0)) (evalVal_eNilS tyVertex ρ0)
      exact evalVal_pair' (.pair (ValTree.hasType_ofNat b) (ValTree.hasType_ofNat δ))
        (.pair (hasType_encVtgNodes nodes) (hty_list [])) hc1 hs0
  have hsh_res := shiftStepFun_iter δ b nodes.reverse [] (by simpa using hlen)
  simp only [List.append_nil, List.map_reverse, List.reverse_reverse] at hsh_res
  have hpf : EvalVal (.proj false (.app (eIterCtxS S eVtgShiftStep)
        (.pair (.pair (.proj true (.var 0)) (.proj true (.proj false (.var 0))))
          (.pair (.proj false (.proj false (.var 0))) (eNilS tyVertex)))))
      ρ0 (ValTree.ofList tyVertex ((nodes.map (VNode.shiftAddr δ)).map encVNode)) := by
    have hp := evalVal_proj_false hiter
    rw [hsh_res] at hp
    exact hp
  have hv0 : EvalVal (.var 0) ρ0 arg0 := EvalVal.var (by simp [ρ0, arg0])
  have hrev := evalVal_eRevS (α := tyVertex)
    (fun v hv ↦ by obtain ⟨nd, _, rfl⟩ := List.mem_map.mp hv; exact hasType_encVNode nd)
    (by simpa using hlen)
    (evalVal_pair' (ValTree.hasType_ofNat b) (hty_list _) (evalVal_proj_true hv0) hpf)
  simpa [encVtgNodes_eq_ofList, List.map_reverse] using hrev

/-- `VNode.shiftAddr` on `.unit`. -/
@[simp] theorem VNode.shiftAddr_unit (δ : ℕ) : VNode.unit.shiftAddr δ = .unit := rfl
/-- `VNode.shiftAddr` on `.inj`. -/
@[simp] theorem VNode.shiftAddr_inj (δ : ℕ) (b : Bool) (t₁ t₂ : NormTy) (c : ℕ) :
    (VNode.inj b t₁ t₂ c).shiftAddr δ = .inj b t₁ t₂ (c + δ) := rfl
/-- `VNode.shiftAddr` on `.pair`. -/
@[simp] theorem VNode.shiftAddr_pair (δ : ℕ) (t₁ t₂ : NormTy) (c₁ c₂ : ℕ) :
    (VNode.pair t₁ t₂ c₁ c₂).shiftAddr δ = .pair t₁ t₂ (c₁ + δ) (c₂ + δ) := rfl
/-- `VNode.shiftAddr` on `.constr`. -/
@[simp] theorem VNode.shiftAddr_constr (δ : ℕ) (P : PolyF) (c : ℕ) :
    (VNode.constr P c).shiftAddr δ = .constr P (c + δ) := rfl

end Papers.arxiv_2205_10348
