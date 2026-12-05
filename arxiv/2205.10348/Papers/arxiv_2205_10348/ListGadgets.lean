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

public import Papers.arxiv_2205_10348.SeqBridge

/-!
# Sequential `RS₁⁻` Safe List Combinators

Clocked safe-tier `RS₁⁻` list operations built on `eIterCtxS`:
reversal (`eRevS`), concatenation (`eAppendS`), length (`eLenS`), indexing (`eNthS`),
`tyNat` list membership (`eMemNatS`), and `tyNat`-keyed association-list lookup (`eLookupNatS`).

## Main definitions
- `eRevStep`, `eRevS`, `eAppendS`, `eLenStep`, `eLenS`, `eNthStep`, `eNthS`, `eMemNatStep`,
  `eMemNatS`, `eLookupNatStep`, `eLookupNatS`, `encNatAlist`.

## Main results
- Sequentiality, `RS₁⁻` typing, and exact `EvalVal` semantics for all six list combinators.
-/

public section

namespace Papers.arxiv_2205_10348

/-! ### Safe List Reversal and Append -/

/-- Step function moving the head of the left list onto the right list. -/
@[expose] def eRevStep (α : NormTy) : Expr :=
  .lam 0 (.case (.destrS (polyList α) (.proj true (.proj false (.var 0))))
    1 (.proj false (.var 0))
    2 (.pair (.proj false (.var 2))
        (eConsS α (.proj true (.var 2)) (.proj false (.proj false (.var 0))))))

/-- Typing of `eRevStep α`. -/
theorem hasTypeRS1_eRevStep {α : NormTy} (hα : α.isInhabited = true) (Γ : Ctx RTy) :
    HasTypeRS1 Γ (eRevStep α)
      (.arrow (.prod (.prod (.normMu polyNat) (safeTy .unit))
        (safeTy (.prod (tyList α) (tyList α))))
        (safeTy (.prod (tyList α) (tyList α)))) := by
  have hL := isInhabited_tyList hα
  let S := NormTy.prod (tyList α) (tyList α)
  have hS : S.isInhabited = true := by simp [S, NormTy.isInhabited, hL]
  have hDom : (RTy.prod (.prod (.normMu polyNat) (safeTy .unit)) (safeTy S)).isInhabited =
      true := by
    simp [hS,
      show (RTy.normMu polyNat).isInhabited = true from isInhabited_tyNat]
  refine .lam hDom ?_
  let Γ₀ := Γ.extend 0 (.prod (.prod (.normMu polyNat) (safeTy .unit)) (safeTy S))
  change HasTypeRS1 Γ₀ _ _
  have hs : ∀ Γ'', Γ''.lookup 0 = some (.prod (.prod (.normMu polyNat) (safeTy .unit))
        (safeTy S)) →
      HasTypeRS1 Γ'' (.proj false (.var 0))
        (.ground (.prod (safeTy (tyList α)) (safeTy (tyList α)))) :=
    fun _ h0 ↦ .proj (b := false) (.var h0 hDom)
  have hd : HasTypeRS1 Γ₀ (.destrS (polyList α) (.proj true (.proj false (.var 0))))
      (.ground (.sum (safeTy .unit) (.prod (safeTy α) (safeTy (tyList α))))) :=
    HasTypeRSExt.destrS (I := primNone) (P := polyList α)
      (.proj (b := true) (hs Γ₀ (by simp [Γ₀])))
  refine .case (Or.inr (by simp)) hd (hs _ (by simp [Γ₀])) ?_
  let Γ₂ := Γ₀.extend 2 (.prod (safeTy α) (safeTy (tyList α)))
  change HasTypeRS1 Γ₂ _ _
  have hv2 : HasTypeRS1 Γ₂ (.var 2) (.ground (.prod (safeTy α) (safeTy (tyList α)))) :=
    .var (by simp [Γ₂]) (by simp [hα, hL])
  exact .pair (.proj (b := false) hv2)
    (hasTypeRS1_eConsS hα (.proj (b := true) hv2)
      (.proj (b := false) (hs Γ₂ (by simp [Γ₂, Γ₀]))))

/-- Clocked safe list reversal `eRevS α : tyNat × safe(tyList α) → safe(tyList α)`. -/
@[expose] def eRevS (α : NormTy) : Expr :=
  .lam 0 (.proj false (.app (eIterCtxS (.prod (tyList α) (tyList α)) (eRevStep α))
    (.pair (.pair (.proj true (.var 0)) eUnitS)
      (.pair (.proj false (.var 0)) (eNilS α)))))

/-- `eRevS α` has sequential folds after erasure. -/
theorem seq_eRevS (α : NormTy) : (eRevS α).eraseRS1.allFoldsSequential = true := by
  simp [eRevS, eRevStep]

/-- Typing of `eRevS α`. -/
theorem hasTypeRS1_eRevS {α : NormTy} (hα : α.isInhabited = true) (Γ : Ctx RTy) :
    HasTypeRS1 Γ (eRevS α)
      (.arrow (.prod (.normMu polyNat) (safeTy (tyList α))) (safeTy (tyList α))) := by
  have hL := isInhabited_tyList hα
  let S := NormTy.prod (tyList α) (tyList α)
  have hS : S.isInhabited = true := by simp [S, NormTy.isInhabited, hL]
  have hDom : (RTy.prod (.normMu polyNat) (safeTy (tyList α))).isInhabited = true := by
    simp [hL, show (RTy.normMu polyNat).isInhabited = true from isInhabited_tyNat]
  refine .lam hDom ?_
  let Γ₀ := Γ.extend 0 (.prod (.normMu polyNat) (safeTy (tyList α)))
  change HasTypeRS1 Γ₀ _ _
  have hit : HasTypeRS1 Γ₀ (.app (eIterCtxS S (eRevStep α))
      (.pair (.pair (.proj true (.var 0)) eUnitS)
        (.pair (.proj false (.var 0)) (eNilS α)))) (.ground (safeTy S)) :=
    .app (hasTypeRS1_eIterCtxS rfl hS (hasTypeRS1_eRevStep hα) Γ₀)
      (.pair (.pair (.proj (b := true) (.var (by simp [Γ₀]) hDom)) (hasTypeRS1_eUnitS Γ₀))
        (.pair (.proj (b := false) (.var (by simp [Γ₀, tyList_eq_mu, safeTy_mu]) hDom))
          (hasTypeRS1_eNilS hα Γ₀)))
  exact .proj (b := false) (γ₁ := safeTy (tyList α)) (γ₂ := safeTy (tyList α)) hit

private def revStepFun {α : Type*} : (List α × List α) → (List α × List α)
  | ([], acc) => ([], acc)
  | (x :: xs, acc) => (xs, x :: acc)

private theorem revStepFun_iter {α : Type*} : ∀ (k : ℕ) (xs acc : List α),
    xs.length ≤ k → (revStepFun^[k] (xs, acc)).2 = xs.reverse ++ acc
  | 0, [], acc, _ => by simp
  | 0, _ :: _, _, h => by simp at h
  | k + 1, [], acc, _ => by
    simp only [Function.iterate_succ_apply, revStepFun, List.reverse_nil, List.nil_append]
    clear ‹_›
    induction k with
    | zero => rfl
    | succ k ih => simpa [Function.iterate_succ_apply, revStepFun] using ih
  | k + 1, x :: xs, acc, h => by
    simp only [Function.iterate_succ_apply, revStepFun, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    exact revStepFun_iter k xs (x :: acc) (by simp at h; omega)

private theorem revStepFun_mem {α : Type*} {P : α → Prop} :
    ∀ (k : ℕ) (xs acc : List α), (∀ u ∈ xs, P u) → (∀ u ∈ acc, P u) →
      (∀ u ∈ (revStepFun^[k] (xs, acc)).1, P u) ∧
      (∀ u ∈ (revStepFun^[k] (xs, acc)).2, P u)
  | 0, _, _, h1, h2 => ⟨h1, h2⟩
  | k + 1, [], acc, _, h2 => by
    simp only [Function.iterate_succ_apply, revStepFun]
    exact revStepFun_mem k [] acc (fun _ h ↦ nomatch h) h2
  | k + 1, x :: xs, acc, h1, h2 => by
    simp only [Function.iterate_succ_apply, revStepFun]
    exact revStepFun_mem k xs (x :: acc) (fun u hu ↦ h1 u (List.mem_cons_of_mem _ hu))
      (fun u hu ↦ by
        rcases List.mem_cons.mp hu with rfl | hu
        · exact h1 _ List.mem_cons_self
        · exact h2 u hu)

private theorem evalVal_eRevStep {α : NormTy} {e' : Expr} {ρ' : ValEnv} {b : ℕ}
    {xs acc : List ValTree} (hxs : ∀ u ∈ xs, u.HasType α) (hacc : ∀ u ∈ acc, u.HasType α)
    (he' : EvalVal e' ρ' (.pair (.prod tyNat .unit) (.prod (tyList α) (tyList α))
      (.pair tyNat .unit (ValTree.ofNat b) .unit)
      (.pair (tyList α) (tyList α) (ValTree.ofList α xs) (ValTree.ofList α acc)))) :
    EvalVal (.app (eRevStep α) e') ρ'
      (.pair (tyList α) (tyList α)
        (ValTree.ofList α (revStepFun (xs, acc)).1)
        (ValTree.ofList α (revStepFun (xs, acc)).2)) := by
  refine .app he' ?_
  let v0 := ValTree.pair (.prod tyNat .unit) (.prod (tyList α) (tyList α))
    (.pair tyNat .unit (ValTree.ofNat b) .unit)
    (.pair (tyList α) (tyList α) (ValTree.ofList α xs) (ValTree.ofList α acc))
  cases xs with
  | nil =>
    refine .case (b := true) (.destrS (evalVal_proj_true (evalVal_proj_false
      (EvalVal.var (x := 0) (v := v0) (by simp [v0])))))
      (evalVal_proj_false (EvalVal.var (x := 0) (v := v0) (by simp [v0])))
  | cons x xs' =>
    refine .case (b := false) (.destrS (evalVal_proj_true (evalVal_proj_false
      (EvalVal.var (x := 0) (v := v0) (by simp [v0]))))) ?_
    let p2 := ValTree.pair α (tyList α) x (ValTree.ofList α xs')
    let ρs := (ρ'.extend 0 v0).extend 2 p2
    change EvalVal _ ρs _
    have htl_ty : (ValTree.ofList α xs').HasType (tyList α) :=
      hasType_ofList fun u hu ↦ hxs u (List.mem_cons_of_mem _ hu)
    have hcons_ty : (ValTree.ofList α (x :: acc)).HasType (tyList α) :=
      hasType_ofList fun u hu ↦ by
        rcases List.mem_cons.mp hu with rfl | hu
        · exact hxs _ List.mem_cons_self
        · exact hacc u hu
    have hcons := evalVal_eConsS (hxs x List.mem_cons_self) hacc
      (evalVal_proj_true (EvalVal.var (x := 2) (ρ := ρs) (v := p2) (by simp [ρs, p2])))
      (evalVal_proj_false (evalVal_proj_false
        (EvalVal.var (x := 0) (ρ := ρs) (v := v0) (by simp [ρs, v0]))))
    exact evalVal_pair' htl_ty hcons_ty
      (evalVal_proj_false (EvalVal.var (x := 2) (ρ := ρs) (v := p2) (by simp [ρs, p2]))) hcons

/-- Exact `EvalVal` semantics of `eRevS α`: reverses `vs` whenever `vs.length ≤ b`. -/
theorem evalVal_eRevS {α : NormTy} {e : Expr} {ρ : ValEnv} {b : ℕ} {vs : List ValTree}
    (hvs : ∀ u ∈ vs, u.HasType α) (hbd : vs.length ≤ b)
    (he : EvalVal e ρ (.pair tyNat (tyList α) (ValTree.ofNat b) (ValTree.ofList α vs))) :
    EvalVal (.app (eRevS α) e) ρ (ValTree.ofList α vs.reverse) := by
  let S := NormTy.prod (tyList α) (tyList α)
  let F : ℕ → ValTree := fun t ↦
    .pair (tyList α) (tyList α)
      (ValTree.ofList α (revStepFun^[t] (vs, [])).1)
      (ValTree.ofList α (revStepFun^[t] (vs, [])).2)
  have hmem : ∀ t, (∀ u ∈ (revStepFun^[t] (vs, [])).1, u.HasType α) ∧
      (∀ u ∈ (revStepFun^[t] (vs, [])).2, u.HasType α) :=
    fun t ↦ revStepFun_mem t vs [] hvs (fun _ h ↦ nomatch h)
  refine .app he ?_
  let arg0 := ValTree.pair tyNat (tyList α) (ValTree.ofNat b) (ValTree.ofList α vs)
  let ρ0 := ρ.extend 0 arg0
  change EvalVal _ ρ0 _
  have hiter : EvalVal (.app (eIterCtxS S (eRevStep α))
        (.pair (.pair (.proj true (.var 0)) eUnitS)
          (.pair (.proj false (.var 0)) (eNilS α)))) ρ0 (F b) := by
    refine evalVal_eIterCtxS (C := .unit) (S := S) (b := b) (cV := .unit) (F := F)
      .unit (fun t _ ↦ .pair (hasType_ofList (hmem t).1) (hasType_ofList (hmem t).2)) ?_ ?_
    · intro t _ e' ρ' he'
      have hm := hmem t
      rcases hs : revStepFun^[t] (vs, []) with ⟨xs, acc⟩
      rw [hs] at hm
      have hFt : F t = .pair (tyList α) (tyList α)
          (ValTree.ofList α xs) (ValTree.ofList α acc) := by simp [F, hs]
      have hFt1 : F (t + 1) = .pair (tyList α) (tyList α)
          (ValTree.ofList α (revStepFun (xs, acc)).1)
          (ValTree.ofList α (revStepFun (xs, acc)).2) := by
        simp [F, Function.iterate_succ_apply', hs]
      rw [hFt] at he'; rw [hFt1]
      exact evalVal_eRevStep hm.1 hm.2 he'
    · have hv0 : EvalVal (.var 0) ρ0 arg0 := EvalVal.var (by simp [ρ0, arg0])
      have hc1 : EvalVal (.pair (.proj true (.var 0)) eUnitS) ρ0
          (.pair tyNat .unit (ValTree.ofNat b) .unit) :=
        evalVal_pair' (ValTree.hasType_ofNat b) .unit (evalVal_proj_true hv0) (evalVal_eUnitS ρ0)
      have hs0 : EvalVal (.pair (.proj false (.var 0)) (eNilS α)) ρ0 (F 0) :=
        evalVal_pair' (hasType_ofList hvs)
          (hasType_ofList (α := α) (vs := []) (fun _ h ↦ nomatch h))
          (evalVal_proj_false hv0) (evalVal_eNilS α ρ0)
      exact evalVal_pair' (.pair (ValTree.hasType_ofNat b) .unit)
        (.pair (hasType_ofList hvs) (hasType_ofList (α := α) (vs := []) (fun _ h ↦ nomatch h)))
        hc1 hs0
  have hp := evalVal_proj_false hiter
  rw [revStepFun_iter b vs [] hbd, List.append_nil] at hp
  exact hp

/-- Clocked safe list append
`eAppendS α : tyNat × safe(tyList α × tyList α) → safe(tyList α)`. -/
@[expose] def eAppendS (α : NormTy) : Expr :=
  .lam 0 (.proj false (.app (eIterCtxS (.prod (tyList α) (tyList α)) (eRevStep α))
    (.pair (.pair (.proj true (.var 0)) eUnitS)
      (.pair (.app (eRevS α) (.pair (.proj true (.var 0)) (.proj true (.proj false (.var 0)))))
        (.proj false (.proj false (.var 0)))))))

/-- `eAppendS α` has sequential folds after erasure. -/
theorem seq_eAppendS (α : NormTy) : (eAppendS α).eraseRS1.allFoldsSequential = true := by
  simp [eAppendS, eRevStep, seq_eRevS]

/-- Typing of `eAppendS α`. -/
theorem hasTypeRS1_eAppendS {α : NormTy} (hα : α.isInhabited = true) (Γ : Ctx RTy) :
    HasTypeRS1 Γ (eAppendS α)
      (.arrow (.prod (.normMu polyNat) (safeTy (.prod (tyList α) (tyList α))))
        (safeTy (tyList α))) := by
  have hL := isInhabited_tyList hα
  let S := NormTy.prod (tyList α) (tyList α)
  have hS : S.isInhabited = true := by simp [S, NormTy.isInhabited, hL]
  have hDom : (RTy.prod (.normMu polyNat) (safeTy S)).isInhabited = true := by
    simp [hS, show (RTy.normMu polyNat).isInhabited = true from isInhabited_tyNat]
  refine .lam hDom ?_
  let Γ₀ := Γ.extend 0 (.prod (.normMu polyNat) (safeTy S))
  change HasTypeRS1 Γ₀ _ _
  have hp : HasTypeRS1 Γ₀ (.proj false (.var 0))
      (.ground (.prod (safeTy (tyList α)) (safeTy (tyList α)))) :=
    .proj (b := false) (.var (by simp [Γ₀, S, safeTy_prod]) hDom)
  have hit : HasTypeRS1 Γ₀ (.app (eIterCtxS S (eRevStep α))
      (.pair (.pair (.proj true (.var 0)) eUnitS)
        (.pair (.app (eRevS α) (.pair (.proj true (.var 0)) (.proj true (.proj false (.var 0)))))
          (.proj false (.proj false (.var 0)))))) (.ground (safeTy S)) :=
    .app (hasTypeRS1_eIterCtxS rfl hS (hasTypeRS1_eRevStep hα) Γ₀)
      (.pair (.pair (.proj (b := true) (.var (by simp [Γ₀]) hDom)) (hasTypeRS1_eUnitS Γ₀))
        (.pair (.app (hasTypeRS1_eRevS hα Γ₀)
          (.pair (.proj (b := true) (.var (by simp [Γ₀]) hDom)) (.proj (b := true) hp)))
          (.proj (b := false) hp)))
  exact .proj (b := false) (γ₁ := safeTy (tyList α)) (γ₂ := safeTy (tyList α)) hit

/-- Exact `EvalVal` semantics of `eAppendS α`: computes `xs ++ ys` whenever `xs.length ≤ b`. -/
theorem evalVal_eAppendS {α : NormTy} {e : Expr} {ρ : ValEnv} {b : ℕ} {xs ys : List ValTree}
    (hxs : ∀ u ∈ xs, u.HasType α) (hys : ∀ u ∈ ys, u.HasType α) (hbd : xs.length ≤ b)
    (he : EvalVal e ρ (.pair tyNat (.prod (tyList α) (tyList α)) (ValTree.ofNat b)
      (.pair (tyList α) (tyList α) (ValTree.ofList α xs) (ValTree.ofList α ys)))) :
    EvalVal (.app (eAppendS α) e) ρ (ValTree.ofList α (xs ++ ys)) := by
  let S := NormTy.prod (tyList α) (tyList α)
  let F : ℕ → ValTree := fun t ↦
    .pair (tyList α) (tyList α)
      (ValTree.ofList α (revStepFun^[t] (xs.reverse, ys)).1)
      (ValTree.ofList α (revStepFun^[t] (xs.reverse, ys)).2)
  have hxs_r : ∀ u ∈ xs.reverse, u.HasType α := fun u hu ↦ hxs u (List.mem_reverse.mp hu)
  have hmem : ∀ t, (∀ u ∈ (revStepFun^[t] (xs.reverse, ys)).1, u.HasType α) ∧
      (∀ u ∈ (revStepFun^[t] (xs.reverse, ys)).2, u.HasType α) :=
    fun t ↦ revStepFun_mem t xs.reverse ys hxs_r hys
  refine .app he ?_
  let arg0 := ValTree.pair tyNat S (ValTree.ofNat b)
    (.pair (tyList α) (tyList α) (ValTree.ofList α xs) (ValTree.ofList α ys))
  let ρ0 := ρ.extend 0 arg0
  change EvalVal _ ρ0 _
  have hiter : EvalVal (.app (eIterCtxS S (eRevStep α))
        (.pair (.pair (.proj true (.var 0)) eUnitS)
          (.pair (.app (eRevS α) (.pair (.proj true (.var 0)) (.proj true (.proj false (.var 0)))))
            (.proj false (.proj false (.var 0)))))) ρ0 (F b) := by
    refine evalVal_eIterCtxS (C := .unit) (S := S) (b := b) (cV := .unit) (F := F)
      .unit (fun t _ ↦ .pair (hasType_ofList (hmem t).1) (hasType_ofList (hmem t).2)) ?_ ?_
    · intro t _ e' ρ' he'
      have hm := hmem t
      rcases hs : revStepFun^[t] (xs.reverse, ys) with ⟨as, acc⟩
      rw [hs] at hm
      have hFt : F t = .pair (tyList α) (tyList α)
          (ValTree.ofList α as) (ValTree.ofList α acc) := by simp [F, hs]
      have hFt1 : F (t + 1) = .pair (tyList α) (tyList α)
          (ValTree.ofList α (revStepFun (as, acc)).1)
          (ValTree.ofList α (revStepFun (as, acc)).2) := by
        simp [F, Function.iterate_succ_apply', hs]
      rw [hFt] at he'; rw [hFt1]
      exact evalVal_eRevStep hm.1 hm.2 he'
    · have hv0 : EvalVal (.var 0) ρ0 arg0 := EvalVal.var (by simp [ρ0, arg0])
      have hc1 : EvalVal (.pair (.proj true (.var 0)) eUnitS) ρ0
          (.pair tyNat .unit (ValTree.ofNat b) .unit) :=
        evalVal_pair' (ValTree.hasType_ofNat b) .unit (evalVal_proj_true hv0) (evalVal_eUnitS ρ0)
      have hrev : EvalVal (.app (eRevS α)
            (.pair (.proj true (.var 0)) (.proj true (.proj false (.var 0)))))
          ρ0 (ValTree.ofList α xs.reverse) :=
        evalVal_eRevS hxs hbd (evalVal_pair' (ValTree.hasType_ofNat b) (hasType_ofList hxs)
          (evalVal_proj_true hv0) (evalVal_proj_true (evalVal_proj_false hv0)))
      have hs0 : EvalVal (.pair (.app (eRevS α)
            (.pair (.proj true (.var 0)) (.proj true (.proj false (.var 0)))))
            (.proj false (.proj false (.var 0)))) ρ0 (F 0) :=
        evalVal_pair' (hasType_ofList hxs_r) (hasType_ofList hys) hrev
          (evalVal_proj_false (evalVal_proj_false hv0))
      exact evalVal_pair' (.pair (ValTree.hasType_ofNat b) .unit)
        (.pair (hasType_ofList hxs_r) (hasType_ofList hys)) hc1 hs0
  have hres := revStepFun_iter b xs.reverse ys (by simpa using hbd)
  rw [List.reverse_reverse] at hres
  have hp := evalVal_proj_false hiter
  rwa [hres] at hp

/-! ### Safe List Length and Indexing -/

/-- Step function for clocked safe list length. -/
@[expose] def eLenStep (α : NormTy) : Expr :=
  .lam 0 (.case (.destrS (polyList α) (.proj false (.proj false (.var 0))))
    1 (.proj false (.var 0))
    2 (.pair (eSuccS (.proj true (.proj false (.var 0)))) (.proj false (.var 2))))

/-- Clocked safe list length `eLenS α : tyNat × safe(tyList α) → safe(tyNat)`. -/
@[expose] def eLenS (α : NormTy) : Expr :=
  .lam 0 (.proj true (.app (eIterCtxS (.prod tyNat (tyList α)) (eLenStep α))
    (.pair (.pair (.proj true (.var 0)) eUnitS) (.pair eZeroS (.proj false (.var 0))))))

/-- `eLenS α` has sequential folds after erasure. -/
theorem seq_eLenS (α : NormTy) : (eLenS α).eraseRS1.allFoldsSequential = true := by
  simp [eLenS, eLenStep]

/-- Typing of `eLenS α`. -/
theorem hasTypeRS1_eLenS {α : NormTy} (hα : α.isInhabited = true) (Γ : Ctx RTy) :
    HasTypeRS1 Γ (eLenS α)
      (.arrow (.prod (.normMu polyNat) (safeTy (tyList α))) (safeTy tyNat)) := by
  have hL := isInhabited_tyList hα
  let S := NormTy.prod tyNat (tyList α)
  have hS : S.isInhabited = true := by simp [S, NormTy.isInhabited, hL]
  have hstep : ∀ Γ', HasTypeRS1 Γ' (eLenStep α)
      (.arrow (.prod (.prod (.normMu polyNat) (safeTy .unit)) (safeTy S)) (safeTy S)) := by
    intro Γ'
    have hDom : (RTy.prod (.prod (.normMu polyNat) (safeTy .unit)) (safeTy S)).isInhabited =
        true := by
      simp [hS,
        show (RTy.normMu polyNat).isInhabited = true from isInhabited_tyNat]
    refine .lam hDom ?_
    let Γ₀ := Γ'.extend 0 (.prod (.prod (.normMu polyNat) (safeTy .unit)) (safeTy S))
    change HasTypeRS1 Γ₀ _ _
    have hs : ∀ Γ'', Γ''.lookup 0 = some (.prod (.prod (.normMu polyNat) (safeTy .unit))
          (safeTy S)) →
        HasTypeRS1 Γ'' (.proj false (.var 0))
          (.ground (.prod (safeTy tyNat) (safeTy (tyList α)))) :=
      fun _ h0 ↦ .proj (b := false) (.var h0 hDom)
    have hd : HasTypeRS1 Γ₀ (.destrS (polyList α) (.proj false (.proj false (.var 0))))
        (.ground (.sum (safeTy .unit) (.prod (safeTy α) (safeTy (tyList α))))) :=
      HasTypeRSExt.destrS (I := primNone) (P := polyList α)
        (.proj (b := false) (hs Γ₀ (by simp [Γ₀])))
    refine .case (Or.inr (by simp)) hd (hs _ (by simp [Γ₀])) ?_
    let Γ₂ := Γ₀.extend 2 (.prod (safeTy α) (safeTy (tyList α)))
    change HasTypeRS1 Γ₂ _ _
    have hv2 : HasTypeRS1 Γ₂ (.var 2) (.ground (.prod (safeTy α) (safeTy (tyList α)))) :=
      .var (by simp [Γ₂]) (by simp [hα, hL])
    exact .pair (hasTypeRS1_eSuccS (.proj (b := true) (hs Γ₂ (by simp [Γ₂, Γ₀]))))
      (.proj (b := false) hv2)
  have hDom : (RTy.prod (.normMu polyNat) (safeTy (tyList α))).isInhabited = true := by
    simp [hL, show (RTy.normMu polyNat).isInhabited = true from isInhabited_tyNat]
  refine .lam hDom ?_
  let Γ₀ := Γ.extend 0 (.prod (.normMu polyNat) (safeTy (tyList α)))
  change HasTypeRS1 Γ₀ _ _
  have hit : HasTypeRS1 Γ₀ (.app (eIterCtxS S (eLenStep α))
      (.pair (.pair (.proj true (.var 0)) eUnitS) (.pair eZeroS (.proj false (.var 0)))))
      (.ground (safeTy S)) :=
    .app (hasTypeRS1_eIterCtxS rfl hS hstep Γ₀)
      (.pair (.pair (.proj (b := true) (.var (by simp [Γ₀]) hDom)) (hasTypeRS1_eUnitS Γ₀))
        (.pair (hasTypeRS1_eZeroS Γ₀)
          (.proj (b := false) (.var (by simp [Γ₀, tyList_eq_mu, safeTy_mu]) hDom))))
  exact .proj (b := true) (γ₁ := safeTy tyNat) (γ₂ := safeTy (tyList α)) hit

private def lenStepFun {α : Type*} : (ℕ × List α) → (ℕ × List α)
  | (n, []) => (n, [])
  | (n, _ :: xs) => (n + 1, xs)

private theorem lenStepFun_iter {α : Type*} : ∀ (k n : ℕ) (xs : List α),
    xs.length ≤ k → (lenStepFun^[k] (n, xs)).1 = n + xs.length
  | 0, n, [], _ => by simp
  | 0, _, _ :: _, h => by simp at h
  | k + 1, n, [], _ => by
    simp only [Function.iterate_succ_apply, lenStepFun, List.length_nil, Nat.add_zero]
    clear ‹_›
    induction k with
    | zero => rfl
    | succ k ih => simpa [Function.iterate_succ_apply, lenStepFun] using ih
  | k + 1, n, _ :: xs, h => by
    simp only [Function.iterate_succ_apply, lenStepFun, List.length_cons]
    rw [lenStepFun_iter k (n + 1) xs (by simp at h; omega)]; omega

private theorem lenStepFun_mem {α : Type*} {P : α → Prop} :
    ∀ (k n : ℕ) (xs : List α), (∀ u ∈ xs, P u) →
      ∀ u ∈ (lenStepFun^[k] (n, xs)).2, P u
  | 0, _, _, h => h
  | k + 1, n, [], _ => by
    simp only [Function.iterate_succ_apply, lenStepFun]
    exact lenStepFun_mem k n [] (fun _ h ↦ nomatch h)
  | k + 1, n, _ :: xs, h => by
    simp only [Function.iterate_succ_apply, lenStepFun]
    exact lenStepFun_mem k (n + 1) xs (fun u hu ↦ h u (List.mem_cons_of_mem _ hu))

private theorem evalVal_listStep_nil {α C T : NormTy} {ρ : ValEnv} {cV tV : ValTree}
    {x₁ x₂ : ℕ} {e₂ : Expr} (hx₁ : 0 ≠ x₁)
    (h0 : ρ.lookup 0 = some (.pair C (.prod T (tyList α)) cV
      (.pair T (tyList α) tV (ValTree.ofList α [])))) :
    EvalVal (.case (.destrS (polyList α) (.proj false (.proj false (.var 0))))
      x₁ (.proj false (.var 0)) x₂ e₂) ρ (.pair T (tyList α) tV (ValTree.ofList α [])) :=
  .case (b := true) (.destrS (evalVal_proj_false (evalVal_proj_false (EvalVal.var h0))))
    (evalVal_proj_false (EvalVal.var (by simpa [hx₁] using h0)))

/-- Exact `EvalVal` semantics of `eLenS α`: computes `vs.length` whenever `vs.length ≤ b`. -/
theorem evalVal_eLenS {α : NormTy} {e : Expr} {ρ : ValEnv} {b : ℕ} {vs : List ValTree}
    (hvs : ∀ u ∈ vs, u.HasType α) (hbd : vs.length ≤ b)
    (he : EvalVal e ρ (.pair tyNat (tyList α) (ValTree.ofNat b) (ValTree.ofList α vs))) :
    EvalVal (.app (eLenS α) e) ρ (ValTree.ofNat vs.length) := by
  let S := NormTy.prod tyNat (tyList α)
  let F : ℕ → ValTree := fun t ↦
    .pair tyNat (tyList α) (ValTree.ofNat (lenStepFun^[t] (0, vs)).1)
      (ValTree.ofList α (lenStepFun^[t] (0, vs)).2)
  refine .app he ?_
  let arg0 := ValTree.pair tyNat (tyList α) (ValTree.ofNat b) (ValTree.ofList α vs)
  let ρ0 := ρ.extend 0 arg0
  change EvalVal _ ρ0 _
  have hiter : EvalVal (.app (eIterCtxS S (eLenStep α))
        (.pair (.pair (.proj true (.var 0)) eUnitS) (.pair eZeroS (.proj false (.var 0)))))
      ρ0 (F b) := by
    refine evalVal_eIterCtxS (C := .unit) (S := S) (b := b) (cV := .unit) (F := F) .unit
      (fun t _ ↦ .pair (ValTree.hasType_ofNat _) (hasType_ofList (lenStepFun_mem t 0 vs hvs)))
      ?_ ?_
    · intro t _ e' ρ' he'
      refine .app he' ?_
      have hm := lenStepFun_mem t 0 vs hvs
      rcases hs : lenStepFun^[t] (0, vs) with ⟨n, xs⟩
      rw [hs] at hm
      have hFt : F t = .pair tyNat (tyList α) (ValTree.ofNat n) (ValTree.ofList α xs) := by
        simp [F, hs]
      have hFt1 : F (t + 1) = .pair tyNat (tyList α) (ValTree.ofNat (lenStepFun (n, xs)).1)
          (ValTree.ofList α (lenStepFun (n, xs)).2) := by
        simp [F, Function.iterate_succ_apply', hs]
      rw [hFt] at *; rw [hFt1]
      let v0 := ValTree.pair (.prod tyNat .unit) S (.pair tyNat .unit (ValTree.ofNat b) .unit)
        (.pair tyNat (tyList α) (ValTree.ofNat n) (ValTree.ofList α xs))
      cases xs with
      | nil => exact evalVal_listStep_nil (by decide) (ValEnv.lookup_extend_self _ _ _)
      | cons x xs' =>
        refine .case (b := false) (.destrS (evalVal_proj_false (evalVal_proj_false
          (EvalVal.var (x := 0) (v := v0) (by simp [v0]))))) ?_
        let p2 := ValTree.pair α (tyList α) x (ValTree.ofList α xs')
        let ρs := (ρ'.extend 0 v0).extend 2 p2
        change EvalVal _ ρs _
        have htl_ty : (ValTree.ofList α xs').HasType (tyList α) :=
          hasType_ofList fun u hu ↦ hm u (List.mem_cons_of_mem _ hu)
        exact evalVal_pair' (ValTree.hasType_ofNat (n + 1)) htl_ty
          (evalVal_eSuccS (evalVal_proj_true (evalVal_proj_false
            (EvalVal.var (x := 0) (ρ := ρs) (v := v0) (by simp [ρs, v0])))))
          (evalVal_proj_false (EvalVal.var (x := 2) (ρ := ρs) (v := p2) (by simp [ρs, p2])))
    · have hv0 : EvalVal (.var 0) ρ0 arg0 := EvalVal.var (by simp [ρ0, arg0])
      have hc1 : EvalVal (.pair (.proj true (.var 0)) eUnitS) ρ0
          (.pair tyNat .unit (ValTree.ofNat b) .unit) :=
        evalVal_pair' (ValTree.hasType_ofNat b) .unit (evalVal_proj_true hv0) (evalVal_eUnitS ρ0)
      have hs0 : EvalVal (.pair eZeroS (.proj false (.var 0))) ρ0 (F 0) :=
        evalVal_pair' (ValTree.hasType_ofNat 0) (hasType_ofList hvs)
          (evalVal_eZeroS ρ0) (evalVal_proj_false hv0)
      exact evalVal_pair' (.pair (ValTree.hasType_ofNat b) .unit)
        (.pair (ValTree.hasType_ofNat 0) (hasType_ofList hvs)) hc1 hs0
  have hp := evalVal_proj_true hiter
  rw [lenStepFun_iter b 0 vs hbd, Nat.zero_add] at hp
  exact hp

/-- Step function for clocked safe list drop/indexing. -/
@[expose] def eNthStep (α : NormTy) : Expr :=
  .lam 0 (.case (.destrS polyNat (.proj true (.proj false (.var 0))))
    1 (.proj false (.var 0))
    2 (.case (.destrS (polyList α) (.proj false (.proj false (.var 0))))
        3 (.proj false (.var 0))
        4 (.pair (.var 2) (.proj false (.var 4)))))

/-- Clocked safe list indexing `eNthS α : tyNat × safe(tyNat × tyList α) → safe(α)`. -/
@[expose] def eNthS (α : NormTy) : Expr :=
  .lam 0 (.case (.destrS (polyList α) (.proj false (.app (eIterCtxS (.prod tyNat (tyList α))
      (eNthStep α)) (.pair (.pair (.proj true (.var 0)) eUnitS) (.proj false (.var 0))))))
    1 (eDefaultS α)
    2 (.proj true (.var 2)))

/-- `eNthS α` has sequential folds after erasure. -/
theorem seq_eNthS (α : NormTy) : (eNthS α).eraseRS1.allFoldsSequential = true := by
  simp [eNthS, eNthStep, seq_eDefaultS]

/-- Typing of `eNthS α`. -/
theorem hasTypeRS1_eNthS {α : NormTy} (hα : α.isInhabited = true) (Γ : Ctx RTy) :
    HasTypeRS1 Γ (eNthS α)
      (.arrow (.prod (.normMu polyNat) (safeTy (.prod tyNat (tyList α)))) (safeTy α)) := by
  have hL := isInhabited_tyList hα
  let S := NormTy.prod tyNat (tyList α)
  have hS : S.isInhabited = true := by simp [S, NormTy.isInhabited, hL]
  have hstep : ∀ Γ', HasTypeRS1 Γ' (eNthStep α)
      (.arrow (.prod (.prod (.normMu polyNat) (safeTy .unit)) (safeTy S)) (safeTy S)) := by
    intro Γ'
    have hDom : (RTy.prod (.prod (.normMu polyNat) (safeTy .unit)) (safeTy S)).isInhabited =
        true := by
      simp [hS,
        show (RTy.normMu polyNat).isInhabited = true from isInhabited_tyNat]
    refine .lam hDom ?_
    let Γ₀ := Γ'.extend 0 (.prod (.prod (.normMu polyNat) (safeTy .unit)) (safeTy S))
    change HasTypeRS1 Γ₀ _ _
    have hs : ∀ Γ'', Γ''.lookup 0 = some (.prod (.prod (.normMu polyNat) (safeTy .unit))
          (safeTy S)) →
        HasTypeRS1 Γ'' (.proj false (.var 0))
          (.ground (.prod (safeTy tyNat) (safeTy (tyList α)))) :=
      fun _ h0 ↦ .proj (b := false) (.var h0 hDom)
    have hdn : HasTypeRS1 Γ₀ (.destrS polyNat (.proj true (.proj false (.var 0))))
        (.ground (.sum (safeTy .unit) (safeTy tyNat))) :=
      HasTypeRSExt.destrS (I := primNone) (P := polyNat)
        (.proj (b := true) (hs Γ₀ (by simp [Γ₀])))
    refine .case (Or.inr (by simp)) hdn (hs _ (by simp [Γ₀])) ?_
    let Γ₂ := Γ₀.extend 2 (safeTy tyNat)
    change HasTypeRS1 Γ₂ _ _
    have hdl : HasTypeRS1 Γ₂ (.destrS (polyList α) (.proj false (.proj false (.var 0))))
        (.ground (.sum (safeTy .unit) (.prod (safeTy α) (safeTy (tyList α))))) :=
      HasTypeRSExt.destrS (I := primNone) (P := polyList α)
        (.proj (b := false) (hs Γ₂ (by simp [Γ₂, Γ₀])))
    refine .case (Or.inr (by simp)) hdl (hs _ (by simp [Γ₂, Γ₀])) ?_
    let Γ₄ := Γ₂.extend 4 (.prod (safeTy α) (safeTy (tyList α)))
    change HasTypeRS1 Γ₄ _ _
    have hv4 : HasTypeRS1 Γ₄ (.var 4) (.ground (.prod (safeTy α) (safeTy (tyList α)))) :=
      .var (by simp [Γ₄]) (by simp [hα, hL])
    exact .pair (.var (by simp [Γ₄, Γ₂]) isInhabited_tyNat) (.proj (b := false) hv4)
  have hDom : (RTy.prod (.normMu polyNat) (safeTy S)).isInhabited = true := by
    simp [hS, show (RTy.normMu polyNat).isInhabited = true from isInhabited_tyNat]
  refine .lam hDom ?_
  let Γ₀ := Γ.extend 0 (.prod (.normMu polyNat) (safeTy S))
  change HasTypeRS1 Γ₀ _ _
  have hit : HasTypeRS1 Γ₀ (.proj false (.app (eIterCtxS S (eNthStep α))
        (.pair (.pair (.proj true (.var 0)) eUnitS) (.proj false (.var 0)))))
      (.ground (safeTy (tyList α))) :=
    .proj (b := false) (γ₁ := safeTy tyNat) (γ₂ := safeTy (tyList α))
      (.app (hasTypeRS1_eIterCtxS rfl hS hstep Γ₀)
        (.pair (.pair (.proj (b := true) (.var (by simp [Γ₀]) hDom)) (hasTypeRS1_eUnitS Γ₀))
          (.proj (b := false) (.var (by simp [Γ₀, S, safeTy_prod]) hDom))))
  refine .case (Or.inr (by simp)) (HasTypeRSExt.destrS (I := primNone) (P := polyList α) hit)
    (hasTypeRS1_eDefaultS hα _) ?_
  let Γ₂ := Γ₀.extend 2 (.prod (safeTy α) (safeTy (tyList α)))
  change HasTypeRS1 Γ₂ _ _
  have hv2 : HasTypeRS1 Γ₂ (.var 2) (.ground (.prod (safeTy α) (safeTy (tyList α)))) :=
    .var (by simp [Γ₂]) (by simp [hα, hL])
  exact .proj (b := true) hv2

private def nthStepFun {α : Type*} : (ℕ × List α) → (ℕ × List α)
  | (0, xs) => (0, xs)
  | (n + 1, []) => (n + 1, [])
  | (n + 1, _ :: xs) => (n, xs)

private theorem nthStepFun_iter {α : Type*} : ∀ (k idx : ℕ) (xs : List α),
    idx ≤ k → (nthStepFun^[k] (idx, xs)).2 = xs.drop idx
  | 0, 0, xs, _ => by simp
  | 0, _ + 1, _, h => by omega
  | k + 1, 0, xs, _ => by
    simp only [Function.iterate_succ_apply, nthStepFun, List.drop_zero]
    clear ‹_›
    induction k with
    | zero => rfl
    | succ k ih => simpa [Function.iterate_succ_apply, nthStepFun] using ih
  | k + 1, idx + 1, [], _ => by
    simp only [Function.iterate_succ_apply, nthStepFun, List.drop_nil]
    clear ‹_›
    induction k with
    | zero => rfl
    | succ k ih => simpa [Function.iterate_succ_apply, nthStepFun] using ih
  | k + 1, idx + 1, _ :: xs, h => by
    simp only [Function.iterate_succ_apply, nthStepFun, List.drop_succ_cons]
    exact nthStepFun_iter k idx xs (by omega)

private theorem nthStepFun_mem {α : Type*} {P : α → Prop} :
    ∀ (k idx : ℕ) (xs : List α), (∀ u ∈ xs, P u) →
      ∀ u ∈ (nthStepFun^[k] (idx, xs)).2, P u
  | 0, _, _, h => h
  | k + 1, 0, xs, h => by
    simp only [Function.iterate_succ_apply, nthStepFun]; exact nthStepFun_mem k 0 xs h
  | k + 1, idx + 1, [], _ => by
    simp only [Function.iterate_succ_apply, nthStepFun]
    exact nthStepFun_mem k (idx + 1) [] (fun _ h ↦ nomatch h)
  | k + 1, idx + 1, _ :: xs, h => by
    simp only [Function.iterate_succ_apply, nthStepFun]
    exact nthStepFun_mem k idx xs (fun u hu ↦ h u (List.mem_cons_of_mem _ hu))

/-- Exact `EvalVal` semantics of `eNthS α`: returns `vs[idx]` whenever `idx < vs.length` and
`idx ≤ b`. -/
theorem evalVal_eNthS {α : NormTy} {e : Expr} {ρ : ValEnv} {b idx : ℕ} {vs : List ValTree}
    (hvs : ∀ u ∈ vs, u.HasType α) (hidx : idx < vs.length) (hbd : idx ≤ b)
    (he : EvalVal e ρ (.pair tyNat (.prod tyNat (tyList α)) (ValTree.ofNat b)
      (.pair tyNat (tyList α) (ValTree.ofNat idx) (ValTree.ofList α vs)))) :
    EvalVal (.app (eNthS α) e) ρ (vs[idx]'hidx) := by
  let S := NormTy.prod tyNat (tyList α)
  let F : ℕ → ValTree := fun t ↦
    .pair tyNat (tyList α) (ValTree.ofNat (nthStepFun^[t] (idx, vs)).1)
      (ValTree.ofList α (nthStepFun^[t] (idx, vs)).2)
  refine .app he ?_
  let arg0 := ValTree.pair tyNat S (ValTree.ofNat b)
    (.pair tyNat (tyList α) (ValTree.ofNat idx) (ValTree.ofList α vs))
  let ρ0 := ρ.extend 0 arg0
  change EvalVal _ ρ0 _
  have hiter : EvalVal (.app (eIterCtxS S (eNthStep α))
        (.pair (.pair (.proj true (.var 0)) eUnitS) (.proj false (.var 0))))
      ρ0 (F b) := by
    refine evalVal_eIterCtxS (C := .unit) (S := S) (b := b) (cV := .unit) (F := F)
      .unit (fun t _ ↦ .pair (ValTree.hasType_ofNat _)
        (hasType_ofList (nthStepFun_mem t idx vs hvs))) ?_ ?_
    · intro t _ e' ρ' he'
      refine .app he' ?_
      have hm := nthStepFun_mem t idx vs hvs
      rcases hs : nthStepFun^[t] (idx, vs) with ⟨n, xs⟩
      rw [hs] at hm
      have hFt : F t = .pair tyNat (tyList α) (ValTree.ofNat n) (ValTree.ofList α xs) := by
        simp [F, hs]
      have hFt1 : F (t + 1) = .pair tyNat (tyList α) (ValTree.ofNat (nthStepFun (n, xs)).1)
          (ValTree.ofList α (nthStepFun (n, xs)).2) := by
        simp [F, Function.iterate_succ_apply', hs]
      rw [hFt] at *; rw [hFt1]
      let v0 := ValTree.pair (.prod tyNat .unit) S (.pair tyNat .unit (ValTree.ofNat b) .unit)
        (.pair tyNat (tyList α) (ValTree.ofNat n) (ValTree.ofList α xs))
      cases n with
      | zero =>
        refine .case (b := true) (.destrS (evalVal_proj_true (evalVal_proj_false
          (EvalVal.var (x := 0) (v := v0) (by simp [v0])))))
          (evalVal_proj_false (EvalVal.var (x := 0) (v := v0) (by simp [v0])))
      | succ n' =>
        refine .case (b := false) (.destrS (evalVal_proj_true (evalVal_proj_false
          (EvalVal.var (x := 0) (v := v0) (by simp [v0]))))) ?_
        cases xs with
        | nil =>
          exact evalVal_listStep_nil (by decide)
            (by rw [ValEnv.lookup_extend_ne _ _ (by decide)]; exact ValEnv.lookup_extend_self _ _ _)
        | cons x xs' =>
          refine .case (b := false) (.destrS (evalVal_proj_false (evalVal_proj_false
            (EvalVal.var (x := 0) (v := v0) (by simp [v0]))))) ?_
          let p4 := ValTree.pair α (tyList α) x (ValTree.ofList α xs')
          let ρs := ((ρ'.extend 0 v0).extend 2 (ValTree.ofNat n')).extend 4 p4
          change EvalVal _ ρs _
          have htl_ty : (ValTree.ofList α xs').HasType (tyList α) :=
            hasType_ofList fun u hu ↦ hm u (List.mem_cons_of_mem _ hu)
          exact evalVal_pair' (ValTree.hasType_ofNat n') htl_ty
            (EvalVal.var (x := 2) (ρ := ρs) (v := ValTree.ofNat n') (by simp [ρs]))
            (evalVal_proj_false (EvalVal.var (x := 4) (ρ := ρs) (v := p4) (by simp [ρs, p4])))
    · have hv0 : EvalVal (.var 0) ρ0 arg0 := EvalVal.var (by simp [ρ0, arg0])
      have hc1 : EvalVal (.pair (.proj true (.var 0)) eUnitS) ρ0
          (.pair tyNat .unit (ValTree.ofNat b) .unit) :=
        evalVal_pair' (ValTree.hasType_ofNat b) .unit (evalVal_proj_true hv0) (evalVal_eUnitS ρ0)
      exact evalVal_pair' (.pair (ValTree.hasType_ofNat b) .unit)
        (.pair (ValTree.hasType_ofNat idx) (hasType_ofList hvs)) hc1 (evalVal_proj_false hv0)
  have hdrop : vs.drop idx = (vs[idx]'hidx) :: vs.drop (idx + 1) := List.drop_eq_getElem_cons hidx
  have hpf : EvalVal (.proj false (.app (eIterCtxS S (eNthStep α))
        (.pair (.pair (.proj true (.var 0)) eUnitS) (.proj false (.var 0)))))
      ρ0 (ValTree.ofList α ((vs[idx]'hidx) :: vs.drop (idx + 1))) := by
    have hp := evalVal_proj_false hiter
    rw [nthStepFun_iter b idx vs hbd, hdrop] at hp
    exact hp
  refine .case (b := false) (.destrS hpf) ?_
  exact evalVal_proj_true (EvalVal.var (x := 2)
    (v := .pair α (tyList α) (vs[idx]'hidx) (ValTree.ofList α (vs.drop (idx + 1)))) (by simp))

/-! ### Safe `tyNat` List Membership and Keyed Association-List Lookup -/

/-- Step function for clocked safe `tyNat` list membership. -/
@[expose] def eMemNatStep : Expr :=
  .lam 0
    (.case (.proj true (.proj false (.var 0)))
      1 (.proj false (.var 0))
      2 (.case (.destrS (polyList tyNat) (.proj false (.proj false (.var 0))))
          3 (.proj false (.var 0))
          4 (.pair (.app eEqNatS (.pair (.proj true (.proj true (.var 0)))
                (.pair (.proj false (.proj true (.var 0))) (.proj true (.var 4)))))
              (.proj false (.var 4)))))

/-- Clocked safe membership `eMemNatS : tyNat × safe(tyNat × tyList tyNat) → safe(tyBool)`. -/
@[expose] def eMemNatS : Expr :=
  .lam 0 (.proj true (.app (eIterCtxS (.prod tyBool (tyList tyNat)) eMemNatStep)
    (.pair (.pair (.proj true (.var 0)) (.proj true (.proj false (.var 0))))
      (.pair (eBoolS false) (.proj false (.proj false (.var 0)))))))

/-- `eMemNatS` has sequential folds after erasure. -/
theorem seq_eMemNatS : eMemNatS.eraseRS1.allFoldsSequential = true := by
  simp [eMemNatS, eMemNatStep, seq_eEqNatS]

/-- Typing of `eMemNatS`. -/
theorem hasTypeRS1_eMemNatS (Γ : Ctx RTy) :
    HasTypeRS1 Γ eMemNatS
      (.arrow (.prod (.normMu polyNat) (safeTy (.prod tyNat (tyList tyNat)))) (safeTy tyBool)) := by
  have hL := isInhabited_tyList isInhabited_tyNat
  let S := NormTy.prod tyBool (tyList tyNat)
  have hS : S.isInhabited = true := by simp [S, NormTy.isInhabited, hL]
  have hstep : ∀ Γ', HasTypeRS1 Γ' eMemNatStep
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
        HasTypeRS1 Γ'' (.proj false (.var 0))
          (.ground (.prod (safeTy tyBool) (safeTy (tyList tyNat)))) :=
      fun _ h0 ↦ .proj (b := false) (.var h0 hDom)
    refine .case (Or.inr (by simp)) (.proj (b := true) (hs Γ₀ (by simp [Γ₀])))
      (hs _ (by simp [Γ₀])) ?_
    let Γ₂ := Γ₀.extend 2 (safeTy .unit)
    change HasTypeRS1 Γ₂ _ _
    have hd : HasTypeRS1 Γ₂ (.destrS (polyList tyNat) (.proj false (.proj false (.var 0))))
        (.ground (.sum (safeTy .unit) (.prod (safeTy tyNat) (safeTy (tyList tyNat))))) :=
      HasTypeRSExt.destrS (I := primNone) (P := polyList tyNat)
        (.proj (b := false) (hs Γ₂ (by simp [Γ₂, Γ₀])))
    refine .case (Or.inr (by simp)) hd (hs _ (by simp [Γ₂, Γ₀])) ?_
    let Γ₄ := Γ₂.extend 4 (.prod (safeTy tyNat) (safeTy (tyList tyNat)))
    change HasTypeRS1 Γ₄ _ _
    have hv4 : HasTypeRS1 Γ₄ (.var 4) (.ground (.prod (safeTy tyNat) (safeTy (tyList tyNat)))) :=
      .var (by simp [Γ₄]) (by simp [hL])
    have hc0 : HasTypeRS1 Γ₄ (.proj true (.var 0))
        (.ground (.prod (.normMu polyNat) (safeTy tyNat))) :=
      .proj (b := true) (.var (by simp [Γ₄, Γ₂, Γ₀]) hDom)
    exact .pair (.app (hasTypeRS1_eEqNatS Γ₄)
      (.pair (.proj (b := true) hc0) (.pair (.proj (b := false) hc0) (.proj (b := true) hv4))))
      (.proj (b := false) hv4)
  have hDom : (RTy.prod (.normMu polyNat) (safeTy (.prod tyNat (tyList tyNat)))).isInhabited =
      true := by
    simp [hL,
      show (RTy.normMu polyNat).isInhabited = true from isInhabited_tyNat]
  refine .lam hDom ?_
  let Γ₀ := Γ.extend 0 (.prod (.normMu polyNat) (safeTy (.prod tyNat (tyList tyNat))))
  change HasTypeRS1 Γ₀ _ _
  have hp : HasTypeRS1 Γ₀ (.proj false (.var 0))
      (.ground (.prod (safeTy tyNat) (safeTy (tyList tyNat)))) :=
    .proj (b := false) (.var (by simp [Γ₀, safeTy_prod]) hDom)
  have hit : HasTypeRS1 Γ₀ (.app (eIterCtxS S eMemNatStep)
      (.pair (.pair (.proj true (.var 0)) (.proj true (.proj false (.var 0))))
        (.pair (eBoolS false) (.proj false (.proj false (.var 0)))))) (.ground (safeTy S)) :=
    .app (hasTypeRS1_eIterCtxS isInhabited_tyNat hS hstep Γ₀)
      (.pair (.pair (.proj (b := true) (.var (by simp [Γ₀]) hDom)) (.proj (b := true) hp))
        (.pair (hasTypeRS1_eBoolS false Γ₀) (.proj (b := false) hp)))
  exact .proj (b := true) (γ₁ := safeTy tyBool) (γ₂ := safeTy (tyList tyNat)) hit

private def memNatStepFun (k : ℕ) : (Bool × List ℕ) → (Bool × List ℕ)
  | (true, xs) => (true, xs)
  | (false, []) => (false, [])
  | (false, x :: xs) => (decide (k = x), xs)

private theorem memNatStepFun_iter (k : ℕ) : ∀ (m : ℕ) (xs : List ℕ),
    xs.length ≤ m → ((memNatStepFun k)^[m] (false, xs)).1 = decide (k ∈ xs)
  | 0, [], _ => by simp
  | 0, _ :: _, h => by simp at h
  | m + 1, [], _ => by
    simp only [Function.iterate_succ_apply, memNatStepFun, List.not_mem_nil, decide_false]
    clear ‹_›
    induction m with
    | zero => rfl
    | succ m ih => simpa [Function.iterate_succ_apply, memNatStepFun] using ih
  | m + 1, x :: xs, h => by
    simp only [Function.iterate_succ_apply, memNatStepFun]
    by_cases hkx : k = x
    · subst hkx
      simp only [decide_true, List.mem_cons, true_or]
      clear ‹_›
      induction m with
      | zero => rfl
      | succ m ih => simpa [Function.iterate_succ_apply, memNatStepFun] using ih
    · rw [decide_eq_false hkx, memNatStepFun_iter k m xs (by simp at h; omega)]
      simp [hkx]

/-- Exact `EvalVal` semantics of `eMemNatS`: returns `decide (k ∈ xs)` whenever `k ≤ b` and
`xs.length ≤ b`. -/
theorem evalVal_eMemNatS {e : Expr} {ρ : ValEnv} {b k : ℕ} {xs : List ℕ}
    (hk : k ≤ b) (hlen : xs.length ≤ b)
    (he : EvalVal e ρ (.pair tyNat (.prod tyNat (tyList tyNat)) (ValTree.ofNat b)
      (.pair tyNat (tyList tyNat) (ValTree.ofNat k)
        (ValTree.ofList tyNat (xs.map ValTree.ofNat))))) :
    EvalVal (.app eMemNatS e) ρ (ValTree.ofBool (decide (k ∈ xs))) := by
  let S := NormTy.prod tyBool (tyList tyNat)
  let F : ℕ → ValTree := fun t ↦
    .pair tyBool (tyList tyNat) (ValTree.ofBool ((memNatStepFun k)^[t] (false, xs)).1)
      (ValTree.ofList tyNat (((memNatStepFun k)^[t] (false, xs)).2.map ValTree.ofNat))
  have hty_list : ∀ l : List ℕ,
      (ValTree.ofList tyNat (l.map ValTree.ofNat)).HasType (tyList tyNat) :=
    fun l ↦ hasType_ofList fun u hu ↦ by
      obtain ⟨m, _, rfl⟩ := List.mem_map.mp hu; exact ValTree.hasType_ofNat m
  refine .app he ?_
  let arg0 := ValTree.pair tyNat (.prod tyNat (tyList tyNat)) (ValTree.ofNat b)
    (.pair tyNat (tyList tyNat) (ValTree.ofNat k) (ValTree.ofList tyNat (xs.map ValTree.ofNat)))
  let ρ0 := ρ.extend 0 arg0
  change EvalVal _ ρ0 _
  have hiter : EvalVal (.app (eIterCtxS S eMemNatStep)
        (.pair (.pair (.proj true (.var 0)) (.proj true (.proj false (.var 0))))
          (.pair (eBoolS false) (.proj false (.proj false (.var 0))))))
      ρ0 (F b) := by
    refine evalVal_eIterCtxS (C := tyNat) (S := S) (b := b) (cV := ValTree.ofNat k) (F := F)
      (ValTree.hasType_ofNat k)
      (fun t _ ↦ .pair (hasType_ofBool _) (hty_list _)) ?_ ?_
    · intro t _ e' ρ' he'
      refine .app he' ?_
      rcases hs : (memNatStepFun k)^[t] (false, xs) with ⟨fl, rem⟩
      have hFt : F t = .pair tyBool (tyList tyNat) (ValTree.ofBool fl)
          (ValTree.ofList tyNat (rem.map ValTree.ofNat)) := by simp [F, hs]
      have hFt1 : F (t + 1) = .pair tyBool (tyList tyNat)
          (ValTree.ofBool (memNatStepFun k (fl, rem)).1)
          (ValTree.ofList tyNat ((memNatStepFun k (fl, rem)).2.map ValTree.ofNat)) := by
        simp [F, Function.iterate_succ_apply', hs]
      rw [hFt] at *; rw [hFt1]
      let v0 := ValTree.pair (.prod tyNat tyNat) S
        (.pair tyNat tyNat (ValTree.ofNat b) (ValTree.ofNat k))
        (.pair tyBool (tyList tyNat) (ValTree.ofBool fl)
          (ValTree.ofList tyNat (rem.map ValTree.ofNat)))
      cases fl with
      | true =>
        refine .case (b := true)
          (evalVal_proj_true (evalVal_proj_false (EvalVal.var (x := 0) (v := v0) (by simp [v0]))))
          (evalVal_proj_false (EvalVal.var (x := 0) (v := v0) (by simp [v0])))
      | false =>
        refine .case (b := false)
          (evalVal_proj_true (evalVal_proj_false (EvalVal.var (x := 0) (v := v0) (by simp [v0]))))
          ?_
        cases rem with
        | nil =>
          refine .case (b := true) (.destrS (evalVal_proj_false (evalVal_proj_false
            (EvalVal.var (x := 0) (v := v0) (by simp [v0])))))
            (evalVal_proj_false (EvalVal.var (x := 0) (v := v0) (by simp [v0])))
        | cons x rem' =>
          refine .case (b := false) (.destrS (evalVal_proj_false (evalVal_proj_false
            (EvalVal.var (x := 0) (v := v0) (by simp [v0]))))) ?_
          let p4 := ValTree.pair tyNat (tyList tyNat) (ValTree.ofNat x)
            (ValTree.ofList tyNat (rem'.map ValTree.ofNat))
          let ρs := ((ρ'.extend 0 v0).extend 2 .unit).extend 4 p4
          change EvalVal _ ρs _
          have hv0s : EvalVal (.var 0) ρs v0 := EvalVal.var (by simp [ρs, v0])
          have hv4s : EvalVal (.var 4) ρs p4 := EvalVal.var (by simp [ρs, p4])
          have heq : EvalVal (.app eEqNatS (.pair (.proj true (.proj true (.var 0)))
                (.pair (.proj false (.proj true (.var 0))) (.proj true (.var 4))))) ρs
              (ValTree.ofBool (decide (k = x))) :=
            evalVal_eEqNatS (Or.inl hk)
              (evalVal_pair' (ValTree.hasType_ofNat b)
                (.pair (ValTree.hasType_ofNat k) (ValTree.hasType_ofNat x))
                (evalVal_proj_true (evalVal_proj_true hv0s))
                (evalVal_pair' (ValTree.hasType_ofNat k) (ValTree.hasType_ofNat x)
                  (evalVal_proj_false (evalVal_proj_true hv0s)) (evalVal_proj_true hv4s)))
          exact evalVal_pair' (hasType_ofBool (decide (k = x))) (hty_list rem')
            heq (evalVal_proj_false hv4s)
    · have hv0 : EvalVal (.var 0) ρ0 arg0 := EvalVal.var (by simp [ρ0, arg0])
      have hc1 : EvalVal (.pair (.proj true (.var 0)) (.proj true (.proj false (.var 0))))
          ρ0 (.pair tyNat tyNat (ValTree.ofNat b) (ValTree.ofNat k)) :=
        evalVal_pair' (ValTree.hasType_ofNat b) (ValTree.hasType_ofNat k)
          (evalVal_proj_true hv0) (evalVal_proj_true (evalVal_proj_false hv0))
      have hs0 : EvalVal (.pair (eBoolS false) (.proj false (.proj false (.var 0))))
          ρ0 (F 0) :=
        evalVal_pair' (hasType_ofBool false) (hty_list xs)
          (evalVal_eBoolS false ρ0) (evalVal_proj_false (evalVal_proj_false hv0))
      exact evalVal_pair' (.pair (ValTree.hasType_ofNat b) (ValTree.hasType_ofNat k))
        (.pair (hasType_ofBool false) (hty_list xs)) hc1 hs0
  have hp := evalVal_proj_true hiter
  rwa [memNatStepFun_iter k b xs hlen] at hp

/-- Step function for clocked safe `tyNat`-keyed association-list lookup. -/
@[expose] def eLookupNatStep (α : NormTy) : Expr :=
  .lam 0
    (.case (.proj true (.proj true (.proj false (.var 0))))
      1 (.proj false (.var 0))
      2 (.case (.destrS (polyList (.prod tyNat α)) (.proj false (.proj false (.var 0))))
          3 (.proj false (.var 0))
          4 (.case (.app eEqNatS (.pair (.proj true (.proj true (.var 0)))
                (.pair (.proj false (.proj true (.var 0))) (.proj true (.proj true (.var 4))))))
              5 (.pair (.pair (eBoolS true) (.proj false (.proj true (.var 4))))
                  (.proj false (.var 4)))
              6 (.pair (.pair (eBoolS false) (eDefaultS α)) (.proj false (.var 4))))))

/-- Clocked safe `tyNat`-keyed lookup
`eLookupNatS α : tyNat × safe(tyNat × tyList (tyNat × α)) → safe(tyBool × α)`. -/
@[expose] def eLookupNatS (α : NormTy) : Expr :=
  .lam 0 (.proj true (.app (eIterCtxS (.prod (.prod tyBool α) (tyList (.prod tyNat α)))
      (eLookupNatStep α))
    (.pair (.pair (.proj true (.var 0)) (.proj true (.proj false (.var 0))))
      (.pair (.pair (eBoolS false) (eDefaultS α)) (.proj false (.proj false (.var 0)))))))

/-- `eLookupNatS α` has sequential folds after erasure. -/
theorem seq_eLookupNatS (α : NormTy) : (eLookupNatS α).eraseRS1.allFoldsSequential = true := by
  simp [eLookupNatS, eLookupNatStep, seq_eEqNatS, seq_eDefaultS]

/-- Typing of `eLookupNatS α`. -/
theorem hasTypeRS1_eLookupNatS {α : NormTy} (hα : α.isInhabited = true) (Γ : Ctx RTy) :
    HasTypeRS1 Γ (eLookupNatS α)
      (.arrow (.prod (.normMu polyNat) (safeTy (.prod tyNat (tyList (.prod tyNat α)))))
        (safeTy (.prod tyBool α))) := by
  have hE : (NormTy.prod tyNat α).isInhabited = true := by simp [NormTy.isInhabited, hα]
  have hL := isInhabited_tyList hE
  let S := NormTy.prod (.prod tyBool α) (tyList (.prod tyNat α))
  have hS : S.isInhabited = true := by simp [S, NormTy.isInhabited, hα, hL]
  have hstep : ∀ Γ', HasTypeRS1 Γ' (eLookupNatStep α)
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
        HasTypeRS1 Γ'' (.proj false (.var 0))
          (.ground (.prod (.prod (safeTy tyBool) (safeTy α))
            (safeTy (tyList (.prod tyNat α))))) :=
      fun _ h0 ↦ .proj (b := false) (.var h0 hDom)
    refine .case (Or.inr (by simp))
      (.proj (b := true) (.proj (b := true) (hs Γ₀ (by simp [Γ₀]))))
      (hs _ (by simp [Γ₀])) ?_
    let Γ₂ := Γ₀.extend 2 (safeTy .unit)
    change HasTypeRS1 Γ₂ _ _
    have hd : HasTypeRS1 Γ₂ (.destrS (polyList (.prod tyNat α))
          (.proj false (.proj false (.var 0))))
        (.ground (.sum (safeTy .unit)
          (.prod (safeTy (.prod tyNat α)) (safeTy (tyList (.prod tyNat α)))))) :=
      HasTypeRSExt.destrS (I := primNone) (P := polyList (.prod tyNat α))
        (.proj (b := false) (hs Γ₂ (by simp [Γ₂, Γ₀])))
    refine .case (Or.inr (by simp)) hd (hs _ (by simp [Γ₂, Γ₀])) ?_
    let Γ₄ := Γ₂.extend 4 (.prod (safeTy (.prod tyNat α)) (safeTy (tyList (.prod tyNat α))))
    change HasTypeRS1 Γ₄ _ _
    have hv4 : ∀ Γ'', Γ''.lookup 4 =
        some (.prod (safeTy (.prod tyNat α)) (safeTy (tyList (.prod tyNat α)))) →
        HasTypeRS1 Γ'' (.var 4)
          (.ground (.prod (.prod (safeTy tyNat) (safeTy α))
            (safeTy (tyList (.prod tyNat α))))) :=
      fun _ h4 ↦ .var h4 (by simp [hα, hL])
    have hc0 : HasTypeRS1 Γ₄ (.proj true (.var 0))
        (.ground (.prod (.normMu polyNat) (safeTy tyNat))) :=
      .proj (b := true) (.var (by simp [Γ₄, Γ₂, Γ₀]) hDom)
    refine .case (Or.inr (by simp))
      (.app (hasTypeRS1_eEqNatS Γ₄) (.pair (.proj (b := true) hc0)
        (.pair (.proj (b := false) hc0)
          (.proj (b := true) (.proj (b := true) (hv4 Γ₄ (by simp [Γ₄]))))))) ?_ ?_
    · exact .pair (.pair (hasTypeRS1_eBoolS true _)
        (.proj (b := false) (.proj (b := true) (hv4 _ (by simp [Γ₄])))))
        (.proj (b := false) (hv4 _ (by simp [Γ₄])))
    · exact .pair (.pair (hasTypeRS1_eBoolS false _) (hasTypeRS1_eDefaultS hα _))
        (.proj (b := false) (hv4 _ (by simp [Γ₄])))
  have hDom : (RTy.prod (.normMu polyNat)
      (safeTy (.prod tyNat (tyList (.prod tyNat α))))).isInhabited = true := by
    simp [hL,
      show (RTy.normMu polyNat).isInhabited = true from isInhabited_tyNat]
  refine .lam hDom ?_
  let Γ₀ := Γ.extend 0
    (.prod (.normMu polyNat) (safeTy (.prod tyNat (tyList (.prod tyNat α)))))
  change HasTypeRS1 Γ₀ _ _
  have hp : HasTypeRS1 Γ₀ (.proj false (.var 0))
      (.ground (.prod (safeTy tyNat) (safeTy (tyList (.prod tyNat α))))) :=
    .proj (b := false) (.var (by simp [Γ₀, safeTy_prod]) hDom)
  have hit : HasTypeRS1 Γ₀ (.app (eIterCtxS S (eLookupNatStep α))
      (.pair (.pair (.proj true (.var 0)) (.proj true (.proj false (.var 0))))
        (.pair (.pair (eBoolS false) (eDefaultS α)) (.proj false (.proj false (.var 0))))))
      (.ground (safeTy S)) :=
    .app (hasTypeRS1_eIterCtxS isInhabited_tyNat hS hstep Γ₀)
      (.pair (.pair (.proj (b := true) (.var (by simp [Γ₀]) hDom)) (.proj (b := true) hp))
        (.pair (.pair (hasTypeRS1_eBoolS false Γ₀) (hasTypeRS1_eDefaultS hα Γ₀))
          (.proj (b := false) hp)))
  exact .proj (b := true) (γ₁ := safeTy (.prod tyBool α))
    (γ₂ := safeTy (tyList (.prod tyNat α))) hit

/-- Pure `ValTree` encoding of a `tyNat`-keyed association list. -/
@[expose] def encNatAlist (α : NormTy) (as : List (ℕ × ValTree)) : ValTree :=
  ValTree.ofList (.prod tyNat α) (as.map fun p ↦ .pair tyNat α (ValTree.ofNat p.1) p.2)

/-- `encNatAlist α as` has type `tyList (tyNat × α)` when every value has type `α`. -/
theorem hasType_encNatAlist {α : NormTy} {as : List (ℕ × ValTree)}
    (h : ∀ p ∈ as, p.2.HasType α) : (encNatAlist α as).HasType (tyList (.prod tyNat α)) :=
  hasType_ofList fun u hu ↦ by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
    exact .pair (ValTree.hasType_ofNat p.1) (h p hp)

private def lookupNatStepFun (k : ℕ) (d : ValTree) :
    ((Bool × ValTree) × List (ℕ × ValTree)) → ((Bool × ValTree) × List (ℕ × ValTree))
  | ((true, v), rem) => ((true, v), rem)
  | ((false, v), []) => ((false, v), [])
  | ((false, _), (k', v') :: rem) => if k = k' then ((true, v'), rem) else ((false, d), rem)

private theorem lookupNatStepFun_iter (k : ℕ) (d : ValTree) :
    ∀ (m : ℕ) (as : List (ℕ × ValTree)), as.length ≤ m →
      ((lookupNatStepFun k d)^[m] ((false, d), as)).1 =
        match as.find? (fun p ↦ p.1 == k) with
        | some (_, v) => (true, v)
        | none => (false, d)
  | 0, [], _ => by simp
  | 0, _ :: _, h => by simp at h
  | m + 1, [], _ => by
    simp only [Function.iterate_succ_apply, lookupNatStepFun, List.find?_nil]
    clear ‹_›
    induction m with
    | zero => rfl
    | succ m ih => simpa [Function.iterate_succ_apply, lookupNatStepFun] using ih
  | m + 1, (k', v') :: rem, h => by
    simp only [Function.iterate_succ_apply, lookupNatStepFun, List.find?_cons]
    by_cases hkk : k = k'
    · subst hkk
      simp only [↓reduceIte, beq_self_eq_true]
      clear ‹_›
      induction m with
      | zero => rfl
      | succ m ih => simpa [Function.iterate_succ_apply, lookupNatStepFun] using ih
    · have hneq : (k' == k) = false := beq_false_of_ne (Ne.symm hkk)
      simp only [hkk, ↓reduceIte, hneq]
      exact lookupNatStepFun_iter k d m rem (by simp at h; omega)

private theorem lookupNatStepFun_inv (k : ℕ) {α : NormTy} {d : ValTree} (hd : d.HasType α) :
    ∀ (m : ℕ) (fl : Bool) (v : ValTree) (as : List (ℕ × ValTree)),
      v.HasType α → (∀ p ∈ as, p.2.HasType α) →
      ((lookupNatStepFun k d)^[m] ((fl, v), as)).1.2.HasType α ∧
      ∀ p ∈ ((lookupNatStepFun k d)^[m] ((fl, v), as)).2, p.2.HasType α
  | 0, _, _, _, hv, has => ⟨hv, has⟩
  | m + 1, true, v, as, hv, has => by
    simp only [Function.iterate_succ_apply, lookupNatStepFun]
    exact lookupNatStepFun_inv k hd m true v as hv has
  | m + 1, false, v, [], hv, has => by
    simp only [Function.iterate_succ_apply, lookupNatStepFun]
    exact lookupNatStepFun_inv k hd m false v [] hv has
  | m + 1, false, _, (k', v') :: rem, _, has => by
    simp only [Function.iterate_succ_apply, lookupNatStepFun]
    split_ifs
    · exact lookupNatStepFun_inv k hd m true v' rem (has _ List.mem_cons_self)
        (fun p hp ↦ has p (List.mem_cons_of_mem _ hp))
    · exact lookupNatStepFun_inv k hd m false d rem hd
        (fun p hp ↦ has p (List.mem_cons_of_mem _ hp))

/-- Exact `EvalVal` semantics of `eLookupNatS α`. -/
theorem evalVal_eLookupNatS {α : NormTy} (hα : α.isInhabited = true)
    {e : Expr} {ρ : ValEnv} {b k : ℕ} {as : List (ℕ × ValTree)}
    (hk : k ≤ b) (hlen : as.length ≤ b) (has : ∀ p ∈ as, p.2.HasType α)
    (he : EvalVal e ρ (.pair tyNat (.prod tyNat (tyList (.prod tyNat α))) (ValTree.ofNat b)
      (.pair tyNat (tyList (.prod tyNat α)) (ValTree.ofNat k) (encNatAlist α as)))) :
    EvalVal (.app (eLookupNatS α) e) ρ
      (match as.find? (fun p ↦ p.1 == k) with
      | some (_, v) => .pair tyBool α (ValTree.ofBool true) v
      | none => .pair tyBool α (ValTree.ofBool false) (defaultValS α)) := by
  let S := NormTy.prod (.prod tyBool α) (tyList (.prod tyNat α))
  let d := defaultValS α
  have hd_ty : d.HasType α := hasType_defaultValS hα
  let F : ℕ → ValTree := fun t ↦
    let st := (lookupNatStepFun k d)^[t] ((false, d), as)
    .pair (.prod tyBool α) (tyList (.prod tyNat α))
      (.pair tyBool α (ValTree.ofBool st.1.1) st.1.2) (encNatAlist α st.2)
  have hinv := fun t ↦ lookupNatStepFun_inv k hd_ty t false d as hd_ty has
  refine .app he ?_
  let arg0 := ValTree.pair tyNat (.prod tyNat (tyList (.prod tyNat α))) (ValTree.ofNat b)
    (.pair tyNat (tyList (.prod tyNat α)) (ValTree.ofNat k) (encNatAlist α as))
  let ρ0 := ρ.extend 0 arg0
  change EvalVal _ ρ0 _
  have hiter : EvalVal (.app (eIterCtxS S (eLookupNatStep α))
        (.pair (.pair (.proj true (.var 0)) (.proj true (.proj false (.var 0))))
          (.pair (.pair (eBoolS false) (eDefaultS α)) (.proj false (.proj false (.var 0))))))
      ρ0 (F b) := by
    refine evalVal_eIterCtxS (C := tyNat) (S := S) (b := b) (cV := ValTree.ofNat k) (F := F)
      (ValTree.hasType_ofNat k)
      (fun t _ ↦ .pair (.pair (hasType_ofBool _) (hinv t).1)
        (hasType_encNatAlist (hinv t).2)) ?_ ?_
    · intro t _ e' ρ' he'
      refine .app he' ?_
      have hi := hinv t
      rcases hs : (lookupNatStepFun k d)^[t] ((false, d), as) with ⟨⟨fl, cur⟩, rem⟩
      rw [hs] at hi
      have hFt : F t = .pair (.prod tyBool α) (tyList (.prod tyNat α))
          (.pair tyBool α (ValTree.ofBool fl) cur) (encNatAlist α rem) := by simp [F, hs]
      have hFt1 : F (t + 1) =
          let st := lookupNatStepFun k d ((fl, cur), rem)
          .pair (.prod tyBool α) (tyList (.prod tyNat α))
            (.pair tyBool α (ValTree.ofBool st.1.1) st.1.2) (encNatAlist α st.2) := by
        simp [F, Function.iterate_succ_apply', hs]
      rw [hFt] at *; rw [hFt1]
      let v0 := ValTree.pair (.prod tyNat tyNat) S
        (.pair tyNat tyNat (ValTree.ofNat b) (ValTree.ofNat k))
        (.pair (.prod tyBool α) (tyList (.prod tyNat α))
          (.pair tyBool α (ValTree.ofBool fl) cur) (encNatAlist α rem))
      cases fl with
      | true =>
        refine .case (b := true) (evalVal_proj_true (evalVal_proj_true (evalVal_proj_false
          (EvalVal.var (x := 0) (v := v0) (by simp [v0])))))
          (evalVal_proj_false (EvalVal.var (x := 0) (v := v0) (by simp [v0])))
      | false =>
        refine .case (b := false) (evalVal_proj_true (evalVal_proj_true (evalVal_proj_false
          (EvalVal.var (x := 0) (v := v0) (by simp [v0]))))) ?_
        cases rem with
        | nil =>
          refine .case (b := true) (.destrS (evalVal_proj_false (evalVal_proj_false
            (EvalVal.var (x := 0) (v := v0) (by simp [v0])))))
            (evalVal_proj_false (EvalVal.var (x := 0) (v := v0) (by simp [v0])))
        | cons p rem' =>
          rcases p with ⟨k', v'⟩
          have hv'_ty : v'.HasType α := hi.2 _ List.mem_cons_self
          have hrem'_ty : ∀ q ∈ rem', q.2.HasType α :=
            fun q hq ↦ hi.2 q (List.mem_cons_of_mem _ hq)
          refine .case (b := false) (.destrS (evalVal_proj_false (evalVal_proj_false
            (EvalVal.var (x := 0) (v := v0) (by simp [v0]))))) ?_
          let p4 := ValTree.pair (.prod tyNat α) (tyList (.prod tyNat α))
            (.pair tyNat α (ValTree.ofNat k') v') (encNatAlist α rem')
          let ρs := ((ρ'.extend 0 v0).extend 2 .unit).extend 4 p4
          change EvalVal _ ρs _
          have hv0s : EvalVal (.var 0) ρs v0 := EvalVal.var (by simp [ρs, v0])
          have hv4s : EvalVal (.var 4) ρs p4 := EvalVal.var (by simp [ρs, p4])
          have heq : EvalVal (.app eEqNatS (.pair (.proj true (.proj true (.var 0)))
                (.pair (.proj false (.proj true (.var 0))) (.proj true (.proj true (.var 4)))))) ρs
              (ValTree.ofBool (decide (k = k'))) :=
            evalVal_eEqNatS (Or.inl hk)
              (evalVal_pair' (ValTree.hasType_ofNat b)
                (.pair (ValTree.hasType_ofNat k) (ValTree.hasType_ofNat k'))
                (evalVal_proj_true (evalVal_proj_true hv0s))
                (evalVal_pair' (ValTree.hasType_ofNat k) (ValTree.hasType_ofNat k')
                  (evalVal_proj_false (evalVal_proj_true hv0s))
                  (evalVal_proj_true (evalVal_proj_true hv4s))))
          by_cases hkk : k = k'
          · simp only [lookupNatStepFun, hkk, ↓reduceIte]
            refine .case (b := true) (by simpa [hkk, ValTree.ofBool_eq] using heq) ?_
            let ρt := ρs.extend 5 .unit
            change EvalVal _ ρt _
            have hv4t : EvalVal (.var 4) ρt p4 := EvalVal.var (by simp [ρt, ρs, p4])
            exact evalVal_pair' (.pair (hasType_ofBool true) hv'_ty)
              (hasType_encNatAlist hrem'_ty)
              (evalVal_pair' (hasType_ofBool true) hv'_ty (evalVal_eBoolS true ρt)
                (evalVal_proj_false (evalVal_proj_true hv4t)))
              (evalVal_proj_false hv4t)
          · simp only [lookupNatStepFun, hkk, ↓reduceIte]
            refine .case (b := false) (by simpa [hkk, ValTree.ofBool_eq] using heq) ?_
            let ρf := ρs.extend 6 .unit
            change EvalVal _ ρf _
            have hv4f : EvalVal (.var 4) ρf p4 := EvalVal.var (by simp [ρf, ρs, p4])
            exact evalVal_pair' (.pair (hasType_ofBool false) hd_ty)
              (hasType_encNatAlist hrem'_ty)
              (evalVal_pair' (hasType_ofBool false) hd_ty (evalVal_eBoolS false ρf)
                (evalVal_eDefaultS hα ρf))
              (evalVal_proj_false hv4f)
    · have hv0 : EvalVal (.var 0) ρ0 arg0 := EvalVal.var (by simp [ρ0, arg0])
      have hc1 : EvalVal (.pair (.proj true (.var 0)) (.proj true (.proj false (.var 0))))
          ρ0 (.pair tyNat tyNat (ValTree.ofNat b) (ValTree.ofNat k)) :=
        evalVal_pair' (ValTree.hasType_ofNat b) (ValTree.hasType_ofNat k)
          (evalVal_proj_true hv0) (evalVal_proj_true (evalVal_proj_false hv0))
      have hs0 : EvalVal (.pair (.pair (eBoolS false) (eDefaultS α))
            (.proj false (.proj false (.var 0)))) ρ0 (F 0) :=
        evalVal_pair' (.pair (hasType_ofBool false) hd_ty) (hasType_encNatAlist has)
          (evalVal_pair' (hasType_ofBool false) hd_ty (evalVal_eBoolS false ρ0)
            (evalVal_eDefaultS hα ρ0))
          (evalVal_proj_false (evalVal_proj_false hv0))
      exact evalVal_pair' (.pair (ValTree.hasType_ofNat b) (ValTree.hasType_ofNat k))
        (.pair (.pair (hasType_ofBool false) hd_ty) (hasType_encNatAlist has)) hc1 hs0
  have hres := lookupNatStepFun_iter k d b as hlen
  have hp := evalVal_proj_true hiter
  rw [hres] at hp
  cases hf : as.find? (fun p ↦ p.1 == k) with
  | none => simpa [hf] using hp
  | some q => rcases q with ⟨_, _⟩; simpa [hf] using hp

/-- Semantic equation for `encNatAlist`. -/
theorem encNatAlist_eq (α : NormTy) (as : List (ℕ × ValTree)) :
    encNatAlist α as =
      ValTree.ofList (.prod tyNat α) (as.map fun p ↦ .pair tyNat α (ValTree.ofNat p.1) p.2) := rfl

end Papers.arxiv_2205_10348
