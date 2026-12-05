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

public import Papers.arxiv_2205_10348.ListGadgets

/-!
# Serialized Vertex (`tyVertex`) and `VNode` Equality Gadgets

This module defines the `ValTree` encodings of `VNode` (`encVNode`) and reverse-ordered `tyVtg`
node lists (`encVtgNodes`), together with sequential `RS₁⁻` safe-tier constructors (`eVertUnitS`,
`eVertInj1S`, `eVertInj2S`, `eVertPairS`, `eVertMuS`), `EvalVal` branch helpers, and decidable
vertex equality (`eEqVertexS`).

## Main definitions
- `tyVertT1`, `tyVertT2`, `tyVertT3`, `valVertUnit`, `valVertInj1`, `valVertInj2`, `valVertPair`,
  `valVertMu`, `encVNode`, `encVtgNodes`.
- `eVertUnitS`, `eVertInj1S`, `eVertInj2S`, `eVertPairS`, `eVertMuS`, `eEqStrNatBody`,
  `eEqVertexS`, `VNode.boundSize`.

## Main results
- `evalVal_case_true`, `evalVal_case_false`, `encVNode_injective`, plus sequentiality, `RS₁⁻`
  typing, and exact `EvalVal` specifications for all vertex constructors and `eEqVertexS`.
-/

public section

namespace Papers.arxiv_2205_10348

/-! ### `EvalVal` Branch Evaluation Helpers -/

/-- Left-branch evaluation for `Expr.case`, immediately reducing the branch condition. -/
theorem evalVal_case_true {e e₁ e₂ : Expr} {x₁ x₂ : ℕ} {ρ : ValEnv} {t₁ t₂ : NormTy}
    {v w : ValTree} (he : EvalVal e ρ (.inj true t₁ t₂ v))
    (h₁ : EvalVal e₁ (ρ.extend x₁ v) w) :
    EvalVal (.case e x₁ e₁ x₂ e₂) ρ w :=
  .case (b := true) he (by simpa using h₁)

/-- Right-branch evaluation for `Expr.case`, immediately reducing the branch condition. -/
theorem evalVal_case_false {e e₁ e₂ : Expr} {x₁ x₂ : ℕ} {ρ : ValEnv} {t₁ t₂ : NormTy}
    {v w : ValTree} (he : EvalVal e ρ (.inj false t₁ t₂ v))
    (h₂ : EvalVal e₂ (ρ.extend x₂ v) w) :
    EvalVal (.case e x₁ e₁ x₂ e₂) ρ w :=
  .case (b := false) he (by simpa using h₂)

/-! ### Serialized Vertex (`tyVertex`) Values and `VNode` Encodings -/

/-- Third right-nested sum tail inside `tyVertexBody`. -/
@[expose] def tyVertT3 : NormTy :=
  .sum (.prod tyString (.prod tyNat tyNat)) (.prod tyString tyNat)

/-- Second right-nested sum tail inside `tyVertexBody`. -/
@[expose] def tyVertT2 : NormTy :=
  .sum (.prod tyString tyNat) tyVertT3

/-- First right-nested sum tail inside `tyVertexBody`. -/
@[expose] def tyVertT1 : NormTy :=
  .sum (.prod tyString tyNat) tyVertT2

/-- `tyVertT3` is inhabited. -/
@[simp] theorem isInhabited_tyVertT3 : tyVertT3.isInhabited = true := by
  simp [tyVertT3, NormTy.isInhabited]

/-- `tyVertT2` is inhabited. -/
@[simp] theorem isInhabited_tyVertT2 : tyVertT2.isInhabited = true := by
  simp [tyVertT2, NormTy.isInhabited]

/-- `tyVertT1` is inhabited. -/
@[simp] theorem isInhabited_tyVertT1 : tyVertT1.isInhabited = true := by
  simp [tyVertT1, NormTy.isInhabited]

/-- `ValTree` constructor for `VERT_()` (`ms.tex:2366`). -/
@[expose] def valVertUnit : ValTree :=
  .constr (.const tyVertexBody) (.inj true .unit tyVertT1 .unit)

/-- `ValTree` constructor for `VERT_{inj₁}(s, a)` (`ms.tex:2367`). -/
@[expose] def valVertInj1 (s : List Bool) (a : ℕ) : ValTree :=
  .constr (.const tyVertexBody)
    (.inj false .unit tyVertT1
      (.inj true (.prod tyString tyNat) tyVertT2
        (.pair tyString tyNat (ValTree.ofBits s) (ValTree.ofNat a))))

/-- `ValTree` constructor for `VERT_{inj₂}(s, a)` (`ms.tex:2368`). -/
@[expose] def valVertInj2 (s : List Bool) (a : ℕ) : ValTree :=
  .constr (.const tyVertexBody)
    (.inj false .unit tyVertT1
      (.inj false (.prod tyString tyNat) tyVertT2
        (.inj true (.prod tyString tyNat) tyVertT3
          (.pair tyString tyNat (ValTree.ofBits s) (ValTree.ofNat a)))))

/-- `ValTree` constructor for `VERT_{(,)}(s, a₁, a₂)` (`ms.tex:2371`). -/
@[expose] def valVertPair (s : List Bool) (a₁ a₂ : ℕ) : ValTree :=
  .constr (.const tyVertexBody)
    (.inj false .unit tyVertT1
      (.inj false (.prod tyString tyNat) tyVertT2
        (.inj false (.prod tyString tyNat) tyVertT3
          (.inj true (.prod tyString (.prod tyNat tyNat)) (.prod tyString tyNat)
            (.pair tyString (.prod tyNat tyNat) (ValTree.ofBits s)
              (.pair tyNat tyNat (ValTree.ofNat a₁) (ValTree.ofNat a₂)))))))

/-- `ValTree` constructor for `VERT_μ(s, a)` (`ms.tex:2372`). -/
@[expose] def valVertMu (s : List Bool) (a : ℕ) : ValTree :=
  .constr (.const tyVertexBody)
    (.inj false .unit tyVertT1
      (.inj false (.prod tyString tyNat) tyVertT2
        (.inj false (.prod tyString tyNat) tyVertT3
          (.inj false (.prod tyString (.prod tyNat tyNat)) (.prod tyString tyNat)
            (.pair tyString tyNat (ValTree.ofBits s) (ValTree.ofNat a))))))

/-- Encode a `VNode` as a serialized `tyVertex` `ValTree` (`ms.tex:2388-2402`). -/
@[expose] def encVNode : VNode → ValTree
  | .unit => valVertUnit
  | .inj true t₁ t₂ c => valVertInj1 (NormTy.sum t₁ t₂).encodeBits c
  | .inj false t₁ t₂ c => valVertInj2 (NormTy.sum t₁ t₂).encodeBits c
  | .pair t₁ t₂ c₁ c₂ => valVertPair (NormTy.prod t₁ t₂).encodeBits c₁ c₂
  | .constr P c => valVertMu (NormTy.mu P).encodeBits c

/-- `encVNode nd` is well-typed at `tyVertex`. -/
theorem hasType_encVNode (nd : VNode) : (encVNode nd).HasType tyVertex := by
  cases nd with
  | unit => exact .constr (.inj_left .unit)
  | inj b t₁ t₂ c =>
    cases b
    · exact .constr (.inj_right (.inj_right (.inj_left (.pair (hasType_ofBits _)
        (ValTree.hasType_ofNat c)))))
    · exact .constr (.inj_right (.inj_left (.pair (hasType_ofBits _) (ValTree.hasType_ofNat c))))
  | pair t₁ t₂ c₁ c₂ =>
    exact .constr (.inj_right (.inj_right (.inj_right (.inj_left (.pair (hasType_ofBits _)
      (.pair (ValTree.hasType_ofNat c₁) (ValTree.hasType_ofNat c₂)))))))
  | constr P c =>
    exact .constr (.inj_right (.inj_right (.inj_right (.inj_right (.pair (hasType_ofBits _)
      (ValTree.hasType_ofNat c))))))

/-- `encVNode` is injective on `VNode` (by injectivity of `NormTy.encodeBits` and
`ValTree.ofNat`). -/
theorem encVNode_injective : Function.Injective encVNode := by
  have hbits : Function.Injective ValTree.ofBits := by
    intro xs ys h
    induction xs generalizing ys with
    | nil =>
      cases ys with | nil => rfl | cons _ _ => simp [ValTree.ofBits_eq, ValTree.ofList_nil,
                                                 ValTree.ofList_cons] at h
    | cons x xs ih =>
      cases ys with
      | nil => simp [ValTree.ofBits_eq, ValTree.ofList_nil, ValTree.ofList_cons] at h
      | cons y ys =>
        simp only [ValTree.ofBits_eq, List.map_cons, ValTree.ofList_cons,
          ValTree.constr.injEq, ValTree.inj.injEq, ValTree.pair.injEq, true_and] at h
        have hxy : x = y := by
          have := h.1; cases x <;> cases y <;> simp [ValTree.ofBool_eq] at this ⊢
        exact congrArg₂ List.cons hxy (ih h.2)
  have hnat : Function.Injective ValTree.ofNat := fun a b h ↦ by
    have := congrArg ValTree.toNat h; simpa using this
  intro u v h
  cases u with
  | unit =>
    cases v with
    | unit => rfl
    | inj b _ _ _ => cases b <;> simp [encVNode, valVertUnit, valVertInj1, valVertInj2] at h
    | pair _ _ _ _ => simp [encVNode, valVertUnit, valVertPair] at h
    | constr _ _ => simp [encVNode, valVertUnit, valVertMu] at h
  | inj b₁ t₁ t₂ c₁ =>
    cases b₁ <;> cases v with
    | unit => simp [encVNode, valVertUnit, valVertInj1, valVertInj2] at h
    | inj b₂ s₁ s₂ c₂ =>
      cases b₂ <;> simp only [encVNode, valVertInj1, valVertInj2, ValTree.constr.injEq,
        ValTree.inj.injEq, ValTree.pair.injEq, true_and, Bool.false_eq_true,
        Bool.true_eq_false, false_and] at h
      have ht := NormTy.encodeBits_injective (hbits h.1)
      injection ht with h1 h2; subst h1; subst h2; rw [hnat h.2]
    | pair _ _ _ _ => simp [encVNode, valVertInj1, valVertInj2, valVertPair] at h
    | constr _ _ => simp [encVNode, valVertInj1, valVertInj2, valVertMu] at h
  | pair t₁ t₂ c₁ c₂ =>
    cases v with
    | unit => simp [encVNode, valVertUnit, valVertPair] at h
    | inj b₂ _ _ _ => cases b₂ <;> simp [encVNode, valVertInj1, valVertInj2, valVertPair] at h
    | pair s₁ s₂ d₁ d₂ =>
      simp only [encVNode, valVertPair, ValTree.constr.injEq, ValTree.inj.injEq,
        ValTree.pair.injEq, true_and] at h
      have ht := NormTy.encodeBits_injective (hbits h.1)
      injection ht with h1 h2; subst h1; subst h2
      rw [hnat h.2.1, hnat h.2.2]
    | constr _ _ => simp [encVNode, valVertPair, valVertMu] at h
  | constr P₁ c₁ =>
    cases v with
    | unit => simp [encVNode, valVertUnit, valVertMu] at h
    | inj b₂ _ _ _ => cases b₂ <;> simp [encVNode, valVertInj1, valVertInj2, valVertMu] at h
    | pair _ _ _ _ => simp [encVNode, valVertPair, valVertMu] at h
    | constr P₂ c₂ =>
      simp only [encVNode, valVertMu, ValTree.constr.injEq, ValTree.inj.injEq,
        ValTree.pair.injEq, true_and] at h
      have ht := NormTy.encodeBits_injective (hbits h.1)
      injection ht with hP; subst hP; rw [hnat h.2]

/-- Reverse-ordered `tyVtg` encoding `[u_{n-1}, ..., u_0]` of a list of `VNode`s
`nodes = [u_0, ..., u_{n-1}]`. -/
@[expose] def encVtgNodes (nodes : List VNode) : ValTree :=
  ValTree.ofList tyVertex (nodes.reverse.map encVNode)

/-- `encVtgNodes nodes` has type `tyVtg`. -/
theorem hasType_encVtgNodes (nodes : List VNode) : (encVtgNodes nodes).HasType tyVtg :=
  hasType_ofList fun u hu ↦ by
    obtain ⟨nd, _, rfl⟩ := List.mem_map.mp hu; exact hasType_encVNode nd

/-! ### Safe `RS₁⁻` Vertex Constructors -/

/-- Safe `RS₁⁻` constructor for `VERT_()`. -/
@[expose] def eVertUnitS : Expr :=
  .constrS (.const tyVertexBody) (.inj true .unit tyVertT1 eUnitS)

/-- Safe `RS₁⁻` constructor for `VERT_{inj₁}(es, ea)`. -/
@[expose] def eVertInj1S (es ea : Expr) : Expr :=
  .constrS (.const tyVertexBody)
    (.inj false .unit tyVertT1 (.inj true (.prod tyString tyNat) tyVertT2 (.pair es ea)))

/-- Safe `RS₁⁻` constructor for `VERT_{inj₂}(es, ea)`. -/
@[expose] def eVertInj2S (es ea : Expr) : Expr :=
  .constrS (.const tyVertexBody)
    (.inj false .unit tyVertT1
      (.inj false (.prod tyString tyNat) tyVertT2
        (.inj true (.prod tyString tyNat) tyVertT3 (.pair es ea))))

/-- Safe `RS₁⁻` constructor for `VERT_{(,)}(es, ea₁, ea₂)`. -/
@[expose] def eVertPairS (es ea₁ ea₂ : Expr) : Expr :=
  .constrS (.const tyVertexBody)
    (.inj false .unit tyVertT1
      (.inj false (.prod tyString tyNat) tyVertT2
        (.inj false (.prod tyString tyNat) tyVertT3
          (.inj true (.prod tyString (.prod tyNat tyNat)) (.prod tyString tyNat)
            (.pair es (.pair ea₁ ea₂))))))

/-- Safe `RS₁⁻` constructor for `VERT_μ(es, ea)`. -/
@[expose] def eVertMuS (es ea : Expr) : Expr :=
  .constrS (.const tyVertexBody)
    (.inj false .unit tyVertT1
      (.inj false (.prod tyString tyNat) tyVertT2
        (.inj false (.prod tyString tyNat) tyVertT3
          (.inj false (.prod tyString (.prod tyNat tyNat)) (.prod tyString tyNat)
            (.pair es ea)))))

/-- `eVertUnitS` has sequential folds after erasure. -/
@[simp] theorem seq_eVertUnitS : eVertUnitS.eraseRS1.allFoldsSequential = true := rfl

/-- `eVertInj1S` preserves sequentiality after erasure. -/
theorem seq_eVertInj1S {es ea : Expr} (h₁ : es.eraseRS1.allFoldsSequential = true)
    (h₂ : ea.eraseRS1.allFoldsSequential = true) :
    (eVertInj1S es ea).eraseRS1.allFoldsSequential = true := by
  simp [eVertInj1S, h₁, h₂]

/-- `eVertInj2S` preserves sequentiality after erasure. -/
theorem seq_eVertInj2S {es ea : Expr} (h₁ : es.eraseRS1.allFoldsSequential = true)
    (h₂ : ea.eraseRS1.allFoldsSequential = true) :
    (eVertInj2S es ea).eraseRS1.allFoldsSequential = true := by
  simp [eVertInj2S, h₁, h₂]

/-- `eVertPairS` preserves sequentiality after erasure. -/
theorem seq_eVertPairS {es ea₁ ea₂ : Expr} (h₁ : es.eraseRS1.allFoldsSequential = true)
    (h₂ : ea₁.eraseRS1.allFoldsSequential = true)
    (h₃ : ea₂.eraseRS1.allFoldsSequential = true) :
    (eVertPairS es ea₁ ea₂).eraseRS1.allFoldsSequential = true := by
  simp [eVertPairS, h₁, h₂, h₃]

/-- `eVertMuS` preserves sequentiality after erasure. -/
theorem seq_eVertMuS {es ea : Expr} (h₁ : es.eraseRS1.allFoldsSequential = true)
    (h₂ : ea.eraseRS1.allFoldsSequential = true) :
    (eVertMuS es ea).eraseRS1.allFoldsSequential = true := by
  simp [eVertMuS, h₁, h₂]

/-- Typing of `eVertUnitS`. -/
theorem hasTypeRS1_eVertUnitS (Γ : Ctx RTy) :
    HasTypeRS1 Γ eVertUnitS (.ground (safeTy tyVertex)) :=
  .constrS isInhabited_tyVertex (hasTypeRS1_injS (b := true) rfl isInhabited_tyVertT1
    (hasTypeRS1_eUnitS Γ))

/-- Typing of `eVertInj1S`. -/
theorem hasTypeRS1_eVertInj1S {Γ : Ctx RTy} {es ea : Expr}
    (hs : HasTypeRS1 Γ es (.ground (safeTy tyString)))
    (ha : HasTypeRS1 Γ ea (.ground (safeTy tyNat))) :
    HasTypeRS1 Γ (eVertInj1S es ea) (.ground (safeTy tyVertex)) :=
  .constrS isInhabited_tyVertex (hasTypeRS1_injS (b := false) rfl isInhabited_tyVertT1
    (hasTypeRS1_injS (b := true) (by simp [NormTy.isInhabited]) isInhabited_tyVertT2
      (.pair hs ha)))

/-- Typing of `eVertInj2S`. -/
theorem hasTypeRS1_eVertInj2S {Γ : Ctx RTy} {es ea : Expr}
    (hs : HasTypeRS1 Γ es (.ground (safeTy tyString)))
    (ha : HasTypeRS1 Γ ea (.ground (safeTy tyNat))) :
    HasTypeRS1 Γ (eVertInj2S es ea) (.ground (safeTy tyVertex)) :=
  .constrS isInhabited_tyVertex (hasTypeRS1_injS (b := false) rfl isInhabited_tyVertT1
    (hasTypeRS1_injS (b := false) (by simp [NormTy.isInhabited]) isInhabited_tyVertT2
      (hasTypeRS1_injS (b := true) (by simp [NormTy.isInhabited]) isInhabited_tyVertT3
        (.pair hs ha))))

/-- Typing of `eVertPairS`. -/
theorem hasTypeRS1_eVertPairS {Γ : Ctx RTy} {es ea₁ ea₂ : Expr}
    (hs : HasTypeRS1 Γ es (.ground (safeTy tyString)))
    (ha₁ : HasTypeRS1 Γ ea₁ (.ground (safeTy tyNat)))
    (ha₂ : HasTypeRS1 Γ ea₂ (.ground (safeTy tyNat))) :
    HasTypeRS1 Γ (eVertPairS es ea₁ ea₂) (.ground (safeTy tyVertex)) :=
  .constrS isInhabited_tyVertex (hasTypeRS1_injS (b := false) rfl isInhabited_tyVertT1
    (hasTypeRS1_injS (b := false) (by simp [NormTy.isInhabited]) isInhabited_tyVertT2
      (hasTypeRS1_injS (b := false) (by simp [NormTy.isInhabited]) isInhabited_tyVertT3
        (hasTypeRS1_injS (b := true) (by simp [NormTy.isInhabited]) (by simp [NormTy.isInhabited])
          (.pair hs (.pair ha₁ ha₂))))))

/-- Typing of `eVertMuS`. -/
theorem hasTypeRS1_eVertMuS {Γ : Ctx RTy} {es ea : Expr}
    (hs : HasTypeRS1 Γ es (.ground (safeTy tyString)))
    (ha : HasTypeRS1 Γ ea (.ground (safeTy tyNat))) :
    HasTypeRS1 Γ (eVertMuS es ea) (.ground (safeTy tyVertex)) :=
  .constrS isInhabited_tyVertex (hasTypeRS1_injS (b := false) rfl isInhabited_tyVertT1
    (hasTypeRS1_injS (b := false) (by simp [NormTy.isInhabited]) isInhabited_tyVertT2
      (hasTypeRS1_injS (b := false) (by simp [NormTy.isInhabited]) isInhabited_tyVertT3
        (hasTypeRS1_injS (b := false) (by simp [NormTy.isInhabited]) (by simp [NormTy.isInhabited])
          (.pair hs ha)))))

/-- Exact `EvalVal` semantics of `eVertUnitS`. -/
theorem evalVal_eVertUnitS (ρ : ValEnv) : EvalVal eVertUnitS ρ valVertUnit :=
  .constrS (.inj (evalVal_eUnitS ρ))

/-- Exact `EvalVal` semantics of `eVertInj1S`. -/
theorem evalVal_eVertInj1S {es ea : Expr} {ρ : ValEnv} {s : List Bool} {a : ℕ}
    (hs : EvalVal es ρ (ValTree.ofBits s)) (ha : EvalVal ea ρ (ValTree.ofNat a)) :
    EvalVal (eVertInj1S es ea) ρ (valVertInj1 s a) :=
  .constrS (.inj (.inj (evalVal_pair' (hasType_ofBits s) (ValTree.hasType_ofNat a) hs ha)))

/-- Exact `EvalVal` semantics of `eVertInj2S`. -/
theorem evalVal_eVertInj2S {es ea : Expr} {ρ : ValEnv} {s : List Bool} {a : ℕ}
    (hs : EvalVal es ρ (ValTree.ofBits s)) (ha : EvalVal ea ρ (ValTree.ofNat a)) :
    EvalVal (eVertInj2S es ea) ρ (valVertInj2 s a) :=
  .constrS (.inj (.inj (.inj (evalVal_pair' (hasType_ofBits s) (ValTree.hasType_ofNat a) hs ha))))

/-- Exact `EvalVal` semantics of `eVertPairS`. -/
theorem evalVal_eVertPairS {es ea₁ ea₂ : Expr} {ρ : ValEnv} {s : List Bool} {a₁ a₂ : ℕ}
    (hs : EvalVal es ρ (ValTree.ofBits s)) (ha₁ : EvalVal ea₁ ρ (ValTree.ofNat a₁))
    (ha₂ : EvalVal ea₂ ρ (ValTree.ofNat a₂)) :
    EvalVal (eVertPairS es ea₁ ea₂) ρ (valVertPair s a₁ a₂) :=
  .constrS (.inj (.inj (.inj (.inj (evalVal_pair' (hasType_ofBits s)
    (.pair (ValTree.hasType_ofNat a₁) (ValTree.hasType_ofNat a₂)) hs
    (evalVal_pair' (ValTree.hasType_ofNat a₁) (ValTree.hasType_ofNat a₂) ha₁ ha₂))))))

/-- Exact `EvalVal` semantics of `eVertMuS`. -/
theorem evalVal_eVertMuS {es ea : Expr} {ρ : ValEnv} {s : List Bool} {a : ℕ}
    (hs : EvalVal es ρ (ValTree.ofBits s)) (ha : EvalVal ea ρ (ValTree.ofNat a)) :
    EvalVal (eVertMuS es ea) ρ (valVertMu s a) :=
  .constrS (.inj (.inj (.inj (.inj
    (evalVal_pair' (hasType_ofBits s) (ValTree.hasType_ofNat a) hs ha)))))

/-! ### Safe Vertex Equality -/

/-- Helper expression comparing `(tyString × tyNat)` pairs under clock `.proj true (.var 0)`. -/
@[expose] def eEqStrNatBody (x y : ℕ) : Expr :=
  .app eAndBoolS (.pair
    (.app eEqStringS (.pair (.proj true (.var 0))
      (.pair (.proj true (.var x)) (.proj true (.var y)))))
    (.app eEqNatS (.pair (.proj true (.var 0))
      (.pair (.proj false (.var x)) (.proj false (.var y))))))

/-- Clocked safe vertex equality
`eEqVertexS : tyNat × safe(tyVertex × tyVertex) → safe(tyBool)`. -/
@[expose] def eEqVertexS : Expr :=
  let dL := Expr.destrS (.const tyVertexBody) (.proj true (.proj false (.var 0)))
  let dR := Expr.destrS (.const tyVertexBody) (.proj false (.proj false (.var 0)))
  .lam 0
    (.case dL
      1 (.case dR 2 (eBoolS true) 3 (eBoolS false))
      4 (.case dR 5 (eBoolS false) 6
          (.case (.var 4)
            7 (.case (.var 6) 8 (eEqStrNatBody 7 8) 9 (eBoolS false))
            10 (.case (.var 6) 11 (eBoolS false) 12
                (.case (.var 10)
                  13 (.case (.var 12) 14 (eEqStrNatBody 13 14) 15 (eBoolS false))
                  16 (.case (.var 12) 17 (eBoolS false) 18
                      (.case (.var 16)
                        19 (.case (.var 18) 20
                              (.app eAndBoolS (.pair
                                (.app eEqStringS (.pair (.proj true (.var 0))
                                  (.pair (.proj true (.var 19)) (.proj true (.var 20)))))
                                (.app eAndBoolS (.pair
                                  (.app eEqNatS (.pair (.proj true (.var 0))
                                    (.pair (.proj true (.proj false (.var 19)))
                                      (.proj true (.proj false (.var 20))))))
                                  (.app eEqNatS (.pair (.proj true (.var 0))
                                    (.pair (.proj false (.proj false (.var 19)))
                                      (.proj false (.proj false (.var 20))))))))))
                              21 (eBoolS false))
                        22 (.case (.var 18) 23 (eBoolS false) 24 (eEqStrNatBody 22 24)))))))))

/-- `eEqVertexS` has sequential folds after erasure. -/
theorem seq_eEqVertexS : eEqVertexS.eraseRS1.allFoldsSequential = true := by
  simp [eEqVertexS, eEqStrNatBody, seq_eAndBoolS, seq_eEqStringS, seq_eEqNatS]

/-- Typing of `eEqVertexS`. -/
theorem hasTypeRS1_eEqVertexS (Γ : Ctx RTy) :
    HasTypeRS1 Γ eEqVertexS
      (.arrow (.prod (.normMu polyNat) (safeTy (.prod tyVertex tyVertex))) (safeTy tyBool)) := by
  have hDom : (RTy.prod (.normMu polyNat) (safeTy (.prod tyVertex tyVertex))).isInhabited =
      true := by
    simp [show (RTy.normMu polyNat).isInhabited = true from isInhabited_tyNat]
  refine .lam hDom ?_
  let Γ₀ := Γ.extend 0 (.prod (.normMu polyNat) (safeTy (.prod tyVertex tyVertex)))
  change HasTypeRS1 Γ₀ _ _
  have hb0 : ∀ Γ',
      Γ'.lookup 0 = some (.prod (.normMu polyNat) (safeTy (.prod tyVertex tyVertex))) →
      HasTypeRS1 Γ' (.proj true (.var 0)) (.ground (.normMu polyNat)) :=
    fun _ h0 ↦ .proj (b := true) (.var h0 hDom)
  have hps : ∀ Γ',
      Γ'.lookup 0 = some (.prod (.normMu polyNat) (safeTy (.prod tyVertex tyVertex))) →
      HasTypeRS1 Γ' (.proj false (.var 0)) (.ground (.prod (safeTy tyVertex) (safeTy tyVertex))) :=
    fun _ h0 ↦ .proj (b := false) (.var (by simpa [safeTy_prod] using h0) hDom)
  have hdL : HasTypeRS1 Γ₀ (.destrS (.const tyVertexBody) (.proj true (.proj false (.var 0))))
      (.ground (.sum (safeTy .unit) (safeTy tyVertT1))) :=
    HasTypeRSExt.destrS (I := primNone) (P := .const tyVertexBody)
      (.proj (b := true) (hps Γ₀ (by simp [Γ₀])))
  have hdR : ∀ Γ',
      Γ'.lookup 0 = some (.prod (.normMu polyNat) (safeTy (.prod tyVertex tyVertex))) →
      HasTypeRS1 Γ' (.destrS (.const tyVertexBody) (.proj false (.proj false (.var 0))))
        (.ground (.sum (safeTy .unit) (safeTy tyVertT1))) := fun _ h0 ↦
    HasTypeRSExt.destrS (I := primNone) (P := .const tyVertexBody) (.proj (b := false) (hps _ h0))
  have heqSN : ∀ {Γ' x y},
      Γ'.lookup 0 = some (.prod (.normMu polyNat) (safeTy (.prod tyVertex tyVertex))) →
      Γ'.lookup x = some (safeTy (.prod tyString tyNat)) →
      Γ'.lookup y = some (safeTy (.prod tyString tyNat)) →
      HasTypeRS1 Γ' (eEqStrNatBody x y) (.ground (safeTy tyBool)) := fun {Γ' x y} h0 hx hy ↦ by
    have hvx : HasTypeRS1 Γ' (.var x) (.ground (.prod (safeTy tyString) (safeTy tyNat))) :=
      .var (by simpa [safeTy_prod] using hx) (by simp)
    have hvy : HasTypeRS1 Γ' (.var y) (.ground (.prod (safeTy tyString) (safeTy tyNat))) :=
      .var (by simpa [safeTy_prod] using hy) (by simp)
    exact .app (hasTypeRS1_eAndBoolS Γ') (.pair
      (.app (hasTypeRS1_eEqStringS Γ')
        (.pair (hb0 Γ' h0) (.pair (.proj (b := true) hvx) (.proj (b := true) hvy))))
      (.app (hasTypeRS1_eEqNatS Γ')
        (.pair (hb0 Γ' h0) (.pair (.proj (b := false) hvx) (.proj (b := false) hvy)))))
  refine .case (Or.inr (by simp)) hdL
    (.case (Or.inr (by simp)) (hdR _ (by simp [Γ₀])) (hasTypeRS1_eBoolS true _)
      (hasTypeRS1_eBoolS false _)) ?_
  refine .case (Or.inr (by simp)) (hdR _ (by simp [Γ₀])) (hasTypeRS1_eBoolS false _) ?_
  refine .case (Or.inr (by simp))
    (.var (γ := .sum (safeTy (.prod tyString tyNat)) (safeTy tyVertT2))
      (by simp [Γ₀, tyVertT1, safeTy_sum]) (by simp)) ?_ ?_
  · refine .case (Or.inr (by simp))
      (.var (γ := .sum (safeTy (.prod tyString tyNat)) (safeTy tyVertT2))
        (by simp [Γ₀, tyVertT1, safeTy_sum]) (by simp))
      (heqSN (by simp [Γ₀]) (by simp) (by simp)) (hasTypeRS1_eBoolS false _)
  · refine .case (Or.inr (by simp))
      (.var (γ := .sum (safeTy (.prod tyString tyNat)) (safeTy tyVertT2))
        (by simp [Γ₀, tyVertT1, safeTy_sum]) (by simp))
      (hasTypeRS1_eBoolS false _) ?_
    refine .case (Or.inr (by simp))
      (.var (γ := .sum (safeTy (.prod tyString tyNat)) (safeTy tyVertT3))
        (by simp [Γ₀, tyVertT2, safeTy_sum]) (by simp)) ?_ ?_
    · refine .case (Or.inr (by simp))
        (.var (γ := .sum (safeTy (.prod tyString tyNat)) (safeTy tyVertT3))
          (by simp [Γ₀, tyVertT2, safeTy_sum]) (by simp))
        (heqSN (by simp [Γ₀]) (by simp) (by simp)) (hasTypeRS1_eBoolS false _)
    · refine .case (Or.inr (by simp))
        (.var (γ := .sum (safeTy (.prod tyString tyNat)) (safeTy tyVertT3))
          (by simp [Γ₀, tyVertT2, safeTy_sum]) (by simp))
        (hasTypeRS1_eBoolS false _) ?_
      refine .case (Or.inr (by simp))
        (.var (γ := .sum (safeTy (.prod tyString (.prod tyNat tyNat)))
            (safeTy (.prod tyString tyNat)))
          (by simp [Γ₀, tyVertT3, safeTy_sum]) (by simp)) ?_ ?_
      · refine .case (Or.inr (by simp))
          (.var (γ := .sum (safeTy (.prod tyString (.prod tyNat tyNat)))
              (safeTy (.prod tyString tyNat)))
            (by simp [Γ₀, tyVertT3, safeTy_sum]) (by simp)) ?_
          (hasTypeRS1_eBoolS false _)
        have hpair : ∀ {Γ' : Ctx RTy},
            Γ'.lookup 0 = some (.prod (.normMu polyNat) (safeTy (.prod tyVertex tyVertex))) →
            Γ'.lookup 19 = some (safeTy (.prod tyString (.prod tyNat tyNat))) →
            Γ'.lookup 20 = some (safeTy (.prod tyString (.prod tyNat tyNat))) →
            HasTypeRS1 Γ' (.app eAndBoolS (.pair
              (.app eEqStringS (.pair (.proj true (.var 0))
                (.pair (.proj true (.var 19)) (.proj true (.var 20)))))
              (.app eAndBoolS (.pair
                (.app eEqNatS (.pair (.proj true (.var 0))
                  (.pair (.proj true (.proj false (.var 19)))
                    (.proj true (.proj false (.var 20))))))
                (.app eEqNatS (.pair (.proj true (.var 0))
                  (.pair (.proj false (.proj false (.var 19)))
                    (.proj false (.proj false (.var 20))))))))))
              (.ground (safeTy tyBool)) := fun {Γ'} h0 h19 h20 ↦ by
          have hv19 : HasTypeRS1 Γ' (.var 19)
              (.ground (.prod (safeTy tyString) (.prod (safeTy tyNat) (safeTy tyNat)))) :=
            .var (by simpa [safeTy_prod] using h19) (by simp)
          have hv20 : HasTypeRS1 Γ' (.var 20)
              (.ground (.prod (safeTy tyString) (.prod (safeTy tyNat) (safeTy tyNat)))) :=
            .var (by simpa [safeTy_prod] using h20) (by simp)
          exact .app (hasTypeRS1_eAndBoolS Γ') (.pair
            (.app (hasTypeRS1_eEqStringS Γ') (.pair (hb0 Γ' h0)
              (.pair (.proj (b := true) hv19) (.proj (b := true) hv20))))
            (.app (hasTypeRS1_eAndBoolS Γ') (.pair
              (.app (hasTypeRS1_eEqNatS Γ') (.pair (hb0 Γ' h0)
                (.pair (.proj (b := true) (.proj (b := false) hv19))
                  (.proj (b := true) (.proj (b := false) hv20)))))
              (.app (hasTypeRS1_eEqNatS Γ') (.pair (hb0 Γ' h0)
                (.pair (.proj (b := false) (.proj (b := false) hv19))
                  (.proj (b := false) (.proj (b := false) hv20))))))))
        exact hpair (by simp [Γ₀]) (by simp) (by simp)
      · refine .case (Or.inr (by simp))
          (.var (γ := .sum (safeTy (.prod tyString (.prod tyNat tyNat)))
              (safeTy (.prod tyString tyNat)))
            (by simp [Γ₀, tyVertT3, safeTy_sum]) (by simp))
          (hasTypeRS1_eBoolS false _) (heqSN (by simp [Γ₀]) (by simp) (by simp))

/-- Maximum string/address size inside a `VNode`. -/
@[expose] def VNode.boundSize : VNode → ℕ
  | .unit => 0
  | .inj _ t₁ t₂ c => max (NormTy.sum t₁ t₂).encodeBits.length c
  | .pair t₁ t₂ c₁ c₂ => max (NormTy.prod t₁ t₂).encodeBits.length (max c₁ c₂)
  | .constr P c => max (NormTy.mu P).encodeBits.length c

/-- Exact `EvalVal` semantics of `eEqVertexS` on encoded `VNode`s bounded by `b`. -/
theorem evalVal_eEqVertexS {e : Expr} {ρ : ValEnv} {b : ℕ} {u v : VNode}
    (hu : u.boundSize ≤ b)
    (he : EvalVal e ρ (.pair tyNat (.prod tyVertex tyVertex) (ValTree.ofNat b)
      (.pair tyVertex tyVertex (encVNode u) (encVNode v)))) :
    EvalVal (.app eEqVertexS e) ρ (ValTree.ofBool (decide (u = v))) := by
  let arg0 := ValTree.pair tyNat (.prod tyVertex tyVertex) (ValTree.ofNat b)
    (.pair tyVertex tyVertex (encVNode u) (encVNode v))
  refine .app he ?_
  have heqSN : ∀ {ρ' : ValEnv} {x y : ℕ} {s₁ s₂ : List Bool} {a₁ a₂ : ℕ},
      s₁.length ≤ b → a₁ ≤ b →
      ρ'.lookup 0 = some arg0 →
      ρ'.lookup x = some (.pair tyString tyNat (ValTree.ofBits s₁) (ValTree.ofNat a₁)) →
      ρ'.lookup y = some (.pair tyString tyNat (ValTree.ofBits s₂) (ValTree.ofNat a₂)) →
      EvalVal (eEqStrNatBody x y) ρ'
        (ValTree.ofBool (decide (s₁ = s₂) && decide (a₁ = a₂))) :=
    fun {ρ' x y s₁ s₂ a₁ a₂} hs₁ ha₁ h0 hx hy ↦
      evalVal_eAndBoolS (evalVal_pair' (hasType_ofBool _) (hasType_ofBool _)
        (evalVal_eEqStringS (Or.inl hs₁)
          (evalVal_pair' (ValTree.hasType_ofNat b)
            (.pair (hasType_ofBits s₁) (hasType_ofBits s₂))
            (evalVal_proj_true (.var h0))
            (evalVal_pair' (hasType_ofBits s₁) (hasType_ofBits s₂)
              (evalVal_proj_true (.var hx)) (evalVal_proj_true (.var hy)))))
        (evalVal_eEqNatS (Or.inl ha₁)
          (evalVal_pair' (ValTree.hasType_ofNat b)
            (.pair (ValTree.hasType_ofNat a₁) (ValTree.hasType_ofNat a₂))
            (evalVal_proj_true (.var h0))
            (evalVal_pair' (ValTree.hasType_ofNat a₁) (ValTree.hasType_ofNat a₂)
              (evalVal_proj_false (.var hx)) (evalVal_proj_false (.var hy))))))
  have hdL : ∀ ρ', ρ'.lookup 0 = some arg0 →
      EvalVal (.proj true (.proj false (.var 0))) ρ' (encVNode u) :=
    fun _ h0 ↦ evalVal_proj_true (evalVal_proj_false (.var h0))
  have hdR : ∀ ρ', ρ'.lookup 0 = some arg0 →
      EvalVal (.proj false (.proj false (.var 0))) ρ' (encVNode v) :=
    fun _ h0 ↦ evalVal_proj_false (evalVal_proj_false (.var h0))
  cases u with
  | unit =>
    refine evalVal_case_true (.destrS (hdL _ (by simp [arg0]))) ?_
    cases v with
    | unit =>
      exact evalVal_case_true (.destrS (hdR _ (by simp [arg0])))
        (by simpa using evalVal_eBoolS true _)
    | inj b₂ _ _ _ =>
      cases b₂ <;> exact evalVal_case_false (.destrS (hdR _ (by simp [arg0])))
        (by simpa using evalVal_eBoolS false _)
    | pair _ _ _ _ | constr _ _ =>
      exact evalVal_case_false (.destrS (hdR _ (by simp [arg0])))
        (by simpa using evalVal_eBoolS false _)
  | inj b₁ t₁ t₂ c₁ =>
    simp only [VNode.boundSize, max_le_iff] at hu
    cases b₁ with
    | true =>
      refine evalVal_case_false (.destrS (hdL _ (by simp [arg0]))) ?_
      cases v with
      | unit =>
        exact evalVal_case_true (.destrS (hdR _ (by simp [arg0])))
          (by simpa using evalVal_eBoolS false _)
      | inj b₂ s₁ s₂ c₂ =>
        cases b₂ with
        | true =>
          refine evalVal_case_false (.destrS (hdR _ (by simp [arg0]))) ?_
          refine evalVal_case_true (.var rfl) ?_
          refine evalVal_case_true (.var rfl) ?_
          have hdec : (decide ((NormTy.sum t₁ t₂).encodeBits =
              (NormTy.sum s₁ s₂).encodeBits) && decide (c₁ = c₂)) =
              decide (VNode.inj true t₁ t₂ c₁ = VNode.inj true s₁ s₂ c₂) := by
            by_cases h1 : NormTy.sum t₁ t₂ = NormTy.sum s₁ s₂
            · injection h1 with h1a h1b; subst h1a; subst h1b; simp
            · have hne : (NormTy.sum t₁ t₂).encodeBits ≠ (NormTy.sum s₁ s₂).encodeBits :=
                fun heq ↦ h1 (NormTy.encodeBits_injective heq)
              have hne2 : VNode.inj true t₁ t₂ c₁ ≠ VNode.inj true s₁ s₂ c₂ := by
                intro heq; injection heq; apply h1; congr
              simp [hne, hne2]
          rw [← hdec]
          exact heqSN hu.1 hu.2 rfl rfl rfl
        | false =>
          refine evalVal_case_false (.destrS (hdR _ (by simp [arg0]))) ?_
          refine evalVal_case_true (.var rfl) ?_
          exact evalVal_case_false (.var rfl) (by simpa using evalVal_eBoolS false _)
      | pair _ _ _ _ | constr _ _ =>
        refine evalVal_case_false (.destrS (hdR _ (by simp [arg0]))) ?_
        refine evalVal_case_true (.var rfl) ?_
        exact evalVal_case_false (.var rfl) (by simpa using evalVal_eBoolS false _)
    | false =>
      refine evalVal_case_false (.destrS (hdL _ (by simp [arg0]))) ?_
      cases v with
      | unit =>
        exact evalVal_case_true (.destrS (hdR _ (by simp [arg0])))
          (by simpa using evalVal_eBoolS false _)
      | inj b₂ s₁ s₂ c₂ =>
        cases b₂ with
        | true =>
          refine evalVal_case_false (.destrS (hdR _ (by simp [arg0]))) ?_
          refine evalVal_case_false (.var rfl) ?_
          exact evalVal_case_true (.var rfl) (by simpa using evalVal_eBoolS false _)
        | false =>
          refine evalVal_case_false (.destrS (hdR _ (by simp [arg0]))) ?_
          refine evalVal_case_false (.var rfl) ?_
          refine evalVal_case_false (.var rfl) ?_
          refine evalVal_case_true (.var rfl) ?_
          refine evalVal_case_true (.var rfl) ?_
          have hdec : (decide ((NormTy.sum t₁ t₂).encodeBits =
              (NormTy.sum s₁ s₂).encodeBits) && decide (c₁ = c₂)) =
              decide (VNode.inj false t₁ t₂ c₁ = VNode.inj false s₁ s₂ c₂) := by
            by_cases h1 : NormTy.sum t₁ t₂ = NormTy.sum s₁ s₂
            · injection h1 with h1a h1b; subst h1a; subst h1b; simp
            · have hne : (NormTy.sum t₁ t₂).encodeBits ≠ (NormTy.sum s₁ s₂).encodeBits :=
                fun heq ↦ h1 (NormTy.encodeBits_injective heq)
              have hne2 : VNode.inj false t₁ t₂ c₁ ≠ VNode.inj false s₁ s₂ c₂ := by
                intro heq; injection heq; apply h1; congr
              simp [hne, hne2]
          rw [← hdec]
          exact heqSN hu.1 hu.2 rfl rfl rfl
      | pair _ _ _ _ | constr _ _ =>
        refine evalVal_case_false (.destrS (hdR _ (by simp [arg0]))) ?_
        refine evalVal_case_false (.var rfl) ?_
        refine evalVal_case_false (.var rfl) ?_
        refine evalVal_case_true (.var rfl) ?_
        exact evalVal_case_false (.var rfl) (by simpa using evalVal_eBoolS false _)
  | pair t₁ t₂ c₁ c₂ =>
    simp only [VNode.boundSize, max_le_iff] at hu
    refine evalVal_case_false (.destrS (hdL _ (by simp [arg0]))) ?_
    cases v with
    | unit =>
      exact evalVal_case_true (.destrS (hdR _ (by simp [arg0])))
        (by simpa using evalVal_eBoolS false _)
    | inj b₂ _ _ _ =>
      cases b₂ with
      | true =>
        refine evalVal_case_false (.destrS (hdR _ (by simp [arg0]))) ?_
        refine evalVal_case_false (.var rfl) ?_
        exact evalVal_case_true (.var rfl) (by simpa using evalVal_eBoolS false _)
      | false =>
        refine evalVal_case_false (.destrS (hdR _ (by simp [arg0]))) ?_
        refine evalVal_case_false (.var rfl) ?_
        refine evalVal_case_false (.var rfl) ?_
        refine evalVal_case_false (.var rfl) ?_
        exact evalVal_case_true (.var rfl) (by simpa using evalVal_eBoolS false _)
    | pair s₁ s₂ d₁ d₂ =>
      refine evalVal_case_false (.destrS (hdR _ (by simp [arg0]))) ?_
      refine evalVal_case_false (.var rfl) ?_
      refine evalVal_case_false (.var rfl) ?_
      refine evalVal_case_false (.var rfl) ?_
      refine evalVal_case_false (.var rfl) ?_
      refine evalVal_case_true (.var rfl) ?_
      refine evalVal_case_true (.var rfl) ?_
      let v19 := ValTree.pair tyString (.prod tyNat tyNat)
        (ValTree.ofBits (NormTy.prod t₁ t₂).encodeBits)
        (.pair tyNat tyNat (ValTree.ofNat c₁) (ValTree.ofNat c₂))
      let v20 := ValTree.pair tyString (.prod tyNat tyNat)
        (ValTree.ofBits (NormTy.prod s₁ s₂).encodeBits)
        (.pair tyNat tyNat (ValTree.ofNat d₁) (ValTree.ofNat d₂))
      have hpair : ∀ {ρp : ValEnv}, ρp.lookup 0 = some arg0 →
          ρp.lookup 19 = some v19 → ρp.lookup 20 = some v20 →
          EvalVal (.app eAndBoolS (.pair
            (.app eEqStringS (.pair (.proj true (.var 0))
              (.pair (.proj true (.var 19)) (.proj true (.var 20)))))
            (.app eAndBoolS (.pair
              (.app eEqNatS (.pair (.proj true (.var 0))
                (.pair (.proj true (.proj false (.var 19)))
                  (.proj true (.proj false (.var 20))))))
              (.app eEqNatS (.pair (.proj true (.var 0))
                (.pair (.proj false (.proj false (.var 19)))
                  (.proj false (.proj false (.var 20)))))))))) ρp
            (ValTree.ofBool (decide
              (VNode.pair t₁ t₂ c₁ c₂ = VNode.pair s₁ s₂ d₁ d₂))) := by
        intro ρp h0 h19 h20
        have hstr : EvalVal (.app eEqStringS (.pair (.proj true (.var 0))
              (.pair (.proj true (.var 19)) (.proj true (.var 20))))) ρp
            (ValTree.ofBool (decide ((NormTy.prod t₁ t₂).encodeBits =
              (NormTy.prod s₁ s₂).encodeBits))) :=
          evalVal_eEqStringS (Or.inl hu.1)
            (evalVal_pair' (ValTree.hasType_ofNat b) (.pair (hasType_ofBits _) (hasType_ofBits _))
              (evalVal_proj_true (.var h0))
              (evalVal_pair' (hasType_ofBits _) (hasType_ofBits _)
                (evalVal_proj_true (.var h19)) (evalVal_proj_true (.var h20))))
        have hnat1 : EvalVal (.app eEqNatS (.pair (.proj true (.var 0))
              (.pair (.proj true (.proj false (.var 19)))
                (.proj true (.proj false (.var 20)))))) ρp
            (ValTree.ofBool (decide (c₁ = d₁))) :=
          evalVal_eEqNatS (Or.inl hu.2.1)
            (evalVal_pair' (ValTree.hasType_ofNat b)
              (.pair (ValTree.hasType_ofNat c₁) (ValTree.hasType_ofNat d₁))
              (evalVal_proj_true (.var h0))
              (evalVal_pair' (ValTree.hasType_ofNat c₁) (ValTree.hasType_ofNat d₁)
                (evalVal_proj_true (evalVal_proj_false (.var h19)))
                (evalVal_proj_true (evalVal_proj_false (.var h20)))))
        have hnat2 : EvalVal (.app eEqNatS (.pair (.proj true (.var 0))
              (.pair (.proj false (.proj false (.var 19)))
                (.proj false (.proj false (.var 20)))))) ρp
            (ValTree.ofBool (decide (c₂ = d₂))) :=
          evalVal_eEqNatS (Or.inl hu.2.2)
            (evalVal_pair' (ValTree.hasType_ofNat b)
              (.pair (ValTree.hasType_ofNat c₂) (ValTree.hasType_ofNat d₂))
              (evalVal_proj_true (.var h0))
              (evalVal_pair' (ValTree.hasType_ofNat c₂) (ValTree.hasType_ofNat d₂)
                (evalVal_proj_false (evalVal_proj_false (.var h19)))
                (evalVal_proj_false (evalVal_proj_false (.var h20)))))
        have hand2 := evalVal_eAndBoolS
          (evalVal_pair' (hasType_ofBool _) (hasType_ofBool _) hnat1 hnat2)
        have hand1 := evalVal_eAndBoolS
          (evalVal_pair' (hasType_ofBool _) (hasType_ofBool _) hstr hand2)
        have hdec : (decide ((NormTy.prod t₁ t₂).encodeBits =
            (NormTy.prod s₁ s₂).encodeBits) && (decide (c₁ = d₁) && decide (c₂ = d₂))) =
            decide (VNode.pair t₁ t₂ c₁ c₂ = VNode.pair s₁ s₂ d₁ d₂) := by
          by_cases h1 : NormTy.prod t₁ t₂ = NormTy.prod s₁ s₂
          · injection h1 with h1a h1b; subst h1a; subst h1b; simp
          · have hne : (NormTy.prod t₁ t₂).encodeBits ≠ (NormTy.prod s₁ s₂).encodeBits :=
              fun heq ↦ h1 (NormTy.encodeBits_injective heq)
            have hne2 : VNode.pair t₁ t₂ c₁ c₂ ≠ VNode.pair s₁ s₂ d₁ d₂ := by
              intro heq; injection heq; apply h1; congr
            simp [hne, hne2]
        simpa [hdec] using hand1
      exact hpair (by simp [arg0]) rfl rfl
    | constr _ _ =>
      refine evalVal_case_false (.destrS (hdR _ (by simp [arg0]))) ?_
      refine evalVal_case_false (.var rfl) ?_
      refine evalVal_case_false (.var rfl) ?_
      refine evalVal_case_false (.var rfl) ?_
      refine evalVal_case_false (.var rfl) ?_
      refine evalVal_case_true (.var rfl) ?_
      exact evalVal_case_false (.var rfl) (by simpa using evalVal_eBoolS false _)
  | constr P₁ c₁ =>
    simp only [VNode.boundSize, max_le_iff] at hu
    refine evalVal_case_false (.destrS (hdL _ (by simp [arg0]))) ?_
    cases v with
    | unit =>
      exact evalVal_case_true (.destrS (hdR _ (by simp [arg0])))
        (by simpa using evalVal_eBoolS false _)
    | inj b₂ _ _ _ =>
      cases b₂ with
      | true =>
        refine evalVal_case_false (.destrS (hdR _ (by simp [arg0]))) ?_
        refine evalVal_case_false (.var rfl) ?_
        exact evalVal_case_true (.var rfl) (by simpa using evalVal_eBoolS false _)
      | false =>
        refine evalVal_case_false (.destrS (hdR _ (by simp [arg0]))) ?_
        refine evalVal_case_false (.var rfl) ?_
        refine evalVal_case_false (.var rfl) ?_
        refine evalVal_case_false (.var rfl) ?_
        exact evalVal_case_true (.var rfl) (by simpa using evalVal_eBoolS false _)
    | pair _ _ _ _ =>
      refine evalVal_case_false (.destrS (hdR _ (by simp [arg0]))) ?_
      refine evalVal_case_false (.var rfl) ?_
      refine evalVal_case_false (.var rfl) ?_
      refine evalVal_case_false (.var rfl) ?_
      refine evalVal_case_false (.var rfl) ?_
      refine evalVal_case_false (.var rfl) ?_
      exact evalVal_case_true (.var rfl) (by simpa using evalVal_eBoolS false _)
    | constr P₂ c₂ =>
      refine evalVal_case_false (.destrS (hdR _ (by simp [arg0]))) ?_
      refine evalVal_case_false (.var rfl) ?_
      refine evalVal_case_false (.var rfl) ?_
      refine evalVal_case_false (.var rfl) ?_
      refine evalVal_case_false (.var rfl) ?_
      refine evalVal_case_false (.var rfl) ?_
      refine evalVal_case_false (.var rfl) ?_
      have hdec : (decide ((NormTy.mu P₁).encodeBits = (NormTy.mu P₂).encodeBits) &&
          decide (c₁ = c₂)) = decide (VNode.constr P₁ c₁ = VNode.constr P₂ c₂) := by
        by_cases h1 : P₁ = P₂
        · subst h1; simp
        · have hne : (NormTy.mu P₁).encodeBits ≠ (NormTy.mu P₂).encodeBits :=
            fun heq ↦ h1 (by injection NormTy.encodeBits_injective heq)
          have hne2 : VNode.constr P₁ c₁ ≠ VNode.constr P₂ c₂ := by
            intro heq; injection heq; exact h1 ‹_›
          simp [hne, hne2]
      rw [← hdec]
      exact heqSN hu.1 hu.2 rfl rfl rfl

/-! ### Constructor Equations and Semantic API -/

/-- `VNode.boundSize` on `.unit`. -/
@[simp] theorem VNode.boundSize_unit : VNode.unit.boundSize = 0 := rfl
/-- `VNode.boundSize` on `.inj`. -/
@[simp] theorem VNode.boundSize_inj (b : Bool) (t₁ t₂ : NormTy) (c : ℕ) :
    (VNode.inj b t₁ t₂ c).boundSize = max (NormTy.sum t₁ t₂).encodeBits.length c := rfl
/-- `VNode.boundSize` on `.pair`. -/
@[simp] theorem VNode.boundSize_pair (t₁ t₂ : NormTy) (c₁ c₂ : ℕ) :
    (VNode.pair t₁ t₂ c₁ c₂).boundSize =
      max (NormTy.prod t₁ t₂).encodeBits.length (max c₁ c₂) := rfl
/-- `VNode.boundSize` on `.constr`. -/
@[simp] theorem VNode.boundSize_constr (P : PolyF) (c : ℕ) :
    (VNode.constr P c).boundSize = max (NormTy.mu P).encodeBits.length c := rfl

/-- `encVNode` on `.unit`. -/
@[simp] theorem encVNode_unit : encVNode .unit = valVertUnit := rfl
/-- `encVNode` on `.inj true`. -/
@[simp] theorem encVNode_inj_true (t₁ t₂ : NormTy) (c : ℕ) :
    encVNode (.inj true t₁ t₂ c) = valVertInj1 (NormTy.sum t₁ t₂).encodeBits c := rfl
/-- `encVNode` on `.inj false`. -/
@[simp] theorem encVNode_inj_false (t₁ t₂ : NormTy) (c : ℕ) :
    encVNode (.inj false t₁ t₂ c) = valVertInj2 (NormTy.sum t₁ t₂).encodeBits c := rfl
/-- `encVNode` on `.pair`. -/
@[simp] theorem encVNode_pair (t₁ t₂ : NormTy) (c₁ c₂ : ℕ) :
    encVNode (.pair t₁ t₂ c₁ c₂) = valVertPair (NormTy.prod t₁ t₂).encodeBits c₁ c₂ := rfl
/-- `encVNode` on `.constr`. -/
@[simp] theorem encVNode_constr (P : PolyF) (c : ℕ) :
    encVNode (.constr P c) = valVertMu (NormTy.mu P).encodeBits c := rfl
/-- Semantic equation for `encVtgNodes`. -/
theorem encVtgNodes_eq_ofList (nodes : List VNode) :
    encVtgNodes nodes = ValTree.ofList tyVertex (nodes.reverse.map encVNode) := rfl

/-- Sequentiality of `eVertInj1S`. -/
@[simp] theorem seq_eVertInj1S_eq (es ea : Expr) :
    (eVertInj1S es ea).eraseRS1.allFoldsSequential =
      (es.eraseRS1.allFoldsSequential && ea.eraseRS1.allFoldsSequential) := rfl
/-- Sequentiality of `eVertInj2S`. -/
@[simp] theorem seq_eVertInj2S_eq (es ea : Expr) :
    (eVertInj2S es ea).eraseRS1.allFoldsSequential =
      (es.eraseRS1.allFoldsSequential && ea.eraseRS1.allFoldsSequential) := rfl
/-- Sequentiality of `eVertPairS`. -/
@[simp] theorem seq_eVertPairS_eq (es ea₁ ea₂ : Expr) :
    (eVertPairS es ea₁ ea₂).eraseRS1.allFoldsSequential =
      (es.eraseRS1.allFoldsSequential &&
        (ea₁.eraseRS1.allFoldsSequential && ea₂.eraseRS1.allFoldsSequential)) := rfl
/-- Sequentiality of `eVertMuS`. -/
@[simp] theorem seq_eVertMuS_eq (es ea : Expr) :
    (eVertMuS es ea).eraseRS1.allFoldsSequential =
      (es.eraseRS1.allFoldsSequential && ea.eraseRS1.allFoldsSequential) := rfl

/-- Constructor size of `valVertUnit`. -/
theorem cSize_valVertUnit : valVertUnit.cSize = 1 := rfl
/-- Constructor size of `valVertInj1`. -/
theorem cSize_valVertInj1 (s : List Bool) (a : ℕ) :
    (valVertInj1 s a).cSize = 1 + ((ValTree.ofBits s).cSize + (ValTree.ofNat a).cSize) := rfl
/-- Constructor size of `valVertInj2`. -/
theorem cSize_valVertInj2 (s : List Bool) (a : ℕ) :
    (valVertInj2 s a).cSize = 1 + ((ValTree.ofBits s).cSize + (ValTree.ofNat a).cSize) := rfl
/-- Constructor size of `valVertPair`. -/
theorem cSize_valVertPair (s : List Bool) (a₁ a₂ : ℕ) :
    (valVertPair s a₁ a₂).cSize =
      1 + ((ValTree.ofBits s).cSize + ((ValTree.ofNat a₁).cSize + (ValTree.ofNat a₂).cSize)) := rfl
/-- Constructor size of `valVertMu`. -/
theorem cSize_valVertMu (s : List Bool) (a : ℕ) :
    (valVertMu s a).cSize = 1 + ((ValTree.ofBits s).cSize + (ValTree.ofNat a).cSize) := rfl

/-- Semantic equation for `tyVertT3`. -/
theorem tyVertT3_eq : tyVertT3 = .sum (.prod tyString (.prod tyNat tyNat)) (.prod tyString tyNat) :=
  rfl
/-- Semantic equation for `tyVertT2`. -/
theorem tyVertT2_eq : tyVertT2 = .sum (.prod tyString tyNat) tyVertT3 := rfl
/-- Semantic equation for `tyVertT1`. -/
theorem tyVertT1_eq : tyVertT1 = .sum (.prod tyString tyNat) tyVertT2 := rfl

end Papers.arxiv_2205_10348
