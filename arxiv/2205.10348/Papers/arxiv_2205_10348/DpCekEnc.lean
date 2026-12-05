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

public import Papers.arxiv_2205_10348.DpCekSim

/-!
# DP-CEK State Encodings, Vertex Extractors, and Non-Value Step Compilation

This module defines the `NormTy` representation (`tyDpState E F P`) and `ValTree` encodings
(`encDpState tbl s`) of the memoized top-down DP-CEK machine (`DpCekMachine.lean`), together with
sequential safe-tier `RS₁⁻` vertex field extractors (`eVertTyStrS`, `eVertChild1S`, `eVertChild2S`,
`eVertIsInj1S`) and compiled step handlers for `.expr`, `.foldCall`, and `.applyP` controls
(`eDpStepExpr`, `eDpStepFoldCall`, `eDpStepApplyP`). `DpCekCompile.lean` adds the `.val` handler
and assembles `eDpCekStep`.

## Main definitions

- `idxOfFold`, `idxOfPoly`, `maxTyBits`: static table indexing and bit-length bound.
- `tyDpCtrl`, `tyDpFrame`, `tyDpEnv`, `tyDpKont`, `tyDpMemo`, `tyDpMemos`, `tyDpState` and
  `encDpCtrl`, `encDpFrame`, `encDpEnv`, `encDpKont`, `encDpMemo`, `encDpMemos`, `encDpState`.
- `eNumeralS`, `eVertTyStrS`, `eVertChild1S`, `eVertChild2S`, `eVertIsInj1S`.
- `eDpStepExpr`, `eDpStepFoldCall`, `eDpStepApplyP`.

## Main results

- `hasType_encDpState`: well-typedness of `encDpState tbl s` at `tyDpState`.
- Sequentiality, `RS₁⁻` typing, and exact `EvalVal` specifications for all vertex extractors and
  for `eDpStepExpr`, `eDpStepFoldCall`, and `eDpStepApplyP`.
-/

public section

namespace Papers.arxiv_2205_10348

/-! ### Static Index Helpers & Closed-Term Freshness -/

/-- Canonical index of a `FoldDesc` in `fds` (first occurrence, or `0` if absent). -/
@[expose] def idxOfFold (fds : List FoldDesc) (fd : FoldDesc) : ℕ :=
  (fds.idxOf? fd).getD 0

/-- Canonical index of a `(PolyF, NormTy)` pair in `ps` (first occurrence, or `0` if absent). -/
@[expose] def idxOfPoly (ps : List (PolyF × NormTy)) (p : PolyF × NormTy) : ℕ :=
  (ps.idxOf? p).getD 0

private theorem idxOf_spec_dp {α : Type} [DecidableEq α] :
    ∀ {l : List α} {a : α}, a ∈ l →
      ∃ hlt : (l.idxOf? a).getD 0 < l.length, l[(l.idxOf? a).getD 0]'hlt = a
  | [], _, h => absurd h (by simp)
  | b :: rest, a, h => by
    by_cases hab : b = a
    · subst hab
      have : (b :: rest).idxOf? b = some 0 := by simp [List.idxOf?_cons]
      exact ⟨by simp [this], by simp [this]⟩
    · have ha' : a ∈ rest := (List.mem_cons.mp h).resolve_left (fun heq ↦ hab heq.symm)
      obtain ⟨hlt, heq⟩ := idxOf_spec_dp ha'
      have hbeq : (b == a) = false := beq_false_of_ne hab
      have hidx : ((b :: rest).idxOf? a).getD 0 = (rest.idxOf? a).getD 0 + 1 := by
        simp only [List.idxOf?_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
        cases hopt : rest.idxOf? a with
        | none =>
          have : a ∉ rest := by simpa [List.idxOf?_eq_none_iff] using hopt
          exact absurd ha' this
        | some j => simp
      exact ⟨by simp [hidx, hlt], by simp [hidx, heq]⟩

/-- If `fd ∈ fds`, then `idxOfFold fds fd < fds.length` and `fds[idxOfFold fds fd] = fd`. -/
theorem idxOfFold_spec {fds : List FoldDesc} {fd : FoldDesc} (h : fd ∈ fds) :
    ∃ hlt : idxOfFold fds fd < fds.length, fds[idxOfFold fds fd]'hlt = fd :=
  idxOf_spec_dp h

/-- If `p ∈ ps`, then `idxOfPoly ps p < ps.length` and `ps[idxOfPoly ps p] = p`. -/
theorem idxOfPoly_spec {ps : List (PolyF × NormTy)} {p : PolyF × NormTy} (h : p ∈ ps) :
    ∃ hlt : idxOfPoly ps p < ps.length, ps[idxOfPoly ps p]'hlt = p :=
  idxOf_spec_dp h

/-- Maximum `NormTy.encodeBits` length across a finite type universe `U_all`. -/
@[expose] def maxTyBits (U_all : Finset NormTy) : ℕ :=
  U_all.sup (fun t ↦ t.encodeBits.length)

/-- Every `t ∈ U_all` satisfies `t.encodeBits.length ≤ maxTyBits U_all`. -/
theorem encodeBits_length_le_maxTyBits {U_all : Finset NormTy} {t : NormTy} (ht : t ∈ U_all) :
    t.encodeBits.length ≤ maxTyBits U_all :=
  Finset.le_sup (f := fun t : NormTy ↦ t.encodeBits.length) ht

/-- Any term typed in a context avoiding variable `z` does not have `z` free. -/
theorem not_mem_fv_of_hasTypeRS1 {Γ : Ctx RTy} {e : Expr} {τ : RS1Ty} {z : ℕ}
    (h : HasTypeRS1 Γ e τ) (hΓ : ∀ p ∈ Γ, p.1 ≠ z) : z ∉ e.fv := by
  intro hz
  obtain ⟨_, hlu⟩ := hasTypeRS1_fv_mem h z hz
  clear h
  induction Γ with
  | nil => simp at hlu
  | cons p rest ih =>
    rcases p with ⟨y, b⟩
    simp only [Ctx.lookup_cons] at hlu
    have hne : z ≠ y := fun heq ↦ hΓ (y, b) List.mem_cons_self heq.symm
    simp only [hne, ↓reduceIte] at hlu
    exact ih (fun q hq ↦ hΓ q (List.mem_cons_of_mem _ hq)) hlu

/-- Typed variable lookup with explicit `γ : NormTy` and definitional `safeTy γ = τ` unfolding. -/
theorem hasTypeRS1_var_safe {Γ : Ctx RTy} {x : ℕ} {τ : RTy} (γ : NormTy)
    (heq : safeTy γ = τ) (hlu : Γ.lookup x = some (safeTy γ)) (hinh : γ.isInhabited = true) :
    HasTypeRS1 Γ (.var x) (.ground τ) :=
  .var (heq ▸ hlu) (heq ▸ (isInhabited_safeTy γ).trans hinh)

/-- `eValFinS n k` has sequential folds after erasure. -/
theorem seq_eValFinS : ∀ (n k : ℕ), (eValFinS n k).eraseRS1.allFoldsSequential = true
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | n + 1, k + 1 => seq_eValFinS n k

/-- `eCaseFinS n z scrut branches` preserves sequentiality after erasure. -/
theorem seq_eCaseFinS : ∀ (n z : ℕ) {scrut : Expr} {branches : Fin (n + 1) → Expr},
    scrut.eraseRS1.allFoldsSequential = true →
    (∀ i, (branches i).eraseRS1.allFoldsSequential = true) →
    (eCaseFinS n z scrut branches).eraseRS1.allFoldsSequential = true
  | 0, _, _, _, _, hb => hb 0
  | n + 1, z, _, branches, hs, hb => by
    simp only [eCaseFinS, Expr.eraseRS1, Expr.allFoldsSequential, Bool.and_eq_true]
    exact ⟨⟨hs, hb 0⟩, seq_eCaseFinS n z rfl (fun i ↦ hb i.succ)⟩

/-! ### Safe Numeral Literal & Vertex Field Extractors -/

/-- Closed safe numeral literal `eNumeralS n : safeTy tyNat`. -/
@[expose] def eNumeralS : ℕ → Expr
  | 0 => eZeroS
  | n + 1 => eSuccS (eNumeralS n)

/-- `eNumeralS n` has sequential folds after erasure. -/
theorem seq_eNumeralS : ∀ n : ℕ, (eNumeralS n).eraseRS1.allFoldsSequential = true
  | 0 => rfl
  | n + 1 => seq_eSuccS (seq_eNumeralS n)

/-- Typing of `eNumeralS n`. -/
theorem hasTypeRS1_eNumeralS (Γ : Ctx RTy) :
    ∀ n : ℕ, HasTypeRS1 Γ (eNumeralS n) (.ground (safeTy tyNat))
  | 0 => hasTypeRS1_eZeroS Γ
  | n + 1 => hasTypeRS1_eSuccS (hasTypeRS1_eNumeralS Γ n)

/-- Exact `EvalVal` semantics of `eNumeralS n`. -/
theorem evalVal_eNumeralS (ρ : ValEnv) : ∀ n : ℕ, EvalVal (eNumeralS n) ρ (ValTree.ofNat n)
  | 0 => evalVal_eZeroS ρ
  | n + 1 => evalVal_eSuccS (evalVal_eNumeralS ρ n)

/-- Safe `RS₁⁻` extractor `eVertTyStrS : safe(tyVertex) → safe(tyString)` returning the type
bitstring `nd.ty.encodeBits` of an encoded `VNode`. -/
@[expose] def eVertTyStrS : Expr :=
  .lam 0 (.case (.destrS (.const tyVertexBody) (.var 0))
    1 (eStringLitS [false, false])
    2 (.case (.var 2)
      3 (.proj true (.var 3))
      4 (.case (.var 4)
        5 (.proj true (.var 5))
        6 (.case (.var 6)
          7 (.proj true (.var 7))
          8 (.proj true (.var 8))))))

/-- Safe `RS₁⁻` extractor `eVertChild1S : safe(tyVertex) → safe(tyNat)` returning the first child
address of an encoded `VNode` (or `0` for `VERT_()`). -/
@[expose] def eVertChild1S : Expr :=
  .lam 0 (.case (.destrS (.const tyVertexBody) (.var 0))
    1 eZeroS
    2 (.case (.var 2)
      3 (.proj false (.var 3))
      4 (.case (.var 4)
        5 (.proj false (.var 5))
        6 (.case (.var 6)
          7 (.proj true (.proj false (.var 7)))
          8 (.proj false (.var 8))))))

/-- Safe `RS₁⁻` extractor `eVertChild2S : safe(tyVertex) → safe(tyNat)` returning the second child
address of a `VERT_{(,)}` node (or `0` otherwise). -/
@[expose] def eVertChild2S : Expr :=
  .lam 0 (.case (.destrS (.const tyVertexBody) (.var 0))
    1 eZeroS
    2 (.case (.var 2)
      3 eZeroS
      4 (.case (.var 4)
        5 eZeroS
        6 (.case (.var 6)
          7 (.proj false (.proj false (.var 7)))
          8 eZeroS))))

/-- Safe `RS₁⁻` predicate `eVertIsInj1S : safe(tyVertex) → safe(tyBool)` returning `true` iff the
encoded `VNode` is `VERT_{inj₁}`. -/
@[expose] def eVertIsInj1S : Expr :=
  .lam 0 (.case (.destrS (.const tyVertexBody) (.var 0))
    1 (eBoolS false)
    2 (.case (.var 2)
      3 (eBoolS true)
      4 (eBoolS false)))

/-- Sequentiality of the four vertex field extractors. -/
theorem seq_eVertOps :
    eVertTyStrS.eraseRS1.allFoldsSequential = true ∧
    eVertChild1S.eraseRS1.allFoldsSequential = true ∧
    eVertChild2S.eraseRS1.allFoldsSequential = true ∧
    eVertIsInj1S.eraseRS1.allFoldsSequential = true :=
  ⟨by simp [eVertTyStrS, seq_eStringLitS],
   rfl, rfl, rfl⟩

private theorem hasTypeRS1_destrVert (Γ : Ctx RTy) :
    HasTypeRS1 (Γ.extend 0 (safeTy tyVertex)) (.destrS (.const tyVertexBody) (.var 0))
      (.ground (.sum (safeTy .unit) (safeTy tyVertT1))) :=
  HasTypeRSExt.destrS (I := primNone) (P := .const tyVertexBody)
    (hasTypeRS1_var_safe tyVertex rfl (by simp) isInhabited_tyVertex)

/-- Typing of `eVertTyStrS`. -/
theorem hasTypeRS1_eVertTyStrS (Γ : Ctx RTy) :
    HasTypeRS1 Γ eVertTyStrS (.arrow (safeTy tyVertex) (safeTy tyString)) := by
  refine .lam isInhabited_tyVertex (.case (Or.inr (by simp)) (hasTypeRS1_destrVert Γ)
    (hasTypeRS1_eStringLitS _ _) ?_)
  refine .case (Or.inr (by simp))
    (hasTypeRS1_var_safe tyVertT1 (τ := .sum (safeTy (.prod tyString tyNat)) (safeTy tyVertT2))
      rfl (by simp) isInhabited_tyVertT1)
    (.proj (b := true) (hasTypeRS1_var_safe (.prod tyString tyNat)
      (τ := .prod (safeTy tyString) (safeTy tyNat)) rfl (by simp) (by simp [NormTy.isInhabited])))
    ?_
  refine .case (Or.inr (by simp))
    (hasTypeRS1_var_safe tyVertT2 (τ := .sum (safeTy (.prod tyString tyNat)) (safeTy tyVertT3))
      rfl (by simp) isInhabited_tyVertT2)
    (.proj (b := true) (hasTypeRS1_var_safe (.prod tyString tyNat)
      (τ := .prod (safeTy tyString) (safeTy tyNat)) rfl (by simp) (by simp [NormTy.isInhabited])))
    ?_
  exact .case (Or.inr (by simp))
    (hasTypeRS1_var_safe tyVertT3
      (τ := .sum (safeTy (.prod tyString (.prod tyNat tyNat))) (safeTy (.prod tyString tyNat)))
      rfl (by simp) isInhabited_tyVertT3)
    (.proj (b := true)
      (hasTypeRS1_var_safe (.prod tyString (.prod tyNat tyNat))
        (τ := .prod (safeTy tyString) (safeTy (.prod tyNat tyNat)))
        rfl (by simp) (by simp [NormTy.isInhabited])))
    (.proj (b := true) (hasTypeRS1_var_safe (.prod tyString tyNat)
      (τ := .prod (safeTy tyString) (safeTy tyNat)) rfl (by simp) (by simp [NormTy.isInhabited])))

/-- Typing of `eVertChild1S`. -/
theorem hasTypeRS1_eVertChild1S (Γ : Ctx RTy) :
    HasTypeRS1 Γ eVertChild1S (.arrow (safeTy tyVertex) (safeTy tyNat)) := by
  refine .lam isInhabited_tyVertex (.case (Or.inr (by simp)) (hasTypeRS1_destrVert Γ)
    (hasTypeRS1_eZeroS _) ?_)
  refine .case (Or.inr (by simp))
    (hasTypeRS1_var_safe tyVertT1 (τ := .sum (safeTy (.prod tyString tyNat)) (safeTy tyVertT2))
      rfl (by simp) isInhabited_tyVertT1)
    (.proj (b := false) (hasTypeRS1_var_safe (.prod tyString tyNat)
      (τ := .prod (safeTy tyString) (safeTy tyNat)) rfl (by simp) (by simp [NormTy.isInhabited])))
    ?_
  refine .case (Or.inr (by simp))
    (hasTypeRS1_var_safe tyVertT2 (τ := .sum (safeTy (.prod tyString tyNat)) (safeTy tyVertT3))
      rfl (by simp) isInhabited_tyVertT2)
    (.proj (b := false) (hasTypeRS1_var_safe (.prod tyString tyNat)
      (τ := .prod (safeTy tyString) (safeTy tyNat)) rfl (by simp) (by simp [NormTy.isInhabited])))
    ?_
  exact .case (Or.inr (by simp))
    (hasTypeRS1_var_safe tyVertT3
      (τ := .sum (safeTy (.prod tyString (.prod tyNat tyNat))) (safeTy (.prod tyString tyNat)))
      rfl (by simp) isInhabited_tyVertT3)
    (.proj (b := true) (.proj (b := false)
      (hasTypeRS1_var_safe (.prod tyString (.prod tyNat tyNat))
        (τ := .prod (safeTy tyString) (.prod (safeTy tyNat) (safeTy tyNat)))
        rfl (by simp) (by simp [NormTy.isInhabited]))))
    (.proj (b := false) (hasTypeRS1_var_safe (.prod tyString tyNat)
      (τ := .prod (safeTy tyString) (safeTy tyNat)) rfl (by simp) (by simp [NormTy.isInhabited])))

/-- Typing of `eVertChild2S`. -/
theorem hasTypeRS1_eVertChild2S (Γ : Ctx RTy) :
    HasTypeRS1 Γ eVertChild2S (.arrow (safeTy tyVertex) (safeTy tyNat)) := by
  refine .lam isInhabited_tyVertex (.case (Or.inr (by simp)) (hasTypeRS1_destrVert Γ)
    (hasTypeRS1_eZeroS _) ?_)
  refine .case (Or.inr (by simp))
    (hasTypeRS1_var_safe tyVertT1 (τ := .sum (safeTy (.prod tyString tyNat)) (safeTy tyVertT2))
      rfl (by simp) isInhabited_tyVertT1)
    (hasTypeRS1_eZeroS _) ?_
  refine .case (Or.inr (by simp))
    (hasTypeRS1_var_safe tyVertT2 (τ := .sum (safeTy (.prod tyString tyNat)) (safeTy tyVertT3))
      rfl (by simp) isInhabited_tyVertT2)
    (hasTypeRS1_eZeroS _) ?_
  exact .case (Or.inr (by simp))
    (hasTypeRS1_var_safe tyVertT3
      (τ := .sum (safeTy (.prod tyString (.prod tyNat tyNat))) (safeTy (.prod tyString tyNat)))
      rfl (by simp) isInhabited_tyVertT3)
    (.proj (b := false) (.proj (b := false)
      (hasTypeRS1_var_safe (.prod tyString (.prod tyNat tyNat))
        (τ := .prod (safeTy tyString) (.prod (safeTy tyNat) (safeTy tyNat)))
        rfl (by simp) (by simp [NormTy.isInhabited]))))
    (hasTypeRS1_eZeroS _)

/-- Typing of `eVertIsInj1S`. -/
theorem hasTypeRS1_eVertIsInj1S (Γ : Ctx RTy) :
    HasTypeRS1 Γ eVertIsInj1S (.arrow (safeTy tyVertex) (safeTy tyBool)) := by
  refine .lam isInhabited_tyVertex (.case (Or.inr (by simp)) (hasTypeRS1_destrVert Γ)
    (hasTypeRS1_eBoolS false _) ?_)
  exact .case (Or.inr (by simp))
    (hasTypeRS1_var_safe tyVertT1 (τ := .sum (safeTy (.prod tyString tyNat)) (safeTy tyVertT2))
      rfl (by simp) isInhabited_tyVertT1)
    (hasTypeRS1_eBoolS true _) (hasTypeRS1_eBoolS false _)

/-- Exact `EvalVal` semantics of `eVertTyStrS`: extracts `nd.ty.encodeBits`. -/
theorem evalVal_eVertTyStrS {e : Expr} {ρ : ValEnv} {nd : VNode}
    (he : EvalVal e ρ (encVNode nd)) :
    EvalVal (.app eVertTyStrS e) ρ (ValTree.ofBits nd.ty.encodeBits) := by
  refine .app he ?_
  cases nd with
  | unit =>
    exact evalVal_case_true (.destrS (.var rfl)) (evalVal_eStringLitS _ [false, false])
  | inj b t₁ t₂ c =>
    cases b with
    | true =>
      refine evalVal_case_false (.destrS (.var rfl)) ?_
      exact evalVal_case_true (.var rfl) (evalVal_proj_true (.var rfl))
    | false =>
      refine evalVal_case_false (.destrS (.var rfl)) ?_
      refine evalVal_case_false (.var rfl) ?_
      exact evalVal_case_true (.var rfl) (evalVal_proj_true (.var rfl))
  | pair t₁ t₂ c₁ c₂ =>
    refine evalVal_case_false (.destrS (.var rfl)) ?_
    refine evalVal_case_false (.var rfl) ?_
    refine evalVal_case_false (.var rfl) ?_
    exact evalVal_case_true (.var rfl) (evalVal_proj_true (.var rfl))
  | constr P c =>
    refine evalVal_case_false (.destrS (.var rfl)) ?_
    refine evalVal_case_false (.var rfl) ?_
    refine evalVal_case_false (.var rfl) ?_
    exact evalVal_case_false (.var rfl) (evalVal_proj_true (.var rfl))

/-- Exact `EvalVal` semantics of `eVertChild1S` on `.inj`. -/
theorem evalVal_eVertChild1S_inj {e : Expr} {ρ : ValEnv} {b : Bool} {t₁ t₂ : NormTy} {c : ℕ}
    (he : EvalVal e ρ (encVNode (.inj b t₁ t₂ c))) :
    EvalVal (.app eVertChild1S e) ρ (ValTree.ofNat c) := by
  refine .app he ?_
  cases b with
  | true =>
    refine evalVal_case_false (.destrS (.var rfl)) ?_
    exact evalVal_case_true (.var rfl) (evalVal_proj_false (.var rfl))
  | false =>
    refine evalVal_case_false (.destrS (.var rfl)) ?_
    refine evalVal_case_false (.var rfl) ?_
    exact evalVal_case_true (.var rfl) (evalVal_proj_false (.var rfl))

/-- Exact `EvalVal` semantics of `eVertChild1S` on `.pair`. -/
theorem evalVal_eVertChild1S_pair {e : Expr} {ρ : ValEnv} {t₁ t₂ : NormTy} {c₁ c₂ : ℕ}
    (he : EvalVal e ρ (encVNode (.pair t₁ t₂ c₁ c₂))) :
    EvalVal (.app eVertChild1S e) ρ (ValTree.ofNat c₁) := by
  refine .app he ?_
  refine evalVal_case_false (.destrS (.var rfl)) ?_
  refine evalVal_case_false (.var rfl) ?_
  refine evalVal_case_false (.var rfl) ?_
  exact evalVal_case_true (.var rfl) (evalVal_proj_true (evalVal_proj_false (.var rfl)))

/-- Exact `EvalVal` semantics of `eVertChild1S` on `.constr`. -/
theorem evalVal_eVertChild1S_constr {e : Expr} {ρ : ValEnv} {P : PolyF} {c : ℕ}
    (he : EvalVal e ρ (encVNode (.constr P c))) :
    EvalVal (.app eVertChild1S e) ρ (ValTree.ofNat c) := by
  refine .app he ?_
  refine evalVal_case_false (.destrS (.var rfl)) ?_
  refine evalVal_case_false (.var rfl) ?_
  refine evalVal_case_false (.var rfl) ?_
  exact evalVal_case_false (.var rfl) (evalVal_proj_false (.var rfl))

/-- Exact `EvalVal` semantics of `eVertChild2S` on `.pair`. -/
theorem evalVal_eVertChild2S_pair {e : Expr} {ρ : ValEnv} {t₁ t₂ : NormTy} {c₁ c₂ : ℕ}
    (he : EvalVal e ρ (encVNode (.pair t₁ t₂ c₁ c₂))) :
    EvalVal (.app eVertChild2S e) ρ (ValTree.ofNat c₂) := by
  refine .app he ?_
  refine evalVal_case_false (.destrS (.var rfl)) ?_
  refine evalVal_case_false (.var rfl) ?_
  refine evalVal_case_false (.var rfl) ?_
  exact evalVal_case_true (.var rfl)
    (evalVal_proj_false (evalVal_proj_false (.var rfl)))

/-- Exact `EvalVal` semantics of `eVertIsInj1S` on `.inj`. -/
theorem evalVal_eVertIsInj1S_inj {e : Expr} {ρ : ValEnv} {b : Bool} {t₁ t₂ : NormTy} {c : ℕ}
    (he : EvalVal e ρ (encVNode (.inj b t₁ t₂ c))) :
    EvalVal (.app eVertIsInj1S e) ρ (ValTree.ofBool b) := by
  refine .app he ?_
  cases b with
  | true =>
    refine evalVal_case_false (.destrS (.var rfl)) ?_
    exact evalVal_case_true (.var rfl) (evalVal_eBoolS true _)
  | false =>
    refine evalVal_case_false (.destrS (.var rfl)) ?_
    exact evalVal_case_false (.var rfl) (evalVal_eBoolS false _)

/-! ### DP-CEK Ground Types and `ValTree` State Encodings -/

/-- Second tail of `tyDpCtrl`: `foldCall` vs `applyP`. -/
@[expose] def tyDpCtrlT2 (F P : ℕ) : NormTy :=
  .sum (.prod (tyFin F) tyNat) (.prod (tyFin F) (.prod (tyFin P) tyNat))

/-- First tail of `tyDpCtrl`: `val` vs `foldCall`/`applyP`. -/
@[expose] def tyDpCtrlT1 (F P : ℕ) : NormTy :=
  .sum tyNat (tyDpCtrlT2 F P)

/-- Ground type encoding `DpCekCtrl`. -/
@[expose] def tyDpCtrl (E F P : ℕ) : NormTy :=
  .sum (tyFin E) (tyDpCtrlT1 F P)

/-- Left-right branch of `tyDpFrame`: `pair₂` vs `popEnv`. -/
@[expose] def tyDpFrameLR : NormTy := .sum tyNat .unit

/-- Left half of `tyDpFrame`: `exprFrame`, `pair₂`, `popEnv`. -/
@[expose] def tyDpFrameL (E : ℕ) : NormTy := .sum (tyFin E) tyDpFrameLR

/-- Right-left-right branch of `tyDpFrame`: `apPair1` vs `apPair2`. -/
@[expose] def tyDpFrameRLR (F P : ℕ) : NormTy :=
  .sum (.prod (tyFin F) (.prod (tyFin P) tyNat)) (.prod (tyFin P) tyNat)

/-- Right-left branch of `tyDpFrame`: `apInj`, `apPair1`, `apPair2`. -/
@[expose] def tyDpFrameRL (F P : ℕ) : NormTy :=
  .sum (.prod tyBool (tyFin P)) (tyDpFrameRLR F P)

/-- Right-right-right branch of `tyDpFrame`: `foldStore` vs `foldExit`. -/
@[expose] def tyDpFrameRRR : NormTy := .sum tyNat .unit

/-- Right-right branch of `tyDpFrame`: `foldFinish`, `foldStore`, `foldExit`. -/
@[expose] def tyDpFrameRR (F : ℕ) : NormTy := .sum (.prod (tyFin F) tyNat) tyDpFrameRRR

/-- Right half of `tyDpFrame`. -/
@[expose] def tyDpFrameR (F P : ℕ) : NormTy := .sum (tyDpFrameRL F P) (tyDpFrameRR F)

/-- Ground type encoding `DpCekFrame`. -/
@[expose] def tyDpFrame (E F P : ℕ) : NormTy := .sum (tyDpFrameL E) (tyDpFrameR F P)

/-- Ground type encoding `DpCekState.env` (var-index to heap-addr association list). -/
@[expose] def tyDpEnv : NormTy := tyList (.prod tyNat tyNat)

/-- Ground type encoding `DpCekState.kont`. -/
@[expose] def tyDpKont (E F P : ℕ) : NormTy := tyList (tyDpFrame E F P)

/-- Ground type encoding one fold memoization table (`wAddr ↦ resAddr`). -/
@[expose] def tyDpMemo : NormTy := tyList (.prod tyNat tyNat)

/-- Ground type encoding `DpCekState.memos`. -/
@[expose] def tyDpMemos : NormTy := tyList tyDpMemo

/-- Ground type encoding the full `DpCekState`. -/
@[expose] def tyDpState (E F P : ℕ) : NormTy :=
  .prod tyVtg (.prod (tyDpCtrl E F P) (.prod tyDpEnv (.prod (tyDpKont E F P) tyDpMemos)))

/-- Inhabitedness of `tyDpCtrlT2`. -/
@[simp] theorem isInhabited_tyDpCtrlT2 (F P : ℕ) : (tyDpCtrlT2 F P).isInhabited = true := by
  simp [tyDpCtrlT2, NormTy.isInhabited]

/-- Inhabitedness of `tyDpCtrlT1`. -/
@[simp] theorem isInhabited_tyDpCtrlT1 (F P : ℕ) : (tyDpCtrlT1 F P).isInhabited = true := by
  simp [tyDpCtrlT1, NormTy.isInhabited]

/-- Inhabitedness of `tyDpCtrl`. -/
@[simp] theorem isInhabited_tyDpCtrl (E F P : ℕ) : (tyDpCtrl E F P).isInhabited = true := by
  simp [tyDpCtrl, NormTy.isInhabited]

/-- Inhabitedness of `tyDpFrameLR`. -/
@[simp] theorem isInhabited_tyDpFrameLR : tyDpFrameLR.isInhabited = true := by
  simp [tyDpFrameLR, NormTy.isInhabited]

/-- Inhabitedness of `tyDpFrameL`. -/
@[simp] theorem isInhabited_tyDpFrameL (E : ℕ) : (tyDpFrameL E).isInhabited = true := by
  simp [tyDpFrameL, NormTy.isInhabited]

/-- Inhabitedness of `tyDpFrameRLR`. -/
@[simp] theorem isInhabited_tyDpFrameRLR (F P : ℕ) : (tyDpFrameRLR F P).isInhabited = true := by
  simp [tyDpFrameRLR, NormTy.isInhabited]

/-- Inhabitedness of `tyDpFrameRL`. -/
@[simp] theorem isInhabited_tyDpFrameRL (F P : ℕ) : (tyDpFrameRL F P).isInhabited = true := by
  simp [tyDpFrameRL, NormTy.isInhabited]

/-- Inhabitedness of `tyDpFrameRRR`. -/
@[simp] theorem isInhabited_tyDpFrameRRR : tyDpFrameRRR.isInhabited = true := by
  simp [tyDpFrameRRR, NormTy.isInhabited]

/-- Inhabitedness of `tyDpFrameRR`. -/
@[simp] theorem isInhabited_tyDpFrameRR (F : ℕ) : (tyDpFrameRR F).isInhabited = true := by
  simp [tyDpFrameRR, NormTy.isInhabited]

/-- Inhabitedness of `tyDpFrameR`. -/
@[simp] theorem isInhabited_tyDpFrameR (F P : ℕ) : (tyDpFrameR F P).isInhabited = true := by
  simp [tyDpFrameR, NormTy.isInhabited]

/-- Inhabitedness of `tyDpFrame`. -/
@[simp] theorem isInhabited_tyDpFrame (E F P : ℕ) : (tyDpFrame E F P).isInhabited = true := by
  simp [tyDpFrame, NormTy.isInhabited]

/-- Inhabitedness of `tyDpEnv`. -/
@[simp] theorem isInhabited_tyDpEnv : tyDpEnv.isInhabited = true :=
  isInhabited_tyList (by simp [NormTy.isInhabited])

/-- Inhabitedness of `tyDpKont`. -/
@[simp] theorem isInhabited_tyDpKont (E F P : ℕ) : (tyDpKont E F P).isInhabited = true :=
  isInhabited_tyList (isInhabited_tyDpFrame E F P)

/-- Inhabitedness of `tyDpMemo`. -/
@[simp] theorem isInhabited_tyDpMemo : tyDpMemo.isInhabited = true :=
  isInhabited_tyList (by simp [NormTy.isInhabited])

/-- Inhabitedness of `tyDpMemos`. -/
@[simp] theorem isInhabited_tyDpMemos : tyDpMemos.isInhabited = true :=
  isInhabited_tyList isInhabited_tyDpMemo

/-- Inhabitedness of `tyDpState`. -/
@[simp] theorem isInhabited_tyDpState (E F P : ℕ) : (tyDpState E F P).isInhabited = true := by
  simp [tyDpState, NormTy.isInhabited]

/-- Encode `DpCekCtrl` into `tyDpCtrl`. -/
@[expose] def encDpCtrl (tbl : DpTables) : DpCekCtrl → ValTree
  | .expr e =>
    let E := tbl.exprs.length - 1
    let F := tbl.folds.length - 1
    let P := tbl.polys.length - 1
    .inj true (tyFin E) (tyDpCtrlT1 F P) (valFin E (idxOfExpr tbl.exprs e))
  | .val a =>
    let E := tbl.exprs.length - 1
    let F := tbl.folds.length - 1
    let P := tbl.polys.length - 1
    .inj false (tyFin E) (tyDpCtrlT1 F P) (.inj true tyNat (tyDpCtrlT2 F P) (ValTree.ofNat a))
  | .foldCall fd w =>
    let E := tbl.exprs.length - 1
    let F := tbl.folds.length - 1
    let P := tbl.polys.length - 1
    .inj false (tyFin E) (tyDpCtrlT1 F P)
      (.inj false tyNat (tyDpCtrlT2 F P)
        (.inj true (.prod (tyFin F) tyNat) (.prod (tyFin F) (.prod (tyFin P) tyNat))
          (.pair (tyFin F) tyNat (valFin F (idxOfFold tbl.folds fd)) (ValTree.ofNat w))))
  | .applyP fd G u =>
    let E := tbl.exprs.length - 1
    let F := tbl.folds.length - 1
    let P := tbl.polys.length - 1
    .inj false (tyFin E) (tyDpCtrlT1 F P)
      (.inj false tyNat (tyDpCtrlT2 F P)
        (.inj false (.prod (tyFin F) tyNat) (.prod (tyFin F) (.prod (tyFin P) tyNat))
          (.pair (tyFin F) (.prod (tyFin P) tyNat) (valFin F (idxOfFold tbl.folds fd))
            (.pair (tyFin P) tyNat (valFin P (idxOfPoly tbl.polys (G, fd.γ))) (ValTree.ofNat u)))))

/-- Encode `DpCekFrame` into `tyDpFrame`. -/
@[expose] def encDpFrame (tbl : DpTables) : DpCekFrame → ValTree
  | .exprFrame e =>
    let E := tbl.exprs.length - 1
    let F := tbl.folds.length - 1
    let P := tbl.polys.length - 1
    .inj true (tyDpFrameL E) (tyDpFrameR F P)
      (.inj true (tyFin E) tyDpFrameLR (valFin E (idxOfExpr tbl.exprs e)))
  | .pair₂ a₁ =>
    let E := tbl.exprs.length - 1
    let F := tbl.folds.length - 1
    let P := tbl.polys.length - 1
    .inj true (tyDpFrameL E) (tyDpFrameR F P)
      (.inj false (tyFin E) tyDpFrameLR (.inj true tyNat .unit (ValTree.ofNat a₁)))
  | .popEnv =>
    let E := tbl.exprs.length - 1
    let F := tbl.folds.length - 1
    let P := tbl.polys.length - 1
    .inj true (tyDpFrameL E) (tyDpFrameR F P)
      (.inj false (tyFin E) tyDpFrameLR (.inj false tyNat .unit .unit))
  | .apInj b F₁ F₂ γ =>
    let E := tbl.exprs.length - 1
    let F := tbl.folds.length - 1
    let P := tbl.polys.length - 1
    .inj false (tyDpFrameL E) (tyDpFrameR F P)
      (.inj true (tyDpFrameRL F P) (tyDpFrameRR F)
        (.inj true (.prod tyBool (tyFin P)) (tyDpFrameRLR F P)
          (.pair tyBool (tyFin P) (ValTree.ofBool b)
            (valFin P (idxOfPoly tbl.polys (.sum F₁ F₂, γ))))))
  | .apPair1 fd F₁ F₂ c₂ =>
    let E := tbl.exprs.length - 1
    let F := tbl.folds.length - 1
    let P := tbl.polys.length - 1
    .inj false (tyDpFrameL E) (tyDpFrameR F P)
      (.inj true (tyDpFrameRL F P) (tyDpFrameRR F)
        (.inj false (.prod tyBool (tyFin P)) (tyDpFrameRLR F P)
          (.inj true (.prod (tyFin F) (.prod (tyFin P) tyNat)) (.prod (tyFin P) tyNat)
            (.pair (tyFin F) (.prod (tyFin P) tyNat) (valFin F (idxOfFold tbl.folds fd))
              (.pair (tyFin P) tyNat
                (valFin P (idxOfPoly tbl.polys (.prod F₁ F₂, fd.γ))) (ValTree.ofNat c₂))))))
  | .apPair2 F₁ F₂ γ r₁ =>
    let E := tbl.exprs.length - 1
    let F := tbl.folds.length - 1
    let P := tbl.polys.length - 1
    .inj false (tyDpFrameL E) (tyDpFrameR F P)
      (.inj true (tyDpFrameRL F P) (tyDpFrameRR F)
        (.inj false (.prod tyBool (tyFin P)) (tyDpFrameRLR F P)
          (.inj false (.prod (tyFin F) (.prod (tyFin P) tyNat)) (.prod (tyFin P) tyNat)
            (.pair (tyFin P) tyNat
              (valFin P (idxOfPoly tbl.polys (.prod F₁ F₂, γ))) (ValTree.ofNat r₁)))))
  | .foldFinish fd w =>
    let E := tbl.exprs.length - 1
    let F := tbl.folds.length - 1
    let P := tbl.polys.length - 1
    .inj false (tyDpFrameL E) (tyDpFrameR F P)
      (.inj false (tyDpFrameRL F P) (tyDpFrameRR F)
        (.inj true (.prod (tyFin F) tyNat) tyDpFrameRRR
          (.pair (tyFin F) tyNat (valFin F (idxOfFold tbl.folds fd)) (ValTree.ofNat w))))
  | .foldStore w =>
    let E := tbl.exprs.length - 1
    let F := tbl.folds.length - 1
    let P := tbl.polys.length - 1
    .inj false (tyDpFrameL E) (tyDpFrameR F P)
      (.inj false (tyDpFrameRL F P) (tyDpFrameRR F)
        (.inj false (.prod (tyFin F) tyNat) tyDpFrameRRR
          (.inj true tyNat .unit (ValTree.ofNat w))))
  | .foldExit =>
    let E := tbl.exprs.length - 1
    let F := tbl.folds.length - 1
    let P := tbl.polys.length - 1
    .inj false (tyDpFrameL E) (tyDpFrameR F P)
      (.inj false (tyDpFrameRL F P) (tyDpFrameRR F)
        (.inj false (.prod (tyFin F) tyNat) tyDpFrameRRR (.inj false tyNat .unit .unit)))

/-- Encode `DpCekState.env` as a `tyNat`-keyed association list via `idxOfVar tbl.vars`. -/
@[expose] def encDpEnv (tbl : DpTables) (ρ : List (ℕ × ℕ)) : ValTree :=
  encNatAlist tyNat (ρ.map fun p ↦ (idxOfVar tbl.vars p.1, ValTree.ofNat p.2))

/-- Encode `DpCekState.kont` as a `tyList` of `encDpFrame`. -/
@[expose] def encDpKont (tbl : DpTables) (k : List DpCekFrame) : ValTree :=
  ValTree.ofList (tyDpFrame (tbl.exprs.length - 1) (tbl.folds.length - 1) (tbl.polys.length - 1))
    (k.map (encDpFrame tbl))

/-- Encode one fold memoization table as a `tyNat`-keyed association list. -/
@[expose] def encDpMemo (m : List (ℕ × ℕ)) : ValTree :=
  encNatAlist tyNat (m.map fun p ↦ (p.1, ValTree.ofNat p.2))

/-- Encode `DpCekState.memos` as a `tyList` of `encDpMemo`. -/
@[expose] def encDpMemos (ms : List (List (ℕ × ℕ))) : ValTree :=
  ValTree.ofList tyDpMemo (ms.map encDpMemo)

/-- Encode a full `DpCekState` at `tyDpState`. -/
@[expose] def encDpState (tbl : DpTables) (s : DpCekState) : ValTree :=
  let E := tbl.exprs.length - 1
  let F := tbl.folds.length - 1
  let P := tbl.polys.length - 1
  .pair tyVtg (.prod (tyDpCtrl E F P) (.prod tyDpEnv (.prod (tyDpKont E F P) tyDpMemos)))
    (encVtgNodes s.heap)
    (.pair (tyDpCtrl E F P) (.prod tyDpEnv (.prod (tyDpKont E F P) tyDpMemos))
      (encDpCtrl tbl s.ctrl)
      (.pair tyDpEnv (.prod (tyDpKont E F P) tyDpMemos)
        (encDpEnv tbl s.env)
        (.pair (tyDpKont E F P) tyDpMemos (encDpKont tbl s.kont) (encDpMemos s.memos))))

/-- `encDpCtrl` is well-typed at `tyDpCtrl`. -/
theorem hasType_encDpCtrl (tbl : DpTables) (c : DpCekCtrl) :
    (encDpCtrl tbl c).HasType
      (tyDpCtrl (tbl.exprs.length - 1) (tbl.folds.length - 1) (tbl.polys.length - 1)) := by
  cases c with
  | expr _ => exact .inj_left (hasType_valFin _ _)
  | val _ => exact .inj_right (.inj_left (ValTree.hasType_ofNat _))
  | foldCall _ _ =>
    exact .inj_right (.inj_right (.inj_left (.pair (hasType_valFin _ _) (ValTree.hasType_ofNat _))))
  | applyP _ _ _ =>
    exact .inj_right (.inj_right (.inj_right (.pair (hasType_valFin _ _)
      (.pair (hasType_valFin _ _) (ValTree.hasType_ofNat _)))))

/-- `encDpFrame` is well-typed at `tyDpFrame`. -/
theorem hasType_encDpFrame (tbl : DpTables) (fr : DpCekFrame) :
    (encDpFrame tbl fr).HasType
      (tyDpFrame (tbl.exprs.length - 1) (tbl.folds.length - 1) (tbl.polys.length - 1)) := by
  cases fr with
  | exprFrame _ => exact .inj_left (.inj_left (hasType_valFin _ _))
  | pair₂ _ => exact .inj_left (.inj_right (.inj_left (ValTree.hasType_ofNat _)))
  | popEnv => exact .inj_left (.inj_right (.inj_right .unit))
  | apInj b _ _ _ =>
    exact .inj_right (.inj_left (.inj_left (.pair (hasType_ofBool b) (hasType_valFin _ _))))
  | apPair1 _ _ _ _ =>
    exact .inj_right (.inj_left (.inj_right (.inj_left (.pair (hasType_valFin _ _)
      (.pair (hasType_valFin _ _) (ValTree.hasType_ofNat _))))))
  | apPair2 _ _ _ _ =>
    exact .inj_right (.inj_left (.inj_right (.inj_right (.pair (hasType_valFin _ _)
      (ValTree.hasType_ofNat _)))))
  | foldFinish _ _ =>
    exact .inj_right (.inj_right (.inj_left (.pair (hasType_valFin _ _) (ValTree.hasType_ofNat _))))
  | foldStore _ => exact .inj_right (.inj_right (.inj_right (.inj_left (ValTree.hasType_ofNat _))))
  | foldExit => exact .inj_right (.inj_right (.inj_right (.inj_right .unit)))

/-- `encDpEnv` is well-typed at `tyDpEnv`. -/
theorem hasType_encDpEnv (tbl : DpTables) (ρ : List (ℕ × ℕ)) :
    (encDpEnv tbl ρ).HasType tyDpEnv :=
  hasType_encNatAlist fun p hp ↦ by
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp; exact ValTree.hasType_ofNat q.2

/-- `encDpKont` is well-typed at `tyDpKont`. -/
theorem hasType_encDpKont (tbl : DpTables) (k : List DpCekFrame) :
    (encDpKont tbl k).HasType
      (tyDpKont (tbl.exprs.length - 1) (tbl.folds.length - 1) (tbl.polys.length - 1)) :=
  hasType_ofList fun u hu ↦ by
    obtain ⟨fr, _, rfl⟩ := List.mem_map.mp hu; exact hasType_encDpFrame tbl fr

/-- `encDpMemo` is well-typed at `tyDpMemo`. -/
theorem hasType_encDpMemo (m : List (ℕ × ℕ)) : (encDpMemo m).HasType tyDpMemo :=
  hasType_encNatAlist fun p hp ↦ by
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp; exact ValTree.hasType_ofNat q.2

/-- `encDpMemos` is well-typed at `tyDpMemos`. -/
theorem hasType_encDpMemos (ms : List (List (ℕ × ℕ))) : (encDpMemos ms).HasType tyDpMemos :=
  hasType_ofList fun u hu ↦ by
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hu; exact hasType_encDpMemo m

/-- `encDpState` is well-typed at `tyDpState`. -/
theorem hasType_encDpState (tbl : DpTables) (s : DpCekState) :
    (encDpState tbl s).HasType
      (tyDpState (tbl.exprs.length - 1) (tbl.folds.length - 1) (tbl.polys.length - 1)) :=
  .pair (hasType_encVtgNodes s.heap)
    (.pair (hasType_encDpCtrl tbl s.ctrl)
      (.pair (hasType_encDpEnv tbl s.env)
        (.pair (hasType_encDpKont tbl s.kont) (hasType_encDpMemos s.memos))))

/-- Lookup in `encDpEnv` agrees with `dpLookup` whenever all variable IDs lie in `tbl.vars`. -/
theorem find?_encDpEnv {vars : List ℕ} {ρ : List (ℕ × ℕ)} {x : ℕ}
    (hx : x ∈ vars) (hρ : ∀ p ∈ ρ, p.1 ∈ vars) :
    ((ρ.map fun p ↦ (idxOfVar vars p.1, ValTree.ofNat p.2)).find?
      (fun q ↦ q.1 == idxOfVar vars x)) =
    (dpLookup ρ x).map fun a ↦ (idxOfVar vars x, ValTree.ofNat a) := by
  induction ρ with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨y, r⟩
    have hy : y ∈ vars := hρ (y, r) List.mem_cons_self
    have hrest : ∀ q ∈ rest, q.1 ∈ vars := fun q hq ↦ hρ q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, List.find?_cons, dpLookup_cons]
    by_cases hyx : y = x
    · subst hyx; simp
    · have h1 : (y == x) = false := beq_false_of_ne hyx
      have h2 : (idxOfVar vars y == idxOfVar vars x) = false :=
        beq_false_of_ne fun heq ↦ hyx (idxOfVar_injOn hy hx heq)
      simp only [h1, h2]
      exact ih hrest

/-- Lookup in `encDpMemo` agrees with `dpLookup`. -/
theorem find?_encDpMemo (m : List (ℕ × ℕ)) (w : ℕ) :
    ((m.map fun p ↦ (p.1, ValTree.ofNat p.2)).find? (fun q ↦ q.1 == w)) =
    (dpLookup m w).map fun a ↦ (w, ValTree.ofNat a) := by
  induction m with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨u, r⟩
    simp only [List.map_cons, List.find?_cons, dpLookup_cons]
    by_cases huw : u = w
    · subst huw; simp
    · have h1 : (u == w) = false := beq_false_of_ne huw
      simp only [h1]; exact ih

/-! ### Safe `RS₁⁻` Builders for DP-CEK States, Controls, and Frames -/

/-- Extract normal clock `b` from `.var 0 : tyNat × safe(tyDpState)`. -/
@[expose] def eDpB : Expr := .proj true (.var 0)

/-- Extract safe state `st` from `.var 0 : tyNat × safe(tyDpState)`. -/
@[expose] def eDpSt : Expr := .proj false (.var 0)

/-- Extract safe heap `H` from `.var 0`. -/
@[expose] def eDpHeap : Expr := .proj true eDpSt

/-- Extract safe control `ctrl` from `.var 0`. -/
@[expose] def eDpCtrl : Expr := .proj true (.proj false eDpSt)

/-- Extract safe env `ρ` from `.var 0`. -/
@[expose] def eDpEnv : Expr := .proj true (.proj false (.proj false eDpSt))

/-- Extract safe kont `k` from `.var 0`. -/
@[expose] def eDpKont : Expr := .proj true (.proj false (.proj false (.proj false eDpSt)))

/-- Extract safe memo stack `ms` from `.var 0`. -/
@[expose] def eDpMemos : Expr := .proj false (.proj false (.proj false (.proj false eDpSt)))

/-- Construct a safe `tyDpState` tuple from its 5 components. -/
@[expose] def eMkDpState (h c e k m : Expr) : Expr :=
  .pair h (.pair c (.pair e (.pair k m)))

/-- Safe control builder `.expr idx`. -/
@[expose] def eCtrlExpr (E F P idx : ℕ) : Expr :=
  .inj true (tyFin E) (tyDpCtrlT1 F P) (eValFinS E idx)

/-- Safe control builder `.val aE`. -/
@[expose] def eCtrlVal (E F P : ℕ) (aE : Expr) : Expr :=
  .inj false (tyFin E) (tyDpCtrlT1 F P) (.inj true tyNat (tyDpCtrlT2 F P) aE)

/-- Safe control builder `.foldCall fE wE`. -/
@[expose] def eCtrlFoldCall (E F P : ℕ) (fE wE : Expr) : Expr :=
  .inj false (tyFin E) (tyDpCtrlT1 F P)
    (.inj false tyNat (tyDpCtrlT2 F P)
      (.inj true (.prod (tyFin F) tyNat) (.prod (tyFin F) (.prod (tyFin P) tyNat)) (.pair fE wE)))

/-- Safe control builder `.applyP fE pE uE`. -/
@[expose] def eCtrlApplyP (E F P : ℕ) (fE pE uE : Expr) : Expr :=
  .inj false (tyFin E) (tyDpCtrlT1 F P)
    (.inj false tyNat (tyDpCtrlT2 F P)
      (.inj false (.prod (tyFin F) tyNat) (.prod (tyFin F) (.prod (tyFin P) tyNat))
        (.pair fE (.pair pE uE))))

/-- Safe frame builder `.exprFrame idx`. -/
@[expose] def eFrExpr (E F P idx : ℕ) : Expr :=
  .inj true (tyDpFrameL E) (tyDpFrameR F P) (.inj true (tyFin E) tyDpFrameLR (eValFinS E idx))

/-- Safe frame builder `.pair₂ a₁E`. -/
@[expose] def eFrPair2 (E F P : ℕ) (a₁E : Expr) : Expr :=
  .inj true (tyDpFrameL E) (tyDpFrameR F P)
    (.inj false (tyFin E) tyDpFrameLR (.inj true tyNat .unit a₁E))

/-- Safe frame builder `.popEnv`. -/
@[expose] def eFrPopEnv (E F P : ℕ) : Expr :=
  .inj true (tyDpFrameL E) (tyDpFrameR F P)
    (.inj false (tyFin E) tyDpFrameLR (.inj false tyNat .unit eUnitS))

/-- Safe frame builder `.apInj bE pIdx`. -/
@[expose] def eFrApInj (E F P : ℕ) (bE : Expr) (pIdx : ℕ) : Expr :=
  .inj false (tyDpFrameL E) (tyDpFrameR F P)
    (.inj true (tyDpFrameRL F P) (tyDpFrameRR F)
      (.inj true (.prod tyBool (tyFin P)) (tyDpFrameRLR F P) (.pair bE (eValFinS P pIdx))))

/-- Safe frame builder `.apPair1 fE pIdx c₂E`. -/
@[expose] def eFrApPair1 (E F P : ℕ) (fE : Expr) (pIdx : ℕ) (c₂E : Expr) : Expr :=
  .inj false (tyDpFrameL E) (tyDpFrameR F P)
    (.inj true (tyDpFrameRL F P) (tyDpFrameRR F)
      (.inj false (.prod tyBool (tyFin P)) (tyDpFrameRLR F P)
        (.inj true (.prod (tyFin F) (.prod (tyFin P) tyNat)) (.prod (tyFin P) tyNat)
          (.pair fE (.pair (eValFinS P pIdx) c₂E)))))

/-- Safe frame builder `.apPair2 pE r₁E`. -/
@[expose] def eFrApPair2 (E F P : ℕ) (pE r₁E : Expr) : Expr :=
  .inj false (tyDpFrameL E) (tyDpFrameR F P)
    (.inj true (tyDpFrameRL F P) (tyDpFrameRR F)
      (.inj false (.prod tyBool (tyFin P)) (tyDpFrameRLR F P)
        (.inj false (.prod (tyFin F) (.prod (tyFin P) tyNat)) (.prod (tyFin P) tyNat)
          (.pair pE r₁E))))

/-- Safe frame builder `.foldFinish fE wE`. -/
@[expose] def eFrFoldFinish (E F P : ℕ) (fE wE : Expr) : Expr :=
  .inj false (tyDpFrameL E) (tyDpFrameR F P)
    (.inj false (tyDpFrameRL F P) (tyDpFrameRR F)
      (.inj true (.prod (tyFin F) tyNat) tyDpFrameRRR (.pair fE wE)))

/-- Safe frame builder `.foldStore wE`. -/
@[expose] def eFrFoldStore (E F P : ℕ) (wE : Expr) : Expr :=
  .inj false (tyDpFrameL E) (tyDpFrameR F P)
    (.inj false (tyDpFrameRL F P) (tyDpFrameRR F)
      (.inj false (.prod (tyFin F) tyNat) tyDpFrameRRR (.inj true tyNat .unit wE)))

/-- Safe frame builder `.foldExit`. -/
@[expose] def eFrFoldExit (E F P : ℕ) : Expr :=
  .inj false (tyDpFrameL E) (tyDpFrameR F P)
    (.inj false (tyDpFrameRL F P) (tyDpFrameRR F)
      (.inj false (.prod (tyFin F) tyNat) tyDpFrameRRR (.inj false tyNat .unit eUnitS)))

/-- Typing of `eMkDpState`. -/
theorem hasTypeRS1_eMkDpState {Γ : Ctx RTy} {E F P : ℕ} {h c e k m : Expr}
    (hh : HasTypeRS1 Γ h (.ground (safeTy tyVtg)))
    (hc : HasTypeRS1 Γ c (.ground (safeTy (tyDpCtrl E F P))))
    (he : HasTypeRS1 Γ e (.ground (safeTy tyDpEnv)))
    (hk : HasTypeRS1 Γ k (.ground (safeTy (tyDpKont E F P))))
    (hm : HasTypeRS1 Γ m (.ground (safeTy tyDpMemos))) :
    HasTypeRS1 Γ (eMkDpState h c e k m) (.ground (safeTy (tyDpState E F P))) :=
  .pair hh (.pair hc (.pair he (.pair hk hm)))

/-- `EvalVal` constructor for `eMkDpState` matching `encDpState`. -/
theorem evalVal_eMkDpState {tbl : DpTables} {ρ : ValEnv} {hE cE eE kE mE : Expr}
    {H : List VNode} {ctrl : DpCekCtrl} {env : List (ℕ × ℕ)} {k : List DpCekFrame}
    {ms : List (List (ℕ × ℕ))}
    (hh : EvalVal hE ρ (encVtgNodes H))
    (hc : EvalVal cE ρ (encDpCtrl tbl ctrl))
    (he : EvalVal eE ρ (encDpEnv tbl env))
    (hk : EvalVal kE ρ (encDpKont tbl k))
    (hm : EvalVal mE ρ (encDpMemos ms)) :
    EvalVal (eMkDpState hE cE eE kE mE) ρ (encDpState tbl ⟨H, ctrl, env, k, ms⟩) :=
  evalVal_pair' (hasType_encVtgNodes H)
    (.pair (hasType_encDpCtrl tbl ctrl)
      (.pair (hasType_encDpEnv tbl env)
        (.pair (hasType_encDpKont tbl k) (hasType_encDpMemos ms)))) hh
    (evalVal_pair' (hasType_encDpCtrl tbl ctrl)
      (.pair (hasType_encDpEnv tbl env)
        (.pair (hasType_encDpKont tbl k) (hasType_encDpMemos ms))) hc
      (evalVal_pair' (hasType_encDpEnv tbl env)
        (.pair (hasType_encDpKont tbl k) (hasType_encDpMemos ms)) he
        (evalVal_pair' (hasType_encDpKont tbl k) (hasType_encDpMemos ms) hk hm)))

/-- Helper proving typing of all `eDp*` projections from `Γ.lookup 0`. -/
theorem hasTypeRS1_eDpProj {Γ : Ctx RTy} {E F P : ℕ}
    (h0 : Γ.lookup 0 = some (.prod (.normMu polyNat) (safeTy (tyDpState E F P)))) :
    HasTypeRS1 Γ eDpB (.ground (.normMu polyNat)) ∧
    HasTypeRS1 Γ eDpSt (.ground (safeTy (tyDpState E F P))) ∧
    HasTypeRS1 Γ eDpHeap (.ground (safeTy tyVtg)) ∧
    HasTypeRS1 Γ eDpCtrl (.ground (safeTy (tyDpCtrl E F P))) ∧
    HasTypeRS1 Γ eDpEnv (.ground (safeTy tyDpEnv)) ∧
    HasTypeRS1 Γ eDpKont (.ground (safeTy (tyDpKont E F P))) ∧
    HasTypeRS1 Γ eDpMemos (.ground (safeTy tyDpMemos)) := by
  have hDom : (RTy.prod (.normMu polyNat) (safeTy (tyDpState E F P))).isInhabited = true := by
    simp [show (RTy.normMu polyNat).isInhabited = true from isInhabited_tyNat]
  have hv0 : HasTypeRS1 Γ (.var 0) (.ground (.prod (.normMu polyNat) (safeTy (tyDpState E F P)))) :=
    .var h0 hDom
  have hb : HasTypeRS1 Γ eDpB (.ground (.normMu polyNat)) := .proj (b := true) hv0
  have hst : HasTypeRS1 Γ eDpSt (.ground (safeTy (tyDpState E F P))) := .proj (b := false) hv0
  have hst' : HasTypeRS1 Γ eDpSt (.ground (.prod (safeTy tyVtg)
      (.prod (safeTy (tyDpCtrl E F P)) (.prod (safeTy tyDpEnv)
        (.prod (safeTy (tyDpKont E F P)) (safeTy tyDpMemos)))))) := hst
  have h1 := HasTypeRSExt.proj (b := false) hst'
  have h2 := HasTypeRSExt.proj (b := false) h1
  have h3 := HasTypeRSExt.proj (b := false) h2
  exact ⟨hb, hst, .proj (b := true) hst', .proj (b := true) h1,
    .proj (b := true) h2, .proj (b := true) h3, .proj (b := false) h3⟩

/-- `EvalVal` projections from `.var 0 = (b, encDpState tbl s)`. -/
theorem evalVal_eDpProj {tbl : DpTables} {ρ : ValEnv} {b : ℕ} {s : DpCekState}
    (hv0 : EvalVal (.var 0) ρ
      (.pair tyNat (tyDpState (tbl.exprs.length - 1) (tbl.folds.length - 1) (tbl.polys.length - 1))
        (ValTree.ofNat b) (encDpState tbl s))) :
    EvalVal eDpB ρ (ValTree.ofNat b) ∧
    EvalVal eDpSt ρ (encDpState tbl s) ∧
    EvalVal eDpHeap ρ (encVtgNodes s.heap) ∧
    EvalVal eDpCtrl ρ (encDpCtrl tbl s.ctrl) ∧
    EvalVal eDpEnv ρ (encDpEnv tbl s.env) ∧
    EvalVal eDpKont ρ (encDpKont tbl s.kont) ∧
    EvalVal eDpMemos ρ (encDpMemos s.memos) := by
  have hb := evalVal_proj_true hv0
  have hst := evalVal_proj_false hv0
  have h1 := evalVal_proj_false hst
  have h2 := evalVal_proj_false h1
  have h3 := evalVal_proj_false h2
  exact ⟨hb, hst, evalVal_proj_true hst, evalVal_proj_true h1,
    evalVal_proj_true h2, evalVal_proj_true h3, evalVal_proj_false h3⟩

/-- Pushing a node onto `encVtgNodes` matches `encVtgNodes (H ++ [nd])`. -/
theorem encVtgNodes_append_singleton (H : List VNode) (nd : VNode) :
    ValTree.ofList tyVertex (encVNode nd :: H.reverse.map encVNode) = encVtgNodes (H ++ [nd]) := by
  simp [encVtgNodes_eq_ofList]

/-! ### Sequentiality and Encoding API Lemmas -/

/-- `eDpB` has sequential folds after erasure. -/
@[simp] theorem seq_eDpB : eDpB.eraseRS1.allFoldsSequential = true := rfl
/-- `eDpSt` has sequential folds after erasure. -/
@[simp] theorem seq_eDpSt : eDpSt.eraseRS1.allFoldsSequential = true := rfl
/-- `eDpHeap` has sequential folds after erasure. -/
@[simp] theorem seq_eDpHeap : eDpHeap.eraseRS1.allFoldsSequential = true := rfl
/-- `eDpCtrl` has sequential folds after erasure. -/
@[simp] theorem seq_eDpCtrl : eDpCtrl.eraseRS1.allFoldsSequential = true := rfl
/-- `eDpEnv` has sequential folds after erasure. -/
@[simp] theorem seq_eDpEnv : eDpEnv.eraseRS1.allFoldsSequential = true := rfl
/-- `eDpKont` has sequential folds after erasure. -/
@[simp] theorem seq_eDpKont : eDpKont.eraseRS1.allFoldsSequential = true := rfl
/-- `eDpMemos` has sequential folds after erasure. -/
@[simp] theorem seq_eDpMemos : eDpMemos.eraseRS1.allFoldsSequential = true := rfl
/-- Sequentiality of `eMkDpState`. -/
@[simp] theorem seq_eMkDpState (h c e k m : Expr) :
    (eMkDpState h c e k m).eraseRS1.allFoldsSequential =
      (h.eraseRS1.allFoldsSequential &&
        (c.eraseRS1.allFoldsSequential &&
          (e.eraseRS1.allFoldsSequential &&
            (k.eraseRS1.allFoldsSequential && m.eraseRS1.allFoldsSequential)))) := rfl
/-- Sequentiality of `eCtrlExpr`. -/
@[simp] theorem seq_eCtrlExpr (E F P idx : ℕ) :
    (eCtrlExpr E F P idx).eraseRS1.allFoldsSequential = true := by
  simp [eCtrlExpr, seq_eValFinS]
/-- Sequentiality of `eCtrlVal`. -/
@[simp] theorem seq_eCtrlVal (E F P : ℕ) (aE : Expr) :
    (eCtrlVal E F P aE).eraseRS1.allFoldsSequential = aE.eraseRS1.allFoldsSequential := rfl
/-- Sequentiality of `eCtrlFoldCall`. -/
@[simp] theorem seq_eCtrlFoldCall (E F P : ℕ) (fE wE : Expr) :
    (eCtrlFoldCall E F P fE wE).eraseRS1.allFoldsSequential =
      (fE.eraseRS1.allFoldsSequential && wE.eraseRS1.allFoldsSequential) := rfl
/-- Sequentiality of `eCtrlApplyP`. -/
@[simp] theorem seq_eCtrlApplyP (E F P : ℕ) (fE pE uE : Expr) :
    (eCtrlApplyP E F P fE pE uE).eraseRS1.allFoldsSequential =
      (fE.eraseRS1.allFoldsSequential &&
        (pE.eraseRS1.allFoldsSequential && uE.eraseRS1.allFoldsSequential)) := rfl
/-- Sequentiality of `eFrExpr`. -/
@[simp] theorem seq_eFrExpr (E F P idx : ℕ) :
    (eFrExpr E F P idx).eraseRS1.allFoldsSequential = true := by
  simp [eFrExpr, seq_eValFinS]
/-- Sequentiality of `eFrPair2`. -/
@[simp] theorem seq_eFrPair2 (E F P : ℕ) (a₁E : Expr) :
    (eFrPair2 E F P a₁E).eraseRS1.allFoldsSequential = a₁E.eraseRS1.allFoldsSequential := rfl
/-- Sequentiality of `eFrPopEnv`. -/
@[simp] theorem seq_eFrPopEnv (E F P : ℕ) :
    (eFrPopEnv E F P).eraseRS1.allFoldsSequential = true := rfl
/-- Sequentiality of `eFrApInj`. -/
@[simp] theorem seq_eFrApInj (E F P : ℕ) (bE : Expr) (pIdx : ℕ) :
    (eFrApInj E F P bE pIdx).eraseRS1.allFoldsSequential = bE.eraseRS1.allFoldsSequential := by
  simp [eFrApInj, seq_eValFinS]
/-- Sequentiality of `eFrApPair1`. -/
@[simp] theorem seq_eFrApPair1 (E F P : ℕ) (fE : Expr) (pIdx : ℕ) (c₂E : Expr) :
    (eFrApPair1 E F P fE pIdx c₂E).eraseRS1.allFoldsSequential =
      (fE.eraseRS1.allFoldsSequential && c₂E.eraseRS1.allFoldsSequential) := by
  simp [eFrApPair1, seq_eValFinS]
/-- Sequentiality of `eFrApPair2`. -/
@[simp] theorem seq_eFrApPair2 (E F P : ℕ) (pE r₁E : Expr) :
    (eFrApPair2 E F P pE r₁E).eraseRS1.allFoldsSequential =
      (pE.eraseRS1.allFoldsSequential && r₁E.eraseRS1.allFoldsSequential) := rfl
/-- Sequentiality of `eFrFoldFinish`. -/
@[simp] theorem seq_eFrFoldFinish (E F P : ℕ) (fE wE : Expr) :
    (eFrFoldFinish E F P fE wE).eraseRS1.allFoldsSequential =
      (fE.eraseRS1.allFoldsSequential && wE.eraseRS1.allFoldsSequential) := rfl
/-- Sequentiality of `eFrFoldStore`. -/
@[simp] theorem seq_eFrFoldStore (E F P : ℕ) (wE : Expr) :
    (eFrFoldStore E F P wE).eraseRS1.allFoldsSequential = wE.eraseRS1.allFoldsSequential := rfl
/-- Sequentiality of `eFrFoldExit`. -/
@[simp] theorem seq_eFrFoldExit (E F P : ℕ) :
    (eFrFoldExit E F P).eraseRS1.allFoldsSequential = true := rfl
/-- `encDpCtrl` on `.val a`. -/
theorem encDpCtrl_val (tbl : DpTables) (a : ℕ) :
    encDpCtrl tbl (.val a) =
      .inj false (tyFin (tbl.exprs.length - 1))
        (tyDpCtrlT1 (tbl.folds.length - 1) (tbl.polys.length - 1))
        (.inj true tyNat (tyDpCtrlT2 (tbl.folds.length - 1) (tbl.polys.length - 1))
          (ValTree.ofNat a)) := rfl
/-- Semantic equation for `encDpEnv`. -/
theorem encDpEnv_eq (tbl : DpTables) (ρ : List (ℕ × ℕ)) :
    encDpEnv tbl ρ = encNatAlist tyNat (ρ.map fun p ↦ (idxOfVar tbl.vars p.1, ValTree.ofNat p.2)) :=
  rfl

end Papers.arxiv_2205_10348
