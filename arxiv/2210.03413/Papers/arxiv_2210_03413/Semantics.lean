module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keehang Kwon, Daeseong Kang, "Removing
   Qualified Names in Modular Languages", arXiv:2210.03413, https://arxiv.org/abs/2210.03413.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_03413.Syntax

/-!
# Operational Semantics of the Modular Functional Language (Definition 1)

This module formalizes Definition 1 (, `main.tex`, Section 4,
lines 535–598) of Kwon and Kang, *"Removing Qualified Names in Modular Languages"*
(`arXiv:2210.03413`), together with its core metatheory.

## Main definitions

- `Bc`, `Eval`, `EvalArgs`: the mutually inductive backchaining (Rules 1–4), eager evaluation
  (Rules 5–11), and argument-list evaluation relations from Definition 1 (`main.tex`,
  lines 545–595).
- `SubDefs` and `SubModEnv`: program and module-environment extension preorders.
- `PreprocessDecl` and `EvalTwoPhase`: the two-phase preprocessing semantics described in
  Section 2 (lines 420–422) and Section 4 (lines 503–507).
- `Expr.IsCore`, `FunctionalDecl`, `CoreBodies`: core `REC` expressions and unambiguous
  functional programs.

## Main results

- `eval_mutual_ind`: simultaneous induction principle for `Bc`, `Eval`, and `EvalArgs`.
- `eval_top_iff`, `eval_const_iff`, `eval_val_iff`, `not_eval_var`: value and variable inversions.
- `eval_app_const_iff_bc`, `eval_app_iff`, `bc_iff`: complete characterizations of application
  and backchaining.
- `eval_app_terms_all_const`: every derivable module query `f(t₁,…,tₙ)` has ground constant
  arguments, automatically ensuring Section 1's freshness requirement (`main.tex`, line 378).
- `bc_mono`, `eval_mono`, `eval_env_mono`, `eval_conj_comm`, `eval_conj_assoc`,
  `eval_conj_idem`: monotonicity and conjunction algebra.
- `eval_imp_pure_iff`, `eval_imp_curry_of_left_pure`: pure-declaration implication laws.
- `evalTwoPhase_sound`: soundness of two-phase MI/MQ preprocessing with respect to Definition 1.
- `not_eval_app_of_not_defined`, `not_eval_modQuery_var_of_none`: failure semantics
  (`main.tex`, line 602).
- `eval_deterministic_of_functional`: determinism on core functional programs.
-/

public section

namespace Papers.arxiv_2210_03413

universe u v w z

section StructuralHelpers

variable {C : Type u} {V : Type v} {F : Type w} {Mod : Type z}

/-- Embedding a list of constants as constant expressions is injective. -/
theorem map_exprConst_injective :
    Function.Injective (List.map (Expr.const (C := C) (V := V) (F := F) (Mod := Mod))) := by
  intro cs₁ cs₂ h
  induction cs₁ generalizing cs₂ with
  | nil =>
    cases cs₂ with
    | nil => rfl
    | cons _ _ => cases h
  | cons c₁ cs₁ ih =>
    cases cs₂ with
    | nil => cases h
    | cons c₂ cs₂ =>
      simp only [List.map_cons, List.cons.injEq, Expr.const.injEq] at h
      exact congrArg₂ List.cons h.1 (ih h.2)

/-- A pure declaration cannot contain a module import inside any declaration context. -/
theorem not_isPure_fill_modImport {ctx : DeclCtx C V F Mod} {m : Mod} :
    ¬ (ctx.fill (.modImport m)).IsPure := by
  induction ctx with
  | hole =>
    intro h
    rw [DeclCtx.fill_hole] at h
    cases h
  | conjLeft ctx right ih =>
    intro h
    rw [DeclCtx.fill_conjLeft] at h
    cases h with
    | conj h₁ _ => exact ih h₁
  | conjRight left ctx ih =>
    intro h
    rw [DeclCtx.fill_conjRight] at h
    cases h with
    | conj _ h₂ => exact ih h₂

/-- A pure declaration cannot contain a module query inside any declaration context. -/
theorem not_isPure_fill_modQuery {ctx : DeclCtx C V F Mod} {f : F} {ts : List (Term C V)}
    {v : V} {m : Mod} :
    ¬ (ctx.fill (.modQuery f ts v m)).IsPure := by
  induction ctx with
  | hole =>
    intro h
    rw [DeclCtx.fill_hole] at h
    cases h
  | conjLeft ctx right ih =>
    intro h
    rw [DeclCtx.fill_conjLeft] at h
    cases h with
    | conj h₁ _ => exact ih h₁
  | conjRight left ctx ih =>
    intro h
    rw [DeclCtx.fill_conjRight] at h
    cases h with
    | conj _ h₂ => exact ih h₂

/-- Declaration inclusion preorder: every function definition in `D` appears in `D'`. -/
def SubDefs (D D' : Decl C V F Mod) : Prop :=
  ∀ d, d ∈ D.defs → d ∈ D'.defs

theorem SubDefs.of_forall {D D' : Decl C V F Mod} (h : ∀ d, d ∈ D.defs → d ∈ D'.defs) :
    SubDefs D D' := h

theorem SubDefs.mem {D D' : Decl C V F Mod} (h : SubDefs D D')
    {d : F × List (Term C V) × Expr C V F Mod} (hd : d ∈ D.defs) : d ∈ D'.defs := h d hd

theorem SubDefs.refl (D : Decl C V F Mod) : SubDefs D D :=
  fun _ h ↦ h

theorem SubDefs.trans {D₁ D₂ D₃ : Decl C V F Mod}
    (h₁₂ : SubDefs D₁ D₂) (h₂₃ : SubDefs D₂ D₃) : SubDefs D₁ D₃ :=
  fun d hd ↦ h₂₃ d (h₁₂ d hd)

theorem SubDefs.conj_left (D₁ D₂ : Decl C V F Mod) : SubDefs D₁ (.conj D₁ D₂) := by
  intro d hd
  rw [Decl.defs_conj]
  exact List.mem_append_left _ hd

theorem SubDefs.conj_right (D₁ D₂ : Decl C V F Mod) : SubDefs D₂ (.conj D₁ D₂) := by
  intro d hd
  rw [Decl.defs_conj]
  exact List.mem_append_right _ hd

theorem SubDefs.conj_mono {D₁ D₁' D₂ D₂' : Decl C V F Mod}
    (h₁ : SubDefs D₁ D₁') (h₂ : SubDefs D₂ D₂') :
    SubDefs (.conj D₁ D₂) (.conj D₁' D₂') := by
  intro d hd
  simp only [Decl.defs_conj, List.mem_append] at hd ⊢
  exact hd.elim (fun h ↦ Or.inl (h₁ d h)) (fun h ↦ Or.inr (h₂ d h))

/-- Module-environment extension preorder: every module defined in `M` has the same declarations
in `M'`. -/
def SubModEnv (M M' : ModEnv C V F Mod) : Prop :=
  ∀ m D_m, M m = some D_m → M' m = some D_m

theorem SubModEnv.refl (M : ModEnv C V F Mod) : SubModEnv M M :=
  fun _ _ h ↦ h

theorem SubModEnv.trans {M₁ M₂ M₃ : ModEnv C V F Mod}
    (h₁₂ : SubModEnv M₁ M₂) (h₂₃ : SubModEnv M₂ M₃) : SubModEnv M₁ M₃ :=
  fun m D_m h ↦ h₂₃ m D_m (h₁₂ m D_m h)

/-- Core `REC` expressions containing no declaration implications `D → E`
(`main.tex`, Section 2, lines 406–409). -/
inductive Expr.IsCore : Expr C V F Mod → Prop where
  | const (c : C) : Expr.IsCore (.const c)
  | var (x : V) : Expr.IsCore (.var x)
  | app (h : F) {args : List (Expr C V F Mod)} :
      (∀ e ∈ args, Expr.IsCore e) → Expr.IsCore (.app h args)
  | top : Expr.IsCore .top

/-- Every function body in `D` is a core `REC` expression (free of `→`). -/
def CoreBodies (D : Decl C V F Mod) : Prop :=
  ∀ h ts E, (h, ts, E) ∈ D.defs → E.IsCore

theorem CoreBodies.of_forall {D : Decl C V F Mod}
    (h : ∀ f ts E, (f, ts, E) ∈ D.defs → E.IsCore) : CoreBodies D := h

theorem CoreBodies.isCore {D : Decl C V F Mod} (hD : CoreBodies D)
    {f : F} {ts : List (Term C V)} {E : Expr C V F Mod} (hmem : (f, ts, E) ∈ D.defs) :
    E.IsCore := hD f ts E hmem

end StructuralHelpers

section OperationalSemantics

variable {C : Type u} {V : Type v} {F : Type w} {Mod : Type z} [DecidableEq V]

mutual
  /-- Backchaining relation `bc(D₁, D, h(c₁,…,cₙ), K)` defined by Rules (1)–(4) of Definition 1
  (`main.tex`, Section 4, lines 545–565). -/
  inductive Bc (M : ModEnv C V F Mod) :
      Decl C V F Mod → Decl C V F Mod → F → List C → Val C → Prop where
    /-- Rule (1) (`main.tex:545-546`): `bc(h(c₁,…,cₙ) = E, D, h(c₁,…,cₙ), K)` if
    `eval(D, E, K)`. -/
    | groundDef {D : Decl C V F Mod} {h : F} {cs : List C} {E : Expr C V F Mod} {K : Val C} :
        Eval M D E K →
        Bc M (.funcDef h (Term.ofConsts cs) E) D h cs K
    /-- Rule (2) (`main.tex:552-553`): `bc(D₁ ∧ D₂, D, h(c₁,…,cₙ), K)` if
    `bc(D₁, D, h(c₁,…,cₙ), K)`. -/
    | conjLeft {D₁ D₂ D : Decl C V F Mod} {h : F} {cs : List C} {K : Val C} :
        Bc M D₁ D h cs K →
        Bc M (.conj D₁ D₂) D h cs K
    /-- Rule (3) (`main.tex:555-556`): `bc(D₁ ∧ D₂, D, h(c₁,…,cₙ), K)` if
    `bc(D₂, D, h(c₁,…,cₙ), K)`. -/
    | conjRight {D₁ D₂ D : Decl C V F Mod} {h : F} {cs : List C} {K : Val C} :
        Bc M D₂ D h cs K →
        Bc M (.conj D₁ D₂) D h cs K
    /-- Rule (4) (`main.tex:562-565`): argument passing on `h(t₁,…,tₙ) = E` via matching
    substitution `σ`, reducing to `bc(h(c₁,…,cₙ) = σ(E), D, h(c₁,…,cₙ), K)`. -/
    | argPass {D : Decl C V F Mod} {h : F} {ts : List (Term C V)} {cs : List C}
        {σ : SubstMap C V} {E : Expr C V F Mod} {K : Val C} :
        MatchesParams ts cs σ →
        Bc M (.funcDef h (Term.ofConsts cs) (substExprMap σ E)) D h cs K →
        Bc M (.funcDef h ts E) D h cs K

  /-- Eager evaluation relation `eval(D, E, K)` defined by Rules (5)–(11) of Definition 1
  (`main.tex`, Section 4, lines 567–595). -/
  inductive Eval (M : ModEnv C V F Mod) :
      Decl C V F Mod → Expr C V F Mod → Val C → Prop where
    /-- Rule (5) (`main.tex:567-568`): `eval(D, ⊤, ⊤)`. -/
    | top {D : Decl C V F Mod} :
        Eval M D .top .top
    /-- Rule (6) (`main.tex:570`): `eval(D, c, c)`. -/
    | const {D : Decl C V F Mod} {c : C} :
        Eval M D (.const c) (.const c)
    /-- Rule (7) (`main.tex:572-573`): `eval(D, h(c₁,…,cₙ), K)` if
    `bc(D, D, h(c₁,…,cₙ), K)`. -/
    | appConst {D : Decl C V F Mod} {h : F} {cs : List C} {K : Val C} :
        Bc M D D h cs K →
        Eval M D (.app h (cs.map .const)) K
    /-- Rule (8) (`main.tex:576-577`): `eval(D, h(E₁,…,Eₙ), K)` if `eval(D, Eᵢ, cᵢ)` and
    `eval(D, h(c₁,…,cₙ), K)`. -/
    | appEval {D : Decl C V F Mod} {h : F} {es : List (Expr C V F Mod)}
        {cs : List C} {K : Val C} :
        EvalArgs M D es cs →
        Eval M D (.app h (cs.map .const)) K →
        Eval M D (.app h es) K
    /-- Rule (9) (`main.tex:583-585`): DI expression `eval(D, D₁ → E, K)` if
    `eval(D ∧ D₁, E, K)`. -/
    | imp {D D₁ : Decl C V F Mod} {E : Expr C V F Mod} {K : Val C} :
        Eval M (.conj D D₁) E K →
        Eval M D (.imp D₁ E) K
    /-- Rule (10) (`main.tex:587-590`): MI expression replacing `/m` in a declaration context
    with the declarations `D₃` contained in module `m`. -/
    | modImport {D D₃ : Decl C V F Mod} {ctx : DeclCtx C V F Mod} {m : Mod}
        {E : Expr C V F Mod} {K : Val C} :
        M m = some D₃ →
        Eval M D (.imp (ctx.fill D₃) E) K →
        Eval M D (.imp (ctx.fill (.modImport m)) E) K
    /-- Rule (11) (`main.tex:592-595`): MQ expression evaluating `f(t₁,…,tₙ)` w.r.t. module `m`
    to `w`, replacing the query with `f(t₁,…,tₙ) = w`, and substituting `w` for `v` in `E`. -/
    | modQuery {D D_m : Decl C V F Mod} {ctx : DeclCtx C V F Mod}
        {f : F} {ts : List (Term C V)} {v : V} {m : Mod} {w : Val C}
        {E E' : Expr C V F Mod} {K : Val C} :
        M m = some D_m →
        Eval M D_m (.app f (ts.map Term.toExpr)) w →
        substExprVal v w E = some E' →
        Eval M D (.imp (ctx.fill (.funcDef f ts w.toExpr)) E') K →
        Eval M D (.imp (ctx.fill (.modQuery f ts v m)) E) K

  /-- Eager evaluation of an argument list `E₁,…,Eₙ` to constants `c₁,…,cₙ` in Rule (8). -/
  inductive EvalArgs (M : ModEnv C V F Mod) :
      Decl C V F Mod → List (Expr C V F Mod) → List C → Prop where
    | nil {D : Decl C V F Mod} : EvalArgs M D [] []
    | cons {D : Decl C V F Mod} {e : Expr C V F Mod} {c : C}
        {es : List (Expr C V F Mod)} {cs : List C} :
        Eval M D e (.const c) →
        EvalArgs M D es cs →
        EvalArgs M D (e :: es) (c :: cs)
end

/-- Simultaneous induction principle for the mutually inductive `Bc`, `Eval`, and `EvalArgs`
relations of Definition 1. -/
theorem eval_mutual_ind {M : ModEnv C V F Mod}
    (P_bc : Decl C V F Mod → Decl C V F Mod → F → List C → Val C → Prop)
    (P_eval : Decl C V F Mod → Expr C V F Mod → Val C → Prop)
    (P_args : Decl C V F Mod → List (Expr C V F Mod) → List C → Prop)
    (h_groundDef : ∀ {D h cs E K}, Eval M D E K → P_eval D E K →
      P_bc (.funcDef h (Term.ofConsts cs) E) D h cs K)
    (h_conjLeft : ∀ {D₁ D₂ D h cs K}, Bc M D₁ D h cs K → P_bc D₁ D h cs K →
      P_bc (.conj D₁ D₂) D h cs K)
    (h_conjRight : ∀ {D₁ D₂ D h cs K}, Bc M D₂ D h cs K → P_bc D₂ D h cs K →
      P_bc (.conj D₁ D₂) D h cs K)
    (h_argPass : ∀ {D h ts cs σ E K}, MatchesParams ts cs σ →
      Bc M (.funcDef h (Term.ofConsts cs) (substExprMap σ E)) D h cs K →
      P_bc (.funcDef h (Term.ofConsts cs) (substExprMap σ E)) D h cs K →
      P_bc (.funcDef h ts E) D h cs K)
    (h_top : ∀ {D}, P_eval D .top .top)
    (h_const : ∀ {D c}, P_eval D (.const c) (.const c))
    (h_appConst : ∀ {D h cs K}, Bc M D D h cs K → P_bc D D h cs K →
      P_eval D (.app h (cs.map .const)) K)
    (h_appEval : ∀ {D h es cs K}, EvalArgs M D es cs → P_args D es cs →
      Eval M D (.app h (cs.map .const)) K → P_eval D (.app h (cs.map .const)) K →
      P_eval D (.app h es) K)
    (h_imp : ∀ {D D₁ E K}, Eval M (.conj D D₁) E K → P_eval (.conj D D₁) E K →
      P_eval D (.imp D₁ E) K)
    (h_modImport : ∀ {D D₃ : Decl C V F Mod} {ctx : DeclCtx C V F Mod} {m E K},
      M m = some D₃ →
      Eval M D (.imp (ctx.fill D₃) E) K → P_eval D (.imp (ctx.fill D₃) E) K →
      P_eval D (.imp (ctx.fill (.modImport m)) E) K)
    (h_modQuery : ∀ {D D_m : Decl C V F Mod} {ctx : DeclCtx C V F Mod}
      {f : F} {ts : List (Term C V)} {v m w E E' K}, M m = some D_m →
      Eval M D_m (.app f (ts.map Term.toExpr)) w →
      P_eval D_m (.app f (ts.map Term.toExpr)) w →
      substExprVal v w E = some E' →
      Eval M D (.imp (ctx.fill (.funcDef f ts w.toExpr)) E') K →
      P_eval D (.imp (ctx.fill (.funcDef f ts w.toExpr)) E') K →
      P_eval D (.imp (ctx.fill (.modQuery f ts v m)) E) K)
    (h_nil : ∀ {D}, P_args D [] [])
    (h_cons : ∀ {D e c es cs}, Eval M D e (.const c) → P_eval D e (.const c) →
      EvalArgs M D es cs → P_args D es cs → P_args D (e :: es) (c :: cs)) :
    (∀ {D₁ D h cs K}, Bc M D₁ D h cs K → P_bc D₁ D h cs K) ∧
    (∀ {D E K}, Eval M D E K → P_eval D E K) ∧
    (∀ {D es cs}, EvalArgs M D es cs → P_args D es cs) := by
  refine ⟨?_, ?_, ?_⟩
  · intro D₁ D h cs K hbc
    exact @Bc.rec _ _ _ _ _ M
      (fun D₁ D h cs K _ ↦ P_bc D₁ D h cs K)
      (fun D E K _ ↦ P_eval D E K)
      (fun D es cs _ ↦ P_args D es cs)
      (fun he ih ↦ h_groundDef he ih)
      (fun hb ih ↦ h_conjLeft hb ih)
      (fun hb ih ↦ h_conjRight hb ih)
      (fun hm hb ih ↦ h_argPass hm hb ih)
      h_top h_const
      (fun hb ih ↦ h_appConst hb ih)
      (fun ha hc iha ihc ↦ h_appEval ha iha hc ihc)
      (fun he ih ↦ h_imp he ih)
      (fun hm he ih ↦ h_modImport hm he ih)
      (fun hm hq hs he ihq ihe ↦ h_modQuery hm hq ihq hs he ihe)
      h_nil
      (fun he ha ihe iha ↦ h_cons he ihe ha iha)
      D₁ D h cs K hbc
  · intro D E K he
    exact @Eval.rec _ _ _ _ _ M
      (fun D₁ D h cs K _ ↦ P_bc D₁ D h cs K)
      (fun D E K _ ↦ P_eval D E K)
      (fun D es cs _ ↦ P_args D es cs)
      (fun he ih ↦ h_groundDef he ih)
      (fun hb ih ↦ h_conjLeft hb ih)
      (fun hb ih ↦ h_conjRight hb ih)
      (fun hm hb ih ↦ h_argPass hm hb ih)
      h_top h_const
      (fun hb ih ↦ h_appConst hb ih)
      (fun ha hc iha ihc ↦ h_appEval ha iha hc ihc)
      (fun he ih ↦ h_imp he ih)
      (fun hm he ih ↦ h_modImport hm he ih)
      (fun hm hq hs he ihq ihe ↦ h_modQuery hm hq ihq hs he ihe)
      h_nil
      (fun he ha ihe iha ↦ h_cons he ihe ha iha)
      D E K he
  · intro D es cs ha
    exact @EvalArgs.rec _ _ _ _ _ M
      (fun D₁ D h cs K _ ↦ P_bc D₁ D h cs K)
      (fun D E K _ ↦ P_eval D E K)
      (fun D es cs _ ↦ P_args D es cs)
      (fun he ih ↦ h_groundDef he ih)
      (fun hb ih ↦ h_conjLeft hb ih)
      (fun hb ih ↦ h_conjRight hb ih)
      (fun hm hb ih ↦ h_argPass hm hb ih)
      h_top h_const
      (fun hb ih ↦ h_appConst hb ih)
      (fun ha hc iha ihc ↦ h_appEval ha iha hc ihc)
      (fun he ih ↦ h_imp he ih)
      (fun hm he ih ↦ h_modImport hm he ih)
      (fun hm hq hs he ihq ihe ↦ h_modQuery hm hq ihq hs he ihe)
      h_nil
      (fun he ha ihe iha ↦ h_cons he ihe ha iha)
      D es cs ha

/-- `EvalArgs` coincides with pointwise evaluation via `List.Forall₂`. -/
theorem evalArgs_iff_forall₂ {M : ModEnv C V F Mod} {D : Decl C V F Mod}
    {es : List (Expr C V F Mod)} {cs : List C} :
    EvalArgs M D es cs ↔ List.Forall₂ (fun e c ↦ Eval M D e (.const c)) es cs := by
  constructor
  · intro h
    induction es generalizing cs with
    | nil =>
      cases h
      exact List.Forall₂.nil
    | cons e es ih =>
      cases h with
      | cons he htl => exact List.Forall₂.cons he (ih htl)
  · intro h
    induction h with
    | nil => exact EvalArgs.nil
    | cons he _ ih => exact EvalArgs.cons he ih

/-- Literal variable-parameter form of Rule (4) (`main.tex:562-565`) for distinct formal
parameters `x₁,…,xₙ`. -/
theorem Bc.argPass_vars {M : ModEnv C V F Mod} {D : Decl C V F Mod} {h : F}
    {xs : List V} {cs : List C} {E : Expr C V F Mod} {K : Val C}
    (hnodup : xs.Nodup) (hlen : xs.length = cs.length)
    (heval : Eval M D (substExprMap (SubstMap.ofLists xs cs) E) K) :
    Bc M (.funcDef h (xs.map Term.var) E) D h cs K :=
  Bc.argPass (matchesParams_ofLists_nodup hnodup hlen) (Bc.groundDef heval)

/-- Single-parameter specialization of Rule (4). -/
theorem Bc.argPass_single {M : ModEnv C V F Mod} {D : Decl C V F Mod} {h : F}
    {x : V} {c : C} {E : Expr C V F Mod} {K : Val C}
    (heval : Eval M D E[x := c] K) :
    Bc M (.funcDef h [.var x] E) D h [c] K := by
  rw [substExpr_eq_substExprMap] at heval
  exact Bc.argPass (matchesParams_single_var x c) (Bc.groundDef heval)

/-- Any evaluation value `w` evaluates to itself (combining Rules (5) and (6)). -/
theorem Eval.val {M : ModEnv C V F Mod} {D : Decl C V F Mod} (w : Val C) :
    Eval M D w.toExpr w := by
  cases w with
  | const c =>
    rw [Val.toExpr_const]
    exact Eval.const
  | top =>
    rw [Val.toExpr_top]
    exact Eval.top

/-- Rule (10) specialized to a standalone module import `/m → E` (as in Section 3 Example 1). -/
theorem Eval.modImport_single {M : ModEnv C V F Mod} {D D₃ : Decl C V F Mod} {m : Mod}
    {E : Expr C V F Mod} {K : Val C}
    (hm : M m = some D₃) (heval : Eval M D (.imp D₃ E) K) :
    Eval M D (.imp (.modImport m) E) K := by
  simpa only [DeclCtx.fill_hole] using
    Eval.modImport (ctx := .hole) hm (by simpa only [DeclCtx.fill_hole] using heval)

/-- Rule (10) in literal middle-context form `(D₁ ∧ /m) ∧ D₂ → E` (`main.tex:587-590`). -/
theorem Eval.modImport_mid {M : ModEnv C V F Mod} {D D₁ D₂ D₃ : Decl C V F Mod} {m : Mod}
    {E : Expr C V F Mod} {K : Val C}
    (hm : M m = some D₃) (heval : Eval M D (.imp (.conj (.conj D₁ D₃) D₂) E) K) :
    Eval M D (.imp (.conj (.conj D₁ (.modImport m)) D₂) E) K := by
  simpa only [DeclCtx.fill_mid] using
    Eval.modImport (ctx := DeclCtx.mid D₁ D₂) hm
      (by simpa only [DeclCtx.fill_mid] using heval)

/-- Rule (11) specialized to a standalone module query `(f(t₁,…,tₙ) = v)^{/m} → E`
(as in Section 3 Example 2). -/
theorem Eval.modQuery_single {M : ModEnv C V F Mod} {D D_m : Decl C V F Mod}
    {f : F} {ts : List (Term C V)} {v : V} {m : Mod} {w : Val C}
    {E E' : Expr C V F Mod} {K : Val C}
    (hm : M m = some D_m)
    (hq : Eval M D_m (.app f (ts.map Term.toExpr)) w)
    (hsubst : substExprVal v w E = some E')
    (heval : Eval M D (.imp (.funcDef f ts w.toExpr) E') K) :
    Eval M D (.imp (.modQuery f ts v m) E) K := by
  simpa only [DeclCtx.fill_hole] using
    Eval.modQuery (ctx := .hole) hm hq hsubst (by simpa only [DeclCtx.fill_hole] using heval)

/-- Rule (11) in literal middle-context form `(D₁ ∧ (f(t₁,…,tₙ) = v)^{/m}) ∧ D₂ → E`
(`main.tex:592-595`). -/
theorem Eval.modQuery_mid {M : ModEnv C V F Mod} {D D₁ D₂ D_m : Decl C V F Mod}
    {f : F} {ts : List (Term C V)} {v : V} {m : Mod} {w : Val C}
    {E E' : Expr C V F Mod} {K : Val C}
    (hm : M m = some D_m)
    (hq : Eval M D_m (.app f (ts.map Term.toExpr)) w)
    (hsubst : substExprVal v w E = some E')
    (heval : Eval M D (.imp (.conj (.conj D₁ (.funcDef f ts w.toExpr)) D₂) E') K) :
    Eval M D (.imp (.conj (.conj D₁ (.modQuery f ts v m)) D₂) E) K := by
  simpa only [DeclCtx.fill_mid] using
    Eval.modQuery (ctx := DeclCtx.mid D₁ D₂) hm hq hsubst
      (by simpa only [DeclCtx.fill_mid] using heval)

end OperationalSemantics

section Inversion

variable {C : Type u} {V : Type v} {F : Type w} {Mod : Type z} [DecidableEq V]

@[simp]
theorem eval_top_iff {M : ModEnv C V F Mod} {D : Decl C V F Mod} {K : Val C} :
    Eval M D .top K ↔ K = .top := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact Eval.top

@[simp]
theorem eval_const_iff {M : ModEnv C V F Mod} {D : Decl C V F Mod} {c : C} {K : Val C} :
    Eval M D (.const c) K ↔ K = .const c := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact Eval.const

@[simp]
theorem eval_val_iff {M : ModEnv C V F Mod} {D : Decl C V F Mod} {w K : Val C} :
    Eval M D w.toExpr K ↔ K = w := by
  cases w <;> simp

@[simp]
theorem not_eval_var {M : ModEnv C V F Mod} {D : Decl C V F Mod} {x : V} {K : Val C} :
    ¬ Eval M D (.var x) K := by
  intro h
  cases h

@[simp]
theorem not_bc_modImport {M : ModEnv C V F Mod} {m : Mod} {D : Decl C V F Mod}
    {h : F} {cs : List C} {K : Val C} :
    ¬ Bc M (.modImport m) D h cs K := by
  intro hbc
  cases hbc

@[simp]
theorem not_bc_modQuery {M : ModEnv C V F Mod} {f : F} {args : List (Term C V)} {v : V} {m : Mod}
    {D : Decl C V F Mod} {h : F} {cs : List C} {K : Val C} :
    ¬ Bc M (.modQuery f args v m) D h cs K := by
  intro hbc
  cases hbc

private theorem evalArgs_consts_eq {M : ModEnv C V F Mod} {D : Decl C V F Mod}
    {cs cs' : List C} (hargs : EvalArgs M D (cs.map .const) cs') : cs = cs' := by
  induction cs generalizing cs' with
  | nil =>
    cases hargs
    rfl
  | cons c cs ih =>
    cases cs' with
    | nil => cases hargs
    | cons c' cs' =>
      cases hargs with
      | cons hhd htl =>
        simp only [eval_const_iff, Val.const.injEq] at hhd
        exact congrArg₂ List.cons hhd.symm (ih htl)

private theorem eval_app_const_to_bc {M : ModEnv C V F Mod} {D : Decl C V F Mod}
    {E : Expr C V F Mod} {K : Val C} (heval : Eval M D E K) :
    ∀ {h : F} {cs : List C}, E = .app h (cs.map .const) → Bc M D D h cs K := by
  have hmut := eval_mutual_ind (M := M)
    (fun _ _ _ _ _ ↦ True)
    (fun D E K ↦ ∀ {h : F} {cs : List C}, E = .app h (cs.map .const) → Bc M D D h cs K)
    (fun _ _ _ ↦ True)
    (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) (fun _ _ _ ↦ trivial)
    (by intro _ _ _ h; cases h)
    (by intro _ _ _ _ h; cases h)
    (by
      intro D' h' cs' K' hbc _ h cs heq
      injection heq with hh hcs
      subst hh
      have hcs' : cs' = cs := map_exprConst_injective hcs
      subst hcs'
      exact hbc)
    (by
      intro D' h' es' cs' K' hargs _ _ ih_call h cs heq
      injection heq with hh hes
      subst hh
      subst hes
      have hcs_eq : cs = cs' := evalArgs_consts_eq hargs
      subst hcs_eq
      exact ih_call rfl)
    (by intro _ _ _ _ _ _ _ _ h; cases h)
    (by intro _ _ _ _ _ _ _ _ _ _ _ h; cases h)
    (by intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h; cases h)
    trivial
    (fun _ _ _ _ ↦ trivial)
  intro h cs heq
  exact hmut.2.1 heval heq

/-- Evaluating a function call on constant arguments is equivalent to backchaining on `D`. -/
theorem eval_app_const_iff_bc {M : ModEnv C V F Mod} {D : Decl C V F Mod}
    {h : F} {cs : List C} {K : Val C} :
    Eval M D (.app h (cs.map .const)) K ↔ Bc M D D h cs K :=
  ⟨fun he ↦ eval_app_const_to_bc he rfl, Eval.appConst⟩

/-- Every list of constants evaluates pointwise to itself. -/
theorem evalArgs_consts {M : ModEnv C V F Mod} {D : Decl C V F Mod} (cs : List C) :
    EvalArgs M D (cs.map .const) cs := by
  induction cs with
  | nil => exact EvalArgs.nil
  | cons c cs ih => exact EvalArgs.cons Eval.const ih

/-- Complete inversion of eager function application `eval(D, h(E₁,…,Eₙ), K)`. -/
theorem eval_app_iff {M : ModEnv C V F Mod} {D : Decl C V F Mod}
    {h : F} {es : List (Expr C V F Mod)} {K : Val C} :
    Eval M D (.app h es) K ↔
      ∃ cs : List C, EvalArgs M D es cs ∧ Bc M D D h cs K := by
  constructor
  · intro he
    cases he with
    | @appConst _ _ cs _ hbc =>
      exact ⟨cs, evalArgs_consts cs, hbc⟩
    | @appEval _ _ _ cs _ hargs hcall =>
      exact ⟨cs, hargs, eval_app_const_iff_bc.mp hcall⟩
  · rintro ⟨cs, hargs, hbc⟩
    exact Eval.appEval hargs (Eval.appConst hbc)

private theorem bc_to_mem_defs {M : ModEnv C V F Mod} {D₁ D : Decl C V F Mod}
    {h : F} {cs : List C} {K : Val C} (hbc : Bc M D₁ D h cs K) :
    ∃ ts E σ, (h, ts, E) ∈ D₁.defs ∧ MatchesParams ts cs σ ∧ Eval M D (substExprMap σ E) K := by
  have hmut := eval_mutual_ind (M := M)
    (fun D₁ D h cs K ↦ ∃ ts E σ,
      (h, ts, E) ∈ D₁.defs ∧ MatchesParams ts cs σ ∧ Eval M D (substExprMap σ E) K)
    (fun _ _ _ ↦ True)
    (fun _ _ _ ↦ True)
    (by
      intro D' h' cs' E' K' heval _
      exact ⟨Term.ofConsts cs', E', SubstMap.empty,
        by simp, matchesParams_ofConsts_self cs', by simpa using heval⟩)
    (by
      intro Da Db D' h' cs' K' _ ih
      obtain ⟨ts, E, σ, hmem, hm, he⟩ := ih
      exact ⟨ts, E, σ, by rw [Decl.defs_conj]; exact List.mem_append_left _ hmem, hm, he⟩)
    (by
      intro Da Db D' h' cs' K' _ ih
      obtain ⟨ts, E, σ, hmem, hm, he⟩ := ih
      exact ⟨ts, E, σ, by rw [Decl.defs_conj]; exact List.mem_append_right _ hmem, hm, he⟩)
    (by
      intro D' h' ts cs' σ E' K' hmatch _ ih
      obtain ⟨ts', E'', σ', hmem, hmatch', he'⟩ := ih
      simp only [Decl.defs_funcDef, List.mem_singleton, Prod.mk.injEq] at hmem
      obtain ⟨_, rfl, rfl⟩ := hmem
      obtain ⟨_, hσ'⟩ := matchesParams_ofConsts_iff.mp hmatch'
      subst hσ'
      simp only [substExprMap_empty] at he'
      exact ⟨ts, E', σ, by simp, hmatch, he'⟩)
    trivial trivial (fun _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial)
    (fun _ _ ↦ trivial) (fun _ _ _ ↦ trivial) (fun _ _ _ _ _ _ ↦ trivial)
    trivial (fun _ _ _ _ ↦ trivial)
  exact hmut.1 hbc

private theorem bc_of_mem_defs {M : ModEnv C V F Mod} {D : Decl C V F Mod}
    {h : F} {ts : List (Term C V)} {E : Expr C V F Mod} {cs : List C}
    {σ : SubstMap C V} {K : Val C} :
    ∀ {D₁ : Decl C V F Mod},
      (h, ts, E) ∈ D₁.defs → MatchesParams ts cs σ → Eval M D (substExprMap σ E) K →
      Bc M D₁ D h cs K
  | .modImport _, hmem, _, _ => by simp at hmem
  | .modQuery _ _ _ _, hmem, _, _ => by simp at hmem
  | .funcDef f params body, hmem, hmatch, heval => by
    simp only [Decl.defs_funcDef, List.mem_singleton, Prod.mk.injEq] at hmem
    obtain ⟨rfl, rfl, rfl⟩ := hmem
    exact Bc.argPass hmatch (Bc.groundDef heval)
  | .conj d₁ d₂, hmem, hmatch, heval => by
    simp only [Decl.defs_conj, List.mem_append] at hmem
    rcases hmem with hmem₁ | hmem₂
    · exact Bc.conjLeft (bc_of_mem_defs hmem₁ hmatch heval)
    · exact Bc.conjRight (bc_of_mem_defs hmem₂ hmatch heval)

/-- Complete characterization of backchaining `bc(D₁, D, h(c₁,…,cₙ), K)` in terms of matching
function definitions in `D₁.defs`. -/
theorem bc_iff {M : ModEnv C V F Mod} {D₁ D : Decl C V F Mod}
    {h : F} {cs : List C} {K : Val C} :
    Bc M D₁ D h cs K ↔
      ∃ ts E σ, (h, ts, E) ∈ D₁.defs ∧ MatchesParams ts cs σ ∧ Eval M D (substExprMap σ E) K :=
  ⟨bc_to_mem_defs, fun ⟨_, _, _, hmem, hm, he⟩ ↦ bc_of_mem_defs hmem hm he⟩

/-- Every derivable call `f(t₁,…,tₙ)` on terms has exclusively constant arguments `tᵢ = cᵢ`,
since free variables cannot evaluate (`not_eval_var`). Consequently, the freshness side-condition
of Section 1 (`main.tex`, line 378) holds automatically for every derivable module query. -/
theorem eval_app_terms_all_const {M : ModEnv C V F Mod} {D : Decl C V F Mod}
    {f : F} {ts : List (Term C V)} {K : Val C}
    (heval : Eval M D (.app f (ts.map Term.toExpr)) K) :
    ∃ cs : List C, ts = Term.ofConsts cs := by
  obtain ⟨cs, hargs, hbc⟩ := eval_app_iff.mp heval
  clear heval hbc
  refine ⟨cs, ?_⟩
  induction ts generalizing cs with
  | nil =>
    cases hargs
    rw [Term.ofConsts_nil]
  | cons t ts ih =>
    cases cs with
    | nil => cases hargs
    | cons c cs =>
      cases hargs with
      | cons hhd htl =>
        cases t with
        | const c' =>
          simp only [Term.toExpr_const, eval_const_iff, Val.const.injEq] at hhd
          subst hhd
          rw [Term.ofConsts_cons, ih cs htl]
        | var x =>
          rw [Term.toExpr_var] at hhd
          exact False.elim (not_eval_var hhd)

/-- Any derivable query `f(t₁,…,tₙ)` contains no variables in `t₁,…,tₙ`, so any result variable `v`
is automatically absent from `t₁,…,tₙ` (`main.tex`, Section 1, line 378). -/
theorem eval_app_terms_vars_eq_nil {M : ModEnv C V F Mod} {D : Decl C V F Mod}
    {f : F} {ts : List (Term C V)} {K : Val C}
    (heval : Eval M D (.app f (ts.map Term.toExpr)) K) :
    Term.vars ts = [] := by
  obtain ⟨cs, rfl⟩ := eval_app_terms_all_const heval
  exact Term.vars_ofConsts cs

/-- For pure declarations `D₁`, Rule (9) is the only applicable rule on `D₁ → E`. -/
theorem eval_imp_pure_iff {M : ModEnv C V F Mod} {D D₁ : Decl C V F Mod}
    {E : Expr C V F Mod} {K : Val C} (hpure : D₁.IsPure) :
    Eval M D (.imp D₁ E) K ↔ Eval M (.conj D D₁) E K := by
  constructor
  · intro h
    cases h with
    | imp he => exact he
    | modImport _ _ => exact False.elim (not_isPure_fill_modImport hpure)
    | modQuery _ _ _ _ => exact False.elim (not_isPure_fill_modQuery hpure)
  · exact Eval.imp

end Inversion

section MonotonicityAndAlgebra

variable {C : Type u} {V : Type v} {F : Type w} {Mod : Type z} [DecidableEq V]

private theorem bc_eval_mono_all {M : ModEnv C V F Mod} :
    (∀ {D₁ D h cs K}, Bc M D₁ D h cs K →
      ∀ {D₁' D'}, SubDefs D₁ D₁' → SubDefs D D' → Bc M D₁' D' h cs K) ∧
    (∀ {D E K}, Eval M D E K →
      ∀ {D'}, SubDefs D D' → Eval M D' E K) ∧
    (∀ {D es cs}, EvalArgs M D es cs →
      ∀ {D'}, SubDefs D D' → EvalArgs M D' es cs) := by
  exact eval_mutual_ind (M := M)
    (fun D₁ D h cs K ↦ ∀ {D₁' D'}, SubDefs D₁ D₁' → SubDefs D D' → Bc M D₁' D' h cs K)
    (fun D E K ↦ ∀ {D'}, SubDefs D D' → Eval M D' E K)
    (fun D es cs ↦ ∀ {D'}, SubDefs D D' → EvalArgs M D' es cs)
    (by
      intro D h cs E K _ ih D₁' D' hsub₁ hsub
      exact bc_iff.mpr ⟨Term.ofConsts cs, E, SubstMap.empty,
        hsub₁ _ (by simp), matchesParams_ofConsts_self cs, by simpa using ih hsub⟩)
    (by
      intro Da Db D h cs K _ ih D₁' D' hsub₁ hsub
      exact ih (SubDefs.trans (SubDefs.conj_left Da Db) hsub₁) hsub)
    (by
      intro Da Db D h cs K _ ih D₁' D' hsub₁ hsub
      exact ih (SubDefs.trans (SubDefs.conj_right Da Db) hsub₁) hsub)
    (by
      intro D h ts cs σ E K hmatch _ ih D₁' D' hsub₁ hsub
      have hbc' := ih (SubDefs.refl _) hsub
      obtain ⟨ts', E', σ', hmem, hmatch', he'⟩ := bc_iff.mp hbc'
      simp only [Decl.defs_funcDef, List.mem_singleton, Prod.mk.injEq] at hmem
      obtain ⟨_, rfl, rfl⟩ := hmem
      obtain ⟨_, hσ'⟩ := matchesParams_ofConsts_iff.mp hmatch'
      subst hσ'
      simp only [substExprMap_empty] at he'
      exact bc_iff.mpr ⟨ts, E, σ, hsub₁ _ (by simp), hmatch, he'⟩)
    (by intro _ _ _; exact Eval.top)
    (by intro _ _ _ _; exact Eval.const)
    (by
      intro D h cs K _ ih D' hsub
      exact Eval.appConst (ih hsub hsub))
    (by
      intro D h es cs K _ iha _ ihc D' hsub
      exact Eval.appEval (iha hsub) (ihc hsub))
    (by
      intro D D₁ E K _ ih D' hsub
      exact Eval.imp (ih (SubDefs.conj_mono hsub (SubDefs.refl D₁))))
    (by
      intro D D₃ ctx m E K hm _ ih D' hsub
      exact Eval.modImport hm (ih hsub))
    (by
      intro D D_m ctx f ts v m w E E' K hm hq _ hsubst _ ihe D' hsub
      exact Eval.modQuery hm hq hsubst (ihe hsub))
    (by intro _ _ _; exact EvalArgs.nil)
    (by
      intro D e c es cs _ ihe _ iha D' hsub
      exact EvalArgs.cons (ihe hsub) (iha hsub))

/-- Backchaining is monotone under program declaration inclusion `SubDefs`. -/
theorem bc_mono {M : ModEnv C V F Mod} {D₁ D D₁' D' : Decl C V F Mod}
    {h : F} {cs : List C} {K : Val C}
    (hbc : Bc M D₁ D h cs K) (hsub₁ : SubDefs D₁ D₁') (hsub : SubDefs D D') :
    Bc M D₁' D' h cs K :=
  bc_eval_mono_all.1 hbc hsub₁ hsub

/-- Evaluation is monotone under program declaration inclusion `SubDefs`. -/
theorem eval_mono {M : ModEnv C V F Mod} {D D' : Decl C V F Mod}
    {E : Expr C V F Mod} {K : Val C}
    (heval : Eval M D E K) (hsub : SubDefs D D') :
    Eval M D' E K :=
  bc_eval_mono_all.2.1 heval hsub

/-- Argument-list evaluation is monotone under program declaration inclusion `SubDefs`. -/
theorem evalArgs_mono {M : ModEnv C V F Mod} {D D' : Decl C V F Mod}
    {es : List (Expr C V F Mod)} {cs : List C}
    (hargs : EvalArgs M D es cs) (hsub : SubDefs D D') :
    EvalArgs M D' es cs :=
  bc_eval_mono_all.2.2 hargs hsub

private theorem bc_eval_env_mono_all {M M' : ModEnv C V F Mod} (hsub : SubModEnv M M') :
    (∀ {D₁ D h cs K}, Bc M D₁ D h cs K → Bc M' D₁ D h cs K) ∧
    (∀ {D E K}, Eval M D E K → Eval M' D E K) ∧
    (∀ {D es cs}, EvalArgs M D es cs → EvalArgs M' D es cs) := by
  exact eval_mutual_ind (M := M)
    (fun D₁ D h cs K ↦ Bc M' D₁ D h cs K)
    (fun D E K ↦ Eval M' D E K)
    (fun D es cs ↦ EvalArgs M' D es cs)
    (fun _ ih ↦ Bc.groundDef ih)
    (fun _ ih ↦ Bc.conjLeft ih)
    (fun _ ih ↦ Bc.conjRight ih)
    (fun hm _ ih ↦ Bc.argPass hm ih)
    Eval.top
    Eval.const
    (fun _ ih ↦ Eval.appConst ih)
    (fun _ iha _ ihc ↦ Eval.appEval iha ihc)
    (fun _ ih ↦ Eval.imp ih)
    (fun hm _ ih ↦ Eval.modImport (hsub _ _ hm) ih)
    (fun hm _ ihq hs _ ihe ↦ Eval.modQuery (hsub _ _ hm) ihq hs ihe)
    EvalArgs.nil
    (fun _ ihe _ iha ↦ EvalArgs.cons ihe iha)

/-- Backchaining is monotone under module-environment extension `SubModEnv`. -/
theorem bc_env_mono {M M' : ModEnv C V F Mod} {D₁ D : Decl C V F Mod}
    {h : F} {cs : List C} {K : Val C}
    (hbc : Bc M D₁ D h cs K) (hsub : SubModEnv M M') :
    Bc M' D₁ D h cs K :=
  (bc_eval_env_mono_all hsub).1 hbc

/-- Evaluation is monotone under module-environment extension `SubModEnv`. -/
theorem eval_env_mono {M M' : ModEnv C V F Mod} {D : Decl C V F Mod}
    {E : Expr C V F Mod} {K : Val C}
    (heval : Eval M D E K) (hsub : SubModEnv M M') :
    Eval M' D E K :=
  (bc_eval_env_mono_all hsub).2.1 heval

/-- Program conjunction is commutative under evaluation. -/
theorem eval_conj_comm {M : ModEnv C V F Mod} {D₁ D₂ : Decl C V F Mod}
    {E : Expr C V F Mod} {K : Val C} :
    Eval M (.conj D₁ D₂) E K ↔ Eval M (.conj D₂ D₁) E K := by
  have hsub : ∀ A B : Decl C V F Mod, SubDefs (.conj A B) (.conj B A) := by
    intro A B d hd
    simp only [Decl.defs_conj, List.mem_append] at hd ⊢
    exact hd.symm
  exact ⟨fun h ↦ eval_mono h (hsub D₁ D₂), fun h ↦ eval_mono h (hsub D₂ D₁)⟩

/-- Program conjunction is associative under evaluation. -/
theorem eval_conj_assoc {M : ModEnv C V F Mod} {D₁ D₂ D₃ : Decl C V F Mod}
    {E : Expr C V F Mod} {K : Val C} :
    Eval M (.conj (.conj D₁ D₂) D₃) E K ↔ Eval M (.conj D₁ (.conj D₂ D₃)) E K := by
  constructor
  · intro h
    refine eval_mono h ?_
    intro d hd
    simp only [Decl.defs_conj, List.mem_append] at hd ⊢
    tauto
  · intro h
    refine eval_mono h ?_
    intro d hd
    simp only [Decl.defs_conj, List.mem_append] at hd ⊢
    tauto

/-- Program conjunction is idempotent under evaluation. -/
theorem eval_conj_idem {M : ModEnv C V F Mod} {D : Decl C V F Mod}
    {E : Expr C V F Mod} {K : Val C} :
    Eval M (.conj D D) E K ↔ Eval M D E K := by
  constructor
  · intro h
    refine eval_mono h ?_
    intro d hd
    simp only [Decl.defs_conj, List.mem_append] at hd
    exact hd.elim id id
  · intro h
    exact eval_mono h (SubDefs.conj_left D D)

/-- Currying equivalence for declaration implications when `D₁` is pure:
`eval(D, (D₁ ∧ D₂) → E, K) ↔ eval(D, D₁ → (D₂ → E), K)`. -/
theorem eval_imp_curry_of_left_pure {M : ModEnv C V F Mod} {D D₁ D₂ : Decl C V F Mod}
    {E : Expr C V F Mod} {K : Val C} (hpure₁ : D₁.IsPure) :
    Eval M D (.imp (.conj D₁ D₂) E) K ↔ Eval M D (.imp D₁ (.imp D₂ E)) K := by
  constructor
  · intro heval
    have hmut := eval_mutual_ind (M := M)
      (fun _ _ _ _ _ ↦ True)
      (fun D' E_all K' ↦ ∀ {D₂' : Decl C V F Mod} {E₀ : Expr C V F Mod},
        E_all = .imp (.conj D₁ D₂') E₀ → Eval M D' (.imp D₁ (.imp D₂' E₀)) K')
      (fun _ _ _ ↦ True)
      (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) (fun _ _ _ ↦ trivial)
      (by intro _ _ _ h; cases h)
      (by intro _ _ _ _ h; cases h)
      (by intro _ _ _ _ _ _ _ _ h; cases h)
      (by intro _ _ _ _ _ _ _ _ _ _ _ h; cases h)
      (by
        intro D' D_l E' K' he' _ D₂' E₀ heq
        injection heq with hdecl hE
        subst hdecl
        subst hE
        exact Eval.imp (Eval.imp (eval_conj_assoc.mpr he')))
      (by
        intro D' D₃ ctx m E' K' hm _ ih D₂' E₀ heq
        injection heq with hdecl hE
        subst hE
        cases ctx with
        | hole =>
          rw [DeclCtx.fill_hole] at hdecl
          cases hdecl
        | conjLeft ctx₁ right =>
          rw [DeclCtx.fill_conjLeft] at hdecl
          injection hdecl with hleft _
          exact False.elim (not_isPure_fill_modImport (hleft ▸ hpure₁))
        | conjRight left ctx₂ =>
          rw [DeclCtx.fill_conjRight] at hdecl
          injection hdecl with hleft hright
          subst hleft
          subst hright
          have hrec := ih (by rw [DeclCtx.fill_conjRight])
          have hinner := (eval_imp_pure_iff hpure₁).mp hrec
          exact Eval.imp (Eval.modImport hm hinner))
      (by
        intro D' D_m ctx f ts v m w E' E'' K' hm hq _ hsubst _ ih_cont D₂' E₀ heq
        injection heq with hdecl hE
        subst hE
        cases ctx with
        | hole =>
          rw [DeclCtx.fill_hole] at hdecl
          cases hdecl
        | conjLeft ctx₁ right =>
          rw [DeclCtx.fill_conjLeft] at hdecl
          injection hdecl with hleft _
          exact False.elim (not_isPure_fill_modQuery (hleft ▸ hpure₁))
        | conjRight left ctx₂ =>
          rw [DeclCtx.fill_conjRight] at hdecl
          injection hdecl with hleft hright
          subst hleft
          subst hright
          have hrec := ih_cont (by rw [DeclCtx.fill_conjRight])
          have hinner := (eval_imp_pure_iff hpure₁).mp hrec
          exact Eval.imp (Eval.modQuery hm hq hsubst hinner))
      trivial
      (fun _ _ _ _ ↦ trivial)
    exact hmut.2.1 heval rfl
  · intro heval
    have hinner : Eval M (.conj D D₁) (.imp D₂ E) K := (eval_imp_pure_iff hpure₁).mp heval
    have hmut := eval_mutual_ind (M := M)
      (fun _ _ _ _ _ ↦ True)
      (fun D_all E_all K' ↦ ∀ {D_base D₂' : Decl C V F Mod} {E₀ : Expr C V F Mod},
        D_all = .conj D_base D₁ → E_all = .imp D₂' E₀ →
        Eval M D_base (.imp (.conj D₁ D₂') E₀) K')
      (fun _ _ _ ↦ True)
      (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) (fun _ _ _ ↦ trivial)
      (by intro _ _ _ _ _ h; cases h)
      (by intro _ _ _ _ _ _ h; cases h)
      (by intro _ _ _ _ _ _ _ _ _ _ h; cases h)
      (by intro _ _ _ _ _ _ _ _ _ _ _ _ _ h; cases h)
      (by
        intro D' D_l E' K' he' _ D_base D₂' E₀ hD hE
        subst hD
        injection hE with hdecl hE'
        subst hdecl
        subst hE'
        exact Eval.imp (eval_conj_assoc.mp he'))
      (by
        intro D' D₃ ctx m E' K' hm _ ih D_base D₂' E₀ hD hE
        cases hE
        have hrec := ih hD rfl
        simpa only [DeclCtx.fill_conjRight] using
          Eval.modImport (ctx := .conjRight D₁ ctx) hm
            (by simpa only [DeclCtx.fill_conjRight] using hrec))
      (by
        intro D' D_m ctx f ts v m w E' E'' K' hm hq _ hsubst _ ih_cont D_base D₂' E₀ hD hE
        cases hE
        have hrec := ih_cont hD rfl
        simpa only [DeclCtx.fill_conjRight] using
          Eval.modQuery (ctx := .conjRight D₁ ctx) hm hq hsubst
            (by simpa only [DeclCtx.fill_conjRight] using hrec))
      trivial
      (fun _ _ _ _ ↦ trivial)
    exact hmut.2.1 hinner rfl rfl

end MonotonicityAndAlgebra

section TwoPhasePreprocessing

variable {C : Type u} {V : Type v} {F : Type w} {Mod : Type z} [DecidableEq V]

/-- Preprocessing step resolving MI and MQ declarations on the left-hand side of a DI expression
before adding them to the ambient program (`main.tex`, Section 2 lines 420–422 & Section 4
lines 503–507). -/
inductive PreprocessDecl (M : ModEnv C V F Mod) :
    Decl C V F Mod → Expr C V F Mod → Decl C V F Mod → Expr C V F Mod → Prop where
  /-- A pure declaration requires no further preprocessing. -/
  | pure {D₁ : Decl C V F Mod} {E : Expr C V F Mod} :
      D₁.IsPure →
      PreprocessDecl M D₁ E D₁ E
  /-- Expand an MI declaration `/m` inside context `ctx` and continue preprocessing. -/
  | modImport {ctx : DeclCtx C V F Mod} {m : Mod} {D₃ D_out : Decl C V F Mod}
      {E E_out : Expr C V F Mod} :
      M m = some D₃ →
      PreprocessDecl M (ctx.fill D₃) E D_out E_out →
      PreprocessDecl M (ctx.fill (.modImport m)) E D_out E_out
  /-- Resolve an MQ declaration `(f(t₁,…,tₙ) = v)^{/m}` inside context `ctx` and continue
  preprocessing. -/
  | modQuery {ctx : DeclCtx C V F Mod} {f : F} {ts : List (Term C V)} {v : V} {m : Mod}
      {D_m D_out : Decl C V F Mod} {w : Val C} {E E' E_out : Expr C V F Mod} :
      M m = some D_m →
      Eval M D_m (.app f (ts.map Term.toExpr)) w →
      substExprVal v w E = some E' →
      PreprocessDecl M (ctx.fill (.funcDef f ts w.toExpr)) E' D_out E_out →
      PreprocessDecl M (ctx.fill (.modQuery f ts v m)) E D_out E_out

/-- Any declaration produced by `PreprocessDecl` is pure. -/
theorem PreprocessDecl.isPure_out {M : ModEnv C V F Mod}
    {D₁ D_out : Decl C V F Mod} {E E_out : Expr C V F Mod}
    (h : PreprocessDecl M D₁ E D_out E_out) : D_out.IsPure := by
  induction h with
  | pure hp => exact hp
  | modImport _ _ ih => exact ih
  | modQuery _ _ _ _ ih => exact ih

/-- Soundness of preprocessing with respect to Definition 1's `Eval` relation. -/
theorem PreprocessDecl.eval_sound {M : ModEnv C V F Mod} {D D₁ D_out : Decl C V F Mod}
    {E E_out : Expr C V F Mod} {K : Val C}
    (hpre : PreprocessDecl M D₁ E D_out E_out)
    (heval : Eval M (.conj D D_out) E_out K) :
    Eval M D (.imp D₁ E) K := by
  induction hpre with
  | pure _ => exact Eval.imp heval
  | modImport hm _ ih => exact Eval.modImport hm (ih heval)
  | modQuery hm hq hsubst _ ih => exact Eval.modQuery hm hq hsubst (ih heval)

mutual
  /-- Two-phase evaluation requiring every DI implication `D₁ → E` to preprocess all MI/MQ
  declarations in `D₁` before extending the program (`main.tex`, Section 4, lines 503–507). -/
  inductive EvalTwoPhase (M : ModEnv C V F Mod) :
      Decl C V F Mod → Expr C V F Mod → Val C → Prop where
    | top {D : Decl C V F Mod} : EvalTwoPhase M D .top .top
    | const {D : Decl C V F Mod} {c : C} : EvalTwoPhase M D (.const c) (.const c)
    | appConst {D : Decl C V F Mod} {h : F} {cs : List C} {K : Val C} :
        BcTwoPhase M D D h cs K →
        EvalTwoPhase M D (.app h (cs.map .const)) K
    | appEval {D : Decl C V F Mod} {h : F} {es : List (Expr C V F Mod)}
        {cs : List C} {K : Val C} :
        EvalArgsTwoPhase M D es cs →
        EvalTwoPhase M D (.app h (cs.map .const)) K →
        EvalTwoPhase M D (.app h es) K
    | imp {D D₁ D₁' : Decl C V F Mod} {E E' : Expr C V F Mod} {K : Val C} :
        PreprocessDecl M D₁ E D₁' E' →
        EvalTwoPhase M (.conj D D₁') E' K →
        EvalTwoPhase M D (.imp D₁ E) K

  /-- Two-phase backchaining companion to `EvalTwoPhase`. -/
  inductive BcTwoPhase (M : ModEnv C V F Mod) :
      Decl C V F Mod → Decl C V F Mod → F → List C → Val C → Prop where
    | groundDef {D : Decl C V F Mod} {h : F} {cs : List C} {E : Expr C V F Mod} {K : Val C} :
        EvalTwoPhase M D E K →
        BcTwoPhase M (.funcDef h (Term.ofConsts cs) E) D h cs K
    | conjLeft {D₁ D₂ D : Decl C V F Mod} {h : F} {cs : List C} {K : Val C} :
        BcTwoPhase M D₁ D h cs K →
        BcTwoPhase M (.conj D₁ D₂) D h cs K
    | conjRight {D₁ D₂ D : Decl C V F Mod} {h : F} {cs : List C} {K : Val C} :
        BcTwoPhase M D₂ D h cs K →
        BcTwoPhase M (.conj D₁ D₂) D h cs K
    | argPass {D : Decl C V F Mod} {h : F} {ts : List (Term C V)} {cs : List C}
        {σ : SubstMap C V} {E : Expr C V F Mod} {K : Val C} :
        MatchesParams ts cs σ →
        BcTwoPhase M (.funcDef h (Term.ofConsts cs) (substExprMap σ E)) D h cs K →
        BcTwoPhase M (.funcDef h ts E) D h cs K

  /-- Two-phase argument-list evaluation companion to `EvalTwoPhase`. -/
  inductive EvalArgsTwoPhase (M : ModEnv C V F Mod) :
      Decl C V F Mod → List (Expr C V F Mod) → List C → Prop where
    | nil {D : Decl C V F Mod} : EvalArgsTwoPhase M D [] []
    | cons {D : Decl C V F Mod} {e : Expr C V F Mod} {c : C}
        {es : List (Expr C V F Mod)} {cs : List C} :
        EvalTwoPhase M D e (.const c) →
        EvalArgsTwoPhase M D es cs →
        EvalArgsTwoPhase M D (e :: es) (c :: cs)
end

/-- Every derivation in the two-phase preprocessed semantics is a valid derivation in
Definition 1 (`Eval`). -/
theorem evalTwoPhase_sound {M : ModEnv C V F Mod} {D : Decl C V F Mod}
    {E : Expr C V F Mod} {K : Val C} (h : EvalTwoPhase M D E K) :
    Eval M D E K := by
  exact @EvalTwoPhase.rec _ _ _ _ _ M
    (fun D E K _ ↦ Eval M D E K)
    (fun D₁ D h cs K _ ↦ Bc M D₁ D h cs K)
    (fun D es cs _ ↦ EvalArgs M D es cs)
    Eval.top
    Eval.const
    (fun _ ih ↦ Eval.appConst ih)
    (fun _ _ iha ihc ↦ Eval.appEval iha ihc)
    (fun hpre _ ih ↦ hpre.eval_sound ih)
    (fun _ ih ↦ Bc.groundDef ih)
    (fun _ ih ↦ Bc.conjLeft ih)
    (fun _ ih ↦ Bc.conjRight ih)
    (fun hm _ ih ↦ Bc.argPass hm ih)
    EvalArgs.nil
    (fun _ _ ihe iha ↦ EvalArgs.cons ihe iha)
    D E K h

end TwoPhasePreprocessing

section FailureAndDeterminism

variable {C : Type u} {V : Type v} {F : Type w} {Mod : Type z} [DecidableEq V]

/-- Failure semantics (`main.tex`, Section 4, line 602): calling an undefined function has no
derivation in `Eval`. -/
theorem not_eval_app_of_not_defined {M : ModEnv C V F Mod} {D : Decl C V F Mod}
    {h : F} {es : List (Expr C V F Mod)} {K : Val C} (hundef : h ∉ D.definedFuns) :
    ¬ Eval M D (.app h es) K := by
  intro heval
  obtain ⟨cs, _, hbc⟩ := eval_app_iff.mp heval
  obtain ⟨ts, E, _, hmem, _, _⟩ := bc_iff.mp hbc
  exact hundef (Decl.mem_definedFuns_iff.mpr ⟨ts, E, hmem⟩)

/-- Failure semantics (`main.tex`, Section 4, line 602): querying an undefined module `/m`
for its result variable `v` has no derivation. -/
theorem not_eval_modQuery_var_of_none {M : ModEnv C V F Mod} {D : Decl C V F Mod}
    {f : F} {ts : List (Term C V)} {v : V} {m : Mod} {K : Val C}
    (hnone : M m = none) :
    ¬ Eval M D (.imp (.modQuery f ts v m) (.var v)) K := by
  intro heval
  generalize hE : Expr.imp (.modQuery f ts v m) (.var v) = E_all at heval
  cases heval with
  | top => cases hE
  | const => cases hE
  | appConst _ => cases hE
  | appEval _ _ => cases hE
  | imp he =>
    cases hE
    exact not_eval_var he
  | @modImport _ _ ctx m' _ _ _ _ =>
    injection hE with heq _
    cases ctx with
    | hole =>
      rw [DeclCtx.fill_hole] at heq
      cases heq
    | conjLeft _ _ =>
      rw [DeclCtx.fill_conjLeft] at heq
      cases heq
    | conjRight _ _ =>
      rw [DeclCtx.fill_conjRight] at heq
      cases heq
  | @modQuery _ D_m ctx f' ts' v' m' _ _ _ _ hm _ _ _ =>
    injection hE with heq _
    cases ctx with
    | hole =>
      rw [DeclCtx.fill_hole] at heq
      cases heq
      rw [hnone] at hm
      cases hm
    | conjLeft _ _ =>
      rw [DeclCtx.fill_conjLeft] at heq
      cases heq
    | conjRight _ _ =>
      rw [DeclCtx.fill_conjRight] at heq
      cases heq

/-- Substitution of constants preserves `Expr.IsCore`. -/
theorem Expr.IsCore.substMap {σ : SubstMap C V} {e : Expr C V F Mod} (h : e.IsCore) :
    (substExprMap σ e).IsCore := by
  induction h with
  | const c =>
    rw [substExprMap_const]
    exact Expr.IsCore.const c
  | var x =>
    rw [substExprMap_var]
    cases σ x with
    | none => exact Expr.IsCore.var x
    | some c => exact Expr.IsCore.const c
  | app f _ ih =>
    rw [substExprMap_app]
    refine Expr.IsCore.app f ?_
    intro e' he'
    simp only [List.mem_map] at he'
    obtain ⟨e, he, rfl⟩ := he'
    exact ih e he
  | top =>
    rw [substExprMap_top]
    exact Expr.IsCore.top

/-- A program `D` is functional (unambiguous) when any two definitions matching the same ground
call `h(c₁,…,cₙ)` yield identical instantiated bodies. -/
def FunctionalDecl (D : Decl C V F Mod) : Prop :=
  ∀ h ts₁ E₁ ts₂ E₂ cs σ₁ σ₂,
    (h, ts₁, E₁) ∈ D.defs →
    (h, ts₂, E₂) ∈ D.defs →
    MatchesParams ts₁ cs σ₁ →
    MatchesParams ts₂ cs σ₂ →
    substExprMap σ₁ E₁ = substExprMap σ₂ E₂

theorem FunctionalDecl.of_forall {D : Decl C V F Mod}
    (h : ∀ f ts₁ E₁ ts₂ E₂ cs σ₁ σ₂,
      (f, ts₁, E₁) ∈ D.defs → (f, ts₂, E₂) ∈ D.defs →
      MatchesParams ts₁ cs σ₁ → MatchesParams ts₂ cs σ₂ →
      substExprMap σ₁ E₁ = substExprMap σ₂ E₂) :
    FunctionalDecl D := h

theorem FunctionalDecl.body_eq {D : Decl C V F Mod} (hD : FunctionalDecl D)
    {f : F} {ts₁ ts₂ : List (Term C V)} {E₁ E₂ : Expr C V F Mod}
    {cs : List C} {σ₁ σ₂ : SubstMap C V}
    (hmem₁ : (f, ts₁, E₁) ∈ D.defs) (hmem₂ : (f, ts₂, E₂) ∈ D.defs)
    (hm₁ : MatchesParams ts₁ cs σ₁) (hm₂ : MatchesParams ts₂ cs σ₂) :
    substExprMap σ₁ E₁ = substExprMap σ₂ E₂ :=
  hD f ts₁ E₁ ts₂ E₂ cs σ₁ σ₂ hmem₁ hmem₂ hm₁ hm₂

/-- Every ground call matched by `D₁` produces the same instantiated body as some clause of `D`. -/
private def BodyConsistentWith (D₁ D : Decl C V F Mod) : Prop :=
  ∀ h ts₁ E₁ cs σ₁,
    (h, ts₁, E₁) ∈ D₁.defs →
    MatchesParams ts₁ cs σ₁ →
    ∃ ts₂ E₂ σ₂, (h, ts₂, E₂) ∈ D.defs ∧ MatchesParams ts₂ cs σ₂ ∧
      substExprMap σ₁ E₁ = substExprMap σ₂ E₂

private theorem bodyConsistentWith_of_subDefs {D₁ D : Decl C V F Mod} (hsub : SubDefs D₁ D) :
    BodyConsistentWith D₁ D := by
  intro h ts₁ E₁ cs σ₁ hmem hmatch
  exact ⟨ts₁, E₁, σ₁, hsub _ hmem, hmatch, rfl⟩

/-- Determinism of evaluation on core `REC` expressions over functional programs. -/
theorem eval_deterministic_of_functional {M : ModEnv C V F Mod} {D : Decl C V F Mod}
    {E : Expr C V F Mod} {K₁ K₂ : Val C}
    (hfunc : FunctionalDecl D) (hcoreD : CoreBodies D) (hcoreE : E.IsCore)
    (h₁ : Eval M D E K₁) (h₂ : Eval M D E K₂) :
    K₁ = K₂ := by
  have hmut := eval_mutual_ind (M := M)
    (fun D₁ D' h cs K₁' ↦ FunctionalDecl D' → CoreBodies D' → BodyConsistentWith D₁ D' →
      ∀ K₂', Bc M D' D' h cs K₂' → K₁' = K₂')
    (fun D' E' K₁' ↦ FunctionalDecl D' → CoreBodies D' → E'.IsCore →
      ∀ K₂', Eval M D' E' K₂' → K₁' = K₂')
    (fun D' es cs₁ ↦ FunctionalDecl D' → CoreBodies D' → (∀ e ∈ es, e.IsCore) →
      ∀ cs₂, EvalArgs M D' es cs₂ → cs₁ = cs₂)
    (by
      intro D' h cs E' K₁' _ ih hfunc' hcoreD' hcons K₂' hbc₂
      obtain ⟨ts_a, E_a, σ_a, hmem_a, hmatch_a, hbody_a⟩ :=
        hcons h (Term.ofConsts cs) E' cs SubstMap.empty (by simp) (matchesParams_ofConsts_self cs)
      simp only [substExprMap_empty] at hbody_a
      obtain ⟨ts_b, E_b, σ_b, hmem_b, hmatch_b, he₂⟩ := bc_iff.mp hbc₂
      have hbody_ab := hfunc' h ts_a E_a ts_b E_b cs σ_a σ_b hmem_a hmem_b hmatch_a hmatch_b
      have hcoreE' : E'.IsCore := by
        rw [hbody_a]
        exact (hcoreD' h ts_a E_a hmem_a).substMap
      rw [← hbody_ab, ← hbody_a] at he₂
      exact ih hfunc' hcoreD' hcoreE' K₂' he₂)
    (by
      intro Da Db D' h cs K₁' _ ih hfunc' hcoreD' hcons K₂' hbc₂
      refine ih hfunc' hcoreD' ?_ K₂' hbc₂
      intro h' ts E' cs' σ' hmem hmatch
      exact hcons h' ts E' cs' σ'
        (by rw [Decl.defs_conj]; exact List.mem_append_left _ hmem) hmatch)
    (by
      intro Da Db D' h cs K₁' _ ih hfunc' hcoreD' hcons K₂' hbc₂
      refine ih hfunc' hcoreD' ?_ K₂' hbc₂
      intro h' ts E' cs' σ' hmem hmatch
      exact hcons h' ts E' cs' σ'
        (by rw [Decl.defs_conj]; exact List.mem_append_right _ hmem) hmatch)
    (by
      intro D' h ts cs σ E' K₁' hmatch _ ih hfunc' hcoreD' hcons K₂' hbc₂
      refine ih hfunc' hcoreD' ?_ K₂' hbc₂
      intro h' ts' E'' cs' σ' hmem hmatch'
      simp only [Decl.defs_funcDef, List.mem_singleton, Prod.mk.injEq] at hmem
      obtain ⟨rfl, rfl, rfl⟩ := hmem
      obtain ⟨rfl, rfl⟩ := matchesParams_ofConsts_iff.mp hmatch'
      simp only [substExprMap_empty]
      exact hcons h' ts E' cs σ (by simp) hmatch)
    (by
      intro D' _ _ _ K₂' h₂'
      exact (eval_top_iff.mp h₂').symm)
    (by
      intro D' c _ _ _ K₂' h₂'
      exact (eval_const_iff.mp h₂').symm)
    (by
      intro D' h cs K₁' _ ih hfunc' hcoreD' _ K₂' h₂'
      exact ih hfunc' hcoreD' (bodyConsistentWith_of_subDefs (SubDefs.refl D')) K₂'
        (eval_app_const_iff_bc.mp h₂'))
    (by
      intro D' h es cs₁ K₁' _ iha _ ihc hfunc' hcoreD' hcore_app K₂' h₂'
      cases hcore_app with
      | app _ hcore_es =>
        obtain ⟨cs₂, hargs₂, hbc₂⟩ := eval_app_iff.mp h₂'
        have hcs : cs₁ = cs₂ := iha hfunc' hcoreD' hcore_es cs₂ hargs₂
        subst hcs
        have hcore_consts : (Expr.app h (cs₁.map Expr.const) : Expr C V F Mod).IsCore := by
          refine Expr.IsCore.app h ?_
          intro e he
          simp only [List.mem_map] at he
          obtain ⟨c, _, rfl⟩ := he
          exact Expr.IsCore.const c
        exact ihc hfunc' hcoreD' hcore_consts K₂' (Eval.appConst hbc₂))
    (by intro _ _ _ _ _ _ _ _ hcore; cases hcore)
    (by intro _ _ _ _ _ _ _ _ _ _ _ hcore; cases hcore)
    (by intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcore; cases hcore)
    (by
      intro D' _ _ _ cs₂ hargs₂
      cases hargs₂
      rfl)
    (by
      intro D' e c es cs₁ _ ihe _ iha hfunc' hcoreD' hcore_es cs₂ hargs₂
      cases hargs₂ with
      | cons he₂ htl₂ =>
        have hhd := ihe hfunc' hcoreD' (hcore_es _ (List.mem_cons_self ..)) (.const _) he₂
        simp only [Val.const.injEq] at hhd
        have htl := iha hfunc' hcoreD'
          (fun e' he' ↦ hcore_es e' (List.mem_cons_of_mem _ he')) _ htl₂
        exact congrArg₂ List.cons hhd htl)
  exact hmut.2.1 h₁ hfunc hcoreD hcoreE K₂ h₂

end FailureAndDeterminism

end Papers.arxiv_2210_03413
