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

public import Papers.arxiv_2210_03413.Semantics

/-!
# Module Weakening: Soundness, Memory Efficiency, Isolation, and Query Adequacy

This module formalizes the central technical properties of the *module weakening / module
customization* scheme (MQ declarations `(f(t₁,…,tₙ) = v)^{/m}`) versus full module import
(MI declarations `/m`) from Kwon and Kang, *"Removing Qualified Names in Modular Languages"*
(`arXiv:2210.03413`, Abstract lines 322–330, Section 1 lines 369–398, Section 3 lines 465–477,
and Section 4 Definition 1 lines 587–595).

## Main definitions

- `Subsumed`: logical-consequence subsumption preorder between programs `D` and `D'` relative
  to a module environment `M`.

## Main results

- `eval_of_subsumed`: cut / consequence-admissibility theorem showing that replacing ground
  logical consequences `g(c₁,…,cₙ) = w` by any program deriving them preserves all evaluations.
- `moduleWeakening_sound`, `moduleWeakening_imp_sound`, `moduleWeakening_chain_sound`:
  every evaluation performed using MQ-imported logical consequences of modules `/m₁, /m₂, …`
  is sound with respect to full module import via MI (`/m₁ → /m₂ → …`).
- `moduleWeakening_defCount_lt_import`, `moduleWeakening_ctx_defCount_lt`,
  `moduleWeakening_chain_defCount`: importing a single MQ consequence adds strictly `1`
  definition to the program, strictly reducing footprint compared to importing any
  multi-definition module `/m` (`main.tex`, lines 327–328).
- `bc_conj_funcDef_ne_iff`, `functionalDecl_conj_modQuery_consequence`,
  `eval_deterministic_conj_modQuery`: non-interference and determinism preservation under
  module weakening.
- `eval_modQuery_var_iff`: exact adequacy characterization
  `eval(D, (f(c₁,…,cₙ) = v)^{/m} → v, K) ↔ ∃ D_m, M m = some D_m ∧ eval(D_m, f(c₁,…,cₙ), K)`.
-/

public section

namespace Papers.arxiv_2210_03413

universe u v w z

section ConsequenceAdmissibility

variable {C : Type u} {V : Type v} {F : Type w} {Mod : Type z} [DecidableEq V]

/-- `Subsumed M D D'` holds when every function definition in `D` is either already present
in `D'` or is a ground consequence `g(c₁,…,cₙ) = w` derivable in `D'`. -/
def Subsumed (M : ModEnv C V F Mod) (D D' : Decl C V F Mod) : Prop :=
  ∀ g ts E₀, (g, ts, E₀) ∈ D.defs →
    (g, ts, E₀) ∈ D'.defs ∨
    ∃ cs w, ts = Term.ofConsts cs ∧ E₀ = w.toExpr ∧ Eval M D' (.app g (cs.map .const)) w

theorem Subsumed.of_forall {M : ModEnv C V F Mod} {D D' : Decl C V F Mod}
    (h : ∀ g ts E₀, (g, ts, E₀) ∈ D.defs →
      (g, ts, E₀) ∈ D'.defs ∨
      ∃ cs w, ts = Term.ofConsts cs ∧ E₀ = w.toExpr ∧ Eval M D' (.app g (cs.map .const)) w) :
    Subsumed M D D' := h

theorem Subsumed.refl (M : ModEnv C V F Mod) (D : Decl C V F Mod) : Subsumed M D D :=
  fun _ _ _ h ↦ Or.inl h

theorem Subsumed.of_subDefs {M : ModEnv C V F Mod} {D D' : Decl C V F Mod} (h : SubDefs D D') :
    Subsumed M D D' :=
  fun _ _ _ hmem ↦ Or.inl (h.mem hmem)

theorem Subsumed.conj_mono_right {M : ModEnv C V F Mod} {D D' D₁ : Decl C V F Mod}
    (h : Subsumed M D D') : Subsumed M (.conj D D₁) (.conj D' D₁) := by
  intro g ts E₀ hmem
  simp only [Decl.defs_conj, List.mem_append] at hmem
  rcases hmem with hD | hD₁
  · rcases h g ts E₀ hD with hD' | ⟨cs, w, rfl, rfl, heval⟩
    · exact Or.inl (by rw [Decl.defs_conj]; exact List.mem_append_left _ hD')
    · exact Or.inr ⟨cs, w, rfl, rfl, eval_mono heval (SubDefs.conj_left D' D₁)⟩
  · exact Or.inl (by rw [Decl.defs_conj]; exact List.mem_append_right _ hD₁)

/-- Backchaining against a subsumed lookup program `D₁` reduces to backchaining against `D'`. -/
theorem bc_subsumed_left {M : ModEnv C V F Mod} {D₁ D' : Decl C V F Mod}
    {h : F} {cs : List C} {K : Val C}
    (hsub : Subsumed M D₁ D') (hbc : Bc M D₁ D' h cs K) :
    Bc M D' D' h cs K := by
  obtain ⟨ts, E, σ, hmem, hmatch, he⟩ := bc_iff.mp hbc
  rcases hsub h ts E hmem with hmem' | ⟨cs', w, rfl, rfl, hder⟩
  · exact bc_iff.mpr ⟨ts, E, σ, hmem', hmatch, he⟩
  · obtain ⟨rfl, rfl⟩ := matchesParams_ofConsts_iff.mp hmatch
    simp only [substExprMap_empty, eval_val_iff] at he
    subst he
    exact eval_app_const_iff_bc.mp hder

private theorem eval_of_subsumed_all {M : ModEnv C V F Mod} :
    (∀ {D₁ D h cs K}, Bc M D₁ D h cs K →
      ∀ {D'}, Subsumed M D D' → Bc M D₁ D' h cs K) ∧
    (∀ {D E K}, Eval M D E K →
      ∀ {D'}, Subsumed M D D' → Eval M D' E K) ∧
    (∀ {D es cs}, EvalArgs M D es cs →
      ∀ {D'}, Subsumed M D D' → EvalArgs M D' es cs) := by
  exact eval_mutual_ind (M := M)
    (fun D₁ D h cs K ↦ ∀ {D'}, Subsumed M D D' → Bc M D₁ D' h cs K)
    (fun D E K ↦ ∀ {D'}, Subsumed M D D' → Eval M D' E K)
    (fun D es cs ↦ ∀ {D'}, Subsumed M D D' → EvalArgs M D' es cs)
    (by intro _ _ _ _ _ _ ih _ hsub; exact Bc.groundDef (ih hsub))
    (by intro _ _ _ _ _ _ _ ih _ hsub; exact Bc.conjLeft (ih hsub))
    (by intro _ _ _ _ _ _ _ ih _ hsub; exact Bc.conjRight (ih hsub))
    (by intro _ _ _ _ _ _ _ hmatch _ ih _ hsub; exact Bc.argPass hmatch (ih hsub))
    (by intro _ _ _; exact Eval.top)
    (by intro _ _ _ _; exact Eval.const)
    (by intro _ _ _ _ _ ih _ hsub; exact Eval.appConst (bc_subsumed_left hsub (ih hsub)))
    (by intro _ _ _ _ _ _ iha _ ihc _ hsub; exact Eval.appEval (iha hsub) (ihc hsub))
    (by intro _ _ _ _ _ ih _ hsub; exact Eval.imp (ih hsub.conj_mono_right))
    (by intro _ _ _ _ _ _ hm _ ih _ hsub; exact Eval.modImport hm (ih hsub))
    (by
      intro _ _ _ _ _ _ _ _ _ _ _ hm hq _ hsubst _ ihe _ hsub
      exact Eval.modQuery hm hq hsubst (ihe hsub))
    (by intro _ _ _; exact EvalArgs.nil)
    (by intro _ _ _ _ _ _ ihe _ iha _ hsub; exact EvalArgs.cons (ihe hsub) (iha hsub))

/-- Cut / consequence-admissibility theorem: replacing ground consequences in `D` by any program
`D'` that derives them preserves all evaluations. -/
theorem eval_of_subsumed {M : ModEnv C V F Mod} {D D' : Decl C V F Mod}
    {E : Expr C V F Mod} {K : Val C}
    (hsub : Subsumed M D D') (heval : Eval M D E K) :
    Eval M D' E K :=
  eval_of_subsumed_all.2.1 heval hsub

/-- Backchaining version of consequence admissibility. -/
theorem bc_of_subsumed {M : ModEnv C V F Mod} {D₁ D D' : Decl C V F Mod}
    {h : F} {cs : List C} {K : Val C}
    (hsub₁ : Subsumed M D₁ D') (hsub : Subsumed M D D') (hbc : Bc M D₁ D h cs K) :
    Bc M D' D' h cs K :=
  bc_subsumed_left hsub₁ (eval_of_subsumed_all.1 hbc hsub)

end ConsequenceAdmissibility

section ModuleWeakeningSoundness

variable {C : Type u} {V : Type v} {F : Type w} {Mod : Type z} [DecidableEq V]

/-- **Soundness of Module Weakening (MQ refines MI)**:
If `f(c₁,…,cₙ)` evaluates to `w` in module `D_m`, then every evaluation in `D ∧ (f(c₁,…,cₙ) = w)`
(importing only the single logical consequence) is also derivable in `D ∧ D_m` (importing the
entire module `D_m`). -/
theorem moduleWeakening_sound {M : ModEnv C V F Mod} {D D_m : Decl C V F Mod}
    {f : F} {cs : List C} {w : Val C} {E : Expr C V F Mod} {K : Val C}
    (hq : Eval M D_m (.app f (cs.map .const)) w)
    (heval : Eval M (.conj D (.funcDef f (Term.ofConsts cs) w.toExpr)) E K) :
    Eval M (.conj D D_m) E K := by
  refine eval_of_subsumed ?_ heval
  intro g ts E₀ hmem
  simp only [Decl.defs_conj, Decl.defs_funcDef, List.mem_append, List.mem_singleton,
    Prod.mk.injEq] at hmem
  rcases hmem with hD | ⟨rfl, rfl, rfl⟩
  · exact Or.inl (by rw [Decl.defs_conj]; exact List.mem_append_left _ hD)
  · exact Or.inr ⟨cs, w, rfl, rfl, eval_mono hq (SubDefs.conj_right D D_m)⟩

/-- **DI/MI Implication Form of Module Weakening Soundness**:
Any result derivable after resolving `(f(c₁,…,cₙ) = v)^{/m} → E` into `D ∧ (f(c₁,…,cₙ) = w)`
and evaluating `E'` is also derivable by full module import `/m → E'`. -/
theorem moduleWeakening_imp_sound {M : ModEnv C V F Mod} {D D_m : Decl C V F Mod}
    {m : Mod} {f : F} {cs : List C} {w : Val C} {E' : Expr C V F Mod} {K : Val C}
    (hm : M m = some D_m)
    (hq : Eval M D_m (.app f (cs.map .const)) w)
    (heval : Eval M (.conj D (.funcDef f (Term.ofConsts cs) w.toExpr)) E' K) :
    Eval M D (.imp (.modImport m) E') K :=
  Eval.modImport_single hm (Eval.imp (moduleWeakening_sound hq heval))

/-- **Chained Two-Module Weakening Soundness** (generalizing Section 3 Example 2,
`main.tex:470-477`): any evaluation using two MQ-imported logical consequences
`f₁(cs₁) = w₁` (from `/m₁`) and `f₂(cs₂) = w₂` (from `/m₂`) is sound with respect to
importing both full modules `/m₁ → /m₂ → E`. -/
theorem moduleWeakening_chain_sound {M : ModEnv C V F Mod} {D D₁ D₂ : Decl C V F Mod}
    {m₁ m₂ : Mod} {f₁ f₂ : F} {cs₁ cs₂ : List C} {w₁ w₂ : Val C}
    {E : Expr C V F Mod} {K : Val C}
    (hm₁ : M m₁ = some D₁) (hm₂ : M m₂ = some D₂)
    (hq₁ : Eval M D₁ (.app f₁ (cs₁.map .const)) w₁)
    (hq₂ : Eval M D₂ (.app f₂ (cs₂.map .const)) w₂)
    (heval : Eval M (.conj (.conj D (.funcDef f₁ (Term.ofConsts cs₁) w₁.toExpr))
      (.funcDef f₂ (Term.ofConsts cs₂) w₂.toExpr)) E K) :
    Eval M D (.imp (.modImport m₁) (.imp (.modImport m₂) E)) K := by
  refine Eval.modImport_single hm₁ (Eval.imp (Eval.modImport_single hm₂ (Eval.imp ?_)))
  refine eval_of_subsumed ?_ heval
  intro g ts E₀ hmem
  simp only [Decl.defs_conj, Decl.defs_funcDef, List.mem_append, List.mem_singleton,
    Prod.mk.injEq] at hmem
  rcases hmem with (hD | ⟨rfl, rfl, rfl⟩) | ⟨rfl, rfl, rfl⟩
  · exact Or.inl (by
      rw [Decl.defs_conj, Decl.defs_conj]
      exact List.mem_append_left _ (List.mem_append_left _ hD))
  · refine Or.inr ⟨cs₁, w₁, rfl, rfl, eval_mono hq₁ ?_⟩
    exact SubDefs.trans (SubDefs.conj_right D D₁) (SubDefs.conj_left (.conj D D₁) D₂)
  · exact Or.inr ⟨cs₂, w₂, rfl, rfl, eval_mono hq₂ (SubDefs.conj_right (.conj D D₁) D₂)⟩

end ModuleWeakeningSoundness

section MemoryEfficiency

variable {C : Type u} {V : Type v} {F : Type w} {Mod : Type z}

/-- Importing a single MQ logical consequence `f(t₁,…,tₙ) = w` adds strictly `1` definition
to the ambient program `D` (`main.tex`, Abstract lines 327–328). -/
theorem moduleWeakening_defCount (D : Decl C V F Mod) (f : F) (ts : List (Term C V))
    (w : Val C) :
    (Decl.conj D (.funcDef f ts w.toExpr)).defCount = D.defCount + 1 := by
  simp

/-- Full module import `/m` adds all `D_m.defCount` definitions of module `m`. -/
theorem moduleImport_defCount (D D_m : Decl C V F Mod) :
    (Decl.conj D D_m).defCount = D.defCount + D_m.defCount := by
  simp

/-- Whenever a module `D_m` has more than one definition, module weakening strictly reduces
the number of declarations added to the ambient program compared to full module import
(`main.tex`, Abstract lines 327–328). -/
theorem moduleWeakening_defCount_lt_import (D D_m : Decl C V F Mod) (f : F)
    (ts : List (Term C V)) (w : Val C) (hgt : 1 < D_m.defCount) :
    (Decl.conj D (.funcDef f ts w.toExpr)).defCount < (Decl.conj D D_m).defCount := by
  simp only [Decl.defCount_conj, Decl.defCount_funcDef]
  omega

/-- Inside any declaration context `ctx`, replacing a multi-definition module import by a single
MQ logical consequence strictly reduces the declaration footprint. -/
theorem moduleWeakening_ctx_defCount_lt (ctx : DeclCtx C V F Mod) (D_m : Decl C V F Mod)
    (f : F) (ts : List (Term C V)) (w : Val C) (hgt : 1 < D_m.defCount) :
    (ctx.fill (.funcDef f ts w.toExpr)).defCount < (ctx.fill D_m).defCount := by
  rw [DeclCtx.defCount_fill, DeclCtx.defCount_fill, Decl.defCount_funcDef]
  omega

/-- Two sequential MQ consequences (as in Section 3 Example 2, `main.tex:474-476`) add exactly
`2` definitions, strictly fewer than importing two modules whose combined size exceeds `2`. -/
theorem moduleWeakening_pair_defCount_lt (D D₁ D₂ : Decl C V F Mod)
    (f₁ f₂ : F) (ts₁ ts₂ : List (Term C V)) (w₁ w₂ : Val C)
    (hgt : 2 < D₁.defCount + D₂.defCount) :
    (Decl.conj (.conj D (.funcDef f₁ ts₁ w₁.toExpr)) (.funcDef f₂ ts₂ w₂.toExpr)).defCount <
      (Decl.conj (.conj D D₁) D₂).defCount := by
  simp only [Decl.defCount_conj, Decl.defCount_funcDef]
  omega

end MemoryEfficiency

section ScopeIsolation

variable {C : Type u} {V : Type v} {F : Type w} {Mod : Type z} [DecidableEq V]

/-- Adding a definition for `f` never interferes with backchaining on any distinct function
name `h ≠ f`. -/
theorem bc_conj_funcDef_ne_iff {M : ModEnv C V F Mod} {D D_amb : Decl C V F Mod}
    {f h : F} {ts : List (Term C V)} {E₀ : Expr C V F Mod} {cs : List C} {K : Val C}
    (hne : h ≠ f) :
    Bc M (.conj D (.funcDef f ts E₀)) D_amb h cs K ↔ Bc M D D_amb h cs K := by
  constructor
  · intro hbc
    obtain ⟨ts', E', σ, hmem, hmatch, he⟩ := bc_iff.mp hbc
    simp only [Decl.defs_conj, Decl.defs_funcDef, List.mem_append, List.mem_singleton,
      Prod.mk.injEq] at hmem
    rcases hmem with hD | ⟨heq, _, _⟩
    · exact bc_iff.mpr ⟨ts', E', σ, hD, hmatch, he⟩
    · exact False.elim (hne heq)
  · exact Bc.conjLeft

/-- Adding a ground MQ consequence `f(c₁,…,cₙ) = w` for a function name `f` not already defined
in `D` preserves `FunctionalDecl`. -/
theorem functionalDecl_conj_modQuery_consequence {D : Decl C V F Mod}
    {f : F} {cs : List C} {w : Val C}
    (hfunc : FunctionalDecl D) (hfresh : f ∉ D.definedFuns) :
    FunctionalDecl (.conj D (.funcDef f (Term.ofConsts cs) w.toExpr)) := by
  refine FunctionalDecl.of_forall ?_
  intro h ts₁ E₁ ts₂ E₂ args σ₁ σ₂ hmem₁ hmem₂ hm₁ hm₂
  simp only [Decl.defs_conj, Decl.defs_funcDef, List.mem_append, List.mem_singleton,
    Prod.mk.injEq] at hmem₁ hmem₂
  rcases hmem₁ with hD₁ | ⟨rfl, rfl, rfl⟩
  · rcases hmem₂ with hD₂ | ⟨rfl, _, _⟩
    · exact hfunc.body_eq hD₁ hD₂ hm₁ hm₂
    · exact False.elim (hfresh (Decl.mem_definedFuns_iff.mpr ⟨ts₁, E₁, hD₁⟩))
  · rcases hmem₂ with hD₂ | ⟨_, rfl, rfl⟩
    · exact False.elim (hfresh (Decl.mem_definedFuns_iff.mpr ⟨ts₂, E₂, hD₂⟩))
    · simp

omit [DecidableEq V] in
/-- Adding a ground MQ consequence `f(c₁,…,cₙ) = w` preserves `CoreBodies`. -/
theorem coreBodies_conj_modQuery_consequence {D : Decl C V F Mod}
    {f : F} {cs : List C} {w : Val C} (hcore : CoreBodies D) :
    CoreBodies (.conj D (.funcDef f (Term.ofConsts cs) w.toExpr)) := by
  refine CoreBodies.of_forall ?_
  intro h ts E hmem
  simp only [Decl.defs_conj, Decl.defs_funcDef, List.mem_append, List.mem_singleton,
    Prod.mk.injEq] at hmem
  rcases hmem with hD | ⟨_, _, rfl⟩
  · exact hcore.isCore hD
  · cases w with
    | const c => rw [Val.toExpr_const]; exact Expr.IsCore.const c
    | top => rw [Val.toExpr_top]; exact Expr.IsCore.top

/-- Determinism preservation under module weakening: adjoining a ground MQ consequence for
a fresh function name `f ∉ D.definedFuns` preserves determinism on all core expressions,
even when the queried module `D_m` defines internal helper functions whose names collide
with `D`. -/
theorem eval_deterministic_conj_modQuery {M : ModEnv C V F Mod} {D : Decl C V F Mod}
    {f : F} {cs : List C} {w : Val C} {E : Expr C V F Mod} {K₁ K₂ : Val C}
    (hfunc : FunctionalDecl D) (hcoreD : CoreBodies D) (hfresh : f ∉ D.definedFuns)
    (hcoreE : E.IsCore)
    (h₁ : Eval M (.conj D (.funcDef f (Term.ofConsts cs) w.toExpr)) E K₁)
    (h₂ : Eval M (.conj D (.funcDef f (Term.ofConsts cs) w.toExpr)) E K₂) :
    K₁ = K₂ :=
  eval_deterministic_of_functional
    (functionalDecl_conj_modQuery_consequence hfunc hfresh)
    (coreBodies_conj_modQuery_consequence hcoreD)
    hcoreE h₁ h₂

end ScopeIsolation

section QueryAdequacy

variable {C : Type u} {V : Type v} {F : Type w} {Mod : Type z} [DecidableEq V]

/-- **Exact Adequacy of Module Queries** (`main.tex`, Section 1 lines 376–398 & Rule 11
lines 592–595): evaluating `(f(c₁,…,cₙ) = v)^{/m} → v` in any ambient program `D` succeeds
with value `K` if and only if module `/m` is defined with declarations `D_m` and `f(c₁,…,cₙ)`
evaluates to `K` in `D_m`. -/
theorem eval_modQuery_var_iff {M : ModEnv C V F Mod} {D : Decl C V F Mod}
    {f : F} {cs : List C} {v : V} {m : Mod} {K : Val C} :
    Eval M D (.imp (.modQuery f (Term.ofConsts cs) v m) (.var v)) K ↔
      ∃ D_m, M m = some D_m ∧ Eval M D_m (.app f (cs.map .const)) K := by
  constructor
  · intro heval
    generalize hE : Expr.imp (.modQuery f (Term.ofConsts cs) v m) (.var v) = E_all at heval
    cases heval with
    | top => cases hE
    | const => cases hE
    | appConst _ => cases hE
    | appEval _ _ => cases hE
    | imp he =>
      cases hE
      exact False.elim (not_eval_var he)
    | @modImport _ _ ctx _ _ _ _ _ =>
      injection hE with heq _
      cases ctx with
      | hole => rw [DeclCtx.fill_hole] at heq; cases heq
      | conjLeft _ _ => rw [DeclCtx.fill_conjLeft] at heq; cases heq
      | conjRight _ _ => rw [DeclCtx.fill_conjRight] at heq; cases heq
    | @modQuery _ D_m ctx f' ts' v' m' w E' E_orig _ hm hq hsubst hcont =>
      injection hE with hdecl hbody
      cases ctx with
      | hole =>
        rw [DeclCtx.fill_hole] at hdecl
        injection hdecl with hf hts hv hm_eq
        subst hf; subst hts; subst hv; subst hm_eq; subst hbody
        rw [substExprVal_var_self] at hsubst
        injection hsubst with hE'
        subst hE'
        rw [DeclCtx.fill_hole] at hcont
        have hpure : (Decl.funcDef f (Term.ofConsts cs) w.toExpr : Decl C V F Mod).IsPure :=
          Decl.IsPure.funcDef _ _ _
        have hval := (eval_imp_pure_iff hpure).mp hcont
        have hKw : K = w := eval_val_iff.mp hval
        subst hKw
        rw [Term.map_toExpr_ofConsts] at hq
        exact ⟨D_m, hm, hq⟩
      | conjLeft _ _ => rw [DeclCtx.fill_conjLeft] at hdecl; cases hdecl
      | conjRight _ _ => rw [DeclCtx.fill_conjRight] at hdecl; cases hdecl
  · rintro ⟨D_m, hm, hq⟩
    refine Eval.modQuery_single hm ?_ (substExprVal_var_self v K) (Eval.imp (Eval.val K))
    simpa only [Term.map_toExpr_ofConsts] using hq

end QueryAdequacy

end Papers.arxiv_2210_03413
