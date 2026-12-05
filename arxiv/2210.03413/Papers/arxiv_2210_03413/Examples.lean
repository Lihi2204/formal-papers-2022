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

public import Papers.arxiv_2210_03413.QualifiedNames

/-!
# Concrete Examples, Separations, and Non-Vacuity Witnesses

This module formalizes every concrete example from Sections 1, 3, and 4 of Kwon and Kang,
*"Removing Qualified Names in Modular Languages"* (`arXiv:2210.03413`, `main.tex`), together
with separation results and unconditional non-degenerate joint-hypothesis witnesses for the
main metatheorems.

## Main definitions

- `ExConst`, `ExVar`, `ExFun`, `ExMod`: concrete constants, variables, functions, and modules
  modeling `/mf` (Fibonacci), `/mp` (Primality), `/mwMI`, `/mwMQ`, `/mOuter`, and `/mClash`.
- `fibMod`, `primeMod`, `mwMIMod`, `mwMQMod`, `outerMod`, `clashMod`, `exModEnv`: exact
  declarations and module environment implementing Section 3 (`main.tex`, lines 433–477).

## Main results

- `example_sec1_fib_query`: Section 1 query `(fib(3) = v)^{/mf}` binds `v = 2` (`main.tex:394-398`).
- `example_sec3_primefib_MI_3`, `example_sec3_primefib_MI_6`: Section 3 Example 1 (DI + MI,
  `main.tex:454-463`).
- `example_sec3_primefib_MQ_3`, `example_sec3_primefib_MQ_6`: Section 3 Example 2 (DI + MQ,
  `main.tex:469-477`) adding only two ground declarations (`fib(3) = 2` and `prime(2) = true`).
- `example_sec3_footprint_savings`: concrete memory-footprint advantage (`3 < 23` definitions).
- `example_sec4_nested_module_query`: a queried module `/mwMQ` itself queries `/mf` and `/mp`
  (`main.tex:600`).
- `example_sec4_nested_mq_succeeds`, `example_sec4_conj_mq_fails`: separation showing why
  dependent queries must be chained via nested `→` rather than `∧`.
- `example_sec4_undef_fun_fails`, `example_sec4_undef_mod_fails`: failure semantics
  (`main.tex:602`).
- `example_mi_name_clash_ambiguous`, `example_mq_isolation_unique`: scope-isolation separation
  between MI and MQ on colliding internal helper functions.
- `example_qualified_primefib_3`, `example_removed_qualified_primefib_3`: qualified-name call
  `mp.prime(mf.fib(3))` and its compiled unqualified equivalent.
- `nonvacuity_functional_fibMod`, `nonvacuity_subsumed_fibMod`, `nonvacuity_evalTwoPhase_mq`:
  unconditional non-degenerate intended-domain witnesses.
-/

public section

namespace Papers.arxiv_2210_03413

/-- Concrete constants (natural numbers and booleans) for Section 3's Fibonacci/Prime examples. -/
inductive ExConst where
  | nat (k : ℕ)
  | bool (b : Bool)
  deriving DecidableEq, Repr

/-- Variable names used across the Section 1 and Section 3 examples (`n`, `v`, `w`, `x`). -/
inductive ExVar where
  | vn
  | vv
  | vw
  | vx
  deriving DecidableEq, Repr

/-- Function names used across the Section 1, 3, and 4 examples. -/
inductive ExFun where
  | fib
  | add
  | pred
  | prime
  | primeAux
  | primefib
  | helper
  | fn
  | undef
  deriving DecidableEq, Repr

/-- Module names `/mf`, `/mp`, `/mwMI`, `/mwMQ`, `/mOuter`, `/mClash`, `/mUndef`. -/
inductive ExMod where
  | mf
  | mp
  | mwMI
  | mwMQ
  | mOuter
  | mClash
  | mUndef
  deriving DecidableEq, Repr

/-- Shorthand for example expressions. -/
abbrev ExExpr := Expr ExConst ExVar ExFun ExMod

/-- Shorthand for example declarations. -/
abbrev ExDecl := Decl ExConst ExVar ExFun ExMod

/-- Helper building a binary conjunction chain from a nonempty list of declarations. -/
def conjOfList : ExDecl → List ExDecl → ExDecl
  | d, [] => d
  | d, d' :: ds => .conj d (conjOfList d' ds)

/-- Fibonacci module `/mf` (`main.tex`, Section 3, lines 433–440):
`fib(1) = 1`, `fib(2) = 1`, and recursive clauses `fib(k+2) = add(fib(k), fib(k+1))`
for `k = 1, 2, 3, 4` together with addition clauses. -/
def fibMod : ExDecl :=
  conjOfList
    (.funcDef .fib [.const (.nat 1)] (.const (.nat 1)))
    [ .funcDef .fib [.const (.nat 2)] (.const (.nat 1)),
      .funcDef .fib [.const (.nat 3)]
        (.app .add [.app .fib [.const (.nat 1)], .app .fib [.const (.nat 2)]]),
      .funcDef .fib [.const (.nat 4)]
        (.app .add [.app .fib [.const (.nat 2)], .app .fib [.const (.nat 3)]]),
      .funcDef .fib [.const (.nat 5)]
        (.app .add [.app .fib [.const (.nat 3)], .app .fib [.const (.nat 4)]]),
      .funcDef .fib [.const (.nat 6)]
        (.app .add [.app .fib [.const (.nat 4)], .app .fib [.const (.nat 5)]]),
      .funcDef .add [.const (.nat 1), .const (.nat 1)] (.const (.nat 2)),
      .funcDef .add [.const (.nat 1), .const (.nat 2)] (.const (.nat 3)),
      .funcDef .add [.const (.nat 2), .const (.nat 3)] (.const (.nat 5)),
      .funcDef .add [.const (.nat 3), .const (.nat 5)] (.const (.nat 8)) ]

/-- Primality module `/mp` (`main.tex`, Section 3, lines 441–447):
`prime(n) = primeAux(n, pred(n))`, predecessor clauses, base case `primeAux(n, 1) = true`,
and trial-division clauses for `n = 8`. -/
def primeMod : ExDecl :=
  conjOfList
    (.funcDef .prime [.var .vn]
      (.app .primeAux [.var .vn, .app .pred [.var .vn]]))
    [ .funcDef .pred [.const (.nat 2)] (.const (.nat 1)),
      .funcDef .pred [.const (.nat 3)] (.const (.nat 2)),
      .funcDef .pred [.const (.nat 5)] (.const (.nat 4)),
      .funcDef .pred [.const (.nat 6)] (.const (.nat 5)),
      .funcDef .pred [.const (.nat 7)] (.const (.nat 6)),
      .funcDef .pred [.const (.nat 8)] (.const (.nat 7)),
      .funcDef .primeAux [.var .vn, .const (.nat 1)] (.const (.bool true)),
      .funcDef .primeAux [.const (.nat 8), .const (.nat 7)]
        (.app .primeAux [.const (.nat 8), .app .pred [.const (.nat 7)]]),
      .funcDef .primeAux [.const (.nat 8), .const (.nat 6)]
        (.app .primeAux [.const (.nat 8), .app .pred [.const (.nat 6)]]),
      .funcDef .primeAux [.const (.nat 8), .const (.nat 5)]
        (.app .primeAux [.const (.nat 8), .app .pred [.const (.nat 5)]]),
      .funcDef .primeAux [.const (.nat 8), .const (.nat 4)] (.const (.bool false)) ]

/-- Section 3 Example 1 module `/mwMI` (`main.tex`, lines 454–458):
`primefib(n) = /mf → /mp → prime(fib(n))`. -/
def mwMIMod : ExDecl :=
  .funcDef .primefib [.var .vn]
    (.imp (.modImport .mf)
      (.imp (.modImport .mp)
        (.app .prime [.app .fib [.var .vn]])))

/-- Section 3 Example 2 module `/mwMQ` (`main.tex`, lines 469–472):
`primefib(n) = (fib(n) = v)^{/mf} → (prime(v) = w)^{/mp} → prime(fib(n))`. -/
def mwMQMod : ExDecl :=
  .funcDef .primefib [.var .vn]
    (.imp (.modQuery .fib [.var .vn] .vv .mf)
      (.imp (.modQuery .prime [.var .vv] .vw .mp)
        (.app .prime [.app .fib [.var .vn]])))

/-- Outer module `/mOuter` demonstrating chained module queries (`main.tex`, Section 4, line 600):
`primefib(n) = (primefib(n) = v)^{/mwMQ} → v`, where `/mwMQ` itself queries `/mf` and `/mp`. -/
def outerMod : ExDecl :=
  .funcDef .primefib [.var .vn]
    (.imp (.modQuery .primefib [.var .vn] .vv .mwMQ) (.var .vv))

/-- Module `/mClash` defining internal helper `helper(0) = 10` and exported `f(0) = helper(0)`
for separating MQ scope isolation from full MI import. -/
def clashMod : ExDecl :=
  .conj
    (.funcDef .helper [.const (.nat 0)] (.const (.nat 10)))
    (.funcDef .fn [.const (.nat 0)] (.app .helper [.const (.nat 0)]))

/-- Ambient local declaration `helper(0) = 99` used in the MI-vs-MQ isolation separation. -/
def localHelperDecl : ExDecl :=
  .funcDef .helper [.const (.nat 0)] (.const (.nat 99))

/-- Complete concrete module environment for Sections 1, 3, and 4 examples (`/mUndef` maps to
`none` to model undefined modules). -/
def exModEnv : ModEnv ExConst ExVar ExFun ExMod
  | .mf => some fibMod
  | .mp => some primeMod
  | .mwMI => some mwMIMod
  | .mwMQ => some mwMQMod
  | .mOuter => some outerMod
  | .mClash => some clashMod
  | .mUndef => none

private theorem eval_ground_one {M : ModEnv ExConst ExVar ExFun ExMod} {D : ExDecl}
    {h : ExFun} {c : ExConst} {E : ExExpr} {K : Val ExConst}
    (he : Eval M D E K) (hmem : (h, [.const c], E) ∈ D.defs) :
    Eval M D (.app h [.const c]) K := by
  have hts : ([.const c] : List (Term ExConst ExVar)) = Term.ofConsts [c] := by
    simp [Term.ofConsts_cons]
  rw [hts] at hmem
  exact Eval.appConst (cs := [c]) (bc_iff.mpr
    ⟨Term.ofConsts [c], E, SubstMap.empty, hmem, matchesParams_ofConsts_self [c],
      by simpa using he⟩)

private theorem eval_ground_two {M : ModEnv ExConst ExVar ExFun ExMod} {D : ExDecl}
    {h : ExFun} {c₁ c₂ : ExConst} {E : ExExpr} {K : Val ExConst}
    (he : Eval M D E K) (hmem : (h, [.const c₁, .const c₂], E) ∈ D.defs) :
    Eval M D (.app h [.const c₁, .const c₂]) K := by
  have hts : ([.const c₁, .const c₂] : List (Term ExConst ExVar)) = Term.ofConsts [c₁, c₂] := by
    simp [Term.ofConsts_cons]
  rw [hts] at hmem
  exact Eval.appConst (cs := [c₁, c₂]) (bc_iff.mpr
    ⟨Term.ofConsts [c₁, c₂], E, SubstMap.empty, hmem, matchesParams_ofConsts_self [c₁, c₂],
      by simpa using he⟩)

private theorem eval_var_one {M : ModEnv ExConst ExVar ExFun ExMod} {D : ExDecl}
    {h : ExFun} {x : ExVar} {c : ExConst} {E : ExExpr} {K : Val ExConst}
    (he : Eval M D (substExprMap (SubstMap.single x c) E) K)
    (hmem : (h, [.var x], E) ∈ D.defs) :
    Eval M D (.app h [.const c]) K :=
  Eval.appConst (cs := [c])
    (bc_iff.mpr ⟨[.var x], E, SubstMap.single x c, hmem, matchesParams_single_var x c, he⟩)

/-- `fib(1)` evaluates to `1` in `/mf`. -/
theorem eval_fib_1 : Eval exModEnv fibMod (.app .fib [.const (.nat 1)]) (.const (.nat 1)) :=
  eval_ground_one Eval.const (by simp [fibMod, conjOfList])

/-- `fib(2)` evaluates to `1` in `/mf`. -/
theorem eval_fib_2 : Eval exModEnv fibMod (.app .fib [.const (.nat 2)]) (.const (.nat 1)) :=
  eval_ground_one Eval.const (by simp [fibMod, conjOfList])

/-- `fib(3)` evaluates recursively to `2` in `/mf` (`main.tex`, Section 1 & Section 3). -/
theorem eval_fib_3 : Eval exModEnv fibMod (.app .fib [.const (.nat 3)]) (.const (.nat 2)) :=
  eval_ground_one
    (Eval.appEval (h := ExFun.add) (cs := [.nat 1, .nat 1])
      (EvalArgs.cons eval_fib_1 (EvalArgs.cons eval_fib_2 EvalArgs.nil))
      (eval_ground_two Eval.const (by simp [fibMod, conjOfList])))
    (by simp [fibMod, conjOfList])

/-- `fib(4)` evaluates recursively to `3` in `/mf`. -/
theorem eval_fib_4 : Eval exModEnv fibMod (.app .fib [.const (.nat 4)]) (.const (.nat 3)) :=
  eval_ground_one
    (Eval.appEval (h := ExFun.add) (cs := [.nat 1, .nat 2])
      (EvalArgs.cons eval_fib_2 (EvalArgs.cons eval_fib_3 EvalArgs.nil))
      (eval_ground_two Eval.const (by simp [fibMod, conjOfList])))
    (by simp [fibMod, conjOfList])

/-- `fib(5)` evaluates recursively to `5` in `/mf`. -/
theorem eval_fib_5 : Eval exModEnv fibMod (.app .fib [.const (.nat 5)]) (.const (.nat 5)) :=
  eval_ground_one
    (Eval.appEval (h := ExFun.add) (cs := [.nat 2, .nat 3])
      (EvalArgs.cons eval_fib_3 (EvalArgs.cons eval_fib_4 EvalArgs.nil))
      (eval_ground_two Eval.const (by simp [fibMod, conjOfList])))
    (by simp [fibMod, conjOfList])

/-- `fib(6)` evaluates recursively to `8` in `/mf`. -/
theorem eval_fib_6 : Eval exModEnv fibMod (.app .fib [.const (.nat 6)]) (.const (.nat 8)) :=
  eval_ground_one
    (Eval.appEval (h := ExFun.add) (cs := [.nat 3, .nat 5])
      (EvalArgs.cons eval_fib_4 (EvalArgs.cons eval_fib_5 EvalArgs.nil))
      (eval_ground_two Eval.const (by simp [fibMod, conjOfList])))
    (by simp [fibMod, conjOfList])

/-- Mixed-pattern parameter matching witness for `primeAux(n, 1)` against `[c, 1]`. -/
theorem matchesParams_primeAux_base (c : ExConst) :
    MatchesParams [.var ExVar.vn, .const (.nat 1)] [c, .nat 1] (SubstMap.single ExVar.vn c) := by
  refine MatchesParams.of_forall₂
    (List.Forall₂.cons (by simp) (List.Forall₂.cons (by simp) List.Forall₂.nil)) ?_
  intro y hy
  by_cases hyn : y = ExVar.vn
  · subst hyn; simp
  · simp [hyn] at hy

/-- `prime(2)` evaluates to `true` in `/mp` via
`prime(2) = primeAux(2, pred(2)) = primeAux(2, 1)`. -/
theorem eval_prime_2 :
    Eval exModEnv primeMod (.app .prime [.const (.nat 2)]) (.const (.bool true)) := by
  have hpred : Eval exModEnv primeMod (.app .pred [.const (.nat 2)]) (.const (.nat 1)) :=
    eval_ground_one Eval.const (by simp [primeMod, conjOfList])
  have haux : Eval exModEnv primeMod
      (.app .primeAux [.const (.nat 2), .const (.nat 1)]) (.const (.bool true)) :=
    Eval.appConst (cs := [ExConst.nat 2, ExConst.nat 1]) (bc_iff.mpr
      ⟨[.var ExVar.vn, .const (.nat 1)], .const (.bool true), SubstMap.single ExVar.vn (.nat 2),
        by simp [primeMod, conjOfList], matchesParams_primeAux_base (.nat 2),
        by simpa only [substExprMap_const] using Eval.const⟩)
  have hbody : Eval exModEnv primeMod
      (substExprMap (SubstMap.single .vn (.nat 2))
        (.app .primeAux [.var .vn, .app .pred [.var .vn]]))
      (.const (.bool true)) := by
    have heq : substExprMap (SubstMap.single ExVar.vn (.nat 2))
        (.app ExFun.primeAux [.var .vn, .app .pred [.var .vn]] : ExExpr) =
        .app .primeAux [.const (.nat 2), .app .pred [.const (.nat 2)]] := by simp
    rw [heq]
    exact Eval.appEval (cs := [ExConst.nat 2, ExConst.nat 1])
      (EvalArgs.cons Eval.const (EvalArgs.cons hpred EvalArgs.nil)) haux
  exact eval_var_one hbody (by simp [primeMod, conjOfList])

/-- `prime(8)` evaluates to `false` in `/mp` by recursive trial division `7 → 6 → 5 → 4`. -/
theorem eval_prime_8 :
    Eval exModEnv primeMod (.app .prime [.const (.nat 8)]) (.const (.bool false)) := by
  have hpred8 : Eval exModEnv primeMod (.app .pred [.const (.nat 8)]) (.const (.nat 7)) :=
    eval_ground_one Eval.const (by simp [primeMod, conjOfList])
  have hpred7 : Eval exModEnv primeMod (.app .pred [.const (.nat 7)]) (.const (.nat 6)) :=
    eval_ground_one Eval.const (by simp [primeMod, conjOfList])
  have hpred6 : Eval exModEnv primeMod (.app .pred [.const (.nat 6)]) (.const (.nat 5)) :=
    eval_ground_one Eval.const (by simp [primeMod, conjOfList])
  have hpred5 : Eval exModEnv primeMod (.app .pred [.const (.nat 5)]) (.const (.nat 4)) :=
    eval_ground_one Eval.const (by simp [primeMod, conjOfList])
  have haux4 : Eval exModEnv primeMod
      (.app .primeAux [.const (.nat 8), .const (.nat 4)]) (.const (.bool false)) :=
    eval_ground_two Eval.const (by simp [primeMod, conjOfList])
  have haux5 : Eval exModEnv primeMod
      (.app .primeAux [.const (.nat 8), .const (.nat 5)]) (.const (.bool false)) :=
    eval_ground_two
      (Eval.appEval (cs := [ExConst.nat 8, ExConst.nat 4])
        (EvalArgs.cons Eval.const (EvalArgs.cons hpred5 EvalArgs.nil)) haux4)
      (by simp [primeMod, conjOfList])
  have haux6 : Eval exModEnv primeMod
      (.app .primeAux [.const (.nat 8), .const (.nat 6)]) (.const (.bool false)) :=
    eval_ground_two
      (Eval.appEval (cs := [ExConst.nat 8, ExConst.nat 5])
        (EvalArgs.cons Eval.const (EvalArgs.cons hpred6 EvalArgs.nil)) haux5)
      (by simp [primeMod, conjOfList])
  have haux7 : Eval exModEnv primeMod
      (.app .primeAux [.const (.nat 8), .const (.nat 7)]) (.const (.bool false)) :=
    eval_ground_two
      (Eval.appEval (cs := [ExConst.nat 8, ExConst.nat 6])
        (EvalArgs.cons Eval.const (EvalArgs.cons hpred7 EvalArgs.nil)) haux6)
      (by simp [primeMod, conjOfList])
  have hbody : Eval exModEnv primeMod
      (substExprMap (SubstMap.single .vn (.nat 8))
        (.app .primeAux [.var .vn, .app .pred [.var .vn]]))
      (.const (.bool false)) := by
    have heq : substExprMap (SubstMap.single ExVar.vn (.nat 8))
        (.app ExFun.primeAux [.var .vn, .app .pred [.var .vn]] : ExExpr) =
        .app .primeAux [.const (.nat 8), .app .pred [.const (.nat 8)]] := by simp
    rw [heq]
    exact Eval.appEval (cs := [ExConst.nat 8, ExConst.nat 7])
      (EvalArgs.cons Eval.const (EvalArgs.cons hpred8 EvalArgs.nil)) haux7
  exact eval_var_one hbody (by simp [primeMod, conjOfList])

/-- **Section 1 Query Example** (`main.tex`, lines 394–398):
querying `(fib(3) = v)^{/mf}` determines `v = 2`. -/
theorem example_sec1_fib_query (D : ExDecl) :
    Eval exModEnv D (.imp (.modQuery .fib [.const (.nat 3)] .vv .mf) (.var .vv))
      (.const (.nat 2)) := by
  have hts : ([.const (.nat 3)] : List (Term ExConst ExVar)) = Term.ofConsts [.nat 3] := by
    simp [Term.ofConsts_cons]
  rw [hts]
  exact eval_modQuery_var_iff.mpr ⟨fibMod, rfl, eval_fib_3⟩

private theorem eval_primefib_MI_of {k fk : ℕ} {b : Bool}
    (hfib : Eval exModEnv fibMod (.app .fib [.const (.nat k)]) (.const (.nat fk)))
    (hprime : Eval exModEnv primeMod (.app .prime [.const (.nat fk)]) (.const (.bool b))) :
    Eval exModEnv mwMIMod (.app .primefib [.const (.nat k)]) (.const (.bool b)) := by
  have hbody : Eval exModEnv mwMIMod
      (substExprMap (SubstMap.single .vn (.nat k))
        (.imp (.modImport .mf) (.imp (.modImport .mp) (.app .prime [.app .fib [.var .vn]]))))
      (.const (.bool b)) := by
    have heq : substExprMap (SubstMap.single ExVar.vn (.nat k))
        (.imp (.modImport ExMod.mf) (.imp (.modImport .mp)
          (.app ExFun.prime [.app .fib [.var .vn]])) : ExExpr) =
        .imp (.modImport .mf) (.imp (.modImport .mp)
          (.app .prime [.app .fib [.const (.nat k)]])) := by
      simp
    rw [heq]
    refine Eval.modImport_single (m := ExMod.mf) rfl
      (Eval.imp (Eval.modImport_single (m := ExMod.mp) rfl (Eval.imp ?_)))
    have hfib' : Eval exModEnv ((mwMIMod.conj fibMod).conj primeMod)
        (.app .fib [.const (.nat k)]) (.const (.nat fk)) :=
      eval_mono hfib
        (SubDefs.trans (SubDefs.conj_right mwMIMod fibMod) (SubDefs.conj_left _ primeMod))
    have hprime' : Eval exModEnv ((mwMIMod.conj fibMod).conj primeMod)
        (.app .prime [.const (.nat fk)]) (.const (.bool b)) :=
      eval_mono hprime (SubDefs.conj_right _ primeMod)
    exact Eval.appEval (cs := [ExConst.nat fk]) (EvalArgs.cons hfib' EvalArgs.nil) hprime'
  exact eval_var_one hbody (by simp [mwMIMod])

/-- **Section 3 Example 1 (DI + MI)** (`main.tex`, lines 454–463):
evaluating `primefib(3)` in `/mwMI` imports `/mf` and `/mp` and returns `true`. -/
theorem example_sec3_primefib_MI_3 :
    Eval exModEnv mwMIMod (.app .primefib [.const (.nat 3)]) (.const (.bool true)) :=
  eval_primefib_MI_of eval_fib_3 eval_prime_2

/-- Section 3 Example 1 on composite Fibonacci value `fib(6) = 8`: `primefib(6)` returns `false`. -/
theorem example_sec3_primefib_MI_6 :
    Eval exModEnv mwMIMod (.app .primefib [.const (.nat 6)]) (.const (.bool false)) :=
  eval_primefib_MI_of eval_fib_6 eval_prime_8

private theorem eval_primefib_MQ_of {k fk : ℕ} {b : Bool}
    (hfib : Eval exModEnv fibMod (.app .fib [.const (.nat k)]) (.const (.nat fk)))
    (hprime : Eval exModEnv primeMod (.app .prime [.const (.nat fk)]) (.const (.bool b))) :
    Eval exModEnv mwMQMod (.app .primefib [.const (.nat k)]) (.const (.bool b)) := by
  have hbody : Eval exModEnv mwMQMod
      (substExprMap (SubstMap.single .vn (.nat k))
        (.imp (.modQuery .fib [.var .vn] .vv .mf)
          (.imp (.modQuery .prime [.var .vv] .vw .mp) (.app .prime [.app .fib [.var .vn]]))))
      (.const (.bool b)) := by
    have heq : substExprMap (SubstMap.single ExVar.vn (.nat k))
        (.imp (.modQuery ExFun.fib [.var .vn] .vv ExMod.mf)
          (.imp (.modQuery .prime [.var .vv] .vw .mp)
            (.app .prime [.app .fib [.var .vn]])) : ExExpr) =
        .imp (.modQuery .fib [.const (.nat k)] .vv .mf)
          (.imp (.modQuery .prime [.var .vv] .vw .mp)
            (.app .prime [.app .fib [.const (.nat k)]])) := by
      simp [SubstMap.removeVars_apply]
    rw [heq]
    have hsubst1 : substExprVal ExVar.vv (.const (.nat fk))
        (.imp (.modQuery ExFun.prime [.var .vv] .vw ExMod.mp)
          (.app .prime [.app .fib [.const (.nat k)]]) : ExExpr) =
        some (.imp (.modQuery .prime [.const (.nat fk)] .vw .mp)
          (.app .prime [.app .fib [.const (.nat k)]])) := by
      simp [substExpr_eq_substExprMap]
    have hsubst2 : substExprVal ExVar.vw (.const (.bool b))
        (.app ExFun.prime [.app .fib [.const (.nat k)]] : ExExpr) =
        some (.app .prime [.app .fib [.const (.nat k)]]) := by
      simp [substExpr_eq_substExprMap]
    refine Eval.modQuery_single (m := ExMod.mf) (w := .const (.nat fk)) rfl
      (by simpa using hfib) hsubst1
      (Eval.imp (Eval.modQuery_single (m := ExMod.mp) (w := .const (.bool b)) rfl
        (by simpa using hprime) hsubst2 (Eval.imp ?_)))
    rw [Val.toExpr_const, Val.toExpr_const]
    have hfib' : Eval exModEnv
        ((mwMQMod.conj (.funcDef .fib [.const (.nat k)] (.const (.nat fk)))).conj
          (.funcDef .prime [.const (.nat fk)] (.const (.bool b))))
        (.app .fib [.const (.nat k)]) (.const (.nat fk)) :=
      eval_ground_one Eval.const (by simp)
    have hprime' : Eval exModEnv
        ((mwMQMod.conj (.funcDef .fib [.const (.nat k)] (.const (.nat fk)))).conj
          (.funcDef .prime [.const (.nat fk)] (.const (.bool b))))
        (.app .prime [.const (.nat fk)]) (.const (.bool b)) :=
      eval_ground_one Eval.const (by simp)
    exact Eval.appEval (cs := [ExConst.nat fk]) (EvalArgs.cons hfib' EvalArgs.nil) hprime'
  exact eval_var_one hbody (by simp [mwMQMod])

/-- **Section 3 Example 2 (DI + MQ, Module Weakening)** (`main.tex`, lines 469–477):
evaluating `primefib(3)` in `/mwMQ` adds only `fib(3) = 2` and `prime(2) = true`
(`v ↦ 2`, `w ↦ true`) and returns `true`. -/
theorem example_sec3_primefib_MQ_3 :
    Eval exModEnv mwMQMod (.app .primefib [.const (.nat 3)]) (.const (.bool true)) :=
  eval_primefib_MQ_of eval_fib_3 eval_prime_2

/-- Section 3 Example 2 on composite Fibonacci value `fib(6) = 8`: `primefib(6)` returns `false`. -/
theorem example_sec3_primefib_MQ_6 :
    Eval exModEnv mwMQMod (.app .primefib [.const (.nat 6)]) (.const (.bool false)) :=
  eval_primefib_MQ_of eval_fib_6 eval_prime_8

/-- **Concrete Memory-Footprint Savings** (`main.tex`, Abstract lines 327–328 & Section 3
lines 474–476): evaluating `primefib(3)` via MQ yields a program of `3` definitions
(`mwMQMod` + 2 ground consequences), strictly smaller than full MI import (`23` definitions). -/
theorem example_sec3_footprint_savings :
    (Decl.conj (Decl.conj mwMQMod (.funcDef .fib [.const (.nat 3)] (.const (.nat 2))))
      (.funcDef .prime [.const (.nat 2)] (.const (.bool true)))).defCount = 3 ∧
    (Decl.conj (Decl.conj mwMIMod fibMod) primeMod).defCount = 23 ∧
    (Decl.conj (Decl.conj mwMQMod (.funcDef .fib [.const (.nat 3)] (.const (.nat 2))))
      (.funcDef .prime [.const (.nat 2)] (.const (.bool true)))).defCount <
      (Decl.conj (Decl.conj mwMIMod fibMod) primeMod).defCount := by
  have h1 : (Decl.conj (Decl.conj mwMQMod (.funcDef .fib [.const (.nat 3)] (.const (.nat 2))))
      (.funcDef .prime [.const (.nat 2)] (.const (.bool true)))).defCount = 3 := by
    simp [mwMQMod]
  have h2 : (Decl.conj (Decl.conj mwMIMod fibMod) primeMod).defCount = 23 := by
    simp [mwMIMod, fibMod, primeMod, conjOfList]
  exact ⟨h1, h2, by omega⟩

/-- **Chained / Nested Module Queries** (`main.tex`, Section 4, line 600: "in rule (11),
a module that is queried could itself query other modules"): `/mOuter` queries `/mwMQ`,
which in turn queries `/mf` and `/mp`, returning `true`. -/
theorem example_sec4_nested_module_query :
    Eval exModEnv outerMod (.app .primefib [.const (.nat 3)]) (.const (.bool true)) := by
  have hbody : Eval exModEnv outerMod
      (substExprMap (SubstMap.single .vn (.nat 3))
        (.imp (.modQuery .primefib [.var .vn] .vv .mwMQ) (.var .vv)))
      (.const (.bool true)) := by
    have heq : substExprMap (SubstMap.single ExVar.vn (.nat 3))
        (.imp (.modQuery ExFun.primefib [.var .vn] .vv ExMod.mwMQ) (.var .vv) : ExExpr) =
        .imp (.modQuery .primefib [.const (.nat 3)] .vv .mwMQ) (.var .vv) := by
      simp [SubstMap.removeVars_apply]
    rw [heq]
    have hts : ([.const (.nat 3)] : List (Term ExConst ExVar)) = Term.ofConsts [.nat 3] := by
      simp [Term.ofConsts_cons]
    rw [hts]
    exact eval_modQuery_var_iff.mpr ⟨mwMQMod, rfl, example_sec3_primefib_MQ_3⟩
  exact eval_var_one hbody (by simp [outerMod])

/-- **Nested `→` vs Conjunction `∧` Separation for Dependent Queries**:
chaining `(fib(3) = v)^{/mf} → (prime(v) = w)^{/mp} → w` via nested `→` succeeds with `true`. -/
theorem example_sec4_nested_mq_succeeds (D : ExDecl) :
    Eval exModEnv D
      (.imp (.modQuery .fib [.const (.nat 3)] .vv .mf)
        (.imp (.modQuery .prime [.var .vv] .vw .mp) (.var .vw)))
      (.const (.bool true)) := by
  have hsubst : substExprVal ExVar.vv (.const (.nat 2))
      (.imp (.modQuery ExFun.prime [.var .vv] .vw ExMod.mp) (.var .vw) : ExExpr) =
      some (.imp (.modQuery .prime [.const (.nat 2)] .vw .mp) (.var .vw)) := by
    simp [substExpr_eq_substExprMap, SubstMap.removeVars_apply]
  refine Eval.modQuery_single (m := ExMod.mf) (w := .const (.nat 2)) rfl
    (by simpa using eval_fib_3) hsubst (Eval.imp ?_)
  have hts : ([.const (.nat 2)] : List (Term ExConst ExVar)) = Term.ofConsts [.nat 2] := by
    simp [Term.ofConsts_cons]
  rw [hts]
  exact eval_modQuery_var_iff.mpr ⟨primeMod, rfl, eval_prime_2⟩

/-- **Nested `→` vs Conjunction `∧` Separation (Negative Side)**:
placing the same dependent queries in a single conjunction
`((fib(3) = v)^{/mf} ∧ (prime(v) = w)^{/mp}) → w` has NO derivation in Definition 1, because
Rule (11) substitutes `v` only into `E = w` (not into `D₂ = (prime(v) = w)^{/mp}`), leaving
`prime(v)` with an unevaluable free variable `v`. -/
theorem example_sec4_conj_mq_fails (D : ExDecl) (K : Val ExConst) :
    ¬ Eval exModEnv D
      (.imp (.conj (.modQuery .fib [.const (.nat 3)] .vv .mf)
        (.modQuery .prime [.var .vv] .vw .mp)) (.var .vw)) K := by
  have h_no_resolved : ∀ (d₁ : ExDecl) (E : ExExpr),
      d₁.IsPure → E = .var .vw →
      ¬ Eval exModEnv D (.imp (.conj d₁ (.modQuery .prime [.var .vv] .vw .mp)) E) K := by
    intro d₁ E hp₁ hE heval
    subst hE
    generalize hExpr :
      (Expr.imp (.conj d₁ (.modQuery .prime [.var .vv] .vw .mp)) (.var .vw) : ExExpr) =
        E_all at heval
    cases heval with
    | top => cases hExpr
    | const => cases hExpr
    | appConst _ => cases hExpr
    | appEval _ _ => cases hExpr
    | imp he =>
      cases hExpr
      exact not_eval_var he
    | @modImport _ _ ctx _ _ _ _ _ =>
      injection hExpr with hdecl _
      cases ctx with
      | hole => rw [DeclCtx.fill_hole] at hdecl; cases hdecl
      | conjLeft ctx₁ right =>
        rw [DeclCtx.fill_conjLeft] at hdecl
        injection hdecl with hL _
        exact not_isPure_fill_modImport (hL ▸ hp₁)
      | conjRight left ctx₂ =>
        rw [DeclCtx.fill_conjRight] at hdecl
        injection hdecl with _ hR
        cases ctx₂ with
        | hole => rw [DeclCtx.fill_hole] at hR; cases hR
        | conjLeft _ _ => rw [DeclCtx.fill_conjLeft] at hR; cases hR
        | conjRight _ _ => rw [DeclCtx.fill_conjRight] at hR; cases hR
    | @modQuery _ _ ctx _ _ _ _ _ _ _ _ _ hq _ _ =>
      injection hExpr with hdecl _
      cases ctx with
      | hole => rw [DeclCtx.fill_hole] at hdecl; cases hdecl
      | conjLeft ctx₁ right =>
        rw [DeclCtx.fill_conjLeft] at hdecl
        injection hdecl with hL _
        exact not_isPure_fill_modQuery (hL ▸ hp₁)
      | conjRight left ctx₂ =>
        rw [DeclCtx.fill_conjRight] at hdecl
        injection hdecl with _ hR
        cases ctx₂ with
        | hole =>
          rw [DeclCtx.fill_hole] at hR
          injection hR with _ hts _ _
          subst hts
          have hvars := eval_app_terms_vars_eq_nil hq
          simp at hvars
        | conjLeft _ _ => rw [DeclCtx.fill_conjLeft] at hR; cases hR
        | conjRight _ _ => rw [DeclCtx.fill_conjRight] at hR; cases hR
  intro heval
  generalize hExpr :
    (Expr.imp (.conj (.modQuery .fib [.const (.nat 3)] .vv .mf)
      (.modQuery .prime [.var .vv] .vw .mp)) (.var .vw) : ExExpr) = E_all at heval
  cases heval with
  | top => cases hExpr
  | const => cases hExpr
  | appConst _ => cases hExpr
  | appEval _ _ => cases hExpr
  | imp he =>
    cases hExpr
    exact not_eval_var he
  | @modImport _ _ ctx _ _ _ _ _ =>
    injection hExpr with hdecl _
    cases ctx with
    | hole => rw [DeclCtx.fill_hole] at hdecl; cases hdecl
    | conjLeft ctx₁ right =>
      rw [DeclCtx.fill_conjLeft] at hdecl
      injection hdecl with hL _
      cases ctx₁ with
      | hole => rw [DeclCtx.fill_hole] at hL; cases hL
      | conjLeft _ _ => rw [DeclCtx.fill_conjLeft] at hL; cases hL
      | conjRight _ _ => rw [DeclCtx.fill_conjRight] at hL; cases hL
    | conjRight left ctx₂ =>
      rw [DeclCtx.fill_conjRight] at hdecl
      injection hdecl with _ hR
      cases ctx₂ with
      | hole => rw [DeclCtx.fill_hole] at hR; cases hR
      | conjLeft _ _ => rw [DeclCtx.fill_conjLeft] at hR; cases hR
      | conjRight _ _ => rw [DeclCtx.fill_conjRight] at hR; cases hR
  | @modQuery _ _ ctx _ _ _ _ w E_orig E' _ _ hq hsubst hcont =>
    injection hExpr with hdecl hbody
    cases ctx with
    | hole => rw [DeclCtx.fill_hole] at hdecl; cases hdecl
    | conjLeft ctx₁ right =>
      rw [DeclCtx.fill_conjLeft] at hdecl
      injection hdecl with hL hR
      cases ctx₁ with
      | hole =>
        rw [DeclCtx.fill_hole] at hL
        injection hL with hf hts hv hm
        subst hf; subst hts; subst hv; subst hm; subst hR; subst hbody
        have hE' : E' = .var .vw := by
          cases w with
          | const c =>
            simp only [substExprVal_const, Option.some.injEq] at hsubst
            rw [← hsubst]
            simp
          | top =>
            simp only [substExprVal_top, substExprTop_var, Option.some.injEq] at hsubst
            simpa using hsubst.symm
        rw [DeclCtx.fill_conjLeft, DeclCtx.fill_hole] at hcont
        exact h_no_resolved _ _ (Decl.IsPure.funcDef _ _ _) hE' hcont
      | conjLeft _ _ => rw [DeclCtx.fill_conjLeft] at hL; cases hL
      | conjRight _ _ => rw [DeclCtx.fill_conjRight] at hL; cases hL
    | conjRight left ctx₂ =>
      rw [DeclCtx.fill_conjRight] at hdecl
      injection hdecl with _ hR
      cases ctx₂ with
      | hole =>
        rw [DeclCtx.fill_hole] at hR
        injection hR with _ hts _ _
        subst hts
        have hvars := eval_app_terms_vars_eq_nil hq
        simp at hvars
      | conjLeft _ _ => rw [DeclCtx.fill_conjLeft] at hR; cases hR
      | conjRight _ _ => rw [DeclCtx.fill_conjRight] at hR; cases hR

/-- **Failure Semantics Witness 1** (`main.tex`, Section 4, line 602):
calling an undefined function `undef(3)` in `/mf` has no derivation. -/
theorem example_sec4_undef_fun_fails (K : Val ExConst) :
    ¬ Eval exModEnv fibMod (.app .undef [.const (.nat 3)]) K := by
  refine not_eval_app_of_not_defined ?_
  intro hmem
  obtain ⟨ts, E, hdef⟩ := Decl.mem_definedFuns_iff.mp hmem
  simp [fibMod, conjOfList] at hdef

/-- **Failure Semantics Witness 2** (`main.tex`, Section 4, line 602):
querying an undefined module `/mUndef` has no derivation. -/
theorem example_sec4_undef_mod_fails (D : ExDecl) (K : Val ExConst) :
    ¬ Eval exModEnv D (.imp (.modQuery .fib [.const (.nat 3)] .vv .mUndef) (.var .vv)) K :=
  not_eval_modQuery_var_of_none rfl

/-- **MI vs MQ Scope-Isolation Separation (MI Name Collision)**:
importing all of `/mClash` into `localHelperDecl` makes `helper(0)` ambiguous, deriving
both `99` and `10`. -/
theorem example_mi_name_clash_ambiguous :
    Eval exModEnv localHelperDecl (.imp (.modImport .mClash) (.app .helper [.const (.nat 0)]))
      (.const (.nat 99)) ∧
    Eval exModEnv localHelperDecl (.imp (.modImport .mClash) (.app .helper [.const (.nat 0)]))
      (.const (.nat 10)) := by
  constructor
  · refine Eval.modImport_single (m := ExMod.mClash) rfl (Eval.imp ?_)
    exact eval_ground_one Eval.const (by simp [localHelperDecl, clashMod])
  · refine Eval.modImport_single (m := ExMod.mClash) rfl (Eval.imp ?_)
    exact eval_ground_one Eval.const (by simp [localHelperDecl, clashMod])

/-- **MI vs MQ Scope-Isolation Separation (MQ Non-Interference)**:
querying `f(0)` from `/mClash` yields `10` in `/mClash`'s isolated scope and imports only
`f(0) = 10` into `localHelperDecl`, so `helper(0)` remains uniquely equal to `99`. -/
theorem example_mq_isolation_unique :
    Eval exModEnv clashMod (.app .fn [.const (.nat 0)]) (.const (.nat 10)) ∧
    ∀ K, Eval exModEnv (localHelperDecl.conj (.funcDef .fn [.const (.nat 0)] (.const (.nat 10))))
      (.app .helper [.const (.nat 0)]) K ↔ K = .const (.nat 99) := by
  have hclash : Eval exModEnv clashMod (.app .fn [.const (.nat 0)]) (.const (.nat 10)) :=
    eval_ground_one (eval_ground_one (h := .helper) (c := .nat 0) Eval.const (by simp [clashMod]))
      (by simp [clashMod])
  refine ⟨hclash, fun K ↦ ⟨?_, ?_⟩⟩
  · intro heval
    have hlocal : FunctionalDecl localHelperDecl := by
      refine FunctionalDecl.of_forall ?_
      intro h ts₁ E₁ ts₂ E₂ cs σ₁ σ₂ hm₁ hm₂ hma₁ hma₂
      simp only [localHelperDecl, Decl.defs_funcDef, List.mem_singleton, Prod.mk.injEq] at hm₁ hm₂
      obtain ⟨_, rfl, rfl⟩ := hm₁
      obtain ⟨_, rfl, rfl⟩ := hm₂
      have hσ := hma₁.unique hma₂
      rw [hσ]
    have hcore : CoreBodies localHelperDecl := by
      refine CoreBodies.of_forall ?_
      intro h ts E hm
      simp only [localHelperDecl, Decl.defs_funcDef, List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨_, _, rfl⟩ := hm
      exact Expr.IsCore.const (ExConst.nat 99)
    have h99 : Eval exModEnv
        (localHelperDecl.conj (.funcDef .fn [.const (.nat 0)] (.const (.nat 10))))
        (.app .helper [.const (.nat 0)]) (.const (.nat 99)) :=
      eval_ground_one Eval.const (by simp [localHelperDecl])
    have hfresh : ExFun.fn ∉ localHelperDecl.definedFuns := by
      intro hmem
      obtain ⟨ts, E, hdef⟩ := Decl.mem_definedFuns_iff.mp hmem
      simp [localHelperDecl] at hdef
    have hcoreE : (Expr.app ExFun.helper [.const (.nat 0)] : ExExpr).IsCore :=
      Expr.IsCore.app ExFun.helper (by
        intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        subst he
        exact Expr.IsCore.const _)
    have hts : ([.const (.nat 0)] : List (Term ExConst ExVar)) = Term.ofConsts [.nat 0] := by
      simp [Term.ofConsts_cons]
    have heval' : Eval exModEnv
        (localHelperDecl.conj (.funcDef .fn (Term.ofConsts [.nat 0]) (Val.const (.nat 10)).toExpr))
        (.app .helper [.const (.nat 0)]) K := by
      rw [← hts, Val.toExpr_const]
      exact heval
    have h99' : Eval exModEnv
        (localHelperDecl.conj (.funcDef .fn (Term.ofConsts [.nat 0]) (Val.const (.nat 10)).toExpr))
        (.app .helper [.const (.nat 0)]) (.const (.nat 99)) := by
      rw [← hts, Val.toExpr_const]
      exact h99
    exact eval_deterministic_conj_modQuery hlocal hcore hfresh hcoreE heval' h99'
  · rintro rfl
    exact eval_ground_one Eval.const (by simp [localHelperDecl])

/-- Embed a core `Expr` into `QExpr` without qualified calls. -/
def embedExpr : ExExpr → QExpr ExConst ExVar ExFun ExMod
  | .const c => .const c
  | .var x => .var x
  | .app h args => .app h (embedExprList args)
  | .imp d body => .imp (embedDecl d) (embedExpr body)
  | .top => .top
where
  /-- Embed a list of core `Expr`s into `QExpr`. -/
  embedExprList : List ExExpr → List (QExpr ExConst ExVar ExFun ExMod)
    | [] => []
    | e :: es => embedExpr e :: embedExprList es
  /-- Embed a core `Decl` into `QDecl`. -/
  embedDecl : ExDecl → QDecl ExConst ExVar ExFun ExMod
    | .modImport m => .modImport m
    | .funcDef f params body => .funcDef f params (embedExpr body)
    | .modQuery f args v m => .modQuery f args v m
    | .conj d₁ d₂ => .conj (embedDecl d₁) (embedDecl d₂)

/-- Qualified-name module environment corresponding to `exModEnv` on `/mf` and `/mp`. -/
def exQModEnv : QModEnv ExConst ExVar ExFun ExMod
  | .mf => some (embedExpr.embedDecl fibMod)
  | .mp => some (embedExpr.embedDecl primeMod)
  | _ => none

private theorem qbc_ground_one {M : QModEnv ExConst ExVar ExFun ExMod}
    {D : QDecl ExConst ExVar ExFun ExMod} {h : ExFun} {c : ExConst}
    {E : QExpr ExConst ExVar ExFun ExMod} {K : Val ExConst} (he : QEval M D E K) :
    QBc M (.funcDef h [.const c] E) D h [c] K := by
  have hts : ([.const c] : List (Term ExConst ExVar)) = Term.ofConsts [c] := by
    simp [Term.ofConsts_cons]
  rw [hts]
  exact QBc.groundDef he

private theorem qbc_ground_two {M : QModEnv ExConst ExVar ExFun ExMod}
    {D : QDecl ExConst ExVar ExFun ExMod} {h : ExFun} {c₁ c₂ : ExConst}
    {E : QExpr ExConst ExVar ExFun ExMod} {K : Val ExConst} (he : QEval M D E K) :
    QBc M (.funcDef h [.const c₁, .const c₂] E) D h [c₁, c₂] K := by
  have hts : ([.const c₁, .const c₂] : List (Term ExConst ExVar)) = Term.ofConsts [c₁, c₂] := by
    simp [Term.ofConsts_cons]
  rw [hts]
  exact QBc.groundDef he

/-- **Qualified-Name Example**: `mp.prime(mf.fib(3))` evaluates to `true` in `QEval`. -/
theorem example_qualified_primefib_3 (D : QDecl ExConst ExVar ExFun ExMod) :
    QEval exQModEnv D (.qapp .mp .prime [.qapp .mf .fib [.const (.nat 3)]])
      (.const (.bool true)) := by
  have hfib1 : QEval exQModEnv (embedExpr.embedDecl fibMod)
      (.app .fib [.const (.nat 1)]) (.const (.nat 1)) :=
    QEval.appConst (cs := [.nat 1]) (QBc.conjLeft (qbc_ground_one QEval.const))
  have hfib2 : QEval exQModEnv (embedExpr.embedDecl fibMod)
      (.app .fib [.const (.nat 2)]) (.const (.nat 1)) :=
    QEval.appConst (cs := [.nat 2]) (QBc.conjRight (QBc.conjLeft (qbc_ground_one QEval.const)))
  have hadd11 : QEval exQModEnv (embedExpr.embedDecl fibMod)
      (.app .add [.const (.nat 1), .const (.nat 1)]) (.const (.nat 2)) :=
    QEval.appConst (cs := [.nat 1, .nat 1])
      (QBc.conjRight (QBc.conjRight (QBc.conjRight (QBc.conjRight (QBc.conjRight
        (QBc.conjRight (QBc.conjLeft (qbc_ground_two QEval.const))))))))
  have hfib3 : QEval exQModEnv (embedExpr.embedDecl fibMod)
      (.app .fib [.const (.nat 3)]) (.const (.nat 2)) :=
    QEval.appConst (cs := [.nat 3])
      (QBc.conjRight (QBc.conjRight (QBc.conjLeft (qbc_ground_one
        (QEval.appEval (cs := [.nat 1, .nat 1])
          (QEvalArgs.cons hfib1 (QEvalArgs.cons hfib2 QEvalArgs.nil)) hadd11)))))
  have hpred2 : QEval exQModEnv (embedExpr.embedDecl primeMod)
      (.app .pred [.const (.nat 2)]) (.const (.nat 1)) :=
    QEval.appConst (cs := [.nat 2]) (QBc.conjRight (QBc.conjLeft (qbc_ground_one QEval.const)))
  have haux21 : QEval exQModEnv (embedExpr.embedDecl primeMod)
      (.app .primeAux [.const (.nat 2), .const (.nat 1)]) (.const (.bool true)) :=
    QEval.appConst (cs := [ExConst.nat 2, ExConst.nat 1])
      (QBc.conjRight (QBc.conjRight (QBc.conjRight (QBc.conjRight (QBc.conjRight
        (QBc.conjRight (QBc.conjRight (QBc.conjLeft
          (QBc.argPass (E := QExpr.const (.bool true)) (matchesParams_primeAux_base (.nat 2))
            (QBc.groundDef (by simpa only [substQExprMap_const] using QEval.const)))))))))))
  have hprime2 : QEval exQModEnv (embedExpr.embedDecl primeMod)
      (.app .prime [.const (.nat 2)]) (.const (.bool true)) :=
    QEval.appConst (cs := [ExConst.nat 2])
      (QBc.conjLeft (QBc.argPass (matchesParams_single_var ExVar.vn (ExConst.nat 2))
        (QBc.groundDef (by
          have hsub : substQExprMap (SubstMap.single ExVar.vn (.nat 2))
              (.app ExFun.primeAux [.var .vn, .app .pred [.var .vn]] :
                QExpr ExConst ExVar ExFun ExMod) =
              .app .primeAux [.const (.nat 2), .app .pred [.const (.nat 2)]] := by
            simp
          simp only [embedExpr, embedExpr.embedExprList]
          rw [hsub]
          exact QEval.appEval (cs := [ExConst.nat 2, ExConst.nat 1])
            (QEvalArgs.cons QEval.const (QEvalArgs.cons hpred2 QEvalArgs.nil)) haux21))))
  exact QEval.qapp (cs := [ExConst.nat 2])
    (QEvalArgs.cons (QEval.qapp (cs := [ExConst.nat 3])
      (QEvalArgs.cons QEval.const QEvalArgs.nil) rfl hfib3) QEvalArgs.nil)
    rfl hprime2

/-- **Compiled Qualified-Name Removal Example**: compiling `mp.prime(mf.fib(3))` via
`compileExpr` removes all qualified names and evaluates to `true` in core `Eval`. -/
theorem example_removed_qualified_primefib_3 (D : QDecl ExConst ExVar ExFun ExMod) :
    Eval (compileModEnv exQModEnv) (compileDecl D)
      (compileExpr (.qapp .mp .prime [.qapp .mf .fib [.const (.nat 3)]]))
      (.const (.bool true)) :=
  removeQualified_iff.mp (example_qualified_primefib_3 D)

private theorem isCore_fib_rec (a b : ℕ) :
    (Expr.app ExFun.add
      [.app .fib [.const (.nat a)], .app .fib [.const (.nat b)]] : ExExpr).IsCore := by
  refine Expr.IsCore.app ExFun.add ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;>
    exact Expr.IsCore.app ExFun.fib (by
      intro e' he'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
      subst he'
      exact Expr.IsCore.const _)

private theorem ground_body_eq {cs₁ cs₂ cs : List ExConst}
    {σ₁ σ₂ : SubstMap ExConst ExVar} {E₁ E₂ : ExExpr}
    (h₁ : MatchesParams (Term.ofConsts cs₁) cs σ₁)
    (h₂ : MatchesParams (Term.ofConsts cs₂) cs σ₂)
    (hE : cs₁ = cs₂ → E₁ = E₂) :
    substExprMap σ₁ E₁ = substExprMap σ₂ E₂ := by
  obtain ⟨rfl, rfl⟩ := matchesParams_ofConsts_iff.mp h₁
  obtain ⟨heq, rfl⟩ := matchesParams_ofConsts_iff.mp h₂
  simp only [substExprMap_empty]
  exact hE heq.symm

private theorem ground_body_eq_one {c₁ c₂ : ExConst} {cs : List ExConst}
    {σ₁ σ₂ : SubstMap ExConst ExVar} {E₁ E₂ : ExExpr}
    (h₁ : MatchesParams [.const c₁] cs σ₁)
    (h₂ : MatchesParams [.const c₂] cs σ₂)
    (hE : c₁ = c₂ → E₁ = E₂) :
    substExprMap σ₁ E₁ = substExprMap σ₂ E₂ := by
  have h1 : MatchesParams (Term.ofConsts [c₁]) cs σ₁ := by simpa [Term.ofConsts_cons] using h₁
  have h2 : MatchesParams (Term.ofConsts [c₂]) cs σ₂ := by simpa [Term.ofConsts_cons] using h₂
  exact ground_body_eq h1 h2 (fun heq ↦ hE (List.cons.inj heq).1)

private theorem ground_body_eq_two {a₁ b₁ a₂ b₂ : ExConst} {cs : List ExConst}
    {σ₁ σ₂ : SubstMap ExConst ExVar} {E₁ E₂ : ExExpr}
    (h₁ : MatchesParams [.const a₁, .const b₁] cs σ₁)
    (h₂ : MatchesParams [.const a₂, .const b₂] cs σ₂)
    (hE : a₁ = a₂ → b₁ = b₂ → E₁ = E₂) :
    substExprMap σ₁ E₁ = substExprMap σ₂ E₂ := by
  have h1 : MatchesParams (Term.ofConsts [a₁, b₁]) cs σ₁ := by simpa [Term.ofConsts_cons] using h₁
  have h2 : MatchesParams (Term.ofConsts [a₂, b₂]) cs σ₂ := by simpa [Term.ofConsts_cons] using h₂
  exact ground_body_eq h1 h2 (fun heq ↦
    let ⟨ha, hrest⟩ := List.cons.inj heq
    hE ha (List.cons.inj hrest).1)

/-- **Joint Non-Vacuity Witness 1**: `fibMod` is a non-degenerate (10-definition) functional
program with core `REC` bodies on which `eval_deterministic_of_functional` applies. -/
theorem nonvacuity_functional_fibMod :
    FunctionalDecl fibMod ∧ CoreBodies fibMod ∧ fibMod.defCount = 10 := by
  have hcore : CoreBodies fibMod := by
    refine CoreBodies.of_forall ?_
    intro h ts E hm
    simp only [fibMod, conjOfList, Decl.defs_conj, Decl.defs_funcDef,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hm
    rcases hm with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ |
      ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact Expr.IsCore.const _
    · exact Expr.IsCore.const _
    · exact isCore_fib_rec 1 2
    · exact isCore_fib_rec 2 3
    · exact isCore_fib_rec 3 4
    · exact isCore_fib_rec 4 5
    · exact Expr.IsCore.const _
    · exact Expr.IsCore.const _
    · exact Expr.IsCore.const _
    · exact Expr.IsCore.const _
  have hfunc : FunctionalDecl fibMod := by
    refine FunctionalDecl.of_forall ?_
    intro h ts₁ E₁ ts₂ E₂ cs σ₁ σ₂ hm₁ hm₂ hma₁ hma₂
    simp only [fibMod, conjOfList, Decl.defs_conj, Decl.defs_funcDef,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hm₁ hm₂
    rcases hm₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases hm₂ with ⟨hh, rfl, rfl⟩ | ⟨hh, rfl, rfl⟩ | ⟨hh, rfl, rfl⟩ | ⟨hh, rfl, rfl⟩ |
      ⟨hh, rfl, rfl⟩ | ⟨hh, rfl, rfl⟩ | ⟨hh, rfl, rfl⟩ | ⟨hh, rfl, rfl⟩ |
      ⟨hh, rfl, rfl⟩ | ⟨hh, rfl, rfl⟩ <;>
    first
    | (exfalso; cases hh; done)
    | exact ground_body_eq_one hma₁ hma₂ (fun _ ↦ rfl)
    | exact ground_body_eq_one hma₁ hma₂ (fun h ↦ by cases h)
    | exact ground_body_eq_two hma₁ hma₂ (fun _ _ ↦ rfl)
    | exact ground_body_eq_two hma₁ hma₂ (fun h₁ h₂ ↦ by first | (cases h₁; done) | cases h₂)
  exact ⟨hfunc, hcore, by simp [fibMod, conjOfList]⟩

/-- **Joint Non-Vacuity Witness 2**: `Subsumed` is inhabited on the intended module-weakening
pair `(mwMQMod ∧ (fib(3) = 2), mwMQMod ∧ fibMod)`. -/
theorem nonvacuity_subsumed_fibMod :
    Subsumed exModEnv
      (mwMQMod.conj (.funcDef .fib [.const (.nat 3)] (.const (.nat 2))))
      (mwMQMod.conj fibMod) := by
  refine Subsumed.of_forall ?_
  intro g ts E₀ hm
  simp only [Decl.defs_conj, Decl.defs_funcDef, List.mem_append, List.mem_singleton,
    Prod.mk.injEq] at hm
  rcases hm with hL | ⟨rfl, rfl, rfl⟩
  · exact Or.inl (by rw [Decl.defs_conj]; exact List.mem_append_left _ hL)
  · exact Or.inr ⟨[.nat 3], .const (.nat 2), by simp [Term.ofConsts_cons],
      by simp [Val.toExpr_const], eval_mono eval_fib_3 (SubDefs.conj_right mwMQMod fibMod)⟩

/-- **Joint Non-Vacuity Witness 3**: `EvalTwoPhase` (two-phase MI/MQ preprocessing semantics)
is inhabited on Section 1's Fibonacci query `(fib(3) = v)^{/mf} → v`. -/
theorem nonvacuity_evalTwoPhase_mq :
    EvalTwoPhase exModEnv mwMQMod
      (.imp (.modQuery .fib [.const (.nat 3)] .vv .mf) (.var .vv)) (.const (.nat 2)) := by
  have hpre : PreprocessDecl exModEnv
      (.modQuery .fib [.const (.nat 3)] .vv .mf) (.var .vv)
      (.funcDef .fib [.const (.nat 3)] (.const (.nat 2))) (.const (.nat 2)) := by
    have hstep := PreprocessDecl.modQuery (M := exModEnv) (ctx := .hole)
      (f := ExFun.fib) (ts := [.const (ExConst.nat 3)]) (v := ExVar.vv) (m := ExMod.mf)
      (w := .const (ExConst.nat 2)) (E := .var ExVar.vv) rfl
      (by simpa using eval_fib_3) (substExprVal_var_self ExVar.vv (.const (ExConst.nat 2)))
      (PreprocessDecl.pure (by rw [DeclCtx.fill_hole]; exact Decl.IsPure.funcDef _ _ _))
    simpa only [DeclCtx.fill_hole, Val.toExpr_const] using hstep
  exact EvalTwoPhase.imp hpre EvalTwoPhase.const

end Papers.arxiv_2210_03413
