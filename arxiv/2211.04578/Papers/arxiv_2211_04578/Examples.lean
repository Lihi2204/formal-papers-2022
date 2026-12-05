module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Allen Alexander,
   "Formal differential variables and an abstract chain rule", arXiv:2211.04578,
   https://arxiv.org/abs/2211.04578, ACMS Conference Proceedings 2022.
   Original paper copyright (c) 2022 Samuel Allen Alexander, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated, repaired where necessary, and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md.
-/

public import Papers.arxiv_2211_04578.FaaDiBruno

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Worked Differential Examples and Finite Calculus Chain Rule

This module formalizes the elementary worked differential calculations and finite-calculus
application from Sections 1, 2, and 4 of Samuel Allen Alexander, *Formal differential variables and
an abstract chain rule* (`arXiv:2211.04578`, `faa.tex:53-205`, `faa.tex:302-336`).

## Main declarations

- `Papers.arxiv_2211_04578.Term.example_product_rule`,
  `Papers.arxiv_2211_04578.Term.example_x_dx`: Section 1 product rule $d(uv) \equiv v\,du + u\,dv$
  and $d(x\,dx) \equiv dx\,dx + x\,d^2 x$.
- `Papers.arxiv_2211_04578.Term.example_dd_x_sq`,
  `Papers.arxiv_2211_04578.Term.example_dd_exp`,
  `Papers.arxiv_2211_04578.Term.example_dd_f`: Section 2 second differentials.
- `Papers.arxiv_2211_04578.Term.example_dd_exp_sq`,
  `Papers.arxiv_2211_04578.Term.iteratedDeriv_two_exp_sq`: Section 2 computation of $(e^{x^2})''$
  via `iterated_abstract_chain_rule`.
- `Papers.arxiv_2211_04578.finiteDiff`, `Papers.arxiv_2211_04578.finiteDiff_eq_shift`,
  `Papers.arxiv_2211_04578.finiteDiff_comp`, `Papers.arxiv_2211_04578.Term.finiteDiffTerm`,
  `Papers.arxiv_2211_04578.Term.finiteDiffSubstMap`,
  `Papers.arxiv_2211_04578.Term.finiteDiffTerm_subst`: Section 4 finite-calculus chain rule
  $\Delta f(g(x)) = f(g(x) + \Delta g(x)) - f(g(x))$, formal syntactic treatment
  $\Delta(T[v \mapsto U, dv \mapsto \Delta U])$, and distinction between literal constant symbols
  $\overline{1}$ and $\Delta x$.
-/

public section

namespace Papers.arxiv_2211_04578

namespace Term

section ElementaryExamples

/-- Product rule on variables: $\mathbf{d}(uv) \equiv v\,du + u\,dv$. -/
theorem example_product_rule (u v : Var) :
    (mul (.var u) (.var v)).totalDiff ≡ₜ
      add (mul (.var v) (.var u.diff)) (mul (.var u) (.var v.diff)) := by
  refine (totalDiff_mul (everywhereTotalDiff_var u) (everywhereTotalDiff_var v)).trans ?_
  refine SemanticEquiv.add_congr ?_ ?_
  · exact (SemanticEquiv.mul_congr (totalDiff_var u) (.refl _)).trans
      (SemanticEquiv.mul_comm (.var u.diff) (.var v))
  · exact SemanticEquiv.mul_congr (.refl _) (totalDiff_var v)

/-- Differential of $x\,dx$: $\mathbf{d}(x\,dx) \equiv dx\,dx + x\,d^2 x$. -/
theorem example_x_dx (x : Var) :
    (mul (.var x) (.var x.diff)).totalDiff ≡ₜ
      add (mul (.var x.diff) (.var x.diff)) (mul (.var x) (.var x.diff.diff)) :=
  example_product_rule x x.diff

/-- First differential of $v^2$: $\mathbf{d}(v^2) \equiv 2v\,dv$. -/
theorem example_d_x_sq (v : Var) :
    (app1 (fun x : ℝ ↦ x ^ 2) (.var v)).totalDiff ≡ₜ
      mul (mul (.const 2) (.var v)) (.var v.diff) := by
  have hf : ∀ s : Assignment, DifferentiableAt ℝ (fun x : ℝ ↦ x ^ 2) ((var v).eval s) :=
    fun _ ↦ differentiableAt_id.pow 2
  have hd : deriv (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ 2 * x := by
    ext x
    simp
  have h1 := (totalDiff_app1 hf (everywhereTotalDiff_var v)).trans
    (SemanticEquiv.mul_congr (.refl _) (totalDiff_var v))
  intro s
  rw [h1 s]
  simp [hd, mul_assoc]

/-- Second differential of $v^2$: $\mathbf{d}^2(v^2) \equiv 2\,dv\,dv + 2v\,d^2 v$. -/
theorem example_dd_x_sq (v : Var) :
    (app1 (fun x : ℝ ↦ x ^ 2) (.var v)).iteratedTotalDiff 2 ≡ₜ
      add (mul (mul (.const 2) (.var v.diff)) (.var v.diff))
        (mul (mul (.const 2) (.var v)) (.var v.diff.diff)) := by
  have hc := SemanticEquiv.totalDiff_congr (example_d_x_sq v)
  have het : (mul (.const 2) (.var v)).EverywhereTotalDiff :=
    everywhereTotalDiff_mul (everywhereTotalDiff_const 2) (everywhereTotalDiff_var v)
  have hm := totalDiff_mul het (everywhereTotalDiff_var v.diff)
  have hmul_left : (mul (.const 2) (.var v)).totalDiff ≡ₜ mul (.const 2) (.var v.diff) := by
    have hmul := totalDiff_mul (everywhereTotalDiff_const 2) (everywhereTotalDiff_var v)
    intro s
    rw [hmul s]
    simp [totalDiff_const, totalDiff_var v s]
  rw [iteratedTotalDiff_succ, iteratedTotalDiff_one]
  refine hc.trans (hm.trans (SemanticEquiv.add_congr ?_ ?_))
  · exact SemanticEquiv.mul_congr hmul_left (.refl _)
  · exact SemanticEquiv.mul_congr (.refl _) (totalDiff_var v.diff)

/-- First differential of $e^v$: $\mathbf{d}(e^v) \equiv e^v\,dv$. -/
theorem example_d_exp (v : Var) :
    (app1 Real.exp (.var v)).totalDiff ≡ₜ mul (app1 Real.exp (.var v)) (.var v.diff) := by
  have hf : ∀ s : Assignment, DifferentiableAt ℝ Real.exp ((var v).eval s) :=
    fun _ ↦ Real.differentiableAt_exp
  have h1 := (totalDiff_app1 hf (everywhereTotalDiff_var v)).trans
    (SemanticEquiv.mul_congr (.refl _) (totalDiff_var v))
  intro s
  rw [h1 s]
  simp [Real.deriv_exp]

/-- Second differential of $e^v$: $\mathbf{d}^2(e^v) \equiv e^v\,dv\,dv + e^v\,d^2 v$. -/
theorem example_dd_exp (v : Var) :
    (app1 Real.exp (.var v)).iteratedTotalDiff 2 ≡ₜ
      add (mul (mul (app1 Real.exp (.var v)) (.var v.diff)) (.var v.diff))
        (mul (app1 Real.exp (.var v)) (.var v.diff.diff)) := by
  have hc := SemanticEquiv.totalDiff_congr (example_d_exp v)
  have hexp_etd : (app1 Real.exp (.var v)).EverywhereTotalDiff :=
    (isSmoothTerm_app1 Real.contDiff_exp (isSmoothTerm_var v)).stronglyDiff.everywhereTotalDiff
  have hm := totalDiff_mul hexp_etd (everywhereTotalDiff_var v.diff)
  rw [iteratedTotalDiff_succ, iteratedTotalDiff_one]
  refine hc.trans (hm.trans (SemanticEquiv.add_congr ?_ ?_))
  · exact SemanticEquiv.mul_congr (example_d_exp v) (.refl _)
  · exact SemanticEquiv.mul_congr (.refl _) (totalDiff_var v.diff)

/-- First differential of $f(v)$ for differentiable $f : \mathbb{R} \to \mathbb{R}$:
$\mathbf{d}(f(v)) \equiv f'(v)\,dv$. -/
theorem example_d_f {f : ℝ → ℝ} (hf : Differentiable ℝ f) (v : Var) :
    (app1 f (.var v)).totalDiff ≡ₜ mul (app1 (deriv f) (.var v)) (.var v.diff) :=
  (totalDiff_app1 (fun _ ↦ hf.differentiableAt) (everywhereTotalDiff_var v)).trans
    (SemanticEquiv.mul_congr (.refl _) (totalDiff_var v))

/-- Second differential of $f(v)$:
$\mathbf{d}^2(f(v)) \equiv f''(v)\,dv\,dv + f'(v)\,d^2 v$. -/
theorem example_dd_f {f : ℝ → ℝ} (hf1 : Differentiable ℝ f) (hf2 : Differentiable ℝ (deriv f))
    (v : Var) :
    (app1 f (.var v)).iteratedTotalDiff 2 ≡ₜ
      add (mul (mul (app1 (iteratedDeriv 2 f) (.var v)) (.var v.diff)) (.var v.diff))
        (mul (app1 (deriv f) (.var v)) (.var v.diff.diff)) := by
  have hc := SemanticEquiv.totalDiff_congr (example_d_f hf1 v)
  have hf'_etd : (app1 (deriv f) (.var v)).EverywhereTotalDiff := by
    intro w s
    rw [app1_def]
    exact (partialDeriv_app_equiv_wrt Nat.zero_lt_one (fun r ↦ deriv f (r 0)) (fun _ ↦ .var v) w
      (fun _ ↦ everywhereDiffWrt_var v w)
      (fun t ↦ hf2.differentiableAt.comp _ (differentiableAt_apply 0 _))).1 s
  have hm := totalDiff_mul hf'_etd (everywhereTotalDiff_var v.diff)
  have hiter : iteratedDeriv 2 f = deriv (deriv f) := by
    ext x
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [iteratedTotalDiff_succ, iteratedTotalDiff_one]
  refine hc.trans (hm.trans (SemanticEquiv.add_congr ?_ ?_))
  · refine SemanticEquiv.mul_congr ?_ (.refl _)
    rw [hiter]
    exact example_d_f hf2 v
  · exact SemanticEquiv.mul_congr (.refl _) (totalDiff_var v.diff)

/-- Computation of $\mathbf{d}^2(e^{v^2})$ via `iterated_abstract_chain_rule`:
$\mathbf{d}^2(e^{v^2}) \equiv (4v^2 + 2)e^{v^2}\,dv\,dv + 2v e^{v^2}\,d^2 v$. -/
theorem example_dd_exp_sq {v : Var} (hv : v.isPrecalc) :
    (app1 (fun x : ℝ ↦ Real.exp (x ^ 2)) (.var v)).iteratedTotalDiff 2 ≡ₜ
      add
        (mul
          (mul (mul (app1 (fun x : ℝ ↦ 4 * x ^ 2 + 2) (.var v))
            (app1 (fun x : ℝ ↦ Real.exp (x ^ 2)) (.var v))) (.var v.diff))
          (.var v.diff))
        (mul
          (mul (mul (.const 2) (.var v)) (app1 (fun x : ℝ ↦ Real.exp (x ^ 2)) (.var v)))
          (.var v.diff.diff)) := by
  let T : Term := app1 Real.exp (.var v)
  let U : Term := app1 (fun x : ℝ ↦ x ^ 2) (.var v)
  have hT_smooth : T.IsSmoothTerm := isSmoothTerm_app1 Real.contDiff_exp (isSmoothTerm_var v)
  have hU_smooth : U.IsSmoothTerm :=
    isSmoothTerm_app1 (contDiff_id.pow 2) (isSmoothTerm_var v)
  have hT : ∀ l < 2, (T.iteratedTotalDiff l).StronglyDiff :=
    fun l _ ↦ (hT_smooth.iteratedTotalDiff l).2
  have hU : ∀ k : ℕ, (U.iteratedTotalDiff k).StronglyDiff :=
    fun k ↦ (hU_smooth.iteratedTotalDiff k).2
  have hsub_eq : T.diffSubst v U ≡ₜ app1 (fun x : ℝ ↦ Real.exp (x ^ 2)) (.var v) := by
    intro s
    simp [T, U, hv]
  have hchain := iterated_abstract_chain_rule hv hU (k := 2) hT
  have hdd := SemanticEquiv.diffSubst (example_dd_exp v) v U
  have hstep : (app1 (fun x : ℝ ↦ Real.exp (x ^ 2)) (.var v)).iteratedTotalDiff 2 ≡ₜ
      (add (mul (mul T (.var v.diff)) (.var v.diff))
        (mul T (.var v.diff.diff))).diffSubst v U :=
    (SemanticEquiv.iteratedTotalDiff_congr 2 hsub_eq.symm).trans (hchain.trans hdd)
  have hdU : U.totalDiff ≡ₜ mul (mul (.const 2) (.var v)) (.var v.diff) := example_d_x_sq v
  have hddU : U.iteratedTotalDiff 2 ≡ₜ
      add (mul (mul (.const 2) (.var v.diff)) (.var v.diff))
        (mul (mul (.const 2) (.var v)) (.var v.diff.diff)) :=
    example_dd_x_sq v
  intro s
  rw [hstep s]
  have hd1 : diffSubstMap v U v.diff = U.iteratedTotalDiff 1 := diffSubstMap_dPow hv U 1
  have hd2 : diffSubstMap v U v.diff.diff = U.iteratedTotalDiff 2 := diffSubstMap_dPow hv U 2
  simp only [T, diffSubst_add, diffSubst_mul, diffSubst_app1, diffSubst_var,
    diffSubstMap_self hv U, hd1, hd2, eval_add, eval_mul, eval_app1, eval_const, eval_var,
    iteratedTotalDiff_one, hdU s, hddU s]
  simp only [U, eval_app1, eval_var]
  ring

/-- Extracting $(e^{x^2})'' = (4x^2 + 2)e^{x^2}$ as the $dx\,dx$-coefficient of
$\mathbf{d}^2(e^{x^2})$. -/
theorem iteratedDeriv_two_exp_sq (x : ℝ) :
    iteratedDeriv 2 (fun t : ℝ ↦ Real.exp (t ^ 2)) x = (4 * x ^ 2 + 2) * Real.exp (x ^ 2) := by
  let v : Var := .precalc 0
  let s : Assignment := fun w ↦ if w = v then x else if w = v.diff then 1 else 0
  have hf : ContDiff ℝ ⊤ (fun t : ℝ ↦ Real.exp (t ^ 2)) :=
    Real.contDiff_exp.comp (contDiff_id.pow 2)
  have hf1 : Differentiable ℝ (fun t : ℝ ↦ Real.exp (t ^ 2)) := hf.differentiable (by simp)
  have hf2 : Differentiable ℝ (deriv (fun t : ℝ ↦ Real.exp (t ^ 2))) := by
    rw [show deriv (fun t : ℝ ↦ Real.exp (t ^ 2)) =
        iteratedDeriv 1 (fun t : ℝ ↦ Real.exp (t ^ 2)) from
      funext fun t ↦ by rw [iteratedDeriv_one]]
    exact hf.differentiable_iteratedDeriv 1 (by simp)
  have h1 := example_dd_f hf1 hf2 v s
  have h2 := example_dd_exp_sq (v := v) (Var.isPrecalc_precalc 0) s
  have hdiff_ne : v.diff ≠ v := fun h ↦ by
    have := congrArg Var.order h
    simp at this
  have hddiff_ne : v.diff.diff ≠ v := fun h ↦ by
    have := congrArg Var.order h
    simp at this
    omega
  have hddiff_ne_diff : v.diff.diff ≠ v.diff := fun h ↦ by
    have := congrArg Var.order h
    simp at this
  have hs0 : s v = x := by simp [s]
  have hs1 : s v.diff = 1 := by simp [s, hdiff_ne]
  have hs2 : s v.diff.diff = 0 := by simp [s, hddiff_ne, hddiff_ne_diff]
  have heq := h1.symm.trans h2
  simp only [eval_add, eval_mul, eval_app1, eval_var, eval_const, hs0, hs1, hs2] at heq
  linarith

end ElementaryExamples

end Term

section FiniteCalculus

/-- Forward finite-difference operator $\Delta f(x) = f(x + 1) - f(x)$. -/
def finiteDiff (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f (x + 1) - f x

lemma finiteDiff_def (f : ℝ → ℝ) (x : ℝ) : finiteDiff f x = f (x + 1) - f x := by
  rw [finiteDiff]

/-- Finite difference of the identity function is identically $1$: $\Delta x = 1$. -/
@[simp]
theorem finiteDiff_id (x : ℝ) : finiteDiff id x = 1 := by
  simp [finiteDiff_def]

/-- Equivalent form $\Delta f(x) = f(x + \Delta x) - f(x)$. -/
theorem finiteDiff_eq_shift (f : ℝ → ℝ) (x : ℝ) :
    finiteDiff f x = f (x + finiteDiff id x) - f x := by
  simp [finiteDiff_def]

/-- Finite-calculus chain rule on functions:
$\Delta(f \circ g)(x) = f(g(x) + \Delta g(x)) - f(g(x))$. -/
theorem finiteDiff_comp (f g : ℝ → ℝ) (x : ℝ) :
    finiteDiff (f ∘ g) x = f (g x + finiteDiff g x) - f (g x) := by
  simp only [finiteDiff_def, Function.comp_apply]
  ring_nf

end FiniteCalculus

namespace Term

/-- Formal term shift replacing every occurrence of `v` by `v + dv`. -/
def shiftTerm (v : Var) (T : Term) : Term :=
  T.subst fun w ↦ if w = v then add (.var v) (.var v.diff) else .var w

/-- Formal syntactic finite-difference operator $\Delta_{\mathrm{term}} T = T(v + dv) - T(v)$. -/
def finiteDiffTerm (v : Var) (T : Term) : Term :=
  add (shiftTerm v T) (mul (.const (-1)) T)

/-- Finite-calculus substitution map $\llbracket v \mid U \rrbracket$ sending $v \mapsto U$,
$dv \mapsto \Delta_{\mathrm{term}}(U)$, and every other variable $w$ to $w$. -/
def finiteDiffSubstMap (v : Var) (U : Term) (w : Var) : Term :=
  if w = v then U else if w = v.diff then finiteDiffTerm v U else .var w

@[simp]
lemma eval_shiftTerm (v : Var) (T : Term) (s : Assignment) :
    (shiftTerm v T).eval s = T.eval (Function.update s v (s v + s v.diff)) := by
  rw [shiftTerm, eval_subst]
  refine T.eval_eq_of_eqOn_fv fun w _ ↦ ?_
  by_cases hw : w = v
  · subst hw
    simp
  · simp [hw]

@[simp]
theorem eval_finiteDiffTerm (v : Var) (T : Term) (s : Assignment) :
    (finiteDiffTerm v T).eval s =
      T.eval (Function.update s v (s v + s v.diff)) - T.eval s := by
  simp [finiteDiffTerm, sub_eq_add_neg]

/-- Evaluation of `finiteDiffTerm v (app1 f (.var v))` under any assignment with `s v.diff = 1`
equals `finiteDiff f (s v)`. -/
theorem eval_finiteDiffTerm_app1 {f : ℝ → ℝ} {v : Var} {s : Assignment} (hs : s v.diff = 1) :
    (finiteDiffTerm v (app1 f (.var v))).eval s = finiteDiff f (s v) := by
  simp [hs, finiteDiff_def]

/-- Formal syntactic finite-calculus chain rule:
for any term $T$ with $dv \notin \mathrm{FV}(T)$ and any term $U$,
$\Delta_{\mathrm{term}}(T\llbracket v \mid U \rrbracket) \equiv
(\Delta_{\mathrm{term}} T)\llbracket v \mid U \rrbracket$. -/
theorem finiteDiffTerm_subst {v : Var} (T U : Term) (hv : v.diff ∉ T.fv) :
    finiteDiffTerm v (T.subst (finiteDiffSubstMap v U)) ≡ₜ
      (finiteDiffTerm v T).subst (finiteDiffSubstMap v U) := by
  intro s
  have hdiff_ne : v.diff ≠ v := fun h ↦ by
    have := congrArg Var.order h
    simp at this
  have hsub1 : (T.subst (finiteDiffSubstMap v U)).eval (Function.update s v (s v + s v.diff)) =
      T.eval (Function.update s v (U.eval (Function.update s v (s v + s v.diff)))) := by
    rw [eval_subst]
    refine T.eval_eq_of_eqOn_fv fun w hw ↦ ?_
    have hwd : w ≠ v.diff := fun heq ↦ hv (heq ▸ hw)
    by_cases hwv : w = v
    · subst hwv
      simp [finiteDiffSubstMap]
    · simp [finiteDiffSubstMap, hwv, hwd]
  have hsub2 : (T.subst (finiteDiffSubstMap v U)).eval s =
      T.eval (Function.update s v (U.eval s)) := by
    rw [eval_subst]
    refine T.eval_eq_of_eqOn_fv fun w hw ↦ ?_
    have hwd : w ≠ v.diff := fun heq ↦ hv (heq ▸ hw)
    by_cases hwv : w = v
    · subst hwv
      simp [finiteDiffSubstMap]
    · simp [finiteDiffSubstMap, hwv, hwd]
  have hsub3 : ((shiftTerm v T).subst (finiteDiffSubstMap v U)).eval s =
      T.eval (Function.update s v (U.eval (Function.update s v (s v + s v.diff)))) := by
    rw [eval_subst, eval_shiftTerm]
    refine T.eval_eq_of_eqOn_fv fun w hw ↦ ?_
    have hwd : w ≠ v.diff := fun heq ↦ hv (heq ▸ hw)
    by_cases hwv : w = v
    · subst hwv
      simp [finiteDiffSubstMap, hdiff_ne]
    · simp [finiteDiffSubstMap, hwv, hwd]
  simp only [finiteDiffTerm, eval_add, eval_mul, eval_const, subst_add, subst_mul, subst_const,
    eval_shiftTerm]
  rw [hsub1, hsub2, hsub3]

/-- Concrete check of formal finite-calculus substitution: $\llbracket x \mid U \rrbracket$
sends $1 / (1 + x^2)$ to $1 / (1 + U^2)$, rather than conflating the literal constant symbol
$\overline{1}$ with $\Delta x$. -/
theorem finiteDiff_const_one_vs_diffVar_example (v : Var) (U : Term) :
    let invOneAddSq : Term :=
      app2 (fun num den ↦ num / den) (.const 1) (add (.const 1) (mul (.var v) (.var v)))
    let conflatedTerm : Term :=
      app2 (fun num den ↦ num / den) (.var v.diff) (add (.var v.diff) (mul (.var v) (.var v)))
    (invOneAddSq.subst (finiteDiffSubstMap v U)) ≡ₜ
      app2 (fun num den ↦ num / den) (.const 1) (add (.const 1) (mul U U)) ∧
      ∃ (g : Term) (s : Assignment),
        g = mul (.const 2) (.var v) ∧ s v = 1 ∧ s v.diff = 1 ∧
        (invOneAddSq.subst (finiteDiffSubstMap v g)).eval s ≠
          (conflatedTerm.subst (finiteDiffSubstMap v g)).eval s := by
  intro invOneAddSq conflatedTerm
  have hdiff_ne : v.diff ≠ v := fun h ↦ by
    have := congrArg Var.order h
    simp at this
  refine ⟨fun s ↦ ?_, mul (.const 2) (.var v),
    fun w ↦ if w = v then 1 else if w = v.diff then 1 else 0, rfl, by simp,
    by simp [hdiff_ne], ?_⟩
  · simp [invOneAddSq, finiteDiffSubstMap]
  · simp [invOneAddSq, conflatedTerm, finiteDiffSubstMap, hdiff_ne]
    norm_num

end Term

end Papers.arxiv_2211_04578
