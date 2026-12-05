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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2211_04578.ChainRule

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring

/-!
# Third-Order Multivariable Differential Example

This module formalizes the third-order multivariable differential example $\mathbf{d}^3 \sin(xy)$
from Section 2 of Samuel Allen Alexander, *Formal differential variables and an abstract chain rule*
(`arXiv:2211.04578`, `faa.tex:208-231`).

## Main declarations

- `Papers.arxiv_2211_04578.Term.example_d3_sin_var`: third total differential of $\sin(v)$.
- `Papers.arxiv_2211_04578.Term.example_d3_sin_xy`,
  `Papers.arxiv_2211_04578.Term.example_d3_sin_xy_coefficients`: third-order identity
  $\mathbf{d}^3(\sin(xy)) \equiv (\mathbf{d}^3 \sin x)[x|xy]$ and verification of its $dx^3$,
  $dy^3$, and $dx\,dy^2$ coefficients against the corresponding third partial derivatives.
-/

public section

namespace Papers.arxiv_2211_04578

namespace Term

/-- Third total differential of $\sin(v)$:
$\mathbf{d}^3(\sin v) \equiv (-\cos v)\,(dv)^3 + (-3\sin v)\,dv\,d^2 v + \cos v\,d^3 v$. -/
theorem example_d3_sin_var (v : Var) :
    (app1 Real.sin (.var v)).iteratedTotalDiff 3 ≡ₜ
      add
        (add
          (mul (mul (mul (app1 (fun t ↦ -Real.cos t) (.var v)) (.var v.diff)) (.var v.diff))
            (.var v.diff))
          (mul (mul (mul (.const (-3)) (app1 Real.sin (.var v))) (.var v.diff))
            (.var v.diff.diff)))
        (mul (app1 Real.cos (.var v)) (.var v.diff.diff.diff)) := by
  have h1 : (app1 Real.sin (.var v)).totalDiff ≡ₜ mul (app1 Real.cos (.var v)) (.var v.diff) := by
    have ha := totalDiff_app1 (fun _ ↦ Real.differentiableAt_sin) (everywhereTotalDiff_var v)
    have hsin : deriv Real.sin = Real.cos := Real.deriv_sin
    rw [hsin] at ha
    exact ha.trans (SemanticEquiv.mul_congr (.refl _) (totalDiff_var v))
  have hcos_d : (app1 Real.cos (.var v)).totalDiff ≡ₜ
      mul (app1 (fun t ↦ -Real.sin t) (.var v)) (.var v.diff) := by
    have ha := totalDiff_app1 (fun _ ↦ Real.differentiableAt_cos) (everywhereTotalDiff_var v)
    have hcos : deriv Real.cos = fun t ↦ -Real.sin t := funext fun t ↦ Real.deriv_cos (x := t)
    rw [hcos] at ha
    exact ha.trans (SemanticEquiv.mul_congr (.refl _) (totalDiff_var v))
  have hnsin_d : (app1 (fun t ↦ -Real.sin t) (.var v)).totalDiff ≡ₜ
      mul (app1 (fun t ↦ -Real.cos t) (.var v)) (.var v.diff) := by
    have hd : deriv (fun t ↦ -Real.sin t) = fun t ↦ -Real.cos t := by
      ext t
      rw [deriv.fun_neg, Real.deriv_sin]
    have ha := totalDiff_app1 (f := fun t ↦ -Real.sin t)
      (fun _ ↦ Real.differentiableAt_sin.fun_neg) (everywhereTotalDiff_var v)
    intro s
    rw [ha s]
    simp [hd, totalDiff_var v s]
  have hcos_etd : (app1 Real.cos (.var v)).EverywhereTotalDiff :=
    (isSmoothTerm_app1 Real.contDiff_cos (isSmoothTerm_var v)).stronglyDiff.everywhereTotalDiff
  have hnsin_etd : (app1 (fun t ↦ -Real.sin t) (.var v)).EverywhereTotalDiff :=
    (isSmoothTerm_app1 Real.contDiff_sin.neg (isSmoothTerm_var v)).stronglyDiff.everywhereTotalDiff
  have h2 : (app1 Real.sin (.var v)).iteratedTotalDiff 2 ≡ₜ
      add (mul (mul (app1 (fun t ↦ -Real.sin t) (.var v)) (.var v.diff)) (.var v.diff))
        (mul (app1 Real.cos (.var v)) (.var v.diff.diff)) := by
    rw [iteratedTotalDiff_succ, iteratedTotalDiff_one]
    refine (SemanticEquiv.totalDiff_congr h1).trans ?_
    refine (totalDiff_mul hcos_etd (everywhereTotalDiff_var v.diff)).trans ?_
    exact SemanticEquiv.add_congr (SemanticEquiv.mul_congr hcos_d (.refl _))
      (SemanticEquiv.mul_congr (.refl _) (totalDiff_var v.diff))
  have hterm1_etd :
      (mul (mul (app1 (fun t ↦ -Real.sin t) (.var v)) (.var v.diff))
        (.var v.diff)).EverywhereTotalDiff :=
    everywhereTotalDiff_mul (everywhereTotalDiff_mul hnsin_etd (everywhereTotalDiff_var _))
      (everywhereTotalDiff_var _)
  have hterm2_etd : (mul (app1 Real.cos (.var v)) (.var v.diff.diff)).EverywhereTotalDiff :=
    everywhereTotalDiff_mul hcos_etd (everywhereTotalDiff_var _)
  rw [iteratedTotalDiff_succ]
  refine (SemanticEquiv.totalDiff_congr h2).trans ?_
  refine (totalDiff_add hterm1_etd hterm2_etd).trans ?_
  intro s
  have hdt1 := totalDiff_mul
    (everywhereTotalDiff_mul hnsin_etd (everywhereTotalDiff_var v.diff))
    (everywhereTotalDiff_var v.diff) s
  have hdt1a := totalDiff_mul hnsin_etd (everywhereTotalDiff_var v.diff) s
  have hdt2 := totalDiff_mul hcos_etd (everywhereTotalDiff_var v.diff.diff) s
  simp only [eval_add, eval_mul, eval_app1, eval_const, eval_var] at hdt1 hdt1a hdt2 ⊢
  rw [hdt1, hdt2, hdt1a]
  simp only [eval_mul, eval_app1, eval_var, hnsin_d s, hcos_d s,
    totalDiff_var v.diff s, totalDiff_var v.diff.diff s]
  ring

/-- Third-order Abstract Chain Rule identity for $\sin(xy)$:
$\mathbf{d}^3(\sin(xy)) \equiv (\mathbf{d}^3(\sin x))[x \mid xy]$. -/
theorem example_d3_sin_xy {x y : Var} (hx : x.isPrecalc) :
    (app1 Real.sin (mul (.var x) (.var y))).iteratedTotalDiff 3 ≡ₜ
      ((app1 Real.sin (.var x)).iteratedTotalDiff 3).diffSubst x (mul (.var x) (.var y)) := by
  let U : Term := mul (.var x) (.var y)
  let T : Term := app1 Real.sin (.var x)
  have hT_smooth : T.IsSmoothTerm := isSmoothTerm_app1 Real.contDiff_sin (isSmoothTerm_var x)
  have hU_smooth : U.IsSmoothTerm := isSmoothTerm_mul (isSmoothTerm_var x) (isSmoothTerm_var y)
  have hT : ∀ l < 3, (T.iteratedTotalDiff l).StronglyDiff :=
    fun l _ ↦ (hT_smooth.iteratedTotalDiff l).2
  have hU : ∀ k : ℕ, (U.iteratedTotalDiff k).StronglyDiff :=
    fun k ↦ (hU_smooth.iteratedTotalDiff k).2
  have hsub : T.diffSubst x U ≡ₜ app1 Real.sin U := by
    intro s
    simp [T, diffSubst_app1, diffSubst_var, diffSubstMap_self hx]
  exact (SemanticEquiv.iteratedTotalDiff_congr 3 hsub.symm).trans
    (iterated_abstract_chain_rule hx hU (k := 3) hT)

private lemma mul_totalDiff_two_vars (x y : Var) :
    (mul (.var x) (.var y)).totalDiff ≡ₜ
      add (mul (.var x.diff) (.var y)) (mul (.var x) (.var y.diff)) :=
  (totalDiff_mul (everywhereTotalDiff_var x) (everywhereTotalDiff_var y)).trans
    (SemanticEquiv.add_congr (SemanticEquiv.mul_congr (totalDiff_var x) (.refl _))
      (SemanticEquiv.mul_congr (.refl _) (totalDiff_var y)))

private lemma mul_iteratedTotalDiff_two (x y : Var) :
    (mul (.var x) (.var y)).iteratedTotalDiff 2 ≡ₜ
      add
        (add (mul (.var x.diff.diff) (.var y)) (mul (.var x.diff) (.var y.diff)))
        (add (mul (.var x.diff) (.var y.diff)) (mul (.var x) (.var y.diff.diff))) := by
  rw [iteratedTotalDiff_succ, iteratedTotalDiff_one]
  refine (SemanticEquiv.totalDiff_congr (mul_totalDiff_two_vars x y)).trans ?_
  have het1 : (mul (.var x.diff) (.var y)).EverywhereTotalDiff :=
    everywhereTotalDiff_mul (everywhereTotalDiff_var _) (everywhereTotalDiff_var _)
  have het2 : (mul (.var x) (.var y.diff)).EverywhereTotalDiff :=
    everywhereTotalDiff_mul (everywhereTotalDiff_var _) (everywhereTotalDiff_var _)
  refine (totalDiff_add het1 het2).trans (SemanticEquiv.add_congr ?_ ?_)
  · exact (totalDiff_mul (everywhereTotalDiff_var _) (everywhereTotalDiff_var _)).trans
      (SemanticEquiv.add_congr (SemanticEquiv.mul_congr (totalDiff_var _) (.refl _))
        (SemanticEquiv.mul_congr (.refl _) (totalDiff_var _)))
  · exact (totalDiff_mul (everywhereTotalDiff_var _) (everywhereTotalDiff_var _)).trans
      (SemanticEquiv.add_congr (SemanticEquiv.mul_congr (totalDiff_var _) (.refl _))
        (SemanticEquiv.mul_congr (.refl _) (totalDiff_var _)))

private lemma mul_iteratedTotalDiff_three (x y : Var) :
    (mul (.var x) (.var y)).iteratedTotalDiff 3 ≡ₜ
      add
        (add
          (add (mul (.var x.diff.diff.diff) (.var y)) (mul (.var x.diff.diff) (.var y.diff)))
          (add (mul (.var x.diff.diff) (.var y.diff)) (mul (.var x.diff) (.var y.diff.diff))))
        (add
          (add (mul (.var x.diff.diff) (.var y.diff)) (mul (.var x.diff) (.var y.diff.diff)))
          (add (mul (.var x.diff) (.var y.diff.diff)) (mul (.var x) (.var y.diff.diff.diff)))) := by
  rw [iteratedTotalDiff_succ]
  refine (SemanticEquiv.totalDiff_congr (mul_iteratedTotalDiff_two x y)).trans ?_
  have het11 : (mul (.var x.diff.diff) (.var y)).EverywhereTotalDiff :=
    everywhereTotalDiff_mul (everywhereTotalDiff_var _) (everywhereTotalDiff_var _)
  have het12 : (mul (.var x.diff) (.var y.diff)).EverywhereTotalDiff :=
    everywhereTotalDiff_mul (everywhereTotalDiff_var _) (everywhereTotalDiff_var _)
  have het21 : (mul (.var x.diff) (.var y.diff)).EverywhereTotalDiff :=
    everywhereTotalDiff_mul (everywhereTotalDiff_var _) (everywhereTotalDiff_var _)
  have het22 : (mul (.var x) (.var y.diff.diff)).EverywhereTotalDiff :=
    everywhereTotalDiff_mul (everywhereTotalDiff_var _) (everywhereTotalDiff_var _)
  refine (totalDiff_add (everywhereTotalDiff_add het11 het12)
      (everywhereTotalDiff_add het21 het22)).trans
    (SemanticEquiv.add_congr
      ((totalDiff_add het11 het12).trans (SemanticEquiv.add_congr
        ((totalDiff_mul (everywhereTotalDiff_var _) (everywhereTotalDiff_var _)).trans
          (SemanticEquiv.add_congr (SemanticEquiv.mul_congr (totalDiff_var _) (.refl _))
            (SemanticEquiv.mul_congr (.refl _) (totalDiff_var _))))
        ((totalDiff_mul (everywhereTotalDiff_var _) (everywhereTotalDiff_var _)).trans
          (SemanticEquiv.add_congr (SemanticEquiv.mul_congr (totalDiff_var _) (.refl _))
            (SemanticEquiv.mul_congr (.refl _) (totalDiff_var _))))))
      ((totalDiff_add het21 het22).trans (SemanticEquiv.add_congr
        ((totalDiff_mul (everywhereTotalDiff_var _) (everywhereTotalDiff_var _)).trans
          (SemanticEquiv.add_congr (SemanticEquiv.mul_congr (totalDiff_var _) (.refl _))
            (SemanticEquiv.mul_congr (.refl _) (totalDiff_var _))))
        ((totalDiff_mul (everywhereTotalDiff_var _) (everywhereTotalDiff_var _)).trans
          (SemanticEquiv.add_congr (SemanticEquiv.mul_congr (totalDiff_var _) (.refl _))
            (SemanticEquiv.mul_congr (.refl _) (totalDiff_var _)))))))

private lemma deriv_sin_mul_right (c x : ℝ) :
    deriv (fun t : ℝ ↦ Real.sin (t * c)) x = c * Real.cos (x * c) := by
  have hl : HasDerivAt (fun t : ℝ ↦ t * c) c x := by
    simpa using (hasDerivAt_id' x).mul_const c
  have hd : HasDerivAt (fun t : ℝ ↦ Real.sin (t * c)) (Real.cos (x * c) * c) x :=
    show HasDerivAt (Real.sin ∘ fun t : ℝ ↦ t * c) _ x from (Real.hasDerivAt_sin (x * c)).comp x hl
  rw [hd.deriv]
  ring

private lemma deriv_sin_mul_left (c x : ℝ) :
    deriv (fun t : ℝ ↦ Real.sin (c * t)) x = c * Real.cos (c * x) := by
  have hl : HasDerivAt (fun t : ℝ ↦ c * t) c x := by
    simpa using (hasDerivAt_id' x).const_mul c
  have hd : HasDerivAt (fun t : ℝ ↦ Real.sin (c * t)) (Real.cos (c * x) * c) x :=
    show HasDerivAt (Real.sin ∘ fun t : ℝ ↦ c * t) _ x from (Real.hasDerivAt_sin (c * x)).comp x hl
  rw [hd.deriv]
  ring

private lemma deriv_mul_cos_right (k c x : ℝ) :
    deriv (fun t : ℝ ↦ k * Real.cos (t * c)) x = -(k * c * Real.sin (x * c)) := by
  have hl : HasDerivAt (fun t : ℝ ↦ t * c) c x := by
    simpa using (hasDerivAt_id' x).mul_const c
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (t * c)) (-Real.sin (x * c) * c) x :=
    show HasDerivAt (Real.cos ∘ fun t : ℝ ↦ t * c) _ x from (Real.hasDerivAt_cos (x * c)).comp x hl
  have hd : HasDerivAt (fun t : ℝ ↦ k * Real.cos (t * c)) (k * (-Real.sin (x * c) * c)) x :=
    hcos.const_mul k
  rw [hd.deriv]
  ring

private lemma deriv_mul_cos_left (k c x : ℝ) :
    deriv (fun t : ℝ ↦ k * Real.cos (c * t)) x = -(k * c * Real.sin (c * x)) := by
  have hl : HasDerivAt (fun t : ℝ ↦ c * t) c x := by
    simpa using (hasDerivAt_id' x).const_mul c
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (c * t)) (-Real.sin (c * x) * c) x :=
    show HasDerivAt (Real.cos ∘ fun t : ℝ ↦ c * t) _ x from (Real.hasDerivAt_cos (c * x)).comp x hl
  have hd : HasDerivAt (fun t : ℝ ↦ k * Real.cos (c * t)) (k * (-Real.sin (c * x) * c)) x :=
    hcos.const_mul k
  rw [hd.deriv]
  ring

private lemma deriv_neg_mul_sin_right (k c x : ℝ) :
    deriv (fun t : ℝ ↦ -(k * Real.sin (t * c))) x = -(k * c * Real.cos (x * c)) := by
  have hl : HasDerivAt (fun t : ℝ ↦ t * c) c x := by
    simpa using (hasDerivAt_id' x).mul_const c
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (t * c)) (Real.cos (x * c) * c) x :=
    show HasDerivAt (Real.sin ∘ fun t : ℝ ↦ t * c) _ x from (Real.hasDerivAt_sin (x * c)).comp x hl
  have hd : HasDerivAt (fun t : ℝ ↦ -(k * Real.sin (t * c))) (-(k * (Real.cos (x * c) * c))) x :=
    (hsin.const_mul k).neg
  rw [hd.deriv]
  ring

private lemma deriv_neg_mul_sin_left (k c x : ℝ) :
    deriv (fun t : ℝ ↦ -(k * Real.sin (c * t))) x = -(k * c * Real.cos (c * x)) := by
  have hl : HasDerivAt (fun t : ℝ ↦ c * t) c x := by
    simpa using (hasDerivAt_id' x).const_mul c
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (c * t)) (Real.cos (c * x) * c) x :=
    show HasDerivAt (Real.sin ∘ fun t : ℝ ↦ c * t) _ x from (Real.hasDerivAt_sin (c * x)).comp x hl
  have hd : HasDerivAt (fun t : ℝ ↦ -(k * Real.sin (c * t))) (-(k * (Real.cos (c * x) * c))) x :=
    (hsin.const_mul k).neg
  rw [hd.deriv]
  ring

private lemma deriv_neg_sq_mul_sin_mul_right (a b : ℝ) :
    deriv (fun x' : ℝ ↦ -(x' ^ 2 * Real.sin (x' * b))) a =
      -(2 * a * Real.sin (a * b) + a ^ 2 * b * Real.cos (a * b)) := by
  have hpow : HasDerivAt (fun x' : ℝ ↦ x' ^ 2) (2 * a) a := by
    simpa using hasDerivAt_pow 2 a
  have hl : HasDerivAt (fun x' : ℝ ↦ x' * b) b a := by
    simpa using (hasDerivAt_id' a).mul_const b
  have hsin : HasDerivAt (fun x' : ℝ ↦ Real.sin (x' * b)) (Real.cos (a * b) * b) a :=
    show HasDerivAt (Real.sin ∘ fun x' : ℝ ↦ x' * b) _ a from
      (Real.hasDerivAt_sin (a * b)).comp a hl
  have hd : HasDerivAt (fun x' : ℝ ↦ -(x' ^ 2 * Real.sin (x' * b)))
      (-(2 * a * Real.sin (a * b) + a ^ 2 * (Real.cos (a * b) * b))) a :=
    (hpow.fun_mul hsin).fun_neg
  rw [hd.deriv]
  ring

private lemma deriv_id_mul_cos_mul_right (a y' : ℝ) :
    deriv (fun x' : ℝ ↦ x' * Real.cos (x' * y')) a =
      Real.cos (a * y') - a * y' * Real.sin (a * y') := by
  have hl : HasDerivAt (fun x' : ℝ ↦ x' * y') y' a := by
    simpa using (hasDerivAt_id' a).mul_const y'
  have hcos : HasDerivAt (fun x' : ℝ ↦ Real.cos (x' * y')) (-Real.sin (a * y') * y') a :=
    show HasDerivAt (Real.cos ∘ fun x' : ℝ ↦ x' * y') _ a from
      (Real.hasDerivAt_cos (a * y')).comp a hl
  have hd : HasDerivAt (fun x' : ℝ ↦ x' * Real.cos (x' * y'))
      (1 * Real.cos (a * y') + a * (-Real.sin (a * y') * y')) a :=
    (hasDerivAt_id' a).fun_mul hcos
  rw [hd.deriv]
  ring

private lemma deriv_id_mul_cos_mul_left (a y' : ℝ) :
    deriv (fun y'' : ℝ ↦ y'' * Real.cos (a * y'')) y' =
      Real.cos (a * y') - a * y' * Real.sin (a * y') := by
  have hl : HasDerivAt (fun y'' : ℝ ↦ a * y'') a y' := by
    simpa using (hasDerivAt_id' y').const_mul a
  have hcos : HasDerivAt (fun y'' : ℝ ↦ Real.cos (a * y'')) (-Real.sin (a * y') * a) y' :=
    show HasDerivAt (Real.cos ∘ fun y'' : ℝ ↦ a * y'') _ y' from
      (Real.hasDerivAt_cos (a * y')).comp y' hl
  have hd : HasDerivAt (fun y'' : ℝ ↦ y'' * Real.cos (a * y''))
      (1 * Real.cos (a * y') + y' * (-Real.sin (a * y') * a)) y' :=
    (hasDerivAt_id' y').fun_mul hcos
  rw [hd.deriv]
  ring

private lemma deriv_cos_sub_mul_sin (a b : ℝ) :
    deriv (fun y' : ℝ ↦ Real.cos (a * y') - a * y' * Real.sin (a * y')) b =
      -(2 * a * Real.sin (a * b) + a ^ 2 * b * Real.cos (a * b)) := by
  have hl : HasDerivAt (fun y' : ℝ ↦ a * y') a b := by
    simpa using (hasDerivAt_id' b).const_mul a
  have h1 : HasDerivAt (fun y' : ℝ ↦ Real.cos (a * y')) (-Real.sin (a * b) * a) b :=
    (Real.hasDerivAt_cos (a * b)).comp b hl
  have h2 : HasDerivAt (fun y' : ℝ ↦ Real.sin (a * y')) (Real.cos (a * b) * a) b :=
    (Real.hasDerivAt_sin (a * b)).comp b hl
  have h3 : HasDerivAt (fun y' : ℝ ↦ a * y' * Real.sin (a * y'))
      (a * Real.sin (a * b) + a * b * (Real.cos (a * b) * a)) b :=
    hl.fun_mul h2
  have hsub : HasDerivAt (fun y' : ℝ ↦ Real.cos (a * y') - a * y' * Real.sin (a * y'))
      (-Real.sin (a * b) * a - (a * Real.sin (a * b) + a * b * (Real.cos (a * b) * a))) b :=
    h1.fun_sub h3
  rw [hsub.deriv]
  ring

/-- Verification of all three coefficient claims for $\mathbf{d}^3(\sin(xy))$:
setting $x \mapsto a$, $y \mapsto b$, $dx \mapsto u$, $dy \mapsto v$, and all higher differentials
to $0$,
- the $dx^3$-coefficient ($u = 1, v = 0$) equals $\partial^3 \sin(xy) / \partial x^3$;
- the $dy^3$-coefficient ($u = 0, v = 1$) equals $\partial^3 \sin(xy) / \partial y^3$;
- the $dx\,dy^2$-coefficient (extracted via polarization in $u, v$) equals $3$ times each of the
  three mixed third partial derivatives $\partial^3 \sin(xy) / \partial x \partial y^2$,
  $\partial^3 \sin(xy) / \partial y \partial x \partial y$, and
  $\partial^3 \sin(xy) / \partial y^2 \partial x$. -/
theorem example_d3_sin_xy_coefficients {x y : Var} (hx : x.isPrecalc) (hy : y.isPrecalc)
    (hxy : x ≠ y) (a b : ℝ) :
    let s : ℝ → ℝ → Assignment := fun u v w ↦
      if w = x then a else if w = y then b else if w = x.diff then u else if w = y.diff then v
      else 0
    let P : ℝ → ℝ → ℝ := fun u v ↦
      ((app1 Real.sin (mul (.var x) (.var y))).iteratedTotalDiff 3).eval (s u v)
    let dxxx : ℝ := deriv (fun x' ↦ deriv (fun x'' ↦ deriv (fun t ↦ Real.sin (t * b)) x'') x') a
    let dyyy : ℝ := deriv (fun y' ↦ deriv (fun y'' ↦ deriv (fun t ↦ Real.sin (a * t)) y'') y') b
    let dxyy : ℝ := deriv (fun x' ↦ deriv (fun y' ↦ deriv (fun t ↦ Real.sin (x' * t)) y') b) a
    let dyxy : ℝ := deriv (fun y' ↦ deriv (fun x' ↦ deriv (fun t ↦ Real.sin (x' * t)) y') a) b
    let dyyx : ℝ := deriv (fun y' ↦ deriv (fun y'' ↦ deriv (fun t ↦ Real.sin (t * y'')) a) y') b
    P 1 0 = dxxx ∧ P 0 1 = dyyy ∧
      (P 1 1 + P 1 (-1) - 2 * P 1 0) / 2 = 3 * dxyy ∧ dxyy = dyxy ∧ dyxy = dyyx := by
  intro s P dxxx dyyy dxyy dyxy dyyx
  have hxy_sym : y ≠ x := hxy.symm
  have hdx_x : x.diff ≠ x := fun h ↦ by
    have := congrArg Var.order h
    simp at this
  have hdx_y : x.diff ≠ y := by
    intro h
    rw [Var.isPrecalc_def] at hy
    rcases hy with ⟨j, rfl⟩
    exact absurd h (Var.diff_ne_precalc x j)
  have hdy_x : y.diff ≠ x := by
    intro h
    rw [Var.isPrecalc_def] at hx
    rcases hx with ⟨i, rfl⟩
    exact absurd h (Var.diff_ne_precalc y i)
  have hdy_y : y.diff ≠ y := fun h ↦ by
    have := congrArg Var.order h
    simp at this
  have hdy_dx : y.diff ≠ x.diff := fun h ↦ hxy_sym (Var.diff_injective h)
  have hs_hi : ∀ u v : ℝ, ∀ w : Var, 2 ≤ w.order → s u v w = 0 := by
    intro u v w hw
    have hx_o : x.order = 0 := Var.isPrecalc_iff_order_eq_zero.mp hx
    have hy_o : y.order = 0 := Var.isPrecalc_iff_order_eq_zero.mp hy
    have h1 : w ≠ x := fun h ↦ by subst h; omega
    have h2 : w ≠ y := fun h ↦ by subst h; omega
    have h3 : w ≠ x.diff := fun h ↦ by subst h; simp only [Var.order_diff] at hw; omega
    have h4 : w ≠ y.diff := fun h ↦ by subst h; simp only [Var.order_diff] at hw; omega
    simp [s, h1, h2, h3, h4]
  have hP_eval : ∀ u v : ℝ,
      P u v = -Real.cos (a * b) * (u * b + a * v) ^ 3 -
        6 * Real.sin (a * b) * (u * b + a * v) * (u * v) := by
    intro u v
    let U : Term := mul (.var x) (.var y)
    have hch := example_d3_sin_xy (y := y) hx (s u v)
    have h3 := (SemanticEquiv.diffSubst (example_d3_sin_var x) x U) (s u v)
    have heq : P u v =
        (((add
          (add
            (mul (mul (mul (app1 (fun t ↦ -Real.cos t) (.var x)) (.var x.diff)) (.var x.diff))
              (.var x.diff))
            (mul (mul (mul (.const (-3)) (app1 Real.sin (.var x))) (.var x.diff))
              (.var x.diff.diff)))
          (mul (app1 Real.cos (.var x)) (.var x.diff.diff.diff))).diffSubst x U)).eval
          (s u v) :=
      hch.trans h3
    rw [heq]
    have hd1 : diffSubstMap x U x.diff = U.iteratedTotalDiff 1 := diffSubstMap_dPow hx U 1
    have hd2 : diffSubstMap x U x.diff.diff = U.iteratedTotalDiff 2 := diffSubstMap_dPow hx U 2
    have hd3 : diffSubstMap x U x.diff.diff.diff = U.iteratedTotalDiff 3 :=
      diffSubstMap_dPow hx U 3
    simp only [diffSubst_add, diffSubst_mul, diffSubst_app1, diffSubst_const, diffSubst_var,
      diffSubstMap_self hx U, hd1, hd2, hd3, eval_add, eval_mul, eval_app1, eval_const]
    have hs_x : s u v x = a := by simp [s]
    have hs_y : s u v y = b := by simp [s, hxy_sym]
    have hs_dx : s u v x.diff = u := by simp [s, hdx_x, hdx_y]
    have hs_dy : s u v y.diff = v := by simp [s, hdy_x, hdy_y, hdy_dx]
    have hs_x2 : s u v x.diff.diff = 0 := hs_hi u v _ (by simp)
    have hs_y2 : s u v y.diff.diff = 0 := hs_hi u v _ (by simp)
    have hs_x3 : s u v x.diff.diff.diff = 0 := hs_hi u v _ (by simp)
    have hs_y3 : s u v y.diff.diff.diff = 0 := hs_hi u v _ (by simp)
    have hU0 : U.eval (s u v) = a * b := by
      simp [U, hs_x, hs_y]
    have hU1 : (U.iteratedTotalDiff 1).eval (s u v) = u * b + a * v := by
      rw [iteratedTotalDiff_one, mul_totalDiff_two_vars x y (s u v)]
      simp [hs_x, hs_y, hs_dx, hs_dy]
    have hU2 : (U.iteratedTotalDiff 2).eval (s u v) = 2 * (u * v) := by
      rw [mul_iteratedTotalDiff_two x y (s u v)]
      simp only [eval_add, eval_mul, eval_var, hs_x, hs_y, hs_dx, hs_dy, hs_x2, hs_y2]
      ring
    have hU3 : (U.iteratedTotalDiff 3).eval (s u v) = 0 := by
      rw [mul_iteratedTotalDiff_three x y (s u v)]
      simp only [eval_add, eval_mul, eval_var, hs_x, hs_y, hs_dx, hs_dy, hs_x2, hs_y2,
        hs_x3, hs_y3]
      ring
    rw [hU0, hU1, hU2, hU3]
    ring
  have hdxxx_val : dxxx = -(b ^ 3 * Real.cos (a * b)) := by
    have h1 : (fun t ↦ deriv (fun u ↦ Real.sin (u * b)) t) = fun t ↦ b * Real.cos (t * b) :=
      funext (deriv_sin_mul_right b)
    have h2 : (fun t ↦ deriv (fun u ↦ deriv (fun z ↦ Real.sin (z * b)) u) t) =
        fun t ↦ -(b ^ 2 * Real.sin (t * b)) := by
      ext t
      rw [h1, deriv_mul_cos_right]
      ring
    change deriv (fun x' ↦ deriv (fun x'' ↦ deriv (fun t ↦ Real.sin (t * b)) x'') x') a = _
    rw [h2, deriv_neg_mul_sin_right]
    ring
  have hdyyy_val : dyyy = -(a ^ 3 * Real.cos (a * b)) := by
    have h1 : (fun t ↦ deriv (fun u ↦ Real.sin (a * u)) t) = fun t ↦ a * Real.cos (a * t) :=
      funext (deriv_sin_mul_left a)
    have h2 : (fun t ↦ deriv (fun u ↦ deriv (fun z ↦ Real.sin (a * z)) u) t) =
        fun t ↦ -(a ^ 2 * Real.sin (a * t)) := by
      ext t
      rw [h1, deriv_mul_cos_left]
      ring
    change deriv (fun y' ↦ deriv (fun y'' ↦ deriv (fun t ↦ Real.sin (a * t)) y'') y') b = _
    rw [h2, deriv_neg_mul_sin_left]
    ring
  have hdxyy_val : dxyy = -(2 * a * Real.sin (a * b) + a ^ 2 * b * Real.cos (a * b)) := by
    have hinner : ∀ x' : ℝ, (fun y' ↦ deriv (fun t ↦ Real.sin (x' * t)) y') =
        fun y' ↦ x' * Real.cos (x' * y') := fun x' ↦ funext (deriv_sin_mul_left x')
    have hmid : (fun x' ↦ deriv (fun y' ↦ deriv (fun t ↦ Real.sin (x' * t)) y') b) =
        fun x' ↦ -(x' ^ 2 * Real.sin (x' * b)) := by
      ext x'
      rw [hinner x', deriv_mul_cos_left]
      ring
    change deriv (fun x' ↦ deriv (fun y' ↦ deriv (fun t ↦ Real.sin (x' * t)) y') b) a = _
    rw [hmid, deriv_neg_sq_mul_sin_mul_right]
  have hdyxy_val : dyxy = -(2 * a * Real.sin (a * b) + a ^ 2 * b * Real.cos (a * b)) := by
    have hmid : (fun y' ↦ deriv (fun x' ↦ deriv (fun t ↦ Real.sin (x' * t)) y') a) =
        fun y' ↦ Real.cos (a * y') - a * y' * Real.sin (a * y') := by
      ext y'
      have heq : (fun x' ↦ deriv (fun t ↦ Real.sin (x' * t)) y') =
          fun x' ↦ x' * Real.cos (x' * y') := funext fun x' ↦ deriv_sin_mul_left x' y'
      rw [heq, deriv_id_mul_cos_mul_right]
    change deriv (fun y' ↦ deriv (fun x' ↦ deriv (fun t ↦ Real.sin (x' * t)) y') a) b = _
    rw [hmid, deriv_cos_sub_mul_sin]
  have hdyyx_val : dyyx = -(2 * a * Real.sin (a * b) + a ^ 2 * b * Real.cos (a * b)) := by
    have hmid : (fun y' ↦ deriv (fun y'' ↦ deriv (fun t ↦ Real.sin (t * y'')) a) y') =
        fun y' ↦ Real.cos (a * y') - a * y' * Real.sin (a * y') := by
      ext y'
      have heq : (fun y'' ↦ deriv (fun t ↦ Real.sin (t * y'')) a) =
          fun y'' ↦ y'' * Real.cos (a * y'') := funext fun y'' ↦ deriv_sin_mul_right y'' a
      rw [heq, deriv_id_mul_cos_mul_left]
    change deriv (fun y' ↦ deriv (fun y'' ↦ deriv (fun t ↦ Real.sin (t * y'')) a) y') b = _
    rw [hmid, deriv_cos_sub_mul_sin]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hP_eval 1 0, hdxxx_val]
    ring
  · rw [hP_eval 0 1, hdyyy_val]
    ring
  · rw [hP_eval 1 1, hP_eval 1 (-1), hP_eval 1 0, hdxyy_val]
    ring
  · rw [hdxyy_val, hdyxy_val]
  · rw [hdyxy_val, hdyyx_val]

end Term

end Papers.arxiv_2211_04578
