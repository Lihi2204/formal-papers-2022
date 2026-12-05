module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Comerford, Anca Radulescu, Kieran
   Cavanagh, "Mandelbrot sets for fixed template iterations", arXiv:2206.03605,
   https://arxiv.org/abs/2206.03605v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Complex.GreenFunction
public import PaperLib.Dynamics.Semigroup.HausdorffSemidistance
public import Mathlib.Topology.Instances.Nat

import PaperLib.Dynamics.Complex.PolynomialLemniscate

/-!
# Template Iterations of Unicritical Polynomials, Complete Invariance, and Template Metrics

This module formalizes in Lean with standard axioms the foundational objects and topological
invariance theory for non-autonomous fixed-template iterations of monic centered unicritical
polynomials $f_{(c_i, d_i)}(z) = z^{d_i} + c_i$, together with the fixed-template Mandelbrot set
and the template and parameter metrics used in Hausdorff semicontinuity analysis.

Given $D \in \mathbb{N}$, a constant vector $c : \mathrm{Fin}\,D \to \mathbb{C}$, a degree vector
$\mathrm{deg} : \mathrm{Fin}\,D \to \mathbb{N}$ with $\mathrm{deg}_i \ge 2$, and a template
$s : \mathbb{N} \to \mathrm{Fin}\,D$ (representing
$\{s_m\}_{m=1}^\infty \in \{0, \dots, D - 1\}^\infty$ via 0-indexing $k \mapsto s_{k+1}$), we
construct the step polynomials, finite compositions $Q^s_{m, n}$, shift cocycle identities, uniform
and sharp $R = 2$ escape radii, iterated basins of infinity $\mathcal{A}^s_{\infty, m}$, iterated
filled Julia sets $\mathcal{K}^s_m$, iterated Julia sets $\mathcal{J}^s_m = \partial
\mathcal{K}^s_m$, forward and backward complete invariance, the fixed-template Mandelbrot set
$\mathcal{M}^s$, full templates, the template series metric on $\{0, \dots, D - 1\}^\infty$, and
the parameter product metric on $\mathbb{C}^D \times \{2, \dots, d\}^D$.

## Main declarations

- **Step maps, compositions, and shift cocycle**:
  `Papers.arxiv_2206_03605.unicriticalStepPoly`, `Papers.arxiv_2206_03605.unicriticalStepMap`,
  `Papers.arxiv_2206_03605.templateStepPoly`, `Papers.arxiv_2206_03605.templateStepMap`,
  `Papers.arxiv_2206_03605.templateShift`, `Papers.arxiv_2206_03605.templateCompPoly`,
  `Papers.arxiv_2206_03605.templateComp`, `Papers.arxiv_2206_03605.templateCompZero`,
  `Papers.arxiv_2206_03605.templateComp_comp`,
  `Papers.arxiv_2206_03605.templateComp_iterate_shift`,
  `Papers.arxiv_2206_03605.natDegree_templateCompPoly`,
  `Papers.arxiv_2206_03605.isOpenMap_templateComp`.
- **Iterated basins, filled Julia sets, Julia sets, and escape radii**:
  `Papers.arxiv_2206_03605.iteratedBasinInf`, `Papers.arxiv_2206_03605.iteratedFilledJulia`,
  `Papers.arxiv_2206_03605.iteratedJulia`, `Papers.arxiv_2206_03605.basinInf`,
  `Papers.arxiv_2206_03605.filledJulia`, `Papers.arxiv_2206_03605.juliaSet`,
  `Papers.arxiv_2206_03605.templateEscapeRadius`,
  `Papers.arxiv_2206_03605.two_pow_mul_norm_le_norm_templateComp`,
  `Papers.arxiv_2206_03605.two_add_four_pow_mul_sub_le_norm_templateComp`,
  `Papers.arxiv_2206_03605.mem_iteratedBasinInf_iff_tendsto_norm`,
  `Papers.arxiv_2206_03605.compl_iteratedBasinInf`,
  `Papers.arxiv_2206_03605.isCompact_iteratedFilledJulia`,
  `Papers.arxiv_2206_03605.isConnected_iteratedBasinInf`.
- **Complete invariance and autonomous specialization**:
  `Papers.arxiv_2206_03605.preimage_templateComp_iteratedBasinInf`,
  `Papers.arxiv_2206_03605.preimage_templateComp_iteratedFilledJulia`,
  `Papers.arxiv_2206_03605.preimage_templateComp_iteratedJulia`,
  `Papers.arxiv_2206_03605.image_templateComp_iteratedBasinInf`,
  `Papers.arxiv_2206_03605.image_templateComp_iteratedFilledJulia`,
  `Papers.arxiv_2206_03605.image_templateComp_iteratedJulia`,
  `Papers.arxiv_2206_03605.complete_invariance`,
  `Papers.arxiv_2206_03605.filledJulia_fin_one`.
- **Fixed-template Mandelbrot set, full templates, and template/parameter metrics**:
  `Papers.arxiv_2206_03605.paramSpace`, `Papers.arxiv_2206_03605.closedDiscParamBox`,
  `Papers.arxiv_2206_03605.fixedTemplateMandelbrot`,
  `Papers.arxiv_2206_03605.isClosed_fixedTemplateMandelbrot`,
  `Papers.arxiv_2206_03605.zero_mem_fixedTemplateMandelbrot`,
  `Papers.arxiv_2206_03605.IsFullTemplate`, `Papers.arxiv_2206_03605.templateDist`,
  `Papers.arxiv_2206_03605.tendsto_templateDist_zero_iff`,
  `Papers.arxiv_2206_03605.limitTemplate`, `Papers.arxiv_2206_03605.dist_param_eq`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2206.03605v1`):
- Section 1, lines 81–110 (step polynomials $P^{s,c,d}_m$, compositions $Q^{s,c,d}_{m,n}$, shift
  $\sigma^{\circ m}$, $\mathcal{A}^s_{\infty, m}$, $\mathcal{K}^s_m$, $\mathcal{J}^s_m$, and $D = 1$
  classical specialization): `unicriticalStepPoly`, `unicriticalStepMap`, `templateStepPoly`,
  `templateStepMap`, `templateShift`, `templateCompPoly`, `templateComp`, `templateCompZero`,
  `iteratedBasinInf`, `iteratedFilledJulia`, `iteratedJulia`, `basinInf`, `filledJulia`, `juliaSet`,
  `filledJulia_fin_one`.
- Section 1, Lemma 1.1 (`\label{completelyinvariant}`, lines 113–116):
  `image_templateComp_iteratedBasinInf`, `image_templateComp_iteratedFilledJulia`,
  `image_templateComp_iteratedJulia`, `complete_invariance`.
- Section 1, lines 127–156 (fixed-template Mandelbrot set $\mathcal{M}^s$, critical-point and
  critical-value characterizations, closedness, and escape radii): `paramSpace`,
  `closedDiscParamBox`, `fixedTemplateMandelbrot`,
  `mem_fixedTemplateMandelbrot_iff_forall_zero_mem_iteratedFilledJulia`,
  `mem_fixedTemplateMandelbrot_iff_forall_critVal_mem_iteratedFilledJulia`,
  `isClosed_fixedTemplateMandelbrot`, `zero_mem_fixedTemplateMandelbrot`, `templateEscapeRadius`,
  `two_add_four_pow_mul_sub_le_norm_templateComp`.
- Section 2, line 167 (full templates): `IsFullTemplate`.
- Section 3, lines 205–228 (template series metric, parameter product metric, balls, and Hausdorff
  semidistance/distance; limit template $(0, 1, 1, \dots)$ of Theorem 3.2): `templateDist`,
  `tendsto_templateDist_zero_iff`, `limitTemplate`, `dist_param_eq`, `mem_ball_param_iff`,
  `param_hausdorffDist_eq_max_hausdorffSemidist`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_03605

open Bornology Filter Function Metric Polynomial Set
open scoped NNReal Polynomial Topology

/-! ### Unicritical Step Polynomials, Finite Compositions, and Shift Cocycle -/

/-- The monic centered unicritical polynomial $X^{\mathrm{deg}} + C(c) \in \mathbb{C}[X]$. -/
noncomputable def unicriticalStepPoly (c : ℂ) (deg : ℕ) : ℂ[X] :=
  Polynomial.X ^ deg + Polynomial.C c
/-- Definitional unfolding of `unicriticalStepPoly`. -/
theorem unicriticalStepPoly_def (c : ℂ) (deg : ℕ) :
    unicriticalStepPoly c deg = Polynomial.X ^ deg + Polynomial.C c := rfl
/-- The monic centered unicritical map $z \mapsto z^{\mathrm{deg}} + c$ on $\mathbb{C}$. -/
def unicriticalStepMap (c : ℂ) (deg : ℕ) (z : ℂ) : ℂ := z ^ deg + c
/-- Definitional unfolding of `unicriticalStepMap`. -/
theorem unicriticalStepMap_def (c : ℂ) (deg : ℕ) (z : ℂ) :
    unicriticalStepMap c deg z = z ^ deg + c := rfl
/-- Evaluating `unicriticalStepMap` at $0$ yields $c$ when $\mathrm{deg} \ne 0$. -/
@[simp, grind =] theorem unicriticalStepMap_zero {deg : ℕ} (hdeg : deg ≠ 0) (c : ℂ) :
    unicriticalStepMap c deg 0 = c := by simp [unicriticalStepMap_def, zero_pow hdeg]
/-- Evaluating `unicriticalStepPoly` at $z$ agrees with `unicriticalStepMap`. -/
@[simp, grind =] theorem eval_unicriticalStepPoly (c : ℂ) (deg : ℕ) (z : ℂ) :
    (unicriticalStepPoly c deg).eval z = unicriticalStepMap c deg z := by
  simp [unicriticalStepPoly_def, unicriticalStepMap_def]
/-- When $1 \le \mathrm{deg}$, `unicriticalStepPoly c deg` is monic. -/
theorem monic_unicriticalStepPoly {deg : ℕ} (hdeg : 1 ≤ deg) (c : ℂ) :
    (unicriticalStepPoly c deg).Monic :=
  unicriticalStepPoly_def c deg ▸ Polynomial.monic_X_pow_add_C c (by omega)
/-- The natural degree of `unicriticalStepPoly c deg` is `deg`. -/
@[simp, grind =] theorem natDegree_unicriticalStepPoly (c : ℂ) (deg : ℕ) :
    (unicriticalStepPoly c deg).natDegree = deg := by
  cases deg with
  | zero =>
    rw [unicriticalStepPoly_def, pow_zero, ← Polynomial.C_1, ← Polynomial.C_add,
      Polynomial.natDegree_C]
  | succ _ => rw [unicriticalStepPoly_def, Polynomial.natDegree_add_C, Polynomial.natDegree_X_pow]
/-- Every unicritical step map of degree $\mathrm{deg} \ge 1$ is surjective on $\mathbb{C}$. -/
theorem surjective_unicriticalStepMap {deg : ℕ} (hdeg : 1 ≤ deg) (c : ℂ) :
    Function.Surjective (unicriticalStepMap c deg) := fun w ↦ by
  by_cases hw : w - c = 0
  · exact ⟨0, by rw [unicriticalStepMap_zero (by omega)]; exact (sub_eq_zero.mp hw).symm⟩
  · refine ⟨Complex.exp (Complex.log (w - c) / (deg : ℂ)), ?_⟩
    have hne : (deg : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [unicriticalStepMap_def, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hne,
      Complex.exp_log hw, sub_add_cancel]

/-- The polynomial $P^{s,c,\mathrm{deg}}_{m+1}(X) = X^{\mathrm{deg}(s(m))} + C(c(s(m)))$ at
0-indexed step $m$ of $s$. -/
noncomputable def templateStepPoly {D : ℕ} (c : Fin D → ℂ) (deg : Fin D → ℕ) (s : ℕ → Fin D)
    (m : ℕ) : ℂ[X] := unicriticalStepPoly (c (s m)) (deg (s m))
/-- Definitional unfolding of `templateStepPoly`. -/
theorem templateStepPoly_def {D : ℕ} (c : Fin D → ℂ) (deg : Fin D → ℕ) (s : ℕ → Fin D) (m : ℕ) :
    templateStepPoly c deg s m = unicriticalStepPoly (c (s m)) (deg (s m)) := rfl
/-- The complex map $z \mapsto z^{\mathrm{deg}(s(m))} + c(s(m))$ at 0-indexed step $m$ of $s$. -/
def templateStepMap {D : ℕ} (c : Fin D → ℂ) (deg : Fin D → ℕ) (s : ℕ → Fin D) (m : ℕ) (z : ℂ) :
    ℂ := unicriticalStepMap (c (s m)) (deg (s m)) z
/-- Definitional unfolding of `templateStepMap`. -/
theorem templateStepMap_def {D : ℕ} (c : Fin D → ℂ) (deg : Fin D → ℕ) (s : ℕ → Fin D) (m : ℕ)
    (z : ℂ) : templateStepMap c deg s m z = unicriticalStepMap (c (s m)) (deg (s m)) z := rfl
/-- Evaluating `templateStepMap` at $0$ gives $c(s(m))$ when $1 \le \mathrm{deg}(s(m))$. -/
theorem templateStepMap_zero {D : ℕ} (c : Fin D → ℂ) {deg : Fin D → ℕ} (s : ℕ → Fin D) {m : ℕ}
    (hdeg : 1 ≤ deg (s m)) : templateStepMap c deg s m 0 = c (s m) :=
  unicriticalStepMap_zero (by omega) (c (s m))
/-- Evaluating `templateStepPoly` at $z$ agrees with `templateStepMap`. -/
@[simp, grind =] theorem eval_templateStepPoly {D : ℕ} (c : Fin D → ℂ) (deg : Fin D → ℕ)
    (s : ℕ → Fin D) (m : ℕ) (z : ℂ) :
    (templateStepPoly c deg s m).eval z = templateStepMap c deg s m z :=
  eval_unicriticalStepPoly (c (s m)) (deg (s m)) z
/-- Monicity of `templateStepPoly` when $1 \le \mathrm{deg}(s(m))$. -/
theorem monic_templateStepPoly {D : ℕ} (c : Fin D → ℂ) {deg : Fin D → ℕ} (s : ℕ → Fin D) {m : ℕ}
    (hdeg : 1 ≤ deg (s m)) : (templateStepPoly c deg s m).Monic :=
  monic_unicriticalStepPoly hdeg (c (s m))
/-- Natural degree of `templateStepPoly`. -/
@[simp, grind =] theorem natDegree_templateStepPoly {D : ℕ} (c : Fin D → ℂ) (deg : Fin D → ℕ)
    (s : ℕ → Fin D) (m : ℕ) : (templateStepPoly c deg s m).natDegree = deg (s m) :=
  natDegree_unicriticalStepPoly (c (s m)) (deg (s m))

/-- Left shift $\sigma$ on $\{0, \dots, D - 1\}^\infty$, sending $s$ to $k \mapsto s(k + 1)$. -/
def templateShift {D : ℕ} (s : ℕ → Fin D) : ℕ → Fin D := fun k ↦ s (k + 1)
/-- Definitional unfolding of `templateShift`. -/
theorem templateShift_def {D : ℕ} (s : ℕ → Fin D) : templateShift s = fun k ↦ s (k + 1) := rfl
/-- Pointwise evaluation of `templateShift`. -/
@[simp, grind =] theorem templateShift_apply {D : ℕ} (s : ℕ → Fin D) (k : ℕ) :
    templateShift s k = s (k + 1) := rfl
/-- Pointwise formula $(\sigma^{[m]}(s))(k) = s(m + k)$ for iterates of `templateShift`. -/
@[simp, grind =] theorem iterate_templateShift_apply {D : ℕ} (m : ℕ) (s : ℕ → Fin D) (k : ℕ) :
    (templateShift^[m] s) k = s (m + k) := by
  induction m generalizing s k with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply, ih, templateShift_apply]; congr 1; omega
/-- Continuity of `templateShift` in the product topology on $\mathbb{N} \to \mathrm{Fin}\,D$. -/
theorem continuous_templateShift {D : ℕ} : Continuous (templateShift (D := D)) :=
  continuous_pi fun k ↦ continuous_apply (k + 1)

/-- Non-autonomous polynomial composition $Q^{s,c,\mathrm{deg}}_{m,n} \in \mathbb{C}[X]$ from time
$m$ to time $n$ (equal to $X$ when $n \le m$). -/
noncomputable def templateCompPoly {D : ℕ} (c : Fin D → ℂ) (deg : Fin D → ℕ) (s : ℕ → Fin D)
    (m : ℕ) : ℕ → ℂ[X]
  | 0 => Polynomial.X
  | n + 1 =>
    if m ≤ n then (templateStepPoly c deg s n).comp (templateCompPoly c deg s m n)
    else Polynomial.X
/-- Non-autonomous map composition $Q^{s,c,\mathrm{deg}}_{m,n} : \mathbb{C} \to \mathbb{C}$ from
time $m$ to time $n$ (equal to the identity when $n \le m$). -/
def templateComp {D : ℕ} (c : Fin D → ℂ) (deg : Fin D → ℕ) (s : ℕ → Fin D) (m : ℕ) : ℕ → ℂ → ℂ
  | 0, z => z
  | n + 1, z => if m ≤ n then templateStepMap c deg s n (templateComp c deg s m n z) else z
/-- Time-$0$ composition $Q^{s,c,\mathrm{deg}}_n := Q^{s,c,\mathrm{deg}}_{0, n}$. -/
def templateCompZero {D : ℕ} (c : Fin D → ℂ) (deg : Fin D → ℕ) (s : ℕ → Fin D) (n : ℕ)
    (z : ℂ) : ℂ := templateComp c deg s 0 n z
/-- Definitional unfolding of `templateCompZero`. -/
theorem templateCompZero_def {D : ℕ} (c : Fin D → ℂ) (deg : Fin D → ℕ) (s : ℕ → Fin D) (n : ℕ)
    (z : ℂ) : templateCompZero c deg s n z = templateComp c deg s 0 n z := rfl
/-- Unfolding simp lemma for `templateCompZero`. -/
@[simp, grind =] theorem templateCompZero_apply {D : ℕ} (c : Fin D → ℂ) (deg : Fin D → ℕ)
    (s : ℕ → Fin D) (n : ℕ) (z : ℂ) :
    templateCompZero c deg s n z = templateComp c deg s 0 n z := rfl
/-- Base case `templateCompPoly c deg s m 0 = X`. -/
@[simp, grind =] theorem templateCompPoly_zero_right {D : ℕ} (c : Fin D → ℂ) (deg : Fin D → ℕ)
    (s : ℕ → Fin D) (m : ℕ) : templateCompPoly c deg s m 0 = Polynomial.X := rfl
/-- When $n \le m$, `templateCompPoly c deg s m n = X`. -/
theorem templateCompPoly_of_le {D : ℕ} (c : Fin D → ℂ) (deg : Fin D → ℕ) (s : ℕ → Fin D)
    {m n : ℕ} (hnm : n ≤ m) : templateCompPoly c deg s m n = Polynomial.X := by
  cases n with
  | zero => rfl
  | succ n =>
    change (if m ≤ n then _ else Polynomial.X) = Polynomial.X
    exact ite_eq_right_iff.mpr fun hmn ↦ absurd hmn (by omega)
/-- Diagonal evaluation `templateCompPoly c deg s m m = X`. -/
@[simp, grind =] theorem templateCompPoly_self {D : ℕ} (c : Fin D → ℂ) (deg : Fin D → ℕ)
    (s : ℕ → Fin D) (m : ℕ) : templateCompPoly c deg s m m = Polynomial.X :=
  templateCompPoly_of_le c deg s le_rfl
/-- Step recursion of `templateCompPoly` for $m \le n$. -/
theorem templateCompPoly_succ_of_le {D : ℕ} (c : Fin D → ℂ) (deg : Fin D → ℕ) (s : ℕ → Fin D)
    {m n : ℕ} (hmn : m ≤ n) :
    templateCompPoly c deg s m (n + 1) =
      (templateStepPoly c deg s n).comp (templateCompPoly c deg s m n) := by
  change (if m ≤ n then _ else Polynomial.X) = _
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd hmn hnot
/-- Single-step evaluation `templateCompPoly c deg s m (m + 1) = templateStepPoly c deg s m`. -/
@[simp, grind =] theorem templateCompPoly_succ_self {D : ℕ} (c : Fin D → ℂ) (deg : Fin D → ℕ)
    (s : ℕ → Fin D) (m : ℕ) :
    templateCompPoly c deg s m (m + 1) = templateStepPoly c deg s m := by
  rw [templateCompPoly_succ_of_le c deg s le_rfl, templateCompPoly_self, Polynomial.comp_X]
/-- Base case `templateComp c deg s m 0 z = z`. -/
@[simp, grind =] theorem templateComp_zero_right {D : ℕ} (c : Fin D → ℂ) (deg : Fin D → ℕ)
    (s : ℕ → Fin D) (m : ℕ) (z : ℂ) : templateComp c deg s m 0 z = z := rfl
/-- When $n \le m$, `templateComp c deg s m n z = z`. -/
theorem templateComp_of_le {D : ℕ} (c : Fin D → ℂ) (deg : Fin D → ℕ) (s : ℕ → Fin D) {m n : ℕ}
    (hnm : n ≤ m) (z : ℂ) : templateComp c deg s m n z = z := by
  cases n with
  | zero => rfl
  | succ n =>
    change (if m ≤ n then _ else z) = z
    exact ite_eq_right_iff.mpr fun hmn ↦ absurd hmn (by omega)
/-- Diagonal evaluation `templateComp c deg s m m z = z`. -/
@[simp, grind =] theorem templateComp_self {D : ℕ} (c : Fin D → ℂ) (deg : Fin D → ℕ)
    (s : ℕ → Fin D) (m : ℕ) (z : ℂ) : templateComp c deg s m m z = z :=
  templateComp_of_le c deg s le_rfl z
/-- Step recursion of `templateComp` for $m \le n$. -/
theorem templateComp_succ_of_le {D : ℕ} (c : Fin D → ℂ) (deg : Fin D → ℕ) (s : ℕ → Fin D)
    {m n : ℕ} (hmn : m ≤ n) (z : ℂ) :
    templateComp c deg s m (n + 1) z =
      templateStepMap c deg s n (templateComp c deg s m n z) := by
  change (if m ≤ n then _ else z) = _
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd hmn hnot
/-- Single-step evaluation `templateComp c deg s m (m + 1) z = templateStepMap c deg s m z`. -/
@[simp, grind =] theorem templateComp_succ_self {D : ℕ} (c : Fin D → ℂ) (deg : Fin D → ℕ)
    (s : ℕ → Fin D) (m : ℕ) (z : ℂ) :
    templateComp c deg s m (m + 1) z = templateStepMap c deg s m z := by
  rw [templateComp_succ_of_le c deg s le_rfl, templateComp_self]
/-- Evaluating `templateCompPoly` at $z$ agrees everywhere with `templateComp`. -/
@[simp, grind =] theorem eval_templateCompPoly {D : ℕ} (c : Fin D → ℂ) (deg : Fin D → ℕ)
    (s : ℕ → Fin D) (m n : ℕ) (z : ℂ) :
    (templateCompPoly c deg s m n).eval z = templateComp c deg s m n z := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hmn : m ≤ n
    · rw [templateCompPoly_succ_of_le c deg s hmn, templateComp_succ_of_le c deg s hmn,
        Polynomial.eval_comp, eval_templateStepPoly, ih]
    · rw [templateCompPoly_of_le c deg s (by omega), templateComp_of_le c deg s (by omega),
        Polynomial.eval_X]

/-- Congruence of `templateComp` when the step constants and step degrees agree on $[m, n)$. -/
theorem templateComp_congr {D D' : ℕ} {c : Fin D → ℂ} {c' : Fin D' → ℂ} {deg : Fin D → ℕ}
    {deg' : Fin D' → ℕ} {s : ℕ → Fin D} {s' : ℕ → Fin D'} {m n : ℕ}
    (hc : ∀ k, m ≤ k → k < n → c (s k) = c' (s' k))
    (hdeg : ∀ k, m ≤ k → k < n → deg (s k) = deg' (s' k)) (z : ℂ) :
    templateComp c deg s m n z = templateComp c' deg' s' m n z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases hmn : m ≤ n
    · rw [templateComp_succ_of_le c deg s hmn, templateComp_succ_of_le c' deg' s' hmn,
        ih (fun k hmk hkn ↦ hc k hmk (by omega)) (fun k hmk hkn ↦ hdeg k hmk (by omega)),
        templateStepMap_def, templateStepMap_def, hc n hmn (Nat.lt_succ_self n),
        hdeg n hmn (Nat.lt_succ_self n)]
    · rw [templateComp_of_le c deg s (by omega), templateComp_of_le c' deg' s' (by omega)]
/-- Congruence of `templateComp` when two templates agree on $[m, n)$. -/
theorem templateComp_congr_template {D : ℕ} (c : Fin D → ℂ) (deg : Fin D → ℕ) {s s' : ℕ → Fin D}
    {m n : ℕ} (hs : ∀ k, m ≤ k → k < n → s k = s' k) (z : ℂ) :
    templateComp c deg s m n z = templateComp c deg s' m n z :=
  templateComp_congr (fun k hmk hkn ↦ congrArg c (hs k hmk hkn))
    (fun k hmk hkn ↦ congrArg deg (hs k hmk hkn)) z

/-- Non-autonomous cocycle law $Q^s_{k, n}(Q^s_{m, k}(z)) = Q^s_{m, n}(z)$ for $m \le k \le n$. -/
theorem templateComp_comp {D : ℕ} (c : Fin D → ℂ) (deg : Fin D → ℕ) (s : ℕ → Fin D) {m k n : ℕ}
    (hmk : m ≤ k) (hkn : k ≤ n) (z : ℂ) :
    templateComp c deg s k n (templateComp c deg s m k z) = templateComp c deg s m n z := by
  induction n with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; simp
  | succ n ih =>
    rcases eq_or_lt_of_le hkn with rfl | hlt
    · simp
    · have hle : k ≤ n := by omega
      rw [templateComp_succ_of_le c deg s hle, ih hle,
        templateComp_succ_of_le c deg s (hmk.trans hle)]
/-- Polynomial cocycle law $(Q^s_{k, n}).\mathrm{comp}(Q^s_{m, k}) = Q^s_{m, n}$ for
$m \le k \le n$. -/
theorem templateCompPoly_comp {D : ℕ} (c : Fin D → ℂ) (deg : Fin D → ℕ) (s : ℕ → Fin D)
    {m k n : ℕ} (hmk : m ≤ k) (hkn : k ≤ n) :
    (templateCompPoly c deg s k n).comp (templateCompPoly c deg s m k) =
      templateCompPoly c deg s m n :=
  Polynomial.funext fun z ↦ by
    rw [Polynomial.eval_comp, eval_templateCompPoly, eval_templateCompPoly, eval_templateCompPoly,
      templateComp_comp c deg s hmk hkn z]
/-- Shift equivariance $Q^{\sigma^{[m]}(s)}_{a, b}(z) = Q^s_{m + a, m + b}(z)$. -/
theorem templateComp_iterate_shift {D : ℕ} (c : Fin D → ℂ) (deg : Fin D → ℕ) (s : ℕ → Fin D)
    (m a b : ℕ) (z : ℂ) :
    templateComp c deg (templateShift^[m] s) a b z = templateComp c deg s (m + a) (m + b) z := by
  induction b with
  | zero => rw [templateComp_zero_right, add_zero, templateComp_of_le c deg s (Nat.le_add_right ..)]
  | succ b ih =>
    by_cases hab : a ≤ b
    · rw [templateComp_succ_of_le c deg _ hab, ih, show m + (b + 1) = m + b + 1 by omega,
        templateComp_succ_of_le c deg s (Nat.add_le_add_left hab m), templateStepMap_def,
        templateStepMap_def, iterate_templateShift_apply]
    · rw [templateComp_of_le c deg _ (by omega), templateComp_of_le c deg s (by omega)]

/-- Natural degree formula $\mathrm{natDegree}(Q^{s,c,\mathrm{deg}}_{m, n}) =
\prod_{k \in [m, n)} \mathrm{deg}(s(k))$. -/
@[simp, grind =] theorem natDegree_templateCompPoly {D : ℕ} (c : Fin D → ℂ) (deg : Fin D → ℕ)
    (s : ℕ → Fin D) (m n : ℕ) :
    (templateCompPoly c deg s m n).natDegree = ∏ k ∈ Finset.Ico m n, deg (s k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hmn : m ≤ n
    · rw [templateCompPoly_succ_of_le c deg s hmn, Polynomial.natDegree_comp,
        natDegree_templateStepPoly, ih, Finset.prod_Ico_succ_top hmn, mul_comm]
    · rw [templateCompPoly_of_le c deg s (by omega), Polynomial.natDegree_X,
        Finset.Ico_eq_empty (by omega), Finset.prod_empty]
/-- Lower bound $1 \le \mathrm{natDegree}(Q^{s,c,\mathrm{deg}}_{m, n})$ when
$\forall i,\, 1 \le \mathrm{deg}_i$. -/
theorem one_le_natDegree_templateCompPoly {D : ℕ} (c : Fin D → ℂ) {deg : Fin D → ℕ}
    (hdeg : ∀ i, 1 ≤ deg i) (s : ℕ → Fin D) (m n : ℕ) :
    1 ≤ (templateCompPoly c deg s m n).natDegree := by
  rw [natDegree_templateCompPoly]; exact Finset.one_le_prod fun k _ ↦ hdeg (s k)
/-- Exponential lower bound $2^{n - m} \le \mathrm{natDegree}(Q^{s,c,\mathrm{deg}}_{m, n})$ when
$\forall i,\, 2 \le \mathrm{deg}_i$. -/
theorem two_pow_le_natDegree_templateCompPoly {D : ℕ} (c : Fin D → ℂ) {deg : Fin D → ℕ}
    (hdeg : ∀ i, 2 ≤ deg i) (s : ℕ → Fin D) (m n : ℕ) :
    2 ^ (n - m) ≤ (templateCompPoly c deg s m n).natDegree := by
  rw [natDegree_templateCompPoly]
  calc
    2 ^ (n - m) = ∏ _k ∈ Finset.Ico m n, 2 := by rw [Finset.prod_const, Nat.card_Ico]
    _ ≤ ∏ k ∈ Finset.Ico m n, deg (s k) := Finset.prod_le_prod fun k _ ↦ hdeg (s k)
/-- Strict positivity $0 < \mathrm{natDegree}(Q^{s,c,\mathrm{deg}}_{m, n})$ when
$\forall i,\, 1 \le \mathrm{deg}_i$. -/
theorem natDegree_templateCompPoly_pos {D : ℕ} (c : Fin D → ℂ) {deg : Fin D → ℕ}
    (hdeg : ∀ i, 1 ≤ deg i) (s : ℕ → Fin D) (m n : ℕ) :
    0 < (templateCompPoly c deg s m n).natDegree :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_natDegree_templateCompPoly c hdeg s m n)
/-- Every `templateCompPoly` is monic when $\forall i,\, 1 \le \mathrm{deg}_i$. -/
theorem monic_templateCompPoly {D : ℕ} (c : Fin D → ℂ) {deg : Fin D → ℕ} (hdeg : ∀ i, 1 ≤ deg i)
    (s : ℕ → Fin D) (m n : ℕ) : (templateCompPoly c deg s m n).Monic := by
  induction n with
  | zero => exact Polynomial.monic_X
  | succ n ih =>
    by_cases hmn : m ≤ n
    · rw [templateCompPoly_succ_of_le c deg s hmn]
      exact (monic_templateStepPoly c s (hdeg (s n))).comp ih
        (natDegree_templateCompPoly_pos c hdeg s m n).ne'
    · rw [templateCompPoly_of_le c deg s (by omega)]; exact Polynomial.monic_X

/-- Complex differentiability of `templateComp c deg s m n` on $\mathbb{C}$. -/
theorem differentiable_templateComp {D : ℕ} (c : Fin D → ℂ) (deg : Fin D → ℕ) (s : ℕ → Fin D)
    (m n : ℕ) : Differentiable ℂ (templateComp c deg s m n) := by
  have heq : (templateCompPoly c deg s m n).eval = templateComp c deg s m n :=
    funext (eval_templateCompPoly c deg s m n)
  rw [← heq]; exact (templateCompPoly c deg s m n).differentiable
/-- Continuity of `templateComp c deg s m n` on $\mathbb{C}$. -/
theorem continuous_templateComp {D : ℕ} (c : Fin D → ℂ) (deg : Fin D → ℕ) (s : ℕ → Fin D)
    (m n : ℕ) : Continuous (templateComp c deg s m n) :=
  (differentiable_templateComp c deg s m n).continuous

private lemma continuous_pow_discrete {X : Type*} [TopologicalSpace X] {f : X → ℂ} {d : X → ℕ}
    (hf : Continuous f) (hd : Continuous d) : Continuous (fun x ↦ f x ^ d x) := by
  rw [continuous_iff_continuousAt]; intro x₀
  refine (hf.continuousAt.pow (d x₀)).congr_of_eventuallyEq ?_
  filter_upwards [((isOpen_discrete ({d x₀} : Set ℕ)).preimage hd).mem_nhds rfl] with x hx
  change f x ^ d x = f x ^ d x₀
  rw [mem_singleton_iff.mp (mem_preimage.mp hx)]

/-- Joint continuity of $((c, \mathrm{deg}), z) \mapsto Q^{s,c,\mathrm{deg}}_{m,n}(z)$ on
$((\mathrm{Fin}\,D \to \mathbb{C}) \times (\mathrm{Fin}\,D \to \mathbb{N})) \times \mathbb{C}$. -/
theorem continuous_templateComp_param_z {D : ℕ} (s : ℕ → Fin D) (m n : ℕ) :
    Continuous
      (fun q : ((Fin D → ℂ) × (Fin D → ℕ)) × ℂ ↦ templateComp q.1.1 q.1.2 s m n q.2) := by
  induction n with
  | zero => exact continuous_snd
  | succ n ih =>
    by_cases hmn : m ≤ n
    · have heq : (fun q : ((Fin D → ℂ) × (Fin D → ℕ)) × ℂ ↦
          templateComp q.1.1 q.1.2 s m (n + 1) q.2) =
          fun q ↦ (templateComp q.1.1 q.1.2 s m n q.2) ^ (q.1.2 (s n)) + q.1.1 (s n) :=
        funext fun q ↦ by
          rw [templateComp_succ_of_le _ _ s hmn, templateStepMap_def, unicriticalStepMap_def]
      rw [heq]
      exact (continuous_pow_discrete ih
        ((continuous_apply (s n)).comp (continuous_snd.comp continuous_fst))).add
        ((continuous_apply (s n)).comp (continuous_fst.comp continuous_fst))
    · have heq : (fun q : ((Fin D → ℂ) × (Fin D → ℕ)) × ℂ ↦
          templateComp q.1.1 q.1.2 s m (n + 1) q.2) = Prod.snd :=
        funext fun q ↦ templateComp_of_le _ _ s (by omega) q.2
      rw [heq]; exact continuous_snd
/-- Joint continuity of $(c, z) \mapsto Q^{s,c,\mathrm{deg}}_{m,n}(z)$ for a fixed degree vector. -/
theorem continuous_templateComp_cz {D : ℕ} (deg : Fin D → ℕ) (s : ℕ → Fin D) (m n : ℕ) :
    Continuous (fun p : (Fin D → ℂ) × ℂ ↦ templateComp p.1 deg s m n p.2) :=
  (continuous_templateComp_param_z s m n).comp
    ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
/-- Continuity of $(c, \mathrm{deg}) \mapsto Q^{s,c,\mathrm{deg}}_{m,n}(z)$ for fixed $z$. -/
theorem continuous_templateComp_param {D : ℕ} (s : ℕ → Fin D) (m n : ℕ) (z : ℂ) :
    Continuous (fun p : (Fin D → ℂ) × (Fin D → ℕ) ↦ templateComp p.1 p.2 s m n z) :=
  (continuous_templateComp_param_z s m n).comp (continuous_id.prodMk continuous_const)

/-- Surjectivity of `templateComp c deg s m n` when $\forall i,\, 1 \le \mathrm{deg}_i$. -/
theorem surjective_templateComp {D : ℕ} (c : Fin D → ℂ) {deg : Fin D → ℕ} (hdeg : ∀ i, 1 ≤ deg i)
    (s : ℕ → Fin D) (m n : ℕ) : Function.Surjective (templateComp c deg s m n) := by
  induction n with
  | zero => exact Function.surjective_id
  | succ n ih =>
    by_cases hmn : m ≤ n
    · intro w
      obtain ⟨u, hu⟩ := surjective_unicriticalStepMap (hdeg (s n)) (c (s n)) w
      obtain ⟨z, hz⟩ := ih u
      exact ⟨z, by rw [templateComp_succ_of_le c deg s hmn, hz, templateStepMap_def, hu]⟩
    · exact fun w ↦ ⟨w, templateComp_of_le c deg s (by omega) w⟩

/-- Open-mapping property of `templateComp c deg s m n` for all $m, n \in \mathbb{N}$ when
$\forall i,\, 1 \le \mathrm{deg}_i$. -/
theorem isOpenMap_templateComp {D : ℕ} {c : Fin D → ℂ} {deg : Fin D → ℕ} (hdeg : ∀ i, 1 ≤ deg i)
    (s : ℕ → Fin D) (m n : ℕ) : IsOpenMap (templateComp c deg s m n) := by
  have heq : (templateCompPoly c deg s m n).eval = templateComp c deg s m n :=
    funext (eval_templateCompPoly c deg s m n)
  rw [← heq]; exact Polynomial.isOpenMap_eval (natDegree_templateCompPoly_pos c hdeg s m n)

/-! ### Iterated Basin of Infinity, Iterated Filled Julia Set, Iterated Julia Set, Escape Radii -/

/-- The iterated basin of infinity $\mathcal{A}^{s,c,\mathrm{deg}}_{\infty, m}$ at time $m$,
consisting of points possessing a neighborhood on which $n \mapsto Q^{s,c,\mathrm{deg}}_{m, n}$
diverges locally uniformly to $\infty$. -/
def iteratedBasinInf {D : ℕ} (c : Fin D → ℂ) (deg : Fin D → ℕ) (s : ℕ → Fin D) (m : ℕ) : Set ℂ :=
  {z : ℂ | ∃ U ∈ 𝓝 z,
    Dynamics.TendstoLocallyUniformlyCoboundedOn (fun n ↦ templateComp c deg s m n) U}
/-- Definitional unfolding of `iteratedBasinInf`. -/
theorem iteratedBasinInf_def {D : ℕ} (c : Fin D → ℂ) (deg : Fin D → ℕ) (s : ℕ → Fin D) (m : ℕ) :
    iteratedBasinInf c deg s m =
      {z : ℂ | ∃ U ∈ 𝓝 z,
        Dynamics.TendstoLocallyUniformlyCoboundedOn (fun n ↦ templateComp c deg s m n) U} := rfl
/-- Membership characterization for `iteratedBasinInf`. -/
@[simp, grind =] theorem mem_iteratedBasinInf_iff {D : ℕ} {c : Fin D → ℂ} {deg : Fin D → ℕ}
    {s : ℕ → Fin D} {m : ℕ} {z : ℂ} :
    z ∈ iteratedBasinInf c deg s m ↔ ∃ U ∈ 𝓝 z,
      Dynamics.TendstoLocallyUniformlyCoboundedOn (fun n ↦ templateComp c deg s m n) U := Iff.rfl

/-- The iterated filled Julia set $\mathcal{K}^{s,c,\mathrm{deg}}_m$ at time $m$, consisting of
points $z \in \mathbb{C}$ whose forward orbit $\{Q^{s,c,\mathrm{deg}}_{m, n}(z) \mid m \le n\}$ is
bounded. -/
def iteratedFilledJulia {D : ℕ} (c : Fin D → ℂ) (deg : Fin D → ℕ) (s : ℕ → Fin D) (m : ℕ) :
    Set ℂ :=
  {z : ℂ | Bornology.IsBounded {w : ℂ | ∃ n, m ≤ n ∧ w = templateComp c deg s m n z}}
/-- Definitional unfolding of `iteratedFilledJulia`. -/
theorem iteratedFilledJulia_def {D : ℕ} (c : Fin D → ℂ) (deg : Fin D → ℕ) (s : ℕ → Fin D)
    (m : ℕ) :
    iteratedFilledJulia c deg s m =
      {z : ℂ | Bornology.IsBounded {w : ℂ | ∃ n, m ≤ n ∧ w = templateComp c deg s m n z}} := rfl
/-- Membership characterization for `iteratedFilledJulia`. -/
@[simp, grind =] theorem mem_iteratedFilledJulia_iff {D : ℕ} {c : Fin D → ℂ} {deg : Fin D → ℕ}
    {s : ℕ → Fin D} {m : ℕ} {z : ℂ} :
    z ∈ iteratedFilledJulia c deg s m ↔
      Bornology.IsBounded {w : ℂ | ∃ n, m ≤ n ∧ w = templateComp c deg s m n z} := Iff.rfl

/-- The iterated Julia set $\mathcal{J}^{s,c,\mathrm{deg}}_m :=
\partial \mathcal{K}^{s,c,\mathrm{deg}}_m$ at time $m$. -/
noncomputable def iteratedJulia {D : ℕ} (c : Fin D → ℂ) (deg : Fin D → ℕ) (s : ℕ → Fin D)
    (m : ℕ) : Set ℂ := frontier (iteratedFilledJulia c deg s m)
/-- Definitional unfolding of `iteratedJulia`. -/
theorem iteratedJulia_def {D : ℕ} (c : Fin D → ℂ) (deg : Fin D → ℕ) (s : ℕ → Fin D) (m : ℕ) :
    iteratedJulia c deg s m = frontier (iteratedFilledJulia c deg s m) := rfl
/-- Membership characterization for `iteratedJulia`. -/
@[simp, grind =] theorem mem_iteratedJulia_iff {D : ℕ} {c : Fin D → ℂ} {deg : Fin D → ℕ}
    {s : ℕ → Fin D} {m : ℕ} {z : ℂ} :
    z ∈ iteratedJulia c deg s m ↔ z ∈ frontier (iteratedFilledJulia c deg s m) := Iff.rfl

/-- The time-$0$ basin of infinity $\mathcal{A}^{s,c,\mathrm{deg}}_\infty$. -/
def basinInf {D : ℕ} (c : Fin D → ℂ) (deg : Fin D → ℕ) (s : ℕ → Fin D) : Set ℂ :=
  iteratedBasinInf c deg s 0
/-- Definitional unfolding of `basinInf`. -/
theorem basinInf_def {D : ℕ} (c : Fin D → ℂ) (deg : Fin D → ℕ) (s : ℕ → Fin D) :
    basinInf c deg s = iteratedBasinInf c deg s 0 := rfl
/-- The time-$0$ filled Julia set $\mathcal{K}^{s,c,\mathrm{deg}}$. -/
def filledJulia {D : ℕ} (c : Fin D → ℂ) (deg : Fin D → ℕ) (s : ℕ → Fin D) : Set ℂ :=
  iteratedFilledJulia c deg s 0
/-- Definitional unfolding of `filledJulia`. -/
theorem filledJulia_def {D : ℕ} (c : Fin D → ℂ) (deg : Fin D → ℕ) (s : ℕ → Fin D) :
    filledJulia c deg s = iteratedFilledJulia c deg s 0 := rfl
/-- The time-$0$ Julia set $\mathcal{J}^{s,c,\mathrm{deg}}$. -/
noncomputable def juliaSet {D : ℕ} (c : Fin D → ℂ) (deg : Fin D → ℕ) (s : ℕ → Fin D) : Set ℂ :=
  iteratedJulia c deg s 0
/-- Definitional unfolding of `juliaSet`. -/
theorem juliaSet_def {D : ℕ} (c : Fin D → ℂ) (deg : Fin D → ℕ) (s : ℕ → Fin D) :
    juliaSet c deg s = iteratedJulia c deg s 0 := rfl

/-- Shift identification $\mathcal{A}^{\sigma^{[m]}(s)}_\infty = \mathcal{A}^s_{\infty, m}$. -/
@[simp, grind =] theorem basinInf_iterate_shift {D : ℕ} (c : Fin D → ℂ) (deg : Fin D → ℕ)
    (s : ℕ → Fin D) (m : ℕ) :
    basinInf c deg (templateShift^[m] s) = iteratedBasinInf c deg s m := by
  symm; ext z; simp only [basinInf_def, mem_iteratedBasinInf_iff]
  refine exists_congr fun U ↦ and_congr_right fun _ ↦ ?_
  simp only [Dynamics.tendstoLocallyUniformlyCoboundedOn_iff]
  refine forall_congr' fun K ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
    forall_congr' fun M ↦ ?_
  simp only [Filter.eventually_atTop]
  exact ⟨fun ⟨N, hN⟩ ↦ ⟨N, fun k hk w hw ↦ by
      rw [templateComp_iterate_shift, add_zero]; exact hN (m + k) (by omega) w hw⟩,
    fun ⟨N, hN⟩ ↦ ⟨m + N, fun n hn w hw ↦ by
      have h := hN (n - m) (by omega) w hw
      rwa [templateComp_iterate_shift, add_zero, Nat.add_sub_of_le (by omega)] at h⟩⟩

/-- Shift identification $\mathcal{K}^{\sigma^{[m]}(s)} = \mathcal{K}^s_m$. -/
@[simp, grind =] theorem filledJulia_iterate_shift {D : ℕ} (c : Fin D → ℂ) (deg : Fin D → ℕ)
    (s : ℕ → Fin D) (m : ℕ) :
    filledJulia c deg (templateShift^[m] s) = iteratedFilledJulia c deg s m := by
  symm; ext z; simp only [filledJulia_def, mem_iteratedFilledJulia_iff]
  have hset : {w : ℂ | ∃ n, m ≤ n ∧ w = templateComp c deg s m n z} =
      {w : ℂ | ∃ n, 0 ≤ n ∧ w = templateComp c deg (templateShift^[m] s) 0 n z} := by
    ext w; simp only [mem_ofPred_eq]
    exact ⟨fun ⟨n, hmn, hw⟩ ↦ ⟨n - m, Nat.zero_le _, by
        rw [templateComp_iterate_shift, add_zero, Nat.add_sub_of_le hmn, hw]⟩,
      fun ⟨k, _, hw⟩ ↦ ⟨m + k, Nat.le_add_right m k, by
        rw [templateComp_iterate_shift, add_zero] at hw; exact hw⟩⟩
  rw [hset]

/-- Shift identification $\mathcal{J}^{\sigma^{[m]}(s)} = \mathcal{J}^s_m$. -/
@[simp, grind =] theorem juliaSet_iterate_shift {D : ℕ} (c : Fin D → ℂ) (deg : Fin D → ℕ)
    (s : ℕ → Fin D) (m : ℕ) :
    juliaSet c deg (templateShift^[m] s) = iteratedJulia c deg s m := by
  rw [juliaSet_def, iteratedJulia_def, iteratedJulia_def, ← filledJulia_def,
    filledJulia_iterate_shift]

/-- Uniform escape radius $R_c := \max(2, \sup_i \lVert c_i \rVert) + 1$ ($R_c = 3$ when
$D = 0$). -/
noncomputable def templateEscapeRadius {D : ℕ} (c : Fin D → ℂ) : ℝ :=
  max 2 ↑(Finset.univ.sup fun i : Fin D ↦ ‖c i‖₊) + 1
/-- Definitional unfolding of `templateEscapeRadius`. -/
theorem templateEscapeRadius_def {D : ℕ} (c : Fin D → ℂ) :
    templateEscapeRadius c = max 2 ↑(Finset.univ.sup fun i : Fin D ↦ ‖c i‖₊) + 1 := rfl
/-- Lower bound $3 \le R_c$ for every $c : \mathrm{Fin}\,D \to \mathbb{C}$. -/
theorem three_le_templateEscapeRadius {D : ℕ} (c : Fin D → ℂ) : 3 ≤ templateEscapeRadius c := by
  rw [templateEscapeRadius_def]
  linarith [le_max_left 2 (↑(Finset.univ.sup fun i : Fin D ↦ ‖c i‖₊) : ℝ)]
/-- Strict positivity $0 < R_c$ of `templateEscapeRadius`. -/
theorem templateEscapeRadius_pos {D : ℕ} (c : Fin D → ℂ) : 0 < templateEscapeRadius c := by
  linarith [three_le_templateEscapeRadius c]
/-- Every coordinate $c_i$ satisfies $\lVert c_i \rVert + 1 \le R_c$. -/
theorem norm_add_one_le_templateEscapeRadius {D : ℕ} (c : Fin D → ℂ) (i : Fin D) :
    ‖c i‖ + 1 ≤ templateEscapeRadius c := by
  rw [templateEscapeRadius_def]
  have hsup : ‖c i‖ ≤ (↑(Finset.univ.sup fun j : Fin D ↦ ‖c j‖₊) : ℝ) := by
    exact_mod_cast Finset.le_sup (f := fun j : Fin D ↦ ‖c j‖₊) (Finset.mem_univ i)
  linarith [le_max_right 2 (↑(Finset.univ.sup fun j : Fin D ↦ ‖c j‖₊) : ℝ)]

private lemma continuous_finset_sup_nnreal {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ≥0} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup fun i ↦ f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sup_empty] using continuous_const
  | insert a t _ ih =>
    have heq : (fun x ↦ (Insert.insert a t).sup fun i ↦ f i x) =
        fun x ↦ max (f a x) (t.sup fun i ↦ f i x) := funext fun _ ↦ Finset.sup_insert
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).max
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `templateEscapeRadius` on $\mathrm{Fin}\,D \to \mathbb{C}$. -/
theorem continuous_templateEscapeRadius {D : ℕ} :
    Continuous (templateEscapeRadius (D := D)) :=
  (continuous_const.max (NNReal.continuous_coe.comp
    (continuous_finset_sup_nnreal Finset.univ fun i _ ↦ (continuous_apply i).nnNorm))).add
    continuous_const

private lemma norm_sub_le_norm_add (u v : ℂ) : ‖u‖ - ‖v‖ ≤ ‖u + v‖ := by
  simpa only [sub_neg_eq_add, norm_neg] using norm_sub_norm_le u (-v)

private lemma two_mul_norm_le_norm_templateStepMap {D : ℕ} {c : Fin D → ℂ} {deg : Fin D → ℕ}
    (hdeg : ∀ i, 2 ≤ deg i) (s : ℕ → Fin D) (n : ℕ) {z : ℂ} (hz : templateEscapeRadius c ≤ ‖z‖) :
    2 * ‖z‖ ≤ ‖templateStepMap c deg s n z‖ := by
  have hz3 : 3 ≤ ‖z‖ := (three_le_templateEscapeRadius c).trans hz
  have hc_le : ‖c (s n)‖ ≤ ‖z‖ := by linarith [norm_add_one_le_templateEscapeRadius c (s n)]
  have hpow : ‖z‖ ^ 2 ≤ ‖z‖ ^ deg (s n) := pow_le_pow_right₀ (by linarith) (hdeg (s n))
  have htri : ‖z‖ ^ deg (s n) - ‖c (s n)‖ ≤ ‖templateStepMap c deg s n z‖ := by
    rw [templateStepMap_def, unicriticalStepMap_def]
    simpa only [norm_pow] using norm_sub_le_norm_add (z ^ deg (s n)) (c (s n))
  nlinarith

/-- Uniform escape expansion $2^{n - m} \lVert z \rVert \le
\lVert Q^{s,c,\mathrm{deg}}_{m, n}(z) \rVert$ for $R_c \le \lVert z \rVert$, $m \le n$, and
$\forall i,\, 2 \le \mathrm{deg}_i$. -/
theorem two_pow_mul_norm_le_norm_templateComp {D : ℕ} {c : Fin D → ℂ} {deg : Fin D → ℕ}
    (hdeg : ∀ i, 2 ≤ deg i) (s : ℕ → Fin D) {m n : ℕ} (hmn : m ≤ n) {z : ℂ}
    (hz : templateEscapeRadius c ≤ ‖z‖) :
    2 ^ (n - m) * ‖z‖ ≤ ‖templateComp c deg s m n z‖ := by
  induction n with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0; simp
  | succ n ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · simp
    · have hle : m ≤ n := by omega
      have hih := ih hle
      have hw : templateEscapeRadius c ≤ ‖templateComp c deg s m n z‖ := by
        have h1 : 1 * ‖z‖ ≤ 2 ^ (n - m) * ‖z‖ :=
          mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num)) (norm_nonneg z)
        linarith
      rw [templateComp_succ_of_le c deg s hle, show n + 1 - m = (n - m) + 1 by omega, pow_succ',
        mul_assoc]
      exact (mul_le_mul_of_nonneg_left hih (by norm_num)).trans
        (two_mul_norm_le_norm_templateStepMap hdeg s n hw)

private lemma two_add_four_mul_le_norm_templateStepMap {D : ℕ} {c : Fin D → ℂ} {deg : Fin D → ℕ}
    (hdeg : ∀ i, 2 ≤ deg i) (hc : ∀ i, ‖c i‖ ≤ 2) (s : ℕ → Fin D) (n : ℕ) {A : ℝ} (hA : 0 ≤ A)
    {w : ℂ} (hw : 2 + A ≤ ‖w‖) : 2 + 4 * A ≤ ‖templateStepMap c deg s n w‖ := by
  have hpow : ‖w‖ ^ 2 ≤ ‖w‖ ^ deg (s n) := pow_le_pow_right₀ (by linarith) (hdeg (s n))
  have htri : ‖w‖ ^ deg (s n) - ‖c (s n)‖ ≤ ‖templateStepMap c deg s n w‖ := by
    rw [templateStepMap_def, unicriticalStepMap_def]
    simpa only [norm_pow] using norm_sub_le_norm_add (w ^ deg (s n)) (c (s n))
  nlinarith [hc (s n), sq_nonneg A]

/-- **Sharp $R = 2$ escape growth**: if $\forall i,\, 2 \le \mathrm{deg}_i$,
$\forall i,\, \lVert c_i \rVert \le 2$, and $2 \le \lVert z \rVert$, then
$2 + 4^k (\lVert z \rVert - 2) \le \lVert Q^{s,c,\mathrm{deg}}_{m, m + k}(z) \rVert$. -/
theorem two_add_four_pow_mul_sub_le_norm_templateComp {D : ℕ} {c : Fin D → ℂ} {deg : Fin D → ℕ}
    (hdeg : ∀ i, 2 ≤ deg i) (hc : ∀ i, ‖c i‖ ≤ 2) (s : ℕ → Fin D) (m : ℕ) {z : ℂ}
    (hz : 2 ≤ ‖z‖) (k : ℕ) :
    2 + 4 ^ k * (‖z‖ - 2) ≤ ‖templateComp c deg s m (m + k) z‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show m + (k + 1) = (m + k) + 1 by omega,
      templateComp_succ_of_le c deg s (Nat.le_add_right m k), pow_succ', mul_assoc]
    exact two_add_four_mul_le_norm_templateStepMap hdeg hc s (m + k)
      (mul_nonneg (by positivity) (sub_nonneg.mpr hz)) ih

/-- Under $\forall i,\, 2 \le \mathrm{deg}_i$ and $\forall i,\, \lVert c_i \rVert \le 2$, every
$z$ with $2 < \lVert z \rVert$ satisfies $\lim_{n \to \infty} \lVert Q^s_{m, n}(z) \rVert =
+\infty$. -/
theorem tendsto_norm_templateComp_atTop_of_two_lt {D : ℕ} {c : Fin D → ℂ} {deg : Fin D → ℕ}
    (hdeg : ∀ i, 2 ≤ deg i) (hc : ∀ i, ‖c i‖ ≤ 2) (s : ℕ → Fin D) (m : ℕ) {z : ℂ}
    (hz : 2 < ‖z‖) : Tendsto (fun n ↦ ‖templateComp c deg s m n z‖) atTop atTop := by
  have htend : Tendsto (fun k : ℕ ↦ 2 + (4 : ℝ) ^ k * (‖z‖ - 2)) atTop atTop :=
    tendsto_atTop_add_const_left atTop 2
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const (sub_pos.mpr hz))
  rw [Filter.tendsto_atTop] at htend ⊢; intro M
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (htend M)
  refine Filter.eventually_atTop.mpr ⟨m + K, fun n hn ↦ ?_⟩
  have hgrow := two_add_four_pow_mul_sub_le_norm_templateComp hdeg hc s m hz.le (n - m)
  rw [Nat.add_sub_of_le (by omega)] at hgrow
  exact (hK (n - m) (by omega)).trans hgrow

/-- Every iterated basin of infinity $\mathcal{A}^{s,c,\mathrm{deg}}_{\infty, m}$ is open. -/
theorem isOpen_iteratedBasinInf {D : ℕ} (c : Fin D → ℂ) (deg : Fin D → ℕ) (s : ℕ → Fin D)
    (m : ℕ) : IsOpen (iteratedBasinInf c deg s m) := by
  rw [isOpen_iff_forall_mem_open]
  rintro z ⟨U, hU_nhds, hU_esc⟩
  exact ⟨interior U, fun w hw ↦ ⟨interior U, isOpen_interior.mem_nhds hw,
    hU_esc.mono interior_subset⟩, isOpen_interior, mem_interior_iff_mem_nhds.mpr hU_nhds⟩

private lemma eventually_forall_finset {α ι : Type*} {l : Filter α} {t : Finset ι}
    {P : ι → α → Prop} (h : ∀ i ∈ t, ∀ᶠ a in l, P i a) : ∀ᶠ a in l, ∀ i ∈ t, P i a := by
  classical
  induction t using Finset.induction_on with
  | empty => exact Eventually.of_forall fun _ _ hi ↦ False.elim (Finset.notMem_empty _ hi)
  | insert b u _ ih =>
    filter_upwards [h b (Finset.mem_insert_self b u),
      ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)] with a hb hu i hi
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact hb
    · exact hu i hi'

/-- Locally uniform divergence to $\infty$ holds globally on $\mathcal{A}^s_{\infty, m}$. -/
theorem tendstoLocallyUniformlyCoboundedOn_iteratedBasinInf {D : ℕ} (c : Fin D → ℂ)
    (deg : Fin D → ℕ) (s : ℕ → Fin D) (m : ℕ) :
    Dynamics.TendstoLocallyUniformlyCoboundedOn (fun n ↦ templateComp c deg s m n)
      (iteratedBasinInf c deg s m) := by
  rw [Dynamics.tendstoLocallyUniformlyCoboundedOn_iff]; intro K hK_sub hK_cpt M
  have hex : ∀ x : K, ∃ r > 0,
      ∀ᶠ n in atTop, ∀ w ∈ closedBall x.1 r, M ≤ ‖templateComp c deg s m n w‖ := fun ⟨z, hzK⟩ ↦ by
    obtain ⟨U, hU_nhds, hU_esc⟩ := hK_sub hzK
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU_nhds
    exact ⟨r / 2, half_pos hr, hU_esc (closedBall z (r / 2))
      ((closedBall_subset_ball (half_lt_self hr)).trans hrU) (isCompact_closedBall z (r / 2)) M⟩
  choose r hr_pos hr_ev using hex
  obtain ⟨t, ht⟩ := hK_cpt.elim_finite_subcover (fun x : K ↦ ball x.1 (r x))
    (fun _ ↦ isOpen_ball) fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (hr_pos ⟨z, hz⟩)⟩
  filter_upwards [eventually_forall_finset fun x (_ : x ∈ t) ↦ hr_ev x] with n hn w hw
  obtain ⟨x, hx_t, hwx⟩ := mem_iUnion₂.mp (ht hw)
  exact hn x hx_t w (ball_subset_closedBall hwx)

private lemma mem_iteratedBasinInf_of_escapeRadius_lt_comp {D : ℕ} {c : Fin D → ℂ}
    {deg : Fin D → ℕ} (hdeg : ∀ i, 2 ≤ deg i) {s : ℕ → Fin D} {m N : ℕ} (hmN : m ≤ N) {z : ℂ}
    (hgt : templateEscapeRadius c < ‖templateComp c deg s m N z‖) :
    z ∈ iteratedBasinInf c deg s m := by
  let U : Set ℂ := templateComp c deg s m N ⁻¹' {u : ℂ | templateEscapeRadius c < ‖u‖}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).preimage (continuous_templateComp c deg s m N)
  refine ⟨U, hU_open.mem_nhds hgt, Dynamics.tendstoLocallyUniformlyCoboundedOn_iff.mpr ?_⟩
  intro _ hKU _ M
  have htend : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k * templateEscapeRadius c) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const (templateEscapeRadius_pos c)
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp htend) M)
  refine Filter.eventually_atTop.mpr ⟨N + K₀, fun n hn w hw ↦ ?_⟩
  have hwU : templateEscapeRadius c ≤ ‖templateComp c deg s m N w‖ := (hKU hw).le
  have hN_le : N ≤ n := by omega
  rw [(templateComp_comp c deg s hmN hN_le w).symm]
  exact (hK₀ (n - N) (by omega)).trans
    ((mul_le_mul_of_nonneg_left hwU (by positivity)).trans
      (two_pow_mul_norm_le_norm_templateComp hdeg s hN_le hwU))

/-- Pointwise divergence equivalence for `iteratedBasinInf` when
$\forall i,\, 2 \le \mathrm{deg}_i$:
$z \in \mathcal{A}^s_{\infty, m} \iff \lim_{n \to \infty} \lVert Q^s_{m, n}(z) \rVert = +\infty$.
-/
theorem mem_iteratedBasinInf_iff_tendsto_norm {D : ℕ} {c : Fin D → ℂ} {deg : Fin D → ℕ}
    (hdeg : ∀ i, 2 ≤ deg i) {s : ℕ → Fin D} {m : ℕ} {z : ℂ} :
    z ∈ iteratedBasinInf c deg s m ↔
      Tendsto (fun n ↦ ‖templateComp c deg s m n z‖) atTop atTop := by
  refine ⟨fun ⟨U, hU_nhds, hU_esc⟩ ↦ Filter.tendsto_atTop.mpr fun M ↦ ?_, fun htend ↦ ?_⟩
  · filter_upwards [hU_esc {z} (singleton_subset_iff.mpr (mem_of_mem_nhds hU_nhds))
      isCompact_singleton M] with n hn
    exact hn z (mem_singleton z)
  · obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
      ((Filter.tendsto_atTop.mp htend) (templateEscapeRadius c + 1))
    exact mem_iteratedBasinInf_of_escapeRadius_lt_comp hdeg (le_max_left m N₀)
      (by linarith [hN₀ (max m N₀) (le_max_right m N₀)])

/-- Time-$0$ divergence characterization of `basinInf`. -/
theorem mem_basinInf_iff_tendsto_norm {D : ℕ} {c : Fin D → ℂ} {deg : Fin D → ℕ}
    (hdeg : ∀ i, 2 ≤ deg i) {s : ℕ → Fin D} {z : ℂ} :
    z ∈ basinInf c deg s ↔ Tendsto (fun n ↦ ‖templateComp c deg s 0 n z‖) atTop atTop :=
  mem_iteratedBasinInf_iff_tendsto_norm hdeg

/-- Sharp $R = 2$ escape criterion for `iteratedBasinInf`: if $\forall i,\, 2 \le \mathrm{deg}_i$,
$\forall i,\, \lVert c_i \rVert \le 2$, and $2 < \lVert z \rVert$, then
$z \in \mathcal{A}^s_{\infty, m}$. -/
theorem mem_iteratedBasinInf_of_two_lt {D : ℕ} {c : Fin D → ℂ} {deg : Fin D → ℕ}
    (hdeg : ∀ i, 2 ≤ deg i) (hc : ∀ i, ‖c i‖ ≤ 2) (s : ℕ → Fin D) (m : ℕ) {z : ℂ}
    (hz : 2 < ‖z‖) : z ∈ iteratedBasinInf c deg s m :=
  (mem_iteratedBasinInf_iff_tendsto_norm hdeg).mpr
    (tendsto_norm_templateComp_atTop_of_two_lt hdeg hc s m hz)

/-- Time-$0$ sharp $R = 2$ escape criterion for `basinInf`. -/
theorem mem_basinInf_of_two_lt {D : ℕ} {c : Fin D → ℂ} {deg : Fin D → ℕ}
    (hdeg : ∀ i, 2 ≤ deg i) (hc : ∀ i, ‖c i‖ ≤ 2) (s : ℕ → Fin D) {z : ℂ} (hz : 2 < ‖z‖) :
    z ∈ basinInf c deg s := mem_iteratedBasinInf_of_two_lt hdeg hc s 0 hz

/-- Uniform escape-radius characterization of `iteratedFilledJulia` when
$\forall i,\, 2 \le \mathrm{deg}_i$:
$z \in \mathcal{K}^s_m \iff \forall n \ge m,\; \lVert Q^s_{m, n}(z) \rVert \le R_c$. -/
theorem mem_iteratedFilledJulia_iff_forall_norm_le {D : ℕ} {c : Fin D → ℂ} {deg : Fin D → ℕ}
    (hdeg : ∀ i, 2 ≤ deg i) {s : ℕ → Fin D} {m : ℕ} {z : ℂ} :
    z ∈ iteratedFilledJulia c deg s m ↔
      ∀ n, m ≤ n → ‖templateComp c deg s m n z‖ ≤ templateEscapeRadius c := by
  rw [mem_iteratedFilledJulia_iff]
  constructor
  · intro hbdd n hmn
    by_contra hlt; push Not at hlt
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
    have htend := (mem_iteratedBasinInf_iff_tendsto_norm hdeg).mp
      (mem_iteratedBasinInf_of_escapeRadius_lt_comp hdeg hmn hlt)
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp htend) (C + 1))
    have hleC : ‖templateComp c deg s m (max m N₀) z‖ ≤ C := hC _ ⟨max m N₀, le_max_left m N₀, rfl⟩
    linarith [hN₀ (max m N₀) (le_max_right m N₀)]
  · intro hle
    refine (isBounded_closedBall (x := (0 : ℂ)) (r := templateEscapeRadius c)).subset ?_
    rintro _ ⟨n, hmn, rfl⟩; simpa [mem_closedBall, dist_zero_right] using hle n hmn

/-- Time-$0$ uniform escape-radius characterization of `filledJulia`. -/
theorem mem_filledJulia_iff_forall_norm_le {D : ℕ} {c : Fin D → ℂ} {deg : Fin D → ℕ}
    (hdeg : ∀ i, 2 ≤ deg i) {s : ℕ → Fin D} {z : ℂ} :
    z ∈ filledJulia c deg s ↔ ∀ n, ‖templateComp c deg s 0 n z‖ ≤ templateEscapeRadius c := by
  rw [filledJulia_def, mem_iteratedFilledJulia_iff_forall_norm_le hdeg]
  exact ⟨fun h n ↦ h n (Nat.zero_le n), fun h n _ ↦ h n⟩

/-- Complement identity $(\mathcal{A}^s_{\infty, m})^c = \mathcal{K}^s_m$ when
$\forall i,\, 2 \le \mathrm{deg}_i$. -/
theorem compl_iteratedBasinInf {D : ℕ} {c : Fin D → ℂ} {deg : Fin D → ℕ} (hdeg : ∀ i, 2 ≤ deg i)
    (s : ℕ → Fin D) (m : ℕ) : (iteratedBasinInf c deg s m)ᶜ = iteratedFilledJulia c deg s m := by
  ext z; rw [mem_compl_iff, mem_iteratedFilledJulia_iff_forall_norm_le hdeg]
  refine ⟨fun hnot n hmn ↦ by_contra fun hlt ↦
    hnot (mem_iteratedBasinInf_of_escapeRadius_lt_comp hdeg hmn (not_le.mp hlt)),
    fun hle hz_bas ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((Filter.tendsto_atTop.mp ((mem_iteratedBasinInf_iff_tendsto_norm hdeg).mp hz_bas))
      (templateEscapeRadius c + 1))
  linarith [hle (max m N₀) (le_max_left m N₀), hN₀ (max m N₀) (le_max_right m N₀)]
/-- Complement identity $(\mathcal{K}^s_m)^c = \mathcal{A}^s_{\infty, m}$ when
$\forall i,\, 2 \le \mathrm{deg}_i$. -/
theorem compl_iteratedFilledJulia {D : ℕ} {c : Fin D → ℂ} {deg : Fin D → ℕ}
    (hdeg : ∀ i, 2 ≤ deg i) (s : ℕ → Fin D) (m : ℕ) :
    (iteratedFilledJulia c deg s m)ᶜ = iteratedBasinInf c deg s m := by
  rw [← compl_iteratedBasinInf hdeg s m, compl_compl]
/-- Time-$0$ complement identity $(\mathcal{A}^s_\infty)^c = \mathcal{K}^s$. -/
theorem compl_basinInf {D : ℕ} {c : Fin D → ℂ} {deg : Fin D → ℕ} (hdeg : ∀ i, 2 ≤ deg i)
    (s : ℕ → Fin D) : (basinInf c deg s)ᶜ = filledJulia c deg s :=
  compl_iteratedBasinInf hdeg s 0
/-- Time-$0$ complement identity $(\mathcal{K}^s)^c = \mathcal{A}^s_\infty$. -/
theorem compl_filledJulia {D : ℕ} {c : Fin D → ℂ} {deg : Fin D → ℕ} (hdeg : ∀ i, 2 ≤ deg i)
    (s : ℕ → Fin D) : (filledJulia c deg s)ᶜ = basinInf c deg s :=
  compl_iteratedFilledJulia hdeg s 0

/-- Sharp $R = 2$ exclusion from `iteratedFilledJulia`: if $\forall i,\, 2 \le \mathrm{deg}_i$,
$\forall i,\, \lVert c_i \rVert \le 2$, and $2 < \lVert z \rVert$, then $z \notin \mathcal{K}^s_m$.
-/
theorem notMem_iteratedFilledJulia_of_two_lt {D : ℕ} {c : Fin D → ℂ} {deg : Fin D → ℕ}
    (hdeg : ∀ i, 2 ≤ deg i) (hc : ∀ i, ‖c i‖ ≤ 2) (s : ℕ → Fin D) (m : ℕ) {z : ℂ}
    (hz : 2 < ‖z‖) : z ∉ iteratedFilledJulia c deg s m := by
  rw [← compl_iteratedBasinInf hdeg s m, mem_compl_iff, not_not]
  exact mem_iteratedBasinInf_of_two_lt hdeg hc s m hz

/-- Under $\forall i,\, 2 \le \mathrm{deg}_i$ and $\forall i,\, \lVert c_i \rVert \le 2$,
$\mathcal{K}^s_m \subseteq \overline{B}(0, 2)$. -/
theorem iteratedFilledJulia_subset_closedBall_two {D : ℕ} {c : Fin D → ℂ} {deg : Fin D → ℕ}
    (hdeg : ∀ i, 2 ≤ deg i) (hc : ∀ i, ‖c i‖ ≤ 2) (s : ℕ → Fin D) (m : ℕ) :
    iteratedFilledJulia c deg s m ⊆ Metric.closedBall 0 2 := fun _ hz ↦ by
  rw [mem_closedBall, dist_zero_right]
  exact le_of_not_gt fun hlt ↦ notMem_iteratedFilledJulia_of_two_lt hdeg hc s m hlt hz

/-- Common-boundary identity $\partial \mathcal{A}^s_{\infty, m} = \mathcal{J}^s_m$ when
$\forall i,\, 2 \le \mathrm{deg}_i$. -/
theorem frontier_iteratedBasinInf {D : ℕ} {c : Fin D → ℂ} {deg : Fin D → ℕ}
    (hdeg : ∀ i, 2 ≤ deg i) (s : ℕ → Fin D) (m : ℕ) :
    frontier (iteratedBasinInf c deg s m) = iteratedJulia c deg s m := by
  rw [← compl_iteratedFilledJulia hdeg s m, frontier_compl, iteratedJulia_def]

/-- Polynomial lemniscate intersection representation of $\mathcal{K}^s_m$ when
$\forall i,\, 2 \le \mathrm{deg}_i$. -/
theorem iteratedFilledJulia_eq_iInter {D : ℕ} {c : Fin D → ℂ} {deg : Fin D → ℕ}
    (hdeg : ∀ i, 2 ≤ deg i) (s : ℕ → Fin D) (m : ℕ) :
    iteratedFilledJulia c deg s m =
      ⋂ k : ℕ, (templateCompPoly c deg s m (m + k)).eval ⁻¹'
        Metric.closedBall (0 : ℂ) (templateEscapeRadius c) := by
  ext z
  simp only [mem_iteratedFilledJulia_iff_forall_norm_le hdeg, mem_iInter, mem_preimage,
    eval_templateCompPoly, mem_closedBall, dist_zero_right]
  exact ⟨fun h k ↦ h (m + k) (Nat.le_add_right m k), fun h n hmn ↦ by
    simpa only [Nat.add_sub_of_le hmn] using h (n - m)⟩
/-- Every $\mathcal{K}^s_m$ lies inside $\overline{B}(0, R_c)$ when
$\forall i,\, 2 \le \mathrm{deg}_i$. -/
theorem iteratedFilledJulia_subset_closedBall {D : ℕ} {c : Fin D → ℂ} {deg : Fin D → ℕ}
    (hdeg : ∀ i, 2 ≤ deg i) (s : ℕ → Fin D) (m : ℕ) :
    iteratedFilledJulia c deg s m ⊆ Metric.closedBall 0 (templateEscapeRadius c) := fun _ hz ↦ by
  simpa [mem_closedBall, dist_zero_right] using
    (mem_iteratedFilledJulia_iff_forall_norm_le hdeg).mp hz m le_rfl
/-- Every $\mathcal{K}^s_m$ is closed when $\forall i,\, 2 \le \mathrm{deg}_i$. -/
theorem isClosed_iteratedFilledJulia {D : ℕ} {c : Fin D → ℂ} {deg : Fin D → ℕ}
    (hdeg : ∀ i, 2 ≤ deg i) (s : ℕ → Fin D) (m : ℕ) :
    IsClosed (iteratedFilledJulia c deg s m) := by
  rw [← compl_iteratedBasinInf hdeg s m]; exact (isOpen_iteratedBasinInf c deg s m).isClosed_compl
/-- Every $\mathcal{K}^s_m$ is compact when $\forall i,\, 2 \le \mathrm{deg}_i$. -/
theorem isCompact_iteratedFilledJulia {D : ℕ} {c : Fin D → ℂ} {deg : Fin D → ℕ}
    (hdeg : ∀ i, 2 ≤ deg i) (s : ℕ → Fin D) (m : ℕ) :
    IsCompact (iteratedFilledJulia c deg s m) :=
  (isCompact_closedBall 0 (templateEscapeRadius c)).of_isClosed_subset
    (isClosed_iteratedFilledJulia hdeg s m) (iteratedFilledJulia_subset_closedBall hdeg s m)

private lemma antitone_lemniscate_iteratedFilledJulia {D : ℕ} {c : Fin D → ℂ} {deg : Fin D → ℕ}
    (hdeg : ∀ i, 2 ≤ deg i) (s : ℕ → Fin D) (m : ℕ) :
    Antitone (fun k : ℕ ↦ (templateCompPoly c deg s m (m + k)).eval ⁻¹'
      Metric.closedBall (0 : ℂ) (templateEscapeRadius c)) := by
  refine antitone_nat_of_succ_le fun k z hz ↦ ?_
  simp only [mem_preimage, eval_templateCompPoly, mem_closedBall, dist_zero_right] at hz ⊢
  by_contra hlt; push Not at hlt
  have hstep := two_mul_norm_le_norm_templateStepMap hdeg s (m + k) hlt.le
  rw [← templateComp_succ_of_le c deg s (Nat.le_add_right m k),
    show m + k + 1 = m + (k + 1) by omega] at hstep
  linarith [templateEscapeRadius_pos c]

/-- Every $\mathcal{K}^s_m$ is nonempty when $\forall i,\, 2 \le \mathrm{deg}_i$. -/
theorem iteratedFilledJulia_nonempty {D : ℕ} {c : Fin D → ℂ} {deg : Fin D → ℕ}
    (hdeg : ∀ i, 2 ≤ deg i) (s : ℕ → Fin D) (m : ℕ) :
    (iteratedFilledJulia c deg s m).Nonempty := by
  rw [iteratedFilledJulia_eq_iInter hdeg s m]
  let S : ℕ → Set ℂ := fun k ↦ (templateCompPoly c deg s m (m + k)).eval ⁻¹'
    Metric.closedBall (0 : ℂ) (templateEscapeRadius c)
  refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
    (fun k ↦ antitone_lemniscate_iteratedFilledJulia hdeg s m (Nat.le_succ k)) (fun k ↦ ?_) ?_
    fun k ↦ isClosed_closedBall.preimage (templateCompPoly c deg s m (m + k)).continuous
  · obtain ⟨z, hz⟩ := surjective_templateComp c (fun i ↦ Nat.one_le_of_lt (hdeg i)) s m (m + k) 0
    refine ⟨z, ?_⟩
    change (templateCompPoly c deg s m (m + k)).eval z ∈
      Metric.closedBall (0 : ℂ) (templateEscapeRadius c)
    rw [eval_templateCompPoly, hz, mem_closedBall, dist_self]; exact (templateEscapeRadius_pos c).le
  · have hS0 : S 0 = Metric.closedBall (0 : ℂ) (templateEscapeRadius c) := by
      ext z; simp only [S, add_zero, mem_preimage, eval_templateCompPoly, templateComp_self]
    rw [hS0]; exact isCompact_closedBall (0 : ℂ) (templateEscapeRadius c)

/-- Connectedness of every iterated basin of infinity $\mathcal{A}^s_{\infty, m}$ when
$\forall i,\, 2 \le \mathrm{deg}_i$. -/
theorem isConnected_iteratedBasinInf {D : ℕ} {c : Fin D → ℂ} {deg : Fin D → ℕ}
    (hdeg : ∀ i, 2 ≤ deg i) (s : ℕ → Fin D) (m : ℕ) :
    IsConnected (iteratedBasinInf c deg s m) := by
  rw [← compl_iteratedFilledJulia hdeg s m, iteratedFilledJulia_eq_iInter hdeg s m]
  exact Complex.isConnected_compl_iInter_antitone
    (antitone_lemniscate_iteratedFilledJulia hdeg s m) fun k ↦
      Polynomial.isConnected_compl_preimage_closedBall
        (natDegree_templateCompPoly_pos c (fun i ↦ Nat.one_le_of_lt (hdeg i)) s m (m + k))
        (templateEscapeRadius c)
/-- Connectedness of the time-$0$ basin of infinity $\mathcal{A}^s_\infty$. -/
theorem isConnected_basinInf {D : ℕ} {c : Fin D → ℂ} {deg : Fin D → ℕ} (hdeg : ∀ i, 2 ≤ deg i)
    (s : ℕ → Fin D) : IsConnected (basinInf c deg s) :=
  isConnected_iteratedBasinInf hdeg s 0
/-- Every iterated Julia set $\mathcal{J}^s_m$ is compact when
$\forall i,\, 2 \le \mathrm{deg}_i$. -/
theorem isCompact_iteratedJulia {D : ℕ} {c : Fin D → ℂ} {deg : Fin D → ℕ} (hdeg : ∀ i, 2 ≤ deg i)
    (s : ℕ → Fin D) (m : ℕ) : IsCompact (iteratedJulia c deg s m) :=
  (isCompact_iteratedFilledJulia hdeg s m).of_isClosed_subset isClosed_frontier
    (frontier_subset_iff_isClosed.mpr (isClosed_iteratedFilledJulia hdeg s m))
/-- Every iterated Julia set $\mathcal{J}^s_m$ is nonempty when
$\forall i,\, 2 \le \mathrm{deg}_i$. -/
theorem iteratedJulia_nonempty {D : ℕ} {c : Fin D → ℂ} {deg : Fin D → ℕ} (hdeg : ∀ i, 2 ≤ deg i)
    (s : ℕ → Fin D) (m : ℕ) : (iteratedJulia c deg s m).Nonempty := by
  rw [iteratedJulia_def, nonempty_frontier_iff]
  refine ⟨iteratedFilledJulia_nonempty hdeg s m, fun huniv ↦ ?_⟩
  obtain ⟨z, hz⟩ := (isConnected_iteratedBasinInf hdeg s m).nonempty
  have hz_not : z ∉ iteratedFilledJulia c deg s m := by
    rw [← compl_iteratedBasinInf hdeg s m]; exact notMem_compl_iff.mpr hz
  exact hz_not (huniv ▸ mem_univ z)
/-- Time-$0$ compactness of `filledJulia`. -/
theorem isCompact_filledJulia {D : ℕ} {c : Fin D → ℂ} {deg : Fin D → ℕ} (hdeg : ∀ i, 2 ≤ deg i)
    (s : ℕ → Fin D) : IsCompact (filledJulia c deg s) :=
  isCompact_iteratedFilledJulia hdeg s 0

/-! ### Complete Invariance and Autonomous $D = 1$ Specialization -/

/-- Backward invariance $(Q^s_{m, n})^{-1}(\mathcal{K}^s_n) = \mathcal{K}^s_m$ for $m \le n$. -/
theorem preimage_templateComp_iteratedFilledJulia {D : ℕ} (c : Fin D → ℂ) (deg : Fin D → ℕ)
    (s : ℕ → Fin D) {m n : ℕ} (hmn : m ≤ n) :
    templateComp c deg s m n ⁻¹' iteratedFilledJulia c deg s n = iteratedFilledJulia c deg s m := by
  ext z; simp only [mem_preimage, mem_iteratedFilledJulia_iff]
  constructor
  · intro hbdd_n
    let F : Set ℂ := (fun j ↦ templateComp c deg s m j z) '' (Finset.Ico m n : Set ℕ)
    refine ((((Finset.Ico m n).finite_toSet.image _).isBounded : IsBounded F).union hbdd_n).subset
      ?_
    rintro _ ⟨j, hmj, rfl⟩
    by_cases hjn : j < n
    · exact Or.inl ⟨j, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨hmj, hjn⟩), rfl⟩
    · have hnj : n ≤ j := by omega
      exact Or.inr ⟨j, hnj, (templateComp_comp c deg s hmn hnj z).symm⟩
  · intro hbdd_m
    exact hbdd_m.subset fun _ ⟨j, hnj, hw⟩ ↦
      ⟨j, hmn.trans hnj, hw.trans (templateComp_comp c deg s hmn hnj z)⟩

/-- Backward invariance $(Q^s_{m, n})^{-1}(\mathcal{A}^s_{\infty, n}) = \mathcal{A}^s_{\infty, m}$
for $m \le n$ and $\forall i,\, 2 \le \mathrm{deg}_i$. -/
theorem preimage_templateComp_iteratedBasinInf {D : ℕ} {c : Fin D → ℂ} {deg : Fin D → ℕ}
    (hdeg : ∀ i, 2 ≤ deg i) (s : ℕ → Fin D) {m n : ℕ} (hmn : m ≤ n) :
    templateComp c deg s m n ⁻¹' iteratedBasinInf c deg s n = iteratedBasinInf c deg s m := by
  rw [← compl_iteratedFilledJulia hdeg s n, ← compl_iteratedFilledJulia hdeg s m, preimage_compl,
    preimage_templateComp_iteratedFilledJulia c deg s hmn]

/-- Backward invariance $(Q^s_{m, n})^{-1}(\mathcal{J}^s_n) = \mathcal{J}^s_m$ for $m \le n$ and
$\forall i,\, 2 \le \mathrm{deg}_i$. -/
theorem preimage_templateComp_iteratedJulia {D : ℕ} {c : Fin D → ℂ} {deg : Fin D → ℕ}
    (hdeg : ∀ i, 2 ≤ deg i) (s : ℕ → Fin D) {m n : ℕ} (hmn : m ≤ n) :
    templateComp c deg s m n ⁻¹' iteratedJulia c deg s n = iteratedJulia c deg s m := by
  rw [iteratedJulia_def, iteratedJulia_def,
    (isOpenMap_templateComp (fun i ↦ Nat.one_le_of_lt (hdeg i)) s m n)
      |>.preimage_frontier_eq_frontier_preimage (continuous_templateComp c deg s m n),
    preimage_templateComp_iteratedFilledJulia c deg s hmn]

/-- Forward invariance $Q^s_{m, n}(\mathcal{A}^s_{\infty, m}) = \mathcal{A}^s_{\infty, n}$ for
$m \le n$ and $\forall i,\, 2 \le \mathrm{deg}_i$. -/
theorem image_templateComp_iteratedBasinInf {D : ℕ} {c : Fin D → ℂ} {deg : Fin D → ℕ}
    (hdeg : ∀ i, 2 ≤ deg i) (s : ℕ → Fin D) {m n : ℕ} (hmn : m ≤ n) :
    templateComp c deg s m n '' iteratedBasinInf c deg s m = iteratedBasinInf c deg s n := by
  rw [← preimage_templateComp_iteratedBasinInf hdeg s hmn]
  exact Set.image_preimage_eq _
    (surjective_templateComp c (fun i ↦ Nat.one_le_of_lt (hdeg i)) s m n)
/-- Forward invariance $Q^s_{m, n}(\mathcal{K}^s_m) = \mathcal{K}^s_n$ for $m \le n$ and
$\forall i,\, 2 \le \mathrm{deg}_i$. -/
theorem image_templateComp_iteratedFilledJulia {D : ℕ} {c : Fin D → ℂ} {deg : Fin D → ℕ}
    (hdeg : ∀ i, 2 ≤ deg i) (s : ℕ → Fin D) {m n : ℕ} (hmn : m ≤ n) :
    templateComp c deg s m n '' iteratedFilledJulia c deg s m = iteratedFilledJulia c deg s n := by
  rw [← preimage_templateComp_iteratedFilledJulia c deg s hmn]
  exact Set.image_preimage_eq _
    (surjective_templateComp c (fun i ↦ Nat.one_le_of_lt (hdeg i)) s m n)
/-- Forward invariance $Q^s_{m, n}(\mathcal{J}^s_m) = \mathcal{J}^s_n$ for $m \le n$ and
$\forall i,\, 2 \le \mathrm{deg}_i$. -/
theorem image_templateComp_iteratedJulia {D : ℕ} {c : Fin D → ℂ} {deg : Fin D → ℕ}
    (hdeg : ∀ i, 2 ≤ deg i) (s : ℕ → Fin D) {m n : ℕ} (hmn : m ≤ n) :
    templateComp c deg s m n '' iteratedJulia c deg s m = iteratedJulia c deg s n := by
  rw [← preimage_templateComp_iteratedJulia hdeg s hmn]
  exact Set.image_preimage_eq _
    (surjective_templateComp c (fun i ↦ Nat.one_le_of_lt (hdeg i)) s m n)

/-- **Complete invariance of iterated basins, filled Julia sets, and Julia sets**: for every
template $s : \mathbb{N} \to \mathrm{Fin}\,D$, degree vector with $\forall i,\, 2 \le
\mathrm{deg}_i$, and times $0 \le m < n$, $Q^s_{m, n}$ maps $\mathcal{A}^s_{\infty, m}$,
$\mathcal{K}^s_m$, and $\mathcal{J}^s_m$ surjectively onto $\mathcal{A}^s_{\infty, n}$,
$\mathcal{K}^s_n$, and $\mathcal{J}^s_n$, respectively. -/
theorem complete_invariance {D : ℕ} {c : Fin D → ℂ} {deg : Fin D → ℕ} (hdeg : ∀ i, 2 ≤ deg i)
    (s : ℕ → Fin D) {m n : ℕ} (hmn : m < n) :
    templateComp c deg s m n '' iteratedBasinInf c deg s m = iteratedBasinInf c deg s n ∧
      templateComp c deg s m n '' iteratedFilledJulia c deg s m = iteratedFilledJulia c deg s n ∧
      templateComp c deg s m n '' iteratedJulia c deg s m = iteratedJulia c deg s n :=
  ⟨image_templateComp_iteratedBasinInf hdeg s hmn.le,
    image_templateComp_iteratedFilledJulia hdeg s hmn.le,
    image_templateComp_iteratedJulia hdeg s hmn.le⟩

/-- When $D = 1$, time-$0$ compositions coincide with classical iterates of
`unicriticalStepPoly (c 0) (deg 0)`. -/
theorem templateComp_fin_one (c : Fin 1 → ℂ) (deg : Fin 1 → ℕ) (s : ℕ → Fin 1) (n : ℕ) (z : ℂ) :
    templateComp c deg s 0 n z = (unicriticalStepPoly (c 0) (deg 0)).eval^[n] z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [templateComp_succ_of_le c deg s (Nat.zero_le n), ih, Function.iterate_succ_apply',
      templateStepMap_def, Subsingleton.elim (s n) 0, eval_unicriticalStepPoly]
/-- **Autonomous $D = 1$ bridge for `filledJulia`**: when $D = 1$, `filledJulia` equals the
classical polynomial filled Julia set `(unicriticalStepPoly (c 0) (deg 0)).filledJuliaSet`. -/
theorem filledJulia_fin_one (c : Fin 1 → ℂ) (deg : Fin 1 → ℕ) (s : ℕ → Fin 1) :
    filledJulia c deg s = (unicriticalStepPoly (c 0) (deg 0)).filledJuliaSet := by
  ext z; simp only [filledJulia_def, mem_iteratedFilledJulia_iff, Polynomial.mem_filledJuliaSet_iff]
  have hset : {w : ℂ | ∃ n, 0 ≤ n ∧ w = templateComp c deg s 0 n z} =
      Set.range (fun n : ℕ ↦ (unicriticalStepPoly (c 0) (deg 0)).eval^[n] z) := by
    ext w; simp only [mem_ofPred_eq, mem_range]
    exact ⟨fun ⟨n, _, hw⟩ ↦ ⟨n, (templateComp_fin_one c deg s n z).symm.trans hw.symm⟩,
      fun ⟨n, hw⟩ ↦ ⟨n, Nat.zero_le n, hw.symm.trans (templateComp_fin_one c deg s n z).symm⟩⟩
  rw [hset]
/-- **Autonomous $D = 1$ bridge for `basinInf`**: when $D = 1$ and $2 \le \mathrm{deg}(0)$,
`basinInf` equals `(unicriticalStepPoly (c 0) (deg 0)).escapingSet`. -/
theorem basinInf_fin_one (c : Fin 1 → ℂ) {deg : Fin 1 → ℕ} (hdeg0 : 2 ≤ deg 0) (s : ℕ → Fin 1) :
    basinInf c deg s = (unicriticalStepPoly (c 0) (deg 0)).escapingSet := by
  have hdeg : ∀ i : Fin 1, 2 ≤ deg i := fun i ↦ Subsingleton.elim i 0 ▸ hdeg0
  rw [← compl_filledJulia hdeg s, filledJulia_fin_one, Polynomial.compl_filledJuliaSet]
/-- **Autonomous $D = 1$ bridge for `juliaSet`**: when $D = 1$ and $2 \le \mathrm{deg}(0)$,
`juliaSet` equals `Dynamics.juliaSet (unicriticalStepPoly (c 0) (deg 0)).eval`. -/
theorem juliaSet_fin_one (c : Fin 1 → ℂ) {deg : Fin 1 → ℕ} (hdeg0 : 2 ≤ deg 0) (s : ℕ → Fin 1) :
    juliaSet c deg s = Dynamics.juliaSet (unicriticalStepPoly (c 0) (deg 0)).eval := by
  rw [juliaSet_def, iteratedJulia_def, ← filledJulia_def, filledJulia_fin_one]
  exact (Polynomial.juliaSet_eval_eq_frontier_filledJuliaSet
    (by simpa using hdeg0 : 2 ≤ (unicriticalStepPoly (c 0) (deg 0)).natDegree)).symm

/-! ### Fixed-Template Mandelbrot Set, Full Templates, Template Metric, and Parameter Space -/

/-- Ambient degree-bounded parameter space $\mathbb{C}^D \times \{2, \dots, d\}^D$. -/
def paramSpace (D d : ℕ) : Set ((Fin D → ℂ) × (Fin D → ℕ)) :=
  Set.univ ×ˢ {deg | ∀ i, deg i ∈ Set.Icc 2 d}
/-- Definitional unfolding of `paramSpace`. -/
theorem paramSpace_def (D d : ℕ) :
    paramSpace D d = Set.univ ×ˢ {deg | ∀ i, deg i ∈ Set.Icc 2 d} := rfl
/-- Membership characterization for `paramSpace`. -/
@[simp, grind =] theorem mem_paramSpace_iff {D d : ℕ} {p : (Fin D → ℂ) × (Fin D → ℕ)} :
    p ∈ paramSpace D d ↔ ∀ i, p.2 i ∈ Set.Icc 2 d := by
  rw [paramSpace_def, mem_prod]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_univ _, h⟩⟩

/-- Compact parameter box $\overline{D}(0, r)^D \times \{2, \dots, d\}^D$. -/
def closedDiscParamBox (D d : ℕ) (r : ℝ) : Set ((Fin D → ℂ) × (Fin D → ℕ)) :=
  {c | ∀ i, c i ∈ Metric.closedBall (0 : ℂ) r} ×ˢ {deg | ∀ i, deg i ∈ Set.Icc 2 d}
/-- Definitional unfolding of `closedDiscParamBox`. -/
theorem closedDiscParamBox_def (D d : ℕ) (r : ℝ) :
    closedDiscParamBox D d r =
      {c | ∀ i, c i ∈ Metric.closedBall (0 : ℂ) r} ×ˢ {deg | ∀ i, deg i ∈ Set.Icc 2 d} := rfl
/-- Membership characterization for `closedDiscParamBox`. -/
@[simp, grind =] theorem mem_closedDiscParamBox_iff {D d : ℕ} {r : ℝ}
    {p : (Fin D → ℂ) × (Fin D → ℕ)} :
    p ∈ closedDiscParamBox D d r ↔
      (∀ i, p.1 i ∈ Metric.closedBall (0 : ℂ) r) ∧ ∀ i, p.2 i ∈ Set.Icc 2 d := Iff.rfl
/-- Inclusion `closedDiscParamBox D d r ⊆ paramSpace D d`. -/
theorem closedDiscParamBox_subset_paramSpace (D d : ℕ) (r : ℝ) :
    closedDiscParamBox D d r ⊆ paramSpace D d := fun _ hp ↦ ⟨mem_univ _, hp.2⟩
/-- Closedness of `paramSpace D d`. -/
theorem isClosed_paramSpace (D d : ℕ) : IsClosed (paramSpace D d) :=
  isClosed_univ.prod (isClosed_discrete _)
/-- Compactness of the bounded parameter box `closedDiscParamBox D d r`. -/
theorem isCompact_closedDiscParamBox (D d : ℕ) (r : ℝ) :
    IsCompact (closedDiscParamBox D d r) := by
  have hc : {c : Fin D → ℂ | ∀ i, c i ∈ Metric.closedBall (0 : ℂ) r} =
      Set.pi Set.univ fun _ : Fin D ↦ Metric.closedBall (0 : ℂ) r := by ext c; simp
  rw [closedDiscParamBox_def, hc]
  exact (isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) r).prod
    ((Set.Finite.pi' fun _ ↦ Set.finite_Icc 2 d).isCompact)

/-- The fixed-template Mandelbrot set
$\mathcal{M}^s \subseteq \mathbb{C}^D \times \{2, \dots, d\}^D$, consisting of parameters
$(c, \mathrm{deg})$ with $2 \le \mathrm{deg}_i \le d$ for which
$\{Q^{s,c,\mathrm{deg}}_{m, n}(0) \mid 0 \le m \le n\}$ is bounded in $\mathbb{C}$. -/
def fixedTemplateMandelbrot {D : ℕ} (d : ℕ) (s : ℕ → Fin D) :
    Set ((Fin D → ℂ) × (Fin D → ℕ)) :=
  {p | (∀ i, p.2 i ∈ Set.Icc 2 d) ∧
    Bornology.IsBounded {w : ℂ | ∃ m n, m ≤ n ∧ w = templateComp p.1 p.2 s m n 0}}
/-- Definitional unfolding of `fixedTemplateMandelbrot`. -/
theorem fixedTemplateMandelbrot_def {D : ℕ} (d : ℕ) (s : ℕ → Fin D) :
    fixedTemplateMandelbrot d s =
      {p | (∀ i, p.2 i ∈ Set.Icc 2 d) ∧
        Bornology.IsBounded {w : ℂ | ∃ m n, m ≤ n ∧ w = templateComp p.1 p.2 s m n 0}} := rfl
/-- Membership characterization for `fixedTemplateMandelbrot`. -/
@[simp, grind =] theorem mem_fixedTemplateMandelbrot_iff {D : ℕ} {d : ℕ} {s : ℕ → Fin D}
    {p : (Fin D → ℂ) × (Fin D → ℕ)} :
    p ∈ fixedTemplateMandelbrot d s ↔
      (∀ i, p.2 i ∈ Set.Icc 2 d) ∧
        Bornology.IsBounded {w : ℂ | ∃ m n, m ≤ n ∧ w = templateComp p.1 p.2 s m n 0} := Iff.rfl
/-- Inclusion `fixedTemplateMandelbrot d s ⊆ paramSpace D d`. -/
theorem fixedTemplateMandelbrot_subset_paramSpace {D : ℕ} (d : ℕ) (s : ℕ → Fin D) :
    fixedTemplateMandelbrot d s ⊆ paramSpace D d := fun _ hp ↦ ⟨mem_univ _, hp.1⟩

/-- Escape-radius characterization of `fixedTemplateMandelbrot`. -/
theorem mem_fixedTemplateMandelbrot_iff_forall_norm_le {D : ℕ} {d : ℕ} {s : ℕ → Fin D}
    {p : (Fin D → ℂ) × (Fin D → ℕ)} :
    p ∈ fixedTemplateMandelbrot d s ↔
      (∀ i, p.2 i ∈ Set.Icc 2 d) ∧
        ∀ m n, m ≤ n → ‖templateComp p.1 p.2 s m n 0‖ ≤ templateEscapeRadius p.1 := by
  rw [mem_fixedTemplateMandelbrot_iff]
  refine and_congr_right fun hdeg_mem ↦
    ⟨fun hbdd m n hmn ↦ (mem_iteratedFilledJulia_iff_forall_norm_le fun i ↦ (hdeg_mem i).1).mp
      (hbdd.subset fun _ ⟨j, hmj, hw⟩ ↦ ⟨m, j, hmj, hw⟩) n hmn, fun hle ↦ ?_⟩
  refine (isBounded_closedBall (x := (0 : ℂ)) (r := templateEscapeRadius p.1)).subset ?_
  rintro _ ⟨m, n, hmn, rfl⟩; simpa [mem_closedBall, dist_zero_right] using hle m n hmn

/-- Critical-point characterization of `fixedTemplateMandelbrot`:
$(c, \mathrm{deg}) \in \mathcal{M}^s$ iff $2 \le \mathrm{deg}_i \le d$ and
$\forall m,\, 0 \in \mathcal{K}^s_m$. -/
theorem mem_fixedTemplateMandelbrot_iff_forall_zero_mem_iteratedFilledJulia {D : ℕ} {d : ℕ}
    {s : ℕ → Fin D} {p : (Fin D → ℂ) × (Fin D → ℕ)} :
    p ∈ fixedTemplateMandelbrot d s ↔
      (∀ i, p.2 i ∈ Set.Icc 2 d) ∧ ∀ m, (0 : ℂ) ∈ iteratedFilledJulia p.1 p.2 s m := by
  rw [mem_fixedTemplateMandelbrot_iff_forall_norm_le]
  exact and_congr_right fun hdeg_mem ↦ forall_congr' fun _ ↦
    (mem_iteratedFilledJulia_iff_forall_norm_le fun i ↦ (hdeg_mem i).1).symm

/-- Critical-value characterization of `fixedTemplateMandelbrot`:
$(c, \mathrm{deg}) \in \mathcal{M}^s$ iff $2 \le \mathrm{deg}_i \le d$ and
$\forall m,\, c(s(m)) \in \mathcal{K}^s_{m + 1}$. -/
theorem mem_fixedTemplateMandelbrot_iff_forall_critVal_mem_iteratedFilledJulia {D : ℕ} {d : ℕ}
    {s : ℕ → Fin D} {p : (Fin D → ℂ) × (Fin D → ℕ)} :
    p ∈ fixedTemplateMandelbrot d s ↔
      (∀ i, p.2 i ∈ Set.Icc 2 d) ∧ ∀ m, p.1 (s m) ∈ iteratedFilledJulia p.1 p.2 s (m + 1) := by
  rw [mem_fixedTemplateMandelbrot_iff_forall_zero_mem_iteratedFilledJulia]
  refine and_congr_right fun hdeg_mem ↦ forall_congr' fun m ↦ ?_
  have hpre := congr_arg (0 ∈ ·)
    (preimage_templateComp_iteratedFilledJulia p.1 p.2 s (Nat.le_succ m))
  have hval : templateComp p.1 p.2 s m (m + 1) 0 = p.1 (s m) := by
    rw [templateComp_succ_self, templateStepMap_zero p.1 s (Nat.one_le_of_lt (hdeg_mem (s m)).1)]
  rw [mem_preimage, hval] at hpre
  exact hpre.symm.to_iff

/-- Sharp $R = 2$ characterization of `fixedTemplateMandelbrot` when $\forall i,\, \lVert c_i
\rVert \le 2$. -/
theorem mem_fixedTemplateMandelbrot_iff_forall_norm_le_two {D : ℕ} {d : ℕ} {s : ℕ → Fin D}
    {p : (Fin D → ℂ) × (Fin D → ℕ)} (hc : ∀ i, ‖p.1 i‖ ≤ 2) :
    p ∈ fixedTemplateMandelbrot d s ↔
      (∀ i, p.2 i ∈ Set.Icc 2 d) ∧ ∀ m n, m ≤ n → ‖templateComp p.1 p.2 s m n 0‖ ≤ 2 := by
  rw [mem_fixedTemplateMandelbrot_iff_forall_zero_mem_iteratedFilledJulia]
  refine and_congr_right fun hdeg_mem ↦ ⟨fun h0 m n hmn ↦ ?_, fun hle m ↦ ?_⟩
  · simpa [mem_closedBall, dist_zero_right] using
      iteratedFilledJulia_subset_closedBall_two (fun i ↦ (hdeg_mem i).1) hc s n
        (mem_preimage.mp (preimage_templateComp_iteratedFilledJulia p.1 p.2 s hmn ▸ h0 m))
  · refine (isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset fun _ ⟨n, hmn, hw⟩ ↦ ?_
    simpa [hw, mem_closedBall, dist_zero_right] using hle m n hmn

/-- The fixed-template Mandelbrot set $\mathcal{M}^s$ is closed in
$(\mathrm{Fin}\,D \to \mathbb{C}) \times (\mathrm{Fin}\,D \to \mathbb{N})$. -/
theorem isClosed_fixedTemplateMandelbrot {D : ℕ} (d : ℕ) (s : ℕ → Fin D) :
    IsClosed (fixedTemplateMandelbrot d s) := by
  have heq : fixedTemplateMandelbrot d s = paramSpace D d ∩
      ⋂ (m : ℕ) (n : ℕ) (_ : m ≤ n),
        {p : (Fin D → ℂ) × (Fin D → ℕ) |
          ‖templateComp p.1 p.2 s m n 0‖ ≤ templateEscapeRadius p.1} := by
    ext p; rw [mem_fixedTemplateMandelbrot_iff_forall_norm_le, mem_inter_iff, mem_paramSpace_iff]
    simp only [mem_iInter, mem_ofPred_eq]
  rw [heq]
  exact (isClosed_paramSpace D d).inter <|
    isClosed_iInter fun m ↦ isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_templateComp_param s m n 0).norm
        (continuous_templateEscapeRadius.comp continuous_fst)

private lemma templateComp_zero_const {D : ℕ} {deg : Fin D → ℕ} (hdeg : ∀ i, 1 ≤ deg i)
    (s : ℕ → Fin D) (m n : ℕ) : templateComp (fun _ ↦ 0) deg s m n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases hmn : m ≤ n
    · rw [templateComp_succ_of_le _ deg s hmn, ih, templateStepMap_zero _ s (hdeg (s n))]
    · exact templateComp_of_le _ deg s (by omega) 0

/-- When $2 \le d$, $((i \mapsto 0), (i \mapsto 2)) \in \mathcal{M}^s$. -/
theorem zero_mem_fixedTemplateMandelbrot {D d : ℕ} (hd : 2 ≤ d) (s : ℕ → Fin D) :
    ((fun _ : Fin D ↦ (0 : ℂ)), (fun _ : Fin D ↦ 2)) ∈ fixedTemplateMandelbrot d s := by
  rw [mem_fixedTemplateMandelbrot_iff]
  refine ⟨fun _ ↦ ⟨le_rfl, hd⟩, (isBounded_singleton (x := (0 : ℂ))).subset ?_⟩
  rintro _ ⟨m, n, _, rfl⟩
  exact mem_singleton_iff.mpr
    (templateComp_zero_const (deg := fun _ ↦ 2) (fun _ ↦ by norm_num) s m n)
/-- Nonemptiness of `fixedTemplateMandelbrot d s` whenever $2 \le d$. -/
theorem fixedTemplateMandelbrot_nonempty {D d : ℕ} (hd : 2 ≤ d) (s : ℕ → Fin D) :
    (fixedTemplateMandelbrot d s).Nonempty :=
  ⟨((fun _ ↦ 0), (fun _ ↦ 2)), zero_mem_fixedTemplateMandelbrot hd s⟩

/-- A template $s : \mathbb{N} \to \mathrm{Fin}\,D$ is full if every index appears at least once. -/
def IsFullTemplate {D : ℕ} (s : ℕ → Fin D) : Prop := ∀ i : Fin D, ∃ m : ℕ, s m = i
/-- Definitional unfolding of `IsFullTemplate`. -/
theorem isFullTemplate_def {D : ℕ} (s : ℕ → Fin D) :
    IsFullTemplate s = ∀ i : Fin D, ∃ m : ℕ, s m = i := rfl
/-- Unfolding characterization of `IsFullTemplate`. -/
@[simp, grind =] theorem isFullTemplate_iff {D : ℕ} {s : ℕ → Fin D} :
    IsFullTemplate s ↔ ∀ i : Fin D, ∃ m : ℕ, s m = i := Iff.rfl

/-- Series metric $\lVert s - s' \rVert = \sum_{k=0}^\infty \frac{|s(k) - s'(k)|}{D^{k+1}}$ on
$\mathbb{N} \to \mathrm{Fin}\,D$. -/
noncomputable def templateDist {D : ℕ} (s s' : ℕ → Fin D) : ℝ :=
  ∑' k : ℕ, |((s k : ℕ) : ℝ) - ((s' k : ℕ) : ℝ)| / (D : ℝ) ^ (k + 1)
/-- Definitional unfolding of `templateDist`. -/
theorem templateDist_def {D : ℕ} (s s' : ℕ → Fin D) :
    templateDist s s' =
      ∑' k : ℕ, |((s k : ℕ) : ℝ) - ((s' k : ℕ) : ℝ)| / (D : ℝ) ^ (k + 1) := rfl

private lemma summable_one_div_pow_succ_of_two_le {D : ℕ} (hD : 2 ≤ D) :
    Summable (fun k : ℕ ↦ 1 / (D : ℝ) ^ (k + 1)) := by
  have hlt : (D : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < D))
  exact ((summable_geometric_of_lt_one (by positivity) hlt).mul_left (D : ℝ)⁻¹).congr fun k ↦ by
    rw [one_div, pow_succ', inv_pow, mul_inv]

private lemma tsum_one_div_pow_succ_of_two_le {D : ℕ} (hD : 2 ≤ D) :
    (∑' k : ℕ, (1 / (D : ℝ) ^ (k + 1))) = 1 / ((D : ℝ) - 1) := by
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hD1 : (0 : ℝ) < (D : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ D by exact_mod_cast hD]
  have hlt : (D : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < D))
  have hfun : (fun k : ℕ ↦ 1 / (D : ℝ) ^ (k + 1)) = fun k ↦ (D : ℝ)⁻¹ * ((D : ℝ)⁻¹) ^ k :=
    funext fun k ↦ by rw [one_div, pow_succ', inv_pow, mul_inv]
  rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hlt]
  field_simp [hD_pos.ne', hD1.ne']

private lemma abs_fin_sub_le {D : ℕ} (a b : Fin D) :
    |((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)| ≤ (D : ℝ) - 1 := by
  have ha : ((a : ℕ) : ℝ) + 1 ≤ D := by exact_mod_cast a.isLt
  have hb : ((b : ℕ) : ℝ) + 1 ≤ D := by exact_mod_cast b.isLt
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) a],
    by linarith [Nat.cast_nonneg (α := ℝ) b]⟩

private lemma fin_eq_of_le_one {D : ℕ} (hD : D ≤ 1) (a b : Fin D) : a = b :=
  Fin.ext (by have := a.isLt; have := b.isLt; omega)

/-- Summability of the defining series of `templateDist`. -/
theorem summable_templateDistTerm {D : ℕ} (s s' : ℕ → Fin D) :
    Summable (fun k : ℕ ↦ |((s k : ℕ) : ℝ) - ((s' k : ℕ) : ℝ)| / (D : ℝ) ^ (k + 1)) := by
  by_cases hD1 : D ≤ 1
  · have hzero : (fun k : ℕ ↦ |((s k : ℕ) : ℝ) - ((s' k : ℕ) : ℝ)| / (D : ℝ) ^ (k + 1)) =
        fun _ ↦ 0 := funext fun k ↦ by
      rw [fin_eq_of_le_one hD1 (s k) (s' k), sub_self, abs_zero, zero_div]
    rw [hzero]; exact summable_zero
  · have hD : 2 ≤ D := by omega
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      ((summable_one_div_pow_succ_of_two_le hD).mul_left ((D : ℝ) - 1))
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right (abs_fin_sub_le (s k) (s' k)) (by positivity)
/-- Nonnegativity of `templateDist`. -/
theorem templateDist_nonneg {D : ℕ} (s s' : ℕ → Fin D) : 0 ≤ templateDist s s' :=
  tsum_nonneg fun _ ↦ div_nonneg (abs_nonneg _) (pow_nonneg (Nat.cast_nonneg D) _)
/-- Self-distance vanishes: `templateDist s s = 0`. -/
@[simp, grind =] theorem templateDist_self {D : ℕ} (s : ℕ → Fin D) : templateDist s s = 0 := by
  simp [templateDist_def]
/-- Symmetry of `templateDist`. -/
theorem templateDist_comm {D : ℕ} (s s' : ℕ → Fin D) : templateDist s s' = templateDist s' s :=
  tsum_congr fun _ ↦ by rw [abs_sub_comm]
/-- Triangle inequality for `templateDist`. -/
theorem templateDist_triangle {D : ℕ} (s₁ s₂ s₃ : ℕ → Fin D) :
    templateDist s₁ s₃ ≤ templateDist s₁ s₂ + templateDist s₂ s₃ := by
  rw [templateDist_def, templateDist_def, templateDist_def,
    ← (summable_templateDistTerm s₁ s₂).tsum_add (summable_templateDistTerm s₂ s₃)]
  refine (summable_templateDistTerm s₁ s₃).tsum_le_tsum (fun k ↦ ?_)
    ((summable_templateDistTerm s₁ s₂).add (summable_templateDistTerm s₂ s₃))
  rw [← add_div]
  exact div_le_div_of_nonneg_right
    (abs_sub_le ((s₁ k : ℕ) : ℝ) ((s₂ k : ℕ) : ℝ) ((s₃ k : ℕ) : ℝ))
    (pow_nonneg (Nat.cast_nonneg D) _)

private lemma one_div_pow_succ_le_templateDist_of_ne {D : ℕ} {s s' : ℕ → Fin D} {k : ℕ}
    (hne : s k ≠ s' k) : 1 / (D : ℝ) ^ (k + 1) ≤ templateDist s s' := by
  have h1 : (1 : ℝ) ≤ |((s k : ℕ) : ℝ) - ((s' k : ℕ) : ℝ)| := by
    rcases lt_or_gt_of_ne (fun h : (s k : ℕ) = s' k ↦ hne (Fin.ext h)) with hlt | hgt
    · have hle : ((s k : ℕ) : ℝ) + 1 ≤ ((s' k : ℕ) : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have hle : ((s' k : ℕ) : ℝ) + 1 ≤ ((s k : ℕ) : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]; linarith
  exact (div_le_div_of_nonneg_right h1 (pow_nonneg (Nat.cast_nonneg D) _)).trans
    ((summable_templateDistTerm s s').le_tsum k fun _ _ ↦ by positivity)

/-- Definiteness of `templateDist`: `templateDist s s' = 0 ↔ s = s'`. -/
@[simp, grind =] theorem templateDist_eq_zero_iff {D : ℕ} {s s' : ℕ → Fin D} :
    templateDist s s' = 0 ↔ s = s' := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ templateDist_self s⟩
  by_contra hne; obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  have hD : 2 ≤ D := by by_contra hle; exact hk (fin_eq_of_le_one (by omega) (s k) (s' k))
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hpos : 0 < 1 / (D : ℝ) ^ (k + 1) := by positivity
  linarith [one_div_pow_succ_le_templateDist_of_ne hk]

/-- Upper tail bound on `templateDist` from prefix agreement: if $s(k) = s'(k)$ for all $k < M$
and $2 \le D$, then `templateDist s s' ≤ 1 / D ^ M`. -/
theorem templateDist_le_one_div_pow {D : ℕ} {s s' : ℕ → Fin D} {M : ℕ}
    (hpre : ∀ k < M, s k = s' k) (hD : 2 ≤ D) : templateDist s s' ≤ 1 / (D : ℝ) ^ M := by
  have hD1 : (0 : ℝ) < (D : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ D by exact_mod_cast hD]
  rw [templateDist_def, ← (summable_templateDistTerm s s').sum_add_tsum_nat_add M,
    Finset.sum_eq_zero fun k hk ↦ by
      rw [hpre k (Finset.mem_range.mp hk), sub_self, abs_zero, zero_div], zero_add]
  refine (((summable_templateDistTerm s s').comp_injective (add_left_injective M)).tsum_le_tsum
    (fun j ↦ ?_)
    (((summable_one_div_pow_succ_of_two_le hD).mul_left ((D : ℝ) - 1)).mul_left
      (1 / (D : ℝ) ^ M))).trans_eq ?_
  · have hpow : (1 : ℝ) / (D : ℝ) ^ (j + M + 1) =
        (1 / (D : ℝ) ^ M) * (1 / (D : ℝ) ^ (j + 1)) := by
      rw [show j + M + 1 = M + (j + 1) by omega, pow_add, one_div_mul_one_div]
    calc
      |((s (j + M) : ℕ) : ℝ) - ((s' (j + M) : ℕ) : ℝ)| / (D : ℝ) ^ (j + M + 1)
          = |((s (j + M) : ℕ) : ℝ) - ((s' (j + M) : ℕ) : ℝ)| *
              (1 / (D : ℝ) ^ (j + M + 1)) := div_eq_mul_one_div _ _
      _ ≤ ((D : ℝ) - 1) * (1 / (D : ℝ) ^ (j + M + 1)) :=
          mul_le_mul_of_nonneg_right (abs_fin_sub_le _ _) (by positivity)
      _ = (1 / (D : ℝ) ^ M) * (((D : ℝ) - 1) * (1 / (D : ℝ) ^ (j + 1))) := by rw [hpow]; ring
  · rw [tsum_mul_left, tsum_mul_left, tsum_one_div_pow_succ_of_two_le hD,
      mul_one_div_cancel hD1.ne', mul_one]

/-- Prefix agreement forced by small `templateDist`: if `templateDist s s' < 1 / D ^ M`, then
$s(k) = s'(k)$ for all $k < M$. -/
theorem eq_of_templateDist_lt_one_div_pow {D : ℕ} {s s' : ℕ → Fin D} {M : ℕ}
    (hlt : templateDist s s' < 1 / (D : ℝ) ^ M) {k : ℕ} (hk : k < M) : s k = s' k := by
  by_contra hne
  have hD : 2 ≤ D := by by_contra hle; exact hne (fin_eq_of_le_one (by omega) (s k) (s' k))
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hdiv_le : 1 / (D : ℝ) ^ M ≤ 1 / (D : ℝ) ^ (k + 1) :=
    one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by linarith [show (2 : ℝ) ≤ D by exact_mod_cast hD]) (by omega))
  linarith [one_div_pow_succ_le_templateDist_of_ne hne]

/-- Equivalence between convergence in `templateDist` and convergence in the product topology on
$\mathbb{N} \to \mathrm{Fin}\,D$. -/
theorem tendsto_templateDist_zero_iff {D : ℕ} {sSeq : ℕ → ℕ → Fin D} {s : ℕ → Fin D} :
    Tendsto (fun N ↦ templateDist (sSeq N) s) atTop (𝓝 0) ↔ Tendsto sSeq atTop (𝓝 s) := by
  by_cases hD1 : D ≤ 1
  · have heq : ∀ N, sSeq N = s := fun N ↦ funext fun k ↦ fin_eq_of_le_one hD1 (sSeq N k) (s k)
    exact ⟨fun _ ↦ tendsto_const_nhds.congr fun N ↦ (heq N).symm,
      fun _ ↦ tendsto_const_nhds.congr fun N ↦ by rw [heq N, templateDist_self]⟩
  · have hD : 2 ≤ D := by omega
    have hD_pos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
    rw [tendsto_pi_nhds]
    constructor
    · intro htend k; rw [nhds_discrete, tendsto_pure]
      filter_upwards [(Metric.tendsto_nhds.mp htend) _ (by positivity : (0 : ℝ) < 1 / (D : ℝ) ^
        (k + 1))] with N hN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (templateDist_nonneg _ _)] at hN
      exact eq_of_templateDist_lt_one_div_pow hN (Nat.lt_succ_self k)
    · intro hcoord; rw [Metric.tendsto_nhds]; intro ε hε
      have hlt1 : (D : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < D))
      have hpow0 : Tendsto (fun M : ℕ ↦ 1 / (D : ℝ) ^ M) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt1).congr fun M ↦ by
          rw [inv_pow, one_div]
      obtain ⟨M, hM⟩ := ((Metric.tendsto_nhds.mp hpow0) ε hε).exists
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hM
      filter_upwards [eventually_forall_finset (t := Finset.range M) fun k _ ↦ by
        simpa only [nhds_discrete, tendsto_pure] using hcoord k] with N hN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (templateDist_nonneg _ _)]
      exact (templateDist_le_one_div_pow (fun k hk ↦ hN k (Finset.mem_range.mpr hk)) hD).trans_lt
        hM

/-- The limit template $(0, 1, 1, 1, \dots) : \mathbb{N} \to \mathrm{Fin}\,2$. -/
def limitTemplate : ℕ → Fin 2 := fun k ↦ if k = 0 then 0 else 1
/-- Definitional unfolding of `limitTemplate`. -/
theorem limitTemplate_def : limitTemplate = fun k ↦ if k = 0 then (0 : Fin 2) else 1 := rfl
/-- Initial entry `limitTemplate 0 = 0`. -/
@[simp, grind =] theorem limitTemplate_zero : limitTemplate 0 = 0 := rfl
/-- Tail entries `limitTemplate (k + 1) = 1`. -/
@[simp, grind =] theorem limitTemplate_succ (k : ℕ) : limitTemplate (k + 1) = 1 := rfl
/-- Evaluation of `limitTemplate` at any $k \ne 0$. -/
theorem limitTemplate_of_ne_zero {k : ℕ} (hk : k ≠ 0) : limitTemplate k = 1 := by
  cases k with | zero => exact absurd rfl hk | succ _ => rfl
/-- Shifting `limitTemplate` once yields the constant-$1$ template. -/
@[simp, grind =] theorem templateShift_limitTemplate :
    templateShift limitTemplate = fun _ ↦ (1 : Fin 2) := funext fun _ ↦ rfl
/-- The template `limitTemplate` is full. -/
theorem isFullTemplate_limitTemplate : IsFullTemplate limitTemplate := by
  intro i; fin_cases i
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

/-- Explicit product-metric formula on $(\mathrm{Fin}\,D \to \mathbb{C}) \times
(\mathrm{Fin}\,D \to \mathbb{N})$ when $0 < D$:
$d((c, \mathrm{deg}), (c', \mathrm{deg}')) = \max_{0 \le i < D} \max(\lVert c'_i - c_i \rVert,
|\mathrm{deg}'_i - \mathrm{deg}_i|)$. -/
theorem dist_param_eq {D : ℕ} (hD : 0 < D) (p q : (Fin D → ℂ) × (Fin D → ℕ)) :
    dist p q = Finset.univ.sup' ⟨⟨0, hD⟩, Finset.mem_univ _⟩
      fun i ↦ max ‖q.1 i - p.1 i‖ |(q.2 i : ℝ) - (p.2 i : ℝ)| := by
  let hs : (Finset.univ : Finset (Fin D)).Nonempty := ⟨⟨0, hD⟩, Finset.mem_univ _⟩
  have hpi1 : dist p.1 q.1 = Finset.univ.sup' hs fun i ↦ ‖q.1 i - p.1 i‖ := by
    rw [dist_pi_def, ← Finset.sup'_eq_sup hs,
      Finset.apply_sup'_eq_sup'_comp hs (fun x : ℝ≥0 ↦ (x : ℝ)) fun _ _ ↦ rfl]
    exact Finset.sup'_congr hs rfl fun i _ ↦ by
      dsimp only [Function.comp_apply]; rw [coe_nndist, dist_comm, dist_eq_norm]
  have hpi2 : dist p.2 q.2 = Finset.univ.sup' hs fun i ↦ |(q.2 i : ℝ) - (p.2 i : ℝ)| := by
    rw [dist_pi_def, ← Finset.sup'_eq_sup hs,
      Finset.apply_sup'_eq_sup'_comp hs (fun x : ℝ≥0 ↦ (x : ℝ)) fun _ _ ↦ rfl]
    exact Finset.sup'_congr hs rfl fun i _ ↦ by
      dsimp only [Function.comp_apply]; rw [coe_nndist, dist_comm, Nat.dist_eq]
  rw [Prod.dist_eq, hpi1, hpi2]
  exact le_antisymm
    (max_le
      (Finset.sup'_le hs _ fun i hi ↦ (le_max_left _ _).trans
        (Finset.le_sup' (fun j ↦ max ‖q.1 j - p.1 j‖ |(q.2 j : ℝ) - (p.2 j : ℝ)|) hi))
      (Finset.sup'_le hs _ fun i hi ↦ (le_max_right _ _).trans
        (Finset.le_sup' (fun j ↦ max ‖q.1 j - p.1 j‖ |(q.2 j : ℝ) - (p.2 j : ℝ)|) hi)))
    (Finset.sup'_le hs _ fun i hi ↦ max_le_max (Finset.le_sup' (fun j ↦ ‖q.1 j - p.1 j‖) hi)
      (Finset.le_sup' (fun j ↦ |(q.2 j : ℝ) - (p.2 j : ℝ)|) hi))

/-- Coordinatewise open-ball decomposition on parameter space for $\delta > 0$. -/
theorem mem_ball_param_iff {D : ℕ} {p q : (Fin D → ℂ) × (Fin D → ℕ)} {δ : ℝ} (hδ : 0 < δ) :
    q ∈ Metric.ball p δ ↔
      (∀ i, q.1 i ∈ Metric.ball (p.1 i) δ) ∧ ∀ i, |(q.2 i : ℝ) - (p.2 i : ℝ)| < δ := by
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hδ, dist_pi_lt_iff hδ]
  exact and_congr (forall_congr' fun i ↦ Metric.mem_ball.symm)
    (forall_congr' fun i ↦ by rw [Nat.dist_eq])

/-- Any two parameters within product distance strictly less than $1$ have identical degree
vectors. -/
theorem eq_snd_of_dist_param_lt_one {D : ℕ} {p q : (Fin D → ℂ) × (Fin D → ℕ)}
    (h : dist p q < 1) : p.2 = q.2 := by
  have hqp : q ∈ Metric.ball p 1 := by rwa [Metric.mem_ball, dist_comm]
  funext i
  have hi : |(q.2 i : ℝ) - (p.2 i : ℝ)| < 1 := ((mem_ball_param_iff zero_lt_one).mp hqp).2 i
  by_contra hne
  have h1 : 1 ≤ dist (q.2 i) (p.2 i) := Nat.pairwise_one_le_dist (Ne.symm hne)
  rw [Nat.dist_eq] at h1; linarith

/-- Parameter-space bridge confirming `Metric.hausdorffSemidist A B =
sSup ((Metric.infDist · B) '' A)` and `Metric.hausdorffDist A B =
max (Metric.hausdorffSemidist A B) (Metric.hausdorffSemidist B A)` for finite Hausdorff edistance.
-/
theorem param_hausdorffDist_eq_max_hausdorffSemidist {D : ℕ}
    (A B : Set ((Fin D → ℂ) × (Fin D → ℕ))) (hfin : Metric.hausdorffEDist A B ≠ ⊤) :
    Metric.hausdorffSemidist A B = sSup ((Metric.infDist · B) '' A) ∧
      Metric.hausdorffDist A B =
        max (Metric.hausdorffSemidist A B) (Metric.hausdorffSemidist B A) :=
  ⟨Metric.hausdorffSemidist_eq_sSup_infDist A B,
    Metric.hausdorffDist_eq_max_hausdorffSemidist hfin⟩

end Papers.arxiv_2206_03605
