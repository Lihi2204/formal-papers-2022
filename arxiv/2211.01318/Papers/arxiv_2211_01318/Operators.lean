module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Thron, "Proving Taylor's
   Theorem from the Fundamental Theorem of Calculus by Fixed-point Iteration", arXiv:2211.01318
   (v1), https://arxiv.org/abs/2211.01318. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.EReal.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Linear Operators and the Lebesgue Fundamental Theorem of Calculus

Formalization of Section 2 (Subsections 2.1–2.3 and Theorem 1) of Christopher Thron, *Proving
Taylor's Theorem from the Fundamental Theorem of Calculus by Fixed-point Iteration*
(`arXiv:2211.01318v1`).

## Main declarations

- `Papers.arxiv_2211_01318.oneFn`: the constant-one function $\mathbf{1}(x) = 1$.
- `Papers.arxiv_2211_01318.diffOp`: the differentiation operator $\mathcal{D}f = f'$.
- `Papers.arxiv_2211_01318.intOp`: the integration operator
  $(\mathcal{I}_a g)(x) = \int_a^x g(t)\,dt$.
- `Papers.arxiv_2211_01318.evalOp`: the evaluation operator $f \mapsto f(a)\mathbf{1}$.
- `Papers.arxiv_2211_01318.ftocOp`: the affine-linear operator
  $\mathcal{L}f = f(a)\mathbf{1} + \mathcal{I}_a\mathcal{D}f$.
- `Papers.arxiv_2211_01318.ftoc_lebesgue_forward`, `ftoc_lebesgue_converse`, `ftoc_lebesgue_iff`:
  both directions and the full equivalence of the Lebesgue Fundamental Theorem of Calculus.
- `Papers.arxiv_2211_01318.abs_intOp_iterate_le_ereal`: unconditional extended-real iterated
  integral supremum bound.
- `Papers.arxiv_2211_01318.abs_intOp_iterate_le_sSup`: real-valued iterated integral supremum
  bound under `BddAbove`.

## Source correspondence

- Theorem 1, Eq. (1) (`TaylorLatex.tex:60-68`): `ftoc_lebesgue_forward`,
  `ftoc_lebesgue_converse`, `ftoc_lebesgue_iff`.
- Eqs. (6)–(12) (`TaylorLatex.tex:101-137`): `oneFn`, `diffOp`, `intOp`, `evalOp`, `ftocOp`, their
  linearity, `operator_comp_assoc`, and `intOp_iterate_add_apply`.
- Eqs. (13)–(16) (`TaylorLatex.tex:139-161`): `intOp_mono`, `abs_intOp_le_of_bound`,
  `abs_intOp_iterate_le_of_bound`, `abs_intOp_iterate_le_ereal`, `abs_intOp_iterate_le_sSup`.
- Eq. (18) (`TaylorLatex.tex:184-188`): `ftocOp_fixedPt_on`, `ftocOp_fixedPt_ae`.
-/

public section

namespace Papers.arxiv_2211_01318

open MeasureTheory Set Filter

/-! ### Basic operators: $\mathbf{1}$, $\mathcal{D}$, $\mathcal{I}_a$, evaluation, and $\mathcal{L}$
-/

/-- The constant-one function $\mathbf{1} : \mathbb{R} \to \mathbb{R}$, $\mathbf{1}(x) = 1$. -/
@[expose, nolint defsWithUnderscore] def oneFn : ℝ → ℝ := fun _ ↦ 1

theorem oneFn_def : oneFn = fun _ ↦ 1 := rfl

@[simp, grind =]
theorem oneFn_apply (x : ℝ) : oneFn x = 1 := rfl

/-- The differentiation operator $\mathcal{D}f(x) := f'(x)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def diffOp (f : ℝ → ℝ) : ℝ → ℝ := deriv f

theorem diffOp_def (f : ℝ → ℝ) : diffOp f = deriv f := rfl

@[simp, grind =]
theorem diffOp_apply (f : ℝ → ℝ) (x : ℝ) : diffOp f x = deriv f x := rfl

/-- Iterating $\mathcal{D}$ $n$ times yields `iteratedDeriv n f`. -/
theorem diffOp_iterate_eq_iteratedDeriv (n : ℕ) (f : ℝ → ℝ) :
    (diffOp^[n]) f = iteratedDeriv n f := by
  induction n generalizing f with
  | zero =>
      ext x
      simp
  | succ n ih =>
      rw [Function.iterate_succ_apply, ih, diffOp_def, ← iteratedDeriv_succ']

@[simp, grind =]
theorem diffOp_iterate_apply (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    (diffOp^[n]) f x = iteratedDeriv n f x := by
  rw [diffOp_iterate_eq_iteratedDeriv]

/-- Pointwise linearity of $\mathcal{D}$ where $f, g$ are differentiable. -/
theorem diffOp_linear_at {f g : ℝ → ℝ} {x : ℝ} (c d : ℝ)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    diffOp (fun y ↦ c * f y + d * g y) x = c * diffOp f x + d * diffOp g x := by
  simp only [diffOp_apply]
  rw [deriv_fun_add (hf.const_mul c) (hg.const_mul d),
    deriv_const_mul c hf, deriv_const_mul d hg]

/-- The definite integral operator $(\mathcal{I}_a g)(x) := \int_a^x g(t)\,dt$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def intOp (a : ℝ) (g : ℝ → ℝ) : ℝ → ℝ := fun x ↦ ∫ t in a..x, g t

theorem intOp_def (a : ℝ) (g : ℝ → ℝ) : intOp a g = fun x ↦ ∫ t in a..x, g t := rfl

@[simp, grind =]
theorem intOp_apply (a : ℝ) (g : ℝ → ℝ) (x : ℝ) : intOp a g x = ∫ t in a..x, g t := rfl

theorem intOp_self (a : ℝ) (g : ℝ → ℝ) : intOp a g a = 0 := by
  simp [intOp_apply]

/-- Pointwise linearity of $\mathcal{I}_a$. -/
theorem intOp_linear_at {a x : ℝ} {g h : ℝ → ℝ} (c d : ℝ)
    (hg : IntervalIntegrable g volume a x) (hh : IntervalIntegrable h volume a x) :
    intOp a (fun t ↦ c * g t + d * h t) x = c * intOp a g x + d * intOp a h x := by
  simp only [intOp_apply]
  rw [intervalIntegral.integral_add (hg.const_mul c) (hh.const_mul d),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- Scalar homogeneity of $\mathcal{I}_a$ at a point $x$. -/
theorem intOp_const_mul_at (a x c : ℝ) (g : ℝ → ℝ) :
    intOp a (fun t ↦ c * g t) x = c * intOp a g x := by
  simp only [intOp_apply]
  exact intervalIntegral.integral_const_mul c g

/-- Additivity of $\mathcal{I}_a$ at a point $x$. -/
theorem intOp_add_at {a x : ℝ} {g h : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a x) (hh : IntervalIntegrable h volume a x) :
    intOp a (g + h) x = intOp a g x + intOp a h x := by
  simp only [intOp_apply, Pi.add_apply]
  exact intervalIntegral.integral_add hg hh

/-- If $g$ is interval-integrable on $[a,b]$, then $\mathcal{I}_a g$ is continuous on `uIcc a b`. -/
theorem continuousOn_intOp {a b : ℝ} {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) :
    ContinuousOn (intOp a g) (uIcc a b) := by
  have hac := hg.absolutelyContinuousOnInterval_intervalIntegral (left_mem_uIcc (a := a) (b := b))
  simpa only [intOp_def] using hac.continuousOn

/-- Every iterate $\mathcal{I}_a^n g$ is interval-integrable on $[a,b]$ whenever $g$ is. -/
theorem intervalIntegrable_intOp_iterate (n : ℕ) {a b : ℝ} {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable ((intOp a)^[n] g) volume a b := by
  induction n with
  | zero => exact hg
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (continuousOn_intOp ih).intervalIntegrable

/-- Scalar homogeneity of the $n$-fold iterated integral operator $\mathcal{I}_a^n$. -/
theorem intOp_iterate_const_mul (n : ℕ) (a c : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    (intOp a)^[n] (fun t ↦ c * g t) x = c * (intOp a)^[n] g x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', intOp_apply, intOp_apply]
      have hcongr : EqOn ((intOp a)^[n] (fun t ↦ c * g t))
          (fun t ↦ c * (intOp a)^[n] g t) (uIcc a x) := fun t _ ↦ ih t
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]

/-- Additivity of the $n$-fold iterated integral operator $\mathcal{I}_a^n$ on `uIcc a b`. -/
theorem intOp_iterate_add (n : ℕ) {a b : ℝ} {g h : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) (hh : IntervalIntegrable h volume a b)
    {x : ℝ} (hx : x ∈ uIcc a b) :
    (intOp a)^[n] (g + h) x = (intOp a)^[n] g x + (intOp a)^[n] h x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', intOp_apply, intOp_apply, intOp_apply]
      have hcongr : EqOn ((intOp a)^[n] (g + h))
          (fun t ↦ (intOp a)^[n] g t + (intOp a)^[n] h t) (uIcc a x) := by
        intro t ht
        exact ih (uIcc_subset_uIcc_left hx ht)
      have hintg := (intervalIntegrable_intOp_iterate n hg).mono_set (uIcc_subset_uIcc_left hx)
      have hinth := (intervalIntegrable_intOp_iterate n hh).mono_set (uIcc_subset_uIcc_left hx)
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_add hintg hinth]

/-- Associativity of operator composition
$\mathcal{J}(\mathcal{K}\mathcal{L}f) = (\mathcal{J}\mathcal{K})\mathcal{L}f$. -/
theorem operator_comp_assoc {α β γ δ : Type*} (J : γ → δ) (K : β → γ) (L : α → β) (f : α) :
    (J ∘ K ∘ L) f = ((J ∘ K) ∘ L) f := rfl

/-- Exponent splitting for iterated integration
$\mathcal{I}_a^{m+n} g = \mathcal{I}_a^m (\mathcal{I}_a^n g)$. -/
theorem intOp_iterate_add_apply (m n : ℕ) (a : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    (intOp a)^[m + n] g x = (intOp a)^[m] ((intOp a)^[n] g) x := by
  rw [Function.iterate_add_apply]

/-- The evaluation operator $f \mapsto f(a)\mathbf{1}$. -/
@[expose, nolint defsWithUnderscore]
def evalOp (a : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := fun _ ↦ f a

theorem evalOp_def (a : ℝ) (f : ℝ → ℝ) : evalOp a f = fun _ ↦ f a := rfl

@[simp, grind =]
theorem evalOp_apply (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : evalOp a f x = f a := rfl

/-- The fundamental-theorem-of-calculus operator
$\mathcal{L}f := f(a)\mathbf{1} + \mathcal{I}_a\mathcal{D}f$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def ftocOp (a : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  evalOp a f + intOp a (diffOp f)

theorem ftocOp_def (a : ℝ) (f : ℝ → ℝ) : ftocOp a f = evalOp a f + intOp a (diffOp f) := rfl

@[simp, grind =]
theorem ftocOp_apply (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ftocOp a f x = f a + intOp a (diffOp f) x := rfl

/-- Linearity of $\mathcal{L}$ on functions differentiable on `uIcc a x` with integrable
derivatives. -/
theorem ftocOp_linear_at {a x : ℝ} {f g : ℝ → ℝ} (c d : ℝ)
    (hf : IntervalIntegrable (diffOp f) volume a x)
    (hg : IntervalIntegrable (diffOp g) volume a x)
    (hdiff : ∀ t ∈ uIcc a x, DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ g t) :
    ftocOp a (fun y ↦ c * f y + d * g y) x = c * ftocOp a f x + d * ftocOp a g x := by
  simp only [ftocOp_apply, intOp_apply]
  have hcongr : EqOn (diffOp (fun y ↦ c * f y + d * g y))
      (fun t ↦ c * diffOp f t + d * diffOp g t) (uIcc a x) := by
    intro t ht
    exact diffOp_linear_at c d (hdiff t ht).1 (hdiff t ht).2
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_add (hf.const_mul c) (hg.const_mul d),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/-! ### Monotonicity and supremum bounds for $\mathcal{I}_a$ and $\mathcal{I}_a^n$
(Eqs. (13)–(16)) -/

/-- Monotonicity of $\mathcal{I}_a$ on $[a,x]$. -/
theorem intOp_mono {a x : ℝ} (hax : a ≤ x) {g h : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a x) (hh : IntervalIntegrable h volume a x)
    (hgh : ∀ t ∈ Icc a x, g t ≤ h t) :
    intOp a g x ≤ intOp a h x := by
  simp only [intOp_apply]
  exact intervalIntegral.integral_mono_on hax hg hh hgh

/-- Nonnegativity of $\mathcal{I}_a g(x)$ for $a \le x$ and $g \ge 0$ on $[a,x]$. -/
theorem intOp_nonneg {a x : ℝ} (hax : a ≤ x) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a x) (hg0 : ∀ t ∈ Icc a x, 0 ≤ g t) :
    0 ≤ intOp a g x := by
  have h0 : intOp a (fun _ ↦ 0) x = 0 := by simp [intOp_apply]
  rw [← h0]
  exact intOp_mono hax intervalIntegrable_const hg hg0

/-- Nonnegativity of $(\mathcal{I}_a^n \mathbf{1})(x)$ for all $n$ and $a \le x$. -/
theorem intOp_iterate_oneFn_nonneg (n : ℕ) {a x : ℝ} (hax : a ≤ x) :
    0 ≤ (intOp a)^[n] oneFn x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine intOp_nonneg hax ?_ (fun t ht ↦ ih ht.1)
      exact intervalIntegrable_intOp_iterate n intervalIntegrable_const

/-- Strict positivity of $(\mathcal{I}_a^n \mathbf{1})(x)$ for all $n$ and $a < x$. -/
theorem intOp_iterate_oneFn_pos (n : ℕ) {a x : ℝ} (hax : a < x) :
    0 < (intOp a)^[n] oneFn x := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', intOp_apply]
      refine intervalIntegral.integral_pos hax ?_ ?_ ⟨x, right_mem_Icc.mpr hax.le, ih⟩
      · cases n with
        | zero => exact continuousOn_const
        | succ m =>
            rw [Function.iterate_succ_apply', ← uIcc_of_le hax.le]
            exact continuousOn_intOp
              (intervalIntegrable_intOp_iterate m intervalIntegrable_const)
      · intro t ht
        exact intOp_iterate_oneFn_nonneg n ht.1.le

/-- Pointwise bound
$|\mathcal{I}_a g(x)| \le M \cdot (\mathcal{I}_a \mathbf{1})(x)$. -/
theorem abs_intOp_le_of_bound {a x M : ℝ} (hax : a ≤ x) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a x) (hbound : ∀ c ∈ Icc a x, |g c| ≤ M) :
    |intOp a g x| ≤ M * intOp a oneFn x := by
  have h1 : intOp a g x ≤ M * intOp a oneFn x := by
    have hmul : intOp a (fun _ ↦ M) x = M * intOp a oneFn x := by
      simpa only [oneFn_def, mul_one] using intOp_const_mul_at a x M oneFn
    rw [← hmul]
    exact intOp_mono hax hg intervalIntegrable_const (fun c hc ↦ le_of_abs_le (hbound c hc))
  have h2 : -(M * intOp a oneFn x) ≤ intOp a g x := by
    have hmul : intOp a (fun _ ↦ -M) x = -(M * intOp a oneFn x) := by
      simpa only [oneFn_def, mul_one, neg_mul] using intOp_const_mul_at a x (-M) oneFn
    rw [← hmul]
    refine intOp_mono hax intervalIntegrable_const hg (fun c hc ↦ ?_)
    exact (abs_le.mp (hbound c hc)).1
  exact abs_le.mpr ⟨h2, h1⟩

/-- Iterated bound
$|(\mathcal{I}_a^n g)(x)| \le M \cdot (\mathcal{I}_a^n \mathbf{1})(x)$. -/
theorem abs_intOp_iterate_le_of_bound (n : ℕ) {a x M : ℝ} (hax : a ≤ x)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume a x)
    (hbound : ∀ c ∈ Icc a x, |g c| ≤ M) :
    |(intOp a)^[n] g x| ≤ M * (intOp a)^[n] oneFn x := by
  induction n generalizing x with
  | zero =>
      simp only [Function.iterate_zero_apply, oneFn_apply, mul_one]
      exact hbound x ⟨hax, le_rfl⟩
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hintg : IntervalIntegrable ((intOp a)^[n] g) volume a x :=
        intervalIntegrable_intOp_iterate n hg
      have hint1 : IntervalIntegrable ((intOp a)^[n] oneFn) volume a x :=
        intervalIntegrable_intOp_iterate n intervalIntegrable_const
      calc
        |intOp a ((intOp a)^[n] g) x|
          ≤ intOp a (fun t ↦ |(intOp a)^[n] g t|) x := by
              simp only [intOp_apply]
              exact intervalIntegral.abs_integral_le_integral_abs hax
        _ ≤ intOp a (fun t ↦ M * (intOp a)^[n] oneFn t) x := by
              refine intOp_mono hax hintg.abs (hint1.const_mul M) (fun t ht ↦ ?_)
              exact ih ht.1 (hg.mono_set (by
                rw [uIcc_of_le ht.1, uIcc_of_le hax]
                exact Icc_subset_Icc_right ht.2))
                (fun c hc ↦ hbound c ⟨hc.1, hc.2.trans ht.2⟩)
        _ = M * intOp a ((intOp a)^[n] oneFn) x :=
              intOp_const_mul_at a x M ((intOp a)^[n] oneFn)

/-- Real-valued supremum bound under `BddAbove`
$|(\mathcal{I}_a^n g)(x)| \le \sup_{c \in [a,x]} |g(c)| \cdot (\mathcal{I}_a^n \mathbf{1})(x)$
(`TaylorLatex.tex:159`, Eq. (16)). -/
theorem abs_intOp_iterate_le_sSup (n : ℕ) {a x : ℝ} (hax : a ≤ x) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a x)
    (hbdd : BddAbove ((fun c ↦ |g c|) '' Icc a x)) :
    |(intOp a)^[n] g x| ≤ sSup ((fun c ↦ |g c|) '' Icc a x) * (intOp a)^[n] oneFn x := by
  refine abs_intOp_iterate_le_of_bound n hax hg (fun c hc ↦ ?_)
  exact le_csSup hbdd ⟨c, hc, rfl⟩

/-- Unconditional extended-real supremum bound (`TaylorLatex.tex:159`, Eq. (16)):
$|(\mathcal{I}_a^n g)(x)| \le \sup_{c \in [a,x]} |g(c)| \cdot (\mathcal{I}_a^n \mathbf{1})(x)$
in `EReal`, requiring no boundedness hypothesis on $g$. -/
theorem abs_intOp_iterate_le_ereal (n : ℕ) {a x : ℝ} (hax : a ≤ x) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a x) :
    ((|(intOp a)^[n] g x| : ℝ) : EReal) ≤
      sSup ((fun c ↦ ((|g c| : ℝ) : EReal)) '' Icc a x) * ((intOp a)^[n] oneFn x : EReal) := by
  by_cases hbdd : BddAbove ((fun c ↦ |g c|) '' Icc a x)
  · set M := sSup ((fun c ↦ |g c|) '' Icc a x)
    set S := sSup ((fun c ↦ ((|g c| : ℝ) : EReal)) '' Icc a x)
    have hM_le : (M : EReal) ≤ S := by
      cases hS : S using EReal.rec with
      | top => exact le_top
      | bot =>
          exfalso
          have h0 : (0 : EReal) ≤ ((|g a| : ℝ) : EReal) := EReal.coe_nonneg.mpr (abs_nonneg _)
          have hmem : ((|g a| : ℝ) : EReal) ≤ S := le_sSup ⟨a, left_mem_Icc.mpr hax, rfl⟩
          rw [hS] at hmem
          exact not_le_of_gt (EReal.bot_lt_coe 0) (h0.trans hmem)
      | coe s =>
          rw [EReal.coe_le_coe_iff]
          refine csSup_le ⟨|g a|, a, left_mem_Icc.mpr hax, rfl⟩ ?_
          rintro _ ⟨c, hc, rfl⟩
          have hmem : ((|g c| : ℝ) : EReal) ≤ S := le_sSup ⟨c, hc, rfl⟩
          rwa [hS, EReal.coe_le_coe_iff] at hmem
    have h1 : ((|(intOp a)^[n] g x| : ℝ) : EReal) ≤
        ((M * (intOp a)^[n] oneFn x : ℝ) : EReal) :=
      EReal.coe_le_coe_iff.mpr (abs_intOp_iterate_le_sSup n hax hg hbdd)
    rw [EReal.coe_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hM_le
      (EReal.coe_nonneg.mpr (intOp_iterate_oneFn_nonneg n hax)))
  · have hax_lt : a < x := by
      refine lt_of_le_of_ne hax fun hEq ↦ hbdd ?_
      refine ⟨|g a|, ?_⟩
      rintro _ ⟨c, hc, rfl⟩
      have hca : c = a := by
        rw [← hEq] at hc
        exact le_antisymm hc.2 hc.1
      rw [hca]
    have hS_top : sSup ((fun c ↦ ((|g c| : ℝ) : EReal)) '' Icc a x) = ⊤ := by
      rw [sSup_eq_top]
      intro b hb
      cases b using EReal.rec with
      | top => exact absurd rfl hb.ne
      | bot =>
          exact ⟨((|g a| : ℝ) : EReal), ⟨a, left_mem_Icc.mpr hax, rfl⟩, EReal.bot_lt_coe _⟩
      | coe r =>
          rw [not_bddAbove_iff] at hbdd
          obtain ⟨y, ⟨c, hc, rfl⟩, hcy⟩ := hbdd r
          exact ⟨((|g c| : ℝ) : EReal), ⟨c, hc, rfl⟩, EReal.coe_lt_coe_iff.mpr hcy⟩
    rw [hS_top, EReal.top_mul_of_pos (EReal.coe_pos.mpr (intOp_iterate_oneFn_pos n hax_lt))]
    exact le_top

/-! ### Theorem 1: Fundamental theorem of calculus for the Lebesgue integral -/

/-- Forward direction of Theorem 1: if $f$ is absolutely
continuous on $[a,b]$ ($a \le b$), then $f$ is differentiable a.e. on $[a,b]$, $f' \in L^1[a,b]$,
and $f(x) = f(a) + \int_a^x f'(t)\,dt$ for every $x \in [a,b]$. -/
theorem ftoc_lebesgue_forward {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b) :
    (∀ᵐ t ∂volume, t ∈ Icc a b → DifferentiableAt ℝ f t) ∧
      IntervalIntegrable (deriv f) volume a b ∧
      ∀ x ∈ Icc a b, ftocOp a f x = f x := by
  refine ⟨?_, hf.intervalIntegrable_deriv, ?_⟩
  · simpa only [uIcc_of_le hab] using hf.ae_differentiableAt
  · intro x hx
    have hsub : uIcc a x ⊆ uIcc a b := by
      rw [uIcc_of_le hx.1, uIcc_of_le hab]
      exact Icc_subset_Icc_right hx.2
    have hfx : AbsolutelyContinuousOnInterval f a x := hf.mono hsub
    simp only [ftocOp_apply, intOp_apply, diffOp_def]
    rw [hfx.integral_deriv_eq_sub]
    ring

/-- Fixed-point equation: any absolutely continuous function $f$ on $[a,b]$
satisfies $f(x) = (\mathcal{L}f)(x) = f(a)\mathbf{1}(x) + (\mathcal{I}_a \mathcal{D} f)(x)$ at every
$x \in [a,b]$. -/
theorem ftocOp_fixedPt_on {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b) {x : ℝ} (hx : x ∈ Icc a b) :
    ftocOp a f x = f x :=
  (ftoc_lebesgue_forward hab hf).2.2 x hx

/-- Almost-everywhere fixed-point equation: for $f$ absolutely continuous on
$[a,b]$, $\mathcal{L}f = f$ holds almost everywhere on $[a,b]$. -/
theorem ftocOp_fixedPt_ae {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b) :
    ∀ᵐ x ∂volume, x ∈ Icc a b → ftocOp a f x = f x :=
  ae_of_all volume fun _ hx ↦ ftocOp_fixedPt_on hab hf hx

/-- Converse direction of Theorem 1: if $f' \in L^1[a,b]$ ($a \le b$) and
$f(x) = f(a) + \int_a^x f'(t)\,dt$ for every $x \in [a,b]$, then $f$ is absolutely continuous
on $[a,b]$ and has derivative $f'(t)$ almost everywhere on $[a,b]$. -/
theorem ftoc_lebesgue_converse {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf' : IntervalIntegrable f' volume a b)
    (heq : ∀ x ∈ Icc a b, f x = f a + intOp a f' x) :
    AbsolutelyContinuousOnInterval f a b ∧
      ∀ᵐ t ∂volume, t ∈ Icc a b → HasDerivAt f (f' t) t := by
  constructor
  · have hac_int : AbsolutelyContinuousOnInterval (fun x ↦ ∫ t in a..x, f' t) a b :=
      hf'.absolutelyContinuousOnInterval_intervalIntegral (left_mem_uIcc (a := a) (b := b))
    have hac_const : AbsolutelyContinuousOnInterval (fun _ ↦ f a) a b :=
      LipschitzOnWith.absolutelyContinuousOnInterval (K := 0) (fun _ _ _ _ ↦ by simp)
    refine (hac_const.add hac_int).congr ?_
    rw [uIcc_of_le hab]
    intro x hx
    exact (heq x hx).symm
  · have hae_int := hf'.ae_hasDerivAt_integral
    have hae_ne : ∀ᵐ t ∂volume, t ≠ a ∧ t ≠ b :=
      (ae_iff.mpr (by simp)).and (ae_iff.mpr (by simp))
    filter_upwards [hae_int, hae_ne] with t ht ⟨hta, htb⟩ htIcc
    have htIoo : t ∈ Ioo a b :=
      ⟨lt_of_le_of_ne htIcc.1 hta.symm, lt_of_le_of_ne htIcc.2 htb⟩
    have hmem_uIcc : t ∈ uIcc a b := by
      rw [uIcc_of_le hab]
      exact htIcc
    have ha_uIcc : a ∈ uIcc a b := left_mem_uIcc
    have hderiv_int : HasDerivAt (fun x ↦ f a + ∫ s in a..x, f' s) (f' t) t :=
      (ht hmem_uIcc a ha_uIcc).const_add (f a)
    refine hderiv_int.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds htIoo.1 htIoo.2] with y hy
    exact heq y ⟨hy.1.le, hy.2.le⟩

/-- Full equivalence of Theorem 1 on $[a,b]$ ($a \le b$). -/
theorem ftoc_lebesgue_iff {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval f a b ↔
      (∀ᵐ t ∂volume, t ∈ Icc a b → DifferentiableAt ℝ f t) ∧
        IntervalIntegrable (deriv f) volume a b ∧
        ∀ x ∈ Icc a b, ftocOp a f x = f x := by
  refine ⟨ftoc_lebesgue_forward hab, fun ⟨_, hint, hfp⟩ ↦ ?_⟩
  exact (ftoc_lebesgue_converse hab hint (fun x hx ↦ (hfp x hx).symm)).1

end Papers.arxiv_2211_01318
