module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Treanungkur Mal, "On Some Applications to
   the Newton--Raphson Method", arXiv:2211.07433 (v2), https://arxiv.org/abs/2211.07433.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Core Definitions for Newton-Generated Partitions (`arXiv:2211.07433v2`)

Defines the function class $\mathscr{C}^2_{m, M}(\Omega)$ on $\Omega = [a, b]$, the Newton
iteration initialized at $x_0 = b$, the Newton errors $e_n$ and decrements $h_n$, the minimum
derivative $c = \min_{[a,b]} f'$, and the relative initial decrement $\rho = h_0 / (b - a)$,
following Treanungkur Mal, *On Some Applications to the Newton--Raphson Method*
(`arXiv:2211.07433v2`, Sections 2 and 5).

## Main definitions

- `Papers.«arxiv-2211.07433».C2NewtonClass`: the class $\mathscr{C}^2_{m, M}([a, b])$ of strictly
  increasing $C^2$ functions on $[a, b]$ ($a < b$) with $f(a) = 0$, $f'(a) > 0$, and
  $0 < m \le f''(x) \le M$ on $[a, b]$.
- `Papers.«arxiv-2211.07433».newtonStep`, `Papers.«arxiv-2211.07433».newtonIter`: Newton–Raphson
  step and iteration on `[a, b]` using `derivWithin f (Set.Icc a b)` initialized at `x₀ = b`.
- `Papers.«arxiv-2211.07433».newtonError`, `Papers.«arxiv-2211.07433».newtonDecrement`:
  `e_n = x_n - a` and `h_n = x_n - x_{n+1}`.
- `Papers.«arxiv-2211.07433».minDeriv`, `Papers.«arxiv-2211.07433».initDecrementRatio`:
  `c` and `ρ`.
-/

public section

namespace Papers.arxiv_2211_07433

open Set

/-- The function class $\mathscr{C}^2_{m, M}([a, b])$ from Section 2 (`newton.tex` lines 139–146):
strictly increasing functions $f : [a, b] \to \mathbb{R}$ ($a < b$) with $f(a) = 0$,
$f \in C^2([a, b])$, $f'(a) > 0$, and $0 < m \le f''(x) \le M$ for all $x \in [a, b]$. -/
structure C2NewtonClass (f : ℝ → ℝ) (a b m M : ℝ) : Prop where
  hab : a < b
  hm_pos : 0 < m
  strictMono : StrictMonoOn f (Icc a b)
  root_left : f a = 0
  contDiff : ContDiffOn ℝ 2 f (Icc a b)
  deriv_left_pos : 0 < derivWithin f (Icc a b) a
  second_deriv_mem : ∀ x ∈ Icc a b, iteratedDerivWithin 2 f (Icc a b) x ∈ Icc m M

/-- One scalar Newton–Raphson step on `[a, b]` using `derivWithin f (Icc a b)`. -/
noncomputable def newtonStep (f : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  x - f x / derivWithin f (Icc a b) x

theorem newtonStep_def (f : ℝ → ℝ) (a b x : ℝ) :
    newtonStep f a b x = x - f x / derivWithin f (Icc a b) x := by
  rw [newtonStep]

/-- The `n`-th Newton–Raphson iterate `x_n` on `[a, b]` initialized at `x₀ = b`. -/
noncomputable def newtonIter (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  (newtonStep f a b)^[n] b

theorem newtonIter_def (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    newtonIter f a b n = (newtonStep f a b)^[n] b := by
  rw [newtonIter]

@[simp]
theorem newtonIter_zero (f : ℝ → ℝ) (a b : ℝ) :
    newtonIter f a b 0 = b := by
  rw [newtonIter_def, Function.iterate_zero, id_eq]

theorem newtonIter_succ (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    newtonIter f a b (n + 1) =
      newtonIter f a b n -
        f (newtonIter f a b n) / derivWithin f (Icc a b) (newtonIter f a b n) := by
  rw [newtonIter_def, Function.iterate_succ_apply', ← newtonIter_def, newtonStep_def]

/-- The `n`-th Newton root error `e_n = x_n - a` (Section 2, `newton.tex` line 154). -/
noncomputable def newtonError (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  newtonIter f a b n - a

theorem newtonError_def (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    newtonError f a b n = newtonIter f a b n - a := by
  rw [newtonError]

@[simp]
theorem newtonError_zero (f : ℝ → ℝ) (a b : ℝ) :
    newtonError f a b 0 = b - a := by
  simp [newtonError_def]

/-- The `n`-th Newton decrement `h_n = x_n - x_{n+1}` (Section 2, `newton.tex` line 155). -/
noncomputable def newtonDecrement (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  newtonIter f a b n - newtonIter f a b (n + 1)

theorem newtonDecrement_def (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    newtonDecrement f a b n = newtonIter f a b n - newtonIter f a b (n + 1) := by
  rw [newtonDecrement]

/-- Algebraic identity `h_n = f(x_n) / f'(x_n)` (`newton.tex` line 156). -/
theorem newtonDecrement_eq_div (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    newtonDecrement f a b n =
      f (newtonIter f a b n) / derivWithin f (Icc a b) (newtonIter f a b n) := by
  rw [newtonDecrement_def, newtonIter_succ]
  ring

/-- Minimum of `f'` on `[a, b]`: `c = inf { derivWithin f (Icc a b) x | x ∈ [a, b] }`. -/
noncomputable def minDeriv (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sInf (derivWithin f (Icc a b) '' Icc a b)

theorem minDeriv_def (f : ℝ → ℝ) (a b : ℝ) :
    minDeriv f a b = sInf (derivWithin f (Icc a b) '' Icc a b) := by
  rw [minDeriv]

/-- Relative initial Newton decrement `ρ = h₀ / (b - a)` (Section 5, `newton.tex` line 673). -/
noncomputable def initDecrementRatio (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  newtonDecrement f a b 0 / (b - a)

theorem initDecrementRatio_def (f : ℝ → ℝ) (a b : ℝ) :
    initDecrementRatio f a b = newtonDecrement f a b 0 / (b - a) := by
  rw [initDecrementRatio]

/-- Explicit formula `ρ = f(b) / ((b - a) * f'(b))` (`newton.tex` line 674). -/
theorem initDecrementRatio_eq (f : ℝ → ℝ) (a b : ℝ) :
    initDecrementRatio f a b = f b / ((b - a) * derivWithin f (Icc a b) b) := by
  rw [initDecrementRatio_def, newtonDecrement_eq_div, newtonIter_zero, div_div, mul_comm]

end Papers.arxiv_2211_07433
