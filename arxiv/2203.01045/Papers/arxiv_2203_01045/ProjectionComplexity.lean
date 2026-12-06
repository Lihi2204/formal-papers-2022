module

/- Source paper attribution (adapted work):
   Adapted from: Frederik H. Pedersen, Jakob S. Jørgensen, and Martin S. Andersen,
   "A Bayesian Approach to CT Reconstruction with Uncertain Geometry",
   arXiv:2203.01045 (v1), https://arxiv.org/abs/2203.01045.
   Copyright (c) 2022 Frederik H. Pedersen, Jakob S. Jørgensen, and Martin S. Andersen,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted
   from the preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2203_01045.CorMetropolis
public import Papers.arxiv_2203_01045.StochasticOptimization

import Papers.arxiv_2203_01045.FanBeamGeometry

/-!
# Instrumented Projection-Counting Operations for Algorithm 2

This module defines instrumented forward-projection and back-projection primitives (`ProjCounts`,
`evalForwardProj`, `evalBackProj`) and instrumented versions of the center-of-rotation
Metropolis–Hastings loop (`mhCorLoopInstrumented`), RTO gradient (`rtoGradInstrumented`), and
FISTA inner loops (`rtoFistaStateInstrumented`, `nonnegRtoFistaStateInstrumented`), proving both
exact functional equivalence with the uninstrumented sampler operators and exact forward/back
projection counts (`k_Metro` forward projections per MH loop and `k_FISTA` forward + `k_FISTA` back
projections per FISTA loop, `arXiv:2203.01045v1`, Section 4.2, Computational remarks).

## Main declarations

- `Papers.arxiv_2203_01045.ProjCounts`,
  `Papers.arxiv_2203_01045.evalForwardProj`, `Papers.arxiv_2203_01045.evalBackProj`.
- `Papers.arxiv_2203_01045.mhCorStepInstrumented`,
  `Papers.arxiv_2203_01045.mhCorLoopInstrumented`,
  `Papers.arxiv_2203_01045.mhCorLoopInstrumented_snd`.
- `Papers.arxiv_2203_01045.rtoGradInstrumented`,
  `Papers.arxiv_2203_01045.rtoFistaStateInstrumented`,
  `Papers.arxiv_2203_01045.nonnegRtoFistaStateInstrumented`,
  `Papers.arxiv_2203_01045.rtoFistaStateInstrumented_fst_fst`,
  `Papers.arxiv_2203_01045.nonnegRtoFistaStateInstrumented_fst_fst`.

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped Matrix MatrixOrder

namespace Papers.arxiv_2203_01045

/-- Forward and back projection operation counter `(fwd, back)`. -/
structure ProjCounts where
  /-- Number of forward-projection evaluations `A_c v`. -/
  fwd : ℕ
  /-- Number of back-projection evaluations `A_cᵀ r`. -/
  back : ℕ
  deriving DecidableEq

namespace ProjCounts

/-- Zero projection count `⟨0, 0⟩`. -/
def zero : ProjCounts := ⟨0, 0⟩
theorem zero_fwd : zero.fwd = 0 := by rfl
theorem zero_back : zero.back = 0 := by rfl

/-- Componentwise addition of projection counts. -/
def add (a b : ProjCounts) : ProjCounts := ⟨a.fwd + b.fwd, a.back + b.back⟩
@[simp, grind =] theorem add_fwd (a b : ProjCounts) : (add a b).fwd = a.fwd + b.fwd := by rfl
@[simp, grind =] theorem add_back (a b : ProjCounts) : (add a b).back = a.back + b.back := by rfl
@[simp, grind =] theorem add_mk (f₁ b₁ f₂ b₂ : ℕ) :
    add ⟨f₁, b₁⟩ ⟨f₂, b₂⟩ = ⟨f₁ + f₂, b₁ + b₂⟩ := by rfl

/-- Equivalent forward-projection cost `fwd + back` (`main.tex` Section 4.2, line 237: a forward
projection and a back projection have equal computational cost). -/
def equivForward (c : ProjCounts) : ℕ := c.fwd + c.back
@[simp, grind =] theorem equivForward_mk (f b : ℕ) : equivForward ⟨f, b⟩ = f + b := by rfl
@[simp, grind =] theorem equivForward_zero : equivForward zero = 0 := by rfl
@[simp, grind =] theorem equivForward_add (a b : ProjCounts) :
    equivForward (add a b) = equivForward a + equivForward b := by
  simp only [equivForward, add_fwd, add_back]; ring

end ProjCounts

section InstrumentedOps

variable {m n : ℕ}

/-- Instrumented forward projection `M.toEuclideanLin x`, recording one forward projection. -/
def evalForwardProj (M : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) × ProjCounts :=
  (M.toEuclideanLin x, ⟨1, 0⟩)

@[simp, grind =] theorem evalForwardProj_fst (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : (evalForwardProj M x).1 = M.toEuclideanLin x := by rfl
@[simp, grind =] theorem evalForwardProj_snd (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : (evalForwardProj M x).2 = ⟨1, 0⟩ := by rfl

/-- Instrumented back projection `Mᵀ.toEuclideanLin r`, recording one back projection. -/
def evalBackProj (M : Matrix (Fin m) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) × ProjCounts :=
  (Mᵀ.toEuclideanLin r, ⟨0, 1⟩)

@[simp, grind =] theorem evalBackProj_fst (M : Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin m)) : (evalBackProj M r).1 = Mᵀ.toEuclideanLin r := by rfl
@[simp, grind =] theorem evalBackProj_snd (M : Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin m)) : (evalBackProj M r).2 = ⟨0, 1⟩ := by rfl

/-- Single instrumented Metropolis–Hastings step on `c`, caching `(c, A_c x)` so each step
requires only one new forward projection `A_{c_prop} x` (`main.tex` Section 4.2, Algorithm 1 & line
237). -/
def mhCorStepInstrumented (A : ℝ → Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (μ_c σ_c lam : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (state : ℝ × EuclideanSpace ℝ (Fin m)) (c_prop u : ℝ) :
    (ℝ × EuclideanSpace ℝ (Fin m)) × ProjCounts :=
  let (Ax_prop, cnt) := evalForwardProj (A c_prop) x
  let p_acc := min 1 (Real.exp (-(lam / 2) *
    (‖Ax_prop - b‖ ^ 2 - ‖state.2 - b‖ ^ 2) -
    ((c_prop - μ_c) ^ 2 - (state.1 - μ_c) ^ 2) / (2 * σ_c ^ 2)))
  let next := if u ≤ p_acc then (c_prop, Ax_prop) else state
  (next, cnt)

@[simp, grind =] theorem mhCorStepInstrumented_snd (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c lam : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (state : ℝ × EuclideanSpace ℝ (Fin m)) (c_prop u : ℝ) :
    (mhCorStepInstrumented A b μ_c σ_c lam x state c_prop u).2 = ⟨1, 0⟩ := by rfl

/-- Cache invariant for `mhCorStepInstrumented`: if `state.2 = (A state.1).toEuclideanLin x`,
then the updated cached forward projection equals `(A c_next).toEuclideanLin x`. -/
theorem mhCorStepInstrumented_cache (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c lam : ℝ) (x : EuclideanSpace ℝ (Fin n))
    {state : ℝ × EuclideanSpace ℝ (Fin m)} (hcache : state.2 = (A state.1).toEuclideanLin x)
    (c_prop u : ℝ) :
    (mhCorStepInstrumented A b μ_c σ_c lam x state c_prop u).1.2 =
      (A (mhCorStepInstrumented A b μ_c σ_c lam x state c_prop u).1.1).toEuclideanLin x := by
  unfold mhCorStepInstrumented
  dsimp only
  split_ifs
  · rfl
  · exact hcache

/-- Exact acceptance-rule equivalence for `mhCorStepInstrumented`: whenever `A` is measurable,
`0 < σ_c`, `0 ≤ lam`, and `state.2 = (A state.1).toEuclideanLin x`, the step updates `c` using
`corAcceptProb A b μ_c σ_c x lam state.1 c_prop`. -/
theorem mhCorStepInstrumented_fst_fst_eq {A : ℝ → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c : ℝ) {σ_c : ℝ} (hσ : 0 < σ_c) {lam : ℝ}
    (hlam : 0 ≤ lam) (x : EuclideanSpace ℝ (Fin n))
    {state : ℝ × EuclideanSpace ℝ (Fin m)} (hcache : state.2 = (A state.1).toEuclideanLin x)
    (c_prop u : ℝ) :
    (mhCorStepInstrumented A b μ_c σ_c lam x state c_prop u).1.1 =
      if u ≤ corAcceptProb A b μ_c σ_c x lam state.1 c_prop then c_prop else state.1 := by
  unfold mhCorStepInstrumented
  dsimp only
  simp_rw [evalForwardProj_fst, hcache,
    ← corAcceptProb_eq_min_exp hA b μ_c hσ x hlam state.1 c_prop]
  split_ifs <;> rfl

/-- Instrumented `k_Metro`-iteration Metropolis–Hastings loop for `c`, tracking `(c, A_c x)` and
accumulated `ProjCounts`. -/
def mhCorLoopInstrumented (A : ℝ → Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (μ_c σ_c lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) (c₀ : ℝ) (mhStream : ℕ → ℝ × ℝ) :
    ℕ → (ℝ × EuclideanSpace ℝ (Fin m)) × ProjCounts
  | 0 => ((c₀, (A c₀).toEuclideanLin x), ProjCounts.zero)
  | k + 1 =>
    let res := mhCorLoopInstrumented A b μ_c σ_c lam x c₀ mhStream k
    let step := mhCorStepInstrumented A b μ_c σ_c lam x res.1
      (mhStream k).1 (mhStream k).2
    (step.1, ProjCounts.add res.2 step.2)

/-- Cache invariant for `mhCorLoopInstrumented` at every iteration count `k_Metro`. -/
theorem mhCorLoopInstrumented_cache (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c lam : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (c₀ : ℝ) (mhStream : ℕ → ℝ × ℝ) (k_Metro : ℕ) :
    (mhCorLoopInstrumented A b μ_c σ_c lam x c₀ mhStream k_Metro).1.2 =
      (A (mhCorLoopInstrumented A b μ_c σ_c lam x c₀ mhStream k_Metro).1.1).toEuclideanLin x := by
  induction k_Metro with
  | zero => rfl
  | succ k ih => exact mhCorStepInstrumented_cache A b μ_c σ_c lam x ih _ _

/-- Exact projection count of `mhCorLoopInstrumented`: `k_Metro` forward projections and `0` back
projections. -/
@[simp, grind =] theorem mhCorLoopInstrumented_snd (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c lam : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (c₀ : ℝ) (mhStream : ℕ → ℝ × ℝ) (k_Metro : ℕ) :
    (mhCorLoopInstrumented A b μ_c σ_c lam x c₀ mhStream k_Metro).2 = ⟨k_Metro, 0⟩ := by
  induction k_Metro with
  | zero => rfl
  | succ k ih =>
    change ProjCounts.add (mhCorLoopInstrumented A b μ_c σ_c lam x c₀ mhStream k).2
      (mhCorStepInstrumented A b μ_c σ_c lam x _ _ _).2 = ⟨k + 1, 0⟩
    rw [ih, mhCorStepInstrumented_snd, ProjCounts.add_mk, add_zero]

/-- Instrumented RTO gradient evaluation: performs one `evalForwardProj` (`M y`) and one
`evalBackProj` (`Mᵀ r`). -/
def rtoGradInstrumented (M : Matrix (Fin m) (Fin n) ℝ) (S_x : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam δ : ℝ) (ξ_m : EuclideanSpace ℝ (Fin m))
    (ξ_n y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) × ProjCounts :=
  let (My, cntFwd) := evalForwardProj M y
  let (Mtr, cntBack) := evalBackProj M (My - b - (Real.sqrt lam)⁻¹ • ξ_m)
  let g := lam • Mtr +
    δ • (CFC.sqrt S_x⁻¹)ᵀ.toEuclideanLin
      ((CFC.sqrt S_x⁻¹).toEuclideanLin y - (Real.sqrt δ)⁻¹ • ξ_n)
  (g, ProjCounts.add cntFwd cntBack)

/-- `rtoGradInstrumented` returns the exact value of `rtoGrad`. -/
@[simp, grind =] theorem rtoGradInstrumented_fst (M : Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (lam δ : ℝ)
    (ξ_m : EuclideanSpace ℝ (Fin m)) (ξ_n y : EuclideanSpace ℝ (Fin n)) :
    (rtoGradInstrumented M S_x b lam δ ξ_m ξ_n y).1 = rtoGrad M S_x b lam δ ξ_m ξ_n y := by
  rw [rtoGrad_def]; rfl

/-- `rtoGradInstrumented` records exactly `1` forward projection and `1` back projection. -/
@[simp, grind =] theorem rtoGradInstrumented_snd (M : Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (lam δ : ℝ)
    (ξ_m : EuclideanSpace ℝ (Fin m)) (ξ_n y : EuclideanSpace ℝ (Fin n)) :
    (rtoGradInstrumented M S_x b lam δ ξ_m ξ_n y).2 = ⟨1, 1⟩ := by rfl

/-- Parametric instrumented FISTA state recursion calling `rtoGradInstrumented` once per step. -/
def fistaStateInstrumented (M : Matrix (Fin m) (Fin n) ℝ) (S_x : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam δ : ℝ) (ξ_m : EuclideanSpace ℝ (Fin m))
    (ξ_n : EuclideanSpace ℝ (Fin n)) (τ : ℝ)
    (prox : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ProjCounts
  | 0 => ((x₀, x₀), ProjCounts.zero)
  | k + 1 =>
    let ((x_k, y_k), cnt_k) := fistaStateInstrumented M S_x b lam δ ξ_m ξ_n τ prox x₀ k
    let (g_k, cnt_g) := rtoGradInstrumented M S_x b lam δ ξ_m ξ_n y_k
    let xNext := prox (y_k - (τ.toNNReal : ℝ) • g_k)
    let yNext := xNext +
      ((TauCeti.nesterovWeight k - 1) / TauCeti.nesterovWeight (k + 1)) • (xNext - x_k)
    ((xNext, yNext), ProjCounts.add cnt_k cnt_g)

/-- Exact projection count of `fistaStateInstrumented`: `k_FISTA` forward and `k_FISTA` back
projections. -/
@[simp, grind =] theorem fistaStateInstrumented_snd (M : Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (lam δ : ℝ)
    (ξ_m : EuclideanSpace ℝ (Fin m)) (ξ_n : EuclideanSpace ℝ (Fin n)) (τ : ℝ)
    (prox : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (k_FISTA : ℕ) :
    (fistaStateInstrumented M S_x b lam δ ξ_m ξ_n τ prox x₀ k_FISTA).2 = ⟨k_FISTA, k_FISTA⟩ := by
  induction k_FISTA with
  | zero => rfl
  | succ k ih =>
    dsimp only [fistaStateInstrumented]
    rw [ih, rtoGradInstrumented_snd, ProjCounts.add_mk]

private theorem fistaStateInstrumented_fst_eq (M : Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (lam δ : ℝ)
    (ξ_m : EuclideanSpace ℝ (Fin m)) (ξ_n : EuclideanSpace ℝ (Fin n)) (τ : ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → EReal)
    (prox : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hprox : ∀ y : EuclideanSpace ℝ (Fin n),
      TauCeti.proxGradStep (rtoGrad M S_x b lam δ ξ_m ξ_n) ψ τ.toNNReal y =
        prox (y - (τ.toNNReal : ℝ) • rtoGrad M S_x b lam δ ξ_m ξ_n y))
    (x₀ : EuclideanSpace ℝ (Fin n)) (k_FISTA : ℕ) :
    (fistaStateInstrumented M S_x b lam δ ξ_m ξ_n τ prox x₀ k_FISTA).1 =
      TauCeti.fistaState (rtoGrad M S_x b lam δ ξ_m ξ_n) ψ τ.toNNReal
        TauCeti.nesterovWeight x₀ k_FISTA := by
  induction k_FISTA with
  | zero => rfl
  | succ k ih =>
    dsimp only [fistaStateInstrumented]
    simp_rw [TauCeti.fistaState_succ, rtoGradInstrumented_fst, ih, ← hprox]

/-- Instrumented unconstrained FISTA state sequence (`prox = id`). -/
def rtoFistaStateInstrumented (M : Matrix (Fin m) (Fin n) ℝ) (S_x : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam δ : ℝ) (ξ_m : EuclideanSpace ℝ (Fin m))
    (ξ_n : EuclideanSpace ℝ (Fin n)) (τ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k_FISTA : ℕ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ProjCounts :=
  fistaStateInstrumented M S_x b lam δ ξ_m ξ_n τ id x₀ k_FISTA

/-- Instrumented nonnegativity-constrained FISTA state sequence (`prox = ctOrthantProj`). -/
def nonnegRtoFistaStateInstrumented (M : Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (lam δ : ℝ)
    (ξ_m : EuclideanSpace ℝ (Fin m)) (ξ_n : EuclideanSpace ℝ (Fin n)) (τ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k_FISTA : ℕ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ProjCounts :=
  fistaStateInstrumented M S_x b lam δ ξ_m ξ_n τ ctOrthantProj x₀ k_FISTA

@[simp, grind =] theorem rtoFistaStateInstrumented_snd (M : Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (lam δ : ℝ)
    (ξ_m : EuclideanSpace ℝ (Fin m)) (ξ_n : EuclideanSpace ℝ (Fin n)) (τ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k_FISTA : ℕ) :
    (rtoFistaStateInstrumented M S_x b lam δ ξ_m ξ_n τ x₀ k_FISTA).2 = ⟨k_FISTA, k_FISTA⟩ :=
  fistaStateInstrumented_snd M S_x b lam δ ξ_m ξ_n τ id x₀ k_FISTA

@[simp, grind =] theorem nonnegRtoFistaStateInstrumented_snd (M : Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (lam δ : ℝ)
    (ξ_m : EuclideanSpace ℝ (Fin m)) (ξ_n : EuclideanSpace ℝ (Fin n)) (τ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k_FISTA : ℕ) :
    (nonnegRtoFistaStateInstrumented M S_x b lam δ ξ_m ξ_n τ x₀ k_FISTA).2 =
      ⟨k_FISTA, k_FISTA⟩ :=
  fistaStateInstrumented_snd M S_x b lam δ ξ_m ξ_n τ ctOrthantProj x₀ k_FISTA

/-- Exact functional equivalence: `(rtoFistaStateInstrumented ...).1.1` equals `rtoFistaIter`. -/
@[simp, grind =] theorem rtoFistaStateInstrumented_fst_fst (M : Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (lam δ : ℝ)
    (ξ_m : EuclideanSpace ℝ (Fin m)) (ξ_n : EuclideanSpace ℝ (Fin n)) (τ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k_FISTA : ℕ) :
    (rtoFistaStateInstrumented M S_x b lam δ ξ_m ξ_n τ x₀ k_FISTA).1.1 =
      rtoFistaIter M S_x b lam δ ξ_m ξ_n τ x₀ k_FISTA := by
  rw [rtoFistaStateInstrumented,
    fistaStateInstrumented_fst_eq M S_x b lam δ ξ_m ξ_n τ 0 id
      (fun y ↦ TauCeti.proxGradStep_zero_regularizer _ _ y),
    rtoFistaIter_def, TauCeti.fistaX_def]

/-- Exact functional equivalence (`0 < τ`): `(nonnegRtoFistaStateInstrumented ...).1.1` equals
`nonnegRtoFistaIter`. -/
@[simp, grind =] theorem nonnegRtoFistaStateInstrumented_fst_fst (M : Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (lam δ : ℝ)
    (ξ_m : EuclideanSpace ℝ (Fin m)) (ξ_n : EuclideanSpace ℝ (Fin n)) {τ : ℝ} (hτ : 0 < τ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k_FISTA : ℕ) :
    (nonnegRtoFistaStateInstrumented M S_x b lam δ ξ_m ξ_n τ x₀ k_FISTA).1.1 =
      nonnegRtoFistaIter M S_x b lam δ ξ_m ξ_n τ x₀ k_FISTA := by
  rw [nonnegRtoFistaStateInstrumented,
    fistaStateInstrumented_fst_eq M S_x b lam δ ξ_m ξ_n τ (nonnegOrthantIndicator n)
      ctOrthantProj (fun y ↦ by
        rw [TauCeti.proxGradStep_def, proximalMap_nonnegOrthantIndicator (Real.toNNReal_pos.mpr hτ),
          ctOrthantProj_def]),
    nonnegRtoFistaIter_def, TauCeti.fistaX_def]

end InstrumentedOps

end Papers.arxiv_2203_01045
