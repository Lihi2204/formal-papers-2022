/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijie Lu, Manuel Pinto, Y-H Xia, "Higher
   regularity of homeomorphisms in the Hartman-Grobman theorem and a conjecture on its
   sharpness", arXiv:2201.12945, https://arxiv.org/abs/2201.12945. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.HyperbolicLinear
public import PaperLib.Analysis.ODE.NonautonomousDichotomy.Basic
public import PaperLib.Analysis.ODE.NonautonomousDichotomy.Conjecture
public import PaperLib.Analysis.ODE.NonautonomousDichotomy.Green
public import PaperLib.Analysis.ODE.NonautonomousDichotomy.Semilinear

import PaperLib.Analysis.ODE.DichotomyInequality

/-!
# Foundational Bridges, Dichotomy Inequalities, and Canonical Linearization Maps

Core definitions, bridges to `PaperLib.Analysis.ODE`, dichotomy integral inequalities, radial
cutoff Lipschitz bounds, Coppel unit-integral estimates, and canonical conjugacy constructors
for Weijie Lu, Manuel Pinto, and Y-H Xia, *"Higher regularity of homeomorphisms in the
Hartman-Grobman theorem and a conjecture on its sharpness"* (`arXiv:2201.12945`).

## Main declarations

* `Papers.arxiv_2201_12945.isTopConjugate`, `Papers.arxiv_2201_12945.isLocalTopConjugate`:
  global and local nonautonomous topological conjugacies on `EuclideanSpace ℝ (Fin n)`
  (Definition 2.1).
* `Papers.arxiv_2201_12945.HasMatrixExpDichotomy`,
  `Papers.arxiv_2201_12945.HasMatrixExpDichotomy.toUniformExpDichotomy`:
  matrix fundamental-solution exponential dichotomy (Definition 2.2)
  and its bridge to `ODE.HasUniformExpDichotomy`.
* `Papers.arxiv_2201_12945.first_dichotomy_ineq_finite`,
  `Papers.arxiv_2201_12945.first_dichotomy_ineq_infinite`,
  `Papers.arxiv_2201_12945.second_dichotomy_ineq_finite`,
  `Papers.arxiv_2201_12945.second_dichotomy_ineq_infinite`: first and second dichotomic integral
  inequalities on finite and semi-infinite intervals (Lemmas 2.3 and 2.4).
* `Papers.arxiv_2201_12945.radial_extension_lipschitz`,
  `Papers.arxiv_2201_12945.coppel_expKernelOp_bound`: radial closed-ball extension Lipschitz
  estimate (Lemma 2.6) and Coppel unit-integral convolution bound (Lemma 2.9).
* `Papers.arxiv_2201_12945.IsGlobalPerturbation`, `Papers.arxiv_2201_12945.solX`,
  `Papers.arxiv_2201_12945.solY`, `Papers.arxiv_2201_12945.dispH`,
  `Papers.arxiv_2201_12945.dispG`, `Papers.arxiv_2201_12945.conjH`,
  `Papers.arxiv_2201_12945.conjG`: global perturbation hypotheses, nonlinear/linear flows,
  bounded Green displacements `h`, `g`, and canonical conjugacy maps `H`, `G`.

## Source correspondence

* Source: `main.tex` (`arXiv:2201.12945v1`).
* Definition 2.1: `isTopConjugate`, `isLocalTopConjugate`.
* Definition 2.2: `HasMatrixExpDichotomy`, `HasMatrixExpDichotomy.toUniformExpDichotomy`.
* Lemma 2.3: `first_dichotomy_ineq_finite`, `first_dichotomy_ineq_infinite`.
* Lemma 2.4: `second_dichotomy_ineq_finite`, `second_dichotomy_ineq_infinite`.
* Lemma 2.6: `radial_extension_lipschitz`.
* Lemma 2.9: `coppel_expKernelOp_bound`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology

namespace Papers.arxiv_2201_12945

section ConjugacyAndDichotomy

/-- Global nonautonomous topological conjugacy between `x' = f(t, x)` and `y' = g(t, y)` on
`EuclideanSpace ℝ (Fin n)` (Definition 2.1). -/
@[expose] def isTopConjugate {n : ℕ}
    (f g H G : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ODE.IsNonautonomousTopologicalConjugacy f g H G

/-- Unfolding characterization of `isTopConjugate`. -/
@[simp]
theorem isTopConjugate_iff {n : ℕ}
    {f g H G : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    isTopConjugate f g H G ↔ ODE.IsNonautonomousTopologicalConjugacy f g H G :=
  Iff.rfl

/-- Local nonautonomous topological conjugacy on the closed ball `Metric.closedBall 0 ε` in
`EuclideanSpace ℝ (Fin n)` (Theorem 2.7). -/
@[expose] def isLocalTopConjugate {n : ℕ} (ε : ℝ)
    (f g H G : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ODE.IsLocalNonautonomousTopologicalConjugacy (Metric.closedBall 0 ε) f g H G

/-- Unfolding characterization of `isLocalTopConjugate`. -/
@[simp]
theorem isLocalTopConjugate_iff {n : ℕ} {ε : ℝ}
    {f g H G : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    isLocalTopConjugate ε f g H G ↔
      ODE.IsLocalNonautonomousTopologicalConjugacy (Metric.closedBall 0 ε) f g H G :=
  Iff.rfl

/-- Exponential dichotomy of a continuous matrix system `x' = A(t) x` in terms of a fundamental
matrix `U(t)` (`U'(t) = A(t) U(t)`, `det U(0) ≠ 0`) and invariant projection family `P(s)`
(Definition 2.2). -/
@[expose] def HasMatrixExpDichotomy {n : ℕ} (A U P : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (K α : ℝ) : Prop :=
  Continuous A ∧
  (∀ t : ℝ, HasDerivAt U (A t * U t) t) ∧
  (U 0).det ≠ 0 ∧
  0 < K ∧
  0 < α ∧
  (∀ s : ℝ, P s * P s = P s) ∧
  (∀ t s : ℝ, U t * (U s)⁻¹ * P s = P t * (U t * (U s)⁻¹)) ∧
  (∀ t s : ℝ, s ≤ t →
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (U t * (U s)⁻¹ * P s)‖ ≤
      K * Real.exp (-α * (t - s))) ∧
  (∀ t s : ℝ, t ≤ s →
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (U t * (U s)⁻¹ * (1 - P s))‖ ≤
      K * Real.exp (α * (t - s)))

/-- Unfolding characterization of `HasMatrixExpDichotomy`. -/
theorem hasMatrixExpDichotomy_def {n : ℕ} (A U P : ℝ → Matrix (Fin n) (Fin n) ℝ) (K α : ℝ) :
    HasMatrixExpDichotomy A U P K α ↔
      Continuous A ∧
      (∀ t : ℝ, HasDerivAt U (A t * U t) t) ∧
      (U 0).det ≠ 0 ∧
      0 < K ∧
      0 < α ∧
      (∀ s : ℝ, P s * P s = P s) ∧
      (∀ t s : ℝ, U t * (U s)⁻¹ * P s = P t * (U t * (U s)⁻¹)) ∧
      (∀ t s : ℝ, s ≤ t →
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (U t * (U s)⁻¹ * P s)‖ ≤
          K * Real.exp (-α * (t - s))) ∧
      (∀ t s : ℝ, t ≤ s →
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (U t * (U s)⁻¹ * (1 - P s))‖ ≤
          K * Real.exp (α * (t - s))) :=
  Iff.rfl

/-- Bridge from matrix fundamental-solution exponential dichotomy (`HasMatrixExpDichotomy`) to the
Banach-space propagator dichotomy `ODE.HasUniformExpDichotomy` on `EuclideanSpace ℝ (Fin n)`. -/
theorem HasMatrixExpDichotomy.toUniformExpDichotomy {n : ℕ}
    {A U P : ℝ → Matrix (Fin n) (Fin n) ℝ} {K α : ℝ}
    (hD : HasMatrixExpDichotomy A U P K α) :
    ODE.HasUniformExpDichotomy
      (fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A t))
      (fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (P t)) K α := by
  rcases hD with ⟨hA, hU, hU₀, hK, hα, hP_idem, hP_comm, h_fwd, h_bwd⟩
  have hprop (t s : ℝ) :
      Matrix.toEuclideanCLM (𝕜 := ℝ) (U t * (U s)⁻¹) =
        TauCeti.linearPropagator (fun τ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A τ)) t s :=
    (ODE.toEuclideanCLM_fundamentalMatrix_mul_inv_eq_linearPropagator hA hU hU₀ t s).2
  rw [ODE.hasUniformExpDichotomy_iff]
  refine ⟨hK, hα, ?_, ?_, ?_, ?_⟩
  · intro s
    rw [← map_mul, hP_idem s]
  · intro t s
    rw [← hprop t s, ← map_mul, ← map_mul, hP_comm t s]
  · intro t s hst
    rw [← hprop t s, ← map_mul]
    exact h_fwd t s hst
  · intro t s hts
    have h1 : (1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) (P s) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - P s) := by
      rw [map_sub, map_one]
    rw [← hprop t s, h1, ← map_mul]
    exact h_bwd t s hts

end ConjugacyAndDichotomy

section DichotomyInequalities

/-- **First dichotomic inequality on a finite interval `[t₀, s]`** (Lemma 2.3,
finite endpoint `s < ∞`). -/
theorem first_dichotomy_ineq_finite {t₀ s α α₁ α₂ c c₁ c₂ θ₁ M : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 ≤ α₂) (hα : α = α₁ + α₂)
    (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hθ₁ : θ₁ < 1)
    {b u : ℝ → ℝ}
    (hb_int : IntegrableOn b (Icc t₀ s))
    (hb₀ : ∀ t ∈ Icc t₀ s, 0 ≤ b t)
    (hu₀ : ∀ t ∈ Icc t₀ s, 0 ≤ u t)
    (hu_bdd : ∀ t ∈ Icc t₀ s, u t ≤ M)
    (hu_ineq : ∀ t ∈ Icc t₀ s,
      u t ≤ c * Real.exp (-α * (t - t₀)) +
        c₁ * (∫ τ in t₀..t, Real.exp (-α * (t - τ)) * (b τ * u τ)) +
        c₂ * (∫ τ in t..s, Real.exp (-α * (τ - t)) * (b τ * u τ)))
    (hL_bound : ∀ t ∈ Icc t₀ s,
      c₁ * (∫ τ in t₀..t, Real.exp (-α₁ * (t - τ)) * b τ) +
        c₂ * (∫ τ in t..s, Real.exp (-α₁ * (τ - t)) * b τ) ≤ θ₁) :
    ∀ t ∈ Icc t₀ s, u t ≤ c / (1 - θ₁) * Real.exp (-α₂ * (t - t₀)) :=
  ODE.firstDichotomyInequality_Icc hα₁ hα₂ hα hc hc₁ hc₂ hθ₁ hb_int hb₀ hu₀ hu_bdd hu_ineq
    hL_bound

/-- **First dichotomic inequality on `[t₀, ∞)`** (Lemma 2.3, infinite endpoint `s = ∞`). -/
theorem first_dichotomy_ineq_infinite {t₀ α α₁ α₂ c c₁ c₂ θ₁ M : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 ≤ α₂) (hα : α = α₁ + α₂)
    (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hθ₁ : θ₁ < 1)
    {b u : ℝ → ℝ}
    (hb₀ : ∀ t ∈ Ici t₀, 0 ≤ b t)
    (hb_int_left : c₁ ≠ 0 → ∀ t ∈ Ici t₀,
      IntervalIntegrable (fun τ : ℝ ↦ Real.exp (-α₁ * (t - τ)) * b τ) volume t₀ t)
    (hb_int_right : c₂ ≠ 0 → ∀ t ∈ Ici t₀,
      IntegrableOn (fun τ : ℝ ↦ Real.exp (-α₁ * (τ - t)) * b τ) (Ioi t))
    (hu₀ : ∀ t ∈ Ici t₀, 0 ≤ u t)
    (hu_bdd : ∀ t ∈ Ici t₀, u t ≤ M)
    (hu_ineq : ∀ t ∈ Ici t₀,
      u t ≤ c * Real.exp (-α * (t - t₀)) +
        c₁ * (∫ τ in t₀..t, Real.exp (-α * (t - τ)) * (b τ * u τ)) +
        c₂ * (∫ τ in Ioi t, Real.exp (-α * (τ - t)) * (b τ * u τ)))
    (hL_bound : ∀ t ∈ Ici t₀,
      c₁ * (∫ τ in t₀..t, Real.exp (-α₁ * (t - τ)) * b τ) +
        c₂ * (∫ τ in Ioi t, Real.exp (-α₁ * (τ - t)) * b τ) ≤ θ₁) :
    ∀ t ∈ Ici t₀, u t ≤ c / (1 - θ₁) * Real.exp (-α₂ * (t - t₀)) :=
  ODE.firstDichotomyInequality_Ici hα₁ hα₂ hα hc hc₁ hc₂ hθ₁ hb₀ hb_int_left hb_int_right hu₀
    hu_bdd hu_ineq hL_bound

/-- **Second dichotomic inequality on a finite interval `[t₀, s]`** (Lemma 2.4,
finite endpoint `t₀ > -∞`). -/
theorem second_dichotomy_ineq_finite {t₀ s α α₁ α₂ c c₁ c₂ θ₁ M : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 ≤ α₂) (hα : α = α₁ + α₂)
    (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hθ₁ : θ₁ < 1)
    {b u : ℝ → ℝ}
    (hb_int : IntegrableOn b (Icc t₀ s))
    (hb₀ : ∀ t ∈ Icc t₀ s, 0 ≤ b t)
    (hu₀ : ∀ t ∈ Icc t₀ s, 0 ≤ u t)
    (hu_bdd : ∀ t ∈ Icc t₀ s, u t ≤ M)
    (hu_ineq : ∀ t ∈ Icc t₀ s,
      u t ≤ c * Real.exp (-α * (s - t)) +
        c₁ * (∫ τ in t₀..t, Real.exp (-α * (t - τ)) * (b τ * u τ)) +
        c₂ * (∫ τ in t..s, Real.exp (-α * (τ - t)) * (b τ * u τ)))
    (hL_bound : ∀ t ∈ Icc t₀ s,
      c₁ * (∫ τ in t₀..t, Real.exp (-α₁ * (t - τ)) * b τ) +
        c₂ * (∫ τ in t..s, Real.exp (-α₁ * (τ - t)) * b τ) ≤ θ₁) :
    ∀ t ∈ Icc t₀ s, u t ≤ c / (1 - θ₁) * Real.exp (-α₂ * (s - t)) :=
  ODE.secondDichotomyInequality_Icc hα₁ hα₂ hα hc hc₁ hc₂ hθ₁ hb_int hb₀ hu₀ hu_bdd hu_ineq
    hL_bound

/-- **Second dichotomic inequality on `(-∞, s]`** (Lemma 2.4, infinite endpoint `t₀ = -∞`). -/
theorem second_dichotomy_ineq_infinite {s α α₁ α₂ c c₁ c₂ θ₁ M : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 ≤ α₂) (hα : α = α₁ + α₂)
    (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hθ₁ : θ₁ < 1)
    {b u : ℝ → ℝ}
    (hb₀ : ∀ t ∈ Iic s, 0 ≤ b t)
    (hb_int_left : c₁ ≠ 0 → ∀ t ∈ Iic s,
      IntegrableOn (fun τ : ℝ ↦ Real.exp (-α₁ * (t - τ)) * b τ) (Iic t))
    (hb_int_right : c₂ ≠ 0 → ∀ t ∈ Iic s,
      IntervalIntegrable (fun τ : ℝ ↦ Real.exp (-α₁ * (τ - t)) * b τ) volume t s)
    (hu₀ : ∀ t ∈ Iic s, 0 ≤ u t)
    (hu_bdd : ∀ t ∈ Iic s, u t ≤ M)
    (hu_ineq : ∀ t ∈ Iic s,
      u t ≤ c * Real.exp (-α * (s - t)) +
        c₁ * (∫ τ in Iic t, Real.exp (-α * (t - τ)) * (b τ * u τ)) +
        c₂ * (∫ τ in t..s, Real.exp (-α * (τ - t)) * (b τ * u τ)))
    (hL_bound : ∀ t ∈ Iic s,
      c₁ * (∫ τ in Iic t, Real.exp (-α₁ * (t - τ)) * b τ) +
        c₂ * (∫ τ in t..s, Real.exp (-α₁ * (τ - t)) * b τ) ≤ θ₁) :
    ∀ t ∈ Iic s, u t ≤ c / (1 - θ₁) * Real.exp (-α₂ * (s - t)) :=
  ODE.secondDichotomyInequality_Iic hα₁ hα₂ hα hc hc₁ hc₂ hθ₁ hb₀ hb_int_left hb_int_right hu₀
    hu_bdd hu_ineq hL_bound

end DichotomyInequalities

section ElementaryLemmas

/-- **Radial closed-ball extension bound** (Lemma 2.6): extending `F` from
`Metric.closedBall 0 ε` to `EuclideanSpace ℝ (Fin n)` via `ODE.radialBallExtend ε F` preserves
the Lipschitz constant `r(t)` (hence satisfies `≤ 2 * r(t) * ‖x - y‖`) and satisfies
`‖ODE.radialBallExtend ε F t x‖ ≤ r(t) * ε` when `F(t, 0) = 0`. -/
theorem radial_extension_lipschitz {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {r : ℝ → ℝ}
    (hr : ∀ t : ℝ, 0 ≤ r t) (hF₀ : ∀ t : ℝ, F t 0 = 0)
    (hF_lip : ∀ t : ℝ, ∀ x y : EuclideanSpace ℝ (Fin n),
      ‖x‖ ≤ ε → ‖y‖ ≤ ε → ‖F t x - F t y‖ ≤ r t * ‖x - y‖) :
    (∀ t : ℝ, ∀ x y : EuclideanSpace ℝ (Fin n),
      ‖ODE.radialBallExtend ε F t x - ODE.radialBallExtend ε F t y‖ ≤ 2 * r t * ‖x - y‖) ∧
    (∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin n),
      ‖ODE.radialBallExtend ε F t x‖ ≤ r t * ε) := by
  refine ⟨fun t x y ↦ ?_, fun t x ↦ ODE.norm_radialBallExtend_le_of_zero hε hr hF₀ hF_lip t x⟩
  have h1 := ODE.norm_radialBallExtend_sub_le_of_inner hε hr hF_lip t x y
  have hnonneg : 0 ≤ r t * ‖x - y‖ := mul_nonneg (hr t) (norm_nonneg _)
  linarith

/-- **Coppel's unit-integral exponential convolution bound** (Lemma 2.9):
if `μ : ℝ → ℝ` is nonnegative and locally integrable with `∫ s in t..(t + 1), μ s ≤ C_μ` for all
`t ∈ ℝ`, then `ODE.expKernelOp α μ t ≤ 2 * (1 - Real.exp (-α))⁻¹ * C_μ`. -/
theorem coppel_expKernelOp_bound {α C_μ : ℝ} (hα : 0 < α) {μ : ℝ → ℝ}
    (hμ_loc : LocallyIntegrable μ volume) (hμ₀ : ∀ t : ℝ, 0 ≤ μ t)
    (hμ_unit : ∀ t : ℝ, (∫ s in t..(t + 1), μ s) ≤ C_μ) (t : ℝ) :
    ODE.expKernelOp α μ t ≤ 2 * (1 - Real.exp (-α))⁻¹ * C_μ := by
  have h := ODE.expKernelOp_le_of_bdd_unit_integral hα hμ_loc (Eventually.of_forall hμ₀) hμ_unit t
  simpa [div_eq_mul_inv] using h

end ElementaryLemmas

section CanonicalLinearization

/-- Standing hypotheses of Theorem 2.5: `x' = A(t) x` has a uniform
exponential dichotomy `(P, K, α)` on `EuclideanSpace ℝ (Fin n)`, and `f(t, x)` is jointly
continuous with locally integrable Lipschitz weight `r(t)` and bound `μ(t)` satisfying
`sup_t ℒ_α(μ)(t) ≤ M_μ < ∞` and `sup_t ℒ_α(r)(t) ≤ θ < K⁻¹`. -/
@[expose] def IsGlobalPerturbation {n : ℕ}
    (A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (r μ : ℝ → ℝ) (K α θ M_μ : ℝ) : Prop :=
  Continuous A ∧
  ODE.HasUniformExpDichotomy A P K α ∧
  Continuous (Function.uncurry f) ∧
  LocallyIntegrable r volume ∧
  (∀ t : ℝ, 0 ≤ r t) ∧
  (∀ t : ℝ, 0 ≤ μ t) ∧
  (∀ t : ℝ, ∀ x y : EuclideanSpace ℝ (Fin n), ‖f t x - f t y‖ ≤ r t * ‖x - y‖) ∧
  (∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), ‖f t x‖ ≤ μ t) ∧
  (∀ t : ℝ, Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s|) * μ s)) ∧
  (∀ t : ℝ, ODE.expKernelOp α μ t ≤ M_μ) ∧
  (∀ t : ℝ, ODE.expKernelOp α r t ≤ θ) ∧
  θ < K⁻¹

/-- Unique global classical solution `X(t, τ, ξ)` of `x' = A(t) x + f(t, x)` with `X(τ) = ξ`. -/
@[expose] def solX {n : ℕ}
    (A : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (r : ℝ → ℝ) (t τ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ODE.nonautSemilinearSol A f r t τ ξ

/-- Definitional unfolding of `solX`. -/
theorem solX_def {n : ℕ}
    (A : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (r : ℝ → ℝ) (t τ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    solX A f r t τ ξ = ODE.nonautSemilinearSol A f r t τ ξ := rfl

/-- Unique global solution `Y(t, τ, ξ)` of the linear system `y' = A(t) y` with `Y(τ) = ξ`. -/
@[expose] def solY {n : ℕ}
    (A : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (t τ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  TauCeti.linearPropagator A t τ ξ

/-- Definitional unfolding of `solY`. -/
theorem solY_def {n : ℕ}
    (A : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (t τ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    solY A t τ ξ = TauCeti.linearPropagator A t τ ξ := rfl

/-- Bounded displacement `h(t, (τ, ξ)) = -𝒦(f(·, X(·, τ, ξ)))(t)` solving
`Z' = A(t) Z - f(t, X(t, τ, ξ))` (Lemma 3.1). -/
@[expose] def dispH {n : ℕ}
    (A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (r : ℝ → ℝ) (t τ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  -ODE.nonautGreenOp A P (fun s ↦ f s (solX A f r s τ ξ)) t

/-- Definitional unfolding of `dispH`. -/
theorem dispH_def {n : ℕ}
    (A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (r : ℝ → ℝ) (t τ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    dispH A P f r t τ ξ =
      -ODE.nonautGreenOp A P (fun s ↦ f s (solX A f r s τ ξ)) t := rfl

/-- Predicate stating that `Z : ℝ → EuclideanSpace ℝ (Fin n)` is a globally bounded fixed point
of the Green operator `Z ↦ 𝒦(f(·, Y(·, τ, ξ) + Z(·)))` (Lemma 3.2). -/
@[expose] def IsGreenFixedPoint {n : ℕ}
    (A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ : ℝ) (ξ : EuclideanSpace ℝ (Fin n))
    (Z : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  Continuous Z ∧ (∃ B : ℝ, ∀ t : ℝ, ‖Z t‖ ≤ B) ∧
    ∀ t : ℝ, Z t = ODE.nonautGreenOp A P (fun s ↦ f s (solY A s τ ξ + Z s)) t

/-- Canonical bounded displacement `g(t, (τ, ξ))` solving `Z' = A(t) Z + f(t, Y(t, τ, ξ) + Z)`
via the unique bounded fixed point of the Green contraction (Lemma 3.2). -/
@[expose] def dispG {n : ℕ}
    (A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t τ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  @dite _ (∃ Z : ℝ → EuclideanSpace ℝ (Fin n), IsGreenFixedPoint A P f τ ξ Z)
    (Classical.dec _) (fun h ↦ h.choose t) (fun _ ↦ 0)

/-- Definitional unfolding of `dispG`. -/
theorem dispG_def {n : ℕ}
    (A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t τ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    dispG A P f t τ ξ =
      @dite _ (∃ Z : ℝ → EuclideanSpace ℝ (Fin n), IsGreenFixedPoint A P f τ ξ Z)
        (Classical.dec _) (fun h ↦ h.choose t) (fun _ ↦ 0) := rfl

/-- Canonical forward conjugacy map `H(t, x) = x + h(t, (t, x))`. -/
@[expose] def conjH {n : ℕ}
    (A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (r : ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x + dispH A P f r t t x

/-- Definitional unfolding of `conjH`. -/
theorem conjH_def {n : ℕ}
    (A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (r : ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    conjH A P f r t x = x + dispH A P f r t t x := rfl

/-- Canonical inverse conjugacy map `G(t, y) = y + g(t, (t, y))`. -/
@[expose] def conjG {n : ℕ}
    (A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  y + dispG A P f t t y

/-- Definitional unfolding of `conjG`. -/
theorem conjG_def {n : ℕ}
    (A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    conjG A P f t y = y + dispG A P f t t y := rfl

end CanonicalLinearization

end Papers.arxiv_2201_12945
