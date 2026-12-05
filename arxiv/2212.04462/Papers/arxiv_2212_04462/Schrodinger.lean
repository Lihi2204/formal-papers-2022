module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Razin A. Shaikh, Quanlong Wang, Richie
   Yeung, "How to Sum and Exponentiate Hamiltonians in ZXW Calculus", arXiv:2212.04462,
   https://arxiv.org/abs/2212.04462, DOI: https://doi.org/10.4204/EPTCS.394.14. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2212_04462.Realisation

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Ring

/-!
# Schrödinger Equation and Linearity in ZXW Calculus (Section 5)

This module formalizes Appendix A.1 Lemma — entrywise
differentiation of Wang's normal form diagram — and Section 5,
Proposition 5.1, proving that any complex linear combination
`α |Ψ(t)⟩ + β |Φ(t)⟩` of two solutions to the Schrödinger equation
`i ∂/∂t |Ψ(t)⟩ = H |Ψ(t)⟩` is again a solution, both algebraically and diagrammatically via
`ctrlStateSum` and Proposition 4.3.

## Main definitions

- `ZXWDiag.SatisfiesSchrodinger`: time-dependent state `ψ : ℝ → QMatrix m 0` with derivative `ψ'`
  satisfying `i ∂/∂t ψ(t) = H ψ(t)` for all `t : ℝ`.

## Main results

- `ZXWDiag.hasDerivAt_interp_normalFormDiag`: Appendix A.1 Lemma.
- `ZXWDiag.schrodinger_linear_comb`: Section 5, Proposition.
- `ZXWDiag.schrodinger_linear_comb_diag`: diagrammatic ZXW form of Proposition using
  `ctrlStateSum` and `normalFormDiag`.
- `ZXWDiag.satisfiesSchrodinger_pauliZ_witness`: joint non-vacuity witness on `H = Z` with two
  linearly independent solutions `e^{-it}|0⟩` and `e^{it}|1⟩`.
-/

public section

namespace Papers.arxiv_2212_04462

open Matrix

namespace ZXWDiag

/-- Appendix A.1 Lemma: differentiating the Wang normal form
diagram `normalFormDiag (a t)` entrywise with respect to `t` yields the normal form diagram
`normalFormDiag (a' t)` of the differentiated amplitudes. -/
theorem hasDerivAt_interp_normalFormDiag {m : ℕ}
    (a a' : ℝ → (Fin m → Bool) → ℂ) (t : ℝ)
    (hderiv : ∀ y : Fin m → Bool, HasDerivAt (fun s ↦ a s y) (a' t y) t)
    (y : Fin m → Bool) (x : Fin 0 → Bool) :
    HasDerivAt (fun s ↦ (normalFormDiag (a s)).interp y x)
      ((normalFormDiag (a' t)).interp y x) t := by
  have hfun : (fun s ↦ (normalFormDiag (a s)).interp y x) = fun s ↦ a s y := by
    funext s
    rw [interp_normalFormDiag, stateVec_apply]
  rw [hfun, interp_normalFormDiag, stateVec_apply]
  exact hderiv y

/-- Section 5, Eq. (`\ref{Schrodinger}`): A time-dependent `m`-qubit state `ψ : ℝ → QMatrix m 0`
with time derivative `ψ'` satisfies the Schrödinger equation for Hamiltonian `H : QMatrix m m`
if `∂/∂t ψ(t) = ψ'(t)` entrywise and `i ψ'(t) = H ψ(t)` for all `t : ℝ`. -/
def SatisfiesSchrodinger {m : ℕ} (H : QMatrix m m) (ψ ψ' : ℝ → QMatrix m 0) : Prop :=
  (∀ t y x, HasDerivAt (fun s ↦ ψ s y x) (ψ' t y x) t) ∧
  (∀ t, Complex.I • ψ' t = H * ψ t)

/-- Section 5, Proposition: Linearity of solutions to the
Schrödinger equation. If `Ψ(t)` and `Φ(t)` satisfy `i ∂/∂t |Ψ(t)⟩ = H |Ψ(t)⟩` and `α, β ∈ ℂ`,
then `α Ψ(t) + β Φ(t)` also satisfies the Schrödinger equation. -/
theorem schrodinger_linear_comb {m : ℕ} (H : QMatrix m m)
    {ψ ψ' φ φ' : ℝ → QMatrix m 0}
    (hψ : SatisfiesSchrodinger H ψ ψ') (hφ : SatisfiesSchrodinger H φ φ') (α β : ℂ) :
    SatisfiesSchrodinger H
      (fun t ↦ α • ψ t + β • φ t) (fun t ↦ α • ψ' t + β • φ' t) := by
  constructor
  · intro t y x
    have hd1 : HasDerivAt (fun s ↦ α * ψ s y x) (α * ψ' t y x) t :=
      (hψ.1 t y x).const_mul α
    have hd2 : HasDerivAt (fun s ↦ β * φ s y x) (β * φ' t y x) t :=
      (hφ.1 t y x).const_mul β
    convert hd1.add hd2 using 1
    · ext s; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Pi.add_apply]
    · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  · intro t
    calc
      Complex.I • (α • ψ' t + β • φ' t)
        = α • (Complex.I • ψ' t) + β • (Complex.I • φ' t) := by
            ext y x
            simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
            ring
      _ = α • (H * ψ t) + β • (H * φ t) := by rw [hψ.2 t, hφ.2 t]
      _ = H * (α • ψ t + β • φ t) := by
            rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]

/-- Section 5, Proposition (, diagrammatic ZXW form):
Given normal-form solutions `normalFormDiag (a t)` and `normalFormDiag (b t)` to the Schrödinger
equation for a Hamiltonian diagram `hDiag : ZXWDiag m m`, their ZXW controlled sum diagram
`(ctrlStateSum ![α, β] ![ctrlNormalFormDiag (a t), ctrlNormalFormDiag (b t)]).comp ket1`
satisfies the Schrödinger equation with derivative diagram
`normalFormDiag (fun y ↦ α * a' t y + β * b' t y)`. -/
theorem schrodinger_linear_comb_diag {m : ℕ} (hDiag : ZXWDiag m m)
    (a a' b b' : ℝ → (Fin m → Bool) → ℂ)
    (ha : SatisfiesSchrodinger hDiag.interp
      (fun t ↦ (normalFormDiag (a t)).interp) (fun t ↦ (normalFormDiag (a' t)).interp))
    (hb : SatisfiesSchrodinger hDiag.interp
      (fun t ↦ (normalFormDiag (b t)).interp) (fun t ↦ (normalFormDiag (b' t)).interp))
    (α β : ℂ) :
    SatisfiesSchrodinger hDiag.interp
      (fun t ↦
        ((ctrlStateSum ![α, β]
          ![ctrlNormalFormDiag (a t), ctrlNormalFormDiag (b t)]).comp ket1).interp)
      (fun t ↦ (normalFormDiag (fun y ↦ α * a' t y + β * b' t y)).interp) := by
  have hlin := schrodinger_linear_comb hDiag.interp ha hb α β
  have hst : ∀ t,
      ((ctrlStateSum ![α, β]
        ![ctrlNormalFormDiag (a t), ctrlNormalFormDiag (b t)]).comp ket1).interp =
      α • (normalFormDiag (a t)).interp + β • (normalFormDiag (b t)).interp := fun t ↦ by
    rw [interp_normalFormDiag_two_sum, interp_normalFormDiag, interp_normalFormDiag,
      interp_normalFormDiag]
    ext y x
    simp only [stateVec_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hdrv : ∀ t,
      (normalFormDiag (fun y ↦ α * a' t y + β * b' t y)).interp =
      α • (normalFormDiag (a' t)).interp + β • (normalFormDiag (b' t)).interp := fun t ↦ by
    rw [interp_normalFormDiag, interp_normalFormDiag, interp_normalFormDiag]
    ext y x
    simp only [stateVec_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hst_fun :
      (fun t ↦
        ((ctrlStateSum ![α, β]
          ![ctrlNormalFormDiag (a t), ctrlNormalFormDiag (b t)]).comp ket1).interp) =
      fun t ↦ α • (normalFormDiag (a t)).interp + β • (normalFormDiag (b t)).interp :=
    funext hst
  have hdrv_fun :
      (fun t ↦ (normalFormDiag (fun y ↦ α * a' t y + β * b' t y)).interp) =
      fun t ↦ α • (normalFormDiag (a' t)).interp + β • (normalFormDiag (b' t)).interp :=
    funext hdrv
  rw [hst_fun, hdrv_fun]
  exact hlin

/-- Joint non-vacuity witness for Section 5: on `H = Z` (`pauliZDiag`), the two orthogonal
non-zero time-dependent states `e^{-it} |0⟩` and `e^{it} |1⟩` both satisfy the Schrödinger
equation. -/
theorem satisfiesSchrodinger_pauliZ_witness :
    let a : ℝ → (Fin 1 → Bool) → ℂ := fun t y ↦
      if y 0 then 0 else Complex.exp (-(Complex.I * t))
    let a' : ℝ → (Fin 1 → Bool) → ℂ := fun t y ↦
      if y 0 then 0 else -Complex.I * Complex.exp (-(Complex.I * t))
    let b : ℝ → (Fin 1 → Bool) → ℂ := fun t y ↦
      if y 0 then Complex.exp (Complex.I * t) else 0
    let b' : ℝ → (Fin 1 → Bool) → ℂ := fun t y ↦
      if y 0 then Complex.I * Complex.exp (Complex.I * t) else 0
    SatisfiesSchrodinger pauliZDiag.interp
      (fun t ↦ (normalFormDiag (a t)).interp) (fun t ↦ (normalFormDiag (a' t)).interp) ∧
    SatisfiesSchrodinger pauliZDiag.interp
      (fun t ↦ (normalFormDiag (b t)).interp) (fun t ↦ (normalFormDiag (b' t)).interp) := by
  intro a a' b b'
  have hd_neg : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ Complex.exp (-(Complex.I * (s : ℂ))))
        (-Complex.I * Complex.exp (-(Complex.I * (t : ℂ)))) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    have h2 : HasDerivAt (fun s : ℝ ↦ -(Complex.I * (s : ℂ))) (-Complex.I) t := by
      convert (h1.const_mul Complex.I).neg using 1
      ring
    simpa only [mul_comm] using h2.cexp
  have hd_pos : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)))
        (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    have h2 : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I t := by
      simpa only [mul_one] using h1.const_mul Complex.I
    simpa only [mul_comm] using h2.cexp
  constructor
  · constructor
    · intro t y x
      apply hasDerivAt_interp_normalFormDiag a a' t
      intro y'
      cases hy' : y' 0
      · simp only [a, a', hy', Bool.false_eq_true, ↓reduceIte]
        exact hd_neg t
      · simp only [a, a', hy', ↓reduceIte]
        exact hasDerivAt_const t (0 : ℂ)
    · intro t
      ext y x
      dsimp only
      rw [Matrix.smul_apply, smul_eq_mul, interp_normalFormDiag, stateVec_apply,
        Matrix.mul_apply, sum_fin1_bool, interp_pauliZDiag, interp_pauliZDiag,
        interp_normalFormDiag, stateVec_apply, stateVec_apply]
      cases hy : y 0
      · simp only [a, a', hy, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero, one_mul]
        calc Complex.I * (-Complex.I * Complex.exp (-(Complex.I * ↑t)))
            = -(Complex.I ^ 2) * Complex.exp (-(Complex.I * ↑t)) := by ring
          _ = Complex.exp (-(Complex.I * ↑t)) := by rw [Complex.I_sq]; ring
      · simp only [a, a', hy, ↓reduceIte, Bool.true_eq_false, mul_zero, zero_mul, add_zero]
  · constructor
    · intro t y x
      apply hasDerivAt_interp_normalFormDiag b b' t
      intro y'
      cases hy' : y' 0
      · simp only [b, b', hy', Bool.false_eq_true, ↓reduceIte]
        exact hasDerivAt_const t (0 : ℂ)
      · simp only [b, b', hy', ↓reduceIte]
        exact hd_pos t
    · intro t
      ext y x
      dsimp only
      rw [Matrix.smul_apply, smul_eq_mul, interp_normalFormDiag, stateVec_apply,
        Matrix.mul_apply, sum_fin1_bool, interp_pauliZDiag, interp_pauliZDiag,
        interp_normalFormDiag, stateVec_apply, stateVec_apply]
      cases hy : y 0
      · simp only [b, b', hy, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_mul, add_zero]
      · simp only [b, b', hy, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, zero_mul,
          zero_add]
        calc Complex.I * (Complex.I * Complex.exp (Complex.I * ↑t))
            = Complex.I ^ 2 * Complex.exp (Complex.I * ↑t) := by ring
          _ = -1 * Complex.exp (Complex.I * ↑t) := by rw [Complex.I_sq]

end ZXWDiag

end Papers.arxiv_2212_04462
