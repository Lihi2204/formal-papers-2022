module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Emmanuil H. Georgoulis, Michail Loulakis, and Asterios Tsiourvas, "Discrete Gradient Flow
Approximations of High Dimensional Evolution Partial Differential Equations via Deep Neural
Networks", arXiv:2206.00290 (v1), https://arxiv.org/abs/2206.00290. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import Papers.arxiv_2206_00290.ResNet

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Monte Carlo Discretized Nitsche Functional, Coercivity, and Penalty Selection

This module formalizes the Monte Carlo discretized Nitsche energy functional `\tilde{N}(w; v)`,
its indefinite Dirichlet flux bound (`\label{inlieuof}`), its discrete coercivity theorems
(`\label{pen}`, `\label{coer_discrete}`), the practical uniform penalty selection `γ^k`, and the
Time Deep Nitsche step coercivity (`\label{eq:L2_grad_concrete_discrete}`) from Sections 3.2 and 4
of *Discrete Gradient Flow Approximations of High Dimensional Evolution Partial Differential
Equations via Deep Neural Networks* (`arXiv:2206.00290v1`).

## Main declarations

- `Papers.«arxiv-2206.00290».neumannQuadratureTerm`,
  `Papers.«arxiv-2206.00290».discreteNitscheEnergy`,
  `Papers.«arxiv-2206.00290».discretePenaltyThreshold`,
  `Papers.«arxiv-2206.00290».discreteNitscheEnergyTwoArg`: Monte Carlo Nitsche functional on
  `EuclideanSpace ℝ (Fin d)` using genuine Euclidean Fréchet gradients `∇ w = gradient w`.
- `Papers.«arxiv-2206.00290».abs_dirichlet_flux_sum_le`,
  `Papers.«arxiv-2206.00290».discretePenaltyThreshold_nonneg`,
  `Papers.«arxiv-2206.00290».discreteNitscheEnergy_coercive_sharp`,
  `Papers.«arxiv-2206.00290».discreteNitscheEnergy_coercive`,
  `Papers.«arxiv-2206.00290».discreteNitscheEnergyTwoArg_diag_coercive`: indefinite boundary flux
  bound and sharpened (`3 / 8`) and standard (`1 / 4`) discrete coercivity theorems.
- `Papers.«arxiv-2206.00290».practicalMaxPenalty`,
  `Papers.«arxiv-2206.00290».discretePenaltyThreshold_le_practicalMaxPenalty`,
  `Papers.«arxiv-2206.00290».timeDeepNitscheLoss`,
  `Papers.«arxiv-2206.00290».timeDeepNitscheLoss_coercive`,
  `Papers.«arxiv-2206.00290».timeDeepNitscheLoss_coercive_dgmResNet`: uniform penalty dominance,
  Time Deep Nitsche step coercivity, and `tanh`-activated `DgmResNet` specialization.
- `Papers.«arxiv-2206.00290».unitSquareClosed`, `Papers.«arxiv-2206.00290».unitSquareOpen`,
  `Papers.«arxiv-2206.00290».exists_nondegenerate_coercive_discreteNitsche`,
  `Papers.«arxiv-2206.00290».exists_nondegenerate_coercive_timeDeepNitsche_dgmResNet`: joint
  intended-domain non-vacuity witnesses on `[0, 1]²`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_00290

open Matrix TauCeti.PDE
open scoped InnerProductSpace Real Gradient

/-! ### Monte Carlo Discretized Nitsche Functional and Coercivity -/

section DiscreteNitsche

variable {d : ℕ}

/-- Safely guarded Monte Carlo Neumann boundary term: equals `0` when `nN = 0`, and
`(measN / nN) * ∑_n gN (xN n) * w (xN n)` otherwise. -/
def neumannQuadratureTerm {nN : ℕ} (measN : ℝ) (xN : Fin nN → EuclideanSpace ℝ (Fin d))
    (gN w : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  if nN = 0 then 0 else (measN / (nN : ℝ)) * (∑ n : Fin nN, gN (xN n) * w (xN n))

lemma neumannQuadratureTerm_def {nN : ℕ} (measN : ℝ) (xN : Fin nN → EuclideanSpace ℝ (Fin d))
    (gN w : EuclideanSpace ℝ (Fin d) → ℝ) :
    neumannQuadratureTerm measN xN gN w =
      if nN = 0 then 0 else (measN / (nN : ℝ)) * (∑ n : Fin nN, gN (xN n) * w (xN n)) := by rfl

@[simp]
lemma neumannQuadratureTerm_zero (measN : ℝ) (xN : Fin 0 → EuclideanSpace ℝ (Fin d))
    (gN w : EuclideanSpace ℝ (Fin d) → ℝ) :
    neumannQuadratureTerm measN xN gN w = 0 := by rfl

/-- Monte Carlo discretized Nitsche functional on `EuclideanSpace ℝ (Fin d)` evaluated using
genuine `∇ w = gradient w`, clouds `{x_n^I}`, `{x_n^D}`, `{x_n^N}`, measures `measΩ, measD, measN`,
and Dirichlet penalty vector `γ : Fin nD → ℝ`. -/
def discreteNitscheEnergy {nI nD nN : ℕ} (measΩ measD measN : ℝ)
    (xI : Fin nI → EuclideanSpace ℝ (Fin d)) (xD : Fin nD → EuclideanSpace ℝ (Fin d))
    (xN : Fin nN → EuclideanSpace ℝ (Fin d))
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gD gN : EuclideanSpace ℝ (Fin d) → ℝ) (γ : Fin nD → ℝ)
    (w : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (measΩ / (nI : ℝ)) * (∑ m : Fin nI, ((1 / 2 : ℝ) *
      ((∇ w (xI m)).ofLp ⬝ᵥ (A (xI m) *ᵥ (∇ w (xI m)).ofLp)) - F (xI m) * w (xI m))) -
    (measD / (nD : ℝ)) * (∑ n : Fin nD,
      ((nVec (xD n)).ofLp ⬝ᵥ (A (xD n) *ᵥ (∇ w (xD n)).ofLp)) * (w (xD n) - gD (xD n))) +
    (measD / (nD : ℝ)) * (∑ n : Fin nD, (γ n / 2) * (w (xD n) - gD (xD n)) ^ 2) -
    neumannQuadratureTerm measN xN gN w

lemma discreteNitscheEnergy_def {nI nD nN : ℕ} (measΩ measD measN : ℝ)
    (xI : Fin nI → EuclideanSpace ℝ (Fin d)) (xD : Fin nD → EuclideanSpace ℝ (Fin d))
    (xN : Fin nN → EuclideanSpace ℝ (Fin d))
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gD gN : EuclideanSpace ℝ (Fin d) → ℝ) (γ : Fin nD → ℝ)
    (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    discreteNitscheEnergy measΩ measD measN xI xD xN A F nVec gD gN γ w =
      (measΩ / (nI : ℝ)) * (∑ m : Fin nI, ((1 / 2 : ℝ) *
          ((∇ w (xI m)).ofLp ⬝ᵥ (A (xI m) *ᵥ (∇ w (xI m)).ofLp)) - F (xI m) * w (xI m))) -
        (measD / (nD : ℝ)) * (∑ n : Fin nD,
          ((nVec (xD n)).ofLp ⬝ᵥ (A (xD n) *ᵥ (∇ w (xD n)).ofLp)) * (w (xD n) - gD (xD n))) +
        (measD / (nD : ℝ)) * (∑ n : Fin nD, (γ n / 2) * (w (xD n) - gD (xD n)) ^ 2) -
        neumannQuadratureTerm measN xN gN w := by rfl

/-- Implicit gradient-ratio penalty threshold `τ(x_n^D; v)`:
`τ(x_n^D; v) = 8 · (|Γ_D| N_I λ_d² / (|Ω| N_D λ₁)) · (‖∇v(x_n^D)‖² / ‖∇v(x^I_{y(n)})‖²)`. -/
def discretePenaltyThreshold {nI nD : ℕ} (measΩ measD lam1 lamd : ℝ)
    (xI : Fin nI → EuclideanSpace ℝ (Fin d)) (xD : Fin nD → EuclideanSpace ℝ (Fin d))
    (y : Fin nD → Fin nI) (v : EuclideanSpace ℝ (Fin d) → ℝ) (n : Fin nD) : ℝ :=
  8 * (measD * (nI : ℝ) * lamd ^ 2 / (measΩ * (nD : ℝ) * lam1)) *
    (‖∇ v (xD n)‖ ^ 2 / ‖∇ v (xI (y n))‖ ^ 2)

lemma discretePenaltyThreshold_def {nI nD : ℕ} (measΩ measD lam1 lamd : ℝ)
    (xI : Fin nI → EuclideanSpace ℝ (Fin d)) (xD : Fin nD → EuclideanSpace ℝ (Fin d))
    (y : Fin nD → Fin nI) (v : EuclideanSpace ℝ (Fin d) → ℝ) (n : Fin nD) :
    discretePenaltyThreshold measΩ measD lam1 lamd xI xD y v n =
      8 * (measD * (nI : ℝ) * lamd ^ 2 / (measΩ * (nD : ℝ) * lam1)) *
        (‖∇ v (xD n)‖ ^ 2 / ‖∇ v (xI (y n))‖ ^ 2) := by rfl

/-- Two-argument Monte Carlo Nitsche functional `\tilde{N}(w; v)` with penalty `γFn v`. -/
def discreteNitscheEnergyTwoArg {nI nD nN : ℕ} (measΩ measD measN : ℝ)
    (xI : Fin nI → EuclideanSpace ℝ (Fin d)) (xD : Fin nD → EuclideanSpace ℝ (Fin d))
    (xN : Fin nN → EuclideanSpace ℝ (Fin d))
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gD gN : EuclideanSpace ℝ (Fin d) → ℝ)
    (γFn : (EuclideanSpace ℝ (Fin d) → ℝ) → Fin nD → ℝ)
    (w v : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  discreteNitscheEnergy measΩ measD measN xI xD xN A F nVec gD gN (γFn v) w

lemma discreteNitscheEnergyTwoArg_def {nI nD nN : ℕ} (measΩ measD measN : ℝ)
    (xI : Fin nI → EuclideanSpace ℝ (Fin d)) (xD : Fin nD → EuclideanSpace ℝ (Fin d))
    (xN : Fin nN → EuclideanSpace ℝ (Fin d))
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gD gN : EuclideanSpace ℝ (Fin d) → ℝ)
    (γFn : (EuclideanSpace ℝ (Fin d) → ℝ) → Fin nD → ℝ)
    (w v : EuclideanSpace ℝ (Fin d) → ℝ) :
    discreteNitscheEnergyTwoArg measΩ measD measN xI xD xN A F nVec gD gN γFn w v =
      discreteNitscheEnergy measΩ measD measN xI xD xN A F nVec gD gN (γFn v) w := by rfl

private lemma young_flux_bound (lamd τ a b : ℝ) (hτ : 0 < τ) :
    (lamd * a) * b ≤ (lamd ^ 2 / τ) * a ^ 2 + (τ / 4) * b ^ 2 := by
  have hsq : 0 ≤ (2 * lamd * a - τ * b) ^ 2 / (4 * τ) := div_nonneg (sq_nonneg _) (by positivity)
  have hid : (lamd ^ 2 / τ) * a ^ 2 + (τ / 4) * b ^ 2 - (lamd * a) * b =
      (2 * lamd * a - τ * b) ^ 2 / (4 * τ) := by field_simp [hτ.ne']; ring
  linarith

private lemma abs_flux_point_le {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {lam1 lamd : ℝ}
    (hA : UniformlyEllipticOn Ω A lam1 lamd) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω)
    {nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hn : ‖nVec x‖ ≤ 1)
    (gD w : EuclideanSpace ℝ (Fin d) → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    |((nVec x).ofLp ⬝ᵥ (A x *ᵥ (∇ w x).ofLp)) * (w x - gD x)| ≤
      (lamd ^ 2 / τ) * ‖∇ w x‖ ^ 2 + (τ / 4) * (w x - gD x) ^ 2 := by
  have hlamd_pos : 0 < lamd := lt_of_lt_of_le hA.pos hA.le
  rw [abs_mul]
  have h1 := hA.upper_bound hx (nVec x) (∇ w x)
  have h2 : lamd * ‖nVec x‖ * ‖∇ w x‖ ≤ lamd * 1 * ‖∇ w x‖ := by gcongr
  have h3 : |(nVec x).ofLp ⬝ᵥ (A x *ᵥ (∇ w x).ofLp)| * |w x - gD x| ≤
      (lamd * ‖∇ w x‖) * |w x - gD x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have hy := young_flux_bound lamd τ ‖∇ w x‖ |w x - gD x| hτ
  rw [sq_abs] at hy
  exact h3.trans hy

/-- Indefinite boundary-term bound (`\label{inlieuof}`) for the Monte Carlo Nitsche flux sum. -/
theorem abs_dirichlet_flux_sum_le {Ω : Set (EuclideanSpace ℝ (Fin d))} {nI nD : ℕ}
    (hnI : 0 < nI) (hnD : 0 < nD) {measΩ measD : ℝ} (hmeasΩ : 0 < measΩ) (hmeasD : 0 ≤ measD)
    {xD : Fin nD → EuclideanSpace ℝ (Fin d)} (hxD : ∀ n, xD n ∈ Ω)
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {lam1 lamd : ℝ}
    (hA : UniformlyEllipticOn Ω A lam1 lamd)
    {nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hn : ∀ n, ‖nVec (xD n)‖ ≤ 1)
    (gD w : EuclideanSpace ℝ (Fin d) → ℝ) {τ : Fin nD → ℝ} (hτ : ∀ n, 0 < τ n) :
    |(measD / (nD : ℝ)) *
        (∑ n : Fin nD, ((nVec (xD n)).ofLp ⬝ᵥ (A (xD n) *ᵥ (∇ w (xD n)).ofLp)) *
          (w (xD n) - gD (xD n)))| ≤
      (measΩ / (nI : ℝ)) *
          (∑ n : Fin nD,
            (measD * (nI : ℝ) * lamd ^ 2 / (measΩ * (nD : ℝ) * τ n)) * ‖∇ w (xD n)‖ ^ 2) +
        (measD / (nD : ℝ)) * (∑ n : Fin nD, (τ n / 4) * (w (xD n) - gD (xD n)) ^ 2) := by
  have hnI_pos : (0 : ℝ) < nI := Nat.cast_pos.mpr hnI
  have hnD_pos : (0 : ℝ) < nD := Nat.cast_pos.mpr hnD
  have hfac_nonneg : 0 ≤ measD / (nD : ℝ) := div_nonneg hmeasD hnD_pos.le
  rw [abs_mul, abs_of_nonneg hfac_nonneg]
  have hsum_abs :
      |∑ n : Fin nD, ((nVec (xD n)).ofLp ⬝ᵥ (A (xD n) *ᵥ (∇ w (xD n)).ofLp)) *
          (w (xD n) - gD (xD n))| ≤
        ∑ n : Fin nD,
          ((lamd ^ 2 / τ n) * ‖∇ w (xD n)‖ ^ 2 + (τ n / 4) * (w (xD n) - gD (xD n)) ^ 2) :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun n _ ↦ abs_flux_point_le hA (hxD n) (hn n) gD w (hτ n))
  refine (mul_le_mul_of_nonneg_left hsum_abs hfac_nonneg).trans_eq ?_
  rw [Finset.sum_add_distrib, mul_add]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hτ_ne : τ n ≠ 0 := (hτ n).ne'
  field_simp [hmeasΩ.ne', hnI_pos.ne', hnD_pos.ne', hτ_ne]

/-- Nonnegativity of `discretePenaltyThreshold` under strictly positive denominators. -/
theorem discretePenaltyThreshold_nonneg {nI nD : ℕ} (hnI : 0 < nI) (hnD : 0 < nD)
    {measΩ measD lam1 lamd : ℝ} (hmeasΩ : 0 < measΩ) (hmeasD : 0 ≤ measD) (hlam1 : 0 < lam1)
    (xI : Fin nI → EuclideanSpace ℝ (Fin d)) (xD : Fin nD → EuclideanSpace ℝ (Fin d))
    (y : Fin nD → Fin nI) (v : EuclideanSpace ℝ (Fin d) → ℝ) (n : Fin nD)
    (hyGrad : ∇ v (xI (y n)) ≠ 0) :
    0 ≤ discretePenaltyThreshold measΩ measD lam1 lamd xI xD y v n := by
  rw [discretePenaltyThreshold_def]
  have hnI_nonneg : (0 : ℝ) ≤ nI := (Nat.cast_pos.mpr hnI).le
  have hnD_pos : (0 : ℝ) < nD := Nat.cast_pos.mpr hnD
  have hden2 : 0 < ‖∇ v (xI (y n))‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hyGrad)
  positivity

/-- Sharpened discrete coercivity lower bound (`3 / 8` interior gradient coefficient) for
`\tilde{N}(w; w)` under `γ_n ≥ τ(x_n^D; w)`. -/
theorem discreteNitscheEnergy_coercive_sharp {Ω : Set (EuclideanSpace ℝ (Fin d))} {nI nD nN : ℕ}
    (hnI : 0 < nI) (hnD : 0 < nD) {measΩ measD : ℝ} (measN : ℝ) (hmeasΩ : 0 < measΩ)
    (hmeasD : 0 ≤ measD) {xI : Fin nI → EuclideanSpace ℝ (Fin d)}
    {xD : Fin nD → EuclideanSpace ℝ (Fin d)} (xN : Fin nN → EuclideanSpace ℝ (Fin d))
    (hxI : ∀ m, xI m ∈ Ω) (hxD : ∀ n, xD n ∈ Ω)
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {lam1 lamd : ℝ}
    (hA : UniformlyEllipticOn Ω A lam1 lamd) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    {nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hn : ∀ n, ‖nVec (xD n)‖ ≤ 1)
    (gD gN w : EuclideanSpace ℝ (Fin d) → ℝ) {y : Fin nD → Fin nI} (hyInj : Function.Injective y)
    (hyGrad : ∀ n, ∇ w (xI (y n)) ≠ 0) {γ : Fin nD → ℝ}
    (hγ : ∀ n, discretePenaltyThreshold measΩ measD lam1 lamd xI xD y w n ≤ γ n) :
    discreteNitscheEnergy measΩ measD measN xI xD xN A F nVec gD gN γ w ≥
      (measΩ / (nI : ℝ)) * (∑ m : Fin nI, ((3 / 8 : ℝ) *
          ((∇ w (xI m)).ofLp ⬝ᵥ (A (xI m) *ᵥ (∇ w (xI m)).ofLp)) - F (xI m) * w (xI m))) +
        (measD / (nD : ℝ)) * (∑ n : Fin nD, (γ n / 4) * (w (xD n) - gD (xD n)) ^ 2) -
        neumannQuadratureTerm measN xN gN w := by
  have hnI_pos : (0 : ℝ) < nI := Nat.cast_pos.mpr hnI
  have hnD_pos : (0 : ℝ) < nD := Nat.cast_pos.mpr hnD
  have hlam1 : 0 < lam1 := hA.pos
  have hlamd : 0 < lamd := lt_of_lt_of_le hlam1 hA.le
  have hTermBound : ∀ n : Fin nD,
      (measD / (nD : ℝ)) *
        (((nVec (xD n)).ofLp ⬝ᵥ (A (xD n) *ᵥ (∇ w (xD n)).ofLp)) * (w (xD n) - gD (xD n))) ≤
      (measΩ / (nI : ℝ)) * ((1 / 8 : ℝ) * (lam1 * ‖∇ w (xI (y n))‖ ^ 2)) +
        (measD / (nD : ℝ)) * ((γ n / 4) * (w (xD n) - gD (xD n)) ^ 2) := by
    intro n
    have hγn_nonneg : 0 ≤ γ n :=
      (discretePenaltyThreshold_nonneg hnI hnD hmeasΩ hmeasD hlam1 xI xD y w n
        (hyGrad n)).trans (hγ n)
    by_cases hzero : measD = 0 ∨ ∇ w (xD n) = 0
    · rcases hzero with rfl | hgw0
      · simp only [zero_div, zero_mul, add_zero]; positivity
      · have hzero_dot : (nVec (xD n)).ofLp ⬝ᵥ (A (xD n) *ᵥ (∇ w (xD n)).ofLp) = 0 := by
          rw [hgw0]; simp
        rw [hzero_dot, zero_mul, mul_zero]; positivity
    · push Not at hzero
      rcases hzero with ⟨hmeasD_ne, hgw_ne⟩
      have hmeasD_pos : 0 < measD := lt_of_le_of_ne hmeasD (Ne.symm hmeasD_ne)
      have hgw_pos : 0 < ‖∇ w (xD n)‖ := norm_pos_iff.mpr hgw_ne
      have hy_pos : 0 < ‖∇ w (xI (y n))‖ := norm_pos_iff.mpr (hyGrad n)
      set τn := discretePenaltyThreshold measΩ measD lam1 lamd xI xD y w n
      have hτn_pos : 0 < τn := by
        change 0 < discretePenaltyThreshold measΩ measD lam1 lamd xI xD y w n
        rw [discretePenaltyThreshold_def]; positivity
      have hflux_le := (le_abs_self _).trans (abs_flux_point_le hA (hxD n) (hn n) gD w hτn_pos)
      have hmul := mul_le_mul_of_nonneg_left hflux_le (div_nonneg hmeasD_pos.le hnD_pos.le)
      have hcancel : (measD / (nD : ℝ)) * ((lamd ^ 2 / τn) * ‖∇ w (xD n)‖ ^ 2) =
          (measΩ / (nI : ℝ)) * ((1 / 8 : ℝ) * (lam1 * ‖∇ w (xI (y n))‖ ^ 2)) := by
        rw [show τn = 8 * (measD * (nI : ℝ) * lamd ^ 2 / (measΩ * (nD : ℝ) * lam1)) *
            (‖∇ w (xD n)‖ ^ 2 / ‖∇ w (xI (y n))‖ ^ 2) from rfl]
        field_simp [hmeasΩ.ne', hmeasD_pos.ne', hnI_pos.ne', hnD_pos.ne', hlam1.ne', hlamd.ne',
          hgw_pos.ne', hy_pos.ne']
      have hpen_mono : (measD / (nD : ℝ)) * ((τn / 4) * (w (xD n) - gD (xD n)) ^ 2) ≤
          (measD / (nD : ℝ)) * ((γ n / 4) * (w (xD n) - gD (xD n)) ^ 2) := by
        have hγn := hγ n
        have hcoeff : 0 ≤ measD / (nD : ℝ) := div_nonneg hmeasD_pos.le hnD_pos.le
        have hsqn : 0 ≤ (w (xD n) - gD (xD n)) ^ 2 := sq_nonneg _
        gcongr
      rw [mul_add, hcancel] at hmul
      linarith
  have hSumFlux :
      (measD / (nD : ℝ)) *
        (∑ n : Fin nD, ((nVec (xD n)).ofLp ⬝ᵥ (A (xD n) *ᵥ (∇ w (xD n)).ofLp)) *
          (w (xD n) - gD (xD n))) ≤
      (measΩ / (nI : ℝ)) *
        (∑ m : Fin nI, (1 / 8 : ℝ) * ((∇ w (xI m)).ofLp ⬝ᵥ (A (xI m) *ᵥ (∇ w (xI m)).ofLp))) +
      (measD / (nD : ℝ)) * (∑ n : Fin nD, (γ n / 4) * (w (xD n) - gD (xD n)) ^ 2) := by
    have h1 : (measD / (nD : ℝ)) *
        (∑ n : Fin nD, ((nVec (xD n)).ofLp ⬝ᵥ (A (xD n) *ᵥ (∇ w (xD n)).ofLp)) *
          (w (xD n) - gD (xD n))) ≤
        (measΩ / (nI : ℝ)) * (∑ n : Fin nD, (1 / 8 : ℝ) * (lam1 * ‖∇ w (xI (y n))‖ ^ 2)) +
        (measD / (nD : ℝ)) * (∑ n : Fin nD, (γ n / 4) * (w (xD n) - gD (xD n)) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun n _ ↦ hTermBound n
    have hInjSum :
        ∑ n : Fin nD, (1 / 8 : ℝ) * (lam1 * ‖∇ w (xI (y n))‖ ^ 2) ≤
          ∑ m : Fin nI, (1 / 8 : ℝ) *
            ((∇ w (xI m)).ofLp ⬝ᵥ (A (xI m) *ᵥ (∇ w (xI m)).ofLp)) := by
      have hlower_y :
          ∑ n : Fin nD, (1 / 8 : ℝ) * (lam1 * ‖∇ w (xI (y n))‖ ^ 2) ≤
            ∑ n : Fin nD, (1 / 8 : ℝ) *
              ((∇ w (xI (y n))).ofLp ⬝ᵥ (A (xI (y n)) *ᵥ (∇ w (xI (y n))).ofLp)) :=
        Finset.sum_le_sum fun n _ ↦ by
          have hlb := hA.lower_bound (hxI (y n)) (∇ w (xI (y n)))
          rw [Matrix.toQuadraticForm'_apply] at hlb; linarith
      have hsub :
          ∑ n : Fin nD, (1 / 8 : ℝ) *
              ((∇ w (xI (y n))).ofLp ⬝ᵥ (A (xI (y n)) *ᵥ (∇ w (xI (y n))).ofLp)) ≤
            ∑ m : Fin nI, (1 / 8 : ℝ) *
              ((∇ w (xI m)).ofLp ⬝ᵥ (A (xI m) *ᵥ (∇ w (xI m)).ofLp)) := by
        rw [← Finset.sum_image (f := fun m : Fin nI ↦ (1 / 8 : ℝ) *
          ((∇ w (xI m)).ofLp ⬝ᵥ (A (xI m) *ᵥ (∇ w (xI m)).ofLp)))
          (fun a _ b _ hab ↦ hyInj hab)]
        exact Finset.sum_le_univ_sum_of_nonneg fun m ↦ by
          have hq := hA.quadraticForm_nonneg (hxI m) (∇ w (xI m))
          rw [Matrix.toQuadraticForm'_apply] at hq; linarith
      exact hlower_y.trans hsub
    have := mul_le_mul_of_nonneg_left hInjSum (div_nonneg hmeasΩ.le hnI_pos.le)
    linarith
  rw [discreteNitscheEnergy_def]
  have hI_split :
      (measΩ / (nI : ℝ)) * (∑ m : Fin nI, ((1 / 2 : ℝ) *
        ((∇ w (xI m)).ofLp ⬝ᵥ (A (xI m) *ᵥ (∇ w (xI m)).ofLp)) - F (xI m) * w (xI m))) -
      (measΩ / (nI : ℝ)) * (∑ m : Fin nI, (1 / 8 : ℝ) *
        ((∇ w (xI m)).ofLp ⬝ᵥ (A (xI m) *ᵥ (∇ w (xI m)).ofLp))) =
      (measΩ / (nI : ℝ)) * (∑ m : Fin nI, ((3 / 8 : ℝ) *
        ((∇ w (xI m)).ofLp ⬝ᵥ (A (xI m) *ᵥ (∇ w (xI m)).ofLp)) - F (xI m) * w (xI m))) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun m _ ↦ by ring)
  have hD_split :
      (measD / (nD : ℝ)) * (∑ n : Fin nD, (γ n / 2) * (w (xD n) - gD (xD n)) ^ 2) -
      (measD / (nD : ℝ)) * (∑ n : Fin nD, (γ n / 4) * (w (xD n) - gD (xD n)) ^ 2) =
      (measD / (nD : ℝ)) * (∑ n : Fin nD, (γ n / 4) * (w (xD n) - gD (xD n)) ^ 2) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun n _ ↦ by ring)
  linarith

/-- Discrete coercivity theorem (`\label{coer_discrete}`) for `\tilde{N}(w; w)` under
`γ_n ≥ τ(x_n^D; w)`. -/
theorem discreteNitscheEnergy_coercive {Ω : Set (EuclideanSpace ℝ (Fin d))} {nI nD nN : ℕ}
    (hnI : 0 < nI) (hnD : 0 < nD) {measΩ measD : ℝ} (measN : ℝ) (hmeasΩ : 0 < measΩ)
    (hmeasD : 0 ≤ measD) {xI : Fin nI → EuclideanSpace ℝ (Fin d)}
    {xD : Fin nD → EuclideanSpace ℝ (Fin d)} (xN : Fin nN → EuclideanSpace ℝ (Fin d))
    (hxI : ∀ m, xI m ∈ Ω) (hxD : ∀ n, xD n ∈ Ω)
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {lam1 lamd : ℝ}
    (hA : UniformlyEllipticOn Ω A lam1 lamd) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    {nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hn : ∀ n, ‖nVec (xD n)‖ ≤ 1)
    (gD gN w : EuclideanSpace ℝ (Fin d) → ℝ) {y : Fin nD → Fin nI} (hyInj : Function.Injective y)
    (hyGrad : ∀ n, ∇ w (xI (y n)) ≠ 0) {γ : Fin nD → ℝ}
    (hγ : ∀ n, discretePenaltyThreshold measΩ measD lam1 lamd xI xD y w n ≤ γ n) :
    discreteNitscheEnergy measΩ measD measN xI xD xN A F nVec gD gN γ w ≥
      (measΩ / (nI : ℝ)) * (∑ m : Fin nI, ((1 / 4 : ℝ) *
          ((∇ w (xI m)).ofLp ⬝ᵥ (A (xI m) *ᵥ (∇ w (xI m)).ofLp)) - F (xI m) * w (xI m))) +
        (measD / (nD : ℝ)) * (∑ n : Fin nD, (γ n / 4) * (w (xD n) - gD (xD n)) ^ 2) -
        neumannQuadratureTerm measN xN gN w := by
  have hsharp := discreteNitscheEnergy_coercive_sharp hnI hnD measN hmeasΩ hmeasD xN hxI hxD hA F
    hn gD gN w hyInj hyGrad hγ
  have hmono :
      ∑ m : Fin nI, ((1 / 4 : ℝ) *
          ((∇ w (xI m)).ofLp ⬝ᵥ (A (xI m) *ᵥ (∇ w (xI m)).ofLp)) - F (xI m) * w (xI m)) ≤
      ∑ m : Fin nI, ((3 / 8 : ℝ) *
          ((∇ w (xI m)).ofLp ⬝ᵥ (A (xI m) *ᵥ (∇ w (xI m)).ofLp)) - F (xI m) * w (xI m)) := by
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hq := hA.quadraticForm_nonneg (hxI m) (∇ w (xI m))
    rw [Matrix.toQuadraticForm'_apply] at hq; linarith
  have hmul := mul_le_mul_of_nonneg_left hmono (div_nonneg hmeasΩ.le (Nat.cast_nonneg nI))
  linarith

/-- Diagonal coercivity of `discreteNitscheEnergyTwoArg` (`\tilde{N}(w; w)`) when `γFn w`
dominates `discretePenaltyThreshold` at `w`. -/
theorem discreteNitscheEnergyTwoArg_diag_coercive
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {nI nD nN : ℕ}
    (hnI : 0 < nI) (hnD : 0 < nD) {measΩ measD : ℝ} (measN : ℝ) (hmeasΩ : 0 < measΩ)
    (hmeasD : 0 ≤ measD) {xI : Fin nI → EuclideanSpace ℝ (Fin d)}
    {xD : Fin nD → EuclideanSpace ℝ (Fin d)} (xN : Fin nN → EuclideanSpace ℝ (Fin d))
    (hxI : ∀ m, xI m ∈ Ω) (hxD : ∀ n, xD n ∈ Ω)
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {lam1 lamd : ℝ}
    (hA : UniformlyEllipticOn Ω A lam1 lamd) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    {nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hn : ∀ n, ‖nVec (xD n)‖ ≤ 1)
    (gD gN : EuclideanSpace ℝ (Fin d) → ℝ)
    (γFn : (EuclideanSpace ℝ (Fin d) → ℝ) → Fin nD → ℝ) (w : EuclideanSpace ℝ (Fin d) → ℝ)
    {y : Fin nD → Fin nI} (hyInj : Function.Injective y) (hyGrad : ∀ n, ∇ w (xI (y n)) ≠ 0)
    (hγ : ∀ n, discretePenaltyThreshold measΩ measD lam1 lamd xI xD y w n ≤ γFn w n) :
    discreteNitscheEnergyTwoArg measΩ measD measN xI xD xN A F nVec gD gN γFn w w ≥
      (measΩ / (nI : ℝ)) * (∑ m : Fin nI, ((1 / 4 : ℝ) *
          ((∇ w (xI m)).ofLp ⬝ᵥ (A (xI m) *ᵥ (∇ w (xI m)).ofLp)) - F (xI m) * w (xI m))) +
        (measD / (nD : ℝ)) * (∑ n : Fin nD, (γFn w n / 4) * (w (xD n) - gD (xD n)) ^ 2) -
        neumannQuadratureTerm measN xN gN w :=
  discreteNitscheEnergy_coercive hnI hnD measN hmeasΩ hmeasD xN hxI hxD hA F hn gD gN w
    hyInj hyGrad hγ

/-! ### Practical Uniform Penalty, Time Deep Nitsche Step Loss, and DGM ResNet Specialization -/

/-- Practical uniform penalty parameter `γ^k`:
`γ^k = max_{n ∈ Fin nD} 500 · (|Γ_D| N_I λ_d² / (|Ω| N_D λ₁)) ·`
`(‖∇v(x_n^D)‖² / ‖∇v(x^I_{y(n)})‖²)`. -/
def practicalMaxPenalty {nI nD : ℕ} (hnD : 0 < nD) (measΩ measD lam1 lamd : ℝ)
    (xI : Fin nI → EuclideanSpace ℝ (Fin d)) (xD : Fin nD → EuclideanSpace ℝ (Fin d))
    (y : Fin nD → Fin nI) (v : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  Finset.univ.sup' (@Finset.univ_nonempty (Fin nD) _ (Fin.pos_iff_nonempty.mp hnD))
    fun n : Fin nD ↦
      500 * (measD * (nI : ℝ) * lamd ^ 2 / (measΩ * (nD : ℝ) * lam1)) *
        (‖∇ v (xD n)‖ ^ 2 / ‖∇ v (xI (y n))‖ ^ 2)

lemma practicalMaxPenalty_def {nI nD : ℕ} (hnD : 0 < nD) (measΩ measD lam1 lamd : ℝ)
    (xI : Fin nI → EuclideanSpace ℝ (Fin d)) (xD : Fin nD → EuclideanSpace ℝ (Fin d))
    (y : Fin nD → Fin nI) (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    practicalMaxPenalty hnD measΩ measD lam1 lamd xI xD y v =
      Finset.univ.sup' (@Finset.univ_nonempty (Fin nD) _ (Fin.pos_iff_nonempty.mp hnD))
        fun n : Fin nD ↦
          500 * (measD * (nI : ℝ) * lamd ^ 2 / (measΩ * (nD : ℝ) * lam1)) *
            (‖∇ v (xD n)‖ ^ 2 / ‖∇ v (xI (y n))‖ ^ 2) := by rfl

/-- Dominance of `practicalMaxPenalty` over `discretePenaltyThreshold` (since `500 ≥ 8`). -/
theorem discretePenaltyThreshold_le_practicalMaxPenalty {nI nD : ℕ} (hnI : 0 < nI) (hnD : 0 < nD)
    {measΩ measD lam1 lamd : ℝ} (hmeasΩ : 0 < measΩ) (hmeasD : 0 ≤ measD) (hlam1 : 0 < lam1)
    (xI : Fin nI → EuclideanSpace ℝ (Fin d)) (xD : Fin nD → EuclideanSpace ℝ (Fin d))
    (y : Fin nD → Fin nI) (v : EuclideanSpace ℝ (Fin d) → ℝ) (n : Fin nD)
    (hyGrad : ∇ v (xI (y n)) ≠ 0) :
    discretePenaltyThreshold measΩ measD lam1 lamd xI xD y v n ≤
      practicalMaxPenalty hnD measΩ measD lam1 lamd xI xD y v := by
  have hle_sup := Finset.le_sup' (f := fun m : Fin nD ↦
    500 * (measD * (nI : ℝ) * lamd ^ 2 / (measΩ * (nD : ℝ) * lam1)) *
      (‖∇ v (xD m)‖ ^ 2 / ‖∇ v (xI (y m))‖ ^ 2)) (Finset.mem_univ n)
  have h8 : discretePenaltyThreshold measΩ measD lam1 lamd xI xD y v n ≤
      500 * (measD * (nI : ℝ) * lamd ^ 2 / (measΩ * (nD : ℝ) * lam1)) *
        (‖∇ v (xD n)‖ ^ 2 / ‖∇ v (xI (y n))‖ ^ 2) := by
    rw [discretePenaltyThreshold_def]
    have hnI_nonneg : (0 : ℝ) ≤ nI := (Nat.cast_pos.mpr hnI).le
    have hnD_pos : (0 : ℝ) < nD := Nat.cast_pos.mpr hnD
    have hden2 : 0 < ‖∇ v (xI (y n))‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hyGrad)
    have hnonneg : 0 ≤ (measD * (nI : ℝ) * lamd ^ 2 / (measΩ * (nD : ℝ) * lam1)) *
        (‖∇ v (xD n)‖ ^ 2 / ‖∇ v (xI (y n))‖ ^ 2) := by positivity
    nlinarith
  exact h8.trans hle_sup

/-- Time Deep Nitsche step objective (`\label{eq:L2_grad_concrete_discrete}`):
`J_k(w) = (|Ω| / (2 N_I)) ∑_m (w(x_m^I) - u^{k-1}(x_m^I))² + τ_k \tilde{N}(w; γ)`. -/
def timeDeepNitscheLoss {nI nD nN : ℕ} (τk measΩ measD measN : ℝ)
    (xI : Fin nI → EuclideanSpace ℝ (Fin d)) (xD : Fin nD → EuclideanSpace ℝ (Fin d))
    (xN : Fin nN → EuclideanSpace ℝ (Fin d))
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gD gN : EuclideanSpace ℝ (Fin d) → ℝ) (γ : Fin nD → ℝ)
    (uPrev w : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (measΩ / (2 * (nI : ℝ))) * (∑ m : Fin nI, (w (xI m) - uPrev (xI m)) ^ 2) +
    τk * discreteNitscheEnergy measΩ measD measN xI xD xN A F nVec gD gN γ w

lemma timeDeepNitscheLoss_def {nI nD nN : ℕ} (τk measΩ measD measN : ℝ)
    (xI : Fin nI → EuclideanSpace ℝ (Fin d)) (xD : Fin nD → EuclideanSpace ℝ (Fin d))
    (xN : Fin nN → EuclideanSpace ℝ (Fin d))
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gD gN : EuclideanSpace ℝ (Fin d) → ℝ) (γ : Fin nD → ℝ)
    (uPrev w : EuclideanSpace ℝ (Fin d) → ℝ) :
    timeDeepNitscheLoss τk measΩ measD measN xI xD xN A F nVec gD gN γ uPrev w =
      (measΩ / (2 * (nI : ℝ))) * (∑ m : Fin nI, (w (xI m) - uPrev (xI m)) ^ 2) +
        τk * discreteNitscheEnergy measΩ measD measN xI xD xN A F nVec gD gN γ w := by rfl

/-- Coercivity lower bound for the Time Deep Nitsche step objective when `τ_k ≥ 0` and
`γ_n ≥ τ(x_n^D; w)`. -/
theorem timeDeepNitscheLoss_coercive {Ω : Set (EuclideanSpace ℝ (Fin d))} {nI nD nN : ℕ}
    (hnI : 0 < nI) (hnD : 0 < nD) {τk measΩ measD : ℝ} (measN : ℝ) (hτk : 0 ≤ τk)
    (hmeasΩ : 0 < measΩ) (hmeasD : 0 ≤ measD)
    {xI : Fin nI → EuclideanSpace ℝ (Fin d)} {xD : Fin nD → EuclideanSpace ℝ (Fin d)}
    (xN : Fin nN → EuclideanSpace ℝ (Fin d)) (hxI : ∀ m, xI m ∈ Ω) (hxD : ∀ n, xD n ∈ Ω)
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {lam1 lamd : ℝ}
    (hA : UniformlyEllipticOn Ω A lam1 lamd) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    {nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hn : ∀ n, ‖nVec (xD n)‖ ≤ 1)
    (gD gN uPrev w : EuclideanSpace ℝ (Fin d) → ℝ)
    {y : Fin nD → Fin nI} (hyInj : Function.Injective y) (hyGrad : ∀ n, ∇ w (xI (y n)) ≠ 0)
    {γ : Fin nD → ℝ}
    (hγ : ∀ n, discretePenaltyThreshold measΩ measD lam1 lamd xI xD y w n ≤ γ n) :
    timeDeepNitscheLoss τk measΩ measD measN xI xD xN A F nVec gD gN γ uPrev w ≥
      (measΩ / (2 * (nI : ℝ))) * (∑ m : Fin nI, (w (xI m) - uPrev (xI m)) ^ 2) +
        τk * ((measΩ / (nI : ℝ)) * (∑ m : Fin nI, ((1 / 4 : ℝ) *
            ((∇ w (xI m)).ofLp ⬝ᵥ (A (xI m) *ᵥ (∇ w (xI m)).ofLp)) - F (xI m) * w (xI m))) +
          (measD / (nD : ℝ)) * (∑ n : Fin nD, (γ n / 4) * (w (xD n) - gD (xD n)) ^ 2) -
          neumannQuadratureTerm measN xN gN w) := by
  rw [timeDeepNitscheLoss_def]
  have hN := discreteNitscheEnergy_coercive hnI hnD measN hmeasΩ hmeasD xN hxI hxD hA F hn gD gN w
    hyInj hyGrad hγ
  nlinarith

/-- Specialization of the Time Deep Nitsche coercivity bound to a smooth `tanh`-activated
`DgmResNet` with `practicalMaxPenalty`. -/
theorem timeDeepNitscheLoss_coercive_dgmResNet {width depth nI nD nN : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (net : DgmResNet d 1 width depth)
    (hnI : 0 < nI) (hnD : 0 < nD) {τk measΩ measD : ℝ} (measN : ℝ) (hτk : 0 ≤ τk)
    (hmeasΩ : 0 < measΩ) (hmeasD : 0 ≤ measD)
    {xI : Fin nI → EuclideanSpace ℝ (Fin d)} {xD : Fin nD → EuclideanSpace ℝ (Fin d)}
    (xN : Fin nN → EuclideanSpace ℝ (Fin d)) (hxI : ∀ m, xI m ∈ Ω) (hxD : ∀ n, xD n ∈ Ω)
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {lam1 lamd : ℝ}
    (hA : UniformlyEllipticOn Ω A lam1 lamd) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    {nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hn : ∀ n, ‖nVec (xD n)‖ ≤ 1)
    (gD gN uPrev : EuclideanSpace ℝ (Fin d) → ℝ)
    {y : Fin nD → Fin nI} (hyInj : Function.Injective y)
    (hyGrad : ∀ n, ∇ (net.evalEuclidScalar Real.tanh) (xI (y n)) ≠ 0) :
    let w := net.evalEuclidScalar Real.tanh
    let γ0 := practicalMaxPenalty hnD measΩ measD lam1 lamd xI xD y w
    Differentiable ℝ w ∧
    timeDeepNitscheLoss τk measΩ measD measN xI xD xN A F nVec gD gN (fun _ ↦ γ0) uPrev w ≥
      (measΩ / (2 * (nI : ℝ))) * (∑ m : Fin nI, (w (xI m) - uPrev (xI m)) ^ 2) +
        τk * ((measΩ / (nI : ℝ)) * (∑ m : Fin nI, ((1 / 4 : ℝ) *
            ((∇ w (xI m)).ofLp ⬝ᵥ (A (xI m) *ᵥ (∇ w (xI m)).ofLp)) - F (xI m) * w (xI m))) +
          (measD / (nD : ℝ)) * (∑ n : Fin nD, (γ0 / 4) * (w (xD n) - gD (xD n)) ^ 2) -
          neumannQuadratureTerm measN xN gN w) := by
  refine ⟨net.differentiable_evalEuclidScalar_tanh, ?_⟩
  exact timeDeepNitscheLoss_coercive hnI hnD measN hτk hmeasΩ hmeasD xN hxI hxD hA F hn gD gN uPrev
    (net.evalEuclidScalar Real.tanh) hyInj hyGrad fun n ↦
      discretePenaltyThreshold_le_practicalMaxPenalty hnI hnD hmeasΩ hmeasD hA.pos xI xD y
        (net.evalEuclidScalar Real.tanh) n (hyGrad n)

/-! ### Intended-Domain Joint Non-Vacuity Witnesses on the Unit Square `[0, 1]²` -/

/-- Closed unit square `[0, 1]² ⊂ ℝ²`. -/
def unitSquareClosed : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ 1 ∧ 0 ≤ x.ofLp 1 ∧ x.ofLp 1 ≤ 1}

@[simp]
lemma mem_unitSquareClosed_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ unitSquareClosed ↔ 0 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ 1 ∧ 0 ≤ x.ofLp 1 ∧ x.ofLp 1 ≤ 1 := by rfl

/-- Open unit square `(0, 1)² ⊂ ℝ²`. -/
def unitSquareOpen : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 < x.ofLp 0 ∧ x.ofLp 0 < 1 ∧ 0 < x.ofLp 1 ∧ x.ofLp 1 < 1}

@[simp]
lemma mem_unitSquareOpen_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ unitSquareOpen ↔ 0 < x.ofLp 0 ∧ x.ofLp 0 < 1 ∧ 0 < x.ofLp 1 ∧ x.ofLp 1 < 1 := by rfl

private def witnessInteriorNodes : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦
  if i = 0 then (1 / 4 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1 +
    (1 / 4 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1
  else (3 / 4 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1 +
    (3 / 4 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1

private def witnessDirichletNodes : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦
  if i = 0 then (1 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1 +
    (1 / 4 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1
  else (3 / 4 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1 +
    (1 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1

private def witnessOutwardNormal : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
  if x.ofLp 0 = 1 then EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  else EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

private lemma witnessInteriorNodes_mem_open (m : Fin 2) :
    witnessInteriorNodes m ∈ unitSquareOpen := by
  fin_cases m <;> simp [witnessInteriorNodes] <;> norm_num

private lemma witnessInteriorNodes_mem_closed (m : Fin 2) :
    witnessInteriorNodes m ∈ unitSquareClosed := by
  rcases witnessInteriorNodes_mem_open m with ⟨h1, h2, h3, h4⟩
  exact ⟨h1.le, h2.le, h3.le, h4.le⟩

private lemma witnessDirichletNodes_mem_closed (n : Fin 2) :
    witnessDirichletNodes n ∈ unitSquareClosed := by
  fin_cases n <;> simp [witnessDirichletNodes] <;> norm_num

private lemma witnessDirichletNodes_zero_coord : (witnessDirichletNodes 0).ofLp 0 = 1 := by
  simp [witnessDirichletNodes]

private lemma witnessDirichletNodes_one_coord : (witnessDirichletNodes 1).ofLp 1 = 1 := by
  simp [witnessDirichletNodes]

private lemma witnessOutwardNormal_zero :
    witnessOutwardNormal (witnessDirichletNodes 0) = EuclideanSpace.single (0 : Fin 2) 1 := by
  simp [witnessOutwardNormal, witnessDirichletNodes_zero_coord]

private lemma witnessOutwardNormal_one :
    witnessOutwardNormal (witnessDirichletNodes 1) = EuclideanSpace.single (1 : Fin 2) 1 := by
  have hne : (witnessDirichletNodes 1).ofLp 0 ≠ 1 := by simp [witnessDirichletNodes]; norm_num
  simp [witnessOutwardNormal, hne]

private lemma witnessOutwardNormal_norm_le (n : Fin 2) :
    ‖witnessOutwardNormal (witnessDirichletNodes n)‖ ≤ 1 := by
  fin_cases n <;> simp [witnessOutwardNormal_zero, witnessOutwardNormal_one]

private lemma practicalMaxPenalty_unitSquare_pos (w : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hw : ∀ x : EuclideanSpace ℝ (Fin 2), ∇ w x ≠ 0) :
    0 < practicalMaxPenalty (by decide) 1 4 1 1
      witnessInteriorNodes witnessDirichletNodes id w := by
  have hle : discretePenaltyThreshold 1 4 1 1
      witnessInteriorNodes witnessDirichletNodes id w 0 ≤
      practicalMaxPenalty (by decide) 1 4 1 1
        witnessInteriorNodes witnessDirichletNodes id w :=
    discretePenaltyThreshold_le_practicalMaxPenalty (by decide) (by decide) zero_lt_one
      (by norm_num) zero_lt_one witnessInteriorNodes witnessDirichletNodes id w 0 (hw _)
  have hthr : 0 < discretePenaltyThreshold 1 4 1 1
      witnessInteriorNodes witnessDirichletNodes id w 0 := by
    rw [discretePenaltyThreshold_def]
    have h1 : 0 < ‖∇ w (witnessDirichletNodes 0)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hw _))
    have h2 : 0 < ‖∇ w (witnessInteriorNodes 0)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hw _))
    have hc : (0 : ℝ) < 8 * (4 * ((2 : ℕ) : ℝ) * 1 ^ 2 / (1 * ((2 : ℕ) : ℝ) * 1)) := by norm_num
    exact mul_pos hc (div_pos h1 h2)
  exact lt_of_lt_of_le hthr hle

private def witnessAffineField : EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun x ↦ ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    (2 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ), x⟫_ℝ

private lemma witnessAffineField_eq (x : EuclideanSpace ℝ (Fin 2)) :
    witnessAffineField x = x.ofLp 0 + 2 * x.ofLp 1 := by
  simp [witnessAffineField, inner_add_left, inner_smul_left, EuclideanSpace.inner_single_left]

private lemma gradient_witnessAffineField (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ witnessAffineField x =
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (2 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  have h : HasGradientAt witnessAffineField
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (2 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (2 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).hasFDerivAt
  exact h.gradient

/-- Concrete intended-domain non-vacuity check for `discreteNitscheEnergy_coercive` on `[0, 1]²`
(`|Ω| = 1`, `|Γ_D| = 4`, `A = I₂`, `λ₁ = λ_d = 1`) with affine field `w(x) = x₀ + 2 x₁`. -/
theorem exists_nondegenerate_coercive_discreteNitsche :
    ∃ (xI : Fin 2 → EuclideanSpace ℝ (Fin 2)) (xD : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (nVec : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (y : Fin 2 → Fin 2) (w : EuclideanSpace ℝ (Fin 2) → ℝ) (γ : Fin 2 → ℝ),
      (∀ m, xI m ∈ unitSquareOpen) ∧ (∀ n, xD n ∈ unitSquareClosed) ∧
      (xD 0).ofLp 0 = 1 ∧ nVec (xD 0) = EuclideanSpace.single (0 : Fin 2) 1 ∧
      (xD 1).ofLp 1 = 1 ∧ nVec (xD 1) = EuclideanSpace.single (1 : Fin 2) 1 ∧
      Function.Injective y ∧ (∀ x, w x = x.ofLp 0 + 2 * x.ofLp 1) ∧
      (∀ n, ∇ w (xI (y n)) ≠ 0) ∧ (∀ n, ‖nVec (xD n)‖ ≤ 1) ∧
      (∀ n, 0 < γ n) ∧ (∀ n, discretePenaltyThreshold 1 4 1 1 xI xD y w n ≤ γ n) ∧
      discreteNitscheEnergy 1 4 0 xI xD (Fin.elim0)
        (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ ↦ 0) nVec (fun _ ↦ 0) (fun _ ↦ 0) γ w ≥
      (1 / ((2 : ℕ) : ℝ)) *
          (∑ m : Fin 2, ((1 / 4 : ℝ) *
            ((∇ w (xI m)).ofLp ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (∇ w (xI m)).ofLp)) -
            0 * w (xI m))) +
        (4 / ((2 : ℕ) : ℝ)) * (∑ n : Fin 2, (γ n / 4) * (w (xD n) - 0) ^ 2) -
        neumannQuadratureTerm 0 Fin.elim0 (fun _ ↦ 0) w := by
  have hgrad_ne : ∀ x : EuclideanSpace ℝ (Fin 2), ∇ witnessAffineField x ≠ 0 := fun x h0 ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
    rw [gradient_witnessAffineField] at h1; simp at h1
  let γ0 : ℝ := practicalMaxPenalty (nI := 2) (nD := 2) (by decide) 1 4 1 1
    witnessInteriorNodes witnessDirichletNodes id witnessAffineField
  have hle : ∀ n : Fin 2, discretePenaltyThreshold 1 4 1 1
      witnessInteriorNodes witnessDirichletNodes id witnessAffineField n ≤ γ0 :=
    fun n ↦ discretePenaltyThreshold_le_practicalMaxPenalty (by decide) (by decide) zero_lt_one
      (by norm_num) zero_lt_one witnessInteriorNodes witnessDirichletNodes id
      witnessAffineField n (hgrad_ne _)
  have hγ0_pos : 0 < γ0 := practicalMaxPenalty_unitSquare_pos witnessAffineField hgrad_ne
  refine ⟨witnessInteriorNodes, witnessDirichletNodes, witnessOutwardNormal, id,
    witnessAffineField, fun _ ↦ γ0, witnessInteriorNodes_mem_open, witnessDirichletNodes_mem_closed,
    witnessDirichletNodes_zero_coord, witnessOutwardNormal_zero, witnessDirichletNodes_one_coord,
    witnessOutwardNormal_one, Function.injective_id, witnessAffineField_eq, fun _ ↦ hgrad_ne _,
    witnessOutwardNormal_norm_le, fun _ ↦ hγ0_pos, hle, ?_⟩
  exact discreteNitscheEnergy_coercive (Ω := unitSquareClosed)
    (nI := 2) (nD := 2) (nN := 0) (by decide) (by decide) (0 : ℝ) zero_lt_one (by norm_num)
    Fin.elim0 witnessInteriorNodes_mem_closed witnessDirichletNodes_mem_closed
    (uniformlyEllipticOn_const_one_one unitSquareClosed) (fun _ ↦ 0) witnessOutwardNormal_norm_le
    (fun _ ↦ 0) (fun _ ↦ 0) witnessAffineField Function.injective_id (fun _ ↦ hgrad_ne _) hle

/-- Genuine `DgmResNet` intended-domain non-vacuity witness for
`timeDeepNitscheLoss_coercive_dgmResNet` on `[0, 1]²` (`|Ω| = 1`, `|Γ_D| = 4`, `A = I₂`,
`λ₁ = λ_d = 1`, `τ_k = 1 / 100`), instantiated with `net := singleCoordNet 1 : DgmResNet 2 1 1 0`
(`x ↦ tanh(x₀)`). -/
theorem exists_nondegenerate_coercive_timeDeepNitsche_dgmResNet :
    ∃ (net : DgmResNet 2 1 1 0) (xI : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (xD : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (nVec : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (y : Fin 2 → Fin 2),
      let w := net.evalEuclidScalar Real.tanh
      let γ0 := practicalMaxPenalty (by decide) 1 4 1 1 xI xD y w
      (∀ m, xI m ∈ unitSquareOpen) ∧ (∀ n, xD n ∈ unitSquareClosed) ∧
      (xD 0).ofLp 0 = 1 ∧ nVec (xD 0) = EuclideanSpace.single (0 : Fin 2) 1 ∧
      (xD 1).ofLp 1 = 1 ∧ nVec (xD 1) = EuclideanSpace.single (1 : Fin 2) 1 ∧
      Function.Injective y ∧ (∀ x, w x = Real.tanh (x.ofLp 0)) ∧
      (∀ n, ∇ w (xI (y n)) ≠ 0) ∧ (∀ n, ‖nVec (xD n)‖ ≤ 1) ∧
      0 < γ0 ∧ Differentiable ℝ w ∧
      timeDeepNitscheLoss (1 / 100 : ℝ) 1 4 0 xI xD Fin.elim0
        (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ ↦ 0) nVec (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ ↦ γ0) (fun _ ↦ 0) w ≥
      (1 / (2 * ((2 : ℕ) : ℝ))) * (∑ m : Fin 2, (w (xI m) - 0) ^ 2) +
        (1 / 100 : ℝ) * ((1 / ((2 : ℕ) : ℝ)) *
            (∑ m : Fin 2, ((1 / 4 : ℝ) *
              ((∇ w (xI m)).ofLp ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (∇ w (xI m)).ofLp)) -
              0 * w (xI m))) +
          (4 / ((2 : ℕ) : ℝ)) * (∑ n : Fin 2, (γ0 / 4) * (w (xD n) - 0) ^ 2) -
          neumannQuadratureTerm 0 Fin.elim0 (fun _ ↦ 0) w) := by
  let net : DgmResNet 2 1 1 0 := singleCoordNet 1
  let w : EuclideanSpace ℝ (Fin 2) → ℝ := net.evalEuclidScalar Real.tanh
  have hgrad_ne : ∀ x : EuclideanSpace ℝ (Fin 2), ∇ w x ≠ 0 :=
    fun x ↦ gradient_singleCoordNet_tanh_ne_zero 1 x
  have hγ0_pos : 0 < practicalMaxPenalty (by decide) 1 4 1 1
      witnessInteriorNodes witnessDirichletNodes id w :=
    practicalMaxPenalty_unitSquare_pos w hgrad_ne
  obtain ⟨hDiff, hLoss⟩ := timeDeepNitscheLoss_coercive_dgmResNet (Ω := unitSquareClosed)
    net (nI := 2) (nD := 2) (nN := 0) (by decide) (by decide) (τk := 1 / 100) (measΩ := 1)
    (measD := 4) (0 : ℝ) (by norm_num) zero_lt_one (by norm_num) Fin.elim0
    witnessInteriorNodes_mem_closed witnessDirichletNodes_mem_closed
    (uniformlyEllipticOn_const_one_one unitSquareClosed) (fun _ ↦ 0) witnessOutwardNormal_norm_le
    (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) Function.injective_id (fun _ ↦ hgrad_ne _)
  exact ⟨net, witnessInteriorNodes, witnessDirichletNodes, witnessOutwardNormal, id,
    witnessInteriorNodes_mem_open, witnessDirichletNodes_mem_closed,
    witnessDirichletNodes_zero_coord, witnessOutwardNormal_zero, witnessDirichletNodes_one_coord,
    witnessOutwardNormal_one, Function.injective_id,
    fun x ↦ evalEuclidScalar_singleCoordNet 1 Real.tanh x, fun _ ↦ hgrad_ne _,
    witnessOutwardNormal_norm_le, hγ0_pos, hDiff, hLoss⟩

end DiscreteNitsche

end Papers.arxiv_2206_00290
