module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurentiu Leustean, Pedro Pinto, "Rates of
   asymptotic regularity for the alternating Halpern-Mann iteration", arXiv:2206.02226,
   https://arxiv.org/abs/2206.02226. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QuantitativeRates.Basic
public import PaperLib.Geometry.Metric.ConicalBicombing.Hyperbolic
public import PaperLib.Geometry.Metric.FirmlyNonexpansive
public import PaperLib.Geometry.Metric.HadamardProximal.UniformConvexBicombing
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Definitions and Explicit Rate Formulas for the Alternating Halpern--Mann Iteration

This module defines the alternating Halpern--Mann iteration (both in the interleaved form
`(1)` and in the paired `(x_n, y_n)` form `(2)`), the quantitative $S$-asymptotic regularity
predicate, the $UCW$-hyperbolic modulus predicate on `Metric.WHyperbolicSpace`, the common
fixed-point bound $M_p$, and all explicit rate formulas appearing in Section 3 of
Leuștean--Pinto (`arXiv:2206.02226`).

## Main declarations

- `IsRateOfMapAsymptoticRegularity`: quantitative rate of $S$-asymptotic regularity
  $d(z_n, S z_n) \to 0$.
- `IsUCWModulus`: monotone modulus of uniform convexity for a `Metric.WHyperbolicSpace`.
- `altHM_x`, `altHM_y`, `altHM_interleaved`: the alternating Halpern--Mann iteration on a
  convex subset $C \subseteq X$.
- `boundMp`: the radius $M_p = \max\{d(x_0, p), d(u, p)\}$.
- `rateChi`, `rateGamma1`, `rateGamma2`, `rateSigma1`, `rateSigma2`, `ucwFactor`, `rateGamma3`,
  `rateOmega`, `rateGamma4`, `rateGamma5`, `rateGamma6`, `ucwFactorTilde`, `rateGamma3Tilde`,
  `cat0Factor`, `rateGamma0`, `lambdaOfBeta`, `rateSigma3`, `rateTheta`, `rateSigma4`,
  `rateSigma5`: explicit quantitative rate formulas from Section 3.
-/

public section
noncomputable section

namespace Papers.arxiv_2206_02226

open Set

/-! ### 1. Quantitative $S$-Asymptotic Regularity and $UCW$-Hyperbolic Moduli -/

section BasicDefs

variable {X : Type*} [PseudoMetricSpace X]

/-- A mapping $\varphi : \mathbb{N} \to \mathbb{N}$ is a *rate of $S$-asymptotic regularity* of
$(z_n)$ if $\varphi$ is a rate of convergence of $(d(z_n, S z_n))$ towards $0$. -/
def IsRateOfMapAsymptoticRegularity (S : X → X) (z : ℕ → X) (φ : ℕ → ℕ) : Prop :=
  IsRateOfConvergence (fun n ↦ dist (z n) (S (z n))) 0 φ

/-- Definitional equality for `IsRateOfMapAsymptoticRegularity`. -/
theorem isRateOfMapAsymptoticRegularity_def (S : X → X) (z : ℕ → X) (φ : ℕ → ℕ) :
    IsRateOfMapAsymptoticRegularity S z φ =
      IsRateOfConvergence (fun n ↦ dist (z n) (S (z n))) 0 φ :=
  by rfl

/-- Pointwise characterization of `IsRateOfMapAsymptoticRegularity`. -/
@[simp, grind =]
theorem isRateOfMapAsymptoticRegularity_iff {S : X → X} {z : ℕ → X} {φ : ℕ → ℕ} :
    IsRateOfMapAsymptoticRegularity S z φ ↔
      ∀ k n : ℕ, φ k ≤ n → dist (z n) (S (z n)) ≤ 1 / ((k : ℝ) + 1) := by
  simp only [IsRateOfMapAsymptoticRegularity, isRateOfConvergence_iff, Real.dist_eq, sub_zero,
    abs_of_nonneg dist_nonneg]

/-- Any sequence admitting a rate of $S$-asymptotic regularity is $S$-asymptotically regular. -/
theorem isMapAsymptoticallyRegular_of_isRateOfMapAsymptoticRegularity
    {S : X → X} {z : ℕ → X} {φ : ℕ → ℕ}
    (hφ : IsRateOfMapAsymptoticRegularity S z φ) : Metric.IsMapAsymptoticallyRegular S z :=
  tendsto_of_isRateOfConvergence hφ

/-- A function $\eta : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ makes `(X, W, η)` a
*$UCW$-hyperbolic space* if $\eta$ is a monotone modulus of uniform convexity for
`W.toConicalBicombing`. -/
def IsUCWModulus (W : Metric.WHyperbolicSpace X) (η : ℝ → ℝ → ℝ) : Prop :=
  W.toConicalBicombing.IsModulusOfUniformConvexity η ∧
    Metric.ConicalBicombing.IsMonotoneModulus η

/-- Definitional equality for `IsUCWModulus`. -/
theorem isUCWModulus_def (W : Metric.WHyperbolicSpace X) (η : ℝ → ℝ → ℝ) :
    IsUCWModulus W η =
      (W.toConicalBicombing.IsModulusOfUniformConvexity η ∧
        Metric.ConicalBicombing.IsMonotoneModulus η) :=
  by rfl

/-- Characterization of `IsUCWModulus`. -/
@[simp, grind =]
theorem isUCWModulus_iff {W : Metric.WHyperbolicSpace X} {η : ℝ → ℝ → ℝ} :
    IsUCWModulus W η ↔
      W.toConicalBicombing.IsModulusOfUniformConvexity η ∧
        Metric.ConicalBicombing.IsMonotoneModulus η :=
  Iff.rfl

end BasicDefs

/-! ### 2. Alternating Halpern--Mann Iteration -/

section Iteration

variable {X : Type*} [PseudoMetricSpace X]

/-- The sequence $(x_n)_{n \in \mathbb{N}}$ of the alternating Halpern--Mann iteration `(2)`:
$y_n = (1 - \alpha_n) T x_n + \alpha_n u$, $x_{n+1} = (1 - \beta_n) U y_n + \beta_n y_n$. -/
def altHM_x (W : Metric.WHyperbolicSpace X) {C : Set X} (hC : W.toConicalBicombing.IsConvex C)
    (T U : C → C) (α β : ℕ → ℝ) (x₀ u : C) : ℕ → C
  | 0 => x₀
  | n + 1 =>
    let xₙ := altHM_x W hC T U α β x₀ u n
    let yₙ := (W.subtype hC) (T xₙ) u (α n)
    (W.subtype hC) (U yₙ) yₙ (β n)

/-- The sequence $(y_n)_{n \in \mathbb{N}}$ of the alternating Halpern--Mann iteration `(2)`:
$y_n = (1 - \alpha_n) T x_n + \alpha_n u$. -/
def altHM_y (W : Metric.WHyperbolicSpace X) {C : Set X} (hC : W.toConicalBicombing.IsConvex C)
    (T U : C → C) (α β : ℕ → ℝ) (x₀ u : C) (n : ℕ) : C :=
  (W.subtype hC) (T (altHM_x W hC T U α β x₀ u n)) u (α n)

/-- Base case `altHM_x ... 0 = x₀`. -/
@[simp]
theorem altHM_x_zero (W : Metric.WHyperbolicSpace X) {C : Set X}
    (hC : W.toConicalBicombing.IsConvex C) (T U : C → C) (α β : ℕ → ℝ) (x₀ u : C) :
    altHM_x W hC T U α β x₀ u 0 = x₀ :=
  by rfl

/-- Unfolding equation for `altHM_y`. -/
@[simp]
theorem altHM_y_apply (W : Metric.WHyperbolicSpace X) {C : Set X}
    (hC : W.toConicalBicombing.IsConvex C) (T U : C → C) (α β : ℕ → ℝ) (x₀ u : C) (n : ℕ) :
    altHM_y W hC T U α β x₀ u n =
      (W.subtype hC) (T (altHM_x W hC T U α β x₀ u n)) u (α n) :=
  by rfl

/-- Recursive step equation for `altHM_x`. -/
@[simp]
theorem altHM_x_succ (W : Metric.WHyperbolicSpace X) {C : Set X}
    (hC : W.toConicalBicombing.IsConvex C) (T U : C → C) (α β : ℕ → ℝ) (x₀ u : C) (n : ℕ) :
    altHM_x W hC T U α β x₀ u (n + 1) =
      (W.subtype hC) (U (altHM_y W hC T U α β x₀ u n))
        (altHM_y W hC T U α β x₀ u n) (β n) :=
  by rfl

/-- The interleaved alternating Halpern--Mann sequence `(1)` whose even terms are `altHM_x n` and
whose odd terms are `altHM_y n`. -/
def altHM_interleaved (W : Metric.WHyperbolicSpace X) {C : Set X}
    (hC : W.toConicalBicombing.IsConvex C) (T U : C → C) (α β : ℕ → ℝ) (x₀ u : C) : ℕ → C
  | 0 => x₀
  | n + 1 =>
    let zₙ := altHM_interleaved W hC T U α β x₀ u n
    if n % 2 = 0 then (W.subtype hC) (T zₙ) u (α (n / 2))
    else (W.subtype hC) (U zₙ) zₙ (β (n / 2))

/-- Base case `altHM_interleaved ... 0 = x₀`. -/
@[simp]
theorem altHM_interleaved_zero (W : Metric.WHyperbolicSpace X) {C : Set X}
    (hC : W.toConicalBicombing.IsConvex C) (T U : C → C) (α β : ℕ → ℝ) (x₀ u : C) :
    altHM_interleaved W hC T U α β x₀ u 0 = x₀ :=
  by rfl

/-- Odd-step recurrence `(1)` for `altHM_interleaved`. -/
theorem altHM_interleaved_two_mul_add_one_eq (W : Metric.WHyperbolicSpace X) {C : Set X}
    (hC : W.toConicalBicombing.IsConvex C) (T U : C → C) (α β : ℕ → ℝ) (x₀ u : C) (n : ℕ) :
    altHM_interleaved W hC T U α β x₀ u (2 * n + 1) =
      (W.subtype hC) (T (altHM_interleaved W hC T U α β x₀ u (2 * n))) u (α n) := by
  simp [altHM_interleaved]

/-- Even-step recurrence `(1)` for `altHM_interleaved`. -/
theorem altHM_interleaved_two_mul_add_two_eq (W : Metric.WHyperbolicSpace X) {C : Set X}
    (hC : W.toConicalBicombing.IsConvex C) (T U : C → C) (α β : ℕ → ℝ) (x₀ u : C) (n : ℕ) :
    altHM_interleaved W hC T U α β x₀ u (2 * n + 2) =
      (W.subtype hC) (U (altHM_interleaved W hC T U α β x₀ u (2 * n + 1)))
        (altHM_interleaved W hC T U α β x₀ u (2 * n + 1)) (β n) := by
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp [altHM_interleaved, hmod, hdiv]

/-- The even terms of the interleaved sequence `(1)` coincide with `altHM_x` from `(2)`. -/
theorem altHM_interleaved_two_mul (W : Metric.WHyperbolicSpace X) {C : Set X}
    (hC : W.toConicalBicombing.IsConvex C) (T U : C → C) (α β : ℕ → ℝ) (x₀ u : C) (n : ℕ) :
    altHM_interleaved W hC T U α β x₀ u (2 * n) = altHM_x W hC T U α β x₀ u n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, altHM_interleaved_two_mul_add_two_eq,
      altHM_interleaved_two_mul_add_one_eq, ih, altHM_x_succ, altHM_y_apply]

/-- The odd terms of the interleaved sequence `(1)` coincide with `altHM_y` from `(2)`. -/
theorem altHM_interleaved_two_mul_add_one (W : Metric.WHyperbolicSpace X) {C : Set X}
    (hC : W.toConicalBicombing.IsConvex C) (T U : C → C) (α β : ℕ → ℝ) (x₀ u : C) (n : ℕ) :
    altHM_interleaved W hC T U α β x₀ u (2 * n + 1) = altHM_y W hC T U α β x₀ u n := by
  rw [altHM_interleaved_two_mul_add_one_eq, altHM_interleaved_two_mul, altHM_y_apply]

/-- The common fixed-point radius $M_p = \max\{d(x_0, p), d(u, p)\}$ from `(5)`. -/
def boundMp (x₀ u p : X) : ℝ :=
  max (dist x₀ p) (dist u p)

/-- Definitional equality for `boundMp`. -/
theorem boundMp_def (x₀ u p : X) : boundMp x₀ u p = max (dist x₀ p) (dist u p) :=
  by rfl

/-- `boundMp` is nonnegative. -/
theorem boundMp_nonneg (x₀ u p : X) : 0 ≤ boundMp x₀ u p :=
  le_trans dist_nonneg (le_max_left _ _)

end Iteration

/-! ### 3. Explicit Quantitative Rate Formulas from Section 3 -/

section RateFormulas

/-- The combined series Cauchy modulus $\chi$ from `(9)` (Proposition 3.1). -/
def rateChi (K : ℕ) (σ₃ σ₄ : ℕ → ℕ) (k : ℕ) : ℕ :=
  max (σ₃ (4 * K * (k + 1) - 1)) (σ₄ (4 * K * (k + 1) - 1))

/-- Evaluation equation for `rateChi`. -/
@[simp]
theorem rateChi_apply (K : ℕ) (σ₃ σ₄ : ℕ → ℕ) (k : ℕ) :
    rateChi K σ₃ σ₄ k = max (σ₃ (4 * K * (k + 1) - 1)) (σ₄ (4 * K * (k + 1) - 1)) :=
  by rfl

/-- The asymptotic regularity rate $\Gamma_1$ of $(x_n)$ from `(10)` (Proposition 3.1(i)). -/
def rateGamma1 (K : ℕ) (σ₂ σ₃ σ₄ : ℕ → ℕ) (k : ℕ) : ℕ :=
  σ₂ (rateChi K σ₃ σ₄ (2 * k + 1) + 2 +
    Nat.ceil (Real.log (4 * (K : ℝ) * ((k : ℝ) + 1)))) + 1

/-- Evaluation equation for `rateGamma1`. -/
@[simp]
theorem rateGamma1_apply (K : ℕ) (σ₂ σ₃ σ₄ : ℕ → ℕ) (k : ℕ) :
    rateGamma1 K σ₂ σ₃ σ₄ k =
      σ₂ (rateChi K σ₃ σ₄ (2 * k + 1) + 2 +
        Nat.ceil (Real.log (4 * (K : ℝ) * ((k : ℝ) + 1)))) + 1 :=
  by rfl

/-- The asymptotic regularity rate $\Gamma_2$ of $(y_n)$ from `(11)` (Proposition 3.1(ii)). -/
def rateGamma2 (K : ℕ) (σ₂ σ₃ σ₄ : ℕ → ℕ) (k : ℕ) : ℕ :=
  max (rateGamma1 K σ₂ σ₃ σ₄ (2 * k + 1)) (σ₃ (4 * K * (k + 1) - 1) + 1)

/-- Evaluation equation for `rateGamma2`. -/
@[simp]
theorem rateGamma2_apply (K : ℕ) (σ₂ σ₃ σ₄ : ℕ → ℕ) (k : ℕ) :
    rateGamma2 K σ₂ σ₃ σ₄ k =
      max (rateGamma1 K σ₂ σ₃ σ₄ (2 * k + 1)) (σ₃ (4 * K * (k + 1) - 1) + 1) :=
  by rfl

/-- Linear asymptotic regularity rate $\Sigma_1(k) = 4 K (k + 1) - 2$ for $(x_n)$
(Proposition 3.4). -/
def rateSigma1 (K k : ℕ) : ℕ :=
  4 * K * (k + 1) - 2

/-- Evaluation equation for `rateSigma1`. -/
@[simp]
theorem rateSigma1_apply (K k : ℕ) : rateSigma1 K k = 4 * K * (k + 1) - 2 :=
  by rfl

/-- Linear asymptotic regularity rate $\Sigma_2(k) = 4 K (k + 1) - 3$ for $(y_n)$
(Proposition 3.4). -/
def rateSigma2 (K k : ℕ) : ℕ :=
  4 * K * (k + 1) - 3

/-- Evaluation equation for `rateSigma2`. -/
@[simp]
theorem rateSigma2_apply (K k : ℕ) : rateSigma2 K k = 4 * K * (k + 1) - 3 :=
  by rfl

/-- The factor $P = \lceil \Lambda^2 / \eta(K, \frac{1}{K(k+1)}) \rceil$ from Proposition 3.5(i). -/
def ucwFactor (η : ℝ → ℝ → ℝ) (K Λ k : ℕ) : ℕ :=
  Nat.ceil (((Λ : ℝ) ^ 2) / η (K : ℝ) (1 / ((K : ℝ) * ((k : ℝ) + 1))))

/-- Evaluation equation for `ucwFactor`. -/
@[simp]
theorem ucwFactor_apply (η : ℝ → ℝ → ℝ) (K Λ k : ℕ) :
    ucwFactor η K Λ k =
      Nat.ceil (((Λ : ℝ) ^ 2) / η (K : ℝ) (1 / ((K : ℝ) * ((k : ℝ) + 1)))) :=
  by rfl

/-- The $U$-asymptotic regularity rate $\Gamma_3$ of $(y_n)$ from Proposition 3.5(i). -/
def rateGamma3 (η : ℝ → ℝ → ℝ) (K Λ : ℕ) (Δ σ₁ : ℕ → ℕ) (k : ℕ) : ℕ :=
  let P := ucwFactor η K Λ k
  max (Δ (2 * P * (k + 1) - 1)) (σ₁ (2 * P * K * (k + 1) - 1))

/-- Evaluation equation for `rateGamma3`. -/
@[simp]
theorem rateGamma3_apply (η : ℝ → ℝ → ℝ) (K Λ : ℕ) (Δ σ₁ : ℕ → ℕ) (k : ℕ) :
    rateGamma3 η K Λ Δ σ₁ k =
      max (Δ (2 * ucwFactor η K Λ k * (k + 1) - 1))
        (σ₁ (2 * ucwFactor η K Λ k * K * (k + 1) - 1)) :=
  by rfl

/-- The rate of convergence $\Omega(k) = \max\{\Delta(2k+1), \Gamma_3(2k+1)\}$ of $d(x_n, y_n)$ to
$0$ from `(15)` (Proposition 3.5(ii)). -/
def rateOmega (Δ Γ₃ : ℕ → ℕ) (k : ℕ) : ℕ :=
  max (Δ (2 * k + 1)) (Γ₃ (2 * k + 1))

/-- Evaluation equation for `rateOmega`. -/
@[simp]
theorem rateOmega_apply (Δ Γ₃ : ℕ → ℕ) (k : ℕ) :
    rateOmega Δ Γ₃ k = max (Δ (2 * k + 1)) (Γ₃ (2 * k + 1)) :=
  by rfl

/-- The $T$-asymptotic regularity rate $\Gamma_4(k) = \max\{\Omega(2k+1), \sigma_1(4K(k+1)-1)\}$
of $(y_n)$ from `(16)` (Proposition 3.5(iii)). -/
def rateGamma4 (K : ℕ) (Ω σ₁ : ℕ → ℕ) (k : ℕ) : ℕ :=
  max (Ω (2 * k + 1)) (σ₁ (4 * K * (k + 1) - 1))

/-- Evaluation equation for `rateGamma4`. -/
@[simp]
theorem rateGamma4_apply (K : ℕ) (Ω σ₁ : ℕ → ℕ) (k : ℕ) :
    rateGamma4 K Ω σ₁ k = max (Ω (2 * k + 1)) (σ₁ (4 * K * (k + 1) - 1)) :=
  by rfl

/-- The $U$-asymptotic regularity rate $\Gamma_5(k) = \max\{\Omega(4k+3), \Gamma_3(2k+1)\}$ of
$(x_n)$ from `(17)` (Proposition 3.5(iv)). -/
def rateGamma5 (Ω Γ₃ : ℕ → ℕ) (k : ℕ) : ℕ :=
  max (Ω (4 * k + 3)) (Γ₃ (2 * k + 1))

/-- Evaluation equation for `rateGamma5`. -/
@[simp]
theorem rateGamma5_apply (Ω Γ₃ : ℕ → ℕ) (k : ℕ) :
    rateGamma5 Ω Γ₃ k = max (Ω (4 * k + 3)) (Γ₃ (2 * k + 1)) :=
  by rfl

/-- The $T$-asymptotic regularity rate $\Gamma_6(k) = \max\{\Omega(4k+3), \Gamma_4(2k+1)\}$ of
$(x_n)$ from `(18)` (Proposition 3.5(v)). -/
def rateGamma6 (Ω Γ₄ : ℕ → ℕ) (k : ℕ) : ℕ :=
  max (Ω (4 * k + 3)) (Γ₄ (2 * k + 1))

/-- Evaluation equation for `rateGamma6`. -/
@[simp]
theorem rateGamma6_apply (Ω Γ₄ : ℕ → ℕ) (k : ℕ) :
    rateGamma6 Ω Γ₄ k = max (Ω (4 * k + 3)) (Γ₄ (2 * k + 1)) :=
  by rfl

/-- The improved factor $\tilde{P} = \lceil \Lambda^2 / \tilde{\eta}(K, \frac{1}{K(k+1)}) \rceil$
from Remark 3.7. -/
def ucwFactorTilde (ηTilde : ℝ → ℝ → ℝ) (K Λ k : ℕ) : ℕ :=
  Nat.ceil (((Λ : ℝ) ^ 2) / ηTilde (K : ℝ) (1 / ((K : ℝ) * ((k : ℝ) + 1))))

/-- Evaluation equation for `ucwFactorTilde`. -/
@[simp]
theorem ucwFactorTilde_apply (ηTilde : ℝ → ℝ → ℝ) (K Λ k : ℕ) :
    ucwFactorTilde ηTilde K Λ k =
      Nat.ceil (((Λ : ℝ) ^ 2) / ηTilde (K : ℝ) (1 / ((K : ℝ) * ((k : ℝ) + 1)))) :=
  by rfl

/-- The improved $U$-asymptotic regularity rate $\widetilde{\Gamma}_3$ of $(y_n)$ from
Remark 3.7. -/
def rateGamma3Tilde (ηTilde : ℝ → ℝ → ℝ) (K Λ : ℕ) (Δ σ₁ : ℕ → ℕ) (k : ℕ) : ℕ :=
  let P := ucwFactorTilde ηTilde K Λ k
  max (Δ (2 * P * (k + 1) - 1)) (σ₁ (2 * P * K * (k + 1) - 1))

/-- Evaluation equation for `rateGamma3Tilde`. -/
@[simp]
theorem rateGamma3Tilde_apply (ηTilde : ℝ → ℝ → ℝ) (K Λ : ℕ) (Δ σ₁ : ℕ → ℕ) (k : ℕ) :
    rateGamma3Tilde ηTilde K Λ Δ σ₁ k =
      max (Δ (2 * ucwFactorTilde ηTilde K Λ k * (k + 1) - 1))
        (σ₁ (2 * ucwFactorTilde ηTilde K Λ k * K * (k + 1) - 1)) :=
  by rfl

/-- The $\mathrm{CAT}(0)$ factor $P_0 = 8 K \Lambda^2 (k + 1)$ from Proposition 3.8. -/
def cat0Factor (K Λ k : ℕ) : ℕ :=
  8 * K * Λ ^ 2 * (k + 1)

/-- Evaluation equation for `cat0Factor`. -/
@[simp]
theorem cat0Factor_apply (K Λ k : ℕ) : cat0Factor K Λ k = 8 * K * Λ ^ 2 * (k + 1) :=
  by rfl

/-- The $\mathrm{CAT}(0)$ $U$-asymptotic regularity rate $\Gamma_0$ of $(y_n)$ from
Proposition 3.8. -/
def rateGamma0 (K Λ : ℕ) (Δ σ₁ : ℕ → ℕ) (k : ℕ) : ℕ :=
  let P₀ := cat0Factor K Λ k
  max (Δ (2 * P₀ * (k + 1) - 1)) (σ₁ (2 * P₀ * K * (k + 1) - 1))

/-- Evaluation equation for `rateGamma0`. -/
@[simp]
theorem rateGamma0_apply (K Λ : ℕ) (Δ σ₁ : ℕ → ℕ) (k : ℕ) :
    rateGamma0 K Λ Δ σ₁ k =
      max (Δ (2 * cat0Factor K Λ k * (k + 1) - 1))
        (σ₁ (2 * cat0Factor K Λ k * K * (k + 1) - 1)) :=
  by rfl

/-- The integer parameter $\Lambda = \lceil \max\{1/\beta, 1/(1 - \beta)\} \rceil$ from `(19)`
(Proposition 3.9). -/
def lambdaOfBeta (β : ℝ) : ℕ :=
  Nat.ceil (max (1 / β) (1 / (1 - β)))

/-- Evaluation equation for `lambdaOfBeta`. -/
@[simp]
theorem lambdaOfBeta_apply (β : ℝ) :
    lambdaOfBeta β = Nat.ceil (max (1 / β) (1 / (1 - β))) :=
  by rfl

/-- Quadratic $U$-asymptotic regularity rate $\Sigma_3(k) = 2^6 K^2 \Lambda^2 (k + 1)^2 - 2$ for
$(y_n)$ in $\mathrm{CAT}(0)$ spaces (Proposition 3.9(i)). -/
def rateSigma3 (K Λ k : ℕ) : ℕ :=
  2 ^ 6 * K ^ 2 * Λ ^ 2 * (k + 1) ^ 2 - 2

/-- Evaluation equation for `rateSigma3`. -/
@[simp]
theorem rateSigma3_apply (K Λ k : ℕ) :
    rateSigma3 K Λ k = 2 ^ 6 * K ^ 2 * Λ ^ 2 * (k + 1) ^ 2 - 2 :=
  by rfl

/-- Quadratic convergence rate $\Theta(k) = 2^8 K^2 \Lambda^2 (k + 1)^2 - 2$ of $d(x_n, y_n)$ to
$0$ in $\mathrm{CAT}(0)$ spaces (Proposition 3.9(ii)). -/
def rateTheta (K Λ k : ℕ) : ℕ :=
  2 ^ 8 * K ^ 2 * Λ ^ 2 * (k + 1) ^ 2 - 2

/-- Evaluation equation for `rateTheta`. -/
@[simp]
theorem rateTheta_apply (K Λ k : ℕ) :
    rateTheta K Λ k = 2 ^ 8 * K ^ 2 * Λ ^ 2 * (k + 1) ^ 2 - 2 :=
  by rfl

/-- Quadratic $T$-asymptotic regularity rate $\Sigma_4(k) = 2^{10} K^2 \Lambda^2 (k + 1)^2 - 2$ for
$(y_n)$ in $\mathrm{CAT}(0)$ spaces (Proposition 3.9(iii)). -/
def rateSigma4 (K Λ k : ℕ) : ℕ :=
  2 ^ 10 * K ^ 2 * Λ ^ 2 * (k + 1) ^ 2 - 2

/-- Evaluation equation for `rateSigma4`. -/
@[simp]
theorem rateSigma4_apply (K Λ k : ℕ) :
    rateSigma4 K Λ k = 2 ^ 10 * K ^ 2 * Λ ^ 2 * (k + 1) ^ 2 - 2 :=
  by rfl

/-- Quadratic $T$- and $U$-asymptotic regularity rate
$\Sigma_5(k) = 2^{12} K^2 \Lambda^2 (k + 1)^2 - 2$ for $(x_n)$ in $\mathrm{CAT}(0)$ spaces
(Proposition 3.9(iv)). -/
def rateSigma5 (K Λ k : ℕ) : ℕ :=
  2 ^ 12 * K ^ 2 * Λ ^ 2 * (k + 1) ^ 2 - 2

/-- Evaluation equation for `rateSigma5`. -/
@[simp]
theorem rateSigma5_apply (K Λ k : ℕ) :
    rateSigma5 K Λ k = 2 ^ 12 * K ^ 2 * Λ ^ 2 * (k + 1) ^ 2 - 2 :=
  by rfl

end RateFormulas

end Papers.arxiv_2206_02226
