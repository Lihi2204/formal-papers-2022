module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bruno Hideki Fukushima-Kimura, Yoshinori Kamijima, Kazushi Kawamura, Akira Sakai,
"Stochastic optimization: Glauber dynamics versus stochastic cellular automata",
arXiv:2211.06809 (v1), https://arxiv.org/abs/2211.06809v1. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors is implied. See
README.md. -/

public import PaperLib.Probability.MarkovChain.OcinneidePerturbation
public import Papers.arxiv_2211_06809.Hamiltonian

/-!
# Pinned SCA and $\varepsilon$-SCA Transition Matrices and Stationary Distributions

Parallel stochastic cellular automaton (SCA) transition kernel
$P^{\mathrm{SCA}}_{\beta, \boldsymbol{q}}$, pairwise Hamiltonian $H^{\mathrm{SCA}}$, reversible
stationary distribution $\pi^{\mathrm{SCA}}_{\beta, \boldsymbol{q}}$, and the attenuated
$\varepsilon$-SCA transition kernel $P_{\beta, \varepsilon}$ and stationary law, formalizing
Section 1 of Fukushima-Kimura, Kamijima, Kawamura, and Sakai
(`arXiv:2211.06809v1`).

## Main declarations

- **Pinned SCA & reversible equilibrium**: `isingSCALocalProb`, `isingSCAMatrix`,
  `isStochasticMatrix_isingSCAMatrix`, `isIrreducible_isingSCAMatrix`,
  `isPrimitive_isingSCAMatrix`, `isingSCAPairEnergy`, `isingSCABoltzmannWeight`,
  `isingSCABoltzmannWeight_eq_prod_cosh`, `isingSCABoltzmannWeight_mul_isingSCAMatrix`,
  `isingSCAPartition`, `isingSCAGibbsVec`, `isReversibleMeasure_isingSCAMatrix`,
  `isStationaryMeasure_isingSCAMatrix`, `eq_isingSCAGibbsVec`.
- **$\varepsilon$-SCA kernel & stationary law**: `isingEpsFlipProb`,
  `isingEpsFlipProb_eq_isingSCALocalProb_not`, `isingEpsFlipProb_eq_isingGlauberFlipRate`,
  `isingEpsSCAMatrix`, `isingEpsSCALocalProb`, `isingEpsSCAMatrix_eq_prod_local`,
  `isStochasticMatrix_isingEpsSCAMatrix`, `isIrreducible_isingEpsSCAMatrix`,
  `isPrimitive_isingEpsSCAMatrix`, `isingEpsSCAStationaryVec`,
  `isProbDist_isingEpsSCAStationaryVec`, `isStationaryMeasure_isingEpsSCAStationaryVec`,
  `eq_isingEpsSCAStationaryVec`, `isingEpsSCAStationaryVec_one_eq_isingSCAGibbsVec`.

## Source correspondence

In `ISCIE.tex` (`\label{sec:intro}`, lines 158–191):
- `\label{eq:PSCAdef}` ($p_{x, q}$, $P^{\mathrm{SCA}}_{\beta, \boldsymbol{q}}$):
  `isingSCALocalProb`, `isingSCAMatrix`, `isingSCAPairEnergy`, `isingSCABoltzmannWeight`,
  `isingSCAPartition`, `isingSCAGibbsVec`, `isReversibleMeasure_isingSCAMatrix`,
  `isStationaryMeasure_isingSCAMatrix`, `eq_isingSCAGibbsVec`.
- `\label{eq:flipprobability}` and `\label{eq:elocal}` ($p_x$, $\tilde p_{x, \varepsilon}$,
  $P_{\beta, \varepsilon}$): `isingEpsFlipProb`, `isingEpsSCAMatrix`, `isingEpsSCALocalProb`,
  `isingEpsSCAMatrix_eq_prod_local`, `isingEpsSCAStationaryVec`,
  `isingEpsSCAStationaryVec_one_eq_isingSCAGibbsVec`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2211_06809

open Finset Matrix ProbabilityTheory
open scoped BigOperators Matrix

/-! ### 1. Pinned SCA transition matrix and reversible pair-Hamiltonian stationary law -/

section PinnedSCALocal
variable {V : Type*} [Fintype V]

/-- Local pinned SCA single-vertex transition probability
$p_{x, q}(s \mid \sigma) = \frac{\exp((\beta / 2)(\tilde h_x(\sigma) + q s(\sigma_x)) s(s))}
{2 \cosh((\beta / 2)(\tilde h_x(\sigma) + q s(\sigma_x)))}$. -/
noncomputable def isingSCALocalProb (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (q : ℝ)
    (σ : V → Bool) (x : V) (s : Bool) : ℝ :=
  Real.exp ((β / 2) * (isingCavityField J h σ x + q * isingSpin (σ x)) * isingSpin s) /
    (2 * Real.cosh ((β / 2) * (isingCavityField J h σ x + q * isingSpin (σ x))))
/-- Definitional unfolding of `isingSCALocalProb`. -/
theorem isingSCALocalProb_def (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (q : ℝ)
    (σ : V → Bool) (x : V) (s : Bool) :
    isingSCALocalProb β J h q σ x s =
      Real.exp ((β / 2) * (isingCavityField J h σ x + q * isingSpin (σ x)) * isingSpin s) /
        (2 * Real.cosh ((β / 2) * (isingCavityField J h σ x + q * isingSpin (σ x)))) := rfl
/-- Every local SCA transition probability is strictly positive. -/
theorem isingSCALocalProb_pos (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (q : ℝ)
    (σ : V → Bool) (x : V) (s : Bool) : 0 < isingSCALocalProb β J h q σ x s :=
  div_pos (Real.exp_pos _) (mul_pos zero_lt_two (Real.cosh_pos _))
/-- Every local SCA transition probability is nonnegative. -/
theorem isingSCALocalProb_nonneg (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (q : ℝ)
    (σ : V → Bool) (x : V) (s : Bool) : 0 ≤ isingSCALocalProb β J h q σ x s :=
  (isingSCALocalProb_pos β J h q σ x s).le

/-- The two local SCA transition probabilities at `true` ($+1$) and `false` ($-1$) sum to $1$. -/
theorem isingSCALocalProb_true_add_false (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (q : ℝ)
    (σ : V → Bool) (x : V) :
    isingSCALocalProb β J h q σ x true + isingSCALocalProb β J h q σ x false = 1 := by
  let u := (β / 2) * (isingCavityField J h σ x + q * isingSpin (σ x))
  have hden : 2 * Real.cosh u ≠ 0 := (mul_pos zero_lt_two (Real.cosh_pos u)).ne'
  have hnum : Real.exp u + Real.exp (-u) = 2 * Real.cosh u := by rw [Real.cosh_eq]; ring
  change Real.exp (u * isingSpin true) / (2 * Real.cosh u) +
    Real.exp (u * isingSpin false) / (2 * Real.cosh u) = 1
  rw [isingSpin_true, isingSpin_false, mul_one, mul_neg_one, ← add_div, hnum]
  exact div_self hden

/-- Summing `isingSCALocalProb β J h q σ x s` over $s \in \mathrm{Bool}$ yields $1$. -/
theorem sum_bool_isingSCALocalProb (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (q : ℝ)
    (σ : V → Bool) (x : V) : ∑ s : Bool, isingSCALocalProb β J h q σ x s = 1 := by
  rw [Fintype.sum_bool]; exact isingSCALocalProb_true_add_false β J h q σ x
/-- Every local SCA transition probability is strictly less than $1$. -/
theorem isingSCALocalProb_lt_one (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (q : ℝ)
    (σ : V → Bool) (x : V) (s : Bool) : isingSCALocalProb β J h q σ x s < 1 := by
  have hsum := isingSCALocalProb_true_add_false β J h q σ x
  cases s <;> [linarith [isingSCALocalProb_pos β J h q σ x true];
    linarith [isingSCALocalProb_pos β J h q σ x false]]
/-- Every local SCA transition probability is at most $1$. -/
theorem isingSCALocalProb_le_one (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (q : ℝ)
    (σ : V → Bool) (x : V) (s : Bool) : isingSCALocalProb β J h q σ x s ≤ 1 :=
  (isingSCALocalProb_lt_one β J h q σ x s).le

/-- Hyperbolic-tangent formula for `isingSCALocalProb β J h q σ x true`. -/
theorem isingSCALocalProb_true_eq_tanh (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (q : ℝ)
    (σ : V → Bool) (x : V) : isingSCALocalProb β J h q σ x true =
      (1 + Real.tanh ((β / 2) * (isingCavityField J h σ x + q * isingSpin (σ x)))) / 2 := by
  let u := (β / 2) * (isingCavityField J h σ x + q * isingSpin (σ x))
  have hc : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  change Real.exp (u * isingSpin true) / (2 * Real.cosh u) = (1 + Real.tanh u) / 2
  rw [isingSpin_true, mul_one, Real.tanh_eq_sinh_div_cosh, (Real.cosh_add_sinh u).symm]
  field_simp [hc]
/-- Hyperbolic-tangent formula for `isingSCALocalProb β J h q σ x false`. -/
theorem isingSCALocalProb_false_eq_tanh (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (q : ℝ)
    (σ : V → Bool) (x : V) : isingSCALocalProb β J h q σ x false =
      (1 - Real.tanh ((β / 2) * (isingCavityField J h σ x + q * isingSpin (σ x)))) / 2 := by
  have hsum := isingSCALocalProb_true_add_false β J h q σ x
  rw [isingSCALocalProb_true_eq_tanh] at hsum; linarith

/-- Pinned SCA transition matrix $P^{\mathrm{SCA}}_{\beta, q}$ updating all vertices in parallel. -/
noncomputable def isingSCAMatrix (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ) :
    Matrix (V → Bool) (V → Bool) ℝ :=
  fun σ τ ↦ ∏ x : V, isingSCALocalProb β J h (q x) σ x (τ x)
/-- Definitional unfolding of `isingSCAMatrix`. -/
theorem isingSCAMatrix_def (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ) :
    isingSCAMatrix β J h q = fun σ τ ↦ ∏ x : V, isingSCALocalProb β J h (q x) σ x (τ x) := rfl
/-- Entrywise evaluation of `isingSCAMatrix`. -/
theorem isingSCAMatrix_apply (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ) (σ τ : V → Bool) :
    isingSCAMatrix β J h q σ τ = ∏ x : V, isingSCALocalProb β J h (q x) σ x (τ x) := rfl
/-- Every entry of `isingSCAMatrix β J h q` is strictly positive. -/
theorem isingSCAMatrix_pos (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ) (σ τ : V → Bool) :
    0 < isingSCAMatrix β J h q σ τ :=
  Finset.prod_pos fun x _ ↦ isingSCALocalProb_pos β J h (q x) σ x (τ x)
/-- Every entry of `isingSCAMatrix β J h q` is nonnegative. -/
theorem isingSCAMatrix_nonneg (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ) (σ τ : V → Bool) :
    0 ≤ isingSCAMatrix β J h q σ τ := (isingSCAMatrix_pos β J h q σ τ).le
/-- `isingSCAMatrix β J h q` is irreducible for all parameters $\beta, J, h, q$. -/
theorem isIrreducible_isingSCAMatrix (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ) :
    (isingSCAMatrix β J h q).IsIrreducible := by
  refine ⟨isingSCAMatrix_nonneg β J h q, fun σ τ ↦ ?_⟩
  let _ : Quiver (V → Bool) := toQuiver (isingSCAMatrix β J h q)
  exact ⟨Quiver.Hom.toPath (PLift.up (isingSCAMatrix_pos β J h q σ τ)), by simp⟩

/-- Pairwise SCA Hamiltonian $H^{\mathrm{SCA}}_{J, h, q}(\sigma, \tau)$. -/
noncomputable def isingSCAPairEnergy (J : Matrix V V ℝ) (h q : V → ℝ) (σ τ : V → Bool) : ℝ :=
  -(1 / 2 : ℝ) * (∑ x : V, ∑ y : V, J x y * isingSpin (σ x) * isingSpin (τ y)) +
    (1 / 2 : ℝ) * (∑ x : V, q x * (1 - isingSpin (σ x) * isingSpin (τ x))) -
    (1 / 2 : ℝ) * (∑ x : V, h x * (isingSpin (σ x) + isingSpin (τ x)))
/-- Definitional unfolding of `isingSCAPairEnergy`. -/
theorem isingSCAPairEnergy_def (J : Matrix V V ℝ) (h q : V → ℝ) (σ τ : V → Bool) :
    isingSCAPairEnergy J h q σ τ =
      -(1 / 2 : ℝ) * (∑ x : V, ∑ y : V, J x y * isingSpin (σ x) * isingSpin (τ y)) +
        (1 / 2 : ℝ) * (∑ x : V, q x * (1 - isingSpin (σ x) * isingSpin (τ x))) -
        (1 / 2 : ℝ) * (∑ x : V, h x * (isingSpin (σ x) + isingSpin (τ x))) := rfl
/-- On the diagonal $\tau = \sigma$, `isingSCAPairEnergy` coincides with `isingHamiltonian`. -/
@[simp, grind =] theorem isingSCAPairEnergy_self (J : Matrix V V ℝ) (h q : V → ℝ)
    (σ : V → Bool) : isingSCAPairEnergy J h q σ σ = isingHamiltonian J h σ := by
  rw [isingSCAPairEnergy_def, isingHamiltonian_def]
  have hpin : ∑ x : V, q x * (1 - isingSpin (σ x) * isingSpin (σ x)) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      rw [show isingSpin (σ x) * isingSpin (σ x) = 1 by simpa [sq] using isingSpin_sq (σ x),
        sub_self, mul_zero]
  have hext : (1 / 2 : ℝ) * (∑ x : V, h x * (isingSpin (σ x) + isingSpin (σ x))) =
      ∑ x : V, h x * isingSpin (σ x) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hpin, mul_zero, add_zero, hext]

/-- When $J$ is symmetric, `isingSCAPairEnergy J h q` is symmetric in $(\sigma, \tau)$. -/
theorem isingSCAPairEnergy_symm {J : Matrix V V ℝ} (h q : V → ℝ) (σ τ : V → Bool)
    (hJ : J.IsSymm) : isingSCAPairEnergy J h q σ τ = isingSCAPairEnergy J h q τ σ := by
  rw [isingSCAPairEnergy_def, isingSCAPairEnergy_def]
  have hquad : (∑ x : V, ∑ y : V, J x y * isingSpin (σ x) * isingSpin (τ y)) =
      ∑ y : V, ∑ x : V, J y x * isingSpin (τ y) * isingSpin (σ x) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by rw [hJ.apply x y]; ring
  rw [hquad,
    Finset.sum_congr rfl (fun x _ ↦ by ring : ∀ x ∈ univ,
      q x * (1 - isingSpin (σ x) * isingSpin (τ x)) =
        q x * (1 - isingSpin (τ x) * isingSpin (σ x))),
    Finset.sum_congr rfl (fun x _ ↦ by ring : ∀ x ∈ univ,
      h x * (isingSpin (σ x) + isingSpin (τ x)) = h x * (isingSpin (τ x) + isingSpin (σ x)))]

private lemma exp_neg_mul_isingSCAPairEnergy (β : ℝ) {J : Matrix V V ℝ} (h q : V → ℝ)
    (σ τ : V → Bool) (hJ : J.IsSymm) :
    Real.exp (-β * isingSCAPairEnergy J h q σ τ) =
      Real.exp (-(β / 2) * (∑ x : V, q x) + (β / 2) * (∑ x : V, h x * isingSpin (σ x))) *
        ∏ x : V, Real.exp
          ((β / 2) * (isingCavityField J h σ x + q x * isingSpin (σ x)) * isingSpin (τ x)) := by
  rw [← Real.exp_sum, ← Real.exp_add]; congr 1; rw [isingSCAPairEnergy_def]
  have hquad : (∑ x : V, ∑ y : V, J x y * isingSpin (σ x) * isingSpin (τ y)) =
      ∑ x : V, (∑ y : V, J x y * isingSpin (σ y)) * isingSpin (τ x) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun y _ ↦ by rw [hJ.apply y x]
  have hsplit : (∑ x : V,
      (β / 2) * (isingCavityField J h σ x + q x * isingSpin (σ x)) * isingSpin (τ x)) =
      (β / 2) * (∑ x : V, (∑ y : V, J x y * isingSpin (σ y)) * isingSpin (τ x)) +
        (β / 2) * (∑ x : V, h x * isingSpin (τ x)) +
        (β / 2) * (∑ x : V, q x * isingSpin (σ x) * isingSpin (τ x)) := by
    simp only [isingCavityField_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  have hpin : (∑ x : V, q x * (1 - isingSpin (σ x) * isingSpin (τ x))) =
      (∑ x : V, q x) - ∑ x : V, q x * isingSpin (σ x) * isingSpin (τ x) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun x _ ↦ by ring
  have hext : (∑ x : V, h x * (isingSpin (σ x) + isingSpin (τ x))) =
      (∑ x : V, h x * isingSpin (σ x)) + ∑ x : V, h x * isingSpin (τ x) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hquad, hsplit, hpin, hext]; ring

end PinnedSCALocal

section PinnedSCAGibbs
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `isingSCAMatrix β J h q` is a row-stochastic matrix on `V → Bool`. -/
theorem isStochasticMatrix_isingSCAMatrix (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ) :
    IsStochasticMatrix (isingSCAMatrix β J h q) := by
  refine ⟨isingSCAMatrix_nonneg β J h q, fun σ ↦ ?_⟩
  simp only [isingSCAMatrix_apply]; rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun x _ ↦ sum_bool_isingSCALocalProb β J h (q x) σ x
/-- `isingSCAMatrix β J h q` is primitive (all entries are strictly positive at step $k = 1$). -/
theorem isPrimitive_isingSCAMatrix (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ) :
    (isingSCAMatrix β J h q).IsPrimitive :=
  ⟨isingSCAMatrix_nonneg β J h q, 1, Nat.one_pos, fun σ τ ↦ by
    rw [pow_one]; exact isingSCAMatrix_pos β J h q σ τ⟩

/-- Unnormalized marginal SCA Boltzmann weight
$w^{\mathrm{SCA}}_{\beta, J, h, q}(\sigma) = \sum_\tau \exp(-\beta H^{\mathrm{SCA}}(\sigma, \tau))$.
-/
noncomputable def isingSCABoltzmannWeight (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ)
    (σ : V → Bool) : ℝ :=
  ∑ τ : V → Bool, Real.exp (-β * isingSCAPairEnergy J h q σ τ)
/-- Definitional unfolding of `isingSCABoltzmannWeight`. -/
theorem isingSCABoltzmannWeight_def (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ) (σ : V → Bool) :
    isingSCABoltzmannWeight β J h q σ =
      ∑ τ : V → Bool, Real.exp (-β * isingSCAPairEnergy J h q σ τ) := rfl
/-- Every marginal SCA Boltzmann weight is strictly positive. -/
theorem isingSCABoltzmannWeight_pos (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ) (σ : V → Bool) :
    0 < isingSCABoltzmannWeight β J h q σ :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Factorized `cosh`-product representation of `isingSCABoltzmannWeight` for symmetric $J$. -/
theorem isingSCABoltzmannWeight_eq_prod_cosh (β : ℝ) {J : Matrix V V ℝ} (h q : V → ℝ)
    (σ : V → Bool) (hJ : J.IsSymm) :
    isingSCABoltzmannWeight β J h q σ =
      Real.exp (-(β / 2) * (∑ x : V, q x) + (β / 2) * (∑ x : V, h x * isingSpin (σ x))) *
        ∏ x : V,
          (2 * Real.cosh ((β / 2) * (isingCavityField J h σ x + q x * isingSpin (σ x)))) := by
  have hprod := Fintype.prod_sum (fun (x : V) (s : Bool) ↦
    Real.exp ((β / 2) * (isingCavityField J h σ x + q x * isingSpin (σ x)) * isingSpin s))
  rw [isingSCABoltzmannWeight_def]; simp_rw [exp_neg_mul_isingSCAPairEnergy β h q σ _ hJ]
  rw [← Finset.mul_sum, ← hprod]; congr 1; refine Finset.prod_congr rfl fun x _ ↦ ?_
  rw [Fintype.sum_bool, isingSpin_true, isingSpin_false, mul_one, mul_neg_one, Real.cosh_eq]; ring
/-- Detailed-balance weight identity $w^{\mathrm{SCA}}(\sigma) P^{\mathrm{SCA}}(\sigma, \tau) =
\exp(-\beta H^{\mathrm{SCA}}(\sigma, \tau))$ for symmetric $J$. -/
theorem isingSCABoltzmannWeight_mul_isingSCAMatrix (β : ℝ) {J : Matrix V V ℝ} (h q : V → ℝ)
    (σ τ : V → Bool) (hJ : J.IsSymm) :
    isingSCABoltzmannWeight β J h q σ * isingSCAMatrix β J h q σ τ =
      Real.exp (-β * isingSCAPairEnergy J h q σ τ) := by
  rw [isingSCABoltzmannWeight_eq_prod_cosh β h q σ hJ, isingSCAMatrix_apply, mul_assoc,
    ← Finset.prod_mul_distrib, exp_neg_mul_isingSCAPairEnergy β h q σ τ hJ]
  exact congrArg _ (Finset.prod_congr rfl fun x _ ↦ by
    rw [isingSCALocalProb_def]; exact mul_div_cancel₀ _ (mul_pos zero_lt_two (Real.cosh_pos _)).ne')

/-- Partition function $Z^{\mathrm{SCA}} = \sum_\sigma w^{\mathrm{SCA}}(\sigma)$ of the SCA law. -/
noncomputable def isingSCAPartition (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ) : ℝ :=
  ∑ σ : V → Bool, isingSCABoltzmannWeight β J h q σ
/-- Definitional unfolding of `isingSCAPartition`. -/
theorem isingSCAPartition_def (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ) :
    isingSCAPartition β J h q = ∑ σ : V → Bool, isingSCABoltzmannWeight β J h q σ := rfl
/-- The SCA partition function `isingSCAPartition β J h q` is strictly positive. -/
theorem isingSCAPartition_pos (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ) :
    0 < isingSCAPartition β J h q :=
  Finset.sum_pos (fun σ _ ↦ isingSCABoltzmannWeight_pos β J h q σ) Finset.univ_nonempty
/-- Normalized equilibrium probability distribution $\pi^{\mathrm{SCA}}_{\beta, q}(\sigma) =
w^{\mathrm{SCA}}(\sigma) / Z^{\mathrm{SCA}}$ of the pinned SCA chain. -/
noncomputable def isingSCAGibbsVec (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ) (σ : V → Bool) : ℝ :=
  isingSCABoltzmannWeight β J h q σ / isingSCAPartition β J h q
/-- Definitional unfolding of `isingSCAGibbsVec`. -/
theorem isingSCAGibbsVec_def (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ) (σ : V → Bool) :
    isingSCAGibbsVec β J h q σ =
      isingSCABoltzmannWeight β J h q σ / isingSCAPartition β J h q := rfl
/-- Every coordinate of `isingSCAGibbsVec β J h q` is strictly positive. -/
theorem isingSCAGibbsVec_pos (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ) (σ : V → Bool) :
    0 < isingSCAGibbsVec β J h q σ :=
  div_pos (isingSCABoltzmannWeight_pos β J h q σ) (isingSCAPartition_pos β J h q)
/-- Every coordinate of `isingSCAGibbsVec β J h q` is nonnegative. -/
theorem isingSCAGibbsVec_nonneg (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ) (σ : V → Bool) :
    0 ≤ isingSCAGibbsVec β J h q σ := (isingSCAGibbsVec_pos β J h q σ).le
/-- `isingSCAGibbsVec β J h q` is a probability distribution on `V → Bool`. -/
theorem isProbDist_isingSCAGibbsVec (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ) :
    IsProbDist (isingSCAGibbsVec β J h q) := by
  refine isProbDist_iff.mpr ⟨isingSCAGibbsVec_nonneg β J h q, ?_⟩
  simp only [isingSCAGibbsVec_def, ← Finset.sum_div, ← isingSCAPartition_def]
  exact div_self (isingSCAPartition_pos β J h q).ne'
/-- When $J$ is symmetric, `isingSCAGibbsVec β J h q` is reversible for `isingSCAMatrix`. -/
theorem isReversibleMeasure_isingSCAMatrix (β : ℝ) {J : Matrix V V ℝ} (h q : V → ℝ)
    (hJ : J.IsSymm) : IsReversibleMeasure (isingSCAMatrix β J h q) (isingSCAGibbsVec β J h q) := by
  rw [isReversibleMeasure_iff]; intro σ τ
  rw [isingSCAGibbsVec_def, isingSCAGibbsVec_def, div_mul_eq_mul_div, div_mul_eq_mul_div,
    isingSCABoltzmannWeight_mul_isingSCAMatrix β h q σ τ hJ,
    isingSCABoltzmannWeight_mul_isingSCAMatrix β h q τ σ hJ, isingSCAPairEnergy_symm h q σ τ hJ]
/-- When $J$ is symmetric, `isingSCAGibbsVec β J h q` is stationary for `isingSCAMatrix`. -/
theorem isStationaryMeasure_isingSCAMatrix (β : ℝ) {J : Matrix V V ℝ} (h q : V → ℝ)
    (hJ : J.IsSymm) : IsStationaryMeasure (isingSCAMatrix β J h q) (isingSCAGibbsVec β J h q) :=
  (isReversibleMeasure_isingSCAMatrix β h q hJ).isStationaryMeasure
    (isStochasticMatrix_isingSCAMatrix β J h q)
/-- For symmetric $J$, `isingSCAGibbsVec β J h q` is the unique stationary probability distribution
of `isingSCAMatrix β J h q`. -/
theorem eq_isingSCAGibbsVec {β : ℝ} {J : Matrix V V ℝ} {h q : V → ℝ} (hJ : J.IsSymm)
    {π : (V → Bool) → ℝ} (hstat : IsStationaryMeasure (isingSCAMatrix β J h q) π)
    (hprob : IsProbDist π) : π = isingSCAGibbsVec β J h q :=
  eq_of_isIrreducible_isStationaryMeasure_isProbDist (isIrreducible_isingSCAMatrix β J h q) hstat
    hprob (isStationaryMeasure_isingSCAMatrix β h q hJ) (isProbDist_isingSCAGibbsVec β J h q)
end PinnedSCAGibbs

/-! ### 2. $\varepsilon$-SCA flip probability, transition matrix, and stationary distribution -/

section EpsSCALocal
variable {V : Type*} [Fintype V]

/-- Unpinned single-spin flip probability $p_x(\sigma) = \frac{\exp(-(\beta / 2) \tilde h_x(\sigma)
s(\sigma_x))}{2 \cosh((\beta / 2) \tilde h_x(\sigma))}$ used in the $\varepsilon$-SCA rule. -/
noncomputable def isingEpsFlipProb (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    (σ : V → Bool) (x : V) : ℝ :=
  Real.exp (-(β / 2) * isingCavityField J h σ x * isingSpin (σ x)) /
    (2 * Real.cosh ((β / 2) * isingCavityField J h σ x))
/-- Definitional unfolding of `isingEpsFlipProb`. -/
theorem isingEpsFlipProb_def (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (σ : V → Bool) (x : V) :
    isingEpsFlipProb β J h σ x =
      Real.exp (-(β / 2) * isingCavityField J h σ x * isingSpin (σ x)) /
        (2 * Real.cosh ((β / 2) * isingCavityField J h σ x)) := rfl
/-- $p_x(\sigma)$ equals the unpinned ($q = 0$) local SCA probability of flipping to $!\sigma_x$. -/
theorem isingEpsFlipProb_eq_isingSCALocalProb_not (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    (σ : V → Bool) (x : V) : isingEpsFlipProb β J h σ x = isingSCALocalProb β J h 0 σ x (!σ x) := by
  rw [isingEpsFlipProb_def, isingSCALocalProb_def, isingSpin_not, zero_mul, add_zero]
  congr 2; ring
/-- Every single-site flip probability `isingEpsFlipProb β J h σ x` is strictly positive. -/
theorem isingEpsFlipProb_pos (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (σ : V → Bool) (x : V) :
    0 < isingEpsFlipProb β J h σ x :=
  isingEpsFlipProb_eq_isingSCALocalProb_not β J h σ x ▸ isingSCALocalProb_pos β J h 0 σ x (!σ x)
/-- Every single-site flip probability `isingEpsFlipProb β J h σ x` is strictly less than $1$. -/
theorem isingEpsFlipProb_lt_one (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (σ : V → Bool) (x : V) :
    isingEpsFlipProb β J h σ x < 1 :=
  isingEpsFlipProb_eq_isingSCALocalProb_not β J h σ x ▸ isingSCALocalProb_lt_one β J h 0 σ x (!σ x)
/-- Transition matrix $P_{\beta, \varepsilon}$ of the $\varepsilon$-SCA chain, multiplying
$\varepsilon p_x(\sigma)$ on flipped sites and $1 - \varepsilon p_y(\sigma)$ on unflipped sites. -/
noncomputable def isingEpsSCAMatrix (β ε : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) :
    Matrix (V → Bool) (V → Bool) ℝ :=
  fun σ τ ↦
    (∏ x ∈ Finset.univ.filter (fun x ↦ τ x = !σ x), (ε * isingEpsFlipProb β J h σ x)) *
      (∏ y ∈ Finset.univ.filter (fun y ↦ τ y = σ y), (1 - ε * isingEpsFlipProb β J h σ y))
/-- Definitional unfolding of `isingEpsSCAMatrix`. -/
theorem isingEpsSCAMatrix_def (β ε : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) :
    isingEpsSCAMatrix β ε J h = fun σ τ ↦
      (∏ x ∈ Finset.univ.filter (fun x ↦ τ x = !σ x), (ε * isingEpsFlipProb β J h σ x)) *
        (∏ y ∈ Finset.univ.filter (fun y ↦ τ y = σ y),
          (1 - ε * isingEpsFlipProb β J h σ y)) := rfl
/-- Entrywise evaluation of `isingEpsSCAMatrix`. -/
theorem isingEpsSCAMatrix_apply (β ε : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (σ τ : V → Bool) :
    isingEpsSCAMatrix β ε J h σ τ =
      (∏ x ∈ Finset.univ.filter (fun x ↦ τ x = !σ x), (ε * isingEpsFlipProb β J h σ x)) *
        (∏ y ∈ Finset.univ.filter (fun y ↦ τ y = σ y),
          (1 - ε * isingEpsFlipProb β J h σ y)) := rfl
/-- Local single-vertex $\varepsilon$-SCA transition probability
$\tilde p_{x, \varepsilon}(s \mid \sigma) = (1 - \varepsilon)\delta_{\sigma_x, s} +
\varepsilon p_{x, 0}(s \mid \sigma)$. -/
noncomputable def isingEpsSCALocalProb (β ε : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    (σ : V → Bool) (x : V) (s : Bool) : ℝ :=
  (1 - ε) * (if σ x = s then 1 else 0) + ε * isingSCALocalProb β J h 0 σ x s
/-- Definitional unfolding of `isingEpsSCALocalProb`. -/
theorem isingEpsSCALocalProb_def (β ε : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    (σ : V → Bool) (x : V) (s : Bool) : isingEpsSCALocalProb β ε J h σ x s =
      (1 - ε) * (if σ x = s then 1 else 0) + ε * isingSCALocalProb β J h 0 σ x s := rfl
/-- Hyperbolic-tangent formula for `isingEpsSCALocalProb β ε J h σ x true`. -/
theorem isingEpsSCALocalProb_true_eq_tanh (β ε : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    (σ : V → Bool) (x : V) : isingEpsSCALocalProb β ε J h σ x true =
      (1 - ε) * (if σ x = true then 1 else 0) +
        ε * ((1 + Real.tanh ((β / 2) * isingCavityField J h σ x)) / 2) := by
  rw [isingEpsSCALocalProb_def, isingSCALocalProb_true_eq_tanh, zero_mul, add_zero]
/-- The local $\varepsilon$-SCA probabilities at `true` and `false` sum to $1$. -/
theorem isingEpsSCALocalProb_true_add_false (β ε : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    (σ : V → Bool) (x : V) :
    isingEpsSCALocalProb β ε J h σ x true + isingEpsSCALocalProb β ε J h σ x false = 1 := by
  have hsca := isingSCALocalProb_true_add_false β J h 0 σ x
  rw [isingEpsSCALocalProb_def, isingEpsSCALocalProb_def]
  cases σ x <;> simp <;> linear_combination ε * hsca
/-- Summing `isingEpsSCALocalProb β ε J h σ x s` over $s \in \mathrm{Bool}$ yields $1$. -/
theorem sum_bool_isingEpsSCALocalProb (β ε : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    (σ : V → Bool) (x : V) : ∑ s : Bool, isingEpsSCALocalProb β ε J h σ x s = 1 := by
  rw [Fintype.sum_bool]; exact isingEpsSCALocalProb_true_add_false β ε J h σ x
/-- For $\varepsilon \in [0, 1]$, `isingEpsSCALocalProb β ε J h σ x s` is nonnegative. -/
theorem isingEpsSCALocalProb_nonneg (β : ℝ) {ε : ℝ} (J : Matrix V V ℝ) (h : V → ℝ)
    (σ : V → Bool) (x : V) (s : Bool) (hε : ε ∈ Set.Icc 0 1) :
    0 ≤ isingEpsSCALocalProb β ε J h σ x s := by
  rw [isingEpsSCALocalProb_def]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hε.2) (by split_ifs <;> norm_num))
    (mul_nonneg hε.1 (isingSCALocalProb_nonneg β J h 0 σ x s))
/-- For $\varepsilon \in (0, 1]$, `isingEpsSCALocalProb β ε J h σ x s` is strictly positive. -/
theorem isingEpsSCALocalProb_pos (β : ℝ) {ε : ℝ} (J : Matrix V V ℝ) (h : V → ℝ)
    (σ : V → Bool) (x : V) (s : Bool) (hε : ε ∈ Set.Ioc 0 1) :
    0 < isingEpsSCALocalProb β ε J h σ x s := by
  rw [isingEpsSCALocalProb_def]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hε.2) (by split_ifs <;> norm_num))
    (mul_pos hε.1 (isingSCALocalProb_pos β J h 0 σ x s))

/-- Product factorization of `isingEpsSCAMatrix` in terms of `isingEpsSCALocalProb`. -/
theorem isingEpsSCAMatrix_eq_prod_local (β ε : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    (σ τ : V → Bool) :
    isingEpsSCAMatrix β ε J h σ τ = ∏ x : V, isingEpsSCALocalProb β ε J h σ x (τ x) := by
  rw [isingEpsSCAMatrix_apply, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun x : V ↦ τ x = !σ x) (fun x ↦ isingEpsSCALocalProb β ε J h σ x (τ x))]
  have hflip : ∏ x ∈ Finset.univ.filter (fun x : V ↦ τ x = !σ x), (ε * isingEpsFlipProb β J h σ x) =
      ∏ x ∈ Finset.univ.filter (fun x : V ↦ τ x = !σ x), isingEpsSCALocalProb β ε J h σ x (τ x) :=
    Finset.prod_congr rfl fun x hx ↦ by
      have htx : τ x = !σ x := (Finset.mem_filter.mp hx).2
      have hne : σ x ≠ τ x := by rw [htx]; cases σ x <;> decide
      rw [isingEpsSCALocalProb_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne, mul_zero,
        zero_add, htx, isingEpsFlipProb_eq_isingSCALocalProb_not]
  have hstay_set : Finset.univ.filter (fun y : V ↦ τ y = σ y) =
      Finset.univ.filter (fun y : V ↦ ¬ τ y = !σ y) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases τ y <;> cases σ y <;> decide
  have hstay : ∏ y ∈ Finset.univ.filter (fun y : V ↦ τ y = σ y),
        (1 - ε * isingEpsFlipProb β J h σ y) =
      ∏ y ∈ Finset.univ.filter (fun y : V ↦ ¬ τ y = !σ y),
        isingEpsSCALocalProb β ε J h σ y (τ y) := by
    rw [hstay_set]; refine Finset.prod_congr rfl fun y hy ↦ ?_
    have hty : τ y = σ y := by
      have hnot := (Finset.mem_filter.mp hy).2; cases h1 : τ y <;> cases h2 : σ y <;> simp_all
    have hsum := isingSCALocalProb_true_add_false β J h 0 σ y
    have hcomp : isingSCALocalProb β J h 0 σ y (σ y) = 1 - isingEpsFlipProb β J h σ y := by
      rw [isingEpsFlipProb_eq_isingSCALocalProb_not]; cases σ y <;> simp <;> linarith
    simp only [isingEpsSCALocalProb_def, hty, ↓reduceIte, mul_one, hcomp]; ring
  rw [hflip, hstay]

/-- At $\varepsilon = 1$, the $\varepsilon$-SCA transition matrix coincides with the unpinned
($q = 0$) SCA transition matrix. -/
@[simp] theorem isingEpsSCAMatrix_one (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) :
    isingEpsSCAMatrix β 1 J h = isingSCAMatrix β J h 0 := by
  ext σ τ; rw [isingEpsSCAMatrix_eq_prod_local, isingSCAMatrix_apply]
  exact Finset.prod_congr rfl fun x _ ↦ by simp [isingEpsSCALocalProb_def]
/-- At $\varepsilon = 0$, the $\varepsilon$-SCA transition matrix reduces to the identity matrix. -/
@[simp] theorem isingEpsSCAMatrix_zero (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) :
    isingEpsSCAMatrix β 0 J h = 1 := by
  classical
  ext σ τ; rw [isingEpsSCAMatrix_eq_prod_local, Matrix.one_apply]
  by_cases hst : σ = τ
  · subst hst; simp [isingEpsSCALocalProb_def]
  · simp only [hst, ↓reduceIte]; obtain ⟨x, hx⟩ := Function.ne_iff.mp hst
    exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [isingEpsSCALocalProb_def, hx])
/-- For $\varepsilon \in (0, 1]$, every entry of `isingEpsSCAMatrix β ε J h` is strictly
positive. -/
theorem isingEpsSCAMatrix_pos (β : ℝ) {ε : ℝ} (J : Matrix V V ℝ) (h : V → ℝ) (σ τ : V → Bool)
    (hε : ε ∈ Set.Ioc 0 1) : 0 < isingEpsSCAMatrix β ε J h σ τ := by
  rw [isingEpsSCAMatrix_eq_prod_local]
  exact Finset.prod_pos fun x _ ↦ isingEpsSCALocalProb_pos β J h σ x (τ x) hε
/-- For $\varepsilon \in [0, 1]$, every entry of `isingEpsSCAMatrix β ε J h` is nonnegative. -/
theorem isingEpsSCAMatrix_nonneg (β : ℝ) {ε : ℝ} (J : Matrix V V ℝ) (h : V → ℝ) (σ τ : V → Bool)
    (hε : ε ∈ Set.Icc 0 1) : 0 ≤ isingEpsSCAMatrix β ε J h σ τ := by
  rw [isingEpsSCAMatrix_eq_prod_local]
  exact Finset.prod_nonneg fun x _ ↦ isingEpsSCALocalProb_nonneg β J h σ x (τ x) hε
/-- For $\varepsilon \in (0, 1]$, `isingEpsSCAMatrix β ε J h` is irreducible. -/
theorem isIrreducible_isingEpsSCAMatrix (β : ℝ) {ε : ℝ} (J : Matrix V V ℝ) (h : V → ℝ)
    (hε : ε ∈ Set.Ioc 0 1) : (isingEpsSCAMatrix β ε J h).IsIrreducible := by
  refine ⟨fun σ τ ↦ (isingEpsSCAMatrix_pos β J h σ τ hε).le, fun σ τ ↦ ?_⟩
  let _ : Quiver (V → Bool) := toQuiver (isingEpsSCAMatrix β ε J h)
  exact ⟨Quiver.Hom.toPath (PLift.up (isingEpsSCAMatrix_pos β J h σ τ hε)), by simp⟩

end EpsSCALocal

section EpsSCAStationary
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Relation between `isingEpsFlipProb` and `isingGlauberFlipRate`: for symmetric $J$ with
$J_{x, x} = 0$, $p_x(\sigma)$ at inverse temperature $\beta$ equals the heat-bath Glauber flip rate
`isingGlauberFlipRate (β / 2) J h σ x` at inverse temperature $\beta / 2$. -/
theorem isingEpsFlipProb_eq_isingGlauberFlipRate (β : ℝ) {J : Matrix V V ℝ} (h : V → ℝ)
    (σ : V → Bool) {x : V} (hJ : J.IsSymm) (hxx : J x x = 0) :
    isingEpsFlipProb β J h σ x = isingGlauberFlipRate (β / 2) J h σ x := by
  let u := (β / 2) * isingCavityField J h σ x
  let E := isingHamiltonian J h σ
  have hflip : isingHamiltonian J h (isingFlipSite σ x) =
      E + 2 * isingCavityField J h σ x * isingSpin (σ x) := by
    linarith [isingHamiltonian_isingFlipSite_sub h σ hJ hxx]
  rw [isingGlauberFlipRate_def, isingBoltzmannWeight_def, isingBoltzmannWeight_def, hflip,
    isingEpsFlipProb_def]
  have hw1 : Real.exp (-(β / 2) * E) =
      Real.exp (-(β / 2) * E - u * isingSpin (σ x)) * Real.exp (u * isingSpin (σ x)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hw2 : Real.exp (-(β / 2) * (E + 2 * isingCavityField J h σ x * isingSpin (σ x))) =
      Real.exp (-(β / 2) * E - u * isingSpin (σ x)) * Real.exp (-u * isingSpin (σ x)) := by
    rw [← Real.exp_add]; congr 1; dsimp only [u]; ring
  have hcosh : Real.exp (u * isingSpin (σ x)) + Real.exp (-u * isingSpin (σ x)) = 2 * Real.cosh u :=
    by rw [Real.cosh_eq]; cases σ x <;> simp <;> ring
  rw [hw1, hw2, ← mul_add, hcosh,
    mul_div_mul_left _ _ (Real.exp_ne_zero (-(β / 2) * E - u * isingSpin (σ x)))]
  congr 2; dsimp only [u]; ring

/-- For $\varepsilon \in [0, 1]$, `isingEpsSCAMatrix β ε J h` is row-stochastic on `V → Bool`. -/
theorem isStochasticMatrix_isingEpsSCAMatrix (β : ℝ) {ε : ℝ} (J : Matrix V V ℝ) (h : V → ℝ)
    (hε : ε ∈ Set.Icc 0 1) : IsStochasticMatrix (isingEpsSCAMatrix β ε J h) := by
  refine ⟨fun σ τ ↦ isingEpsSCAMatrix_nonneg β J h σ τ hε, fun σ ↦ ?_⟩
  simp_rw [isingEpsSCAMatrix_eq_prod_local]; rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun x _ ↦ sum_bool_isingEpsSCALocalProb β ε J h σ x
/-- For $\varepsilon \in (0, 1]$, `isingEpsSCAMatrix β ε J h` is primitive. -/
theorem isPrimitive_isingEpsSCAMatrix (β : ℝ) {ε : ℝ} (J : Matrix V V ℝ) (h : V → ℝ)
    (hε : ε ∈ Set.Ioc 0 1) : (isingEpsSCAMatrix β ε J h).IsPrimitive :=
  ⟨fun σ τ ↦ (isingEpsSCAMatrix_pos β J h σ τ hε).le, 1, Nat.one_pos, fun σ τ ↦ by
    rw [pow_one]; exact isingEpsSCAMatrix_pos β J h σ τ hε⟩
/-- Stationary probability vector of `isingEpsSCAMatrix β ε J h` via `treeWeightSum`. -/
noncomputable def isingEpsSCAStationaryVec (β ε : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) :
    (V → Bool) → ℝ := fun σ ↦ treeWeightSum (isingEpsSCAMatrix β ε J h) σ /
      ∑ τ : V → Bool, treeWeightSum (isingEpsSCAMatrix β ε J h) τ
/-- Definitional unfolding of `isingEpsSCAStationaryVec`. -/
theorem isingEpsSCAStationaryVec_def (β ε : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) :
    isingEpsSCAStationaryVec β ε J h = fun σ ↦ treeWeightSum (isingEpsSCAMatrix β ε J h) σ /
      ∑ τ : V → Bool, treeWeightSum (isingEpsSCAMatrix β ε J h) τ := rfl
/-- For $\varepsilon \in (0, 1]$, `isingEpsSCAStationaryVec β ε J h` is a probability vector. -/
theorem isProbDist_isingEpsSCAStationaryVec (β : ℝ) {ε : ℝ} (J : Matrix V V ℝ) (h : V → ℝ)
    (hε : ε ∈ Set.Ioc 0 1) : IsProbDist (isingEpsSCAStationaryVec β ε J h) := by
  have hirr := isIrreducible_isingEpsSCAMatrix β J h hε
  have hZpos : 0 < ∑ τ : V → Bool, treeWeightSum (isingEpsSCAMatrix β ε J h) τ :=
    Finset.sum_pos (fun τ _ ↦ treeWeightSum_pos_of_isIrreducible hirr τ) Finset.univ_nonempty
  refine isProbDist_iff.mpr ⟨fun σ ↦ div_nonneg
    (treeWeightSum_pos_of_isIrreducible hirr σ).le hZpos.le, ?_⟩
  rw [isingEpsSCAStationaryVec_def]; simp only [← Finset.sum_div]; exact div_self hZpos.ne'
/-- For $\varepsilon \in (0, 1]$, `isingEpsSCAStationaryVec` is stationary for `isingEpsSCAMatrix`.
-/
theorem isStationaryMeasure_isingEpsSCAStationaryVec (β : ℝ) {ε : ℝ} (J : Matrix V V ℝ)
    (h : V → ℝ) (hε : ε ∈ Set.Ioc 0 1) :
    IsStationaryMeasure (isingEpsSCAMatrix β ε J h) (isingEpsSCAStationaryVec β ε J h) := by
  let P := isingEpsSCAMatrix β ε J h; let Z := ∑ τ : V → Bool, treeWeightSum P τ
  have hst := isStochasticMatrix_isingEpsSCAMatrix β J h ⟨hε.1.le, hε.2⟩
  have hsmul : isingEpsSCAStationaryVec β ε J h = Z⁻¹ • treeWeightSum P := by
    ext σ; simp [isingEpsSCAStationaryVec_def, P, Z, div_eq_inv_mul]
  rw [isStationaryMeasure_iff, hsmul, Matrix.smul_vecMul,
    (isStationaryMeasure_iff P (treeWeightSum P)).mp (isStationaryMeasure_treeWeightSum hst)]
/-- Uniqueness of `isingEpsSCAStationaryVec` for $\varepsilon \in (0, 1]$. -/
theorem eq_isingEpsSCAStationaryVec {β ε : ℝ} {J : Matrix V V ℝ} {h : V → ℝ}
    (hε : ε ∈ Set.Ioc 0 1) {π : (V → Bool) → ℝ}
    (hstat : IsStationaryMeasure (isingEpsSCAMatrix β ε J h) π) (hprob : IsProbDist π) :
    π = isingEpsSCAStationaryVec β ε J h :=
  eq_of_isIrreducible_isStationaryMeasure_isProbDist (isIrreducible_isingEpsSCAMatrix β J h hε)
    hstat hprob (isStationaryMeasure_isingEpsSCAStationaryVec β J h hε)
    (isProbDist_isingEpsSCAStationaryVec β J h hε)
/-- At $\varepsilon = 1$ with symmetric $J$, `isingEpsSCAStationaryVec β 1 J h` equals
`isingSCAGibbsVec β J h 0`. -/
theorem isingEpsSCAStationaryVec_one_eq_isingSCAGibbsVec (β : ℝ) {J : Matrix V V ℝ} (h : V → ℝ)
    (hJ : J.IsSymm) : isingEpsSCAStationaryVec β 1 J h = isingSCAGibbsVec β J h 0 := by
  have hstat : IsStationaryMeasure (isingEpsSCAMatrix β 1 J h) (isingSCAGibbsVec β J h 0) := by
    rw [isingEpsSCAMatrix_one]; exact isStationaryMeasure_isingSCAMatrix β h 0 hJ
  exact (eq_isingEpsSCAStationaryVec ⟨zero_lt_one, le_rfl⟩ hstat
    (isProbDist_isingSCAGibbsVec β J h 0)).symm
end EpsSCAStationary

end Papers.arxiv_2211_06809
