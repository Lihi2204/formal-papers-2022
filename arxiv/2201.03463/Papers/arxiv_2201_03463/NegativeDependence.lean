module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Salez, "Universality of cutoff for
   exclusion with reservoirs", arXiv:2201.03463, https://arxiv.org/abs/2201.03463, DOI:
   https://doi.org/10.1214/22-aop1600. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_03463.GraphicalCoupling

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Negative Dependence Preservation and Single-Site Marginals

Formalizes Section 3.2 (`\label{sec:SR}`, Lemma 13 `\label{lm:ND}`, and Lemma 14 `\label{reuse}`)
of Justin Salez, *Universality of cutoff for exclusion with reservoirs* (`arXiv:2201.03463`,
`draft.tex`, lines 560–656):

1. **Elementary generators and explicit semigroups**:
   - Single-site creation/annihilation `setSiteGenerator i b` with
     `exp(t • setSiteGenerator i b) = e^{-t} I + (1 - e^{-t}) S_{i,b}`, preserving `IsNegDep`
     (`isNegDepPreserving_setSiteGenerator`).
   - Pairwise exchange `swapSiteGenerator i j` with
     `exp(t • swapSiteGenerator i j) = (1 - θ_t) I + θ_t W_{i,j}` where
     `θ_t = (1 - e^{-2 t}) / 2`, preserving `IsNegDep` (`isNegDepPreserving_swapSiteGenerator`).
2. **Lie–Trotter closure and Lemma 13 (`\label{lm:ND}`)**:
   - `IsNegDepPreserving` closure under nonnegative scaling (`smul`), finite sums (`add`, `sum`) via
     `Matrix.tvDistVec_lieTrotter_pow_le` and `IsNegDep.of_tendsto_tvDistVec`.
   - Decomposition `exclGenerator_eq_sum` of `exclGenerator G ρ` into nonnegative combinations of
     elementary swap and reset generators, yielding `isNegDep_vecMul_exclSemigroup` (Lemma 13) and
     `isNegDep_zMarginal_noiseLaw`.
3. **Single-site marginals ODE (Lemma 14 `\label{reuse}`)**:
   - `exclGenerator_mulVec_coordReal`: `(L (coordReal i)) x = (Δ (x - ρ))_i`.
   - `hasDerivAt_meanBoolVec_vecMul_exclSemigroup`:
     $\frac{\mathrm{d}}{\mathrm{d}t}\mathbb{E}[X(t)] = \Delta (\mathbb{E}[X(t)] - \rho)$.
   - `meanNoiseVec_noiseLaw_eq_survivalVec`: $\mathbb{E}[Z(t)] = e^{t \Delta} \mathbf{1} = z(t)$.

## Main declarations

- `setSiteMat`, `setSiteGenerator`, `exp_smul_setSiteGenerator`, `swapSiteMat`,
  `swapSiteGenerator`, `exp_smul_swapSiteGenerator`.
- `IsNegDepPreserving`, `isNegDepPreserving_setSiteGenerator`,
  `isNegDepPreserving_swapSiteGenerator`, `IsNegDepPreserving.smul`, `IsNegDepPreserving.add`,
  `exclGenerator_eq_sum`, `isNegDepPreserving_exclGenerator`, `isNegDep_vecMul_exclSemigroup`,
  `isNegDep_exclTransition`, `isNegDep_zMarginal_noiseLaw`.
- `exclGenerator_mulVec_coordReal`, `hasDerivAt_meanBoolVec_vecMul_exclSemigroup`,
  `meanBoolVec_exclTransition_zero_const_true`, `meanNoiseVec_noiseLaw_eq_survivalVec`.

## Source correspondence

- `draft.tex` (`arXiv:2201.03463`):
  - Section 3.2 (`lines 560–639`, Lemma 13 `\label{lm:ND}`): `setSiteGenerator`,
    `swapSiteGenerator`, `IsNegDepPreserving`, `isNegDepPreserving_setSiteGenerator`,
    `isNegDepPreserving_swapSiteGenerator`, `IsNegDepPreserving.add`, `exclGenerator_eq_sum`,
    `isNegDep_vecMul_exclSemigroup`, `isNegDep_zMarginal_noiseLaw`.
  - Section 3.2 (`lines 640–656`, Lemma 14 `\label{reuse}`): `exclGenerator_mulVec_coordReal`,
    `hasDerivAt_meanBoolVec_vecMul_exclSemigroup`, `meanBoolVec_exclTransition_zero_const_true`,
    `meanNoiseVec_noiseLaw_eq_survivalVec`.
-/

@[expose] public section

namespace Papers.arxiv_2201_03463

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Operator NNReal ENNReal Topology
open Filter Finset ProbabilityTheory

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### 1. Elementary generators and closed-form semigroups -/

section ElementaryGenerators

/-- Deterministic reset stochastic matrix `S_{i, b}` mapping `x ↦ setCfg i b x`. -/
def setSiteMat (i : V) (b : Bool) : Matrix (V → Bool) (V → Bool) ℝ :=
  Matrix.of fun x y ↦ if setCfg i b x = y then 1 else 0

/-- Elementary single-site creation (`b = true`) or annihilation (`b = false`) generator
`(L_{i,b} f)(x) = f(x^{i, b}) - f(x)`. -/
def setSiteGenerator (i : V) (b : Bool) : Matrix (V → Bool) (V → Bool) ℝ :=
  setSiteMat i b - 1

/-- Definitional expansion of `setSiteGenerator`. -/
theorem setSiteGenerator_def (i : V) (b : Bool) :
    setSiteGenerator i b = setSiteMat i b - 1 := rfl

/-- `setSiteGenerator i b` is a Markov generator. -/
theorem isMarkovGenerator_setSiteGenerator (i : V) (b : Bool) :
    (setSiteGenerator i b).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine ⟨fun x y hxy ↦ ?_, fun x ↦ ?_⟩
  · simp only [setSiteGenerator_def, Matrix.sub_apply, setSiteMat, Matrix.of_apply,
      Matrix.one_apply, hxy, ↓reduceIte, sub_zero]
    split_ifs <;> norm_num
  · simp only [setSiteGenerator_def, Matrix.sub_apply, setSiteMat, Matrix.of_apply,
      Matrix.one_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      sub_self]

/-- Idempotence `setSiteMat i b * setSiteMat i b = setSiteMat i b`. -/
theorem setSiteMat_mul_self (i : V) (b : Bool) :
    setSiteMat i b * setSiteMat i b = setSiteMat i b := by
  ext x y
  simp only [Matrix.mul_apply, setSiteMat, Matrix.of_apply]
  have hterm (z : V → Bool) :
      (if setCfg i b x = z then (1 : ℝ) else 0) * (if setCfg i b z = y then 1 else 0) =
        if z = setCfg i b x then (if setCfg i b (setCfg i b x) = y then 1 else 0) else 0 := by
    by_cases hz : setCfg i b x = z
    · subst hz; simp
    · simp [hz, Ne.symm hz]
  simp_rw [hterm, setCfg_idem]
  simp

/-- Action of `setSiteMat i b` on observables `f`. -/
theorem setSiteMat_mulVec_apply (i : V) (b : Bool) (f : (V → Bool) → ℝ) (x : V → Bool) :
    (setSiteMat i b *ᵥ f) x = f (setCfg i b x) := by
  simp only [Matrix.mulVec, dotProduct, setSiteMat, Matrix.of_apply]
  have hterm (y : V → Bool) :
      (if setCfg i b x = y then (1 : ℝ) else 0) * f y =
        if y = setCfg i b x then f (setCfg i b x) else 0 := by
    by_cases h : setCfg i b x = y
    · subst h; simp
    · simp [h, Ne.symm h]
  simp_rw [hterm]; simp

/-- Closed-form matrix exponential of the elementary reset generator:
`exp(t • setSiteGenerator i b) = Real.exp (-t) • 1 + (1 - Real.exp (-t)) • setSiteMat i b`. -/
theorem exp_smul_setSiteGenerator (i : V) (b : Bool) (t : ℝ) :
    NormedSpace.exp (t • setSiteGenerator i b) =
      Real.exp (-t) • (1 : Matrix (V → Bool) (V → Bool) ℝ) +
        (1 - Real.exp (-t)) • setSiteMat i b := by
  let Q := setSiteGenerator i b
  let F : ℝ → Matrix (V → Bool) (V → Bool) ℝ := fun u ↦
    Real.exp (-u) • (1 : Matrix (V → Bool) (V → Bool) ℝ) +
      (1 - Real.exp (-u)) • setSiteMat i b
  let W : ℝ → Matrix (V → Bool) (V → Bool) ℝ := fun u ↦
    NormedSpace.exp (u • (-Q)) * F u
  have hQ_mul : Q * setSiteMat i b = 0 := by
    dsimp only [Q]
    rw [setSiteGenerator_def, sub_mul, setSiteMat_mul_self, Matrix.one_mul, sub_self]
  have hF_deriv (u : ℝ) : HasDerivAt F (Q * F u) u := by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-u)) u := by
      simpa using (hasDerivAt_id' u).neg.exp
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s)) (Real.exp (-u)) u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub h1
    have hF' : HasDerivAt F
        ((-Real.exp (-u)) • (1 : Matrix (V → Bool) (V → Bool) ℝ) +
          Real.exp (-u) • setSiteMat i b) u :=
      (h1.smul_const (1 : Matrix (V → Bool) (V → Bool) ℝ)).add (h2.smul_const (setSiteMat i b))
    have heq : Q * F u = (-Real.exp (-u)) • (1 : Matrix (V → Bool) (V → Bool) ℝ) +
        Real.exp (-u) • setSiteMat i b := by
      dsimp only [F]
      rw [mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, hQ_mul, smul_zero, add_zero]
      dsimp only [Q]
      rw [setSiteGenerator_def, smul_sub, neg_smul, sub_eq_add_neg, add_comm]
    exact heq ▸ hF'
  have hW_deriv (u : ℝ) : HasDerivAt W 0 u := by
    have hd := (Matrix.hasDerivAt_exp_smul (-Q) u).fun_mul (hF_deriv u)
    have hzero : (NormedSpace.exp (u • (-Q)) * (-Q)) * F u +
        NormedSpace.exp (u • (-Q)) * (Q * F u) = 0 := by
      rw [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, neg_add_cancel]
    exact hzero ▸ hd
  have hW_const : W t = W 0 :=
    is_const_of_deriv_eq_zero (fun u ↦ (hW_deriv u).differentiableAt)
      (fun u ↦ (hW_deriv u).deriv) t 0
  have hW0 : W 0 = 1 := by simp [W, F]
  have hEt := congrArg (fun M ↦ NormedSpace.exp (t • Q) * M) (hW_const.trans hW0)
  dsimp only [W] at hEt
  rw [← Matrix.mul_assoc, smul_neg, Matrix.exp_mul_exp_neg, Matrix.one_mul,
    Matrix.mul_one] at hEt
  exact hEt.symm

/-- Deterministic swap permutation matrix `W_{i, j}` mapping `x ↦ swapCfg i j x`. -/
def swapSiteMat (i j : V) : Matrix (V → Bool) (V → Bool) ℝ :=
  Matrix.of fun x y ↦ if swapCfg i j x = y then 1 else 0

/-- Elementary pairwise exchange generator `(L_{i↔j} f)(x) = f(x^{i↔j}) - f(x)`. -/
def swapSiteGenerator (i j : V) : Matrix (V → Bool) (V → Bool) ℝ :=
  swapSiteMat i j - 1

/-- Definitional expansion of `swapSiteGenerator`. -/
theorem swapSiteGenerator_def (i j : V) :
    swapSiteGenerator i j = swapSiteMat i j - 1 := rfl

/-- `swapSiteGenerator i j` is a Markov generator. -/
theorem isMarkovGenerator_swapSiteGenerator (i j : V) :
    (swapSiteGenerator i j).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine ⟨fun x y hxy ↦ ?_, fun x ↦ ?_⟩
  · simp only [swapSiteGenerator_def, Matrix.sub_apply, swapSiteMat, Matrix.of_apply,
      Matrix.one_apply, hxy, ↓reduceIte, sub_zero]
    split_ifs <;> norm_num
  · simp only [swapSiteGenerator_def, Matrix.sub_apply, swapSiteMat, Matrix.of_apply,
      Matrix.one_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      sub_self]

/-- Involution property `swapSiteMat i j * swapSiteMat i j = 1`. -/
theorem swapSiteMat_mul_self (i j : V) :
    swapSiteMat i j * swapSiteMat i j = 1 := by
  ext x y
  simp only [Matrix.mul_apply, swapSiteMat, Matrix.of_apply, Matrix.one_apply]
  have hterm (z : V → Bool) :
      (if swapCfg i j x = z then (1 : ℝ) else 0) * (if swapCfg i j z = y then 1 else 0) =
        if z = swapCfg i j x then (if swapCfg i j (swapCfg i j x) = y then 1 else 0) else 0 := by
    by_cases hz : swapCfg i j x = z
    · subst hz; simp
    · simp [hz, Ne.symm hz]
  simp_rw [hterm, swapCfg_involutive]
  simp

/-- Action of `swapSiteMat i j` on observables `f`. -/
theorem swapSiteMat_mulVec_apply (i j : V) (f : (V → Bool) → ℝ) (x : V → Bool) :
    (swapSiteMat i j *ᵥ f) x = f (swapCfg i j x) := by
  simp only [Matrix.mulVec, dotProduct, swapSiteMat, Matrix.of_apply]
  have hterm (y : V → Bool) :
      (if swapCfg i j x = y then (1 : ℝ) else 0) * f y =
        if y = swapCfg i j x then f (swapCfg i j x) else 0 := by
    by_cases h : swapCfg i j x = y
    · subst h; simp
    · simp [h, Ne.symm h]
  simp_rw [hterm]; simp

/-- Closed-form matrix exponential of the elementary swap generator:
`exp(t • swapSiteGenerator i j) = (1 - θ_t) • 1 + θ_t • swapSiteMat i j`,
where `θ_t = (1 - Real.exp (-2 * t)) / 2`. -/
theorem exp_smul_swapSiteGenerator (i j : V) (t : ℝ) :
    NormedSpace.exp (t • swapSiteGenerator i j) =
      ((1 + Real.exp (-2 * t)) / 2 : ℝ) • (1 : Matrix (V → Bool) (V → Bool) ℝ) +
        ((1 - Real.exp (-2 * t)) / 2 : ℝ) • swapSiteMat i j := by
  let Q := swapSiteGenerator i j
  let F : ℝ → Matrix (V → Bool) (V → Bool) ℝ := fun u ↦
    ((1 + Real.exp (-2 * u)) / 2 : ℝ) • (1 : Matrix (V → Bool) (V → Bool) ℝ) +
      ((1 - Real.exp (-2 * u)) / 2 : ℝ) • swapSiteMat i j
  let W : ℝ → Matrix (V → Bool) (V → Bool) ℝ := fun u ↦
    NormedSpace.exp (u • (-Q)) * F u
  have hQ_mul : Q * swapSiteMat i j = -Q := by
    dsimp only [Q]
    rw [swapSiteGenerator_def, sub_mul, swapSiteMat_mul_self, Matrix.one_mul, neg_sub]
  have hF_deriv (u : ℝ) : HasDerivAt F (Q * F u) u := by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * u)) u := by
      have hlin : HasDerivAt (fun s : ℝ ↦ (-2 : ℝ) * s) (-2) u := by
        simpa using (hasDerivAt_id' u).const_mul (-2 : ℝ)
      simpa [mul_comm] using hlin.exp
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 + Real.exp (-2 * s)) / 2) (-Real.exp (-2 * u)) u := by
      have h := ((hasDerivAt_const u (1 : ℝ)).fun_add hexp).div_const 2
      exact (by ring : (0 + -2 * Real.exp (-2 * u)) / 2 = -Real.exp (-2 * u)) ▸ h
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 - Real.exp (-2 * s)) / 2) (Real.exp (-2 * u)) u := by
      have h := ((hasDerivAt_const u (1 : ℝ)).fun_sub hexp).div_const 2
      exact (by ring : (0 - -2 * Real.exp (-2 * u)) / 2 = Real.exp (-2 * u)) ▸ h
    have hF' : HasDerivAt F
        ((-Real.exp (-2 * u)) • (1 : Matrix (V → Bool) (V → Bool) ℝ) +
          Real.exp (-2 * u) • swapSiteMat i j) u :=
      (h1.smul_const (1 : Matrix (V → Bool) (V → Bool) ℝ)).add (h2.smul_const (swapSiteMat i j))
    have heq : Q * F u = (-Real.exp (-2 * u)) • (1 : Matrix (V → Bool) (V → Bool) ℝ) +
        Real.exp (-2 * u) • swapSiteMat i j := by
      dsimp only [F]
      rw [mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, hQ_mul, smul_neg,
        ← sub_eq_add_neg, ← sub_smul,
        show (1 + Real.exp (-2 * u)) / 2 - (1 - Real.exp (-2 * u)) / 2 = Real.exp (-2 * u) by ring]
      dsimp only [Q]
      rw [swapSiteGenerator_def, smul_sub, neg_smul, sub_eq_add_neg, add_comm]
    exact heq ▸ hF'
  have hW_deriv (u : ℝ) : HasDerivAt W 0 u := by
    have hd := (Matrix.hasDerivAt_exp_smul (-Q) u).fun_mul (hF_deriv u)
    have hzero : (NormedSpace.exp (u • (-Q)) * (-Q)) * F u +
        NormedSpace.exp (u • (-Q)) * (Q * F u) = 0 := by
      rw [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, neg_add_cancel]
    exact hzero ▸ hd
  have hW_const : W t = W 0 :=
    is_const_of_deriv_eq_zero (fun u ↦ (hW_deriv u).differentiableAt)
      (fun u ↦ (hW_deriv u).deriv) t 0
  have hW0 : W 0 = 1 := by
    simp only [W, F, zero_smul, NormedSpace.exp_zero, Matrix.one_mul, mul_zero, Real.exp_zero]
    norm_num
  have hEt := congrArg (fun M ↦ NormedSpace.exp (t • Q) * M) (hW_const.trans hW0)
  dsimp only [W] at hEt
  rw [← Matrix.mul_assoc, smul_neg, Matrix.exp_mul_exp_neg, Matrix.one_mul,
    Matrix.mul_one] at hEt
  exact hEt.symm

end ElementaryGenerators

/-! ### 2. Negative-dependence preservation and Lie–Trotter superposition (Lemma 13) -/

section NegativeDependencePreservation

/-- A Markov generator `Q` on `V → Bool` is **ND-preserving** if for every negatively dependent
probability distribution `μ` and every `t ≥ 0`, `μ ᵥ* exp(t • Q)` is negatively dependent. -/
def IsNegDepPreserving (Q : Matrix (V → Bool) (V → Bool) ℝ) : Prop :=
  Q.IsMarkovGenerator ∧
    ∀ {μ : (V → Bool) → ℝ}, IsProbDist μ → IsNegDep μ → ∀ {t : ℝ}, 0 ≤ t →
      IsNegDep (μ ᵥ* NormedSpace.exp (t • Q))

private lemma ctmcExpect_vecMul (μ : (V → Bool) → ℝ) (M : Matrix (V → Bool) (V → Bool) ℝ)
    (f : (V → Bool) → ℝ) :
    ctmcExpect (μ ᵥ* M) f = ctmcExpect μ (M *ᵥ f) := by
  simp only [ctmcExpect_def, Matrix.vecMul, Matrix.mulVec, dotProduct]
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private lemma isProbDist_vecMul_exp {Q : Matrix (V → Bool) (V → Bool) ℝ} (hQ : Q.IsMarkovGenerator)
    {μ : (V → Bool) → ℝ} (hμ : IsProbDist μ) {t : ℝ} (ht : 0 ≤ t) :
    IsProbDist (μ ᵥ* NormedSpace.exp (t • Q)) := by
  have hS := Matrix.isStochasticMatrix_exp_smul hQ ht
  refine isProbDist_iff.mpr ⟨fun y ↦ Finset.sum_nonneg fun x _ ↦
      mul_nonneg (hμ.nonneg x) (hS.nonneg x y), ?_⟩
  simp only [Matrix.vecMul, dotProduct]
  rw [Finset.sum_comm]
  have hinner (x : V → Bool) : ∑ y : V → Bool, μ x * NormedSpace.exp (t • Q) x y = μ x := by
    rw [← Finset.mul_sum, hS.row_sum x, mul_one]
  simp_rw [hinner, hμ.sum_eq_one]

/-- The zero generator is ND-preserving. -/
theorem isNegDepPreserving_zero : IsNegDepPreserving (0 : Matrix (V → Bool) (V → Bool) ℝ) :=
  ⟨Matrix.isMarkovGenerator_zero, fun {_} _ hND {_} _ ↦ by
    rw [smul_zero, NormedSpace.exp_zero, Matrix.vecMul_one]
    exact hND⟩

/-- Nonnegative scalar multiples of an ND-preserving generator are ND-preserving. -/
theorem IsNegDepPreserving.smul {Q : Matrix (V → Bool) (V → Bool) ℝ} (hQ : IsNegDepPreserving Q)
    {c : ℝ} (hc : 0 ≤ c) : IsNegDepPreserving (c • Q) := by
  refine ⟨hQ.1.smul hc, fun {_} hμ hND {t} ht ↦ ?_⟩
  rw [smul_smul]
  exact hQ.2 hμ hND (mul_nonneg ht hc)

/-- **Lie–Trotter superposition**: the sum of two ND-preserving generators is ND-preserving. -/
theorem IsNegDepPreserving.add {Q₁ Q₂ : Matrix (V → Bool) (V → Bool) ℝ}
    (h₁ : IsNegDepPreserving Q₁) (h₂ : IsNegDepPreserving Q₂) :
    IsNegDepPreserving (Q₁ + Q₂) := by
  refine ⟨h₁.1.add h₂.1, fun {μ} hμ hND {t} ht ↦ ?_⟩
  let η : ℕ → (V → Bool) → ℝ := fun k ↦
    μ ᵥ* ((NormedSpace.exp ((t / ((k + 1 : ℕ) : ℝ)) • Q₁) *
      NormedSpace.exp ((t / ((k + 1 : ℕ) : ℝ)) • Q₂)) ^ (k + 1))
  have hstep_ND (δ : ℝ) (hδ : 0 ≤ δ) (m : ℕ) :
      IsProbDist (μ ᵥ* ((NormedSpace.exp (δ • Q₁) * NormedSpace.exp (δ • Q₂)) ^ m)) ∧
        IsNegDep (μ ᵥ* ((NormedSpace.exp (δ • Q₁) * NormedSpace.exp (δ • Q₂)) ^ m)) := by
    induction m with
    | zero =>
      rw [pow_zero, Matrix.vecMul_one]
      exact ⟨hμ, hND⟩
    | succ m ih =>
      rw [pow_succ, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
      have h1p := isProbDist_vecMul_exp h₁.1 ih.1 hδ
      have h1nd := h₁.2 ih.1 ih.2 hδ
      exact ⟨isProbDist_vecMul_exp h₂.1 h1p hδ, h₂.2 h1p h1nd hδ⟩
  have hND_k : ∀ᶠ k : ℕ in atTop, IsNegDep (η k) :=
    Eventually.of_forall fun k ↦ (hstep_ND (t / ((k + 1 : ℕ) : ℝ)) (by positivity) (k + 1)).2
  have htv_tendsto : Tendsto (fun k ↦ tvDistVec (η k) (μ ᵥ* NormedSpace.exp (t • (Q₁ + Q₂))))
      atTop (𝓝 0) := by
    let C : ℝ := (1 / 4 : ℝ) * ‖Q₁ * Q₂ - Q₂ * Q₁‖ * t * t
    have hupper : Tendsto (fun k : ℕ ↦ C / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have hnat : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      simpa [div_eq_mul_inv] using hnat.inv_tendsto_atTop.const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun k ↦ tvDistVec_nonneg _ _) (fun k ↦ ?_)
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hmul : ((k + 1 : ℕ) : ℝ) * (t / ((k + 1 : ℕ) : ℝ)) = t := mul_div_cancel₀ t hk_pos.ne'
    have hbd := Matrix.tvDistVec_lieTrotter_pow_le h₁.1 h₂.1
      (div_nonneg ht hk_pos.le) (k + 1) hμ
    rw [hmul] at hbd
    exact hbd.trans_eq (by dsimp only [C]; ring)
  exact IsNegDep.of_tendsto_tvDistVec hND_k htv_tendsto

/-- Finite sums of ND-preserving generators are ND-preserving. -/
theorem isNegDepPreserving_sum {ι : Type*} (s : Finset ι)
    (Q : ι → Matrix (V → Bool) (V → Bool) ℝ) (hQ : ∀ a ∈ s, IsNegDepPreserving (Q a)) :
    IsNegDepPreserving (∑ a ∈ s, Q a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isNegDepPreserving_zero (V := V)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hQ a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hQ b (Finset.mem_insert_of_mem hb))

/-- Single-site reset generators preserve negative dependence. -/
theorem isNegDepPreserving_setSiteGenerator (i : V) (b : Bool) :
    IsNegDepPreserving (setSiteGenerator i b) := by
  refine ⟨isMarkovGenerator_setSiteGenerator i b, fun {μ} hμ hND {t} ht ↦ ?_⟩
  set p : ℝ := Real.exp (-t)
  have hp0 : 0 ≤ p := (Real.exp_pos _).le
  have hp1 : p ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have hexp_f (f : (V → Bool) → ℝ) :
      ctmcExpect (μ ᵥ* NormedSpace.exp (t • setSiteGenerator i b)) f =
        p * ctmcExpect μ f + (1 - p) * ctmcExpect μ (fun x ↦ f (setCfg i b x)) := by
    rw [ctmcExpect_vecMul, exp_smul_setSiteGenerator]
    have hmul :
        (p • (1 : Matrix (V → Bool) (V → Bool) ℝ) + (1 - p) • setSiteMat i b) *ᵥ f =
          p • f + (1 - p) • (fun x ↦ f (setCfg i b x)) := by
      ext x
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, setSiteMat_mulVec_apply]
    rw [hmul, ctmcExpect_add, ctmcExpect_smul, ctmcExpect_smul]
  have hmean_ne {k : V} (hk : k ≠ i) :
      ctmcExpect (μ ᵥ* NormedSpace.exp (t • setSiteGenerator i b)) (coordReal k) =
        ctmcExpect μ (coordReal k) := by
    rw [hexp_f]
    have hset : (fun x : V → Bool ↦ coordReal k (setCfg i b x)) = coordReal k := by
      ext x; simp [coordReal_apply, hk]
    rw [hset]; ring
  have hmean_self :
      ctmcExpect (μ ᵥ* NormedSpace.exp (t • setSiteGenerator i b)) (coordReal i) =
        p * ctmcExpect μ (coordReal i) + (1 - p) * (if b then 1 else 0) := by
    rw [hexp_f]
    have hset : (fun x : V → Bool ↦ coordReal i (setCfg i b x)) =
        fun _ ↦ (if b then (1 : ℝ) else 0) := by ext x; simp [coordReal_apply]
    rw [hset, ctmcExpect_const hμ]
  rw [isNegDep_iff]; intro S
  by_cases hi : i ∈ S
  · have hprod_set :
        (fun x : V → Bool ↦ ∏ k ∈ S, coordReal k (setCfg i b x)) =
          (if b then (1 : ℝ) else 0) • (fun x ↦ ∏ k ∈ S.erase i, coordReal k x) := by
      ext x
      rw [← Finset.mul_prod_erase S (fun k ↦ coordReal k (setCfg i b x)) hi,
        Pi.smul_apply, smul_eq_mul]
      congr 1
      · simp [coordReal_apply]
      · exact Finset.prod_congr rfl fun k hk ↦ by
          simp [coordReal_apply, Finset.ne_of_mem_erase hk]
    rw [hexp_f, hprod_set, ctmcExpect_smul]
    have h1 := mul_le_mul_of_nonneg_left (hND.prod_le S) hp0
    have h2 := mul_le_mul_of_nonneg_left (hND.prod_le (S.erase i))
      (mul_nonneg (sub_nonneg.mpr hp1) (by split_ifs <;> norm_num : (0 : ℝ) ≤ if b then 1 else 0))
    have hrhs :
        ∏ k ∈ S, ctmcExpect (μ ᵥ* NormedSpace.exp (t • setSiteGenerator i b)) (coordReal k) =
          p * (∏ k ∈ S, ctmcExpect μ (coordReal k)) +
            (1 - p) * (if b then (1 : ℝ) else 0) *
              (∏ k ∈ S.erase i, ctmcExpect μ (coordReal k)) := by
      rw [← Finset.mul_prod_erase S _ hi,
        ← Finset.mul_prod_erase S (fun k ↦ ctmcExpect μ (coordReal k)) hi, hmean_self]
      have herase :
          (∏ k ∈ S.erase i,
              ctmcExpect (μ ᵥ* NormedSpace.exp (t • setSiteGenerator i b)) (coordReal k)) =
            ∏ k ∈ S.erase i, ctmcExpect μ (coordReal k) :=
        Finset.prod_congr rfl fun k hk ↦ hmean_ne (Finset.ne_of_mem_erase hk)
      rw [herase]; ring
    rw [hrhs]; linarith
  · have hprod_set :
        (fun x : V → Bool ↦ ∏ k ∈ S, coordReal k (setCfg i b x)) =
          fun x ↦ ∏ k ∈ S, coordReal k x := by
      ext x; exact Finset.prod_congr rfl fun k hk ↦ by
        simp [coordReal_apply, ne_of_mem_of_not_mem hk hi]
    rw [hexp_f, hprod_set, show p * ctmcExpect μ (fun x ↦ ∏ k ∈ S, coordReal k x) +
        (1 - p) * ctmcExpect μ (fun x ↦ ∏ k ∈ S, coordReal k x) =
        ctmcExpect μ (fun x ↦ ∏ k ∈ S, coordReal k x) by ring]
    have herase :
        (∏ k ∈ S, ctmcExpect (μ ᵥ* NormedSpace.exp (t • setSiteGenerator i b)) (coordReal k)) =
          ∏ k ∈ S, ctmcExpect μ (coordReal k) :=
      Finset.prod_congr rfl fun k hk ↦ hmean_ne (ne_of_mem_of_not_mem hk hi)
    rw [herase]; exact hND.prod_le S

/-- Pairwise exchange generators preserve negative dependence. -/
theorem isNegDepPreserving_swapSiteGenerator (i j : V) :
    IsNegDepPreserving (swapSiteGenerator i j) := by
  refine ⟨isMarkovGenerator_swapSiteGenerator i j, fun {μ} hμ hND {t} ht ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    have hQ0 : swapSiteGenerator i i = 0 := by
      ext x y
      simp only [swapSiteGenerator_def, Matrix.sub_apply, swapSiteMat, Matrix.of_apply,
        Matrix.one_apply, swapCfg_self, Matrix.zero_apply, sub_self]
    rw [hQ0, smul_zero, NormedSpace.exp_zero, Matrix.vecMul_one]
    exact hND
  · let θ : ℝ := (1 - Real.exp (-2 * t)) / 2
    have hθ0 : 0 ≤ θ := by
      dsimp only [θ]
      have : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have hθ1 : θ ≤ 1 := by
      dsimp only [θ]
      have : 0 < Real.exp (-2 * t) := Real.exp_pos _
      linarith
    have h1θ : 1 - θ = (1 + Real.exp (-2 * t)) / 2 := by dsimp only [θ]; ring
    have hexp_f (f : (V → Bool) → ℝ) :
        ctmcExpect (μ ᵥ* NormedSpace.exp (t • swapSiteGenerator i j)) f =
          (1 - θ) * ctmcExpect μ f + θ * ctmcExpect μ (fun x ↦ f (swapCfg i j x)) := by
      rw [ctmcExpect_vecMul, exp_smul_swapSiteGenerator, ← h1θ]
      have hmul :
          ((1 - θ) • (1 : Matrix (V → Bool) (V → Bool) ℝ) + θ • swapSiteMat i j) *ᵥ f =
            (1 - θ) • f + θ • (fun x ↦ f (swapCfg i j x)) := by
        ext x
        simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, swapSiteMat_mulVec_apply]
      rw [hmul, ctmcExpect_add, ctmcExpect_smul, ctmcExpect_smul]
    have hmean_ne {k : V} (hki : k ≠ i) (hkj : k ≠ j) :
        ctmcExpect (μ ᵥ* NormedSpace.exp (t • swapSiteGenerator i j)) (coordReal k) =
          ctmcExpect μ (coordReal k) := by
      rw [hexp_f]
      have hsw : (fun x : V → Bool ↦ coordReal k (swapCfg i j x)) = coordReal k := by
        ext x; simp [coordReal_apply, hki, hkj]
      rw [hsw]; ring
    have hmean_i :
        ctmcExpect (μ ᵥ* NormedSpace.exp (t • swapSiteGenerator i j)) (coordReal i) =
          (1 - θ) * ctmcExpect μ (coordReal i) + θ * ctmcExpect μ (coordReal j) := by
      rw [hexp_f]
      have hsw : (fun x : V → Bool ↦ coordReal i (swapCfg i j x)) = coordReal j := by
        ext x; simp [coordReal_apply]
      rw [hsw]
    have hmean_j :
        ctmcExpect (μ ᵥ* NormedSpace.exp (t • swapSiteGenerator i j)) (coordReal j) =
          (1 - θ) * ctmcExpect μ (coordReal j) + θ * ctmcExpect μ (coordReal i) := by
      rw [hexp_f]
      have hsw : (fun x : V → Bool ↦ coordReal j (swapCfg i j x)) = coordReal i := by
        ext x; simp [coordReal_apply, Ne.symm hij]
      rw [hsw]
    rw [isNegDep_iff]; intro S
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · have hprod_sw :
          (fun x : V → Bool ↦ ∏ k ∈ S, coordReal k (swapCfg i j x)) =
            fun x ↦ ∏ k ∈ S, coordReal k x := by
        ext x
        refine Finset.prod_bij (fun k _ ↦ Equiv.swap i j k) ?_ ?_ ?_ ?_
        · intro k hk
          by_cases hki : k = i
          · subst hki; simpa using hj
          · by_cases hkj : k = j
            · subst hkj; simpa using hi
            · simpa [Equiv.swap_apply_of_ne_of_ne hki hkj] using hk
        · intro _ _ _ _ h; exact (Equiv.swap i j).injective h
        · intro k hk
          refine ⟨Equiv.swap i j k, ?_, by simp⟩
          by_cases hki : k = i
          · subst hki; simpa using hj
          · by_cases hkj : k = j
            · subst hkj; simpa using hi
            · simpa [Equiv.swap_apply_of_ne_of_ne hki hkj] using hk
        · intro k _
          rw [coordReal_apply, swapCfg_def, Function.comp_apply, coordReal_apply]
      rw [hexp_f, hprod_sw,
        show (1 - θ) * ctmcExpect μ (fun x ↦ ∏ k ∈ S, coordReal k x) +
            θ * ctmcExpect μ (fun x ↦ ∏ k ∈ S, coordReal k x) =
            ctmcExpect μ (fun x ↦ ∏ k ∈ S, coordReal k x) by ring]
      have hS_split (g : V → ℝ) :
          ∏ k ∈ S, g k = g i * g j * ∏ k ∈ (S.erase i).erase j, g k := by
        have hj' : j ∈ S.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩
        rw [← Finset.mul_prod_erase S g hi, ← Finset.mul_prod_erase (S.erase i) g hj', mul_assoc]
      have hrest :
          (∏ k ∈ (S.erase i).erase j,
              ctmcExpect (μ ᵥ* NormedSpace.exp (t • swapSiteGenerator i j)) (coordReal k)) =
            ∏ k ∈ (S.erase i).erase j, ctmcExpect μ (coordReal k) :=
        Finset.prod_congr rfl fun k hk ↦
          hmean_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))
            (Finset.ne_of_mem_erase hk)
      have hrest_nn : 0 ≤ ∏ k ∈ (S.erase i).erase j, ctmcExpect μ (coordReal k) :=
        Finset.prod_nonneg fun k _ ↦ ctmcExpect_nonneg hμ.nonneg fun x ↦ coordReal_nonneg k x
      have hpair_le :
          ctmcExpect μ (coordReal i) * ctmcExpect μ (coordReal j) ≤
            ctmcExpect (μ ᵥ* NormedSpace.exp (t • swapSiteGenerator i j)) (coordReal i) *
              ctmcExpect (μ ᵥ* NormedSpace.exp (t • swapSiteGenerator i j)) (coordReal j) := by
        rw [hmean_i, hmean_j]
        have hdiff :
            ((1 - θ) * ctmcExpect μ (coordReal i) + θ * ctmcExpect μ (coordReal j)) *
                ((1 - θ) * ctmcExpect μ (coordReal j) + θ * ctmcExpect μ (coordReal i)) -
              ctmcExpect μ (coordReal i) * ctmcExpect μ (coordReal j) =
              θ * (1 - θ) * (ctmcExpect μ (coordReal i) - ctmcExpect μ (coordReal j)) ^ 2 := by
          ring
        have hnn : 0 ≤ θ * (1 - θ) *
            (ctmcExpect μ (coordReal i) - ctmcExpect μ (coordReal j)) ^ 2 :=
          mul_nonneg (mul_nonneg hθ0 (sub_nonneg.mpr hθ1)) (sq_nonneg _)
        linarith
      refine (hND.prod_le S).trans ?_
      rw [hS_split, hS_split, hrest]
      exact mul_le_mul_of_nonneg_right hpair_le hrest_nn
    · have hS' : j ∉ S.erase i := fun h ↦ hj (Finset.mem_of_mem_erase h)
      have hprod_sw :
          (fun x : V → Bool ↦ ∏ k ∈ S, coordReal k (swapCfg i j x)) =
            fun x ↦ ∏ k ∈ insert j (S.erase i), coordReal k x := by
        ext x
        rw [← Finset.mul_prod_erase S (fun k ↦ coordReal k (swapCfg i j x)) hi,
          Finset.prod_insert hS']
        congr 1
        · simp [coordReal_apply]
        · exact Finset.prod_congr rfl fun k hk ↦ by
            simp [coordReal_apply, Finset.ne_of_mem_erase hk, ne_of_mem_of_not_mem hk hS']
      rw [hexp_f, hprod_sw]
      have h1 := mul_le_mul_of_nonneg_left (hND.prod_le S) (sub_nonneg.mpr hθ1)
      have h2 := mul_le_mul_of_nonneg_left (hND.prod_le (insert j (S.erase i))) hθ0
      rw [Finset.prod_insert hS'] at h2
      have herase :
          (∏ k ∈ S.erase i,
              ctmcExpect (μ ᵥ* NormedSpace.exp (t • swapSiteGenerator i j)) (coordReal k)) =
            ∏ k ∈ S.erase i, ctmcExpect μ (coordReal k) :=
        Finset.prod_congr rfl fun k hk ↦
          hmean_ne (Finset.ne_of_mem_erase hk) (ne_of_mem_of_not_mem hk hS')
      have hrhs :
          ∏ k ∈ S, ctmcExpect (μ ᵥ* NormedSpace.exp (t • swapSiteGenerator i j)) (coordReal k) =
            (1 - θ) * (∏ k ∈ S, ctmcExpect μ (coordReal k)) +
              θ * (ctmcExpect μ (coordReal j) * ∏ k ∈ S.erase i, ctmcExpect μ (coordReal k)) := by
        rw [← Finset.mul_prod_erase S _ hi,
          ← Finset.mul_prod_erase S (fun k ↦ ctmcExpect μ (coordReal k)) hi, hmean_i, herase]
        ring
      rw [hrhs]; linarith
    · have hS' : i ∉ S.erase j := fun h ↦ hi (Finset.mem_of_mem_erase h)
      have hprod_sw :
          (fun x : V → Bool ↦ ∏ k ∈ S, coordReal k (swapCfg i j x)) =
            fun x ↦ ∏ k ∈ insert i (S.erase j), coordReal k x := by
        ext x
        rw [← Finset.mul_prod_erase S (fun k ↦ coordReal k (swapCfg i j x)) hj,
          Finset.prod_insert hS']
        congr 1
        · simp [coordReal_apply, Ne.symm hij]
        · exact Finset.prod_congr rfl fun k hk ↦ by
            simp [coordReal_apply, ne_of_mem_of_not_mem hk hS', Finset.ne_of_mem_erase hk]
      rw [hexp_f, hprod_sw]
      have h1 := mul_le_mul_of_nonneg_left (hND.prod_le S) (sub_nonneg.mpr hθ1)
      have h2 := mul_le_mul_of_nonneg_left (hND.prod_le (insert i (S.erase j))) hθ0
      rw [Finset.prod_insert hS'] at h2
      have herase :
          (∏ k ∈ S.erase j,
              ctmcExpect (μ ᵥ* NormedSpace.exp (t • swapSiteGenerator i j)) (coordReal k)) =
            ∏ k ∈ S.erase j, ctmcExpect μ (coordReal k) :=
        Finset.prod_congr rfl fun k hk ↦
          hmean_ne (ne_of_mem_of_not_mem hk hS') (Finset.ne_of_mem_erase hk)
      have hrhs :
          ∏ k ∈ S, ctmcExpect (μ ᵥ* NormedSpace.exp (t • swapSiteGenerator i j)) (coordReal k) =
            (1 - θ) * (∏ k ∈ S, ctmcExpect μ (coordReal k)) +
              θ * (ctmcExpect μ (coordReal i) * ∏ k ∈ S.erase j, ctmcExpect μ (coordReal k)) := by
        rw [← Finset.mul_prod_erase S _ hj,
          ← Finset.mul_prod_erase S (fun k ↦ ctmcExpect μ (coordReal k)) hj, hmean_j, herase]
        ring
      rw [hrhs]; linarith
    · have hprod_sw :
          (fun x : V → Bool ↦ ∏ k ∈ S, coordReal k (swapCfg i j x)) =
            fun x ↦ ∏ k ∈ S, coordReal k x := by
        ext x; exact Finset.prod_congr rfl fun k hk ↦ by
          simp [coordReal_apply, ne_of_mem_of_not_mem hk hi, ne_of_mem_of_not_mem hk hj]
      rw [hexp_f, hprod_sw,
        show (1 - θ) * ctmcExpect μ (fun x ↦ ∏ k ∈ S, coordReal k x) +
            θ * ctmcExpect μ (fun x ↦ ∏ k ∈ S, coordReal k x) =
            ctmcExpect μ (fun x ↦ ∏ k ∈ S, coordReal k x) by ring]
      have herase :
          (∏ k ∈ S, ctmcExpect (μ ᵥ* NormedSpace.exp (t • swapSiteGenerator i j)) (coordReal k)) =
            ∏ k ∈ S, ctmcExpect μ (coordReal k) :=
        Finset.prod_congr rfl fun k hk ↦
          hmean_ne (ne_of_mem_of_not_mem hk hi) (ne_of_mem_of_not_mem hk hj)
      rw [herase]; exact hND.prod_le S

/-- Decomposition of `exclGenerator G ρ` as a nonnegative linear combination of elementary swap,
creation, and annihilation generators. -/
theorem exclGenerator_eq_sum (G : ReservoirNetwork V) (ρ : ℝ) :
    exclGenerator G ρ =
      (∑ i : V, ∑ j : V, ((1 / 2 : ℝ) * G.c i j) • swapSiteGenerator i j) +
        ∑ i : V, ((G.κ i * ρ) • setSiteGenerator i true +
          (G.κ i * (1 - ρ)) • setSiteGenerator i false) := by
  have hmulVec (f : (V → Bool) → ℝ) :
      exclGenerator G ρ *ᵥ f =
        ((∑ i : V, ∑ j : V, ((1 / 2 : ℝ) * G.c i j) • swapSiteGenerator i j) +
          ∑ i : V, ((G.κ i * ρ) • setSiteGenerator i true +
            (G.κ i * (1 - ρ)) • setSiteGenerator i false)) *ᵥ f := by
    ext x
    rw [exclGenerator_mulVec_apply, exclOp_def]
    simp only [Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, swapSiteGenerator_def, setSiteGenerator_def,
      Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, swapSiteMat_mulVec_apply,
      setSiteMat_mulVec_apply]
    congr 1
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    · exact Finset.sum_congr rfl fun i _ ↦ by ring
  ext x y
  have h := congrFun (hmulVec (Pi.single y (1 : ℝ))) x
  simpa [Matrix.mulVec_single] using h

/-- For any reservoir network `G` and `0 ≤ ρ ≤ 1`, `exclGenerator G ρ` preserves negative
dependence. -/
theorem isNegDepPreserving_exclGenerator (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 ≤ ρ)
    (h1 : ρ ≤ 1) : IsNegDepPreserving (exclGenerator G ρ) := by
  rw [exclGenerator_eq_sum G ρ]
  refine (isNegDepPreserving_sum Finset.univ _ fun i _ ↦
    isNegDepPreserving_sum Finset.univ _ fun j _ ↦
      (isNegDepPreserving_swapSiteGenerator i j).smul
        (mul_nonneg (by norm_num) (G.c_nonneg i j))).add
    (isNegDepPreserving_sum Finset.univ _ fun i _ ↦
      ((isNegDepPreserving_setSiteGenerator i true).smul (mul_nonneg (G.κ_nonneg i) h0)).add
        ((isNegDepPreserving_setSiteGenerator i false).smul
          (mul_nonneg (G.κ_nonneg i) (sub_nonneg.mpr h1))))

/-- If `μ` is a negatively dependent probability distribution on `V → Bool`, then
`μ ᵥ* exclSemigroup G ρ t` is negatively dependent for all `0 ≤ ρ ≤ 1` and `t ≥ 0`. -/
theorem isNegDep_vecMul_exclSemigroup (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    {μ : (V → Bool) → ℝ} (hμ : IsProbDist μ) (hND : IsNegDep μ) {t : ℝ} (ht : 0 ≤ t) :
    IsNegDep (μ ᵥ* exclSemigroup G ρ t) :=
  (isNegDepPreserving_exclGenerator G h0 h1).2 hμ hND ht

omit [DecidableEq V] in
/-- Point-mass distribution `Pi.single x 1` at any deterministic configuration `x` is negatively
dependent (as a degenerate `0/1` Bernoulli product). -/
theorem isNegDep_single [DecidableEq (V → Bool)] (x : V → Bool) :
    IsNegDep (Pi.single x (1 : ℝ)) := by
  have heq : Pi.single x (1 : ℝ) = bernWeight (fun i ↦ coordReal i x) := by
    ext y
    rw [Pi.single_apply, bernWeight_def]
    by_cases hyx : y = x
    · subst hyx; simp only [↓reduceIte]
      symm
      refine Finset.prod_eq_one fun i _ ↦ ?_
      cases hyi : y i <;> simp [coordReal_apply, hyi]
    · simp only [hyx, ↓reduceIte]
      have hex : ∃ i : V, y i ≠ x i := by
        by_contra hall; push Not at hall; exact hyx (funext hall)
      obtain ⟨i, hi⟩ := hex
      symm
      refine Finset.prod_eq_zero (M₀ := ℝ) (Finset.mem_univ i) ?_
      cases hyi : y i <;> cases hxi : x i <;> simp [coordReal_apply, hyi, hxi] at hi ⊢
  rw [heq]
  exact isNegDep_bernWeight _

/-- For any deterministic initial state `x`, `exclTransition G ρ t x` is negatively dependent for
all `0 ≤ ρ ≤ 1` and `t ≥ 0`. -/
theorem isNegDep_exclTransition (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (x : V → Bool) {t : ℝ} (ht : 0 ≤ t) :
    IsNegDep (exclTransition G ρ t x) := by
  rw [exclTransition_eq_vecMul_single]
  have hsingle : IsProbDist (Pi.single x (1 : ℝ)) := by
    refine isProbDist_iff.mpr ⟨fun y ↦ ?_, by simp⟩
    rw [Pi.single_apply]; split_ifs <;> norm_num
  exact isNegDep_vecMul_exclSemigroup G h0 h1 hsingle (isNegDep_single x) ht

/-- **Negative dependence of the perturbed region `Z(t)`**: for all `0 ≤ ρ ≤ 1`, `x : V → Bool`,
and `t ≥ 0`, `zMarginal (noiseLaw G ρ h0 h1 x t)` is negatively dependent. -/
theorem isNegDep_zMarginal_noiseLaw (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (x : V → Bool) {t : ℝ} (ht : 0 ≤ t) :
    IsNegDep (zMarginal (noiseLaw G ρ h0 h1 x t)) := by
  rw [zMarginal_noiseLaw_eq_exclTransition_zero G h0 h1 x ht]
  exact isNegDep_exclTransition G (le_refl 0) zero_le_one (fun _ ↦ true) ht

end NegativeDependencePreservation

/-! ### 3. Single-site marginals ODE (Lemma 14) -/

section SingleSiteMarginals

/-- The exclusion generator acts on the coordinate projection `coordReal i` by
`(exclGenerator G ρ *ᵥ coordReal i) x = (G.laplaceMatrix *ᵥ (fun k ↦ coordReal k x - ρ)) i`. -/
theorem exclGenerator_mulVec_coordReal (G : ReservoirNetwork V) (ρ : ℝ) (i : V) (x : V → Bool) :
    (exclGenerator G ρ *ᵥ coordReal i) x =
      (G.laplaceMatrix *ᵥ (fun k ↦ coordReal k x - ρ)) i := by
  rw [exclGenerator_mulVec_apply, exclOp_def, G.laplaceMatrix_mulVec_sub_const_apply]
  have hswap :
      (1 / 2 : ℝ) * ∑ a : V, ∑ b : V, G.c a b * (coordReal i (swapCfg a b x) - coordReal i x) =
        ∑ j : V, G.c i j * (coordReal j x - coordReal i x) := by
    have hsplit (a b : V) :
        G.c a b * (coordReal i (swapCfg a b x) - coordReal i x) =
          (if a = i then G.c i b * (coordReal b x - coordReal i x) else 0) +
            (if b = i then G.c a i * (coordReal a x - coordReal i x) else 0) := by
      by_cases ha : a = i <;> by_cases hb : b = i
      · subst ha; subst hb; simp only [swapCfg_self, sub_self, mul_zero, ↓reduceIte, add_zero]
      · subst ha; simp only [coordReal_apply, swapCfg_apply, ↓reduceIte, hb, add_zero]
      · subst hb; simp only [coordReal_apply, swapCfg_apply, Ne.symm ha, ha, ↓reduceIte, zero_add]
      · simp only [coordReal_apply, swapCfg_apply, Ne.symm ha, Ne.symm hb, ha, hb, ↓reduceIte,
          sub_self, mul_zero, add_zero]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hs1 : (∑ a : V, ∑ b : V,
        if a = i then G.c i b * (coordReal b x - coordReal i x) else 0) =
        ∑ j : V, G.c i j * (coordReal j x - coordReal i x) := by
      have hinner (a : V) :
          (∑ b : V, if a = i then G.c i b * (coordReal b x - coordReal i x) else 0) =
            if a = i then ∑ j : V, G.c i j * (coordReal j x - coordReal i x) else 0 := by
        by_cases ha : a = i <;> simp [ha]
      simp_rw [hinner]; simp
    have hs2 : (∑ a : V, ∑ b : V,
        if b = i then G.c a i * (coordReal a x - coordReal i x) else 0) =
        ∑ j : V, G.c i j * (coordReal j x - coordReal i x) := by
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [G.c_symm j i]
    rw [hs1, hs2]; ring
  have hres :
      (∑ a : V, G.κ a *
          (ρ * coordReal i (setCfg a true x) +
            (1 - ρ) * coordReal i (setCfg a false x) - coordReal i x)) =
        -G.κ i * (coordReal i x - ρ) := by
    have hterm (a : V) :
        G.κ a * (ρ * coordReal i (setCfg a true x) +
            (1 - ρ) * coordReal i (setCfg a false x) - coordReal i x) =
          if a = i then -G.κ i * (coordReal i x - ρ) else 0 := by
      by_cases ha : a = i
      · subst ha
        simp only [coordReal_apply, setCfg_apply_self, ↓reduceIte, Bool.false_eq_true]
        ring
      · simp only [coordReal_apply, setCfg_apply_of_ne (Ne.symm ha), ha, ↓reduceIte]
        ring
    simp_rw [hterm]; simp
  rw [hswap, hres, add_comm]

/-- **Single-site marginals ODE**: for any probability distribution `μ` on `V → Bool`,
`z(t) := meanBoolVec (μ ᵥ* exclSemigroup G ρ t)` satisfies
`HasDerivAt z (G.laplaceMatrix *ᵥ (z t - fun _ ↦ ρ)) t` for all `t : ℝ`. -/
theorem hasDerivAt_meanBoolVec_vecMul_exclSemigroup (G : ReservoirNetwork V) {ρ : ℝ}
    (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {μ : (V → Bool) → ℝ} (hμ : IsProbDist μ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ meanBoolVec (μ ᵥ* exclSemigroup G ρ s))
      (G.laplaceMatrix *ᵥ (meanBoolVec (μ ᵥ* exclSemigroup G ρ t) - fun _ ↦ ρ)) t := by
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  have hrew (s : ℝ) :
      meanBoolVec (μ ᵥ* exclSemigroup G ρ s) i =
        ∑ x : V → Bool, μ x * ∑ y : V → Bool, exclSemigroup G ρ s x y * coordReal i y := by
    rw [meanBoolVec_def, ctmcExpect_vecMul, ctmcExpect_def]
    rfl
  simp_rw [hrew]
  have hd : HasDerivAt
      (fun s : ℝ ↦ ∑ x : V → Bool, μ x * ∑ y : V → Bool, exclSemigroup G ρ s x y * coordReal i y)
      (∑ x : V → Bool, μ x *
        ∑ y : V → Bool, (exclSemigroup G ρ t * exclGenerator G ρ) x y * coordReal i y) t :=
    HasDerivAt.fun_sum fun x _ ↦
      (HasDerivAt.fun_sum fun y _ ↦
        (Matrix.hasDerivAt_exp_smul_const_apply (exclGenerator G ρ) t x y).mul_const
          (coordReal i y)).const_mul (μ x)
  have hrhs :
      (∑ x : V → Bool, μ x *
          ∑ y : V → Bool, (exclSemigroup G ρ t * exclGenerator G ρ) x y * coordReal i y) =
        (G.laplaceMatrix *ᵥ (meanBoolVec (μ ᵥ* exclSemigroup G ρ t) - fun _ ↦ ρ)) i := by
    have h1_eq :
        (∑ x : V → Bool, μ x *
            ∑ y : V → Bool, (exclSemigroup G ρ t * exclGenerator G ρ) x y * coordReal i y) =
          ctmcExpect (μ ᵥ* exclSemigroup G ρ t) (exclGenerator G ρ *ᵥ coordReal i) := by
      rw [ctmcExpect_vecMul, ctmcExpect_def]
      refine Finset.sum_congr rfl fun x _ ↦ congrArg (μ x * ·) ?_
      change ((exclSemigroup G ρ t * exclGenerator G ρ) *ᵥ coordReal i) x =
        (exclSemigroup G ρ t *ᵥ (exclGenerator G ρ *ᵥ coordReal i)) x
      rw [Matrix.mulVec_mulVec]
    rw [h1_eq]
    have hfun : exclGenerator G ρ *ᵥ coordReal i =
        fun y ↦ (G.laplaceMatrix *ᵥ (fun k ↦ coordReal k y - ρ)) i :=
      funext (exclGenerator_mulVec_coordReal G ρ i)
    rw [hfun, ctmcExpect_def]
    have hrow_sum : ∑ y : V → Bool, (μ ᵥ* exclSemigroup G ρ t) y = 1 := by
      have hrow_exp (x : V → Bool) : ∑ y : V → Bool, exclSemigroup G ρ t x y = 1 :=
        Matrix.sum_exp_smul_row_eq_one
          (Matrix.isMarkovGenerator_iff.mp (isMarkovGenerator_exclGenerator G h0 h1)).2 t x
      simp only [Matrix.vecMul, dotProduct]
      rw [Finset.sum_comm]
      have hin (x : V → Bool) : ∑ y : V → Bool, μ x * exclSemigroup G ρ t x y = μ x := by
        rw [← Finset.mul_sum, hrow_exp x, mul_one]
      simp_rw [hin, hμ.sum_eq_one]
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hlin :
        (∑ y : V → Bool,
            (μ ᵥ* exclSemigroup G ρ t) y * (G.laplaceMatrix i k * (coordReal k y - ρ))) =
          G.laplaceMatrix i k *
            ((∑ y : V → Bool, (μ ᵥ* exclSemigroup G ρ t) y * coordReal k y) -
              ρ * ∑ y : V → Bool, (μ ᵥ* exclSemigroup G ρ t) y) := by
      rw [mul_sub, Finset.mul_sum, ← mul_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hlin, hrow_sum, mul_one, meanBoolVec_def, ctmcExpect_def]
  exact hrhs ▸ hd

/-- For `ρ = 0` and initial state `1`, the single-site mean vector
`meanBoolVec (exclTransition G 0 t 1)` equals `G.survivalVec t` for all `t : ℝ`. -/
theorem meanBoolVec_exclTransition_zero_const_true (G : ReservoirNetwork V) (t : ℝ) :
    meanBoolVec (exclTransition G 0 t (fun _ ↦ true)) = G.survivalVec t := by
  let μ₀ : (V → Bool) → ℝ := Pi.single (fun _ ↦ true) (1 : ℝ)
  have hμ₀ : IsProbDist μ₀ := by
    refine isProbDist_iff.mpr ⟨fun y ↦ ?_, by simp [μ₀]⟩
    dsimp only [μ₀]; rw [Pi.single_apply]; split_ifs <;> norm_num
  have hrew (s : ℝ) :
      exclTransition G 0 s (fun _ ↦ true) = μ₀ ᵥ* exclSemigroup G 0 s :=
    exclTransition_eq_vecMul_single G 0 s (fun _ ↦ true)
  have hz0 : meanBoolVec (μ₀ ᵥ* exclSemigroup G 0 0) = 1 := by
    ext i
    rw [exclSemigroup_def, zero_smul, NormedSpace.exp_zero, Matrix.vecMul_one,
      meanBoolVec_def, ctmcExpect_def, Finset.sum_eq_single (fun _ ↦ true)]
    · dsimp only [μ₀]; simp [coordReal_apply]
    · intro y _ hy; dsimp only [μ₀]; rw [Pi.single_eq_of_ne hy, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hode (s : ℝ) :
      HasDerivAt (fun u : ℝ ↦ meanBoolVec (μ₀ ᵥ* exclSemigroup G 0 u))
        (G.laplaceMatrix *ᵥ meanBoolVec (μ₀ ᵥ* exclSemigroup G 0 s)) s := by
    have hd := hasDerivAt_meanBoolVec_vecMul_exclSemigroup G (le_refl 0) zero_le_one hμ₀ s
    rwa [show (fun _ : V ↦ (0 : ℝ)) = 0 from rfl, sub_zero] at hd
  rw [hrew t]
  exact G.eq_survivalVec_of_hasDerivAt hz0 hode t

/-- **Mean noise vector equals single-walker survival vector**: for all `0 ≤ ρ ≤ 1`,
`x : V → Bool`, and `0 ≤ t`, `meanNoiseVec (noiseLaw G ρ h0 h1 x t) = G.survivalVec t`. -/
theorem meanNoiseVec_noiseLaw_eq_survivalVec (G : ReservoirNetwork V) {ρ : ℝ}
    (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (x : V → Bool) {t : ℝ} (ht : 0 ≤ t) :
    meanNoiseVec (noiseLaw G ρ h0 h1 x t) = G.survivalVec t := by
  ext i
  rw [meanNoiseVec_eq_meanBoolVec_zMarginal,
    zMarginal_noiseLaw_eq_exclTransition_zero G h0 h1 x ht,
    meanBoolVec_exclTransition_zero_const_true]

end SingleSiteMarginals

end

end Papers.arxiv_2201_03463
