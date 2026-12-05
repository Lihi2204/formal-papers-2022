module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia L. Oliveira, Jing Lei, Ryan J.
   Tibshirani, "Unbiased Test Error Estimation in the Poisson Means Problem via Coupled
   Bootstrap Techniques", arXiv:2212.01943 (v1), https://arxiv.org/abs/2212.01943. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2212_01943.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Hudson's Lemma and Unbiased Bregman Test Error Estimation

This module formalizes Hudson's identity for independent Poisson random vectors and the resulting
unbiased estimator of population test error under Bregman divergence losses (`arXiv:2212.01943v1`,
Sections 1.3–1.4):

- One-dimensional and multivariate Poisson Hudson identities (`hudson_lemma_1d`, `hudson_lemma`,
  `hudson_lemma_euclid`) together with the shifted-count integrability lemma
  `integrable_coord_mul_shiftDownCount`.
- The general unbiased Bregman test error estimator `ueEstimator` and its literal diagonally shifted
  form `ueEstimatorLit` using `shiftedEstimatorMinus`.
- Coordinatewise separable potentials `IsSeparablePotential`, proving that `ueEstimatorLit` and
  `ueEstimator` coincide on separable potentials (including `sqPotential` and
  `negEntropyPotential`), and establishing unbiasedness (`integral_ueEstimator`,
  `integral_ueEstimatorLit_of_separable`).
- Closed-form unbiased test error estimators for squared Euclidean loss (`ueEstimator_sqPotential`,
  `integral_ueEstimator_sqPotential`) and Poisson deviance (`ueEstimator_negEntropyPotential`,
  `integral_ueEstimator_negEntropyPotential`, and `integral_ueEstimator_negEntropyPotential_padded`
  for positive-output padded estimators).

## Main declarations

- `Papers.arxiv_2212_01943.hudson_lemma_1d`,
  `Papers.arxiv_2212_01943.integrable_natCast_mul_sub_one_poissonMeasure`: one-dimensional
  Poisson Hudson identity and shifted integrability.
- `Papers.arxiv_2212_01943.shiftDownCount`: coordinatewise decrement `y - e_i` on count
  vectors `Fin n → ℕ`.
- `Papers.arxiv_2212_01943.hudson_lemma`, `Papers.arxiv_2212_01943.hudson_lemma_euclid`,
  `Papers.arxiv_2212_01943.integrable_coord_mul_shiftDownCount`: multivariate Poisson Hudson
  identity (`lem:hudson`, `eq:hudson`).
- `Papers.arxiv_2212_01943.ueEstimator`, `Papers.arxiv_2212_01943.shiftedEstimatorMinus`,
  `Papers.arxiv_2212_01943.ueEstimatorLit`: general unbiased Bregman test error estimator and its
  diagonally shifted form (`eq:ue_bregman`).
- `Papers.arxiv_2212_01943.IsSeparablePotential`,
  `Papers.arxiv_2212_01943.partialDeriv_eq_of_isSeparablePotential`,
  `Papers.arxiv_2212_01943.ueEstimatorLit_eq_ueEstimator_of_separable`: coordinatewise
  separability and equivalence of `ueEstimatorLit` and `ueEstimator`.
- `Papers.arxiv_2212_01943.integral_ueEstimator`,
  `Papers.arxiv_2212_01943.integral_ueEstimatorLit_of_separable`: unbiasedness of `ueEstimator`
  and `ueEstimatorLit` (`prop:ue_bregman`).
- `Papers.arxiv_2212_01943.ueEstimator_sqPotential`,
  `Papers.arxiv_2212_01943.integral_ueEstimator_sqPotential`: squared-error specialization
  (`eq:ue_sqr`).
- `Papers.arxiv_2212_01943.ueEstimator_negEntropyPotential`,
  `Papers.arxiv_2212_01943.integral_ueEstimator_negEntropyPotential`,
  `Papers.arxiv_2212_01943.integral_ueEstimator_negEntropyPotential_padded`: Poisson deviance
  specialization (`eq:ue_dev`) and positive-output padded corollary.

## Source correspondence

- `paper.tex`, Sections 1.3–1.4: Equations `(11)`–`(14)`.

## Formalization Notes

In `prop:ue_bregman` (`eq:ue_bregman`), evaluation of `∇ φ` at the diagonal shift
`g_-(Y) = (g_1(Y - e_1), ..., g_n(Y - e_n))` agrees with `∑ i, Y_i * ∇_i φ(g(Y - e_i))` for
coordinatewise separable potentials (including squared loss and Poisson deviance), whereas for
general non-separable differentiable potentials the off-diagonal coordinates of `g(Y - e_i)` enter
`∇_i φ(g(Y - e_i))`; `ueEstimator` formalizes the general estimator from the proof and
`ueEstimatorLit` formalizes the literal diagonally shifted formula `eq:ue_bregman`, proved equal
under `IsSeparablePotential`. Note that `shiftedEstimatorMinus` uses natural-number truncation
`y i - 1 = 0` when `y i = 0` so `(g (shiftDownCount y i))` stays inside interior domains `s` (e.g.
the positive orthant for `negEntropyPotential`); on separable potentials every `y i = 0` term in
`ueEstimatorLit` is annihilated by `(y i : ℝ) = 0`, matching the paper's `g_i(-1) = 0` convention,
while on non-separable potentials boundary-vanishing estimators satisfy both conventions
identically. Both `integral_ueEstimator` and `integral_ueEstimatorLit_of_separable` also make
explicit the integrability of `φ(Y)` and `⟨∇ φ(g(Y)), Y⟩` (as well as `⟨∇ φ(g(Y)), g(Y)⟩`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2212_01943

/-! ### Hudson's lemma for univariate and multivariate Poisson laws -/

/-- If `f : ℕ → ℝ` is integrable against `poissonMeasure r`, then `y ↦ (y : ℝ) * f (y - 1)` is
also integrable against `poissonMeasure r`. -/
theorem integrable_natCast_mul_sub_one_poissonMeasure {r : ℝ≥0} {f : ℕ → ℝ}
    (hf : Integrable f (poissonMeasure r)) :
    Integrable (fun y : ℕ ↦ (y : ℝ) * f (y - 1)) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff] at hf ⊢
  rw [← summable_nat_add_iff 1]
  have heq : (fun k : ℕ ↦ Real.exp (-(r : ℝ)) * (r : ℝ) ^ (k + 1) /
      ((Nat.factorial (k + 1) : ℕ) : ℝ) * ‖((k + 1 : ℕ) : ℝ) * f (k + 1 - 1)‖) =
      fun k : ℕ ↦ (r : ℝ) *
        (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / ((Nat.factorial k : ℕ) : ℝ) * ‖f k‖) := by
    ext k
    have hfac : ((Nat.factorial (k + 1) : ℕ) : ℝ) =
        ((k + 1 : ℕ) : ℝ) * ((Nat.factorial k : ℕ) : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [Nat.add_sub_cancel, norm_mul, Real.norm_natCast, hfac, pow_succ]
    field_simp
  rw [heq]
  exact hf.mul_left (r : ℝ)

/-- **One-dimensional Hudson's lemma** for the Poisson distribution: for `r : ℝ≥0` and
`f : ℕ → ℝ` integrable under `poissonMeasure r`, `r * E[f(Y)] = E[Y * f(Y - 1)]`. -/
theorem hudson_lemma_1d {r : ℝ≥0} {f : ℕ → ℝ} (hf : Integrable f (poissonMeasure r)) :
    (r : ℝ) * ∫ y : ℕ, f y ∂poissonMeasure r =
      ∫ y : ℕ, (y : ℝ) * f (y - 1) ∂poissonMeasure r := by
  have hf_shift : Integrable (fun y : ℕ ↦ (y : ℝ) * f (y - 1)) (poissonMeasure r) :=
    integrable_natCast_mul_sub_one_poissonMeasure hf
  have hsum : Summable (fun y : ℕ ↦
      Real.exp (-(r : ℝ)) * (r : ℝ) ^ y / ((Nat.factorial y : ℕ) : ℝ) *
        ((y : ℝ) * f (y - 1))) := by
    simpa only [smul_eq_mul] using (hasSum_integral_poissonMeasure hf_shift).summable
  rw [integral_poissonMeasure, integral_poissonMeasure]
  simp only [smul_eq_mul]
  rw [hsum.tsum_eq_zero_add, Nat.cast_zero, zero_mul, mul_zero, zero_add, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hfac : ((Nat.factorial (k + 1) : ℕ) : ℝ) =
      ((k + 1 : ℕ) : ℝ) * ((Nat.factorial k : ℕ) : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [Nat.add_sub_cancel, hfac, pow_succ]
  field_simp

/-- Coordinatewise downward shift `y - e_i` on count vectors `Fin n → ℕ` (clamped at `0` via
natural-number subtraction). -/
def shiftDownCount {n : ℕ} (y : Fin n → ℕ) (i : Fin n) : Fin n → ℕ :=
  Function.update y i (y i - 1)

/-- Definitional unfolding of `shiftDownCount`. -/
theorem shiftDownCount_def {n : ℕ} (y : Fin n → ℕ) (i : Fin n) :
    shiftDownCount y i = Function.update y i (y i - 1) :=
  rfl

/-- Coordinate evaluation of `shiftDownCount y i` at the shifted coordinate `i`. -/
@[simp]
theorem shiftDownCount_apply_self {n : ℕ} (y : Fin n → ℕ) (i : Fin n) :
    shiftDownCount y i i = y i - 1 := by
  rw [shiftDownCount_def]
  exact Function.update_self i (y i - 1) y

/-- Coordinate evaluation of `shiftDownCount y i` at any coordinate `j ≠ i`. -/
@[simp]
theorem shiftDownCount_apply_ne {n : ℕ} (y : Fin n → ℕ) {i j : Fin n} (hij : j ≠ i) :
    shiftDownCount y i j = y j := by
  rw [shiftDownCount_def]
  exact Function.update_of_ne hij (y i - 1) y

private lemma insertNth_eval_self {m : ℕ} (i : Fin (m + 1)) (k : ℕ) (y' : Fin m → ℕ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℕ) i).symm (k, y') i = k := by
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply]

private lemma shiftDownCount_insertNth {m : ℕ} (i : Fin (m + 1)) (k : ℕ) (y' : Fin m → ℕ) :
    shiftDownCount
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℕ) i).symm (k, y')) i =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℕ) i).symm (k - 1, y') := by
  ext j
  refine Fin.succAboveCases i ?_ (fun j' ↦ ?_) j
  · simp [shiftDownCount_apply_self, MeasurableEquiv.piFinSuccAbove_symm_apply]
  · simp [Fin.succAbove_ne i j', MeasurableEquiv.piFinSuccAbove_symm_apply]

/-- If `g : (Fin n → ℕ) → ℝ` is integrable under `poissonVecMeasure μ`, then so is
`y ↦ (y i : ℝ) * g (shiftDownCount y i)` for every coordinate `i : Fin n`. -/
theorem integrable_coord_mul_shiftDownCount {n : ℕ} {μ : Fin n → ℝ≥0}
    {g : (Fin n → ℕ) → ℝ} (i : Fin n) (hg : Integrable g (poissonVecMeasure μ)) :
    Integrable (fun y : Fin n → ℕ ↦ (y i : ℝ) * g (shiftDownCount y i))
      (poissonVecMeasure μ) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    let e : ℕ × (Fin m → ℕ) ≃ᵐ (Fin (m + 1) → ℕ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℕ) i).symm
    let P_i : Measure ℕ := poissonMeasure (μ i)
    let P_rest : Measure (Fin m → ℕ) :=
      Measure.pi fun j : Fin m ↦ poissonMeasure (μ (i.succAbove j))
    have hmp : MeasurePreserving e (P_i.prod P_rest) (poissonVecMeasure μ) :=
      (measurePreserving_piFinSuccAbove (fun j ↦ poissonMeasure (μ j)) i).symm
    have hF : Integrable (fun p : ℕ × (Fin m → ℕ) ↦ g (e p)) (P_i.prod P_rest) :=
      hmp.integrable_comp_emb e.measurableEmbedding |>.mpr hg
    have hF_slice : ∀ᵐ y' ∂P_rest, Integrable (fun k : ℕ ↦ g (e (k, y'))) P_i := hF.prod_left_ae
    have hF_norm : Integrable (fun y' : Fin m → ℕ ↦ ∫ k : ℕ, ‖g (e (k, y'))‖ ∂P_i) P_rest :=
      hF.integral_norm_prod_right
    rw [← hmp.integrable_comp_emb e.measurableEmbedding]
    have heq : ((fun y : Fin (m + 1) → ℕ ↦ (y i : ℝ) * g (shiftDownCount y i)) ∘ e) =
        fun p : ℕ × (Fin m → ℕ) ↦ (p.1 : ℝ) * g (e (p.1 - 1, p.2)) := by
      ext ⟨k, y'⟩; simp only [Function.comp_apply, e]
      rw [insertNth_eval_self, shiftDownCount_insertNth]
    rw [heq, integrable_prod_iff' Measurable.of_discrete.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [hF_slice] with y' hy'
      exact integrable_natCast_mul_sub_one_poissonMeasure hy'
    · refine (hF_norm.const_mul (μ i : ℝ)).congr ?_
      filter_upwards [hF_slice] with y' hy'
      simpa only [norm_mul, Real.norm_natCast] using hudson_lemma_1d hy'.norm

/-- **Hudson's lemma** (`lem:hudson`, `eq:hudson`) for independent Poisson random vectors
`Y ~ Pois(μ)`: for any `g : (Fin n → ℕ) → ℝ` integrable under `poissonVecMeasure μ` and any
coordinate `i : Fin n`, `μ_i * E[g(Y)] = E[Y_i * g(Y - e_i)]`. -/
theorem hudson_lemma {n : ℕ} {μ : Fin n → ℝ≥0} {g : (Fin n → ℕ) → ℝ} (i : Fin n)
    (hg : Integrable g (poissonVecMeasure μ)) :
    (μ i : ℝ) * ∫ y : Fin n → ℕ, g y ∂poissonVecMeasure μ =
      ∫ y : Fin n → ℕ, (y i : ℝ) * g (shiftDownCount y i) ∂poissonVecMeasure μ := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    have hg_shift := integrable_coord_mul_shiftDownCount i hg
    let e : ℕ × (Fin m → ℕ) ≃ᵐ (Fin (m + 1) → ℕ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℕ) i).symm
    let P_i : Measure ℕ := poissonMeasure (μ i)
    let P_rest : Measure (Fin m → ℕ) :=
      Measure.pi fun j : Fin m ↦ poissonMeasure (μ (i.succAbove j))
    have hmp : MeasurePreserving e (P_i.prod P_rest) (poissonVecMeasure μ) :=
      (measurePreserving_piFinSuccAbove (fun j ↦ poissonMeasure (μ j)) i).symm
    have hF : Integrable (fun p : ℕ × (Fin m → ℕ) ↦ g (e p)) (P_i.prod P_rest) :=
      hmp.integrable_comp_emb e.measurableEmbedding |>.mpr hg
    have hGrw : (fun p : ℕ × (Fin m → ℕ) ↦ ((e p) i : ℝ) * g (shiftDownCount (e p) i)) =
        fun p : ℕ × (Fin m → ℕ) ↦ (p.1 : ℝ) * g (e (p.1 - 1, p.2)) := by
      ext ⟨k, y'⟩; simp only [e]; rw [insertNth_eval_self, shiftDownCount_insertNth]
    have hG : Integrable (fun p : ℕ × (Fin m → ℕ) ↦ (p.1 : ℝ) * g (e (p.1 - 1, p.2)))
        (P_i.prod P_rest) :=
      hGrw ▸ (hmp.integrable_comp_emb e.measurableEmbedding |>.mpr hg_shift)
    rw [← hmp.integral_comp', ← hmp.integral_comp', hGrw, integral_prod_symm _ hF,
      ← integral_const_mul, integral_prod_symm _ hG]
    refine integral_congr_ae ?_
    filter_upwards [hF.prod_left_ae] with y' hy'
    exact hudson_lemma_1d hy'

/-- Euclidean-valued wrapper for **Hudson's lemma** (`lem:hudson`, `eq:hudson`): for
`g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)` with `i`-th coordinate integrable under
`poissonVecMeasure μ`, `μ_i * E[g_i(Y)] = E[Y_i * g_i(Y - e_i)]`. -/
theorem hudson_lemma_euclid {n : ℕ} {μ : Fin n → ℝ≥0}
    {g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)} (i : Fin n)
    (hg : Integrable (fun y : Fin n → ℕ ↦ (g y) i) (poissonVecMeasure μ)) :
    (μ i : ℝ) * ∫ y : Fin n → ℕ, (g y) i ∂poissonVecMeasure μ =
      ∫ y : Fin n → ℕ, (y i : ℝ) * (g (shiftDownCount y i)) i ∂poissonVecMeasure μ :=
  hudson_lemma i hg

/-! ### Unbiased Bregman test error estimator and separable potentials -/

/-- General unbiased Bregman test error estimator (`prop:ue_bregman` proof, `paper.tex:1575–1576`):
`UE(g)(y) = D_φ(y, g(y)) + ∑ i, y_i ∂_i φ(g(y)) - ∑ i, y_i ∂_i φ(g(y - e_i))`. -/
def ueEstimator {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)) (y : Fin n → ℕ) : ℝ :=
  bregmanDivergence φ (natVecToEuclid y) (g y) +
    ∑ i : Fin n, (y i : ℝ) * partialDeriv φ i (g y) -
    ∑ i : Fin n, (y i : ℝ) * partialDeriv φ i (g (shiftDownCount y i))

/-- Definitional unfolding of `ueEstimator`. -/
theorem ueEstimator_def {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)) (y : Fin n → ℕ) :
    ueEstimator φ g y =
      bregmanDivergence φ (natVecToEuclid y) (g y) +
        ∑ i : Fin n, (y i : ℝ) * partialDeriv φ i (g y) -
        ∑ i : Fin n, (y i : ℝ) * partialDeriv φ i (g (shiftDownCount y i)) :=
  rfl

/-- Diagonal coordinate-shifted estimator `g_-(y) = (g_1(y - e_1), ..., g_n(y - e_n))`
(`prop:ue_bregman`). -/
def shiftedEstimatorMinus {n : ℕ} (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n))
    (y : Fin n → ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ (g (shiftDownCount y i)) i)

/-- Definitional unfolding of `shiftedEstimatorMinus`. -/
theorem shiftedEstimatorMinus_def {n : ℕ} (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n))
    (y : Fin n → ℕ) :
    shiftedEstimatorMinus g y = WithLp.toLp 2 (fun i ↦ (g (shiftDownCount y i)) i) :=
  rfl

/-- Coordinate evaluation of `shiftedEstimatorMinus`. -/
@[simp]
theorem shiftedEstimatorMinus_apply {n : ℕ} (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n))
    (y : Fin n → ℕ) (i : Fin n) :
    shiftedEstimatorMinus g y i = (g (shiftDownCount y i)) i :=
  rfl

/-- Literal unbiased Bregman test error estimator `eq:ue_bregman` evaluating `∇ φ` at the
diagonally shifted vector `g_-(y) = shiftedEstimatorMinus g y`. -/
def ueEstimatorLit {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)) (y : Fin n → ℕ) : ℝ :=
  bregmanDivergence φ (natVecToEuclid y) (g y) +
    (∑ i : Fin n, partialDeriv φ i (g y) * (y i : ℝ)) -
    ∑ i : Fin n, partialDeriv φ i (shiftedEstimatorMinus g y) * (y i : ℝ)

/-- Definitional unfolding of `ueEstimatorLit`. -/
theorem ueEstimatorLit_def {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)) (y : Fin n → ℕ) :
    ueEstimatorLit φ g y =
      bregmanDivergence φ (natVecToEuclid y) (g y) +
        (∑ i : Fin n, partialDeriv φ i (g y) * (y i : ℝ)) -
        ∑ i : Fin n, partialDeriv φ i (shiftedEstimatorMinus g y) * (y i : ℝ) :=
  rfl

/-- Coordinatewise separability of a potential `φ : EuclideanSpace ℝ (Fin n) → ℝ` on an open
Cartesian box domain `s ⊆ EuclideanSpace ℝ (Fin n)`. -/
def IsSeparablePotential {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ (U : Fin n → Set ℝ) (ψ : Fin n → ℝ → ℝ),
    (∀ i : Fin n, IsOpen (U i)) ∧
    s = {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ U i} ∧
    (∀ i : Fin n, ∀ t ∈ U i, DifferentiableAt ℝ (ψ i) t) ∧
    ∀ x ∈ s, φ x = ∑ i : Fin n, ψ i (x i)

/-- Definitional unfolding of `IsSeparablePotential`. -/
theorem isSeparablePotential_def {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin n))) :
    IsSeparablePotential φ s ↔
      ∃ (U : Fin n → Set ℝ) (ψ : Fin n → ℝ → ℝ),
        (∀ i : Fin n, IsOpen (U i)) ∧
        s = {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ U i} ∧
        (∀ i : Fin n, ∀ t ∈ U i, DifferentiableAt ℝ (ψ i) t) ∧
        ∀ x ∈ s, φ x = ∑ i : Fin n, ψ i (x i) :=
  Iff.rfl

private lemma partialDeriv_eq_deriv_of_isSeparablePotential {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {s : Set (EuclideanSpace ℝ (Fin n))}
    {U : Fin n → Set ℝ} {ψ : Fin n → ℝ → ℝ}
    (hU : ∀ i : Fin n, IsOpen (U i))
    (hs : s = {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ U i})
    (hψ : ∀ i : Fin n, ∀ t ∈ U i, DifferentiableAt ℝ (ψ i) t)
    (hφ : ∀ x ∈ s, φ x = ∑ i : Fin n, ψ i (x i))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ s) (i : Fin n) :
    partialDeriv φ i x = deriv (ψ i) (x i) := by
  have hs_open : IsOpen s := by
    rw [hs]
    have heq : {x : EuclideanSpace ℝ (Fin n) | ∀ j : Fin n, x j ∈ U j} =
        ⋂ j : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x j) ⁻¹' U j := by
      ext z
      simp
    rw [heq]
    exact isOpen_iInter_of_finite fun j ↦ (hU j).preimage (PiLp.continuous_apply 2 _ j)
  have hev : φ =ᶠ[𝓝 x] fun z : EuclideanSpace ℝ (Fin n) ↦ ∑ j : Fin n, ψ j (z j) :=
    Filter.eventuallyEq_of_mem (hs_open.mem_nhds hx) hφ
  let projCLM : Fin n → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fun j ↦ PiLp.proj 2 (fun _ : Fin n ↦ ℝ) j
  have hsum : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ∑ j : Fin n, ψ j (z j))
      (∑ j : Fin n, deriv (ψ j) (x j) • projCLM j) x := by
    simpa only [Finset.sum_fn] using HasFDerivAt.sum fun j _ ↦ by
      have hx_mem : x j ∈ U j := by
        rw [hs] at hx
        exact hx j
      exact (hψ j (x j) hx_mem).hasDerivAt.comp_hasFDerivAt x (projCLM j).hasFDerivAt
  rw [partialDeriv_def, hev.fderiv_eq, hsum.fderiv]
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, projCLM,
    PiLp.proj_apply, smul_eq_mul, EuclideanSpace.single]
  simp

/-- For a coordinatewise separable potential on `s`, the `i`-th partial derivative at any point
`x ∈ s` depends only on the `i`-th coordinate `x i`. -/
theorem partialDeriv_eq_of_isSeparablePotential {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {s : Set (EuclideanSpace ℝ (Fin n))}
    (hφ : IsSeparablePotential φ s) {i : Fin n} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ s) (hy : y ∈ s) (hxy : x i = y i) :
    partialDeriv φ i x = partialDeriv φ i y := by
  obtain ⟨U, ψ, hU, hs, hψ, hφ_eq⟩ := hφ
  rw [partialDeriv_eq_deriv_of_isSeparablePotential hU hs hψ hφ_eq hx i,
    partialDeriv_eq_deriv_of_isSeparablePotential hU hs hψ hφ_eq hy i, hxy]

/-- On any coordinatewise separable potential `φ` over `s`, the literal estimator `ueEstimatorLit`
coincides pointwise with `ueEstimator` whenever all single-coordinate shifts
`g (shiftDownCount y i)` lie in `s`. -/
theorem ueEstimatorLit_eq_ueEstimator_of_separable {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {s : Set (EuclideanSpace ℝ (Fin n))}
    (hφ : IsSeparablePotential φ s) (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n))
    (y : Fin n → ℕ) (hgs : ∀ i : Fin n, g (shiftDownCount y i) ∈ s) :
    ueEstimatorLit φ g y = ueEstimator φ g y := by
  obtain ⟨U, ψ, hU, hs, hψ, hφ_eq⟩ := hφ
  have hshift_mem : shiftedEstimatorMinus g y ∈ s := by
    rw [hs]
    intro i
    rw [shiftedEstimatorMinus_apply]
    have hi := hgs i
    rw [hs] at hi
    exact hi i
  rw [ueEstimatorLit_def, ueEstimator_def]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm]
    congr 1
    exact partialDeriv_eq_of_isSeparablePotential ⟨U, ψ, hU, hs, hψ, hφ_eq⟩
      hshift_mem (hgs i) (shiftedEstimatorMinus_apply g y i)

/-- `sqPotential` is coordinatewise separable on `Set.univ`. -/
theorem isSeparablePotential_sqPotential {n : ℕ} :
    IsSeparablePotential (sqPotential (n := n)) univ := by
  refine ⟨fun _ ↦ univ, fun _ t ↦ t ^ 2, fun _ ↦ isOpen_univ, ?_, ?_, ?_⟩
  · ext x
    simp
  · intro _ t _
    exact differentiableAt_pow 2
  · intro x _
    rw [sqPotential_def, EuclideanSpace.norm_sq_eq]
    simp

/-- `negEntropyPotential` is coordinatewise separable on the positive orthant
`{x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 < x i}`. -/
theorem isSeparablePotential_negEntropyPotential {n : ℕ} :
    IsSeparablePotential (negEntropyPotential (n := n))
      {x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 < x i} := by
  refine ⟨fun _ ↦ Ioi 0, fun _ t ↦ 2 * (t * (Real.log t - 1)), fun _ ↦ isOpen_Ioi, rfl,
    ?_, ?_⟩
  · intro _ t ht
    have ht0 : t ≠ 0 := (mem_Ioi.mp ht).ne'
    fun_prop (disch := exact ht0)
  · intro x _
    rw [negEntropyPotential_def, Finset.mul_sum]

private lemma integrable_bregmanDivergence_diag {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {μ : Fin n → ℝ≥0} {g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)}
    (hφY : Integrable (fun y : Fin n → ℕ ↦ φ (natVecToEuclid y)) (poissonVecMeasure μ))
    (hφg : Integrable (fun y : Fin n → ℕ ↦ φ (g y)) (poissonVecMeasure μ))
    (hgg : Integrable (fun y : Fin n → ℕ ↦ ∑ i : Fin n, partialDeriv φ i (g y) * (g y) i)
      (poissonVecMeasure μ))
    (hgradY : ∀ i : Fin n,
      Integrable (fun y : Fin n → ℕ ↦ (y i : ℝ) * partialDeriv φ i (g y))
        (poissonVecMeasure μ)) :
    Integrable (fun y : Fin n → ℕ ↦ bregmanDivergence φ (natVecToEuclid y) (g y))
      (poissonVecMeasure μ) := by
  have heq : (fun y : Fin n → ℕ ↦ bregmanDivergence φ (natVecToEuclid y) (g y)) =
      fun y : Fin n → ℕ ↦
        φ (natVecToEuclid y) - φ (g y) -
          (∑ i : Fin n, (y i : ℝ) * partialDeriv φ i (g y)) +
          (∑ i : Fin n, partialDeriv φ i (g y) * (g y) i) := by
    ext y
    rw [bregmanDivergence_eq_sum]
    simp only [natVecToEuclid_apply, mul_sub, Finset.sum_sub_distrib]
    have hcomm : (∑ i : Fin n, partialDeriv φ i (g y) * (y i : ℝ)) =
        ∑ i : Fin n, (y i : ℝ) * partialDeriv φ i (g y) :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hcomm]
    ring
  rw [heq]
  exact ((hφY.sub hφg).sub (integrable_finsetSum Finset.univ fun i _ ↦ hgradY i)).add hgg

/-- Integrability of `ueEstimator φ g` under `poissonVecMeasure μ`. -/
theorem integrable_ueEstimator {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {μ : Fin n → ℝ≥0} {g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)}
    (hφY : Integrable (fun y : Fin n → ℕ ↦ φ (natVecToEuclid y)) (poissonVecMeasure μ))
    (hφg : Integrable (fun y : Fin n → ℕ ↦ φ (g y)) (poissonVecMeasure μ))
    (hgg : Integrable (fun y : Fin n → ℕ ↦ ∑ i : Fin n, partialDeriv φ i (g y) * (g y) i)
      (poissonVecMeasure μ))
    (hgrad : ∀ i : Fin n, Integrable (fun y : Fin n → ℕ ↦ partialDeriv φ i (g y))
      (poissonVecMeasure μ))
    (hgradY : ∀ i : Fin n,
      Integrable (fun y : Fin n → ℕ ↦ (y i : ℝ) * partialDeriv φ i (g y))
        (poissonVecMeasure μ)) :
    Integrable (ueEstimator φ g) (poissonVecMeasure μ) := by
  have hbreg := integrable_bregmanDivergence_diag hφY hφg hgg hgradY
  have hsum1 := integrable_finsetSum Finset.univ fun i _ ↦ hgradY i
  have hsum2 := integrable_finsetSum Finset.univ fun i _ ↦
    integrable_coord_mul_shiftDownCount i (hgrad i)
  exact (hbreg.add hsum1).sub hsum2

/-- **Unbiased Bregman test error estimation** (repaired `prop:ue_bregman`, `eq:ue_bregman`):
under integrability of `φ(Y)`, `φ(g(Y))`, `⟨∇ φ(g(Y)), g(Y)⟩`, `∇_i φ(g(Y))`, and
`Y_i ∇_i φ(g(Y))`, the estimator `ueEstimator φ g Y` has expectation equal to `testError φ μ g`. -/
theorem integral_ueEstimator {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {μ : Fin n → ℝ≥0} {g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)}
    (hφY : Integrable (fun y : Fin n → ℕ ↦ φ (natVecToEuclid y)) (poissonVecMeasure μ))
    (hφg : Integrable (fun y : Fin n → ℕ ↦ φ (g y)) (poissonVecMeasure μ))
    (hgg : Integrable (fun y : Fin n → ℕ ↦ ∑ i : Fin n, partialDeriv φ i (g y) * (g y) i)
      (poissonVecMeasure μ))
    (hgrad : ∀ i : Fin n, Integrable (fun y : Fin n → ℕ ↦ partialDeriv φ i (g y))
      (poissonVecMeasure μ))
    (hgradY : ∀ i : Fin n,
      Integrable (fun y : Fin n → ℕ ↦ (y i : ℝ) * partialDeriv φ i (g y))
        (poissonVecMeasure μ)) :
    ∫ y : Fin n → ℕ, ueEstimator φ g y ∂poissonVecMeasure μ = testError φ μ g := by
  have hgradY' : ∀ i : Fin n,
      Integrable (fun y : Fin n → ℕ ↦ partialDeriv φ i (g y) * (y i : ℝ))
        (poissonVecMeasure μ) := fun i ↦ by
    simpa only [mul_comm] using hgradY i
  have hefron := efron_optimism_bregman hφY hφg hgg hgrad hgradY'
  have hbreg := integrable_bregmanDivergence_diag hφY hφg hgg hgradY
  have hsum1 : Integrable (fun y : Fin n → ℕ ↦ ∑ i : Fin n, (y i : ℝ) * partialDeriv φ i (g y))
      (poissonVecMeasure μ) :=
    integrable_finsetSum Finset.univ fun i _ ↦ hgradY i
  have hsum2_each : ∀ i : Fin n,
      Integrable (fun y : Fin n → ℕ ↦ (y i : ℝ) * partialDeriv φ i (g (shiftDownCount y i)))
        (poissonVecMeasure μ) :=
    fun i ↦ integrable_coord_mul_shiftDownCount i (hgrad i)
  have hsum2 : Integrable (fun y : Fin n → ℕ ↦
      ∑ i : Fin n, (y i : ℝ) * partialDeriv φ i (g (shiftDownCount y i)))
      (poissonVecMeasure μ) :=
    integrable_finsetSum Finset.univ fun i _ ↦ hsum2_each i
  have hint_eq : (∫ y : Fin n → ℕ, ueEstimator φ g y ∂poissonVecMeasure μ) =
      (∫ y : Fin n → ℕ, bregmanDivergence φ (natVecToEuclid y) (g y) ∂poissonVecMeasure μ) +
        (∫ y : Fin n → ℕ, ∑ i : Fin n, (y i : ℝ) * partialDeriv φ i (g y)
          ∂poissonVecMeasure μ) -
        (∫ y : Fin n → ℕ,
          ∑ i : Fin n, (y i : ℝ) * partialDeriv φ i (g (shiftDownCount y i))
            ∂poissonVecMeasure μ) := by
    calc
      (∫ y : Fin n → ℕ, ueEstimator φ g y ∂poissonVecMeasure μ) =
          ∫ y : Fin n → ℕ,
            ((bregmanDivergence φ (natVecToEuclid y) (g y) +
              ∑ i : Fin n, (y i : ℝ) * partialDeriv φ i (g y)) -
              ∑ i : Fin n, (y i : ℝ) * partialDeriv φ i (g (shiftDownCount y i)))
            ∂poissonVecMeasure μ := by
        simp only [ueEstimator_def]
      _ = (∫ y : Fin n → ℕ,
            (bregmanDivergence φ (natVecToEuclid y) (g y) +
              ∑ i : Fin n, (y i : ℝ) * partialDeriv φ i (g y)) ∂poissonVecMeasure μ) -
          (∫ y : Fin n → ℕ,
            ∑ i : Fin n, (y i : ℝ) * partialDeriv φ i (g (shiftDownCount y i))
              ∂poissonVecMeasure μ) :=
        integral_sub (hbreg.add hsum1) hsum2
      _ = _ := by rw [integral_add hbreg hsum1]
  have hhudson_sum : (∫ y : Fin n → ℕ,
      ∑ i : Fin n, (y i : ℝ) * partialDeriv φ i (g (shiftDownCount y i)) ∂poissonVecMeasure μ) =
      ∫ y : Fin n → ℕ, ∑ i : Fin n, partialDeriv φ i (g y) * (μ i : ℝ)
        ∂poissonVecMeasure μ := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ hsum2_each i,
      integral_finsetSum Finset.univ fun i _ ↦ (hgrad i).mul_const (μ i : ℝ)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hudson_lemma i (hgrad i), integral_mul_const, mul_comm]
  have hcomm_sum : (∫ y : Fin n → ℕ,
      ∑ i : Fin n, (y i : ℝ) * partialDeriv φ i (g y) ∂poissonVecMeasure μ) =
      ∫ y : Fin n → ℕ, ∑ i : Fin n, partialDeriv φ i (g y) * (y i : ℝ)
        ∂poissonVecMeasure μ := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
  linarith

/-- **Unbiased Bregman test error estimation for separable potentials** (verbatim
`prop:ue_bregman`, `eq:ue_bregman`): when `φ` is coordinatewise separable on `s` and `g` takes
values in `s`, the literal diagonally shifted estimator `ueEstimatorLit φ g Y` has expectation
equal to `testError φ μ g`. -/
theorem integral_ueEstimatorLit_of_separable {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {s : Set (EuclideanSpace ℝ (Fin n))}
    {μ : Fin n → ℝ≥0} {g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)}
    (hφ : IsSeparablePotential φ s)
    (hg : ∀ y : Fin n → ℕ, g y ∈ s)
    (hφY : Integrable (fun y : Fin n → ℕ ↦ φ (natVecToEuclid y)) (poissonVecMeasure μ))
    (hφg : Integrable (fun y : Fin n → ℕ ↦ φ (g y)) (poissonVecMeasure μ))
    (hgg : Integrable (fun y : Fin n → ℕ ↦ ∑ i : Fin n, partialDeriv φ i (g y) * (g y) i)
      (poissonVecMeasure μ))
    (hgrad : ∀ i : Fin n, Integrable (fun y : Fin n → ℕ ↦ partialDeriv φ i (g y))
      (poissonVecMeasure μ))
    (hgradY : ∀ i : Fin n,
      Integrable (fun y : Fin n → ℕ ↦ (y i : ℝ) * partialDeriv φ i (g y))
        (poissonVecMeasure μ)) :
    ∫ y : Fin n → ℕ, ueEstimatorLit φ g y ∂poissonVecMeasure μ = testError φ μ g := by
  have heq : ueEstimatorLit φ g = ueEstimator φ g := by
    ext y
    exact ueEstimatorLit_eq_ueEstimator_of_separable hφ g y fun i ↦ hg (shiftDownCount y i)
  rw [heq]
  exact integral_ueEstimator hφY hφg hgg hgrad hgradY

/-! ### Squared Euclidean loss and Poisson deviance specializations -/

/-- Closed-form unbiased test error estimator under squared Euclidean loss (`eq:ue_sqr`):
`UE^sqr(Y) = ‖Y‖₂² + ‖g(Y)‖₂² - 2 ⟨g_-(Y), Y⟩`. -/
theorem ueEstimator_sqPotential {n : ℕ} (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n))
    (y : Fin n → ℕ) :
    ueEstimator sqPotential g y =
      ‖natVecToEuclid y‖ ^ 2 + ‖g y‖ ^ 2 -
        2 * ∑ i : Fin n, (g (shiftDownCount y i)) i * (y i : ℝ) := by
  rw [ueEstimator_def, bregmanDivergence_sqPotential, norm_sub_sq_real]
  simp only [partialDeriv_sqPotential, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, natVecToEuclid_apply]
  have hcomm : (∑ i : Fin n, (g y) i * (y i : ℝ)) = ∑ i : Fin n, (y i : ℝ) * (g y) i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have h1 : (∑ i : Fin n, (y i : ℝ) * (2 * (g y) i)) =
      2 * ∑ i : Fin n, (y i : ℝ) * (g y) i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : (∑ i : Fin n, (y i : ℝ) * (2 * (g (shiftDownCount y i)) i)) =
      2 * ∑ i : Fin n, (g (shiftDownCount y i)) i * (y i : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hcomm, h1, h2]
  ring

/-- Closed-form literal unbiased test error estimator under squared Euclidean loss (`eq:ue_sqr`). -/
theorem ueEstimatorLit_sqPotential {n : ℕ} (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n))
    (y : Fin n → ℕ) :
    ueEstimatorLit sqPotential g y =
      ‖natVecToEuclid y‖ ^ 2 + ‖g y‖ ^ 2 -
        2 * ∑ i : Fin n, (g (shiftDownCount y i)) i * (y i : ℝ) := by
  rw [ueEstimatorLit_eq_ueEstimator_of_separable isSeparablePotential_sqPotential g y
    (fun _ ↦ mem_univ _), ueEstimator_sqPotential]

/-- Unbiasedness of `ueEstimator sqPotential g` for squared-error test error whenever
`E[‖g(Y)‖₂²] < ∞`. -/
theorem integral_ueEstimator_sqPotential {n : ℕ} {μ : Fin n → ℝ≥0}
    {g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)}
    (hg : Integrable (fun y : Fin n → ℕ ↦ ‖g y‖ ^ 2) (poissonVecMeasure μ)) :
    ∫ y : Fin n → ℕ, ueEstimator sqPotential g y ∂poissonVecMeasure μ =
      testError sqPotential μ g := by
  set P := poissonVecMeasure μ
  have hY2 : ∀ i : Fin n, Integrable (fun y : Fin n → ℕ ↦ (y i : ℝ) ^ 2) P := fun i ↦
    (memLp_coord_poissonVecMeasure μ i 2).integrable_sq
  have hφY : Integrable (fun y : Fin n → ℕ ↦ sqPotential (natVecToEuclid y)) P := by
    rw [show (fun y : Fin n → ℕ ↦ sqPotential (natVecToEuclid y)) =
        fun y : Fin n → ℕ ↦ ∑ i : Fin n, (y i : ℝ) ^ 2 by
      ext y; rw [sqPotential_def, EuclideanSpace.norm_sq_eq]; simp]
    exact integrable_finsetSum Finset.univ fun i _ ↦ hY2 i
  have hφg : Integrable (fun y : Fin n → ℕ ↦ sqPotential (g y)) P := by
    simpa only [sqPotential_def] using hg
  have hgg : Integrable (fun y : Fin n → ℕ ↦
      ∑ i : Fin n, partialDeriv sqPotential i (g y) * (g y) i) P := by
    rw [show (fun y : Fin n → ℕ ↦
        ∑ i : Fin n, partialDeriv sqPotential i (g y) * (g y) i) =
        fun y : Fin n → ℕ ↦ 2 * ‖g y‖ ^ 2 by
      ext y
      simp only [partialDeriv_sqPotential, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring]
    exact hg.const_mul 2
  have hgrad : ∀ i : Fin n,
      Integrable (fun y : Fin n → ℕ ↦ partialDeriv sqPotential i (g y)) P := fun i ↦ by
    simp only [partialDeriv_sqPotential]
    refine Integrable.const_mul (((integrable_const (1 : ℝ)).add hg).mono'
      Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)) 2
    dsimp only [Pi.add_apply]
    have hcoord : ‖(g y) i‖ ≤ ‖g y‖ := PiLp.norm_apply_le (g y) i
    have hsq : ‖g y‖ ≤ 1 + ‖g y‖ ^ 2 := by
      nlinarith [norm_nonneg (g y), sq_nonneg (‖g y‖ - 1)]
    exact hcoord.trans hsq
  have hgradY : ∀ i : Fin n,
      Integrable (fun y : Fin n → ℕ ↦ (y i : ℝ) * partialDeriv sqPotential i (g y)) P :=
    fun i ↦ by
      rw [show (fun y : Fin n → ℕ ↦ (y i : ℝ) * partialDeriv sqPotential i (g y)) =
          fun y : Fin n → ℕ ↦ 2 * ((y i : ℝ) * (g y) i) by
        ext y; simp only [partialDeriv_sqPotential]; ring]
      refine Integrable.const_mul (((hY2 i).add hg).mono'
        Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)) 2
      dsimp only [Pi.add_apply]
      have hcoord : ‖(g y) i‖ ≤ ‖g y‖ := PiLp.norm_apply_le (g y) i
      rw [norm_mul, Real.norm_natCast]
      nlinarith [Nat.cast_nonneg (α := ℝ) (y i), norm_nonneg ((g y) i), norm_nonneg (g y),
        sq_nonneg ((y i : ℝ) - ‖g y‖)]
  exact integral_ueEstimator hφY hφg hgg hgrad hgradY

/-- Closed-form unbiased test error estimator under Poisson deviance loss (`eq:ue_dev`):
when `g` is coordinatewise strictly positive,
`UE^dev(Y) = 2 ∑ i, (Y_i log Y_i - Y_i log g_i(Y - e_i) + g_i(Y) - Y_i)`. -/
theorem ueEstimator_negEntropyPotential {n : ℕ}
    {g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)} (hg : ∀ z i, 0 < (g z) i)
    (y : Fin n → ℕ) :
    ueEstimator negEntropyPotential g y =
      2 * ∑ i : Fin n, ((y i : ℝ) * Real.log (y i) -
        (y i : ℝ) * Real.log ((g (shiftDownCount y i)) i) + (g y) i - (y i : ℝ)) := by
  rw [ueEstimator_def,
    bregmanDivergence_negEntropyPotential (fun i ↦ Nat.cast_nonneg (y i)) (hg y),
    poissonDeviance_def]
  have hsum1 : (∑ i : Fin n, (y i : ℝ) * partialDeriv negEntropyPotential i (g y)) =
      2 * ∑ i : Fin n, (y i : ℝ) * Real.log ((g y) i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [partialDeriv_negEntropyPotential (hg y) i]; ring
  have hsum2 : (∑ i : Fin n,
      (y i : ℝ) * partialDeriv negEntropyPotential i (g (shiftDownCount y i))) =
      2 * ∑ i : Fin n, (y i : ℝ) * Real.log ((g (shiftDownCount y i)) i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [partialDeriv_negEntropyPotential (hg (shiftDownCount y i)) i]; ring
  have hdev : (∑ i : Fin n,
      (natVecToEuclid y i * Real.log (natVecToEuclid y i / (g y) i) + (g y) i -
        natVecToEuclid y i)) =
      ∑ i : Fin n, ((y i : ℝ) * Real.log (y i) - (y i : ℝ) * Real.log ((g y) i) +
        (g y) i - (y i : ℝ)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [natVecToEuclid_apply]
    rcases Nat.eq_zero_or_pos (y i) with hy0 | hypos
    · rw [hy0]; simp
    · have hyr : (0 : ℝ) < (y i : ℝ) := Nat.cast_pos.mpr hypos
      rw [Real.log_div hyr.ne' (hg y i).ne']; ring
  rw [hsum1, hsum2, hdev]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- Closed-form literal unbiased test error estimator under Poisson deviance loss (`eq:ue_dev`). -/
theorem ueEstimatorLit_negEntropyPotential {n : ℕ}
    {g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)} (hg : ∀ z i, 0 < (g z) i)
    (y : Fin n → ℕ) :
    ueEstimatorLit negEntropyPotential g y =
      2 * ∑ i : Fin n, ((y i : ℝ) * Real.log (y i) -
        (y i : ℝ) * Real.log ((g (shiftDownCount y i)) i) + (g y) i - (y i : ℝ)) := by
  rw [ueEstimatorLit_eq_ueEstimator_of_separable isSeparablePotential_negEntropyPotential g y
    (fun i ↦ hg (shiftDownCount y i)), ueEstimator_negEntropyPotential hg]

/-- Unbiasedness of `ueEstimator negEntropyPotential g` for Poisson deviance test error when `g` is
coordinatewise strictly positive. -/
theorem integral_ueEstimator_negEntropyPotential {n : ℕ} {μ : Fin n → ℝ≥0}
    {g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)} (hg : ∀ z i, 0 < (g z) i)
    (hglog : ∀ i : Fin n,
      Integrable (fun y : Fin n → ℕ ↦ (g y) i * Real.log ((g y) i)) (poissonVecMeasure μ))
    (hlog : ∀ i : Fin n,
      Integrable (fun y : Fin n → ℕ ↦ Real.log ((g y) i)) (poissonVecMeasure μ))
    (hYlog : ∀ i : Fin n,
      Integrable (fun y : Fin n → ℕ ↦ (y i : ℝ) * Real.log ((g y) i)) (poissonVecMeasure μ)) :
    ∫ y : Fin n → ℕ, ueEstimator negEntropyPotential g y ∂poissonVecMeasure μ =
      testError negEntropyPotential μ g := by
  set P := poissonVecMeasure μ
  have hY1 := integrable_coord_poissonVecMeasure μ
  have hY2 : ∀ i : Fin n, Integrable (fun y : Fin n → ℕ ↦ (y i : ℝ) ^ 2) P := fun i ↦
    (memLp_coord_poissonVecMeasure μ i 2).integrable_sq
  have hφY : Integrable (fun y : Fin n → ℕ ↦ negEntropyPotential (natVecToEuclid y)) P := by
    rw [show (fun y : Fin n → ℕ ↦ negEntropyPotential (natVecToEuclid y)) =
        fun y : Fin n → ℕ ↦ 2 * ∑ i : Fin n, (y i : ℝ) * (Real.log (y i) - 1) by
      ext y; simp [negEntropyPotential_def]]
    refine Integrable.const_mul (integrable_finsetSum Finset.univ fun i _ ↦ ?_) 2
    refine ((hY2 i).add (hY1 i)).mono'
      Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    dsimp only [Pi.add_apply]
    rcases Nat.eq_zero_or_pos (y i) with hy0 | hypos
    · rw [hy0]; simp
    · have hy1 : (1 : ℝ) ≤ (y i : ℝ) := by exact_mod_cast hypos
      have hlog_nn : 0 ≤ Real.log (y i) := Real.log_nonneg hy1
      have hlog_le : Real.log (y i) ≤ (y i : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have habs : |Real.log (y i) - 1| ≤ (y i : ℝ) + 1 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      rw [norm_mul, Real.norm_natCast, Real.norm_eq_abs]
      nlinarith [Nat.cast_nonneg (α := ℝ) (y i)]
  have hg_int : ∀ i : Fin n, Integrable (fun y : Fin n → ℕ ↦ (g y) i) P := fun i ↦ by
    refine ((integrable_const (Real.exp 1)).add (hglog i).norm).mono'
      Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (hg y i).le]
    rcases le_or_gt ((g y) i) (Real.exp 1) with hle | hgt
    · exact hle.trans (le_add_of_nonneg_right (norm_nonneg _))
    · have h1 : 1 < Real.log ((g y) i) := by
        simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hgt
      have hpos : 0 < (g y) i := hg y i
      have hmul : (g y) i ≤ (g y) i * Real.log ((g y) i) := by nlinarith
      exact hmul.trans (le_trans (le_abs_self _) (le_add_of_nonneg_left (Real.exp_pos 1).le))
  have hφg : Integrable (fun y : Fin n → ℕ ↦ negEntropyPotential (g y)) P := by
    rw [show (fun y : Fin n → ℕ ↦ negEntropyPotential (g y)) =
        fun y : Fin n → ℕ ↦ 2 * ∑ i : Fin n, ((g y) i * Real.log ((g y) i) - (g y) i) by
      ext y; rw [negEntropyPotential_def]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring]
    exact Integrable.const_mul
      (integrable_finsetSum Finset.univ fun i _ ↦ (hglog i).sub (hg_int i)) 2
  have hgg : Integrable (fun y : Fin n → ℕ ↦
      ∑ i : Fin n, partialDeriv negEntropyPotential i (g y) * (g y) i) P := by
    rw [show (fun y : Fin n → ℕ ↦
        ∑ i : Fin n, partialDeriv negEntropyPotential i (g y) * (g y) i) =
        fun y : Fin n → ℕ ↦ 2 * ∑ i : Fin n, (g y) i * Real.log ((g y) i) by
      ext y; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [partialDeriv_negEntropyPotential (hg y) i]; ring]
    exact Integrable.const_mul (integrable_finsetSum Finset.univ fun i _ ↦ hglog i) 2
  have hgrad : ∀ i : Fin n,
      Integrable (fun y : Fin n → ℕ ↦ partialDeriv negEntropyPotential i (g y)) P := fun i ↦ by
    rw [show (fun y : Fin n → ℕ ↦ partialDeriv negEntropyPotential i (g y)) =
        fun y : Fin n → ℕ ↦ 2 * Real.log ((g y) i) by
      ext y; exact partialDeriv_negEntropyPotential (hg y) i]
    exact (hlog i).const_mul 2
  have hgradY : ∀ i : Fin n,
      Integrable (fun y : Fin n → ℕ ↦ (y i : ℝ) * partialDeriv negEntropyPotential i (g y)) P :=
    fun i ↦ by
      rw [show (fun y : Fin n → ℕ ↦ (y i : ℝ) * partialDeriv negEntropyPotential i (g y)) =
          fun y : Fin n → ℕ ↦ 2 * ((y i : ℝ) * Real.log ((g y) i)) by
        ext y; rw [partialDeriv_negEntropyPotential (hg y) i]; ring]
      exact (hYlog i).const_mul 2
  exact integral_ueEstimator hφY hφg hgg hgrad hgradY

/-- Unbiasedness of `ueEstimator negEntropyPotential` for the positive-output padded estimator
`paddedEstimator g c` whenever `0 < c` and `g` is coordinatewise nonnegative
(`paper.tex:608–610`). -/
theorem integral_ueEstimator_negEntropyPotential_padded {n : ℕ} {μ : Fin n → ℝ≥0}
    {g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)} {c : ℝ}
    (hc : 0 < c) (hg : ∀ z i, 0 ≤ (g z) i)
    (hglog : ∀ i : Fin n,
      Integrable (fun y : Fin n → ℕ ↦
        paddedEstimator g c y i * Real.log (paddedEstimator g c y i)) (poissonVecMeasure μ))
    (hlog : ∀ i : Fin n,
      Integrable (fun y : Fin n → ℕ ↦ Real.log (paddedEstimator g c y i))
        (poissonVecMeasure μ))
    (hYlog : ∀ i : Fin n,
      Integrable (fun y : Fin n → ℕ ↦ (y i : ℝ) * Real.log (paddedEstimator g c y i))
        (poissonVecMeasure μ)) :
    ∫ y : Fin n → ℕ, ueEstimator negEntropyPotential (paddedEstimator g c) y
        ∂poissonVecMeasure μ =
      testError negEntropyPotential μ (paddedEstimator g c) :=
  integral_ueEstimator_negEntropyPotential (paddedEstimator_pos hc hg) hglog hlog hYlog

end Papers.arxiv_2212_01943
