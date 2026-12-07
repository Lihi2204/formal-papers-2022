module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nikolas Koumpis, Anastasios Tsiamis, and Dionysios Kalogerias, "State-Output Risk-Constrained
Quadratic Control of Partially Observed Linear Systems", arXiv:2204.08548 (arXiv:2204.08548v1),
https://arxiv.org/abs/2204.08548. Original paper copyright (c) 2022 Nikolas Koumpis, Anastasios
Tsiamis, and Dionysios Kalogerias, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Probability.ConditionalExpectation

import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# State-Output Risk-Constrained Linear Control Model, Filtrations, and Noise Statistics

This module formalizes the stochastic linear state-space system, observation and extended
filtrations, admissible causal control policies, minimum mean square error state estimates and
error covariances, fourth-moment noise regularity, higher-order weighted noise statistics, and the
risk-constrained LQ problem functionals and inflated weight matrices.

## Main declarations

- `Papers.arxiv_2204_08548.quadForm`: matrix-weighted quadratic form `v ⬝ᵥ (M *ᵥ v)` with
  algebraic, symmetry, positivity, congruence, and outer-product trace identities.
- `Papers.arxiv_2204_08548.stateProcess`, `Papers.arxiv_2204_08548.outputProcess`,
  `Papers.arxiv_2204_08548.noiseStateProcess`,
  `Papers.arxiv_2204_08548.forcedStateProcess`,
  `Papers.arxiv_2204_08548.noiseOutputProcess`,
  `Papers.arxiv_2204_08548.forcedOutputProcess`, `stateProcess_eq_noise_add_forced`,
  `outputProcess_eq_noise_add_forced`.
- `Papers.arxiv_2204_08548.obsFiltration`, `Papers.arxiv_2204_08548.extFiltration`,
  `Papers.arxiv_2204_08548.noiseObsFiltration`,
  `Papers.arxiv_2204_08548.IsAdmissibleControl`: filtrations, measurability, and `L²`
  trajectory propagation.
- `Papers.arxiv_2204_08548.stateEstimate`, `Papers.arxiv_2204_08548.statePredNext`,
  `Papers.arxiv_2204_08548.estError`, `Papers.arxiv_2204_08548.predError`,
  `Papers.arxiv_2204_08548.estErrorCov`, `Papers.arxiv_2204_08548.predErrorCov`,
  `Papers.arxiv_2204_08548.crossErrorCov`: conditional estimates, errors, zero conditional
  mean, orthogonality, and conditional quadratic identities.
- `Papers.arxiv_2204_08548.HasFiniteFourthMoment`, `Papers.arxiv_2204_08548.vecMean`,
  `Papers.arxiv_2204_08548.centeredVec`, `Papers.arxiv_2204_08548.covMatrix`,
  `Papers.arxiv_2204_08548.crossCovMatrix`, `Papers.arxiv_2204_08548.combinedNoise`,
  `Papers.arxiv_2204_08548.combinedNoiseCov`,
  `Papers.arxiv_2204_08548.IsNoiseProcessIndependent`,
  `Papers.arxiv_2204_08548.thirdMomentVec`,
  `Papers.arxiv_2204_08548.fourthCentralQuad`,
  `Papers.arxiv_2204_08548.combinedThirdMomentVec`,
  `Papers.arxiv_2204_08548.outputThirdMomentVec`,
  `Papers.arxiv_2204_08548.crossThirdMomentVec`,
  `Papers.arxiv_2204_08548.combinedFourthCentralQuad`,
  `Papers.arxiv_2204_08548.zetaSecondMoment`.
- `Papers.arxiv_2204_08548.lqCost`, `Papers.arxiv_2204_08548.stateRiskCost`,
  `Papers.arxiv_2204_08548.outputRiskCost`,
  `Papers.arxiv_2204_08548.inflatedStateWeight`,
  `Papers.arxiv_2204_08548.riskLinearWeight`, `posSemidef_inflatedStateWeight`,
  `posSemidef_inflatedStateWeight_sub`.

## Source correspondence

Corresponds to Section 2 (eqs. (1)–(8), Assumption 1), eqs. (9), (14), (15), Proposition 1
(`P`, `Z`), the Loewner remark in Section 3.2, and Appendix 6.2 of `arXiv:2204.08548v1`, with the
following adjustments:

- In `arXiv:2204.08548v1` Proposition 1 (Section 3), `P` is printed with `(H C)ᵀ` instead
  of `(C H)ᵀ = Hᵀ Cᵀ` (which fails to conform when `n ≠ q`); `combinedNoiseCov` uses `(C H)ᵀ`.
- In Section 3.2 (proof of Stability), the inequality is printed as `Q > Q_{μ_{s,o}}`, whereas
  inflation adds positive semidefinite terms so `Q_{μ_{s,o}} - Q` is positive semidefinite
  (`posSemidef_inflatedStateWeight_sub`).
- In Appendix 6.2 (`main.tex:816–820`), the noise-only and control-only recursions omit `B` and
  shift the noise index; `noiseStateProcess` and `forcedStateProcess` use the exact splitting of
  `x_{t+1} = A x_t + B u_t + w_{t+1}`.
-/

public section

namespace Papers.arxiv_2204_08548

open MeasureTheory
open scoped Matrix MeasureTheory ProbabilityTheory ENNReal

section QuadraticForms

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The matrix-weighted quadratic form `v ⬝ᵥ (M *ᵥ v)`. -/
@[expose] def quadForm (M : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ := v ⬝ᵥ (M *ᵥ v)

lemma quadForm_def (M : Matrix ι ι ℝ) (v : ι → ℝ) : quadForm M v = v ⬝ᵥ (M *ᵥ v) := rfl
@[simp, grind =] lemma quadForm_zero_vec (M : Matrix ι ι ℝ) : quadForm M 0 = 0 := by
  simp [quadForm_def]
@[simp, grind =] lemma quadForm_zero_mat (v : ι → ℝ) : quadForm (0 : Matrix ι ι ℝ) v = 0 := by
  simp [quadForm_def]
@[simp, grind =] lemma quadForm_neg (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    quadForm M (-v) = quadForm M v := by
  simp [quadForm_def, Matrix.mulVec_neg]

lemma quadForm_smul (M : Matrix ι ι ℝ) (c : ℝ) (v : ι → ℝ) :
    quadForm M (c • v) = c ^ 2 * quadForm M v := by
  simp only [quadForm_def, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring

lemma quadForm_smul_mat (c : ℝ) (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    quadForm (c • M) v = c * quadForm M v := by
  simp only [quadForm_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

lemma quadForm_add_mat (M₁ M₂ : Matrix ι ι ℝ) (v : ι → ℝ) :
    quadForm (M₁ + M₂) v = quadForm M₁ v + quadForm M₂ v := by
  simp only [quadForm_def, Matrix.add_mulVec, dotProduct_add]

lemma quadForm_sub_mat (M₁ M₂ : Matrix ι ι ℝ) (v : ι → ℝ) :
    quadForm (M₁ - M₂) v = quadForm M₁ v - quadForm M₂ v := by
  simp only [quadForm_def, Matrix.sub_mulVec, dotProduct_sub]

@[simp] lemma quadForm_transpose (M : Matrix ι ι ℝ) (v : ι → ℝ) : quadForm Mᵀ v = quadForm M v := by
  simp only [quadForm_def, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]

/-- Symmetry of the bilinear pairing `u ⬝ᵥ (M *ᵥ v)` for symmetric `M`. -/
lemma dotProduct_mulVec_comm_of_isSymm {M : Matrix ι ι ℝ} (hM : M.IsSymm) (u v : ι → ℝ) :
    u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
  calc
    u ⬝ᵥ (M *ᵥ v) = (u ᵥ* M) ⬝ᵥ v := by rw [← Matrix.dotProduct_mulVec]
    _ = (Mᵀ *ᵥ u) ⬝ᵥ v := by rw [← Matrix.mulVec_transpose]
    _ = v ⬝ᵥ (M *ᵥ u) := by rw [hM.eq, dotProduct_comm]

/-- Expansion of `quadForm M (u + v)` for an arbitrary matrix `M`. -/
lemma quadForm_add (M : Matrix ι ι ℝ) (u v : ι → ℝ) :
    quadForm M (u + v) = quadForm M u + u ⬝ᵥ (M *ᵥ v) + v ⬝ᵥ (M *ᵥ u) + quadForm M v := by
  simp only [quadForm_def, Matrix.mulVec_add, dotProduct_add, add_dotProduct]; ring

/-- Expansion of `quadForm M (u - v)` for an arbitrary matrix `M`. -/
lemma quadForm_sub (M : Matrix ι ι ℝ) (u v : ι → ℝ) :
    quadForm M (u - v) = quadForm M u - u ⬝ᵥ (M *ᵥ v) - v ⬝ᵥ (M *ᵥ u) + quadForm M v := by
  simp only [quadForm_def, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]; ring

/-- Expansion of `quadForm M (u + v)` for symmetric `M`. -/
lemma quadForm_add_of_isSymm {M : Matrix ι ι ℝ} (hM : M.IsSymm) (u v : ι → ℝ) :
    quadForm M (u + v) = quadForm M u + 2 * (u ⬝ᵥ (M *ᵥ v)) + quadForm M v := by
  rw [quadForm_add, dotProduct_mulVec_comm_of_isSymm hM v u]; ring

/-- Expansion of `quadForm M (u - v)` for symmetric `M`. -/
lemma quadForm_sub_of_isSymm {M : Matrix ι ι ℝ} (hM : M.IsSymm) (u v : ι → ℝ) :
    quadForm M (u - v) = quadForm M u - 2 * (u ⬝ᵥ (M *ᵥ v)) + quadForm M v := by
  rw [quadForm_sub, dotProduct_mulVec_comm_of_isSymm hM v u]; ring

/-- Positive semidefiniteness implies nonnegativity of `quadForm`. -/
theorem quadForm_nonneg {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (v : ι → ℝ) :
    0 ≤ quadForm M v := by
  simpa [quadForm_def, star_trivial] using hM.dotProduct_mulVec_nonneg v

/-- Congruence identity `quadForm (Bᵀ * M * B) v = quadForm M (B *ᵥ v)`. -/
theorem quadForm_transpose_mul_mul (M : Matrix κ κ ℝ) (B : Matrix κ ι ℝ) (v : ι → ℝ) :
    quadForm (Bᵀ * M * B) v = quadForm M (B *ᵥ v) := by
  simp only [quadForm_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Congruence identity `quadForm (B * M * Bᵀ) v = quadForm M (Bᵀ *ᵥ v)`. -/
theorem quadForm_mul_transpose_mul (M : Matrix κ κ ℝ) (B : Matrix ι κ ℝ) (v : ι → ℝ) :
    quadForm (B * M * Bᵀ) v = quadForm M (Bᵀ *ᵥ v) := by
  simpa using quadForm_transpose_mul_mul M Bᵀ v

/-- Trace representation `v ⬝ᵥ (M *ᵥ v) = tr(M * (v vᵀ))`. -/
theorem quadForm_eq_trace_outer (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    quadForm M v = (M * Matrix.vecMulVec v v).trace := by
  simp only [quadForm_def, dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.vecMulVec_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

end QuadraticForms

section Dynamics

variable {Ω n m q : Type*} [Fintype n] [Fintype m]

/-- State trajectory evolving via `x_{t+1} = A x_t + B u_t + w_{t+1}` with `x_0 = x₀`. -/
@[expose] def stateProcess (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : Ω → n → ℝ)
    (w : ℕ → Ω → n → ℝ) (u : ℕ → Ω → m → ℝ) : ℕ → Ω → n → ℝ
  | 0 => x₀
  | t + 1 => fun ω ↦ A *ᵥ stateProcess A B x₀ w u t ω + B *ᵥ u t ω + w (t + 1) ω

@[simp] lemma stateProcess_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : Ω → n → ℝ)
    (w : ℕ → Ω → n → ℝ) (u : ℕ → Ω → m → ℝ) : stateProcess A B x₀ w u 0 = x₀ := rfl
@[simp] lemma stateProcess_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : Ω → n → ℝ)
    (w : ℕ → Ω → n → ℝ) (u : ℕ → Ω → m → ℝ) (t : ℕ) (ω : Ω) :
    stateProcess A B x₀ w u (t + 1) ω =
      A *ᵥ stateProcess A B x₀ w u t ω + B *ᵥ u t ω + w (t + 1) ω := rfl

/-- Control-forced state trajectory `x^d_{t+1} = A x^d_t + B u_t` with `x^d_0 = 0`. -/
@[expose] def forcedStateProcess (A : Matrix n n ℝ) (B : Matrix n m ℝ) (u : ℕ → Ω → m → ℝ) :
    ℕ → Ω → n → ℝ
  | 0 => 0
  | t + 1 => fun ω ↦ A *ᵥ forcedStateProcess A B u t ω + B *ᵥ u t ω

@[simp] lemma forcedStateProcess_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (u : ℕ → Ω → m → ℝ) :
    forcedStateProcess A B u 0 = 0 := rfl
@[simp] lemma forcedStateProcess_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (u : ℕ → Ω → m → ℝ)
    (t : ℕ) (ω : Ω) :
    forcedStateProcess A B u (t + 1) ω = A *ᵥ forcedStateProcess A B u t ω + B *ᵥ u t ω := rfl

omit [Fintype m] in
/-- Noise-only state trajectory `x^r_{t+1} = A x^r_t + w_{t+1}` with `x^r_0 = x₀`. -/
@[expose] def noiseStateProcess (A : Matrix n n ℝ) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) :
    ℕ → Ω → n → ℝ
  | 0 => x₀
  | t + 1 => fun ω ↦ A *ᵥ noiseStateProcess A x₀ w t ω + w (t + 1) ω

omit [Fintype m] in
@[simp] lemma noiseStateProcess_zero (A : Matrix n n ℝ) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) :
    noiseStateProcess A x₀ w 0 = x₀ := rfl
omit [Fintype m] in
@[simp] lemma noiseStateProcess_succ (A : Matrix n n ℝ) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ)
    (t : ℕ) (ω : Ω) :
    noiseStateProcess A x₀ w (t + 1) ω = A *ᵥ noiseStateProcess A x₀ w t ω + w (t + 1) ω := rfl

omit [Fintype m] in
/-- Output process `y_t = C x_t + ε_t`. -/
@[expose]
def outputProcess (C : Matrix q n ℝ) (x : ℕ → Ω → n → ℝ) (ε : ℕ → Ω → q → ℝ) : ℕ → Ω → q → ℝ :=
  fun t ω ↦ C *ᵥ x t ω + ε t ω

omit [Fintype m] in
lemma outputProcess_def (C : Matrix q n ℝ) (x : ℕ → Ω → n → ℝ) (ε : ℕ → Ω → q → ℝ) :
    outputProcess C x ε = fun t ω ↦ C *ᵥ x t ω + ε t ω := rfl
omit [Fintype m] in
@[simp, grind =] lemma outputProcess_apply (C : Matrix q n ℝ) (x : ℕ → Ω → n → ℝ)
    (ε : ℕ → Ω → q → ℝ) (t : ℕ) (ω : Ω) :
    outputProcess C x ε t ω = C *ᵥ x t ω + ε t ω := rfl

omit [Fintype m] in
/-- Noise-only output process `y^r_t = C x^r_t + ε_t`. -/
@[expose] def noiseOutputProcess (C : Matrix q n ℝ) (A : Matrix n n ℝ) (x₀ : Ω → n → ℝ)
    (w : ℕ → Ω → n → ℝ) (ε : ℕ → Ω → q → ℝ) : ℕ → Ω → q → ℝ :=
  outputProcess C (noiseStateProcess A x₀ w) ε

omit [Fintype m] in
lemma noiseOutputProcess_def (C : Matrix q n ℝ) (A : Matrix n n ℝ) (x₀ : Ω → n → ℝ)
    (w : ℕ → Ω → n → ℝ) (ε : ℕ → Ω → q → ℝ) :
    noiseOutputProcess C A x₀ w ε = outputProcess C (noiseStateProcess A x₀ w) ε := rfl
omit [Fintype m] in
@[simp, grind =] lemma noiseOutputProcess_apply (C : Matrix q n ℝ) (A : Matrix n n ℝ)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) (ε : ℕ → Ω → q → ℝ) (t : ℕ) (ω : Ω) :
    noiseOutputProcess C A x₀ w ε t ω = C *ᵥ noiseStateProcess A x₀ w t ω + ε t ω := rfl

/-- Control-forced output process `y^d_t = C x^d_t`. -/
@[expose] def forcedOutputProcess (C : Matrix q n ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (u : ℕ → Ω → m → ℝ) : ℕ → Ω → q → ℝ := fun t ω ↦ C *ᵥ forcedStateProcess A B u t ω

lemma forcedOutputProcess_def (C : Matrix q n ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (u : ℕ → Ω → m → ℝ) :
    forcedOutputProcess C A B u = fun t ω ↦ C *ᵥ forcedStateProcess A B u t ω := rfl
@[simp, grind =] lemma forcedOutputProcess_apply (C : Matrix q n ℝ) (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (u : ℕ → Ω → m → ℝ) (t : ℕ) (ω : Ω) :
    forcedOutputProcess C A B u t ω = C *ᵥ forcedStateProcess A B u t ω := rfl

/-- Superposition `x_t = x^r_t + x^d_t`. -/
theorem stateProcess_eq_noise_add_forced (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) (u : ℕ → Ω → m → ℝ) (t : ℕ) (ω : Ω) :
    stateProcess A B x₀ w u t ω = noiseStateProcess A x₀ w t ω + forcedStateProcess A B u t ω := by
  induction t with
  | zero => simp
  | succ t ih => simp only [stateProcess_succ, noiseStateProcess_succ, forcedStateProcess_succ,
      ih, Matrix.mulVec_add]; abel

/-- Superposition `y_t = y^r_t + y^d_t`. -/
theorem outputProcess_eq_noise_add_forced (C : Matrix q n ℝ) (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ)
    (u : ℕ → Ω → m → ℝ) (ε : ℕ → Ω → q → ℝ) (t : ℕ) (ω : Ω) :
    outputProcess C (stateProcess A B x₀ w u) ε t ω =
      noiseOutputProcess C A x₀ w ε t ω + forcedOutputProcess C A B u t ω := by
  simp only [outputProcess_apply, noiseOutputProcess_apply, forcedOutputProcess_apply,
    stateProcess_eq_noise_add_forced, Matrix.mulVec_add]; abel

end Dynamics

section FiltrationsAndAdmissibility

variable {Ω n m q : Type*}

/-- Observation filtration `ℱ_t = σ(y_{0:t}, u_{0:t-1})`. -/
@[expose, instance_reducible]
def obsFiltration (y : ℕ → Ω → q → ℝ) (u : ℕ → Ω → m → ℝ) (t : ℕ) : MeasurableSpace Ω :=
  (⨆ k : Fin (t + 1), MeasurableSpace.comap (y k) inferInstance) ⊔
    (⨆ k : Fin t, MeasurableSpace.comap (u k) inferInstance)

lemma obsFiltration_def (y : ℕ → Ω → q → ℝ) (u : ℕ → Ω → m → ℝ) (t : ℕ) :
    obsFiltration y u t = (⨆ k : Fin (t + 1), MeasurableSpace.comap (y k) inferInstance) ⊔
      (⨆ k : Fin t, MeasurableSpace.comap (u k) inferInstance) := rfl

/-- Extended filtration `ℱ̄_t = σ(y_{0:t}, u_{0:t-1}, x_{0:t})`. -/
@[expose, instance_reducible]
def extFiltration (x : ℕ → Ω → n → ℝ) (y : ℕ → Ω → q → ℝ) (u : ℕ → Ω → m → ℝ) (t : ℕ) :
    MeasurableSpace Ω :=
  obsFiltration y u t ⊔ (⨆ k : Fin (t + 1), MeasurableSpace.comap (x k) inferInstance)

lemma extFiltration_def (x : ℕ → Ω → n → ℝ) (y : ℕ → Ω → q → ℝ) (u : ℕ → Ω → m → ℝ) (t : ℕ) :
    extFiltration x y u t =
      obsFiltration y u t ⊔ (⨆ k : Fin (t + 1), MeasurableSpace.comap (x k) inferInstance) := rfl

/-- Noise-only observation filtration `σ(y^r_{0:t})`. -/
@[expose, instance_reducible]
def noiseObsFiltration (yr : ℕ → Ω → q → ℝ) (t : ℕ) : MeasurableSpace Ω :=
  ⨆ k : Fin (t + 1), MeasurableSpace.comap (yr k) inferInstance

lemma noiseObsFiltration_def (yr : ℕ → Ω → q → ℝ) (t : ℕ) :
    noiseObsFiltration yr t = ⨆ k : Fin (t + 1), MeasurableSpace.comap (yr k) inferInstance := rfl

theorem obsFiltration_mono (y : ℕ → Ω → q → ℝ) (u : ℕ → Ω → m → ℝ) :
    Monotone (obsFiltration y u) := fun _ _ hst ↦ sup_le_sup
  (iSup_le fun k ↦ le_iSup_of_le ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.add_le_add_right hst 1)⟩ le_rfl)
  (iSup_le fun k ↦ le_iSup_of_le ⟨k.1, Nat.lt_of_lt_of_le k.2 hst⟩ le_rfl)

theorem extFiltration_mono (x : ℕ → Ω → n → ℝ) (y : ℕ → Ω → q → ℝ) (u : ℕ → Ω → m → ℝ) :
    Monotone (extFiltration x y u) := fun _ _ hst ↦ sup_le_sup (obsFiltration_mono y u hst)
  (iSup_le fun k ↦ le_iSup_of_le ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.add_le_add_right hst 1)⟩ le_rfl)

theorem noiseObsFiltration_mono (yr : ℕ → Ω → q → ℝ) : Monotone (noiseObsFiltration yr) :=
  fun _ _ hst ↦ iSup_le fun k ↦
    le_iSup_of_le ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.add_le_add_right hst 1)⟩ le_rfl

theorem obsFiltration_le_extFiltration (x : ℕ → Ω → n → ℝ) (y : ℕ → Ω → q → ℝ)
    (u : ℕ → Ω → m → ℝ) (t : ℕ) : obsFiltration y u t ≤ extFiltration x y u t := le_sup_left

theorem obsFiltration_le [m₀ : MeasurableSpace Ω] {y : ℕ → Ω → q → ℝ} {u : ℕ → Ω → m → ℝ}
    {t : ℕ} (hy : ∀ k ≤ t, Measurable (y k)) (hu : ∀ k < t, Measurable (u k)) :
    obsFiltration y u t ≤ m₀ :=
  sup_le (iSup_le fun k ↦ (hy k.1 (Nat.lt_succ_iff.mp k.2)).comap_le)
    (iSup_le fun k ↦ (hu k.1 k.2).comap_le)

theorem extFiltration_le [m₀ : MeasurableSpace Ω] {x : ℕ → Ω → n → ℝ} {y : ℕ → Ω → q → ℝ}
    {u : ℕ → Ω → m → ℝ} {t : ℕ} (hx : ∀ k ≤ t, Measurable (x k))
    (hy : ∀ k ≤ t, Measurable (y k)) (hu : ∀ k < t, Measurable (u k)) :
    extFiltration x y u t ≤ m₀ :=
  sup_le (obsFiltration_le hy hu) (iSup_le fun k ↦ (hx k.1 (Nat.lt_succ_iff.mp k.2)).comap_le)

theorem noiseObsFiltration_le [m₀ : MeasurableSpace Ω] {yr : ℕ → Ω → q → ℝ} {t : ℕ}
    (hyr : ∀ k ≤ t, Measurable (yr k)) : noiseObsFiltration yr t ≤ m₀ :=
  iSup_le fun k ↦ (hyr k.1 (Nat.lt_succ_iff.mp k.2)).comap_le

lemma measurable_obsFiltration_output (y : ℕ → Ω → q → ℝ) (u : ℕ → Ω → m → ℝ)
    {k t : ℕ} (hk : k ≤ t) : Measurable[obsFiltration y u t] (y k) :=
  measurable_iff_comap_le.mpr <| le_trans
    (le_iSup (fun j : Fin (t + 1) ↦ MeasurableSpace.comap (y j) inferInstance)
      ⟨k, Nat.lt_succ_of_le hk⟩) le_sup_left

lemma measurable_obsFiltration_control (y : ℕ → Ω → q → ℝ) (u : ℕ → Ω → m → ℝ)
    {k t : ℕ} (hk : k < t) : Measurable[obsFiltration y u t] (u k) :=
  measurable_iff_comap_le.mpr <| le_trans
    (le_iSup (fun j : Fin t ↦ MeasurableSpace.comap (u j) inferInstance) ⟨k, hk⟩) le_sup_right

lemma measurable_extFiltration_state (x : ℕ → Ω → n → ℝ) (y : ℕ → Ω → q → ℝ)
    (u : ℕ → Ω → m → ℝ) {k t : ℕ} (hk : k ≤ t) : Measurable[extFiltration x y u t] (x k) :=
  measurable_iff_comap_le.mpr <| le_trans
    (le_iSup (fun j : Fin (t + 1) ↦ MeasurableSpace.comap (x j) inferInstance)
      ⟨k, Nat.lt_succ_of_le hk⟩) le_sup_right

lemma measurable_extFiltration_output (x : ℕ → Ω → n → ℝ) (y : ℕ → Ω → q → ℝ)
    (u : ℕ → Ω → m → ℝ) {k t : ℕ} (hk : k ≤ t) : Measurable[extFiltration x y u t] (y k) :=
  (measurable_obsFiltration_output y u hk).mono (obsFiltration_le_extFiltration x y u t) le_rfl

lemma measurable_extFiltration_control (x : ℕ → Ω → n → ℝ) (y : ℕ → Ω → q → ℝ)
    (u : ℕ → Ω → m → ℝ) {k t : ℕ} (hk : k < t) : Measurable[extFiltration x y u t] (u k) :=
  (measurable_obsFiltration_control y u hk).mono (obsFiltration_le_extFiltration x y u t) le_rfl

lemma measurable_noiseObsFiltration (yr : ℕ → Ω → q → ℝ) {k t : ℕ} (hk : k ≤ t) :
    Measurable[noiseObsFiltration yr t] (yr k) :=
  measurable_iff_comap_le.mpr <|
    le_iSup (fun j : Fin (t + 1) ↦ MeasurableSpace.comap (yr j) inferInstance)
      ⟨k, Nat.lt_succ_of_le hk⟩

lemma stronglyMeasurable_obsFiltration_output [Finite q] (y : ℕ → Ω → q → ℝ)
    (u : ℕ → Ω → m → ℝ) {k t : ℕ} (hk : k ≤ t) :
    StronglyMeasurable[obsFiltration y u t] (y k) :=
  (measurable_obsFiltration_output y u hk).stronglyMeasurable

lemma stronglyMeasurable_obsFiltration_control [Finite m] (y : ℕ → Ω → q → ℝ)
    (u : ℕ → Ω → m → ℝ) {k t : ℕ} (hk : k < t) :
    StronglyMeasurable[obsFiltration y u t] (u k) :=
  (measurable_obsFiltration_control y u hk).stronglyMeasurable

lemma stronglyMeasurable_extFiltration_state [Finite n] (x : ℕ → Ω → n → ℝ)
    (y : ℕ → Ω → q → ℝ) (u : ℕ → Ω → m → ℝ) {k t : ℕ} (hk : k ≤ t) :
    StronglyMeasurable[extFiltration x y u t] (x k) :=
  (measurable_extFiltration_state x y u hk).stronglyMeasurable

lemma stronglyMeasurable_extFiltration_output [Finite q] (x : ℕ → Ω → n → ℝ)
    (y : ℕ → Ω → q → ℝ) (u : ℕ → Ω → m → ℝ) {k t : ℕ} (hk : k ≤ t) :
    StronglyMeasurable[extFiltration x y u t] (y k) :=
  (measurable_extFiltration_output x y u hk).stronglyMeasurable

lemma stronglyMeasurable_extFiltration_control [Finite m] (x : ℕ → Ω → n → ℝ)
    (y : ℕ → Ω → q → ℝ) (u : ℕ → Ω → m → ℝ) {k t : ℕ} (hk : k < t) :
    StronglyMeasurable[extFiltration x y u t] (u k) :=
  (measurable_extFiltration_control x y u hk).stronglyMeasurable

/-- Admissibility of a finite-horizon control policy `u` w.r.t. `obsFiltration y u`: for all
`t < N`, `u t` is `obsFiltration y u t`-strongly measurable and in `L²(μ)`. -/
@[expose] def IsAdmissibleControl [MeasurableSpace Ω] [Fintype m] (μ : Measure Ω)
    (y : ℕ → Ω → q → ℝ) (u : ℕ → Ω → m → ℝ) (N : ℕ) : Prop :=
  ∀ t < N, StronglyMeasurable[obsFiltration y u t] (u t) ∧ MemLp (u t) 2 μ

@[simp, grind =]
lemma isAdmissibleControl_iff [MeasurableSpace Ω] [Fintype m] (μ : Measure Ω)
    (y : ℕ → Ω → q → ℝ) (u : ℕ → Ω → m → ℝ) (N : ℕ) :
    IsAdmissibleControl μ y u N ↔
      ∀ t < N, StronglyMeasurable[obsFiltration y u t] (u t) ∧ MemLp (u t) 2 μ := Iff.rfl

private lemma measurable_mulVec [Fintype m] (mΩ : MeasurableSpace Ω)
    (M : Matrix n m ℝ) {f : Ω → m → ℝ} (hf : Measurable[mΩ] f) :
    Measurable[mΩ] (fun ω ↦ M *ᵥ f ω) := by
  have hm : Measurable (fun v : m → ℝ ↦ M *ᵥ v) := by
    refine Measurable.of_eval fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.mul (measurable_pi_apply j)
  exact hm.comp hf

private lemma memLp_mulVec_full [Fintype n] [Fintype m] [MeasurableSpace Ω]
    {μ : Measure Ω} (M : Matrix n m ℝ) {f : Ω → m → ℝ} {p : ℝ≥0∞} (hf : MemLp f p μ) :
    MemLp (fun ω ↦ M *ᵥ f ω) p μ := by
  rw [memLp_pi_iff] at hf ⊢
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact memLp_finsetSum Finset.univ fun j _ ↦ (hf j).const_mul (M i j)

/-- Inductive measurability of trajectories and sub-σ-algebra containment for causal policies. -/
theorem admissible_filtrations_le_and_measurable [m₀ : MeasurableSpace Ω]
    [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {ε : ℕ → Ω → q → ℝ} {u : ℕ → Ω → m → ℝ} {N : ℕ}
    (hx₀ : Measurable x₀) (hw : ∀ t ∈ Set.Icc 1 N, Measurable (w t))
    (hε : ∀ t ≤ N, Measurable (ε t))
    (hu : ∀ t < N, StronglyMeasurable[obsFiltration (outputProcess C
      (stateProcess A B x₀ w u) ε) u t] (u t)) :
    ∀ t ≤ N,
      obsFiltration (outputProcess C (stateProcess A B x₀ w u) ε) u t ≤ m₀ ∧
      extFiltration (stateProcess A B x₀ w u)
        (outputProcess C (stateProcess A B x₀ w u) ε) u t ≤ m₀ ∧
      Measurable (stateProcess A B x₀ w u t) ∧
      Measurable (outputProcess C (stateProcess A B x₀ w u) ε t) := by
  let x := stateProcess A B x₀ w u
  let y := outputProcess C x ε
  intro t ht
  induction t with
  | zero =>
    have hy0 : Measurable (y 0) := (measurable_mulVec m₀ C hx₀).add (hε 0 (Nat.zero_le N))
    exact ⟨obsFiltration_le (fun k hk ↦ Nat.le_zero.mp hk ▸ hy0)
        (fun k hk ↦ False.elim (Nat.not_lt_zero k hk)),
      extFiltration_le (fun k hk ↦ Nat.le_zero.mp hk ▸ hx₀)
        (fun k hk ↦ Nat.le_zero.mp hk ▸ hy0) (fun k hk ↦ False.elim (Nat.not_lt_zero k hk)),
      hx₀, hy0⟩
  | succ t ih =>
    have ht_lt : t < N := ht
    obtain ⟨hobs_t, hext_t, hx_t, _⟩ := ih (Nat.le_of_lt ht_lt)
    have hu_t : Measurable (u t) := (hu t ht_lt).measurable.mono hobs_t le_rfl
    have hx_s : Measurable (x (t + 1)) :=
      ((measurable_mulVec m₀ A hx_t).add (measurable_mulVec m₀ B hu_t)).add
        (hw (t + 1) ⟨Nat.succ_pos t, ht⟩)
    have hy_s : Measurable (y (t + 1)) := (measurable_mulVec m₀ C hx_s).add (hε (t + 1) ht)
    exact ⟨obsFiltration_le (fun k hk ↦ (Nat.lt_or_eq_of_le hk).elim
        (fun h ↦ (measurable_obsFiltration_output y u (Nat.lt_succ_iff.mp h)).mono hobs_t le_rfl)
        (· ▸ hy_s)) (fun k hk ↦ (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk)).elim
        (fun h ↦ (measurable_obsFiltration_control y u h).mono hobs_t le_rfl) (· ▸ hu_t)),
      extFiltration_le (fun k hk ↦ (Nat.lt_or_eq_of_le hk).elim
        (fun h ↦ (measurable_extFiltration_state x y u (Nat.lt_succ_iff.mp h)).mono hext_t le_rfl)
        (· ▸ hx_s)) (fun k hk ↦ (Nat.lt_or_eq_of_le hk).elim
        (fun h ↦ (measurable_obsFiltration_output y u (Nat.lt_succ_iff.mp h)).mono hobs_t le_rfl)
        (· ▸ hy_s)) (fun k hk ↦ (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk)).elim
        (fun h ↦ (measurable_obsFiltration_control y u h).mono hobs_t le_rfl) (· ▸ hu_t)),
      hx_s, hy_s⟩

/-- State trajectory belongs to `L²(μ)` at every step `t ≤ N` under admissible controls. -/
theorem memLp_stateProcess [MeasurableSpace Ω] [Fintype n] [Fintype m]
    {μ : Measure Ω} (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {ε : ℕ → Ω → q → ℝ} {u : ℕ → Ω → m → ℝ} {N : ℕ}
    (hx₀ : MemLp x₀ 2 μ) (hw : ∀ t ∈ Set.Icc 1 N, MemLp (w t) 2 μ)
    (hu : IsAdmissibleControl μ (outputProcess C (stateProcess A B x₀ w u) ε) u N) :
    ∀ t ≤ N, MemLp (stateProcess A B x₀ w u t) 2 μ := by
  intro t ht
  induction t with
  | zero => simpa using hx₀
  | succ t ih =>
    have ht_lt : t < N := ht
    change MemLp (fun ω ↦ A *ᵥ stateProcess A B x₀ w u t ω + B *ᵥ u t ω + w (t + 1) ω) 2 μ
    exact ((memLp_mulVec_full A (ih (Nat.le_of_lt ht_lt))).add
      (memLp_mulVec_full B (hu t ht_lt).2)).add (hw (t + 1) ⟨Nat.succ_pos t, ht⟩)

/-- Output trajectory belongs to `L²(μ)` at every step `t ≤ N` under admissible controls. -/
theorem memLp_outputProcess [MeasurableSpace Ω] [Fintype n] [Fintype m] [Fintype q]
    {μ : Measure Ω} (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {ε : ℕ → Ω → q → ℝ} {u : ℕ → Ω → m → ℝ} {N : ℕ}
    (hx₀ : MemLp x₀ 2 μ) (hw : ∀ t ∈ Set.Icc 1 N, MemLp (w t) 2 μ)
    (hε : ∀ t ≤ N, MemLp (ε t) 2 μ)
    (hu : IsAdmissibleControl μ (outputProcess C (stateProcess A B x₀ w u) ε) u N) :
    ∀ t ≤ N, MemLp (outputProcess C (stateProcess A B x₀ w u) ε t) 2 μ :=
  fun t ht ↦ (memLp_mulVec_full C (memLp_stateProcess A B C hx₀ hw hu t ht)).add (hε t ht)

end FiltrationsAndAdmissibility

section EstimatesAndErrorCovariances

variable {Ω n : Type*} [m₀ : MeasurableSpace Ω] [Fintype n]

/-- Conditional state estimate `x̂_{t|t} = E[x_t | ℱ_t]`. -/
@[expose] noncomputable def stateEstimate (μ : Measure Ω) (ℱ : ℕ → MeasurableSpace Ω)
    (x : ℕ → Ω → n → ℝ) (t : ℕ) : Ω → n → ℝ := μ[x t | ℱ t]
lemma stateEstimate_def (μ : Measure Ω) (ℱ : ℕ → MeasurableSpace Ω)
    (x : ℕ → Ω → n → ℝ) (t : ℕ) : stateEstimate μ ℱ x t = μ[x t | ℱ t] := rfl

/-- One-step conditional state prediction `x̂_{t+1|t} = E[x_{t+1} | ℱ_t]`. -/
@[expose] noncomputable def statePredNext (μ : Measure Ω) (ℱ : ℕ → MeasurableSpace Ω)
    (x : ℕ → Ω → n → ℝ) (t : ℕ) : Ω → n → ℝ := μ[x (t + 1) | ℱ t]
lemma statePredNext_def (μ : Measure Ω) (ℱ : ℕ → MeasurableSpace Ω)
    (x : ℕ → Ω → n → ℝ) (t : ℕ) : statePredNext μ ℱ x t = μ[x (t + 1) | ℱ t] := rfl

/-- State estimation error `e_t = x_t - x̂_{t|t}`. -/
@[expose] noncomputable def estError (μ : Measure Ω) (ℱ : ℕ → MeasurableSpace Ω)
    (x : ℕ → Ω → n → ℝ) (t : ℕ) : Ω → n → ℝ := fun ω ↦ x t ω - stateEstimate μ ℱ x t ω
lemma estError_def (μ : Measure Ω) (ℱ : ℕ → MeasurableSpace Ω)
    (x : ℕ → Ω → n → ℝ) (t : ℕ) :
    estError μ ℱ x t = fun ω ↦ x t ω - stateEstimate μ ℱ x t ω := rfl

/-- One-step prediction error `ρ_{t+1} = x_{t+1} - x̂_{t+1|t}`. -/
@[expose] noncomputable def predError (μ : Measure Ω) (ℱ : ℕ → MeasurableSpace Ω)
    (x : ℕ → Ω → n → ℝ) (t : ℕ) : Ω → n → ℝ := fun ω ↦ x (t + 1) ω - statePredNext μ ℱ x t ω
lemma predError_def (μ : Measure Ω) (ℱ : ℕ → MeasurableSpace Ω)
    (x : ℕ → Ω → n → ℝ) (t : ℕ) :
    predError μ ℱ x t = fun ω ↦ x (t + 1) ω - statePredNext μ ℱ x t ω := rfl

/-- Conditional estimation error covariance `Σ_{t|t} = E[e_t e_tᵀ | ℱ_t]`. -/
@[expose] noncomputable def estErrorCov (μ : Measure Ω) (ℱ : ℕ → MeasurableSpace Ω)
    (x : ℕ → Ω → n → ℝ) (t : ℕ) : Ω → Matrix n n ℝ :=
  fun ω i j ↦ μ[fun ω' ↦ estError μ ℱ x t ω' i * estError μ ℱ x t ω' j | ℱ t] ω
@[simp, grind =] lemma estErrorCov_apply (μ : Measure Ω) (ℱ : ℕ → MeasurableSpace Ω)
    (x : ℕ → Ω → n → ℝ) (t : ℕ) (ω : Ω) (i j : n) : estErrorCov μ ℱ x t ω i j =
      μ[fun ω' ↦ estError μ ℱ x t ω' i * estError μ ℱ x t ω' j | ℱ t] ω := rfl

/-- Conditional predicted estimation error covariance `Σ_{t+1|t} = E[e_{t+1} e_{t+1}ᵀ | ℱ_t]`. -/
@[expose] noncomputable def predErrorCov (μ : Measure Ω) (ℱ : ℕ → MeasurableSpace Ω)
    (x : ℕ → Ω → n → ℝ) (t : ℕ) : Ω → Matrix n n ℝ :=
  fun ω i j ↦ μ[fun ω' ↦ estError μ ℱ x (t + 1) ω' i * estError μ ℱ x (t + 1) ω' j | ℱ t] ω
@[simp, grind =] lemma predErrorCov_apply (μ : Measure Ω) (ℱ : ℕ → MeasurableSpace Ω)
    (x : ℕ → Ω → n → ℝ) (t : ℕ) (ω : Ω) (i j : n) : predErrorCov μ ℱ x t ω i j =
      μ[fun ω' ↦ estError μ ℱ x (t + 1) ω' i * estError μ ℱ x (t + 1) ω' j | ℱ t] ω := rfl

/-- Conditional cross error covariance `H_{t+1|t} = E[e_{t+1} ρ_{t+1}ᵀ | ℱ_t]`. -/
@[expose] noncomputable def crossErrorCov (μ : Measure Ω) (ℱ : ℕ → MeasurableSpace Ω)
    (x : ℕ → Ω → n → ℝ) (t : ℕ) : Ω → Matrix n n ℝ :=
  fun ω i j ↦ μ[fun ω' ↦ estError μ ℱ x (t + 1) ω' i * predError μ ℱ x t ω' j | ℱ t] ω
@[simp, grind =] lemma crossErrorCov_apply (μ : Measure Ω) (ℱ : ℕ → MeasurableSpace Ω)
    (x : ℕ → Ω → n → ℝ) (t : ℕ) (ω : Ω) (i j : n) : crossErrorCov μ ℱ x t ω i j =
      μ[fun ω' ↦ estError μ ℱ x (t + 1) ω' i * predError μ ℱ x t ω' j | ℱ t] ω := rfl

lemma isSymm_estErrorCov (μ : Measure Ω) (ℱ : ℕ → MeasurableSpace Ω)
    (x : ℕ → Ω → n → ℝ) (t : ℕ) (ω : Ω) : (estErrorCov μ ℱ x t ω).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, estErrorCov_apply, mul_comm]
lemma state_eq_stateEstimate_add_estError (μ : Measure Ω) (ℱ : ℕ → MeasurableSpace Ω)
    (x : ℕ → Ω → n → ℝ) (t : ℕ) (ω : Ω) :
    x t ω = stateEstimate μ ℱ x t ω + estError μ ℱ x t ω := by simp [estError_def]
lemma state_succ_eq_statePredNext_add_predError (μ : Measure Ω) (ℱ : ℕ → MeasurableSpace Ω)
    (x : ℕ → Ω → n → ℝ) (t : ℕ) (ω : Ω) :
    x (t + 1) ω = statePredNext μ ℱ x t ω + predError μ ℱ x t ω := by simp [predError_def]
lemma memLp_stateEstimate {μ : Measure Ω} {ℱ : ℕ → MeasurableSpace Ω}
    {x : ℕ → Ω → n → ℝ} {t : ℕ} (hx : MemLp (x t) 2 μ) : MemLp (stateEstimate μ ℱ x t) 2 μ :=
  hx.condExp (by norm_num)
lemma memLp_estError {μ : Measure Ω} {ℱ : ℕ → MeasurableSpace Ω}
    {x : ℕ → Ω → n → ℝ} {t : ℕ} (hx : MemLp (x t) 2 μ) : MemLp (estError μ ℱ x t) 2 μ :=
  hx.sub (memLp_stateEstimate hx)
lemma memLp_statePredNext {μ : Measure Ω} {ℱ : ℕ → MeasurableSpace Ω}
    {x : ℕ → Ω → n → ℝ} {t : ℕ} (hx : MemLp (x (t + 1)) 2 μ) :
    MemLp (statePredNext μ ℱ x t) 2 μ := hx.condExp (by norm_num)
lemma memLp_predError {μ : Measure Ω} {ℱ : ℕ → MeasurableSpace Ω}
    {x : ℕ → Ω → n → ℝ} {t : ℕ} (hx : MemLp (x (t + 1)) 2 μ) : MemLp (predError μ ℱ x t) 2 μ :=
  hx.sub (memLp_statePredNext hx)

private lemma condExp_sub_self_ae {μ : Measure Ω} [IsFiniteMeasure μ]
    (ℱ : ℕ → MeasurableSpace Ω) (t : ℕ) {f : Ω → n → ℝ} (hf : Integrable f μ) :
    μ[fun ω ↦ f ω - μ[f | ℱ t] ω | ℱ t] =ᵐ[μ] 0 := by
  have hsub := condExp_sub hf (integrable_condExp (f := f) (m := ℱ t)) (ℱ t)
  by_cases hm : ℱ t ≤ m₀
  · have hid : μ[μ[f | ℱ t] | ℱ t] =ᵐ[μ] μ[f | ℱ t] :=
      Filter.EventuallyEq.of_eq <| condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp
        (integrable_condExp (f := f) (m := ℱ t))
    refine hsub.trans ?_; filter_upwards [hid] with ω hω; simp [hω]
  · simp [condExp_of_not_le hm]

/-- Conditional expectation of estimation error `e_t` given `ℱ_t` vanishes a.e. -/
theorem condExp_estError {μ : Measure Ω} [IsFiniteMeasure μ]
    (ℱ : ℕ → MeasurableSpace Ω) (x : ℕ → Ω → n → ℝ) (t : ℕ) (hx : Integrable (x t) μ) :
    μ[estError μ ℱ x t | ℱ t] =ᵐ[μ] 0 := by
  simpa [estError_def, stateEstimate_def] using condExp_sub_self_ae ℱ t hx

/-- Conditional expectation of prediction error `ρ_{t+1}` given `ℱ_t` vanishes a.e. -/
theorem condExp_predError {μ : Measure Ω} [IsFiniteMeasure μ]
    (ℱ : ℕ → MeasurableSpace Ω) (x : ℕ → Ω → n → ℝ) (t : ℕ) (hx : Integrable (x (t + 1)) μ) :
    μ[predError μ ℱ x t | ℱ t] =ᵐ[μ] 0 := by
  simpa [predError_def, statePredNext_def] using condExp_sub_self_ae ℱ t hx

/-- By the tower property, `E[e_t | ℱ_s] = 0` a.e. whenever `ℱ_s ≤ ℱ_t ≤ m₀`. -/
theorem condExp_estError_of_le {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : ℕ → MeasurableSpace Ω} (x : ℕ → Ω → n → ℝ) {s t : ℕ}
    (hst : ℱ s ≤ ℱ t) (ht : ℱ t ≤ m₀) (hx : Integrable (x t) μ) :
    μ[estError μ ℱ x t | ℱ s] =ᵐ[μ] 0 := by
  have h1 : μ[μ[estError μ ℱ x t | ℱ t] | ℱ s] =ᵐ[μ] μ[estError μ ℱ x t | ℱ s] :=
    condExp_condExp_of_le hst ht
  have h2 : μ[μ[estError μ ℱ x t | ℱ t] | ℱ s] =ᵐ[μ] μ[(0 : Ω → n → ℝ) | ℱ s] :=
    condExp_congr_ae (condExp_estError ℱ x t hx)
  exact h1.symm.trans (h2.trans (by rw [condExp_zero]))

private lemma integrable_dotProduct_mulVec {μ : Measure Ω} {f g : Ω → n → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (M : Matrix n n ℝ) :
    Integrable (fun ω ↦ f ω ⬝ᵥ (M *ᵥ g ω)) μ := by
  have hfc := memLp_pi_iff.mp hf
  have hMgc := memLp_pi_iff.mp (memLp_mulVec_full M hg)
  exact integrable_finsetSum Finset.univ fun i _ ↦
    show Integrable (fun ω ↦ f ω i * (M *ᵥ g ω) i) μ from (hfc i).integrable_mul (hMgc i)

private lemma integrable_quadForm_L2 {μ : Measure Ω} {f : Ω → n → ℝ}
    (hf : MemLp f 2 μ) (M : Matrix n n ℝ) : Integrable (fun ω ↦ quadForm M (f ω)) μ := by
  simpa only [quadForm_def] using integrable_dotProduct_mulVec hf hf M

private lemma condExp_dotProduct_zero_of_condExp_zero {μ : Measure Ω} [IsFiniteMeasure μ]
    (ℱ : ℕ → MeasurableSpace Ω) (t : ℕ) {z e : Ω → n → ℝ}
    (hz_meas : StronglyMeasurable[ℱ t] z) (hz : MemLp z 2 μ) (he : MemLp e 2 μ)
    (he0 : μ[e | ℱ t] =ᵐ[μ] 0) (M : Matrix n n ℝ) :
    μ[fun ω ↦ z ω ⬝ᵥ (M *ᵥ e ω) | ℱ t] =ᵐ[μ] 0 := by
  have he_int : Integrable e μ := he.integrable one_le_two
  have hz_coord := memLp_pi_iff.mp hz
  have he_coord := memLp_pi_iff.mp he
  have hMe_coord := memLp_pi_iff.mp (memLp_mulVec_full M he)
  have hterm_int : ∀ i, Integrable (fun ω ↦ z ω i * (M *ᵥ e ω) i) μ :=
    fun i ↦ (hz_coord i).integrable_mul (hMe_coord i)
  have he_coord_zero : ∀ j, μ[fun ω ↦ e ω j | ℱ t] =ᵐ[μ] 0 := fun j ↦ by
    have hc := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) j).comp_condExp_comm
      (m := ℱ t) he_int
    refine hc.symm.trans ?_; filter_upwards [he0] with ω hω; simp [hω]
  have hMe_zero : ∀ i, μ[fun ω ↦ (M *ᵥ e ω) i | ℱ t] =ᵐ[μ] 0 := fun i ↦ by
    have hfun : (fun ω ↦ (M *ᵥ e ω) i) = ∑ j : n, fun ω ↦ M i j * e ω j := by
      ext ω; simp [Matrix.mulVec, dotProduct]
    rw [hfun]
    refine (condExp_finsetSum (fun j _ ↦
      ((he_coord j).integrable one_le_two).const_mul (M i j)) (ℱ t)).trans ?_
    have hj : ∀ j : n, μ[fun ω ↦ M i j * e ω j | ℱ t] =ᵐ[μ] 0 := fun j ↦
      (condExp_smul (M i j) (fun ω ↦ e ω j) (ℱ t)).trans
        (by filter_upwards [he_coord_zero j] with ω hω; simp [hω])
    filter_upwards [ae_all_iff.mpr hj] with ω hω; simp [Finset.sum_apply, hω]
  have hterm_zero : ∀ i : n, μ[fun ω ↦ z ω i * (M *ᵥ e ω) i | ℱ t] =ᵐ[μ] 0 := fun i ↦
    (condExp_mul_of_stronglyMeasurable_left ((continuous_apply i).comp_stronglyMeasurable hz_meas)
      (hterm_int i) ((hMe_coord i).integrable one_le_two)).trans
      (by filter_upwards [hMe_zero i] with ω hω; simp [hω])
  have hfun : (fun ω ↦ z ω ⬝ᵥ (M *ᵥ e ω)) = ∑ i : n, fun ω ↦ z ω i * (M *ᵥ e ω) i := by
    ext ω; simp [dotProduct]
  rw [hfun]
  refine (condExp_finsetSum (fun i _ ↦ hterm_int i) (ℱ t)).trans ?_
  filter_upwards [ae_all_iff.mpr hterm_zero] with ω hω; simp [Finset.sum_apply, hω]

private lemma condExp_bilinear_matrix_eq {μ : Measure Ω} (ℱ : ℕ → MeasurableSpace Ω) (t : ℕ)
    {u v : Ω → n → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) (M : Matrix n n ℝ) :
    μ[fun ω ↦ v ω ⬝ᵥ (M *ᵥ u ω) | ℱ t] =ᵐ[μ]
      fun ω ↦ (M * Matrix.of (fun i j ↦ μ[fun ω' ↦ u ω' i * v ω' j | ℱ t] ω)).trace := by
  have hu_c := memLp_pi_iff.mp hu
  have hv_c := memLp_pi_iff.mp hv
  have hint : ∀ i j : n, Integrable (fun ω ↦ M i j * (u ω j * v ω i)) μ :=
    fun i j ↦ ((hu_c j).integrable_mul (hv_c i)).const_mul (M i j)
  have hfun : (fun ω ↦ v ω ⬝ᵥ (M *ᵥ u ω)) =
      ∑ i : n, fun ω ↦ ∑ j : n, M i j * (u ω j * v ω i) := by
    ext ω; simp only [dotProduct, Matrix.mulVec, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfun]
  have hs1 := condExp_finsetSum (s := Finset.univ)
    (fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hint i j) (ℱ t)
  have hs2 : ∀ i : n, μ[fun ω ↦ ∑ j : n, M i j * (u ω j * v ω i) | ℱ t] =ᵐ[μ]
      ∑ j : n, M i j • μ[fun ω ↦ u ω j * v ω i | ℱ t] := fun i ↦ by
    have hfi : (fun ω ↦ ∑ j : n, M i j * (u ω j * v ω i)) =
        ∑ j : n, fun ω ↦ M i j * (u ω j * v ω i) := by ext ω; simp
    rw [hfi]
    refine (condExp_finsetSum (s := Finset.univ) (fun j _ ↦ hint i j) (ℱ t)).trans ?_
    filter_upwards [ae_all_iff.mpr fun j ↦
      condExp_smul (M i j) (fun ω ↦ u ω j * v ω i) (ℱ t)] with ω hω
    simp only [Finset.sum_apply] at hω ⊢; exact Finset.sum_congr rfl fun j _ ↦ hω j
  filter_upwards [hs1, ae_all_iff.mpr hs2] with ω h1 h2
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
  rw [h1]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
  exact Finset.sum_congr rfl fun i _ ↦ h2 i

/-- Orthogonality of estimation error against `ℱ_t`-measurable vectors:
`E[zᵀ M e_t | ℱ_t] = 0` a.e. -/
theorem condExp_dotProduct_mulVec_estError {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : ℕ → MeasurableSpace Ω} {x : ℕ → Ω → n → ℝ} {t : ℕ} {z : Ω → n → ℝ}
    (hz_meas : StronglyMeasurable[ℱ t] z) (hz : MemLp z 2 μ) (hx : MemLp (x t) 2 μ)
    (M : Matrix n n ℝ) :
    μ[fun ω ↦ z ω ⬝ᵥ (M *ᵥ estError μ ℱ x t ω) | ℱ t] =ᵐ[μ] 0 :=
  condExp_dotProduct_zero_of_condExp_zero ℱ t hz_meas hz (memLp_estError hx)
    (condExp_estError ℱ x t (hx.integrable one_le_two)) M

/-- Right-sided orthogonality of estimation error against `ℱ_t`-measurable vectors:
`E[e_tᵀ M z | ℱ_t] = 0` a.e. -/
theorem condExp_estError_dotProduct_mulVec {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : ℕ → MeasurableSpace Ω} {x : ℕ → Ω → n → ℝ} {t : ℕ} {z : Ω → n → ℝ}
    (hz_meas : StronglyMeasurable[ℱ t] z) (hz : MemLp z 2 μ) (hx : MemLp (x t) 2 μ)
    (M : Matrix n n ℝ) :
    μ[fun ω ↦ estError μ ℱ x t ω ⬝ᵥ (M *ᵥ z ω) | ℱ t] =ᵐ[μ] 0 := by
  have hpt : ∀ ω, estError μ ℱ x t ω ⬝ᵥ (M *ᵥ z ω) = z ω ⬝ᵥ (Mᵀ *ᵥ estError μ ℱ x t ω) :=
    fun ω ↦ by
      calc
        estError μ ℱ x t ω ⬝ᵥ (M *ᵥ z ω) = (estError μ ℱ x t ω ᵥ* M) ⬝ᵥ z ω := by
          rw [← Matrix.dotProduct_mulVec]
        _ = (Mᵀ *ᵥ estError μ ℱ x t ω) ⬝ᵥ z ω := by rw [← Matrix.mulVec_transpose]
        _ = z ω ⬝ᵥ (Mᵀ *ᵥ estError μ ℱ x t ω) := dotProduct_comm _ _
  simpa only [hpt] using condExp_dotProduct_mulVec_estError hz_meas hz hx Mᵀ

/-- Conditional quadratic expectation of estimation error:
`E[e_tᵀ M e_t | ℱ_t] = tr(M Σ_{t|t})` a.e. -/
theorem condExp_quadForm_estError {μ : Measure Ω}
    {ℱ : ℕ → MeasurableSpace Ω} {x : ℕ → Ω → n → ℝ} {t : ℕ}
    (hx : MemLp (x t) 2 μ) (M : Matrix n n ℝ) :
    μ[fun ω ↦ quadForm M (estError μ ℱ x t ω) | ℱ t] =ᵐ[μ]
      fun ω ↦ (M * estErrorCov μ ℱ x t ω).trace := by
  have hcov : ∀ ω, Matrix.of (fun i j ↦ μ[fun ω' ↦ estError μ ℱ x t ω' i *
      estError μ ℱ x t ω' j | ℱ t] ω) = estErrorCov μ ℱ x t ω := fun ω ↦ rfl
  simpa only [quadForm_def, hcov] using
    condExp_bilinear_matrix_eq ℱ t (memLp_estError (ℱ := ℱ) hx)
      (memLp_estError (ℱ := ℱ) hx) M

/-- Conditional expectation of the state quadratic form given `ℱ_t`:
`E[x_tᵀ M x_t | ℱ_t] = x̂_{t|t}ᵀ M x̂_{t|t} + tr(M Σ_{t|t})` a.e. -/
theorem condExp_quadForm_state_eq_estimate_add_cov {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : ℕ → MeasurableSpace Ω} {x : ℕ → Ω → n → ℝ} {t : ℕ} (hℱ : ℱ t ≤ m₀)
    (hx : MemLp (x t) 2 μ) (M : Matrix n n ℝ) :
    μ[fun ω ↦ quadForm M (x t ω) | ℱ t] =ᵐ[μ]
      fun ω ↦ quadForm M (stateEstimate μ ℱ x t ω) + (M * estErrorCov μ ℱ x t ω).trace := by
  let xhat := stateEstimate μ ℱ x t
  let e := estError μ ℱ x t
  have hxhat_meas : StronglyMeasurable[ℱ t] xhat := stronglyMeasurable_condExp
  have hxhat_L2 : MemLp xhat 2 μ := memLp_stateEstimate hx
  have he_L2 : MemLp e 2 μ := memLp_estError hx
  have h1_int := integrable_quadForm_L2 hxhat_L2 M
  have h2_int := integrable_dotProduct_mulVec hxhat_L2 he_L2 M
  have h3_int := integrable_dotProduct_mulVec he_L2 hxhat_L2 M
  have h4_int := integrable_quadForm_L2 he_L2 M
  have h12_int : Integrable (fun ω ↦ quadForm M (xhat ω) + xhat ω ⬝ᵥ (M *ᵥ e ω)) μ :=
    h1_int.add h2_int
  have h123_int : Integrable (fun ω ↦ quadForm M (xhat ω) + xhat ω ⬝ᵥ (M *ᵥ e ω) +
      e ω ⬝ᵥ (M *ᵥ xhat ω)) μ := h12_int.add h3_int
  have hpt : (fun ω ↦ quadForm M (x t ω)) = fun ω ↦ quadForm M (xhat ω) +
      xhat ω ⬝ᵥ (M *ᵥ e ω) + e ω ⬝ᵥ (M *ᵥ xhat ω) + quadForm M (e ω) := by
    ext ω; rw [state_eq_stateEstimate_add_estError μ ℱ x t ω, quadForm_add]
  rw [hpt]
  have hqhat : StronglyMeasurable[ℱ t] (fun ω ↦ quadForm M (xhat ω)) := by
    have hfun : (fun ω ↦ quadForm M (xhat ω)) =
        ∑ i : n, ∑ j : n, fun ω ↦ M i j * (xhat ω j * xhat ω i) := by
      ext ω; simp only [quadForm_def, dotProduct, Matrix.mulVec, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfun]
    exact Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦
      Finset.stronglyMeasurable_sum Finset.univ fun j _ ↦ stronglyMeasurable_const.mul
        (((continuous_apply j).comp_stronglyMeasurable hxhat_meas).mul
          ((continuous_apply i).comp_stronglyMeasurable hxhat_meas))
  have ha1 : μ[fun ω ↦ (quadForm M (xhat ω) + xhat ω ⬝ᵥ (M *ᵥ e ω) +
      e ω ⬝ᵥ (M *ᵥ xhat ω)) + quadForm M (e ω) | ℱ t] =ᵐ[μ]
      μ[fun ω ↦ quadForm M (xhat ω) + xhat ω ⬝ᵥ (M *ᵥ e ω) +
        e ω ⬝ᵥ (M *ᵥ xhat ω) | ℱ t] + μ[fun ω ↦ quadForm M (e ω) | ℱ t] :=
    condExp_add h123_int h4_int (ℱ t)
  have ha2 : μ[fun ω ↦ (quadForm M (xhat ω) + xhat ω ⬝ᵥ (M *ᵥ e ω)) +
      e ω ⬝ᵥ (M *ᵥ xhat ω) | ℱ t] =ᵐ[μ]
      μ[fun ω ↦ quadForm M (xhat ω) + xhat ω ⬝ᵥ (M *ᵥ e ω) | ℱ t] +
        μ[fun ω ↦ e ω ⬝ᵥ (M *ᵥ xhat ω) | ℱ t] := condExp_add h12_int h3_int (ℱ t)
  have ha3 : μ[fun ω ↦ quadForm M (xhat ω) + xhat ω ⬝ᵥ (M *ᵥ e ω) | ℱ t] =ᵐ[μ]
      μ[fun ω ↦ quadForm M (xhat ω) | ℱ t] + μ[fun ω ↦ xhat ω ⬝ᵥ (M *ᵥ e ω) | ℱ t] :=
    condExp_add h1_int h2_int (ℱ t)
  filter_upwards [ha1, ha2, ha3,
    condExp_dotProduct_mulVec_estError (ℱ := ℱ) hxhat_meas hxhat_L2 hx M,
    condExp_estError_dotProduct_mulVec (ℱ := ℱ) hxhat_meas hxhat_L2 hx M,
    condExp_quadForm_estError hx M] with ω h1 h2 h3 c2 c3 c4
  simp only [Pi.add_apply, Pi.zero_apply] at h1 h2 h3 c2 c3 c4
  rw [h1, h2, h3, condExp_of_stronglyMeasurable hℱ hqhat h1_int, c2, c3, c4]; ring

/-- Cross-error identity `E[x_{t+1}ᵀ M e_{t+1} | ℱ_t] = tr(M H_{t+1|t})` a.e. whenever
`ℱ_t ≤ ℱ_{t+1} ≤ m₀`. -/
theorem condExp_state_succ_dotProduct_mulVec_estError {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : ℕ → MeasurableSpace Ω} {x : ℕ → Ω → n → ℝ} {t : ℕ}
    (hle : ℱ t ≤ ℱ (t + 1)) (hm : ℱ (t + 1) ≤ m₀) (hx : MemLp (x (t + 1)) 2 μ)
    (M : Matrix n n ℝ) :
    μ[fun ω ↦ x (t + 1) ω ⬝ᵥ (M *ᵥ estError μ ℱ x (t + 1) ω) | ℱ t] =ᵐ[μ]
      fun ω ↦ (M * crossErrorCov μ ℱ x t ω).trace := by
  let xpred := statePredNext μ ℱ x t
  let rho := predError μ ℱ x t
  let e1 := estError μ ℱ x (t + 1)
  have h1_int := integrable_dotProduct_mulVec
    (memLp_statePredNext (ℱ := ℱ) hx) (memLp_estError (ℱ := ℱ) hx) M
  have h2_int := integrable_dotProduct_mulVec
    (memLp_predError (ℱ := ℱ) hx) (memLp_estError (ℱ := ℱ) hx) M
  have hpt : (fun ω ↦ x (t + 1) ω ⬝ᵥ (M *ᵥ e1 ω)) =
      fun ω ↦ xpred ω ⬝ᵥ (M *ᵥ e1 ω) + rho ω ⬝ᵥ (M *ᵥ e1 ω) := by
    ext ω; rw [state_succ_eq_statePredNext_add_predError μ ℱ x t ω, add_dotProduct]
  rw [hpt]
  have hadd : μ[fun ω ↦ xpred ω ⬝ᵥ (M *ᵥ e1 ω) + rho ω ⬝ᵥ (M *ᵥ e1 ω) | ℱ t] =ᵐ[μ]
      μ[fun ω ↦ xpred ω ⬝ᵥ (M *ᵥ e1 ω) | ℱ t] + μ[fun ω ↦ rho ω ⬝ᵥ (M *ᵥ e1 ω) | ℱ t] :=
    condExp_add h1_int h2_int (ℱ t)
  have hzero : μ[fun ω ↦ xpred ω ⬝ᵥ (M *ᵥ e1 ω) | ℱ t] =ᵐ[μ] 0 :=
    condExp_dotProduct_zero_of_condExp_zero ℱ t stronglyMeasurable_condExp
      (memLp_statePredNext hx) (memLp_estError hx)
      (condExp_estError_of_le x hle hm (hx.integrable one_le_two)) M
  filter_upwards [hadd, hzero,
    condExp_bilinear_matrix_eq ℱ t (memLp_estError (ℱ := ℱ) hx)
      (memLp_predError (ℱ := ℱ) hx) M] with ω ha hz hb
  simp only [Pi.add_apply, Pi.zero_apply] at ha hz; rw [ha, hz, zero_add, hb]; rfl

end EstimatesAndErrorCovariances

section NoiseStatistics

variable {Ω n m q ι κ : Type*} [MeasurableSpace Ω]

private lemma holderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 := ⟨by
  rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp)]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num⟩

/-- Finite fourth-moment regularity (Assumption 1): `MemLp f 4 μ`. -/
@[expose]
def HasFiniteFourthMoment [Fintype ι] (μ : Measure Ω) (f : Ω → ι → ℝ) : Prop := MemLp f 4 μ

lemma hasFiniteFourthMoment_def [Fintype ι] (μ : Measure Ω) (f : Ω → ι → ℝ) :
    HasFiniteFourthMoment μ f ↔ MemLp f 4 μ := Iff.rfl

/-- Characterization of `HasFiniteFourthMoment` in terms of `(f · ⬝ᵥ f ·)^2`. -/
theorem hasFiniteFourthMoment_iff_integrable_sq_norm [Fintype ι] {μ : Measure Ω}
    {f : Ω → ι → ℝ} :
    HasFiniteFourthMoment μ f ↔
      AEMeasurable f μ ∧ Integrable (fun ω ↦ (f ω ⬝ᵥ f ω) ^ 2) μ := by
  constructor
  · intro hf
    refine ⟨hf.aestronglyMeasurable.aemeasurable, ?_⟩
    have hc := memLp_pi_iff.mp hf
    have h4 := holderTriple_four_four_two
    have hsq : ∀ i : ι, MemLp (fun ω ↦ f ω i * f ω i) 2 μ := fun i ↦ (hc i).mul (hc i)
    have hdot : MemLp (fun ω ↦ f ω ⬝ᵥ f ω) 2 μ :=
      show MemLp (fun ω ↦ ∑ i : ι, f ω i * f ω i) 2 μ from
        memLp_finsetSum Finset.univ fun i _ ↦ hsq i
    exact (hdot.integrable_mul hdot).congr (Filter.Eventually.of_forall fun ω ↦ by
      simp [pow_two])
  · rintro ⟨hfm, hint⟩
    refine memLp_pi_iff.mpr fun i ↦ ?_
    have hfi : AEStronglyMeasurable (fun ω ↦ f ω i) μ :=
      (continuous_apply i).comp_aestronglyMeasurable hfm.aestronglyMeasurable
    rw [← integrable_norm_rpow_iff hfi (by norm_num) (by norm_num : (4 : ℝ≥0∞) ≠ ⊤)]
    refine hint.mono' (hfi.norm.aemeasurable.pow_const _).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    have hterm : (f ω i) ^ 2 ≤ f ω ⬝ᵥ f ω := by
      simpa [dotProduct, sq] using Finset.single_le_sum (f := fun j ↦ f ω j * f ω j)
        (fun j _ ↦ mul_self_nonneg (f ω j)) (Finset.mem_univ i)
    have hrw : ‖‖f ω i‖ ^ (4 : ℝ≥0∞).toReal‖ = ((f ω i) ^ 2) ^ 2 := by
      rw [ENNReal.toReal_ofNat, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs,
        Real.rpow_ofNat]
      calc |f ω i| ^ 4 = (|f ω i| ^ 2) ^ 2 := by ring
        _ = ((f ω i) ^ 2) ^ 2 := by rw [sq_abs]
    rw [hrw]
    exact pow_le_pow_left₀ (sq_nonneg _) hterm 2

lemma HasFiniteFourthMoment.memLp_two [Fintype ι] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ι → ℝ} (hf : HasFiniteFourthMoment μ f) : MemLp f 2 μ := hf.mono_exponent (by norm_num)
lemma HasFiniteFourthMoment.integrable [Fintype ι] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ι → ℝ} (hf : HasFiniteFourthMoment μ f) : Integrable f μ :=
  (hf.memLp_two).integrable one_le_two
lemma HasFiniteFourthMoment.add [Fintype ι] {μ : Measure Ω} {f g : Ω → ι → ℝ}
    (hf : HasFiniteFourthMoment μ f) (hg : HasFiniteFourthMoment μ g) :
    HasFiniteFourthMoment μ (f + g) := MemLp.add hf hg
lemma HasFiniteFourthMoment.sub [Fintype ι] {μ : Measure Ω} {f g : Ω → ι → ℝ}
    (hf : HasFiniteFourthMoment μ f) (hg : HasFiniteFourthMoment μ g) :
    HasFiniteFourthMoment μ (f - g) := MemLp.sub hf hg
lemma HasFiniteFourthMoment.mulVec [Fintype ι] [Fintype κ] {μ : Measure Ω}
    (M : Matrix κ ι ℝ) {f : Ω → ι → ℝ} (hf : HasFiniteFourthMoment μ f) :
    HasFiniteFourthMoment μ (fun ω ↦ M *ᵥ f ω) := memLp_mulVec_full M hf
lemma hasFiniteFourthMoment_const [Fintype ι] {μ : Measure Ω} [IsFiniteMeasure μ]
    (c : ι → ℝ) : HasFiniteFourthMoment μ (fun _ ↦ c) := memLp_const c

/-- Mean vector `E[v] = ∫ ω, v ω ∂μ`. -/
@[expose]
noncomputable def vecMean [Fintype ι] (μ : Measure Ω) (v : Ω → ι → ℝ) : ι → ℝ := ∫ ω, v ω ∂μ
lemma vecMean_def [Fintype ι] (μ : Measure Ω) (v : Ω → ι → ℝ) :
    vecMean μ v = ∫ ω, v ω ∂μ := rfl
lemma vecMean_apply [Fintype ι] {μ : Measure Ω} {v : Ω → ι → ℝ}
    (hv : Integrable v μ) (i : ι) : vecMean μ v i = ∫ ω, v ω i ∂μ :=
  eval_integral (integrable_pi_iff.mp hv) i

/-- Centered random vector `v ω - E[v]`. -/
@[expose] noncomputable def centeredVec [Fintype ι] (μ : Measure Ω) (v : Ω → ι → ℝ) : Ω → ι → ℝ :=
  fun ω ↦ v ω - vecMean μ v
lemma centeredVec_def [Fintype ι] (μ : Measure Ω) (v : Ω → ι → ℝ) :
    centeredVec μ v = fun ω ↦ v ω - vecMean μ v := rfl
lemma vecMean_centeredVec [Fintype ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {v : Ω → ι → ℝ} (hv : Integrable v μ) : vecMean μ (centeredVec μ v) = 0 := by
  rw [vecMean_def, centeredVec_def, integral_sub hv (integrable_const _)]; simp [vecMean_def]
lemma centeredVec_of_vecMean_eq_zero [Fintype ι] {μ : Measure Ω} {v : Ω → ι → ℝ}
    (hv : vecMean μ v = 0) : centeredVec μ v = v := by ext ω i; simp [centeredVec_def, hv]
lemma memLp_centeredVec [Fintype ι] {μ : Measure Ω} [IsFiniteMeasure μ]
    {v : Ω → ι → ℝ} {p : ℝ≥0∞} (hv : MemLp v p μ) : MemLp (centeredVec μ v) p μ :=
  hv.sub (memLp_const _)
lemma HasFiniteFourthMoment.centeredVec [Fintype ι] {μ : Measure Ω} [IsFiniteMeasure μ]
    {v : Ω → ι → ℝ} (hv : HasFiniteFourthMoment μ v) :
    HasFiniteFourthMoment μ (centeredVec μ v) := memLp_centeredVec hv

/-- Covariance matrix `Cov(v) = E[(v - E[v]) (v - E[v])ᵀ]`. -/
@[expose] noncomputable def covMatrix [Fintype ι] (μ : Measure Ω) (v : Ω → ι → ℝ) : Matrix ι ι ℝ :=
  fun i j ↦ ∫ ω, centeredVec μ v ω i * centeredVec μ v ω j ∂μ
@[simp, grind =] lemma covMatrix_apply [Fintype ι] (μ : Measure Ω) (v : Ω → ι → ℝ) (i j : ι) :
    covMatrix μ v i j = ∫ ω, centeredVec μ v ω i * centeredVec μ v ω j ∂μ := rfl

/-- Cross-covariance matrix `Cov(v₁, v₂) = E[(v₁ - E[v₁]) (v₂ - E[v₂])ᵀ]`. -/
@[expose] noncomputable def crossCovMatrix [Fintype ι] [Fintype κ] (μ : Measure Ω)
    (v₁ : Ω → ι → ℝ) (v₂ : Ω → κ → ℝ) : Matrix ι κ ℝ :=
  fun i j ↦ ∫ ω, centeredVec μ v₁ ω i * centeredVec μ v₂ ω j ∂μ
@[simp, grind =] lemma crossCovMatrix_apply [Fintype ι] [Fintype κ] (μ : Measure Ω)
    (v₁ : Ω → ι → ℝ) (v₂ : Ω → κ → ℝ) (i : ι) (j : κ) :
    crossCovMatrix μ v₁ v₂ i j = ∫ ω, centeredVec μ v₁ ω i * centeredVec μ v₂ ω j ∂μ := rfl

lemma isSymm_covMatrix [Fintype ι] (μ : Measure Ω) (v : Ω → ι → ℝ) :
    (covMatrix μ v).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, covMatrix_apply, mul_comm]

/-- Positive semidefiniteness of `covMatrix μ v` for `L²(μ)` random vectors. -/
theorem posSemidef_covMatrix [Fintype ι] {μ : Measure Ω} [IsFiniteMeasure μ]
    {v : Ω → ι → ℝ} (hv : MemLp v 2 μ) : (covMatrix μ v).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_covMatrix μ v)) fun x ↦ ?_
  have hc := memLp_pi_iff.mp (memLp_centeredVec hv)
  have hint : ∀ i j : ι,
      Integrable (fun ω ↦ x i * (centeredVec μ v ω i * centeredVec μ v ω j) * x j) μ :=
    fun i j ↦ (((hc i).integrable_mul (hc j)).const_mul (x i)).mul_const (x j)
  have hpt : (fun ω ↦ (∑ i : ι, x i * centeredVec μ v ω i) ^ 2) =
      fun ω ↦ ∑ i : ι, ∑ j : ι, x i * (centeredVec μ v ω i * centeredVec μ v ω j) * x j := by
    ext ω; rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hquad : star x ⬝ᵥ (covMatrix μ v *ᵥ x) =
      ∫ ω, (∑ i : ι, x i * centeredVec μ v ω i) ^ 2 ∂μ := by
    rw [hpt, integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
    simp only [star_trivial, dotProduct, Matrix.mulVec, covMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint i j]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_mul_const, integral_const_mul]; ring
  rw [hquad]; exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Trace identity `E[(v - E[v])ᵀ M (v - E[v])] = tr(M Cov(v))`. -/
theorem integral_quadForm_centeredVec [Fintype ι] {μ : Measure Ω} [IsFiniteMeasure μ]
    (M : Matrix ι ι ℝ) {v : Ω → ι → ℝ} (hv : MemLp v 2 μ) :
    ∫ ω, quadForm M (centeredVec μ v ω) ∂μ = (M * covMatrix μ v).trace := by
  have hc := memLp_pi_iff.mp (memLp_centeredVec hv)
  have hint : ∀ i j : ι,
      Integrable (fun ω ↦ M i j * (centeredVec μ v ω j * centeredVec μ v ω i)) μ :=
    fun i j ↦ ((hc j).integrable_mul (hc i)).const_mul (M i j)
  have hpt : (fun ω ↦ quadForm M (centeredVec μ v ω)) =
      fun ω ↦ ∑ i : ι, ∑ j : ι, M i j * (centeredVec μ v ω j * centeredVec μ v ω i) := by
    ext ω; simp only [quadForm_def, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpt, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, covMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint i j]
  exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul (M i j) _

private lemma integral_mulVec_mul_mulVec [Fintype n] {μ : Measure Ω}
    (C : Matrix q n ℝ) {v : Ω → n → ℝ} (hv : ∀ i, MemLp (fun ω ↦ v ω i) 2 μ) (i j : q) :
    ∫ ω, (C *ᵥ v ω) i * (C *ᵥ v ω) j ∂μ =
      ∑ a : n, (∑ b : n, C i b * ∫ ω, v ω b * v ω a ∂μ) * C j a := by
  have hpt : (fun ω ↦ (C *ᵥ v ω) i * (C *ᵥ v ω) j) =
      fun ω ↦ ∑ a : n, ∑ b : n, C i b * (v ω b * v ω a) * C j a := by
    ext ω; simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  rw [hpt, integral_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦
    show Integrable (fun ω ↦ C i b * (v ω b * v ω a) * C j a) μ from
      (((hv b).integrable_mul (hv a)).const_mul (C i b)).mul_const (C j a)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun b _ ↦
    show Integrable (fun ω ↦ C i b * (v ω b * v ω a) * C j a) μ from
      (((hv b).integrable_mul (hv a)).const_mul (C i b)).mul_const (C j a), Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [integral_mul_const, integral_const_mul]

/-- Combined centered noise `p_t = C (w_t - w̄) + (ε_t - ε̄)`. -/
@[expose] noncomputable def combinedNoise [Fintype n] [Fintype q] (μ : Measure Ω)
    (C : Matrix q n ℝ) (w : Ω → n → ℝ) (ε : Ω → q → ℝ) : Ω → q → ℝ :=
  fun ω ↦ C *ᵥ centeredVec μ w ω + centeredVec μ ε ω

lemma combinedNoise_def [Fintype n] [Fintype q] (μ : Measure Ω)
    (C : Matrix q n ℝ) (w : Ω → n → ℝ) (ε : Ω → q → ℝ) :
    combinedNoise μ C w ε = fun ω ↦ C *ᵥ centeredVec μ w ω + centeredVec μ ε ω := rfl

/-- Mean of `combinedNoise` is zero. -/
lemma vecMean_combinedNoise [Fintype n] [Fintype q] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (C : Matrix q n ℝ) {w : Ω → n → ℝ} {ε : Ω → q → ℝ}
    (hw : Integrable w μ) (hε : Integrable ε μ) : vecMean μ (combinedNoise μ C w ε) = 0 := by
  have hcw : Integrable (centeredVec μ w) μ := hw.sub (integrable_const _)
  have hce : Integrable (centeredVec μ ε) μ := hε.sub (integrable_const _)
  have hCw : Integrable (fun ω ↦ C *ᵥ centeredVec μ w ω) μ := integrable_pi_iff.mpr fun i ↦ by
    simp only [Matrix.mulVec, dotProduct]
    exact integrable_finsetSum Finset.univ fun j _ ↦
      ((integrable_pi_iff.mp hcw) j).const_mul (C i j)
  rw [vecMean_def, combinedNoise_def, integral_add hCw hce]
  have hCw0 : ∫ ω, C *ᵥ centeredVec μ w ω ∂μ = 0 := by
    ext i; rw [eval_integral (integrable_pi_iff.mp hCw) i]; simp only [Matrix.mulVec, dotProduct]
    rw [integral_finsetSum Finset.univ fun j _ ↦ ((integrable_pi_iff.mp hcw) j).const_mul (C i j)]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [integral_const_mul]
      have h0 := congrFun (vecMean_centeredVec μ hw) j
      rw [vecMean_apply hcw j] at h0; simp [h0]
  rw [hCw0, zero_add]; exact vecMean_centeredVec μ hε

/-- Algebraic combined noise covariance `P = C W Cᵀ + C H + (C H)ᵀ + E`. -/
@[expose] def combinedNoiseCov [Fintype n] (C : Matrix q n ℝ) (W : Matrix n n ℝ)
    (H : Matrix n q ℝ) (E : Matrix q q ℝ) : Matrix q q ℝ :=
  C * W * Cᵀ + C * H + (C * H)ᵀ + E

lemma combinedNoiseCov_def [Fintype n] (C : Matrix q n ℝ) (W : Matrix n n ℝ)
    (H : Matrix n q ℝ) (E : Matrix q q ℝ) :
    combinedNoiseCov C W H E = C * W * Cᵀ + C * H + (C * H)ᵀ + E := rfl

lemma isSymm_combinedNoiseCov [Fintype n] (C : Matrix q n ℝ)
    {W : Matrix n n ℝ} {H : Matrix n q ℝ} {E : Matrix q q ℝ}
    (hW : W.IsSymm) (hE : E.IsSymm) : (combinedNoiseCov C W H E).IsSymm := by
  rw [combinedNoiseCov_def, Matrix.IsSymm]
  simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
    hW.eq, hE.eq, Matrix.mul_assoc]; abel

/-- Covariance matrix of `combinedNoise` equals `combinedNoiseCov`. -/
theorem covMatrix_combinedNoise_eq [Fintype n] [Fintype q] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (C : Matrix q n ℝ) {w : Ω → n → ℝ} {ε : Ω → q → ℝ}
    (hw : MemLp w 2 μ) (hε : MemLp ε 2 μ) :
    covMatrix μ (combinedNoise μ C w ε) =
      combinedNoiseCov C (covMatrix μ w) (crossCovMatrix μ w ε) (covMatrix μ ε) := by
  have h0 := vecMean_combinedNoise μ C (hw.integrable one_le_two) (hε.integrable one_le_two)
  have hcw := memLp_pi_iff.mp (memLp_centeredVec hw)
  have hce := memLp_pi_iff.mp (memLp_centeredVec hε)
  have hCw := memLp_pi_iff.mp (memLp_mulVec_full C (memLp_centeredVec hw))
  ext i j
  rw [covMatrix_apply, centeredVec_of_vecMean_eq_zero h0, combinedNoise_def]
  simp only [Pi.add_apply, combinedNoiseCov_def, Matrix.add_apply, Matrix.transpose_apply,
    Matrix.mul_apply, covMatrix_apply, crossCovMatrix_apply]
  have hint1 : Integrable (fun ω ↦ (C *ᵥ centeredVec μ w ω) i * (C *ᵥ centeredVec μ w ω) j) μ :=
    (hCw i).integrable_mul (hCw j)
  have hint2 : Integrable (fun ω ↦ (C *ᵥ centeredVec μ w ω) i * centeredVec μ ε ω j) μ :=
    (hCw i).integrable_mul (hce j)
  have hint3 : Integrable (fun ω ↦ centeredVec μ ε ω i * (C *ᵥ centeredVec μ w ω) j) μ :=
    (hce i).integrable_mul (hCw j)
  have hint4 : Integrable (fun ω ↦ centeredVec μ ε ω i * centeredVec μ ε ω j) μ :=
    (hce i).integrable_mul (hce j)
  have hint12 : Integrable (fun ω ↦ (C *ᵥ centeredVec μ w ω) i * (C *ᵥ centeredVec μ w ω) j +
      (C *ᵥ centeredVec μ w ω) i * centeredVec μ ε ω j) μ := hint1.add hint2
  have hint34 : Integrable (fun ω ↦ centeredVec μ ε ω i * (C *ᵥ centeredVec μ w ω) j +
      centeredVec μ ε ω i * centeredVec μ ε ω j) μ := hint3.add hint4
  have hpt : ∀ ω, ((C *ᵥ centeredVec μ w ω) i + centeredVec μ ε ω i) *
      ((C *ᵥ centeredVec μ w ω) j + centeredVec μ ε ω j) =
      ((C *ᵥ centeredVec μ w ω) i * (C *ᵥ centeredVec μ w ω) j +
        (C *ᵥ centeredVec μ w ω) i * centeredVec μ ε ω j) +
      (centeredVec μ ε ω i * (C *ᵥ centeredVec μ w ω) j +
        centeredVec μ ε ω i * centeredVec μ ε ω j) := fun ω ↦ by ring
  simp_rw [hpt]
  rw [integral_add hint12 hint34, integral_add hint1 hint2,
    integral_add hint3 hint4, integral_mulVec_mul_mulVec C hcw i j]
  have t2 : ∫ ω, (C *ᵥ centeredVec μ w ω) i * centeredVec μ ε ω j ∂μ =
      ∑ a : n, C i a * ∫ ω, centeredVec μ w ω a * centeredVec μ ε ω j ∂μ := by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    rw [integral_finsetSum Finset.univ fun a _ ↦
      show Integrable (fun ω ↦ C i a * centeredVec μ w ω a * centeredVec μ ε ω j) μ from
        (((hcw a).integrable_mul (hce j)).const_mul (C i a)).congr
          (Filter.Eventually.of_forall fun ω ↦ by simp only [Pi.mul_apply]; ring)]
    exact Finset.sum_congr rfl fun a _ ↦ by
      simp_rw [mul_assoc]; exact integral_const_mul (C i a) _
  have t3 : ∫ ω, centeredVec μ ε ω i * (C *ᵥ centeredVec μ w ω) j ∂μ =
      ∑ a : n, C j a * ∫ ω, centeredVec μ w ω a * centeredVec μ ε ω i ∂μ := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    have hfun : (fun ω ↦ ∑ x : n, centeredVec μ ε ω i * (C j x * centeredVec μ w ω x)) =
        fun ω ↦ ∑ x : n, C j x * (centeredVec μ w ω x * centeredVec μ ε ω i) := by
      ext ω; exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hfun, integral_finsetSum Finset.univ fun a _ ↦
      show Integrable (fun ω ↦ C j a * (centeredVec μ w ω a * centeredVec μ ε ω i)) μ from
        ((hcw a).integrable_mul (hce i)).const_mul (C j a)]
    exact Finset.sum_congr rfl fun a _ ↦ integral_const_mul (C j a) _
  rw [t2, t3]; ring

/-- `combinedNoiseCov` is positive semidefinite when `fromBlocks W H Hᵀ E` is positive
semidefinite. -/
theorem posSemidef_combinedNoiseCov_of_block [Fintype n] [Finite q] (C : Matrix q n ℝ)
    {W : Matrix n n ℝ} {H : Matrix n q ℝ} {E : Matrix q q ℝ}
    (hblk : (Matrix.fromBlocks W H Hᵀ E).PosSemidef) :
    (combinedNoiseCov C W H E).PosSemidef := by
  cases nonempty_fintype q
  have hW : W.IsSymm := by
    ext i j; simpa using congrFun (congrFun hblk.1.eq (Sum.inl i)) (Sum.inl j)
  have hE : E.IsSymm := by
    ext i j; simpa using congrFun (congrFun hblk.1.eq (Sum.inr i)) (Sum.inr j)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_combinedNoiseCov C hW hE)) fun v ↦ ?_
  have hpos := hblk.dotProduct_mulVec_nonneg (Sum.elim (Cᵀ *ᵥ v) v)
  have h1 : (Cᵀ *ᵥ v) ⬝ᵥ (W *ᵥ (Cᵀ *ᵥ v)) = v ⬝ᵥ ((C * W * Cᵀ) *ᵥ v) := by
    rw [← quadForm_def, ← quadForm_def, ← quadForm_mul_transpose_mul]
  have h2 : (Cᵀ *ᵥ v) ⬝ᵥ (H *ᵥ v) = v ⬝ᵥ ((C * H) *ᵥ v) := by
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec v C (H *ᵥ v), Matrix.mulVec_mulVec]
  have h3 : v ⬝ᵥ (Hᵀ *ᵥ (Cᵀ *ᵥ v)) = v ⬝ᵥ ((C * H)ᵀ *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, Matrix.transpose_mul]
  have hid :
      star (Sum.elim (Cᵀ *ᵥ v) v) ⬝ᵥ (Matrix.fromBlocks W H Hᵀ E *ᵥ Sum.elim (Cᵀ *ᵥ v) v) =
        star v ⬝ᵥ (combinedNoiseCov C W H E *ᵥ v) := by
    simp only [star_trivial, Matrix.fromBlocks_mulVec, Function.comp_def, Sum.elim_inl,
      Sum.elim_inr, sumElim_dotProduct_sumElim, dotProduct_add, h1, h2, h3,
      combinedNoiseCov_def, Matrix.add_mulVec]
    ring
  rwa [← hid]

/-- `combinedNoiseCov` of empirical covariances `(W, H, E)` of `L²` noise vectors is positive
semidefinite. -/
theorem posSemidef_combinedNoiseCov [Fintype n] [Fintype q] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (C : Matrix q n ℝ) {w : Ω → n → ℝ} {ε : Ω → q → ℝ}
    (hw : MemLp w 2 μ) (hε : MemLp ε 2 μ) :
    (combinedNoiseCov C (covMatrix μ w) (crossCovMatrix μ w ε) (covMatrix μ ε)).PosSemidef := by
  rw [← covMatrix_combinedNoise_eq μ C hw hε]
  exact posSemidef_covMatrix
    ((memLp_mulVec_full C (memLp_centeredVec hw)).add (memLp_centeredVec hε))

/-- Independence of initial state `x₀` and the time-indexed noise pairs `(w_t, ε_t)`. -/
@[expose] def IsNoiseProcessIndependent (μ : Measure Ω)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) (ε : ℕ → Ω → q → ℝ) : Prop :=
  ProbabilityTheory.iIndep
    (fun k : Option ℕ ↦
      Option.elim k (MeasurableSpace.comap x₀ inferInstance)
        (fun t ↦ MeasurableSpace.comap (fun ω ↦ (w t ω, ε t ω)) inferInstance)) μ

lemma isNoiseProcessIndependent_iff (μ : Measure Ω)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) (ε : ℕ → Ω → q → ℝ) :
    IsNoiseProcessIndependent μ x₀ w ε ↔
      ProbabilityTheory.iIndep
        (fun k : Option ℕ ↦
          Option.elim k (MeasurableSpace.comap x₀ inferInstance)
            (fun t ↦ MeasurableSpace.comap (fun ω ↦ (w t ω, ε t ω)) inferInstance)) μ :=
  Iff.rfl

omit [MeasurableSpace Ω] in
private lemma extFiltration_le_noisePast [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {ε : ℕ → Ω → q → ℝ} {u : ℕ → Ω → m → ℝ} {N : ℕ}
    (hu : ∀ t < N, StronglyMeasurable[obsFiltration
      (outputProcess C (stateProcess A B x₀ w u) ε) u t] (u t)) :
    ∀ t < N,
      extFiltration (stateProcess A B x₀ w u)
        (outputProcess C (stateProcess A B x₀ w u) ε) u t ≤
        MeasurableSpace.comap x₀ inferInstance ⊔
          ⨆ k : Fin (t + 1),
            MeasurableSpace.comap (fun ω ↦ (w k.1 ω, ε k.1 ω)) inferInstance := by
  let x := stateProcess A B x₀ w u
  let y := outputProcess C x ε
  let noisePast : ℕ → MeasurableSpace Ω := fun t ↦
    MeasurableSpace.comap x₀ inferInstance ⊔
      ⨆ k : Fin (t + 1), MeasurableSpace.comap (fun ω ↦ (w k.1 ω, ε k.1 ω)) inferInstance
  have hmono : Monotone noisePast := fun _ _ hst ↦ sup_le_sup le_rfl (iSup_le fun k ↦
    le_iSup_of_le ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.add_le_add_right hst 1)⟩ le_rfl)
  have hwt : ∀ k, Measurable[noisePast k] (w k) := fun k ↦ measurable_iff_comap_le.mpr <| le_trans
    (by have : w k = Prod.fst ∘ (fun ω ↦ (w k ω, ε k ω)) := rfl
        rw [this, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono measurable_fst.comap_le)
    (le_trans (le_iSup (fun j : Fin (k + 1) ↦
      MeasurableSpace.comap (fun ω ↦ (w j.1 ω, ε j.1 ω)) inferInstance) ⟨k, Nat.lt_succ_self k⟩)
      le_sup_right)
  have hεt : ∀ k, Measurable[noisePast k] (ε k) := fun k ↦ measurable_iff_comap_le.mpr <| le_trans
    (by have : ε k = Prod.snd ∘ (fun ω ↦ (w k ω, ε k ω)) := rfl
        rw [this, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono measurable_snd.comap_le)
    (le_trans (le_iSup (fun j : Fin (k + 1) ↦
      MeasurableSpace.comap (fun ω ↦ (w j.1 ω, ε j.1 ω)) inferInstance) ⟨k, Nat.lt_succ_self k⟩)
      le_sup_right)
  intro t ht
  induction t with
  | zero =>
    have hx0 : Measurable[noisePast 0] (x 0) := measurable_iff_comap_le.mpr le_sup_left
    have hy0 : Measurable[noisePast 0] (y 0) :=
      (measurable_mulVec (noisePast 0) C hx0).add (hεt 0)
    refine sup_le (sup_le (iSup_le fun k ↦ ?_) (iSup_le fun k ↦ Fin.elim0 k)) (iSup_le fun k ↦ ?_)
    · obtain ⟨k, hk⟩ := k; obtain rfl : k = 0 := by omega
      change MeasurableSpace.comap (y 0) inferInstance ≤ noisePast 0; exact hy0.comap_le
    · obtain ⟨k, hk⟩ := k; obtain rfl : k = 0 := by omega
      change MeasurableSpace.comap (x 0) inferInstance ≤ noisePast 0; exact hx0.comap_le
  | succ t ih =>
    have ht_lt : t < N := Nat.lt_of_succ_lt ht
    have ih' := ih ht_lt
    have hx_t : Measurable[noisePast t] (x t) :=
      (measurable_extFiltration_state x y u le_rfl).mono ih' le_rfl
    have hu_t : Measurable[noisePast t] (u t) :=
      (hu t ht_lt).measurable.mono ((obsFiltration_le_extFiltration x y u t).trans ih') le_rfl
    have hx_s : Measurable[noisePast (t + 1)] (x (t + 1)) :=
      ((measurable_mulVec (noisePast (t + 1)) A (hx_t.mono (hmono (Nat.le_succ t)) le_rfl)).add
        (measurable_mulVec (noisePast (t + 1)) B
          (hu_t.mono (hmono (Nat.le_succ t)) le_rfl))).add (hwt (t + 1))
    have hy_s : Measurable[noisePast (t + 1)] (y (t + 1)) :=
      (measurable_mulVec (noisePast (t + 1)) C hx_s).add (hεt (t + 1))
    refine sup_le (sup_le (iSup_le fun k ↦ ?_) (iSup_le fun k ↦ ?_)) (iSup_le fun k ↦ ?_)
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp k.2) with hk | hk
      · exact ((measurable_extFiltration_output x y u (Nat.lt_succ_iff.mp hk)).mono
          (ih'.trans (hmono (Nat.le_succ t))) le_rfl).comap_le
      · rw [hk]; exact hy_s.comap_le
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp k.2) with hk | hk
      · exact ((measurable_extFiltration_control x y u hk).mono
          (ih'.trans (hmono (Nat.le_succ t))) le_rfl).comap_le
      · rw [hk]; exact (hu_t.mono (hmono (Nat.le_succ t)) le_rfl).comap_le
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp k.2) with hk | hk
      · exact ((measurable_extFiltration_state x y u (Nat.lt_succ_iff.mp hk)).mono
          (ih'.trans (hmono (Nat.le_succ t))) le_rfl).comap_le
      · rw [hk]; exact hx_s.comap_le

/-- Under `IsNoiseProcessIndependent`, for any causal policy `u` and step `t ∈ [1, N]`, the
noise pair `(w_t, ε_t)` is independent of `ℱ̄_{t-1}`. -/
theorem indep_extFiltration_noise_of_admissible [Fintype n] [Fintype m]
    {μ : Measure Ω} (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {ε : ℕ → Ω → q → ℝ} {u : ℕ → Ω → m → ℝ} {N : ℕ}
    (hx₀ : Measurable x₀) (hw : ∀ t, Measurable (w t)) (hε : ∀ t, Measurable (ε t))
    (hind : IsNoiseProcessIndependent μ x₀ w ε)
    (hu : ∀ t < N, StronglyMeasurable[obsFiltration
      (outputProcess C (stateProcess A B x₀ w u) ε) u t] (u t)) :
    ∀ t ∈ Set.Icc 1 N,
      ProbabilityTheory.Indep
        (extFiltration (stateProcess A B x₀ w u)
          (outputProcess C (stateProcess A B x₀ w u) ε) u (t - 1))
        (MeasurableSpace.comap (fun ω ↦ (w t ω, ε t ω)) inferInstance) μ := by
  intro t ht
  have ht1 : 1 ≤ t := ht.1
  have htN : t ≤ N := ht.2
  have hsub : t - 1 < N := by omega
  let mFam : Option ℕ → MeasurableSpace Ω := fun k ↦
    Option.elim k (MeasurableSpace.comap x₀ inferInstance)
      (fun s ↦ MeasurableSpace.comap (fun ω ↦ (w s ω, ε s ω)) inferInstance)
  have hm_le : ∀ k : Option ℕ, mFam k ≤ ‹MeasurableSpace Ω› := fun k ↦ match k with
    | none => hx₀.comap_le
    | some s => ((hw s).prodMk (hε s)).comap_le
  let S : Set (Option ℕ) := {k | k = none ∨ ∃ s < t, k = some s}
  let T : Set (Option ℕ) := {some t}
  have hST : Disjoint S T := by
    rw [Set.disjoint_left]
    rintro k (rfl | ⟨s, hs, rfl⟩) hT
    · simp [T] at hT
    · simp only [T, Set.mem_singleton_iff, Option.some.injEq] at hT; exact hs.ne hT
  have hindST := ProbabilityTheory.indep_iSup_of_disjoint hm_le hind hST
  have hleft : extFiltration (stateProcess A B x₀ w u)
      (outputProcess C (stateProcess A B x₀ w u) ε) u (t - 1) ≤ ⨆ i ∈ S, mFam i := by
    refine (extFiltration_le_noisePast A B C hu (t - 1) hsub).trans ?_
    refine sup_le (le_iSup_of_le none (le_iSup_of_le (Or.inl rfl) le_rfl)) (iSup_le fun k ↦ ?_)
    have hk_lt : k.1 < t := by have hk' := k.2; omega
    exact le_iSup_of_le (some k.1) (le_iSup_of_le (Or.inr ⟨k.1, hk_lt, rfl⟩) le_rfl)
  exact ProbabilityTheory.indep_of_indep_of_le hindST hleft
    (le_iSup_of_le (some t) (le_iSup_of_le (Set.mem_singleton (some t)) le_rfl))

/-- Weighted third-order noise vector `M_v = E[quadForm Q (v - v̄) • (v - v̄)]`. -/
@[expose] noncomputable def thirdMomentVec [Fintype ι] (μ : Measure Ω) (Q : Matrix ι ι ℝ)
    (v : Ω → ι → ℝ) : ι → ℝ :=
  ∫ ω, quadForm Q (centeredVec μ v ω) • centeredVec μ v ω ∂μ

lemma thirdMomentVec_def [Fintype ι] (μ : Measure Ω) (Q : Matrix ι ι ℝ) (v : Ω → ι → ℝ) :
    thirdMomentVec μ Q v = ∫ ω, quadForm Q (centeredVec μ v ω) • centeredVec μ v ω ∂μ := rfl

lemma thirdMomentVec_apply [Fintype ι] {μ : Measure Ω} [IsFiniteMeasure μ]
    (Q : Matrix ι ι ℝ) {v : Ω → ι → ℝ} (hv : HasFiniteFourthMoment μ v) (i : ι) :
    thirdMomentVec μ Q v i = ∫ ω, centeredVec μ v ω i * quadForm Q (centeredVec μ v ω) ∂μ := by
  have hcc := memLp_pi_iff.mp (memLp_centeredVec hv)
  have h4 := holderTriple_four_four_two
  have hq : MemLp (fun ω ↦ quadForm Q (centeredVec μ v ω)) 2 μ := by
    have hfun : ∀ ω, quadForm Q (centeredVec μ v ω) =
        ∑ a : ι, ∑ b : ι, Q a b * (centeredVec μ v ω b * centeredVec μ v ω a) := fun ω ↦ by
      simp only [quadForm_def, dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    simp_rw [hfun]
    exact memLp_finsetSum Finset.univ fun a _ ↦
      show MemLp (fun ω ↦ ∑ b : ι, Q a b * (centeredVec μ v ω b * centeredVec μ v ω a)) 2 μ from
        memLp_finsetSum Finset.univ fun b _ ↦
          ((hcc b).mul (hcc a) : MemLp _ 2 μ).const_mul (Q a b)
  have hint_pi : Integrable (fun ω ↦ quadForm Q (centeredVec μ v ω) • centeredVec μ v ω) μ :=
    integrable_pi_iff.mpr fun j ↦
      hq.integrable_mul ((hcc j).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))
  rw [thirdMomentVec_def, eval_integral (integrable_pi_iff.mp hint_pi) i]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
    simp [Pi.smul_apply, smul_eq_mul, mul_comm])

/-- Fourth central quadratic moment `m_v = E[(quadForm Q (v - v̄) - tr(Q Cov(v)))^2]`. -/
@[expose] noncomputable def fourthCentralQuad [Fintype ι] (μ : Measure Ω) (Q : Matrix ι ι ℝ)
    (v : Ω → ι → ℝ) : ℝ :=
  ∫ ω, (quadForm Q (centeredVec μ v ω) - (Q * covMatrix μ v).trace) ^ 2 ∂μ

lemma fourthCentralQuad_def [Fintype ι] (μ : Measure Ω) (Q : Matrix ι ι ℝ) (v : Ω → ι → ℝ) :
    fourthCentralQuad μ Q v =
      ∫ ω, (quadForm Q (centeredVec μ v ω) - (Q * covMatrix μ v).trace) ^ 2 ∂μ := rfl

/-- Combined third-order noise vector `M = E[p pᵀ Q_o p]`. -/
@[expose] noncomputable def combinedThirdMomentVec [Fintype n] [Fintype q] (μ : Measure Ω)
    (C : Matrix q n ℝ) (Qo : Matrix q q ℝ) (w : Ω → n → ℝ) (ε : Ω → q → ℝ) : q → ℝ :=
  thirdMomentVec μ Qo (combinedNoise μ C w ε)

lemma combinedThirdMomentVec_def [Fintype n] [Fintype q] (μ : Measure Ω)
    (C : Matrix q n ℝ) (Qo : Matrix q q ℝ) (w : Ω → n → ℝ) (ε : Ω → q → ℝ) :
    combinedThirdMomentVec μ C Qo w ε = thirdMomentVec μ Qo (combinedNoise μ C w ε) := rfl

/-- Pure output-noise third-order vector `M_ε`. -/
@[expose] noncomputable def outputThirdMomentVec [Fintype q] (μ : Measure Ω)
    (Qo : Matrix q q ℝ) (ε : Ω → q → ℝ) : q → ℝ := thirdMomentVec μ Qo ε

lemma outputThirdMomentVec_def [Fintype q] (μ : Measure Ω)
    (Qo : Matrix q q ℝ) (ε : Ω → q → ℝ) :
    outputThirdMomentVec μ Qo ε = thirdMomentVec μ Qo ε := rfl

/-- Cross third-order noise vector `M_{wε} = M - M_ε`. -/
@[expose] noncomputable def crossThirdMomentVec [Fintype n] [Fintype q] (μ : Measure Ω)
    (C : Matrix q n ℝ) (Qo : Matrix q q ℝ) (w : Ω → n → ℝ) (ε : Ω → q → ℝ) : q → ℝ :=
  combinedThirdMomentVec μ C Qo w ε - outputThirdMomentVec μ Qo ε

lemma crossThirdMomentVec_def [Fintype n] [Fintype q] (μ : Measure Ω)
    (C : Matrix q n ℝ) (Qo : Matrix q q ℝ) (w : Ω → n → ℝ) (ε : Ω → q → ℝ) :
    crossThirdMomentVec μ C Qo w ε =
      combinedThirdMomentVec μ C Qo w ε - outputThirdMomentVec μ Qo ε := rfl

/-- Decomposition `M = M_{wε} + M_ε`. -/
theorem combinedThirdMomentVec_eq_cross_add_output [Fintype n] [Fintype q] (μ : Measure Ω)
    (C : Matrix q n ℝ) (Qo : Matrix q q ℝ) (w : Ω → n → ℝ) (ε : Ω → q → ℝ) :
    combinedThirdMomentVec μ C Qo w ε =
      crossThirdMomentVec μ C Qo w ε + outputThirdMomentVec μ Qo ε := by
  simp [crossThirdMomentVec]

/-- Combined fourth central quadratic moment `m_{wε} = E[(pᵀ Q_o p - tr(Q_o P))^2]`. -/
@[expose] noncomputable def combinedFourthCentralQuad [Fintype n] [Fintype q] (μ : Measure Ω)
    (C : Matrix q n ℝ) (Qo : Matrix q q ℝ) (w : Ω → n → ℝ) (ε : Ω → q → ℝ) : ℝ :=
  fourthCentralQuad μ Qo (combinedNoise μ C w ε)

lemma combinedFourthCentralQuad_def [Fintype n] [Fintype q] (μ : Measure Ω)
    (C : Matrix q n ℝ) (Qo : Matrix q q ℝ) (w : Ω → n → ℝ) (ε : Ω → q → ℝ) :
    combinedFourthCentralQuad μ C Qo w ε = fourthCentralQuad μ Qo (combinedNoise μ C w ε) := rfl

/-- Auxiliary second-moment matrix `Z = E[(ε̄ - C δ)(ε̄ - C δ)ᵀ]`. -/
@[expose] noncomputable def zetaSecondMoment [Fintype n] [Fintype q] (μ : Measure Ω)
    (C : Matrix q n ℝ) (w : Ω → n → ℝ) (ε : Ω → q → ℝ) : Matrix q q ℝ :=
  fun i j ↦ ∫ ω, (vecMean μ ε - C *ᵥ centeredVec μ w ω) i *
    (vecMean μ ε - C *ᵥ centeredVec μ w ω) j ∂μ

@[simp, grind =]
lemma zetaSecondMoment_apply [Fintype n] [Fintype q] (μ : Measure Ω)
    (C : Matrix q n ℝ) (w : Ω → n → ℝ) (ε : Ω → q → ℝ) (i j : q) :
    zetaSecondMoment μ C w ε i j =
      ∫ ω, (vecMean μ ε - C *ᵥ centeredVec μ w ω) i *
        (vecMean μ ε - C *ᵥ centeredVec μ w ω) j ∂μ := rfl

/-- Closed-form decomposition `Z = ε̄ ε̄ᵀ + C W Cᵀ`. -/
theorem zetaSecondMoment_eq [Fintype n] [Fintype q] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (C : Matrix q n ℝ) {w : Ω → n → ℝ}
    (hw : MemLp w 2 μ) (ε : Ω → q → ℝ) :
    zetaSecondMoment μ C w ε =
      Matrix.vecMulVec (vecMean μ ε) (vecMean μ ε) + C * covMatrix μ w * Cᵀ := by
  have hcw_int : Integrable (centeredVec μ w) μ := (memLp_centeredVec hw).integrable one_le_two
  have hcw := memLp_pi_iff.mp (memLp_centeredVec hw)
  have hCw := memLp_pi_iff.mp (memLp_mulVec_full C (memLp_centeredVec hw))
  have hCw_mean : ∀ i, ∫ ω, (C *ᵥ centeredVec μ w ω) i ∂μ = 0 := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct]
    rw [integral_finsetSum Finset.univ fun a _ ↦ ((hcw a).integrable one_le_two).const_mul (C i a)]
    exact Finset.sum_eq_zero fun a _ ↦ by
      rw [integral_const_mul]
      have h0 := congrFun (vecMean_centeredVec μ (hw.integrable one_le_two)) a
      rw [vecMean_apply hcw_int a] at h0; simp [h0]
  ext i j
  rw [zetaSecondMoment_apply]
  simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply,
    covMatrix_apply, Pi.sub_apply]
  have hint1 : Integrable (fun _ : Ω ↦ vecMean μ ε i * vecMean μ ε j) μ := integrable_const _
  have hint2 : Integrable (fun ω ↦ vecMean μ ε i * (C *ᵥ centeredVec μ w ω) j) μ :=
    ((hCw j).integrable one_le_two).const_mul (vecMean μ ε i)
  have hint3 : Integrable (fun ω ↦ (C *ᵥ centeredVec μ w ω) i * vecMean μ ε j) μ :=
    ((hCw i).integrable one_le_two).mul_const (vecMean μ ε j)
  have hint4 : Integrable (fun ω ↦ (C *ᵥ centeredVec μ w ω) i * (C *ᵥ centeredVec μ w ω) j) μ :=
    (hCw i).integrable_mul (hCw j)
  have hint12 : Integrable (fun ω ↦ vecMean μ ε i * vecMean μ ε j -
      vecMean μ ε i * (C *ᵥ centeredVec μ w ω) j) μ := hint1.sub hint2
  have hint34 : Integrable (fun ω ↦ (C *ᵥ centeredVec μ w ω) i * vecMean μ ε j -
      (C *ᵥ centeredVec μ w ω) i * (C *ᵥ centeredVec μ w ω) j) μ := hint3.sub hint4
  have hpt : ∀ ω, (vecMean μ ε i - (C *ᵥ centeredVec μ w ω) i) *
      (vecMean μ ε j - (C *ᵥ centeredVec μ w ω) j) =
      (vecMean μ ε i * vecMean μ ε j - vecMean μ ε i * (C *ᵥ centeredVec μ w ω) j) -
      ((C *ᵥ centeredVec μ w ω) i * vecMean μ ε j -
        (C *ᵥ centeredVec μ w ω) i * (C *ᵥ centeredVec μ w ω) j) := fun ω ↦ by ring
  simp_rw [hpt]
  rw [integral_sub hint12 hint34, integral_sub hint1 hint2,
    integral_sub hint3 hint4, integral_const, integral_const_mul, integral_mul_const,
    hCw_mean i, hCw_mean j, integral_mulVec_mul_mulVec C hcw i j]
  simp

end NoiseStatistics

section ProblemFunctionalsAndWeights

variable {Ω n m q : Type*} [MeasurableSpace Ω] [Fintype n] [Fintype m] [Fintype q]

/-- Expected finite-horizon linear-quadratic cost functional
`J(u) = E[x_Nᵀ Q x_N + ∑_{t=0}^{N-1} (x_tᵀ Q x_t + u_tᵀ R u_t)]`. -/
@[expose] noncomputable def lqCost (μ : Measure Ω) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (x : ℕ → Ω → n → ℝ) (u : ℕ → Ω → m → ℝ) (N : ℕ) : ℝ :=
  ∫ ω, (quadForm Q (x N ω) + ∑ t ∈ Finset.range N, (quadForm Q (x t ω) + quadForm R (u t ω))) ∂μ
lemma lqCost_def (μ : Measure Ω) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (x : ℕ → Ω → n → ℝ) (u : ℕ → Ω → m → ℝ) (N : ℕ) :
    lqCost μ Q R x u N = ∫ ω, (quadForm Q (x N ω) +
      ∑ t ∈ Finset.range N, (quadForm Q (x t ω) + quadForm R (u t ω))) ∂μ := rfl

/-- State predictive variance constraint functional
`J_s(u) = E[∑_{t=1}^N (x_tᵀ Q_s x_t - E[x_tᵀ Q_s x_t | ℱ̄_{t-1}])^2]`. -/
@[expose] noncomputable def stateRiskCost (μ : Measure Ω) (ℱbar : ℕ → MeasurableSpace Ω)
    (Qs : Matrix n n ℝ) (x : ℕ → Ω → n → ℝ) (N : ℕ) : ℝ :=
  ∫ ω, ∑ t ∈ Finset.Icc 1 N,
    (quadForm Qs (x t ω) - μ[fun ω' ↦ quadForm Qs (x t ω') | ℱbar (t - 1)] ω) ^ 2 ∂μ
lemma stateRiskCost_def (μ : Measure Ω) (ℱbar : ℕ → MeasurableSpace Ω)
    (Qs : Matrix n n ℝ) (x : ℕ → Ω → n → ℝ) (N : ℕ) :
    stateRiskCost μ ℱbar Qs x N = ∫ ω, ∑ t ∈ Finset.Icc 1 N,
      (quadForm Qs (x t ω) - μ[fun ω' ↦ quadForm Qs (x t ω') | ℱbar (t - 1)] ω) ^ 2 ∂μ := rfl

/-- Output predictive variance constraint functional
`J_o(u) = E[∑_{t=1}^N (y_tᵀ Q_o y_t - E[y_tᵀ Q_o y_t | ℱ̄_{t-1}])^2]`. -/
@[expose] noncomputable def outputRiskCost (μ : Measure Ω) (ℱbar : ℕ → MeasurableSpace Ω)
    (Qo : Matrix q q ℝ) (y : ℕ → Ω → q → ℝ) (N : ℕ) : ℝ :=
  ∫ ω, ∑ t ∈ Finset.Icc 1 N,
    (quadForm Qo (y t ω) - μ[fun ω' ↦ quadForm Qo (y t ω') | ℱbar (t - 1)] ω) ^ 2 ∂μ
lemma outputRiskCost_def (μ : Measure Ω) (ℱbar : ℕ → MeasurableSpace Ω)
    (Qo : Matrix q q ℝ) (y : ℕ → Ω → q → ℝ) (N : ℕ) :
    outputRiskCost μ ℱbar Qo y N = ∫ ω, ∑ t ∈ Finset.Icc 1 N,
      (quadForm Qo (y t ω) - μ[fun ω' ↦ quadForm Qo (y t ω') | ℱbar (t - 1)] ω) ^ 2 ∂μ := rfl

/-- Inflated state penalty matrix `Q_{μ_{s,o}} = Q + 4 μ_s Q_s W Q_s + 4 μ_o Cᵀ Q_o P Q_o C`. -/
@[expose] def inflatedStateWeight (Q Qs : Matrix n n ℝ) (Qo : Matrix q q ℝ) (C : Matrix q n ℝ)
    (W : Matrix n n ℝ) (P : Matrix q q ℝ) (μs μo : ℝ) : Matrix n n ℝ :=
  Q + (4 * μs) • (Qs * W * Qs) + (4 * μo) • (Cᵀ * Qo * P * Qo * C)
lemma inflatedStateWeight_def (Q Qs : Matrix n n ℝ) (Qo : Matrix q q ℝ) (C : Matrix q n ℝ)
    (W : Matrix n n ℝ) (P : Matrix q q ℝ) (μs μo : ℝ) :
    inflatedStateWeight Q Qs Qo C W P μs μo =
      Q + (4 * μs) • (Qs * W * Qs) + (4 * μo) • (Cᵀ * Qo * P * Qo * C) := rfl

/-- Linear risk-compensation vector
`M_{μ_{s,o}} = 4 μ_s Q_s M_w + 4 μ_o (Cᵀ Q_o M + 2 Cᵀ Q_o P Q_o ε̄)`. -/
@[expose] def riskLinearWeight (Qs : Matrix n n ℝ) (Qo : Matrix q q ℝ) (C : Matrix q n ℝ)
    (P : Matrix q q ℝ) (Mw : n → ℝ) (M εbar : q → ℝ) (μs μo : ℝ) : n → ℝ :=
  (4 * μs) • (Qs *ᵥ Mw) +
    (4 * μo) • (Cᵀ *ᵥ (Qo *ᵥ M) + (2 : ℝ) • (Cᵀ *ᵥ (Qo *ᵥ (P *ᵥ (Qo *ᵥ εbar)))))
lemma riskLinearWeight_def (Qs : Matrix n n ℝ) (Qo : Matrix q q ℝ) (C : Matrix q n ℝ)
    (P : Matrix q q ℝ) (Mw : n → ℝ) (M εbar : q → ℝ) (μs μo : ℝ) :
    riskLinearWeight Qs Qo C P Mw M εbar μs μo =
      (4 * μs) • (Qs *ᵥ Mw) +
        (4 * μo) • (Cᵀ *ᵥ (Qo *ᵥ M) + (2 : ℝ) • (Cᵀ *ᵥ (Qo *ᵥ (P *ᵥ (Qo *ᵥ εbar))))) := rfl

/-- The inflation excess `Q_{μ_{s,o}} - Q` is positive semidefinite for symmetric `Q_s, Q_o`,
positive semidefinite `W, P`, and nonnegative multipliers `μ_s, μ_o`. -/
theorem posSemidef_inflatedStateWeight_sub (Q : Matrix n n ℝ)
    {Qs : Matrix n n ℝ} {Qo : Matrix q q ℝ} (C : Matrix q n ℝ)
    {W : Matrix n n ℝ} {P : Matrix q q ℝ} {μs μo : ℝ}
    (hQs : Qs.IsSymm) (hQo : Qo.IsSymm) (hW : W.PosSemidef) (hP : P.PosSemidef)
    (hμs : 0 ≤ μs) (hμo : 0 ≤ μo) :
    (inflatedStateWeight Q Qs Qo C W P μs μo - Q).PosSemidef := by
  have heq : inflatedStateWeight Q Qs Qo C W P μs μo - Q =
      (4 * μs) • (Qs * W * Qs) + (4 * μo) • (Cᵀ * Qo * P * Qo * C) := by
    rw [inflatedStateWeight_def]; abel
  rw [heq]
  have h1 : (Qs * W * Qs).PosSemidef := by
    have hc : Qs * W * Qs = Qsᴴ * W * Qs := by
      simp [Matrix.conjTranspose_eq_transpose_of_trivial, hQs.eq]
    rw [hc]; exact hW.conjTranspose_mul_mul_same Qs
  have h2 : (Cᵀ * Qo * P * Qo * C).PosSemidef := by
    have hc : Cᵀ * Qo * P * Qo * C = (Qo * C)ᴴ * P * (Qo * C) := by
      simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hQo.eq,
        Matrix.mul_assoc]
    rw [hc]; exact hP.conjTranspose_mul_mul_same (Qo * C)
  exact (h1.smul (by positivity)).add (h2.smul (by positivity))

/-- The inflated state weight `Q_{μ_{s,o}}` is positive semidefinite for positive semidefinite
`Q, W, P`, symmetric `Q_s, Q_o`, and nonnegative multipliers `μ_s, μ_o`. -/
theorem posSemidef_inflatedStateWeight {Q Qs : Matrix n n ℝ} {Qo : Matrix q q ℝ}
    (C : Matrix q n ℝ) {W : Matrix n n ℝ} {P : Matrix q q ℝ} {μs μo : ℝ}
    (hQ : Q.PosSemidef) (hQs : Qs.IsSymm) (hQo : Qo.IsSymm)
    (hW : W.PosSemidef) (hP : P.PosSemidef) (hμs : 0 ≤ μs) (hμo : 0 ≤ μo) :
    (inflatedStateWeight Q Qs Qo C W P μs μo).PosSemidef := by
  have heq : inflatedStateWeight Q Qs Qo C W P μs μo =
      Q + (inflatedStateWeight Q Qs Qo C W P μs μo - Q) := by abel
  rw [heq]
  exact hQ.add (posSemidef_inflatedStateWeight_sub Q C hQs hQo hW hP hμs hμo)

end ProblemFunctionalsAndWeights

end Papers.arxiv_2204_08548
