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

public import PaperLib.Optimization.Control.Riccati.Convergence
public import Papers.arxiv_2204_08548.PolicyOptimality

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Topology.Instances.Matrix

/-!
# Infinite-Horizon Stability of the Risk-Averse LQR Controller

This module formalizes Assumption 2 (Section 3.2, `main.tex:392–394`) and Proposition 2
(Section 3.2, Stability, `main.tex:397–415`) of `arXiv:2204.08548v1`:

1. Under stabilizability of `(A, B)`, detectability of `(A, Q^{1/2})`, `Q ≥ 0`, `R > 0`, and
   nonnegative risk multipliers `μ_s, μ_o ≥ 0`, Loewner monotonicity `Q ≤ Q_{μ_{s,o}}` transfers
   detectability to `(A, Q_{μ_{s,o}}^{1/2})` and yields a unique stabilizing solution `V` to the
   discrete-time algebraic Riccati equation (DARE) for the inflated weight `Q_{μ_{s,o}}`
   (`existsUnique_stabilizing_dare_of_risk_weights`).
2. As the horizon `N → ∞`, `V_t` converges exponentially in Frobenius norm to `V`, the closed-loop
   matrix `A + B K` is Schur-stable, the feedback gain `K_t` converges to
   `K = -(Bᵀ V B + R)⁻¹ Bᵀ V A`, the auxiliary recursions `S_t, T_t` converge to
   `S = (I - (A + B K)ᵀ)⁻¹` and `T = (I - (A + B K)ᵀ)⁻¹ (A + B K)ᵀ V`, the affine biases
   `h_t, l_t` converge to `h, l`, and `optimalRiskControl` converges pointwise to the stationary
   affine policy `u*(x̂) = K x̂ + h + l` (`risk_averse_lqr_stability`).
3. Concrete `Fin 2 × Fin 1` witnesses (`prop2_ST_transpose_remark`,
   `exists_nondegenerate_stability_witness`) confirm joint non-vacuity and record the transpose
   in `S, T` inherited from Theorem 2's backward recursions.

## Main declarations

- `Papers.arxiv_2204_08548.stationaryFeedbackK`, `Papers.arxiv_2204_08548.stationaryLinearS`,
  `Papers.arxiv_2204_08548.stationaryTrackingT`, `Papers.arxiv_2204_08548.stationaryMeanBiasH`,
  `Papers.arxiv_2204_08548.stationarySkewBiasL`, `Papers.arxiv_2204_08548.stationaryRiskPolicy`.
- `Papers.arxiv_2204_08548.existsUnique_stabilizing_dare_of_risk_weights`: existence and
  uniqueness of the stabilizing DARE solution for `Q_{μ_{s,o}}` under Assumption 2 + detectability.
- `Papers.arxiv_2204_08548.risk_averse_lqr_stability`: Proposition 2 (Stability)
  establishing Schur stability of `A + B K`, exponential Frobenius-norm convergence of `V_t → V`,
  and convergence `K_t → K`, `S_t → S`, `T_t → T`, `h_t → h`, `l_t → l`, and `u*_t → K x̂ + h + l`.
- `Papers.arxiv_2204_08548.prop2_ST_transpose_remark`: `Fin 2 × Fin 1` witness for the
  transpose in the steady-state formulas for `S` and `T`.
- `Papers.arxiv_2204_08548.exists_nondegenerate_stability_witness`: joint intended-domain witness
  on a controllable/observable `Fin 2 × Fin 1` system with positive risk multipliers.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix MatrixOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2204_08548

section StationaryDefinitions

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Steady-state optimal feedback gain `K = -(Bᵀ V B + R)⁻¹ Bᵀ V A`. -/
@[expose]
noncomputable def stationaryFeedbackK [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (V : Matrix n n ℝ) : Matrix m n ℝ :=
  -(Matrix.lqrGain A B R V)

/-- Definitional formula for `stationaryFeedbackK`. -/
lemma stationaryFeedbackK_def [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (V : Matrix n n ℝ) :
    stationaryFeedbackK A B R V = -(Matrix.lqrGain A B R V) := rfl

/-- Steady-state linear risk matrix `S = (I - (A + B K)ᵀ)⁻¹`, the limit of
`S_{t-1} = (A + B K_{t-1})ᵀ S_t + I` as `N → ∞`. -/
@[expose] noncomputable def stationaryLinearS [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K : Matrix m n ℝ) : Matrix n n ℝ :=
  (1 - (A + B * K)ᵀ)⁻¹

/-- Definitional formula for `stationaryLinearS`. -/
lemma stationaryLinearS_def [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K : Matrix m n ℝ) :
    stationaryLinearS A B K = (1 - (A + B * K)ᵀ)⁻¹ := rfl

/-- Steady-state drift-tracking matrix `T = (I - (A + B K)ᵀ)⁻¹ (A + B K)ᵀ V`, the limit of
`T_{t-1} = (A + B K_{t-1})ᵀ (V_t + T_t)` as `N → ∞`. -/
@[expose]
noncomputable def stationaryTrackingT [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (V : Matrix n n ℝ) (K : Matrix m n ℝ) : Matrix n n ℝ :=
  (1 - (A + B * K)ᵀ)⁻¹ * ((A + B * K)ᵀ * V)

/-- Definitional formula for `stationaryTrackingT`. -/
lemma stationaryTrackingT_def [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (V : Matrix n n ℝ) (K : Matrix m n ℝ) :
    stationaryTrackingT A B V K = (1 - (A + B * K)ᵀ)⁻¹ * ((A + B * K)ᵀ * V) := rfl

/-- Steady-state affine mean-drift compensation `h = -(Bᵀ V B + R)⁻¹ Bᵀ (V + T) w̄`. -/
@[expose]
noncomputable def stationaryMeanBiasH [DecidableEq m] (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (V T : Matrix n n ℝ) (wbar : n → ℝ) : m → ℝ :=
  -((Matrix.lqrControlHessian B R V)⁻¹ *ᵥ (Bᵀ *ᵥ ((V + T) *ᵥ wbar)))

/-- Definitional formula for `stationaryMeanBiasH`. -/
lemma stationaryMeanBiasH_def [DecidableEq m] (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (V T : Matrix n n ℝ) (wbar : n → ℝ) :
    stationaryMeanBiasH B R V T wbar =
      -((Matrix.lqrControlHessian B R V)⁻¹ *ᵥ (Bᵀ *ᵥ ((V + T) *ᵥ wbar))) := rfl

/-- Steady-state affine skewness compensation `l = -(1/2) (Bᵀ V B + R)⁻¹ Bᵀ S M_μ`. -/
@[expose]
noncomputable def stationarySkewBiasL [DecidableEq m] (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (V S : Matrix n n ℝ) (Mμ : n → ℝ) : m → ℝ :=
  -((1 / 2 : ℝ) • ((Matrix.lqrControlHessian B R V)⁻¹ *ᵥ (Bᵀ *ᵥ (S *ᵥ Mμ))))

/-- Definitional formula for `stationarySkewBiasL`. -/
lemma stationarySkewBiasL_def [DecidableEq m] (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (V S : Matrix n n ℝ) (Mμ : n → ℝ) :
    stationarySkewBiasL B R V S Mμ =
      -((1 / 2 : ℝ) • ((Matrix.lqrControlHessian B R V)⁻¹ *ᵥ (Bᵀ *ᵥ (S *ᵥ Mμ)))) := rfl

/-- Stationary infinite-horizon risk-averse affine feedback policy `u*(x̂) = K x̂ + h + l`. -/
@[expose] def stationaryRiskPolicy (K : Matrix m n ℝ) (h l : m → ℝ) (xhat : n → ℝ) : m → ℝ :=
  K *ᵥ xhat + h + l

omit [Fintype m] in
/-- Definitional formula for `stationaryRiskPolicy`. -/
lemma stationaryRiskPolicy_def
    (K : Matrix m n ℝ) (h l : m → ℝ) (xhat : n → ℝ) :
    stationaryRiskPolicy K h l xhat = K *ᵥ xhat + h + l := rfl

/-- Joint stationary closed-loop pair `(x^d_t, u*_t)` driven by the noise-only MMSE state
estimate `x̂^r_{t|t}` and stationary feedback policy `u*(x̂) = K x̂ + h + l`. -/
@[expose] noncomputable def stationaryClosedLoopPair {Ω q : Type*} [MeasurableSpace Ω] [Fintype q]
    (μ : Measure Ω) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) (ε : ℕ → Ω → q → ℝ)
    (K : Matrix m n ℝ) (h l : m → ℝ) : ℕ → Ω → (n → ℝ) × (m → ℝ)
  | 0 => fun ω ↦
      let xd0 : n → ℝ := 0
      let xrhat0 := stateEstimate μ (noiseObsFiltration (noiseOutputProcess C A x₀ w ε))
        (noiseStateProcess A x₀ w) 0 ω
      (xd0, stationaryRiskPolicy K h l (xrhat0 + xd0))
  | t + 1 => fun ω ↦
      let prev := stationaryClosedLoopPair μ A B C x₀ w ε K h l t ω
      let xdt1 := A *ᵥ prev.1 + B *ᵥ prev.2
      let xrhat := stateEstimate μ (noiseObsFiltration (noiseOutputProcess C A x₀ w ε))
        (noiseStateProcess A x₀ w) (t + 1) ω
      (xdt1, stationaryRiskPolicy K h l (xrhat + xdt1))

/-- Stationary closed-loop risk-averse control trajectory
`u*_t(ω) = (stationaryClosedLoopPair ... t ω).2`. -/
@[expose]
noncomputable def stationaryClosedLoopControl {Ω q : Type*} [MeasurableSpace Ω] [Fintype q]
    (μ : Measure Ω) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) (ε : ℕ → Ω → q → ℝ)
    (K : Matrix m n ℝ) (h l : m → ℝ) (t : ℕ) (ω : Ω) : m → ℝ :=
  (stationaryClosedLoopPair μ A B C x₀ w ε K h l t ω).2

end StationaryDefinitions

section StabilityProofs

private lemma tendsto_nat_sub_const (t : ℕ) : Tendsto (fun N : ℕ ↦ N - t) atTop atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + t, fun _ hN ↦ by omega⟩

private lemma closedLoop_eq_sub_lqrGain {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (V : Matrix n n ℝ) :
    A + B * stationaryFeedbackK A B R V = A - B * Matrix.lqrGain A B R V := by
  rw [stationaryFeedbackK_def, Matrix.mul_neg, sub_eq_add_neg]

private lemma tendsto_lqrControlHessian_inv_of_tendsto {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] (B : Matrix n m ℝ) {R : Matrix m m ℝ} {V : Matrix n n ℝ}
    {Vk : ℕ → Matrix n n ℝ} (hR : R.PosDef) (hV : V.PosSemidef)
    (hVk : Tendsto Vk atTop (𝓝 V)) :
    Tendsto (fun k ↦ (Matrix.lqrControlHessian B R (Vk k))⁻¹) atTop
      (𝓝 (Matrix.lqrControlHessian B R V)⁻¹) := by
  have hBV : Tendsto (fun k ↦ Bᵀ * Vk k) atTop (𝓝 (Bᵀ * V)) :=
    (((continuous_const (y := Bᵀ)).matrix_mul continuous_id).tendsto V).comp hVk
  have hBVB : Tendsto (fun k ↦ Bᵀ * Vk k * B) atTop (𝓝 (Bᵀ * V * B)) :=
    ((continuous_id.matrix_mul (continuous_const (y := B))).tendsto (Bᵀ * V)).comp hBV
  have hS_lim : Tendsto (fun k ↦ Matrix.lqrControlHessian B R (Vk k)) atTop
      (𝓝 (Matrix.lqrControlHessian B R V)) := by
    simpa only [Matrix.lqrControlHessian_def] using tendsto_const_nhds.add hBVB
  have hunit : IsUnit (Matrix.lqrControlHessian B R V) :=
    Matrix.isUnit_lqrControlHessian B hR hV
  have hdet_ne : (Matrix.lqrControlHessian B R V).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
  exact (continuousAt_id.matrix_inv hdet_ne).tendsto.comp hS_lim

/-- **Stabilizing DARE existence and uniqueness for the inflated risk weight `Q_{μ_{s,o}}`**:
under Assumption 2 (`(A, B)` stabilizable, `Q ≥ 0`, `R > 0`), detectability of `(A, Q^{1/2})`,
positive semidefiniteness of `Q_s, Q_o, W, P`, and `μ_s, μ_o ≥ 0`, Loewner monotonicity
`Q ≤ Q_{μ_{s,o}}` transfers detectability to `(A, Q_{μ_{s,o}}^{1/2})` and yields a unique
stabilizing DARE solution `V` for `Q_{μ_{s,o}}`. -/
theorem existsUnique_stabilizing_dare_of_risk_weights {n m q : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype q]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix q n ℝ}
    {Q Qs W : Matrix n n ℝ} {R : Matrix m m ℝ} {Qo P : Matrix q q ℝ} {μs μo : ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hQs : Qs.PosSemidef) (hQo : Qo.PosSemidef) (hW : W.PosSemidef) (hP : P.PosSemidef)
    (hμs : 0 ≤ μs) (hμo : 0 ≤ μo)
    (hstab : Matrix.IsStabilizable A B) (hdet : Matrix.IsDetectable A (CFC.sqrt Q)) :
    let Qμ := inflatedStateWeight Q Qs Qo C W P μs μo
    Qμ.PosSemidef ∧
      Matrix.IsDetectable A (CFC.sqrt Qμ) ∧
      ∃! V : Matrix n n ℝ, Matrix.IsStabilizingDARE A B Qμ R V := by
  intro Qμ
  have hQs_symm : Qs.IsSymm := by simpa [Matrix.IsSymm, Matrix.IsHermitian] using hQs.1
  have hQo_symm : Qo.IsSymm := by simpa [Matrix.IsSymm, Matrix.IsHermitian] using hQo.1
  have hQμ : Qμ.PosSemidef :=
    posSemidef_inflatedStateWeight C hQ hQs_symm hQo_symm hW hP hμs hμo
  have hsub : (Qμ - Q).PosSemidef :=
    posSemidef_inflatedStateWeight_sub Q C hQs_symm hQo_symm hW hP hμs hμo
  have hdet_Qμ : Matrix.IsDetectable A (CFC.sqrt Qμ) :=
    Matrix.isDetectable_sqrt_of_posSemidef_sub hQ hQμ hsub hdet
  exact ⟨hQμ, hdet_Qμ, Matrix.existsUnique_isStabilizingDARE_of_posSemidef hQμ hR hstab hdet_Qμ⟩

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ r ∈ s, Tendsto (f r) atTop (𝓝 (a r))) :
    Tendsto (fun k ↦ ∑ r ∈ s, f r k) atTop (𝓝 (∑ r ∈ s, a r)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert r s hr ih =>
    simp only [Finset.sum_insert hr]
    exact (hf r (Finset.mem_insert_self r s)).add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma tendsto_matrix_mul {l m n : Type*} [Fintype m]
    {Xk : ℕ → Matrix l m ℝ} {Yk : ℕ → Matrix m n ℝ} {X : Matrix l m ℝ} {Y : Matrix m n ℝ}
    (hX : Tendsto Xk atTop (𝓝 X)) (hY : Tendsto Yk atTop (𝓝 Y)) :
    Tendsto (fun k ↦ Xk k * Yk k) atTop (𝓝 (X * Y)) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  simp only [Matrix.mul_apply]
  exact tendsto_finset_sum_real Finset.univ fun r _ ↦
    ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hX) i)) r).mul
      ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hY) r)) j)

private lemma tendsto_matrix_transpose {m n : Type*}
    {Xk : ℕ → Matrix m n ℝ} {X : Matrix m n ℝ}
    (hX : Tendsto Xk atTop (𝓝 X)) :
    Tendsto (fun k ↦ (Xk k)ᵀ) atTop (𝓝 Xᵀ) :=
  tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
    (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hX) j)) i

private lemma tendsto_mulVec {m n : Type*} [Fintype n]
    {Mk : ℕ → Matrix m n ℝ} {vk : ℕ → n → ℝ} {M : Matrix m n ℝ} {v : n → ℝ}
    (hM : Tendsto Mk atTop (𝓝 M)) (hv : Tendsto vk atTop (𝓝 v)) :
    Tendsto (fun k ↦ Mk k *ᵥ vk k) atTop (𝓝 (M *ᵥ v)) := by
  refine tendsto_pi_nhds.mpr fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  exact tendsto_finset_sum_real Finset.univ fun r _ ↦
    ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hM) i)) r).mul
      ((tendsto_pi_nhds.mp hv) r)

private lemma tendsto_riskLinearSStep_of_tendsto_gain {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) {K : Matrix m n ℝ}
    {Kk : ℕ → Matrix m n ℝ} {Sk : ℕ → Matrix n n ℝ}
    (hAcl : (A + B * K).IsSchurStable) (hKk : Tendsto Kk atTop (𝓝 K))
    (hrec : ∀ k : ℕ, Sk (k + 1) = (A + B * Kk k)ᵀ * Sk k + 1) :
    Tendsto Sk atTop (𝓝 ((1 - (A + B * K)ᵀ)⁻¹)) := by
  have hFk_lim : Tendsto (fun k ↦ (A + B * Kk k)ᵀ) atTop (𝓝 (A + B * K)ᵀ) :=
    tendsto_matrix_transpose (tendsto_const_nhds.add (tendsto_matrix_mul tendsto_const_nhds hKk))
  have hlim := Matrix.IsSchurStable.tendsto_leftLinearRecursion
    (Fk := fun k ↦ (A + B * Kk k)ᵀ) (Gk := fun _ ↦ (1 : Matrix n n ℝ))
    (G := (1 : Matrix n n ℝ))
    (Matrix.IsSchurStable.transpose hAcl) hFk_lim
    (tendsto_const_nhds (x := (1 : Matrix n n ℝ))) hrec
  rwa [Matrix.mul_one] at hlim

private lemma tendsto_riskTrackingTStep_of_tendsto_gain {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) {V : Matrix n n ℝ} {K : Matrix m n ℝ}
    {Vk : ℕ → Matrix n n ℝ} {Kk : ℕ → Matrix m n ℝ} {Tk : ℕ → Matrix n n ℝ}
    (hAcl : (A + B * K).IsSchurStable) (hVk : Tendsto Vk atTop (𝓝 V))
    (hKk : Tendsto Kk atTop (𝓝 K))
    (hrec : ∀ k : ℕ, Tk (k + 1) = (A + B * Kk k)ᵀ * Tk k + (A + B * Kk k)ᵀ * Vk k) :
    Tendsto Tk atTop (𝓝 ((1 - (A + B * K)ᵀ)⁻¹ * ((A + B * K)ᵀ * V))) := by
  have hFk_lim : Tendsto (fun k ↦ (A + B * Kk k)ᵀ) atTop (𝓝 (A + B * K)ᵀ) :=
    tendsto_matrix_transpose (tendsto_const_nhds.add (tendsto_matrix_mul tendsto_const_nhds hKk))
  have hGk_lim : Tendsto (fun k ↦ (A + B * Kk k)ᵀ * Vk k) atTop (𝓝 ((A + B * K)ᵀ * V)) :=
    tendsto_matrix_mul hFk_lim hVk
  exact Matrix.IsSchurStable.tendsto_leftLinearRecursion
    (Fk := fun k ↦ (A + B * Kk k)ᵀ) (Gk := fun k ↦ (A + B * Kk k)ᵀ * Vk k)
    (G := (A + B * K)ᵀ * V) (Matrix.IsSchurStable.transpose hAcl) hFk_lim hGk_lim hrec

/-- **Proposition 2 (Stability, `main.tex:397–411`)**:
under Assumption 2 (`(A, B)` stabilizable, `Q ≥ 0`, `R > 0`), detectability of `(A, Q^{1/2})`,
and nonnegative risk multipliers `μ_s, μ_o ≥ 0`, let `V` be the unique stabilizing DARE solution
for `Q_{μ_{s,o}}`. As the horizon `N → ∞`:
1. The closed-loop matrix `A + B K` is Schur-stable.
2. `V_t` converges exponentially in Frobenius norm to `V`, and `V_t → V` for every fixed `t`.
3. `K_t → K`, `S_t → S = (I - (A + B K)ᵀ)⁻¹`, `T_t → T = (I - (A + B K)ᵀ)⁻¹ (A + B K)ᵀ V`,
   `h_t → h`, and `l_t → l` for every fixed `t`.
4. For every `t` and state estimate `xhat`, the feedback policy map
   `K_t xhat + h_t + l_t → stationaryRiskPolicy K h l xhat = K xhat + h + l`, and for every `t`
   and `ω`, the closed-loop trajectory `optimalRiskControl ... N t ω` converges to
   `stationaryClosedLoopControl μ A B C x₀ w ε K h l t ω`. -/
theorem risk_averse_lqr_stability {Ω n m q : Type*} [m₀ : MeasurableSpace Ω]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype q]
    (μ : Measure Ω)
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix q n ℝ}
    {Q Qs W : Matrix n n ℝ} {R : Matrix m m ℝ} {Qo P : Matrix q q ℝ} {μs μo : ℝ}
    (wbar Mμ : n → ℝ) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) (ε : ℕ → Ω → q → ℝ)
    {V : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hQs : Qs.PosSemidef) (hQo : Qo.PosSemidef) (hW : W.PosSemidef) (hP : P.PosSemidef)
    (hμs : 0 ≤ μs) (hμo : 0 ≤ μo)
    (hstab : Matrix.IsStabilizable A B) (hdet : Matrix.IsDetectable A (CFC.sqrt Q))
    (hV : Matrix.IsStabilizingDARE A B (inflatedStateWeight Q Qs Qo C W P μs μo) R V) :
    let Qμ := inflatedStateWeight Q Qs Qo C W P μs μo
    let K := stationaryFeedbackK A B R V
    let S := stationaryLinearS A B K
    let T := stationaryTrackingT A B V K
    let h := stationaryMeanBiasH B R V T wbar
    let l := stationarySkewBiasL B R V S Mμ
    (A + B * K).IsSchurStable ∧
      (∃ C₀ > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ N t : ℕ, t ≤ N → ‖riskRiccatiV A B Qμ R N t - V‖ ≤ C₀ * γ ^ (N - t)) ∧
      (∀ t : ℕ, Tendsto (fun N ↦ riskRiccatiV A B Qμ R N t) atTop (𝓝 V)) ∧
      (∀ t : ℕ, Tendsto (fun N ↦ riskFeedbackK A B Qμ R N t) atTop (𝓝 K)) ∧
      (∀ t : ℕ, Tendsto (fun N ↦ riskLinearS A B Qμ R N t) atTop (𝓝 S)) ∧
      (∀ t : ℕ, Tendsto (fun N ↦ riskTrackingT A B Qμ R N t) atTop (𝓝 T)) ∧
      (∀ t : ℕ, Tendsto (fun N ↦ riskMeanBiasH A B Qμ R wbar N t) atTop (𝓝 h)) ∧
      (∀ t : ℕ, Tendsto (fun N ↦ riskSkewBiasL A B Qμ R Mμ N t) atTop (𝓝 l)) ∧
      (∀ (t : ℕ) (xhat : n → ℝ),
        Tendsto (fun N ↦ riskFeedbackK A B Qμ R N t *ᵥ xhat +
          riskMeanBiasH A B Qμ R wbar N t + riskSkewBiasL A B Qμ R Mμ N t) atTop
          (𝓝 (stationaryRiskPolicy K h l xhat))) ∧
      (∀ (t : ℕ) (ω : Ω),
        Tendsto (fun N ↦ optimalRiskControl μ A B C Qμ R wbar Mμ x₀ w ε N t ω) atTop
          (𝓝 (stationaryClosedLoopControl μ A B C x₀ w ε K h l t ω))) := by
  intro Qμ K S T h l
  have hQs_symm : Qs.IsSymm := by simpa [Matrix.IsSymm, Matrix.IsHermitian] using hQs.1
  have hQo_symm : Qo.IsSymm := by simpa [Matrix.IsSymm, Matrix.IsHermitian] using hQo.1
  have hQμ : Qμ.PosSemidef :=
    posSemidef_inflatedStateWeight C hQ hQs_symm hQo_symm hW hP hμs hμo
  have hsub : (Qμ - Q).PosSemidef :=
    posSemidef_inflatedStateWeight_sub Q C hQs_symm hQo_symm hW hP hμs hμo
  have hdet_Qμ : Matrix.IsDetectable A (CFC.sqrt Qμ) :=
    Matrix.isDetectable_sqrt_of_posSemidef_sub hQ hQμ hsub hdet
  have hV_psd : V.PosSemidef := (Matrix.isStabilizingDARE_iff.mp hV).1
  have hAcl_stab : (A + B * K).IsSchurStable := by
    rw [closedLoop_eq_sub_lqrGain]
    exact (Matrix.isStabilizingDARE_iff.mp hV).2.2
  -- Exponential Frobenius-norm bound on `riccatiIter A B Qμ R Qμ k - V`
  obtain ⟨C₀, hC₀, γ, hγ, hbound⟩ :=
    Matrix.exists_frobenius_riccatiIter_bound hQμ hR hQμ hstab hdet_Qμ hV
  have hV_exp : ∃ C₀ > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ N t : ℕ, t ≤ N → ‖riskRiccatiV A B Qμ R N t - V‖ ≤ C₀ * γ ^ (N - t) :=
    ⟨C₀, hC₀, γ, hγ, fun N t _ ↦ hbound (N - t)⟩
  -- `riccatiIter A B Qμ R Qμ k → V` and gain convergence along `k`
  have hiter_lim : Tendsto (Matrix.riccatiIter A B Qμ R Qμ) atTop (𝓝 V) :=
    Matrix.tendsto_riccatiIter hQμ hR hQμ hstab hdet_Qμ hV
  have hgain_iter_lim : Tendsto (fun k ↦ Matrix.lqrGain A B R (Matrix.riccatiIter A B Qμ R Qμ k))
      atTop (𝓝 (Matrix.lqrGain A B R V)) :=
    Matrix.tendsto_lqrGain_riccatiIter hQμ hR hQμ hstab hdet_Qμ hV
  have hgain_step_lim : Tendsto
      (fun k ↦ -(Matrix.lqrGain A B R (Matrix.riccatiIter A B Qμ R Qμ k))) atTop (𝓝 K) := by
    have h1 := hgain_iter_lim.neg
    have hK_eq : -(Matrix.lqrGain A B R V) = K := by dsimp only [K]; rw [stationaryFeedbackK_def]
    rwa [hK_eq] at h1
  have hV_lim : ∀ t : ℕ, Tendsto (fun N ↦ riskRiccatiV A B Qμ R N t) atTop (𝓝 V) := fun t ↦
    hiter_lim.comp (tendsto_nat_sub_const t)
  have hK_lim : ∀ t : ℕ, Tendsto (fun N ↦ riskFeedbackK A B Qμ R N t) atTop (𝓝 K) := fun t ↦ by
    have h1 : Tendsto (fun N ↦ -(Matrix.lqrGain A B R (riskRiccatiV A B Qμ R N (t + 1)))) atTop
        (𝓝 (-(Matrix.lqrGain A B R V))) :=
      (hgain_iter_lim.comp (tendsto_nat_sub_const (t + 1))).neg
    have hK_eq : -(Matrix.lqrGain A B R V) = K := by
      dsimp only [K]; rw [stationaryFeedbackK_def]
    rw [hK_eq] at h1
    simpa only [riskFeedbackK_def] using h1
  have hSstep_lim : Tendsto (riskLinearSStep A B Qμ R) atTop (𝓝 S) :=
    tendsto_riskLinearSStep_of_tendsto_gain A B hAcl_stab hgain_step_lim
      (fun k ↦ riskLinearSStep_succ A B Qμ R k)
  have hTstep_lim : Tendsto (riskTrackingTStep A B Qμ R) atTop (𝓝 T) :=
    tendsto_riskTrackingTStep_of_tendsto_gain A B hAcl_stab hiter_lim hgain_step_lim
      (fun k ↦ by rw [riskTrackingTStep_succ, Matrix.mul_add, add_comm])
  have hS_lim : ∀ t : ℕ, Tendsto (fun N ↦ riskLinearS A B Qμ R N t) atTop (𝓝 S) := fun t ↦
    hSstep_lim.comp (tendsto_nat_sub_const t)
  have hT_lim : ∀ t : ℕ, Tendsto (fun N ↦ riskTrackingT A B Qμ R N t) atTop (𝓝 T) := fun t ↦
    hTstep_lim.comp (tendsto_nat_sub_const t)
  -- Convergence of affine biases `h_t` and `l_t`
  have hh_lim : ∀ t : ℕ, Tendsto (fun N ↦ riskMeanBiasH A B Qμ R wbar N t) atTop (𝓝 h) := fun t ↦ by
    have hHinv : Tendsto
        (fun N ↦ (Matrix.lqrControlHessian B R (riskRiccatiV A B Qμ R N (t + 1)))⁻¹)
        atTop (𝓝 (Matrix.lqrControlHessian B R V)⁻¹) :=
      tendsto_lqrControlHessian_inv_of_tendsto B hR hV_psd (hV_lim (t + 1))
    have hVT : Tendsto (fun N ↦ riskRiccatiV A B Qμ R N (t + 1) + riskTrackingT A B Qμ R N (t + 1))
        atTop (𝓝 (V + T)) :=
      (hV_lim (t + 1)).add (hT_lim (t + 1))
    have hv1 : Tendsto (fun N ↦ (riskRiccatiV A B Qμ R N (t + 1) +
        riskTrackingT A B Qμ R N (t + 1)) *ᵥ wbar) atTop (𝓝 ((V + T) *ᵥ wbar)) :=
      tendsto_mulVec hVT tendsto_const_nhds
    have hv2 : Tendsto (fun N ↦ Bᵀ *ᵥ ((riskRiccatiV A B Qμ R N (t + 1) +
        riskTrackingT A B Qμ R N (t + 1)) *ᵥ wbar)) atTop (𝓝 (Bᵀ *ᵥ ((V + T) *ᵥ wbar))) :=
      tendsto_mulVec tendsto_const_nhds hv1
    have hprod : Tendsto (fun N ↦
        -((Matrix.lqrControlHessian B R (riskRiccatiV A B Qμ R N (t + 1)))⁻¹ *ᵥ
          (Bᵀ *ᵥ ((riskRiccatiV A B Qμ R N (t + 1) +
            riskTrackingT A B Qμ R N (t + 1)) *ᵥ wbar)))) atTop
        (𝓝 (-((Matrix.lqrControlHessian B R V)⁻¹ *ᵥ (Bᵀ *ᵥ ((V + T) *ᵥ wbar))))) :=
      (tendsto_mulVec hHinv hv2).neg
    have hh_eq : -((Matrix.lqrControlHessian B R V)⁻¹ *ᵥ (Bᵀ *ᵥ ((V + T) *ᵥ wbar))) = h := by
      dsimp only [h]; rw [stationaryMeanBiasH_def]
    rw [hh_eq] at hprod
    simpa only [riskMeanBiasH_def] using hprod
  have hl_lim : ∀ t : ℕ, Tendsto (fun N ↦ riskSkewBiasL A B Qμ R Mμ N t) atTop (𝓝 l) := fun t ↦ by
    have hHinv : Tendsto
        (fun N ↦ (Matrix.lqrControlHessian B R (riskRiccatiV A B Qμ R N (t + 1)))⁻¹)
        atTop (𝓝 (Matrix.lqrControlHessian B R V)⁻¹) :=
      tendsto_lqrControlHessian_inv_of_tendsto B hR hV_psd (hV_lim (t + 1))
    have hv1 : Tendsto (fun N ↦ riskLinearS A B Qμ R N (t + 1) *ᵥ Mμ) atTop (𝓝 (S *ᵥ Mμ)) :=
      tendsto_mulVec (hS_lim (t + 1)) tendsto_const_nhds
    have hv2 : Tendsto (fun N ↦ Bᵀ *ᵥ (riskLinearS A B Qμ R N (t + 1) *ᵥ Mμ)) atTop
        (𝓝 (Bᵀ *ᵥ (S *ᵥ Mμ))) :=
      tendsto_mulVec tendsto_const_nhds hv1
    have hprod : Tendsto (fun N ↦
        -((1 / 2 : ℝ) • ((Matrix.lqrControlHessian B R (riskRiccatiV A B Qμ R N (t + 1)))⁻¹ *ᵥ
          (Bᵀ *ᵥ (riskLinearS A B Qμ R N (t + 1) *ᵥ Mμ))))) atTop
        (𝓝 (-((1 / 2 : ℝ) • ((Matrix.lqrControlHessian B R V)⁻¹ *ᵥ (Bᵀ *ᵥ (S *ᵥ Mμ)))))) :=
      ((tendsto_mulVec hHinv hv2).const_smul (1 / 2 : ℝ)).neg
    have hl_eq :
        -((1 / 2 : ℝ) • ((Matrix.lqrControlHessian B R V)⁻¹ *ᵥ (Bᵀ *ᵥ (S *ᵥ Mμ)))) = l := by
      dsimp only [l]; rw [stationarySkewBiasL_def]
    rw [hl_eq] at hprod
    simpa only [riskSkewBiasL_def] using hprod
  -- Policy-map convergence for every fixed `t` and state estimate `xhat`
  have hpol_lim : ∀ (t : ℕ) (xhat : n → ℝ),
      Tendsto (fun N ↦ riskFeedbackK A B Qμ R N t *ᵥ xhat +
        riskMeanBiasH A B Qμ R wbar N t + riskSkewBiasL A B Qμ R Mμ N t) atTop
        (𝓝 (stationaryRiskPolicy K h l xhat)) := fun t xhat ↦ by
    have hlin : Tendsto (fun N ↦ riskFeedbackK A B Qμ R N t *ᵥ xhat) atTop (𝓝 (K *ᵥ xhat)) :=
      tendsto_mulVec (hK_lim t) tendsto_const_nhds
    have hsum := (hlin.add (hh_lim t)).add (hl_lim t)
    simpa only [stationaryRiskPolicy_def] using hsum
  -- Joint closed-loop state-control trajectory convergence by induction on `t`
  have hpair_lim : ∀ (t : ℕ) (ω : Ω),
      Tendsto (fun N ↦ optimalRiskStatePair μ A B C Qμ R wbar Mμ x₀ w ε N t ω) atTop
        (𝓝 (stationaryClosedLoopPair μ A B C x₀ w ε K h l t ω)) := by
    intro t ω
    induction t with
    | zero =>
      set xrhat0 := stateEstimate μ (noiseObsFiltration (noiseOutputProcess C A x₀ w ε))
        (noiseStateProcess A x₀ w) 0 ω
      have hu0 : Tendsto (fun N ↦
          riskFeedbackK A B Qμ R N 0 *ᵥ (xrhat0 + 0) +
            riskMeanBiasH A B Qμ R wbar N 0 + riskSkewBiasL A B Qμ R Mμ N 0) atTop
          (𝓝 (stationaryRiskPolicy K h l (xrhat0 + 0))) :=
        hpol_lim 0 (xrhat0 + 0)
      simp only [stationaryClosedLoopPair]
      rw [nhds_prod_eq]
      exact (tendsto_const_nhds (x := (0 : n → ℝ))).prodMk hu0
    | succ t ih =>
      have ih' : Tendsto (fun N ↦ optimalRiskStatePair μ A B C Qμ R wbar Mμ x₀ w ε N t ω) atTop
          (𝓝 (stationaryClosedLoopPair μ A B C x₀ w ε K h l t ω).1 ×ˢ
            𝓝 (stationaryClosedLoopPair μ A B C x₀ w ε K h l t ω).2) := by
        rwa [← nhds_prod_eq]
      have hxd1 : Tendsto (fun N ↦ (optimalRiskStatePair μ A B C Qμ R wbar Mμ x₀ w ε N t ω).1)
          atTop (𝓝 (stationaryClosedLoopPair μ A B C x₀ w ε K h l t ω).1) :=
        tendsto_fst.comp ih'
      have hu1 : Tendsto (fun N ↦ (optimalRiskStatePair μ A B C Qμ R wbar Mμ x₀ w ε N t ω).2)
          atTop (𝓝 (stationaryClosedLoopPair μ A B C x₀ w ε K h l t ω).2) :=
        tendsto_snd.comp ih'
      have hxdt1 : Tendsto (fun N ↦
          A *ᵥ (optimalRiskStatePair μ A B C Qμ R wbar Mμ x₀ w ε N t ω).1 +
            B *ᵥ (optimalRiskStatePair μ A B C Qμ R wbar Mμ x₀ w ε N t ω).2) atTop
          (𝓝 (A *ᵥ (stationaryClosedLoopPair μ A B C x₀ w ε K h l t ω).1 +
            B *ᵥ (stationaryClosedLoopPair μ A B C x₀ w ε K h l t ω).2)) :=
        (tendsto_mulVec tendsto_const_nhds hxd1).add (tendsto_mulVec tendsto_const_nhds hu1)
      set xrhat := stateEstimate μ (noiseObsFiltration (noiseOutputProcess C A x₀ w ε))
        (noiseStateProcess A x₀ w) (t + 1) ω
      have harg : Tendsto (fun N ↦
          xrhat + (A *ᵥ (optimalRiskStatePair μ A B C Qμ R wbar Mμ x₀ w ε N t ω).1 +
            B *ᵥ (optimalRiskStatePair μ A B C Qμ R wbar Mμ x₀ w ε N t ω).2)) atTop
          (𝓝 (xrhat + (A *ᵥ (stationaryClosedLoopPair μ A B C x₀ w ε K h l t ω).1 +
            B *ᵥ (stationaryClosedLoopPair μ A B C x₀ w ε K h l t ω).2))) :=
        tendsto_const_nhds.add hxdt1
      have hut1 : Tendsto (fun N ↦
          riskFeedbackK A B Qμ R N (t + 1) *ᵥ
            (xrhat + (A *ᵥ (optimalRiskStatePair μ A B C Qμ R wbar Mμ x₀ w ε N t ω).1 +
              B *ᵥ (optimalRiskStatePair μ A B C Qμ R wbar Mμ x₀ w ε N t ω).2)) +
            riskMeanBiasH A B Qμ R wbar N (t + 1) + riskSkewBiasL A B Qμ R Mμ N (t + 1)) atTop
          (𝓝 (stationaryRiskPolicy K h l
            (xrhat + (A *ᵥ (stationaryClosedLoopPair μ A B C x₀ w ε K h l t ω).1 +
              B *ᵥ (stationaryClosedLoopPair μ A B C x₀ w ε K h l t ω).2)))) := by
        have hlin := tendsto_mulVec (hK_lim (t + 1)) harg
        have hsum := (hlin.add (hh_lim (t + 1))).add (hl_lim (t + 1))
        simpa only [stationaryRiskPolicy_def] using hsum
      simp only [stationaryClosedLoopPair]
      rw [nhds_prod_eq]
      exact hxdt1.prodMk hut1
  have hu_lim : ∀ (t : ℕ) (ω : Ω),
      Tendsto (fun N ↦ optimalRiskControl μ A B C Qμ R wbar Mμ x₀ w ε N t ω) atTop
        (𝓝 (stationaryClosedLoopControl μ A B C x₀ w ε K h l t ω)) := fun t ω ↦ by
    have hp : Tendsto (fun N ↦ optimalRiskStatePair μ A B C Qμ R wbar Mμ x₀ w ε N t ω) atTop
        (𝓝 (stationaryClosedLoopPair μ A B C x₀ w ε K h l t ω).1 ×ˢ
          𝓝 (stationaryClosedLoopPair μ A B C x₀ w ε K h l t ω).2) := by
      rw [← nhds_prod_eq]
      exact hpair_lim t ω
    exact tendsto_snd.comp hp
  exact ⟨hAcl_stab, hV_exp, hV_lim, hK_lim, hS_lim, hT_lim, hh_lim, hl_lim, hpol_lim, hu_lim⟩

end StabilityProofs

section StabilityWitnesses

/-- **Steady-state transpose remark for Proposition 2 (`main.tex:406–407`)**:
because Theorem 2's backward recursions for `S_t` and `T_t` propagate `(A + B K_{t-1})ᵀ` on the
left, their infinite-horizon limits `S = (I - (A + B K)ᵀ)⁻¹` and
`T = (I - (A + B K)ᵀ)⁻¹ (A + B K)ᵀ V` carry `(A + B K)ᵀ` rather than `A + B K`. On the
controllable `Fin 2 × Fin 1` system `A = [[0, 1], [0, 0]]`, `B = [[0], [1]]`, `Qμ = I_2`,
`R = I_1` (whose unique stabilizing DARE solution is `V = diag(1, 2)` and optimal gain is `K = 0`),
`S = [[1, 0], [1, 1]]` and `T = [[0, 0], [1, 0]]` differ from the untransposed formulas
`(I - (A + B K))⁻¹ = [[1, 1], [0, 1]]` and `V (A + B K) (I - (A + B K))⁻¹ = [[0, 1], [0, 0]]`. -/
theorem prop2_ST_transpose_remark :
    let stA : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 1; 0, 0]
    let stB : Matrix (Fin 2) (Fin 1) ℝ := !![(0 : ℝ); 1]
    let stQμ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let stR : Matrix (Fin 1) (Fin 1) ℝ := 1
    let V : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 0; 0, 2]
    let K := stationaryFeedbackK stA stB stR V
    let S := stationaryLinearS stA stB K
    let T := stationaryTrackingT stA stB V K
    let publishedS := (1 - (stA + stB * K))⁻¹
    let publishedT := V * (stA + stB * K) * (1 - (stA + stB * K))⁻¹
    Matrix.IsStabilizingDARE stA stB stQμ stR V ∧
      S ≠ publishedS ∧ T ≠ publishedT := by
  intro stA stB stQμ stR V K S T publishedS publishedT
  have hH_val : Matrix.lqrControlHessian stB stR V = (3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j
    simp [stB, stR, V, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hHinv : (Matrix.lqrControlHessian stB stR V)⁻¹ =
      (1 / 3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have : Invertible (3 : ℝ) := invertibleOfNonzero (by norm_num)
    rw [hH_val, Matrix.inv_smul _ (3 : ℝ) (by simp), inv_one, invOf_eq_inv]; norm_num
  have hgain : Matrix.lqrGain stA stB stR V = 0 := by
    rw [Matrix.lqrGain_def, hHinv]
    ext i j; fin_cases i; fin_cases j <;>
      simp [stA, stB, V, Matrix.mul_apply, Fin.sum_univ_two]
  have hV_psd : V.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr ?_) fun x ↦ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
    · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      change 0 ≤ x 0 * (1 * x 0 + 0 * x 1) + x 1 * (0 * x 0 + 2 * x 1)
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hstep : Matrix.riccatiStep stA stB stQμ stR V = V := by
    rw [Matrix.riccatiStep_def, hHinv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [stA, stB, stQμ, V, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hAcl_val : stA - stB * Matrix.lqrGain stA stB stR V = stA := by
    rw [hgain, Matrix.mul_zero, sub_zero]
  have hAcl_sq : stA ^ 2 = 0 := by
    rw [sq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [stA, Matrix.mul_apply, Fin.sum_univ_two]
  have hAcl_stab : (stA - stB * Matrix.lqrGain stA stB stR V).IsSchurStable := by
    rw [hAcl_val]
    refine Matrix.isSchurStable_iff.mpr (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_)
    have hzero : ∀ k : ℕ, (stA ^ (k + 2)) i j = 0 := fun k ↦ by
      rw [pow_add, hAcl_sq, mul_zero]; simp
    exact (tendsto_add_atTop_iff_nat 2).mp (tendsto_const_nhds.congr fun k ↦ (hzero k).symm)
  have hV_dare : Matrix.IsStabilizingDARE stA stB stQμ stR V :=
    Matrix.isStabilizingDARE_iff.mpr ⟨hV_psd, hstep, hAcl_stab⟩
  have hK_eq : stA + stB * K = stA := by
    rw [closedLoop_eq_sub_lqrGain, hAcl_val]
  -- Explicit inverses of `1 - stAᵀ` and `1 - stA`
  set M1inv : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 0; 1, 1]
  have hM1_mul : (1 - stAᵀ) * M1inv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [stA, M1inv, Matrix.mul_apply, Fin.sum_univ_two]
  have hS_inv : (1 - (stA + stB * K)ᵀ)⁻¹ = M1inv := by
    rw [hK_eq]; exact Matrix.inv_eq_right_inv hM1_mul
  have hS_val : S = M1inv := by
    simp only [S, stationaryLinearS_def]; exact hS_inv
  set M2inv : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 1; 0, 1]
  have hM2_mul : (1 - stA) * M2inv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [stA, M2inv, Matrix.mul_apply, Fin.sum_univ_two]
  have hpubS_inv : (1 - (stA + stB * K))⁻¹ = M2inv := by
    rw [hK_eq]; exact Matrix.inv_eq_right_inv hM2_mul
  have hpubS_val : publishedS = M2inv := hpubS_inv
  have hS_ne : S ≠ publishedS := by
    intro heq
    have h01 := congrFun (congrFun heq 0) 1
    rw [hS_val, hpubS_val] at h01
    simp [M1inv, M2inv] at h01
  have hT_ne : T ≠ publishedT := by
    intro heq
    have h01 := congrFun (congrFun heq 0) 1
    simp only [T, publishedT] at h01
    rw [stationaryTrackingT_def, hS_inv, hpubS_inv, hK_eq] at h01
    simp [stA, M1inv, M2inv, V, Matrix.mul_apply, Fin.sum_univ_two] at h01
  exact ⟨hV_dare, hS_ne, hT_ne⟩

/-- **Joint intended-domain non-vacuity witness for Proposition 2 (Stability)**:
on a controllable/observable `Fin 2 × Fin 1` system with positive risk multipliers
`μ_s = μ_o = 1`, positive definite `Q, R, Q_s, Q_o, W, P`, and `C = [[1, 0]]`, all hypotheses of
`existsUnique_stabilizing_dare_of_risk_weights` and `risk_averse_lqr_stability` are jointly
satisfied, yielding a unique stabilizing DARE solution `V` for `Q_{μ_{s,o}}` and exponential
convergence of the risk-averse LQR controller. -/
theorem exists_nondegenerate_stability_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (C : Matrix (Fin 1) (Fin 2) ℝ)
      (Q Qs W : Matrix (Fin 2) (Fin 2) ℝ) (R : Matrix (Fin 1) (Fin 1) ℝ)
      (Qo P : Matrix (Fin 1) (Fin 1) ℝ) (μs μo : ℝ),
      A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧ ¬ A.IsSchurStable ∧
      0 < μs ∧ 0 < μo ∧
      Q.PosDef ∧ R.PosDef ∧ Qs.PosDef ∧ Qo.PosDef ∧
      W.PosDef ∧ P.PosDef ∧
      Matrix.IsStabilizable A B ∧ Matrix.IsDetectable A (CFC.sqrt Q) ∧
      ∃! V : Matrix (Fin 2) (Fin 2) ℝ,
        Matrix.IsStabilizingDARE A B (inflatedStateWeight Q Qs Qo C W P μs μo) R V := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 1; 0, 0]
  let B : Matrix (Fin 2) (Fin 1) ℝ := !![(0 : ℝ); 1]
  let C : Matrix (Fin 1) (Fin 2) ℝ := !![(1 : ℝ), 0]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
  let R : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Qs : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Qo : Matrix (Fin 1) (Fin 1) ℝ := 1
  let W : Matrix (Fin 2) (Fin 2) ℝ := 1
  let P : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hA_ne : A ≠ 0 := fun h0 ↦ by
    have := congrFun (congrFun h0 0) 0
    simp [A] at this
  have hB_ne : B ≠ 0 := fun h0 ↦ by
    have := congrFun (congrFun h0 1) 0
    simp [B] at this
  have hC_ne : C ≠ 0 := fun h0 ↦ by
    have := congrFun (congrFun h0 0) 0
    simp [C] at this
  have hA_not_schur : ¬ A.IsSchurStable := by
    intro hschur
    have hAsq : A * A = A := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    have hApow : ∀ k : ℕ, A ^ (k + 1) = A := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ih, hAsq]
    have h0 : Tendsto (fun k : ℕ ↦ (A ^ (k + 1)) 0 0) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mpr
        (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (Matrix.isSchurStable_iff.mp hschur) 0) 0)
    have h1 : (fun k : ℕ ↦ (A ^ (k + 1)) 0 0) = fun _ ↦ (1 : ℝ) := by
      ext k; rw [hApow k]; simp [A]
    rw [h1] at h0
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h0)
  have hstab : Matrix.IsStabilizable A B := by
    refine Matrix.isStabilizable_iff.mpr ⟨!![(1 : ℝ), 1], ?_⟩
    have hcl : A - B * !![(1 : ℝ), 1] = !![(1 : ℝ), 1; -1, -1] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, B]
    rw [hcl]
    refine Matrix.isSchurStable_iff.mpr (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_)
    have hnilp : (!![(1 : ℝ), 1; -1, -1] : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 = 0 := by
      rw [sq]
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hzero : ∀ k : ℕ,
        ((!![(1 : ℝ), 1; -1, -1] : Matrix (Fin 2) (Fin 2) ℝ) ^ (k + 2)) i j = 0 := by
      intro k
      rw [pow_add, hnilp, mul_zero]
      simp
    exact (tendsto_add_atTop_iff_nat 2).mp (tendsto_const_nhds.congr fun k ↦ (hzero k).symm)
  have hdet : Matrix.IsDetectable A (CFC.sqrt Q) := by
    have hfac : (CFC.sqrt Q)ᵀ * CFC.sqrt Q = Q := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian.eq]
      exact CFC.sqrt_mul_sqrt_self Q Matrix.PosDef.one.posSemidef.nonneg
    refine Matrix.isDetectable_of_posSemidef_sub (C₁ := (1 : Matrix (Fin 2) (Fin 2) ℝ)) ?_ ?_
    · rw [hfac, Matrix.transpose_one, Matrix.one_mul]; dsimp only [Q]; rw [sub_self]
      exact Matrix.PosSemidef.zero
    · refine Matrix.isDetectable_iff.mpr ⟨A, ?_⟩
      rw [Matrix.mul_one, sub_self]
      refine Matrix.isSchurStable_iff.mpr
        (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_)
      exact (tendsto_add_atTop_iff_nat 1).mp (by simp)
  obtain ⟨_, _, huniq⟩ := existsUnique_stabilizing_dare_of_risk_weights (C := C)
    Matrix.PosDef.one.posSemidef Matrix.PosDef.one Matrix.PosDef.one.posSemidef
    Matrix.PosDef.one.posSemidef Matrix.PosDef.one.posSemidef Matrix.PosDef.one.posSemidef
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1) hstab hdet
  exact ⟨A, B, C, Q, Qs, W, R, Qo, P, 1, 1, hA_ne, hB_ne, hC_ne, hA_not_schur,
    by norm_num, by norm_num,
    Matrix.PosDef.one, Matrix.PosDef.one, Matrix.PosDef.one,
    Matrix.PosDef.one, Matrix.PosDef.one, Matrix.PosDef.one,
    hstab, hdet, huniq⟩

end StabilityWitnesses

end Papers.arxiv_2204_08548
