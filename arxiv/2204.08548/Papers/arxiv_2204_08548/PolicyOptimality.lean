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

public import Papers.arxiv_2204_08548.OptimalPolicy

import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Risk-Averse Controller, Global Optimality, and Theorem 2 Discrepancies

This module completes the formalization of Theorem 2 (Section 3.2, eq. (16), `main.tex:347–375`)
and Appendix 6.3 (`main.tex:858–1033`) of `arXiv:2204.08548v1`:

1. Explicit causal controller construction `optimalRiskControl` from the noise-only observation
   filtration `σ(y^r_{0:t})`, admissibility (`u*_t ∈ L²(ℱ_t)`), and almost-everywhere affine
   feedback identity `u*_t = K_t x̂_{t|t} + h_t + l_t` (separation principle).
2. Global optimality and almost-everywhere uniqueness over all admissible policies `u ∈ 𝒰`
   for both the dynamic programming tail cost and the full TQCQP variational Lagrangian
   `variationalLagrangian`.
3. Finite counterexamples documenting the published statement discrepancies in Theorem 2
   and Appendix 6.3 (transpose order in `T_t, S_t`, `Mᵀ S_t w̄` vs
   `w̄ᵀ S_t M_{μ_{s,o}}`, `tr(Qμ Σ_{t|t})` vs `tr(Qμ Σ_{t-1|t-1}) + tr(V_t Σ_{t|t-1})`, and the
   Appendix `V_{N-1}` / `p_{N-1}` expressions).

## Main declarations

- `Papers.arxiv_2204_08548.optimalRiskControl`: causal controller sequence constructed recursively
  from the noise-only observation filtration.
- `Papers.arxiv_2204_08548.isAdmissibleControl_optimalRiskControl`,
  `Papers.arxiv_2204_08548.optimalRiskControl_ae_eq_feedback`: admissibility and feedback
  separation identity `u*_t = K_t x̂_{t|t} + h_t + l_t` a.e.
- `Papers.arxiv_2204_08548.dpLagrangianCost_optimalRiskControl_le`,
  `Papers.arxiv_2204_08548.dpLagrangianCost_eq_optimal_iff`: global dynamic-programming
  optimality and a.e. uniqueness over all admissible policies.
- `Papers.arxiv_2204_08548.tqcqp_lagrangian_optimal_policy`: full end-to-end connection to
  `variationalLagrangian` from `LagrangianDuality.lean` and `RiskReformulation.lean` (Theorem 2).
- `Papers.arxiv_2204_08548.th2_TS_transpose_and_linear_term_counterexample`,
  `Papers.arxiv_2204_08548.th2_trace_and_appendix_counterexample`: finite-dimensional
  counterexamples for the Theorem 2 and Appendix 6.3 discrepancies.

## Source correspondence

Corresponds to Section 3.2 (Theorem 2, eq. (16)) and Appendix 6.3 (`main.tex:858–1033`) of
`arXiv:2204.08548v1`, with the following adjustments to match the proof and dimensions:

- In `arXiv:2204.08548v1` Theorem 2, `T_{t-1} = (V_t + T_t)(A + B K_{t-1})` and
  `S_{t-1} = S_t(A + B K_{t-1}) + I` omit the transposes `(A + B K_{t-1})ᵀ` on the left (which
  Appendix 6.3 at `main.tex:1023–1024` writes transposed).
- Theorem 2 (`main.tex:371`) prints `+ Mᵀ S_t w̄` in `p_{t-1}`, which fails to conform when `q ≠ n`
  and differs from `w̄ᵀ S_t M_{μ_{s,o}}` when `S_t` is asymmetric.
- Theorem 2 (`main.tex:371`) prints `+ tr(Q_{μ_{s,o}} Σ_{t|t})` in `p_{t-1}` instead of
  `+ tr(Q_{μ_{s,o}} Σ_{t-1|t-1}) + tr(V_t Σ_{t|t-1})`, and treats `p_t` as deterministic
  (`th2_trace_and_appendix_counterexample`).
- Appendix 6.3 (`main.tex:967, 975, 1022, 1025`) prints `Aᵀ V_N` instead of `Aᵀ V_N A` in
  `V_{N-1}` and `tr(V_N Σ_{N-1|N-1})` instead of
  `tr(Q_{μ_{s,o}} Σ_{N-1|N-1}) + tr(Aᵀ V_N A Σ_{N-1|N-1})` in `p_{N-1}`
  (`th2_trace_and_appendix_counterexample`).
-/

public section

namespace Papers.arxiv_2204_08548

open MeasureTheory
open scoped Matrix MeasureTheory ProbabilityTheory ENNReal

section OptimalControllerConstruction

variable {Ω n m q : Type*} [m₀ : MeasurableSpace Ω] [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m]

omit m₀ in
private lemma measurable_mulVec_pol {ι κ : Type*} [Fintype ι] (mΩ : MeasurableSpace Ω)
    (M : Matrix κ ι ℝ) {f : Ω → ι → ℝ} (hf : Measurable[mΩ] f) :
    Measurable[mΩ] (fun ω ↦ M *ᵥ f ω) := by
  have hm : Measurable (fun v : ι → ℝ ↦ M *ᵥ v) := by
    refine Measurable.of_eval fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.mul (measurable_pi_apply j)
  exact hm.comp hf

private lemma memLp_mulVec_pol {ι κ : Type*} [Fintype ι] [Fintype κ]
    {μ : Measure Ω} (M : Matrix κ ι ℝ) {f : Ω → ι → ℝ} {p : ℝ≥0∞} (hf : MemLp f p μ) :
    MemLp (fun ω ↦ M *ᵥ f ω) p μ := by
  rw [memLp_pi_iff] at hf ⊢
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact memLp_finsetSum Finset.univ fun j _ ↦ (hf j).const_mul (M i j)

omit [DecidableEq n] in
private lemma memLp_noiseStateProcess {μ : Measure Ω} (A : Matrix n n ℝ)
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {N : ℕ}
    (hx₀ : MemLp x₀ 2 μ) (hw : ∀ t ∈ Set.Icc 1 N, MemLp (w t) 2 μ) :
    ∀ t ≤ N, MemLp (noiseStateProcess A x₀ w t) 2 μ := by
  intro t ht
  induction t with
  | zero => simpa using hx₀
  | succ t ih =>
    have ht_lt : t < N := ht
    change MemLp (fun ω ↦ A *ᵥ noiseStateProcess A x₀ w t ω + w (t + 1) ω) 2 μ
    exact (memLp_mulVec_pol A (ih ht_lt.le)).add (hw (t + 1) ⟨Nat.succ_pos t, ht⟩)

omit [DecidableEq n] in
private lemma measurable_noiseStateProcess {A : Matrix n n ℝ} {x₀ : Ω → n → ℝ}
    {w : ℕ → Ω → n → ℝ} {N : ℕ}
    (hx₀ : Measurable x₀) (hw : ∀ t, Measurable (w t)) :
    ∀ t ≤ N, Measurable (noiseStateProcess A x₀ w t) := by
  intro t ht
  induction t with
  | zero => simpa using hx₀
  | succ t ih =>
    change Measurable (fun ω ↦ A *ᵥ noiseStateProcess A x₀ w t ω + w (t + 1) ω)
    exact (measurable_mulVec_pol m₀ A (ih (Nat.le_of_succ_le ht))).add (hw (t + 1))

omit [DecidableEq n] in
private lemma measurable_noiseOutputProcess {C : Matrix q n ℝ} {A : Matrix n n ℝ}
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {ε : ℕ → Ω → q → ℝ} {N : ℕ}
    (hx₀ : Measurable x₀) (hw : ∀ t, Measurable (w t)) (hε : ∀ t, Measurable (ε t)) :
    ∀ t ≤ N, Measurable (noiseOutputProcess C A x₀ w ε t) := fun t ht ↦
  (measurable_mulVec_pol m₀ C (measurable_noiseStateProcess hx₀ hw t ht)).add (hε t)

/-- Closed-loop recursive construction of the optimal risk-averse controller `u*`:
starting from `x^d_0 = 0`, at step `t` with forced state `x^d_t` defined by `u*_{0:t-1}`,
set `u*_t = K_t (x̂^r_{t|t} + x^d_t) + h_t + l_t`, then advance `x^d_{t+1} = A x^d_t + B u*_t`.
Since `x̂^r_{t|t}` is `σ(y^r_{0:t})`-measurable, `u*_t` is constructed strictly causally without
circular dependence on `u*_{t:N-1}`. -/
@[expose] noncomputable def optimalRiskStatePair (μ : Measure Ω)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    (Qμ : Matrix n n ℝ) (R : Matrix m m ℝ) (wbar Mμ : n → ℝ)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) (ε : ℕ → Ω → q → ℝ) (N : ℕ) :
    ℕ → Ω → (n → ℝ) × (m → ℝ)
  | 0 => fun ω ↦
      let xd0 : n → ℝ := 0
      let xrhat0 := stateEstimate μ (noiseObsFiltration (noiseOutputProcess C A x₀ w ε))
        (noiseStateProcess A x₀ w) 0 ω
      let u0 := riskFeedbackK A B Qμ R N 0 *ᵥ (xrhat0 + xd0) +
        riskMeanBiasH A B Qμ R wbar N 0 + riskSkewBiasL A B Qμ R Mμ N 0
      (xd0, u0)
  | t + 1 => fun ω ↦
      let prev := optimalRiskStatePair μ A B C Qμ R wbar Mμ x₀ w ε N t ω
      let xdt1 := A *ᵥ prev.1 + B *ᵥ prev.2
      let xrhat := stateEstimate μ (noiseObsFiltration (noiseOutputProcess C A x₀ w ε))
        (noiseStateProcess A x₀ w) (t + 1) ω
      let ut1 := riskFeedbackK A B Qμ R N (t + 1) *ᵥ (xrhat + xdt1) +
        riskMeanBiasH A B Qμ R wbar N (t + 1) + riskSkewBiasL A B Qμ R Mμ N (t + 1)
      (xdt1, ut1)

/-- The optimal risk-averse control policy sequence `u*_t = (optimalRiskStatePair ... t ω).2`. -/
@[expose] noncomputable def optimalRiskControl (μ : Measure Ω)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    (Qμ : Matrix n n ℝ) (R : Matrix m m ℝ) (wbar Mμ : n → ℝ)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) (ε : ℕ → Ω → q → ℝ) (N : ℕ) :
    ℕ → Ω → m → ℝ :=
  fun t ω ↦ (optimalRiskStatePair μ A B C Qμ R wbar Mμ x₀ w ε N t ω).2

lemma optimalRiskControl_def (μ : Measure Ω)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    (Qμ : Matrix n n ℝ) (R : Matrix m m ℝ) (wbar Mμ : n → ℝ)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) (ε : ℕ → Ω → q → ℝ) (N t : ℕ) (ω : Ω) :
    optimalRiskControl μ A B C Qμ R wbar Mμ x₀ w ε N t ω =
      (optimalRiskStatePair μ A B C Qμ R wbar Mμ x₀ w ε N t ω).2 := rfl

private lemma optimalRiskStatePair_fst_eq_forced (μ : Measure Ω)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    (Qμ : Matrix n n ℝ) (R : Matrix m m ℝ) (wbar Mμ : n → ℝ)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) (ε : ℕ → Ω → q → ℝ) (N t : ℕ) (ω : Ω) :
    (optimalRiskStatePair μ A B C Qμ R wbar Mμ x₀ w ε N t ω).1 =
      forcedStateProcess A B (optimalRiskControl μ A B C Qμ R wbar Mμ x₀ w ε N) t ω := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [optimalRiskStatePair, forcedStateProcess_succ, optimalRiskControl_def]
    rw [ih]

/-- Explicit pointwise separation formula for `optimalRiskControl`:
`u*_t = K_t (x̂^r_{t|t} + x^d_t) + h_t + l_t`. -/
lemma optimalRiskControl_eq_noiseEstimate_add_forced (μ : Measure Ω)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    (Qμ : Matrix n n ℝ) (R : Matrix m m ℝ) (wbar Mμ : n → ℝ)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) (ε : ℕ → Ω → q → ℝ) (N t : ℕ) (ω : Ω) :
    optimalRiskControl μ A B C Qμ R wbar Mμ x₀ w ε N t ω =
      riskFeedbackK A B Qμ R N t *ᵥ
          (stateEstimate μ (noiseObsFiltration (noiseOutputProcess C A x₀ w ε))
            (noiseStateProcess A x₀ w) t ω +
            forcedStateProcess A B (optimalRiskControl μ A B C Qμ R wbar Mμ x₀ w ε N) t ω) +
        riskMeanBiasH A B Qμ R wbar N t + riskSkewBiasL A B Qμ R Mμ N t := by
  cases t with
  | zero =>
    simp [optimalRiskControl_def, optimalRiskStatePair, forcedStateProcess_zero]
  | succ t =>
    simp only [optimalRiskControl_def, optimalRiskStatePair]
    rw [optimalRiskStatePair_fst_eq_forced, forcedStateProcess_succ, optimalRiskControl_def]

private lemma optimalRiskControl_sm_noiseObs_and_L2 {μ : Measure Ω} [IsFiniteMeasure μ]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    (Qμ : Matrix n n ℝ) (R : Matrix m m ℝ) (wbar Mμ : n → ℝ)
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {ε : ℕ → Ω → q → ℝ} {N : ℕ}
    (hx₀_L2 : MemLp x₀ 2 μ) (hw_L2 : ∀ s ∈ Set.Icc 1 N, MemLp (w s) 2 μ) :
    ∀ t < N,
      StronglyMeasurable[noiseObsFiltration (noiseOutputProcess C A x₀ w ε) t]
        (optimalRiskControl μ A B C Qμ R wbar Mμ x₀ w ε N t) ∧
      MemLp (optimalRiskControl μ A B C Qμ R wbar Mμ x₀ w ε N t) 2 μ := by
  let yr := noiseOutputProcess C A x₀ w ε
  let ℱr := noiseObsFiltration yr
  let xr := noiseStateProcess A x₀ w
  let u := optimalRiskControl μ A B C Qμ R wbar Mμ x₀ w ε N
  let xd := forcedStateProcess A B u
  have hxrL2 := memLp_noiseStateProcess A hx₀_L2 hw_L2
  have hind : ∀ t ≤ N,
      StronglyMeasurable[ℱr t] (xd t) ∧ MemLp (xd t) 2 μ ∧
      (t < N → StronglyMeasurable[ℱr t] (u t) ∧ MemLp (u t) 2 μ) := by
    intro t ht
    induction t with
    | zero =>
      have hxd_sm : StronglyMeasurable[ℱr 0] (xd 0) := by
        change StronglyMeasurable[ℱr 0] (0 : Ω → n → ℝ); exact stronglyMeasurable_const
      have hxd_L2 : MemLp (xd 0) 2 μ := by
        change MemLp (0 : Ω → n → ℝ) 2 μ; exact MemLp.zero
      refine ⟨hxd_sm, hxd_L2, fun h0 ↦ ?_⟩
      have hu_eq : u 0 = fun ω ↦
          riskFeedbackK A B Qμ R N 0 *ᵥ (stateEstimate μ ℱr xr 0 ω + xd 0 ω) +
          riskMeanBiasH A B Qμ R wbar N 0 + riskSkewBiasL A B Qμ R Mμ N 0 := by
        ext ω i; exact congrFun (optimalRiskControl_eq_noiseEstimate_add_forced μ A B C Qμ R wbar
          Mμ x₀ w ε N 0 ω) i
      have hxhat0_sm : StronglyMeasurable[ℱr 0] (stateEstimate μ ℱr xr 0) :=
        stronglyMeasurable_condExp
      have hxhat0_L2 : MemLp (stateEstimate μ ℱr xr 0) 2 μ := memLp_stateEstimate (hxrL2 0 ht)
      rw [hu_eq]
      refine ⟨?_, ?_⟩
      · exact (((measurable_mulVec_pol (ℱr 0) _ (hxhat0_sm.measurable.add
          hxd_sm.measurable)).stronglyMeasurable).add stronglyMeasurable_const).add
          stronglyMeasurable_const
      · exact ((memLp_mulVec_pol _ (hxhat0_L2.add hxd_L2)).add
          (memLp_const (riskMeanBiasH A B Qμ R wbar N 0))).add
          (memLp_const (riskSkewBiasL A B Qμ R Mμ N 0))
    | succ t ih =>
      obtain ⟨hxd_t_sm, hxd_t_L2, hu_t_fn⟩ := ih (Nat.le_of_lt ht)
      obtain ⟨hu_t_sm, hu_t_L2⟩ := hu_t_fn ht
      have hℱr_mono : ℱr t ≤ ℱr (t + 1) := noiseObsFiltration_mono yr (Nat.le_succ t)
      have hxd_s_sm : StronglyMeasurable[ℱr (t + 1)] (xd (t + 1)) := by
        change StronglyMeasurable[ℱr (t + 1)] (fun ω ↦ A *ᵥ xd t ω + B *ᵥ u t ω)
        exact ((measurable_mulVec_pol (ℱr (t + 1)) A (hxd_t_sm.measurable.mono hℱr_mono le_rfl)).add
          (measurable_mulVec_pol (ℱr (t + 1)) B
            (hu_t_sm.measurable.mono hℱr_mono le_rfl))).stronglyMeasurable
      have hxd_s_L2 : MemLp (xd (t + 1)) 2 μ := by
        change MemLp (fun ω ↦ A *ᵥ xd t ω + B *ᵥ u t ω) 2 μ
        exact (memLp_mulVec_pol A hxd_t_L2).add (memLp_mulVec_pol B hu_t_L2)
      refine ⟨hxd_s_sm, hxd_s_L2, fun hs_lt ↦ ?_⟩
      have hu_eq : u (t + 1) = fun ω ↦
          riskFeedbackK A B Qμ R N (t + 1) *ᵥ
            (stateEstimate μ ℱr xr (t + 1) ω + xd (t + 1) ω) +
          riskMeanBiasH A B Qμ R wbar N (t + 1) + riskSkewBiasL A B Qμ R Mμ N (t + 1) := by
        ext ω i; exact congrFun (optimalRiskControl_eq_noiseEstimate_add_forced μ A B C Qμ R wbar
          Mμ x₀ w ε N (t + 1) ω) i
      have hxhat_s_sm : StronglyMeasurable[ℱr (t + 1)] (stateEstimate μ ℱr xr (t + 1)) :=
        stronglyMeasurable_condExp
      have hxhat_s_L2 : MemLp (stateEstimate μ ℱr xr (t + 1)) 2 μ :=
        memLp_stateEstimate (hxrL2 (t + 1) ht)
      rw [hu_eq]
      refine ⟨?_, ?_⟩
      · exact (((measurable_mulVec_pol (ℱr (t + 1)) _ (hxhat_s_sm.measurable.add
          hxd_s_sm.measurable)).stronglyMeasurable).add stronglyMeasurable_const).add
          stronglyMeasurable_const
      · exact ((memLp_mulVec_pol _ (hxhat_s_L2.add hxd_s_L2)).add
          (memLp_const (riskMeanBiasH A B Qμ R wbar N (t + 1)))).add
          (memLp_const (riskSkewBiasL A B Qμ R Mμ N (t + 1)))
  exact fun t ht ↦ (hind t ht.le).2.2 ht

/-- **Theorem 2 (Admissibility of `optimalRiskControl`)**: `u*` is admissible w.r.t. its own
observation filtration `ℱ_t(u*)` and belongs to `L²(μ)` at every step `t < N`. -/
theorem isAdmissibleControl_optimalRiskControl {μ : Measure Ω} [IsFiniteMeasure μ]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    (Qμ : Matrix n n ℝ) (R : Matrix m m ℝ) (wbar Mμ : n → ℝ)
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {ε : ℕ → Ω → q → ℝ} {N : ℕ}
    (hx₀_L2 : MemLp x₀ 2 μ) (hw_L2 : ∀ s ∈ Set.Icc 1 N, MemLp (w s) 2 μ) :
    IsAdmissibleControl μ
      (outputProcess C (stateProcess A B x₀ w
        (optimalRiskControl μ A B C Qμ R wbar Mμ x₀ w ε N)) ε)
      (optimalRiskControl μ A B C Qμ R wbar Mμ x₀ w ε N) N := by
  let u := optimalRiskControl μ A B C Qμ R wbar Mμ x₀ w ε N
  let yr := noiseOutputProcess C A x₀ w ε
  let ℱr := noiseObsFiltration yr
  intro t ht
  have hnoise := optimalRiskControl_sm_noiseObs_and_L2 A B C Qμ R wbar Mμ (ε := ε) hx₀_L2 hw_L2 t ht
  have hle : ℱr t ≤ obsFiltration (outputProcess C (stateProcess A B x₀ w u) ε) u t :=
    noiseObsFiltration_le_obsFiltration A B C x₀ w ε u t
  exact ⟨hnoise.1.mono hle, hnoise.2⟩

/-- **Theorem 2 (Separation Structure of `optimalRiskControl`)**:
`u*_t = K_t x̂_{t|t} + h_t + l_t` almost surely for every `t < N`, where `x̂_{t|t} = E[x_t | ℱ_t]`
is the MMSE state estimate under the closed-loop policy `u*`. -/
theorem optimalRiskControl_ae_eq_feedback {μ : Measure Ω} [IsFiniteMeasure μ]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    (Qμ : Matrix n n ℝ) (R : Matrix m m ℝ) (wbar Mμ : n → ℝ)
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {ε : ℕ → Ω → q → ℝ} {N : ℕ}
    (hx₀_meas : Measurable x₀) (hw_meas : ∀ s, Measurable (w s)) (hε_meas : ∀ s, Measurable (ε s))
    (hx₀_L2 : MemLp x₀ 2 μ) (hw_L2 : ∀ s ∈ Set.Icc 1 N, MemLp (w s) 2 μ) :
    let uStar := optimalRiskControl μ A B C Qμ R wbar Mμ x₀ w ε N
    let xStar := stateProcess A B x₀ w uStar
    let ℱStar := obsFiltration (outputProcess C xStar ε) uStar
    ∀ t < N,
      uStar t =ᵐ[μ] fun ω ↦
        riskFeedbackK A B Qμ R N t *ᵥ stateEstimate μ ℱStar xStar t ω +
          riskMeanBiasH A B Qμ R wbar N t + riskSkewBiasL A B Qμ R Mμ N t := by
  intro uStar xStar ℱStar t ht
  have hu_adm := isAdmissibleControl_optimalRiskControl A B C Qμ R wbar Mμ hx₀_L2 hw_L2 (ε := ε)
  have hsep := stateEstimate_ae_eq_noiseEstimate_add_forced A B C hx₀_meas hw_meas hε_meas
    hx₀_L2 hw_L2 hu_adm t ht.le
  filter_upwards [hsep] with ω hω
  simp only [uStar]
  rw [optimalRiskControl_eq_noiseEstimate_add_forced]
  have hω' : stateEstimate μ ℱStar xStar t ω =
      stateEstimate μ (noiseObsFiltration (noiseOutputProcess C A x₀ w ε))
        (noiseStateProcess A x₀ w) t ω + forcedStateProcess A B uStar t ω := hω
  rw [hω']

end OptimalControllerConstruction

section OptimalityAndUniqueness

variable {Ω n m q : Type*} [m₀ : MeasurableSpace Ω] [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m]

omit [DecidableEq n] in
private lemma integrable_quadForm_pol {μ : Measure Ω} {M : Matrix n n ℝ} {f : Ω → n → ℝ}
    (hf : MemLp f 2 μ) : Integrable (fun ω ↦ quadForm M (f ω)) μ := by
  have hfc := memLp_pi_iff.mp hf
  have hMfc := memLp_pi_iff.mp (memLp_mulVec_pol M hf)
  have hfun : (fun ω ↦ quadForm M (f ω)) = fun ω ↦ ∑ i : n, f ω i * (M *ᵥ f ω) i := by
    ext ω; simp [quadForm_def, dotProduct]
  rw [hfun]
  exact integrable_finsetSum Finset.univ fun i _ ↦ (hfc i).integrable_mul (hMfc i)

omit [DecidableEq n] in
private lemma integrable_dotProduct_const_pol {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → n → ℝ} (hf : MemLp f 2 μ) (v : n → ℝ) : Integrable (fun ω ↦ f ω ⬝ᵥ v) μ := by
  have hfc := memLp_pi_iff.mp hf
  have hfun : (fun ω ↦ f ω ⬝ᵥ v) = fun ω ↦ ∑ i : n, f ω i * v i := by
    ext ω; simp [dotProduct]
  rw [hfun]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    (hfc i).integrable_mul (memLp_const (v i) : MemLp _ 2 μ)

/-- Expected dynamic-programming Lagrangian cost functional at `k = 0`:
`J_DP(u) = E[g_N(x_N) + ∑_{t=0}^{N-1} g(x_t, u_t)]`. -/
@[expose] noncomputable def dpLagrangianCost (μ : Measure Ω) (Qμ : Matrix n n ℝ) (Mμ : n → ℝ)
    (R : Matrix m m ℝ) (x : ℕ → Ω → n → ℝ) (u : ℕ → Ω → m → ℝ) (N : ℕ) : ℝ :=
  ∫ ω, tailDpCost Qμ Mμ R x u N 0 ω ∂μ

omit [DecidableEq n] [DecidableEq m] in
lemma dpLagrangianCost_def (μ : Measure Ω) (Qμ : Matrix n n ℝ) (Mμ : n → ℝ) (R : Matrix m m ℝ)
    (x : ℕ → Ω → n → ℝ) (u : ℕ → Ω → m → ℝ) (N : ℕ) :
    dpLagrangianCost μ Qμ Mμ R x u N = ∫ ω, tailDpCost Qμ Mμ R x u N 0 ω ∂μ := rfl

private lemma bellmanValueFunc_zero_ae_eq_initial {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    (Qμ : Matrix n n ℝ) (R : Matrix m m ℝ) (W : Matrix n n ℝ)
    (wbar Mμ : n → ℝ) {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {ε : ℕ → Ω → q → ℝ}
    {u₁ u₂ : ℕ → Ω → m → ℝ} {N : ℕ}
    (hx₀_meas : Measurable x₀) (hw_meas : ∀ s, Measurable (w s)) (hε_meas : ∀ s, Measurable (ε s))
    (hx₀_L2 : MemLp x₀ 2 μ) (hw_L2 : ∀ s ∈ Set.Icc 1 N, MemLp (w s) 2 μ)
    (hu₁ : IsAdmissibleControl μ (outputProcess C (stateProcess A B x₀ w u₁) ε) u₁ N)
    (hu₂ : IsAdmissibleControl μ (outputProcess C (stateProcess A B x₀ w u₂) ε) u₂ N) :
    bellmanValueFunc μ A B C Qμ R W wbar Mμ x₀ w ε u₁ N 0 =ᵐ[μ]
      bellmanValueFunc μ A B C Qμ R W wbar Mμ x₀ w ε u₂ N 0 := by
  let x₁ := stateProcess A B x₀ w u₁
  let x₂ := stateProcess A B x₀ w u₂
  have h1 := stateEstimate_ae_eq_noiseEstimate_add_forced A B C hx₀_meas hw_meas hε_meas hx₀_L2
    hw_L2 hu₁ 0 (Nat.zero_le N)
  have h2 := stateEstimate_ae_eq_noiseEstimate_add_forced A B C hx₀_meas hw_meas hε_meas hx₀_L2
    hw_L2 hu₂ 0 (Nat.zero_le N)
  filter_upwards [h1, h2] with ω hω1 hω2
  simp only [forcedStateProcess_zero, Pi.zero_apply, add_zero] at hω1 hω2
  rw [bellmanValueFunc_apply, bellmanValueFunc_apply]
  dsimp only
  rw [hω1, hω2]

private lemma dpLagrangianCost_eq_integral_bellman_add_dev {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    {Qμ : Matrix n n ℝ} {R : Matrix m m ℝ} (hQμ : Qμ.PosSemidef) (hR : R.PosDef)
    (W : Matrix n n ℝ) (wbar Mμ : n → ℝ)
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {ε : ℕ → Ω → q → ℝ} {u : ℕ → Ω → m → ℝ} {N : ℕ}
    (hx₀_meas : Measurable x₀) (hw_meas : ∀ s, Measurable (w s)) (hε_meas : ∀ s, Measurable (ε s))
    (hx₀_L2 : MemLp x₀ 2 μ) (hw_L2 : ∀ s ∈ Set.Icc 1 N, MemLp (w s) 2 μ)
    (hind : IsNoiseProcessIndependent μ x₀ w ε)
    (hu_adm : IsAdmissibleControl μ (outputProcess C (stateProcess A B x₀ w u) ε) u N)
    (hw_mean : ∀ s ∈ Set.Icc 1 N, vecMean μ (w s) = wbar)
    (hw_cov : ∀ s ∈ Set.Icc 1 N, covMatrix μ (w s) = W) :
    let x := stateProcess A B x₀ w u
    let ℱ := obsFiltration (outputProcess C x ε) u
    dpLagrangianCost μ Qμ Mμ R x u N =
      ∫ ω, bellmanValueFunc μ A B C Qμ R W wbar Mμ x₀ w ε u N 0 ω ∂μ +
        ∑ t ∈ Finset.range N, ∫ ω, quadForm
          (Matrix.lqrControlHessian B R (riskRiccatiV A B Qμ R N (t + 1)))
          (u t ω - (riskFeedbackK A B Qμ R N t *ᵥ stateEstimate μ ℱ x t ω +
            riskMeanBiasH A B Qμ R wbar N t + riskSkewBiasL A B Qμ R Mμ N t)) ∂μ := by
  intro x ℱ
  have hfilt := admissible_filtrations_le_and_measurable A B C hx₀_meas
    (fun s _ ↦ hw_meas s) (fun s _ ↦ hε_meas s) (fun s hs ↦ (hu_adm s hs).1)
  have hxL2 := memLp_stateProcess A B C hx₀_L2 hw_L2 hu_adm
  have hℱ0 : ℱ 0 ≤ m₀ := (hfilt 0 (Nat.zero_le N)).1
  have hcond := condExp_tailDpCost_eq_bellmanValueFunc_add_sum A B C hQμ hR W wbar Mμ
    hx₀_meas hw_meas hε_meas hx₀_L2 hw_L2 hind hu_adm hw_mean hw_cov (Nat.zero_le N)
  let dev : ℕ → Ω → ℝ := fun t ω ↦
    quadForm (Matrix.lqrControlHessian B R (riskRiccatiV A B Qμ R N (t + 1)))
      (u t ω - (riskFeedbackK A B Qμ R N t *ᵥ stateEstimate μ ℱ x t ω +
        riskMeanBiasH A B Qμ R wbar N t + riskSkewBiasL A B Qμ R Mμ N t))
  have hdev_L2 : ∀ t < N, MemLp (fun ω ↦ u t ω - (riskFeedbackK A B Qμ R N t *ᵥ
      stateEstimate μ ℱ x t ω + riskMeanBiasH A B Qμ R wbar N t +
      riskSkewBiasL A B Qμ R Mμ N t)) 2 μ := fun t ht ↦
    ((hu_adm t ht).2).sub (((memLp_mulVec_pol (riskFeedbackK A B Qμ R N t)
      (memLp_stateEstimate (hxL2 t ht.le))).add (memLp_const _)).add (memLp_const _))
  have hdev_int : ∀ t < N, Integrable (dev t) μ := fun t ht ↦
    integrable_quadForm_pol (hdev_L2 t ht)
  have hsum_int : Integrable (fun ω ↦ ∑ t ∈ Finset.Ico 0 N, dev t ω) μ :=
    integrable_finsetSum (Finset.Ico 0 N) fun t ht ↦ hdev_int t (Finset.mem_Ico.mp ht).2
  have hW0_L2 : MemLp (stateEstimate μ ℱ x 0) 2 μ := memLp_stateEstimate (hxL2 0 (Nat.zero_le N))
  have hW0_int : Integrable (bellmanValueFunc μ A B C Qμ R W wbar Mμ x₀ w ε u N 0) μ := by
    have h1 := integrable_quadForm_pol (M := riskRiccatiV A B Qμ R N 0) hW0_L2
    have h2 := (integrable_dotProduct_const_pol hW0_L2
      (riskTrackingT A B Qμ R N 0 *ᵥ wbar)).const_mul 2
    have h3 := integrable_dotProduct_const_pol hW0_L2 (riskLinearS A B Qμ R N 0 *ᵥ Mμ)
    have h4 := integrable_noiseBellmanConst μ A B C Qμ R W wbar Mμ x₀ w ε (Nat.zero_le N)
    exact ((h1.add h2).add h3).add h4
  have hint_ce := integral_congr_ae hcond
  rw [dpLagrangianCost_def, ← integral_condExp hℱ0, hint_ce,
    integral_add hW0_int integrable_condExp, integral_condExp hℱ0,
    integral_finsetSum (Finset.Ico 0 N) fun t ht ↦ hdev_int t (Finset.mem_Ico.mp ht).2]
  simp [Nat.Ico_zero_eq_range, dev]

/-- **Theorem 2 (Global Bellman Optimality)**: for every admissible policy `u`, the expected
dynamic-programming Lagrangian cost under `optimalRiskControl` is at most that under `u`. -/
theorem dpLagrangianCost_optimalRiskControl_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    {Qμ : Matrix n n ℝ} {R : Matrix m m ℝ} (hQμ : Qμ.PosSemidef) (hR : R.PosDef)
    (W : Matrix n n ℝ) (wbar Mμ : n → ℝ)
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {ε : ℕ → Ω → q → ℝ} {u : ℕ → Ω → m → ℝ} {N : ℕ}
    (hx₀_meas : Measurable x₀) (hw_meas : ∀ s, Measurable (w s)) (hε_meas : ∀ s, Measurable (ε s))
    (hx₀_L2 : MemLp x₀ 2 μ) (hw_L2 : ∀ s ∈ Set.Icc 1 N, MemLp (w s) 2 μ)
    (hind : IsNoiseProcessIndependent μ x₀ w ε)
    (hu_adm : IsAdmissibleControl μ (outputProcess C (stateProcess A B x₀ w u) ε) u N)
    (hw_mean : ∀ s ∈ Set.Icc 1 N, vecMean μ (w s) = wbar)
    (hw_cov : ∀ s ∈ Set.Icc 1 N, covMatrix μ (w s) = W) :
    let uStar := optimalRiskControl μ A B C Qμ R wbar Mμ x₀ w ε N
    dpLagrangianCost μ Qμ Mμ R (stateProcess A B x₀ w uStar) uStar N ≤
      dpLagrangianCost μ Qμ Mμ R (stateProcess A B x₀ w u) u N := by
  intro uStar
  have huStar_adm := isAdmissibleControl_optimalRiskControl A B C Qμ R wbar Mμ hx₀_L2 hw_L2 (ε := ε)
  have hcost_star := dpLagrangianCost_eq_integral_bellman_add_dev A B C hQμ hR W wbar Mμ
    hx₀_meas hw_meas hε_meas hx₀_L2 hw_L2 hind huStar_adm hw_mean hw_cov
  have hcost_u := dpLagrangianCost_eq_integral_bellman_add_dev A B C hQμ hR W wbar Mμ
    hx₀_meas hw_meas hε_meas hx₀_L2 hw_L2 hind hu_adm hw_mean hw_cov
  have hfb := optimalRiskControl_ae_eq_feedback A B C Qμ R wbar Mμ hx₀_meas hw_meas hε_meas
    hx₀_L2 hw_L2
  have hzero : ∀ t ∈ Finset.range N,
      ∫ ω, quadForm (Matrix.lqrControlHessian B R (riskRiccatiV A B Qμ R N (t + 1)))
        (uStar t ω - (riskFeedbackK A B Qμ R N t *ᵥ
          stateEstimate μ (obsFiltration (outputProcess C
            (stateProcess A B x₀ w uStar) ε) uStar)
            (stateProcess A B x₀ w uStar) t ω +
          riskMeanBiasH A B Qμ R wbar N t + riskSkewBiasL A B Qμ R Mμ N t)) ∂μ = 0 := by
    intro t ht
    have hdev : (fun ω ↦ quadForm (Matrix.lqrControlHessian B R (riskRiccatiV A B Qμ R N (t + 1)))
        (uStar t ω - (riskFeedbackK A B Qμ R N t *ᵥ
          stateEstimate μ (obsFiltration (outputProcess C
            (stateProcess A B x₀ w uStar) ε) uStar)
            (stateProcess A B x₀ w uStar) t ω +
          riskMeanBiasH A B Qμ R wbar N t + riskSkewBiasL A B Qμ R Mμ N t))) =ᵐ[μ] 0 := by
      filter_upwards [hfb t (Finset.mem_range.mp ht)] with ω hω
      simp only [uStar, Pi.zero_apply]
      rw [hω, sub_self, quadForm_zero_vec]
    rw [integral_congr_ae hdev]; exact integral_zero _ _
  have hsum0 : ∑ t ∈ Finset.range N,
      ∫ ω, quadForm (Matrix.lqrControlHessian B R (riskRiccatiV A B Qμ R N (t + 1)))
        (uStar t ω - (riskFeedbackK A B Qμ R N t *ᵥ
          stateEstimate μ (obsFiltration (outputProcess C
            (stateProcess A B x₀ w uStar) ε) uStar)
            (stateProcess A B x₀ w uStar) t ω +
          riskMeanBiasH A B Qμ R wbar N t + riskSkewBiasL A B Qμ R Mμ N t)) ∂μ = 0 :=
    Finset.sum_eq_zero hzero
  have hW0_eq :
      ∫ ω, bellmanValueFunc μ A B C Qμ R W wbar Mμ x₀ w ε uStar N 0 ω ∂μ =
        ∫ ω, bellmanValueFunc μ A B C Qμ R W wbar Mμ x₀ w ε u N 0 ω ∂μ :=
    integral_congr_ae (bellmanValueFunc_zero_ae_eq_initial A B C Qμ R W wbar Mμ
      hx₀_meas hw_meas hε_meas hx₀_L2 hw_L2 huStar_adm hu_adm)
  have hdev_nn : 0 ≤ ∑ t ∈ Finset.range N,
      ∫ ω, quadForm (Matrix.lqrControlHessian B R (riskRiccatiV A B Qμ R N (t + 1)))
        (u t ω - (riskFeedbackK A B Qμ R N t *ᵥ
          stateEstimate μ (obsFiltration (outputProcess C
            (stateProcess A B x₀ w u) ε) u)
            (stateProcess A B x₀ w u) t ω +
          riskMeanBiasH A B Qμ R wbar N t + riskSkewBiasL A B Qμ R Mμ N t)) ∂μ := by
    refine Finset.sum_nonneg fun t _ ↦ integral_nonneg fun ω ↦ ?_
    exact quadForm_nonneg (Matrix.posDef_lqrControlHessian B hR
      (posSemidef_riskRiccatiV A B hQμ hR N (t + 1))).posSemidef _
  dsimp only at hcost_star hcost_u
  linarith

/-- **Theorem 2 (Equality and Almost-Everywhere Uniqueness)**: an admissible policy `u` attains
the same DP Lagrangian cost as `optimalRiskControl` if and only if
`u_t = K_t x̂_{t|t}(u) + h_t + l_t` almost surely for every `t < N`. -/
theorem dpLagrangianCost_eq_optimal_iff {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    {Qμ : Matrix n n ℝ} {R : Matrix m m ℝ} (hQμ : Qμ.PosSemidef) (hR : R.PosDef)
    (W : Matrix n n ℝ) (wbar Mμ : n → ℝ)
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {ε : ℕ → Ω → q → ℝ} {u : ℕ → Ω → m → ℝ} {N : ℕ}
    (hx₀_meas : Measurable x₀) (hw_meas : ∀ s, Measurable (w s)) (hε_meas : ∀ s, Measurable (ε s))
    (hx₀_L2 : MemLp x₀ 2 μ) (hw_L2 : ∀ s ∈ Set.Icc 1 N, MemLp (w s) 2 μ)
    (hind : IsNoiseProcessIndependent μ x₀ w ε)
    (hu_adm : IsAdmissibleControl μ (outputProcess C (stateProcess A B x₀ w u) ε) u N)
    (hw_mean : ∀ s ∈ Set.Icc 1 N, vecMean μ (w s) = wbar)
    (hw_cov : ∀ s ∈ Set.Icc 1 N, covMatrix μ (w s) = W) :
    let uStar := optimalRiskControl μ A B C Qμ R wbar Mμ x₀ w ε N
    let x := stateProcess A B x₀ w u
    let ℱ := obsFiltration (outputProcess C x ε) u
    (dpLagrangianCost μ Qμ Mμ R x u N =
        dpLagrangianCost μ Qμ Mμ R (stateProcess A B x₀ w uStar) uStar N) ↔
      ∀ t < N, u t =ᵐ[μ] fun ω ↦
        riskFeedbackK A B Qμ R N t *ᵥ stateEstimate μ ℱ x t ω +
          riskMeanBiasH A B Qμ R wbar N t + riskSkewBiasL A B Qμ R Mμ N t := by
  intro uStar x ℱ
  have huStar_adm := isAdmissibleControl_optimalRiskControl A B C Qμ R wbar Mμ hx₀_L2 hw_L2 (ε := ε)
  have hcost_star := dpLagrangianCost_eq_integral_bellman_add_dev A B C hQμ hR W wbar Mμ
    hx₀_meas hw_meas hε_meas hx₀_L2 hw_L2 hind huStar_adm hw_mean hw_cov
  have hcost_u := dpLagrangianCost_eq_integral_bellman_add_dev A B C hQμ hR W wbar Mμ
    hx₀_meas hw_meas hε_meas hx₀_L2 hw_L2 hind hu_adm hw_mean hw_cov
  have hfb := optimalRiskControl_ae_eq_feedback A B C Qμ R wbar Mμ hx₀_meas hw_meas hε_meas
    hx₀_L2 hw_L2
  have hW0_eq :
      ∫ ω, bellmanValueFunc μ A B C Qμ R W wbar Mμ x₀ w ε uStar N 0 ω ∂μ =
        ∫ ω, bellmanValueFunc μ A B C Qμ R W wbar Mμ x₀ w ε u N 0 ω ∂μ :=
    integral_congr_ae (bellmanValueFunc_zero_ae_eq_initial A B C Qμ R W wbar Mμ
      hx₀_meas hw_meas hε_meas hx₀_L2 hw_L2 huStar_adm hu_adm)
  have hstar_zero :
      ∑ t ∈ Finset.range N,
        ∫ ω, quadForm (Matrix.lqrControlHessian B R (riskRiccatiV A B Qμ R N (t + 1)))
          (uStar t ω - (riskFeedbackK A B Qμ R N t *ᵥ
            stateEstimate μ (obsFiltration (outputProcess C
              (stateProcess A B x₀ w uStar) ε) uStar)
              (stateProcess A B x₀ w uStar) t ω +
            riskMeanBiasH A B Qμ R wbar N t + riskSkewBiasL A B Qμ R Mμ N t)) ∂μ = 0 :=
    Finset.sum_eq_zero fun t ht ↦ by
      have hdev : (fun ω ↦ quadForm (Matrix.lqrControlHessian B R (riskRiccatiV A B Qμ R N (t + 1)))
          (uStar t ω - (riskFeedbackK A B Qμ R N t *ᵥ
            stateEstimate μ (obsFiltration (outputProcess C
              (stateProcess A B x₀ w uStar) ε) uStar)
              (stateProcess A B x₀ w uStar) t ω +
            riskMeanBiasH A B Qμ R wbar N t + riskSkewBiasL A B Qμ R Mμ N t))) =ᵐ[μ] 0 := by
        filter_upwards [hfb t (Finset.mem_range.mp ht)] with ω hω
        simp only [uStar, Pi.zero_apply]
        rw [hω, sub_self, quadForm_zero_vec]
      rw [integral_congr_ae hdev]; exact integral_zero _ _
  have hxL2 := memLp_stateProcess A B C hx₀_L2 hw_L2 hu_adm
  let dev : ℕ → Ω → ℝ := fun t ω ↦
    quadForm (Matrix.lqrControlHessian B R (riskRiccatiV A B Qμ R N (t + 1)))
      (u t ω - (riskFeedbackK A B Qμ R N t *ᵥ stateEstimate μ ℱ x t ω +
        riskMeanBiasH A B Qμ R wbar N t + riskSkewBiasL A B Qμ R Mμ N t))
  have hdev_int : ∀ t < N, Integrable (dev t) μ := fun t ht ↦
    integrable_quadForm_pol <|
      ((hu_adm t ht).2).sub (((memLp_mulVec_pol (riskFeedbackK A B Qμ R N t)
        (memLp_stateEstimate (hxL2 t ht.le))).add (memLp_const _)).add (memLp_const _))
  have hdev_nn : ∀ t, ∀ ω, 0 ≤ dev t ω := fun t ω ↦
    quadForm_nonneg (Matrix.posDef_lqrControlHessian B hR
      (posSemidef_riskRiccatiV A B hQμ hR N (t + 1))).posSemidef _
  constructor
  · intro heq
    have hsum_zero : ∑ t ∈ Finset.range N, ∫ ω, dev t ω ∂μ = 0 := by
      dsimp only [dev] at *; linarith
    have hterm_zero : ∀ t ∈ Finset.range N, ∫ ω, dev t ω ∂μ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦ integral_nonneg (hdev_nn t)).mp hsum_zero
    intro t ht
    have hzero_ae : dev t =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (hdev_nn t) (hdev_int t ht)).mp
        (hterm_zero t (Finset.mem_range.mpr ht))
    have hHpd := Matrix.posDef_lqrControlHessian B hR (posSemidef_riskRiccatiV A B hQμ hR N (t + 1))
    filter_upwards [hzero_ae] with ω hω
    have hSv : Matrix.lqrControlHessian B R (riskRiccatiV A B Qμ R N (t + 1)) *ᵥ
        (u t ω - (riskFeedbackK A B Qμ R N t *ᵥ stateEstimate μ ℱ x t ω +
          riskMeanBiasH A B Qμ R wbar N t + riskSkewBiasL A B Qμ R Mμ N t)) = 0 :=
      hHpd.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa [dev, quadForm_def] using hω)
    exact sub_eq_zero.mp (hHpd.mulVec_injective (by simpa using hSv))
  · intro hae
    have hsum_zero : ∑ t ∈ Finset.range N, ∫ ω, dev t ω ∂μ = 0 := by
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      have hdev : dev t =ᵐ[μ] 0 := by
        filter_upwards [hae t (Finset.mem_range.mp ht)] with ω hω
        change quadForm _ (u t ω - _) = 0
        rw [hω, sub_self, quadForm_zero_vec]
      rw [integral_congr_ae hdev]; exact integral_zero _ _
    dsimp only [dev] at hsum_zero
    linarith

/-- **Full Theorem 2 (TQCQP Variational Lagrangian Optimality of `optimalRiskControl`)**:
combining `LagrangianDuality.lean`, `RiskReformulation.lean` (Lemma 1), and Bellman optimality,
`u* = optimalRiskControl` is admissible and globally minimizes `variationalLagrangian` over all
`u ∈ 𝒰` for any fixed nonnegative multipliers `μ_s, μ_o ≥ 0`. -/
theorem tqcqp_lagrangian_optimal_policy [Fintype q] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    {Q Qs : Matrix n n ℝ} {Qo : Matrix q q ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hQs : Qs.IsSymm) (hQo : Qo.IsSymm) (hR : R.PosDef)
    {W : Matrix n n ℝ} {P : Matrix q q ℝ} (hW : W.PosSemidef) (hP : P.PosSemidef)
    (wbar : n → ℝ) (Mw : n → ℝ) (M εbar : q → ℝ) (εsBar εoBar : ℝ)
    {μs μo : ℝ} (hμs : 0 ≤ μs) (hμo : 0 ≤ μo)
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {ε : ℕ → Ω → q → ℝ} {N : ℕ}
    (hx₀_meas : Measurable x₀) (hw_meas : ∀ s, Measurable (w s)) (hε_meas : ∀ s, Measurable (ε s))
    (hx₀_L2 : MemLp x₀ 2 μ) (hw_L2 : ∀ s ∈ Set.Icc 1 N, MemLp (w s) 2 μ)
    (hind : IsNoiseProcessIndependent μ x₀ w ε)
    (hw_mean : ∀ s ∈ Set.Icc 1 N, vecMean μ (w s) = wbar)
    (hw_cov : ∀ s ∈ Set.Icc 1 N, covMatrix μ (w s) = W) :
    let Qμ := inflatedStateWeight Q Qs Qo C W P μs μo
    let Mμ := riskLinearWeight Qs Qo C P Mw M εbar μs μo
    let xFn : (ℕ → Ω → m → ℝ) → ℕ → Ω → n → ℝ := fun u ↦ stateProcess A B x₀ w u
    let yFn : (ℕ → Ω → m → ℝ) → ℕ → Ω → q → ℝ := fun u ↦ outputProcess C (xFn u) ε
    let 𝒰 : Set (ℕ → Ω → m → ℝ) := {u | IsAdmissibleControl μ (yFn u) u N}
    let L : (ℕ → Ω → m → ℝ) → ℝ := fun u ↦
      variationalLagrangian
        (fun u' ↦ lqCost μ Q R (xFn u') u' N)
        (fun u' ↦ tqcqpStateConstraint μ Qs W Mw (xFn u') N)
        (fun u' ↦ tqcqpOutputConstraint μ Qo C P M εbar (xFn u') N)
        εsBar εoBar u μs μo
    let uStar := optimalRiskControl μ A B C Qμ R wbar Mμ x₀ w ε N
    uStar ∈ 𝒰 ∧
    (∀ t < N, uStar t =ᵐ[μ] fun ω ↦
      riskFeedbackK A B Qμ R N t *ᵥ
        stateEstimate μ (obsFiltration (yFn uStar) uStar) (xFn uStar) t ω +
        riskMeanBiasH A B Qμ R wbar N t + riskSkewBiasL A B Qμ R Mμ N t) ∧
    (∀ u ∈ 𝒰, L uStar ≤ L u) := by
  intro Qμ Mμ xFn yFn 𝒰 L uStar
  have hQμ_psd : Qμ.PosSemidef :=
    posSemidef_inflatedStateWeight C hQ hQs hQo hW hP hμs hμo
  have huStar_adm : uStar ∈ 𝒰 :=
    isAdmissibleControl_optimalRiskControl A B C Qμ R wbar Mμ hx₀_L2 hw_L2
  have hfb := optimalRiskControl_ae_eq_feedback A B C Qμ R wbar Mμ hx₀_meas hw_meas hε_meas
    hx₀_L2 hw_L2
  refine ⟨huStar_adm, hfb, fun u hu ↦ ?_⟩
  have hxStar_L2 := memLp_stateProcess A B C hx₀_L2 hw_L2 huStar_adm
  have hx_L2 := memLp_stateProcess A B C hx₀_L2 hw_L2 hu
  have hlag_star := variationalLagrangian_eq_dp_form Q Qs Qo C R W P Mw M εbar εsBar εoBar
    μs μo xFn uStar N (hxStar_L2 ·) (fun t ht ↦ (huStar_adm t ht).2)
  have hlag_u := variationalLagrangian_eq_dp_form Q Qs Qo C R W P Mw M εbar εsBar εoBar
    μs μo xFn u N (hx_L2 ·) (fun t ht ↦ (hu t ht).2)
  have hdp_le := dpLagrangianCost_optimalRiskControl_le A B C hQμ_psd hR W wbar Mμ
    hx₀_meas hw_meas hε_meas hx₀_L2 hw_L2 hind hu hw_mean hw_cov
  have hint_star :
      ∫ ω, (dpTerminalCost Qμ Mμ (xFn uStar N ω) +
          ∑ t ∈ Finset.range N, dpStageCost Qμ Mμ R (xFn uStar t ω) (uStar t ω) +
          dpInitialAdjust Q Qμ Mμ (xFn uStar 0 ω)) ∂μ =
        dpLagrangianCost μ Qμ Mμ R (xFn uStar) uStar N +
          ∫ ω, dpInitialAdjust Q Qμ Mμ (x₀ ω) ∂μ := by
    have h1 : Integrable (fun ω ↦ tailDpCost Qμ Mμ R (xFn uStar) uStar N 0 ω) μ :=
      (integrable_quadForm_pol (hxStar_L2 N le_rfl)).add
        (integrable_dotProduct_const_pol (hxStar_L2 N le_rfl) Mμ) |>.add <|
        integrable_finsetSum (Finset.Ico 0 N) fun t ht ↦
          ((integrable_quadForm_pol (hxStar_L2 t (Finset.mem_Ico.mp ht).2.le)).add
            (integrable_dotProduct_const_pol (hxStar_L2 t (Finset.mem_Ico.mp ht).2.le) Mμ)).add
            (integrable_quadForm_pol (huStar_adm t (Finset.mem_Ico.mp ht).2).2)
    have h2 : Integrable (fun ω ↦ dpInitialAdjust Q Qμ Mμ (x₀ ω)) μ :=
      ((integrable_quadForm_pol (M := Qμ - Q) hx₀_L2).neg).sub
        (integrable_dotProduct_const_pol hx₀_L2 Mμ)
    have hpt : (fun ω ↦ dpTerminalCost Qμ Mμ (xFn uStar N ω) +
          ∑ t ∈ Finset.range N, dpStageCost Qμ Mμ R (xFn uStar t ω) (uStar t ω) +
          dpInitialAdjust Q Qμ Mμ (xFn uStar 0 ω)) =
        fun ω ↦ tailDpCost Qμ Mμ R (xFn uStar) uStar N 0 ω + dpInitialAdjust Q Qμ Mμ (x₀ ω) := by
      ext ω
      rw [tailDpCost_apply]
      dsimp only [xFn]
      rw [stateProcess_zero]
      simp only [Finset.range_eq_Ico]
    rw [hpt, integral_add h1 h2, dpLagrangianCost_def]
  have hint_u :
      ∫ ω, (dpTerminalCost Qμ Mμ (xFn u N ω) +
          ∑ t ∈ Finset.range N, dpStageCost Qμ Mμ R (xFn u t ω) (u t ω) +
          dpInitialAdjust Q Qμ Mμ (xFn u 0 ω)) ∂μ =
        dpLagrangianCost μ Qμ Mμ R (xFn u) u N + ∫ ω, dpInitialAdjust Q Qμ Mμ (x₀ ω) ∂μ := by
    have h1 : Integrable (fun ω ↦ tailDpCost Qμ Mμ R (xFn u) u N 0 ω) μ :=
      (integrable_quadForm_pol (hx_L2 N le_rfl)).add
        (integrable_dotProduct_const_pol (hx_L2 N le_rfl) Mμ) |>.add <|
        integrable_finsetSum (Finset.Ico 0 N) fun t ht ↦
          ((integrable_quadForm_pol (hx_L2 t (Finset.mem_Ico.mp ht).2.le)).add
            (integrable_dotProduct_const_pol (hx_L2 t (Finset.mem_Ico.mp ht).2.le) Mμ)).add
            (integrable_quadForm_pol (hu t (Finset.mem_Ico.mp ht).2).2)
    have h2 : Integrable (fun ω ↦ dpInitialAdjust Q Qμ Mμ (x₀ ω)) μ :=
      ((integrable_quadForm_pol (M := Qμ - Q) hx₀_L2).neg).sub
        (integrable_dotProduct_const_pol hx₀_L2 Mμ)
    have hpt : (fun ω ↦ dpTerminalCost Qμ Mμ (xFn u N ω) +
          ∑ t ∈ Finset.range N, dpStageCost Qμ Mμ R (xFn u t ω) (u t ω) +
          dpInitialAdjust Q Qμ Mμ (xFn u 0 ω)) =
        fun ω ↦ tailDpCost Qμ Mμ R (xFn u) u N 0 ω + dpInitialAdjust Q Qμ Mμ (x₀ ω) := by
      ext ω
      rw [tailDpCost_apply]
      dsimp only [xFn]
      rw [stateProcess_zero]
      simp only [Finset.range_eq_Ico]
    rw [hpt, integral_add h1 h2, dpLagrangianCost_def]
  dsimp only [L]
  rw [hlag_star, hlag_u, hint_star, hint_u]
  dsimp only [uStar, xFn] at hdp_le
  linarith

end OptimalityAndUniqueness

section Theorem2Counterexamples

/-- **Counterexample 1 for Theorem 2 (`main.tex:365–373`) and Appendix 6.3 (`main.tex:967–1025`)**:
on a controllable/observable `Fin 2 × Fin 1` system with `A = [[1, 1], [0, 0]]`, `B = [[0], [1]]`,
`Qμ = I_2`, `R = I_1`, `w̄ = (1, 0)`, `Mμ = (0, 1)`, `N = 2`:
1. `T_0 = (A + B K_0)ᵀ (V_1 + T_1)` is asymmetric (`T_0 0 1 ≠ T_0 1 0`) and differs from the
   published untransposed `(V_1 + T_1)(A + B K_0)`.
2. `S_0 = (A + B K_0)ᵀ S_1 + I` is asymmetric and differs from the published untransposed
   `S_1(A + B K_0) + I`.
3. When `N = 2`, the published Appendix `V_{N-1}` expression `Aᵀ V_N + Qμ - ...` (missing right
   factor `A` on `Aᵀ V_N`) disagrees with the true symmetric Riccati step `V_1`.
4. With `q = 1, n = 2`, `M ∈ ℝ^1` cannot multiply `S_1 ∈ ℝ^{2 × 2}`; and for `q = 2, M = Mμ`,
   `Mμᵀ S_0 w̄ ≠ w̄ᵀ S_0 Mμ` because `S_0` is asymmetric (`1/2 ≠ 0`). -/
theorem th2_TS_transpose_and_linear_term_counterexample :
    let th2A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 1) else 0
    let th2B : Matrix (Fin 2) (Fin 1) ℝ :=
      Matrix.of fun i _ ↦ if i = 0 then 0 else 1
    let th2Qμ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let th2R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let V1 := riskRiccatiV th2A th2B th2Qμ th2R 2 1
    let K0 := riskFeedbackK th2A th2B th2Qμ th2R 2 0
    let T1 := riskTrackingT th2A th2B th2Qμ th2R 2 1
    let S1 := riskLinearS th2A th2B th2Qμ th2R 2 1
    let T0 := riskTrackingT th2A th2B th2Qμ th2R 2 0
    let S0 := riskLinearS th2A th2B th2Qμ th2R 2 0
    let publishedT0 := (V1 + T1) * (th2A + th2B * K0)
    let publishedS0 := S1 * (th2A + th2B * K0) + 1
    let publishedAppV1 := th2Aᵀ * th2Qμ + th2Qμ -
      th2Aᵀ * th2Qμ * th2B * (Matrix.lqrControlHessian th2B th2R th2Qμ)⁻¹ * (th2Bᵀ * th2Qμ * th2A)
    let wbar : Fin 2 → ℝ := ![1, 0]
    let Mμ : Fin 2 → ℝ := ![0, 1]
    th2Qμ.PosSemidef ∧ th2R.PosDef ∧
      T0 ≠ publishedT0 ∧ S0 ≠ publishedS0 ∧
      V1 ≠ publishedAppV1 ∧
      Mμ ⬝ᵥ (S0 *ᵥ wbar) ≠ wbar ⬝ᵥ (S0 *ᵥ Mμ) := by
  intro th2A th2B th2Qμ th2R V1 K0 T1 S1 T0 S0 publishedT0 publishedS0 publishedAppV1 wbar Mμ
  have hQμ : th2Qμ.PosSemidef := Matrix.PosSemidef.one
  have hR : th2R.PosDef := Matrix.PosDef.one
  have hH_val : Matrix.lqrControlHessian th2B th2R th2Qμ =
      (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j
    simp [th2B, th2R, th2Qμ, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
    norm_num
  have hHinv : (Matrix.lqrControlHessian th2B th2R th2Qμ)⁻¹ =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
    rw [hH_val, Matrix.inv_smul _ (2 : ℝ) (by simp), inv_one, invOf_eq_inv]; norm_num
  have hV1_val : V1 = Matrix.of (fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then 2 else if i = 0 ∧ j = 1 then 1
      else if i = 1 ∧ j = 0 then 1 else 2) := by
    have hv : V1 = Matrix.riccatiStep th2A th2B th2Qμ th2R th2Qμ := by
      simpa [V1] using riskRiccatiV_step th2A th2B th2Qμ th2R (by omega : 1 < 2)
    rw [hv, Matrix.riccatiStep_def, hHinv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [th2A, th2B, th2Qμ, Matrix.mul_apply, Fin.sum_univ_two, Function.swap] <;> norm_num
  have hK1_val : riskFeedbackK th2A th2B th2Qμ th2R 2 1 = 0 := by
    ext i j; fin_cases i; fin_cases j <;>
      simp [riskFeedbackK_def, Matrix.lqrGain_def, riskRiccatiV_terminal, th2Qμ, th2B, th2A,
        Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
  have hT1_val : T1 = th2Aᵀ := by
    have ht : T1 = (th2A + th2B * riskFeedbackK th2A th2B th2Qμ th2R 2 1)ᵀ * (th2Qμ + 0) := by
      simpa [T1] using riskTrackingT_step th2A th2B th2Qμ th2R (by omega : 1 < 2)
    rw [ht, hK1_val, Matrix.mul_zero, add_zero, add_zero]; dsimp only [th2Qμ]; rw [Matrix.mul_one]
  have hS1_val : S1 = th2Aᵀ + 1 := by
    have hs : S1 = (th2A + th2B * riskFeedbackK th2A th2B th2Qμ th2R 2 1)ᵀ * 1 + 1 := by
      simpa [S1] using riskLinearS_step th2A th2B th2Qμ th2R (by omega : 1 < 2)
    rw [hs, hK1_val, Matrix.mul_zero, add_zero, Matrix.mul_one]
  have hHV1_val : Matrix.lqrControlHessian th2B th2R V1 =
      (3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j
    simp [hV1_val, th2B, th2R, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
    norm_num
  have hHV1_inv : (Matrix.lqrControlHessian th2B th2R V1)⁻¹ =
      (1 / 3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have : Invertible (3 : ℝ) := invertibleOfNonzero (by norm_num)
    rw [hHV1_val, Matrix.inv_smul _ (3 : ℝ) (by simp), inv_one, invOf_eq_inv]; norm_num
  have hK0_val : K0 = Matrix.of (fun (_ : Fin 1) (_ : Fin 2) ↦ -(1 / 3 : ℝ)) := by
    have hk : K0 = -(Matrix.lqrGain th2A th2B th2R V1) := rfl
    rw [hk, Matrix.lqrGain_def, hHV1_inv]
    ext i j; fin_cases i; fin_cases j <;>
      simp [th2A, th2B, hV1_val, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
  have hCL0 : th2A + th2B * K0 =
      Matrix.of (fun i j : Fin 2 ↦ if i = 0 then 1 else -(1 / 3 : ℝ)) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [th2A, th2B, hK0_val, Matrix.mul_apply]
  have hT0_def : T0 = (th2A + th2B * K0)ᵀ * (V1 + T1) :=
    riskTrackingT_step th2A th2B th2Qμ th2R (by omega : 0 < 2)
  have hS0_def : S0 = (th2A + th2B * K0)ᵀ * S1 + 1 :=
    riskLinearS_step th2A th2B th2Qμ th2R (by omega : 0 < 2)
  have hT_ne : T0 ≠ publishedT0 := by
    intro heq
    have h01 := congrFun (congrFun heq 0) 1
    dsimp only [publishedT0] at h01
    rw [hT0_def, hCL0, hV1_val, hT1_val] at h01
    simp [th2A, Matrix.mul_apply, Fin.sum_univ_two, Function.swap] at h01
    norm_num at h01
  have hS_ne : S0 ≠ publishedS0 := by
    intro heq
    have h01 := congrFun (congrFun heq 0) 1
    dsimp only [publishedS0] at h01
    rw [hS0_def, hCL0, hS1_val] at h01
    simp [th2A, Matrix.mul_apply, Fin.sum_univ_two, Function.swap] at h01
    norm_num at h01
  have hV_ne : V1 ≠ publishedAppV1 := by
    intro heq
    have h01 := congrFun (congrFun heq 0) 1
    dsimp only [publishedAppV1] at h01
    rw [hV1_val, hHinv] at h01
    simp [th2A, th2B, th2Qμ, Matrix.mul_apply, Fin.sum_univ_two, Function.swap] at h01
  have hlin_ne : Mμ ⬝ᵥ (S0 *ᵥ wbar) ≠ wbar ⬝ᵥ (S0 *ᵥ Mμ) := by
    rw [hS0_def, hCL0, hS1_val]
    simp only [wbar, Mμ, dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.one_apply, th2A, Matrix.of_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  exact ⟨hQμ, hR, hT_ne, hS_ne, hV_ne, hlin_ne⟩

private noncomputable def uniformFin2 : Measure (Fin 2) :=
  (1 / 2 : ENNReal) • (Measure.dirac 0 + Measure.dirac 1)

private lemma isProb_uniformFin2 : IsProbabilityMeasure uniformFin2 := by
  refine ⟨?_⟩
  simp only [uniformFin2, smul_apply, add_apply, Measure.dirac_apply, Set.mem_univ,
    Set.indicator_of_mem, Pi.one_apply, smul_eq_mul]
  rw [show (1 : ENNReal) + 1 = 2 by norm_num]
  exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)

/-- **Counterexample 2 for Theorem 2 (`main.tex:371–372`) and Appendix 6.3 (`main.tex:975, 1025`)**:
on a `Fin 1` unobservable system (`x_0 ∈ {-1, 1}` uniform, `C = 0`, `A = 2`, `B = 0`, `w_1 = 0`,
`y_0 = y_1 = 0`, `Q_μ = V_1 = 1`), `Σ_{0|0} = 1` and `Σ_{1|1} = Σ_{1|0} = H_{1|0} = 4`:
- the true trace sum at `t = 0` is `tr(Q_μ Σ_{0|0}) + tr(V_1 Σ_{1|0}) - 2 tr(V_1 H_{1|0}) +
  tr(Aᵀ V_1 A Σ_{0|0}) = 1 + 4 - 8 + 4 = 1`;
- the published Theorem 2 expression replaces `tr(Q_μ Σ_{0|0}) + tr(V_1 Σ_{1|0})` by
  `tr(Q_μ Σ_{1|1})`, yielding `4 - 8 + 4 = 0 ≠ 1`;
- the published Appendix `p_{N-1}` expression writes `tr(V_1 Σ_{1|0}) - 2 tr(V_1 H_{1|0}) +
  tr(V_1 Σ_{0|0})`, yielding `4 - 8 + 1 = -3 ≠ 1`. -/
theorem th2_trace_and_appendix_counterexample :
    ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (A B C Qμ R W : Matrix (Fin 1) (Fin 1) ℝ) (wbar _Mμ : Fin 1 → ℝ)
      (x₀ : Ω → Fin 1 → ℝ) (w : ℕ → Ω → Fin 1 → ℝ) (ε : ℕ → Ω → Fin 1 → ℝ),
      Qμ.PosSemidef ∧ R.PosDef ∧
      Measurable x₀ ∧ (∀ t, Measurable (w t)) ∧ (∀ t, Measurable (ε t)) ∧
      MemLp x₀ 2 μ ∧ (∀ t ∈ Set.Icc 1 1, MemLp (w t) 2 μ) ∧
      IsNoiseProcessIndependent μ x₀ w ε ∧
      (∀ t ∈ Set.Icc 1 1, vecMean μ (w t) = wbar) ∧
      (∀ t ∈ Set.Icc 1 1, covMatrix μ (w t) = W) ∧
      (∀ ω : Ω,
        let ℱr := noiseObsFiltration (noiseOutputProcess C A x₀ w ε)
        let xr := noiseStateProcess A x₀ w
        let V1 := riskRiccatiV A B Qμ R 1 1
        let S_0 := estErrorCov μ ℱr xr 0 ω
        let S_1 := estErrorCov μ ℱr xr 1 ω
        let P_0 := predErrorCov μ ℱr xr 0 ω
        let H_0 := crossErrorCov μ ℱr xr 0 ω
        (Qμ * S_0).trace + (V1 * P_0).trace - 2 * (V1 * H_0).trace +
          ((Aᵀ * V1 * A) * S_0).trace = 1 ∧
        (Qμ * S_1).trace - 2 * (V1 * H_0).trace + ((Aᵀ * V1 * A) * S_0).trace = 0 ∧
        (V1 * P_0).trace - 2 * (V1 * H_0).trace + (V1 * S_0).trace = -3) := by
  have hprob : IsProbabilityMeasure uniformFin2 := isProb_uniformFin2
  let A : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
  let B : Matrix (Fin 1) (Fin 1) ℝ := 0
  let C : Matrix (Fin 1) (Fin 1) ℝ := 0
  let Qμ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let R : Matrix (Fin 1) (Fin 1) ℝ := 1
  let W : Matrix (Fin 1) (Fin 1) ℝ := 0
  let x₀ : Fin 2 → Fin 1 → ℝ := fun b _ ↦ if b = 0 then 1 else -1
  let w : ℕ → Fin 2 → Fin 1 → ℝ := 0
  let ε : ℕ → Fin 2 → Fin 1 → ℝ := 0
  let xr := noiseStateProcess A x₀ w
  let yr := noiseOutputProcess C A x₀ w ε
  let ℱr := noiseObsFiltration yr
  have hind : IsNoiseProcessIndependent uniformFin2 x₀ w ε := by
    rw [isNoiseProcessIndependent_iff, ProbabilityTheory.iIndep_iff]
    intro s f hf
    have hbot : ∀ k : Option ℕ, k ≠ none →
        Option.elim k (MeasurableSpace.comap x₀ inferInstance)
          (fun t ↦ MeasurableSpace.comap (fun ω ↦ (w t ω, ε t ω)) inferInstance) = ⊥ := by
      intro k hk
      cases k with
      | none => exact absurd rfl hk
      | some t =>
        change MeasurableSpace.comap (fun _ : Fin 2 ↦ ((0 : Fin 1 → ℝ), (0 : Fin 1 → ℝ)))
          inferInstance = ⊥
        ext S
        simp only [MeasurableSpace.measurableSet_comap, MeasurableSpace.measurableSet_bot_iff]
        constructor
        · rintro ⟨U, _, rfl⟩
          by_cases hU : ((0 : Fin 1 → ℝ), (0 : Fin 1 → ℝ)) ∈ U <;> [right; left] <;>
            ext ω <;> simp [hU]
        · rintro (rfl | rfl)
          · exact ⟨∅, MeasurableSet.empty, by simp⟩
          · exact ⟨Set.univ, MeasurableSet.univ, by simp⟩
    by_cases hem : ∃ k ∈ s, k ≠ none ∧ f k = ∅
    · obtain ⟨k, hks, _, hfk⟩ := hem
      have hinter : (⋂ i ∈ s, f i) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦ by
        have := Set.mem_iInter₂.mp hω k hks; simp [hfk] at this
      rw [hinter, measure_empty, Finset.prod_eq_zero hks (by simp [hfk])]
    · have huniv : ∀ k ∈ s, k ≠ none → f k = Set.univ := fun k hks hk ↦ by
        have hm := hf k hks
        rw [hbot k hk, MeasurableSpace.measurableSet_bot_iff] at hm
        exact hm.resolve_left fun h0 ↦ hem ⟨k, hks, hk, h0⟩
      have hsub_inter : (⋂ i ∈ s, f i) = if none ∈ s then f none else Set.univ := by
        ext ω; simp only [Set.mem_iInter]; constructor
        · intro h; split_ifs with hs
          · exact h none hs
          · trivial
        · intro h i his; by_cases hi : i = none
          · subst hi; simpa [his] using h
          · rw [huniv i his hi]; trivial
      have hsub_prod : (∏ i ∈ s, uniformFin2 (f i)) =
          if none ∈ s then uniformFin2 (f none) else 1 := by
        have hterm : ∀ i ∈ s, uniformFin2 (f i) = if i = none then uniformFin2 (f i) else 1 :=
          fun i his ↦ by split_ifs with h <;> [rfl; simp [huniv i his h]]
        rw [Finset.prod_congr rfl hterm]
        by_cases hs : none ∈ s
        · simp only [hs, ↓reduceIte]
          have hsub : ({none} : Finset (Option ℕ)) ⊆ s := Finset.singleton_subset_iff.mpr hs
          rw [← Finset.prod_sdiff hsub, Finset.prod_singleton]
          have hsd : (∏ x ∈ s \ {none}, if x = none then uniformFin2 (f x) else 1) = 1 :=
            Finset.prod_eq_one fun x hx ↦ by
              simp only [Finset.mem_sdiff, Finset.mem_singleton] at hx; simp [hx.2]
          simp [hsd]
        · simp only [hs, ↓reduceIte]
          exact Finset.prod_eq_one fun x hx ↦ by
            have hne : x ≠ none := fun h ↦ hs (h ▸ hx); simp [hne]
      rw [hsub_inter, hsub_prod]
      split_ifs <;> simp
  have heval : ∀ g : Fin 2 → ℝ, ∫ b, g b ∂uniformFin2 = (1 / 2 : ℝ) * (g 0 + g 1) := fun g ↦ by
    simp only [uniformFin2, integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat, smul_eq_mul]
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_dirac, integral_dirac]
  have hℱ_bot : ∀ t : ℕ, ℱr t = ⊥ := fun t ↦ by
    refine le_antisymm (iSup_le fun k ↦ ?_) bot_le
    have hy0 : yr k.1 = fun _ ↦ 0 := by ext ω i; simp [yr, noiseOutputProcess_apply, C, ε]
    change MeasurableSpace.comap (yr k.1) inferInstance ≤ ⊥
    rw [hy0]
    rintro s ⟨U, _, rfl⟩
    rw [MeasurableSpace.measurableSet_bot_iff]
    by_cases hU : (0 : Fin 1 → ℝ) ∈ U <;> [right; left] <;> ext ω <;> simp [hU]
  have hx0_mean : ∫ ω, xr 0 ω ∂uniformFin2 = 0 := by
    ext i; rw [eval_integral (fun _ ↦ Integrable.of_finite) i, heval]
    simp [xr, noiseStateProcess_zero, x₀]
  have hce0 : stateEstimate uniformFin2 ℱr xr 0 = 0 := by
    rw [stateEstimate_def, hℱ_bot 0, condExp_bot (xr 0), hx0_mean]
    rfl
  have hx1_eq : ∀ ω, xr 1 ω = (2 : ℝ) • x₀ ω := fun ω ↦ by
    ext i; fin_cases i
    simp [xr, noiseStateProcess_succ, noiseStateProcess_zero, A, w, Matrix.mulVec, dotProduct]
  have hx1_mean : ∫ ω, xr 1 ω ∂uniformFin2 = 0 := by
    ext i; rw [eval_integral (fun _ ↦ Integrable.of_finite) i, heval]; simp [hx1_eq, x₀]
  have hce1 : stateEstimate uniformFin2 ℱr xr 1 = 0 := by
    rw [stateEstimate_def, hℱ_bot 1, condExp_bot (xr 1), hx1_mean]
    rfl
  have hpred0 : statePredNext uniformFin2 ℱr xr 0 = 0 := by
    rw [statePredNext_def, hℱ_bot 0, condExp_bot (xr 1), hx1_mean]
    rfl
  have hS0 : ∀ ω, estErrorCov uniformFin2 ℱr xr 0 ω = 1 := fun ω ↦ by
    ext i j; fin_cases i; fin_cases j
    rw [estErrorCov_apply, hℱ_bot 0, condExp_bot _]
    dsimp only
    rw [heval]
    simp [estError_def, hce0, xr, x₀]
    norm_num
  have hS1 : ∀ ω, estErrorCov uniformFin2 ℱr xr 1 ω = (4 : ℝ) • 1 := fun ω ↦ by
    ext i j; fin_cases i; fin_cases j
    rw [estErrorCov_apply, hℱ_bot 1, condExp_bot _]
    dsimp only
    rw [heval]
    simp [estError_def, hce1, hx1_eq, x₀]
    norm_num
  have hP0 : ∀ ω, predErrorCov uniformFin2 ℱr xr 0 ω = (4 : ℝ) • 1 := fun ω ↦ by
    ext i j; fin_cases i; fin_cases j
    rw [predErrorCov_apply, hℱ_bot 0, condExp_bot _]
    dsimp only
    rw [heval]
    simp [estError_def, hce1, hx1_eq, x₀]
    norm_num
  have hH0 : ∀ ω, crossErrorCov uniformFin2 ℱr xr 0 ω = (4 : ℝ) • 1 := fun ω ↦ by
    ext i j; fin_cases i; fin_cases j
    rw [crossErrorCov_apply, hℱ_bot 0, condExp_bot _]
    dsimp only
    rw [heval]
    simp [estError_def, predError_def, hce1, hpred0, hx1_eq, x₀]
    norm_num
  refine ⟨Fin 2, inferInstance, uniformFin2, hprob, A, B, C, Qμ, R, W, 0, 0, x₀, w, ε,
    Matrix.PosSemidef.one, Matrix.PosDef.one, measurable_of_finite _,
    fun _ ↦ measurable_of_finite _, fun _ ↦ measurable_of_finite _,
    MemLp.of_discrete, fun _ _ ↦ MemLp.zero,
    hind, fun _ _ ↦ by simp [w, vecMean_def],
    fun _ _ ↦ by ext i j; simp [W, w, covMatrix_apply, centeredVec_def, vecMean_def],
    fun ω ↦ ?_⟩
  have hV1 : riskRiccatiV A B Qμ R 1 1 = 1 := riskRiccatiV_terminal A B Qμ R 1
  dsimp only
  rw [hV1, hS0 ω, hS1 ω, hP0 ω, hH0 ω]
  simp only [Qμ, A, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, Nat.cast_one, smul_eq_mul, mul_one]
  norm_num

end Theorem2Counterexamples

end Papers.arxiv_2204_08548
