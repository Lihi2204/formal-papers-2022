module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamran Pentland, Massimiliano Tamborrino,
   T. J. Sullivan, "Error bound analysis of the stochastic parareal algorithm",
   arXiv:2211.05496, https://arxiv.org/abs/2211.05496. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_05496.LinearSystemNumerics
public import Papers.arxiv_2211_05496.NonlinearScalarNumerics
public import Papers.arxiv_2211_05496.StateDependent

/-!
# State-Dependent SParareal Benchmarks and Section 5 Numerical Instantiations

This module instantiates the state-dependent stochastic parareal (SParareal) convergence theory of
`Papers.arxiv_2211_05496.StateDependent` on Sections 5.1 and 5.2 of Pentland, Tamborrino, and
Sullivan (arXiv:2211.05496):

1. **Perturbation second-moment contraction**: geometric contraction
   bounds on $\int_\Omega \|\Xi^k_n(U^k_n(\omega))\|_\infty^2 \, dP(\omega)$ for $1 \le k$ and
   $1 \le n \le N$ when $B < 1$, plus $k \to \infty$ vanishing limits when $r < 1$ (for individual
   slices and slicewise suprema over $1 \le n \le N$).
2. **Section 5.1 linear ODE systems**: general $d \in \mathbb{N}$
   linear maximal MSE bounds for rules 1–4 when $B < 1$, the scalar ($d = 1$) affine-defect
   realization of the exact literal published  formula, unconditional and
   $B < 1$ `fiveTermNumBound` sandwiches, and a $2$-D joint-hypothesis witness.
3. **Section 5.2 scalar nonlinear ODE benchmark**: vector-lifted
   solution and propagators on `Fin 1 → ℝ`, exact flow, Lipschitz, $B > 1$ necessity, and order-$1$
   coarse defect bounds, unconditional `fiveTermNumBound` majorization in the $B > 1$ regime, and
   an active benchmark witness at $N = 20$, $\Delta T = 1 / 10$.

## Main declarations

- `Papers.arxiv_2211_05496.integral_norm_sampledPerturbation_sq_le_pow_of_rule24`,
  `Papers.arxiv_2211_05496.tendsto_sampledPerturbation_sq_atTop_zero_of_rule24`,
  `Papers.arxiv_2211_05496.sup_sampledPerturbation_sq_le_pow_of_rule24`,
  `Papers.arxiv_2211_05496.tendsto_sup_sampledPerturbation_sq_atTop_zero_of_rule24`,
  `Papers.arxiv_2211_05496.integral_norm_sampledPerturbation_sq_le_pow_of_rule13`,
  `Papers.arxiv_2211_05496.tendsto_sampledPerturbation_sq_atTop_zero_of_rule13`,
  `Papers.arxiv_2211_05496.sup_sampledPerturbation_sq_le_pow_of_rule13`,
  `Papers.arxiv_2211_05496.tendsto_sup_sampledPerturbation_sq_atTop_zero_of_rule13`: geometric
  contraction and $k \to \infty$ vanishing of state-dependent perturbation second moments.
- `Papers.arxiv_2211_05496.linearSystem_sampling_rule24_bound`,
  `Papers.arxiv_2211_05496.linearSystem_sampling_rule13_bound`,
  `Papers.arxiv_2211_05496.linearExactFlow_sub_linearForwardEuler_dim_one`,
  `Papers.arxiv_2211_05496.linearSystem_sampling_rule24_paper_dim_one`,
  `Papers.arxiv_2211_05496.linearSystem_sampling_mse_le_fiveTermNumBound_rule24`,
  `Papers.arxiv_2211_05496.linearSystem_sampling_mse_le_fiveTermNumBound_rule13`,
  `Papers.arxiv_2211_05496.linearSystem_sampling_fiveTerm_sandwich_rule24`,
  `Papers.arxiv_2211_05496.linearSystem_sampling_fiveTerm_sandwich_rule13`,
  `Papers.arxiv_2211_05496.exists_witness_linearSystem_stateDependent`: Section 5.1 linear ODE
  bounds, exact scalar Corollary 4.13 realization, five-term sandwiches, and $2$-D witness.
- `Papers.arxiv_2211_05496.nonlinearScalarVecSol`,
  `Papers.arxiv_2211_05496.nonlinearExactVecFlow`,
  `Papers.arxiv_2211_05496.nonlinearForwardEulerVec`,
  `Papers.arxiv_2211_05496.isExactFlowOn_nonlinearScalarVecSol`,
  `Papers.arxiv_2211_05496.hasPropagatorLipschitz_nonlinearForwardEulerVec`,
  `Papers.arxiv_2211_05496.hasPropagatorLipschitz_nonlinearExactVecFlow`,
  `Papers.arxiv_2211_05496.one_lt_spararealConstB_nonlinearForwardEulerVec`,
  `Papers.arxiv_2211_05496.hasCoarseDefectBound_nonlinearForwardEulerVec`,
  `Papers.arxiv_2211_05496.mse_nonlinearScalarVec_sampling_eq_zero_of_le`,
  `Papers.arxiv_2211_05496.mse_nonlinearScalarVec_le_fiveTermNumBound_of_rule24`,
  `Papers.arxiv_2211_05496.mse_nonlinearScalarVec_le_fiveTermNumBound_of_rule13`,
  `Papers.arxiv_2211_05496.exists_witness_nonlinearScalarVec_stateDependent`: Section 5.2
  vector-lifted nonlinear benchmark, $B > 1$ unconditional `fiveTermNumBound` bounds, and active
  witness.

## Source correspondence

- Figure 5.3 (`5_Numerics.tex:49–55, 102–105`):
  `integral_norm_sampledPerturbation_sq_le_pow_of_rule24`,
  `tendsto_sampledPerturbation_sq_atTop_zero_of_rule24`,
  `sup_sampledPerturbation_sq_le_pow_of_rule24`,
  `tendsto_sup_sampledPerturbation_sq_atTop_zero_of_rule24`,
  `integral_norm_sampledPerturbation_sq_le_pow_of_rule13`,
  `tendsto_sampledPerturbation_sq_atTop_zero_of_rule13`,
  `sup_sampledPerturbation_sq_le_pow_of_rule13`,
  `tendsto_sup_sampledPerturbation_sq_atTop_zero_of_rule13`.
- Corollaries 4.13 and 4.14, Eqs. (4.19) and (4.22), and Section 5.1
  (`5_Numerics.tex:56–71, 80–115`):
  `linearSystem_sampling_rule24_bound`, `linearSystem_sampling_rule13_bound`,
  `linearExactFlow_sub_linearForwardEuler_dim_one`, `linearSystem_sampling_rule24_paper_dim_one`,
  `linearSystem_sampling_mse_le_fiveTermNumBound_rule24`,
  `linearSystem_sampling_mse_le_fiveTermNumBound_rule13`,
  `linearSystem_sampling_fiveTerm_sandwich_rule24`,
  `linearSystem_sampling_fiveTerm_sandwich_rule13`, `exists_witness_linearSystem_stateDependent`.
- Section 5.2 and Eq. (5.3) (`5_Numerics.tex:144–159, 168–177`):
  `nonlinearScalarVecSol`, `nonlinearExactVecFlow`, `nonlinearForwardEulerVec`,
  `isExactFlowOn_nonlinearScalarVecSol`, `hasPropagatorLipschitz_nonlinearForwardEulerVec`,
  `hasPropagatorLipschitz_nonlinearExactVecFlow`, `one_lt_spararealConstB_nonlinearForwardEulerVec`,
  `hasCoarseDefectBound_nonlinearForwardEulerVec`, `mse_nonlinearScalarVec_sampling_eq_zero_of_le`,
  `mse_nonlinearScalarVec_le_fiveTermNumBound_of_rule24`,
  `mse_nonlinearScalarVec_le_fiveTermNumBound_of_rule13`,
  `exists_witness_nonlinearScalarVec_stateDependent`.

## Formalization notes

- None beyond those recorded in `LinearSystemNumerics.lean`, `NonlinearScalarNumerics.lean`,
  `StateDependent.lean`, and `Papers/arxiv_2211_05496/README.md` (`meshStep 0 2 20 = 1 / 10` and
  $B > 1$ on Section 5.2 restricting Corollaries 4.13 and 4.14 to `fiveTermNumBound`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix Topology

namespace Papers.arxiv_2211_05496

/-! ### 1. State-Dependent Perturbation Second-Moment Contraction -/

section PerturbationHelpers

private lemma mse_le_maxMse_of_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (rule : SamplingRule) (G F : (Fin d → ℝ) → (Fin d → ℝ)) {u₀ : Fin d → ℝ} {N : ℕ}
    {u : ℕ → Fin d → ℝ} (hu₀ : u 0 = u₀) (hu : IsExactFlowOn F N u)
    (raw : ℕ → ℕ → Ω → Fin d → ℝ) {m : ℕ} (hm : m ≤ N) (j : ℕ) :
    mse P u (spararealSamplingIter rule G F u₀ raw) j m ≤
      maxMse P u (spararealSamplingIter rule G F u₀ raw) N j := by
  cases m with
  | zero =>
    rw [mse_spararealSamplingIter_eq_zero_of_le P rule hu₀ hu raw (Nat.zero_le j) (Nat.zero_le N)]
    exact maxMse_nonneg P u _ N j
  | succ s => exact mse_le_maxMse P u _ (Nat.succ_pos s) hm j

private lemma tendsto_zero_of_nonneg_of_le_pow {f : ℕ → ℝ} (M r : ℝ) (hnn : ∀ k, 0 ≤ f k)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hle : ∀ k, 1 ≤ k → f k ≤ M * r ^ (k - 1)) :
    Tendsto f atTop (𝓝 0) := by
  have hsub : Tendsto (fun k : ℕ ↦ k - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun m ↦ ⟨m + 1, fun k hk ↦ by omega⟩
  have hpow : Tendsto (fun k : ℕ ↦ M * r ^ (k - 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      tendsto_const_nhds.mul ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp hsub)
  exact squeeze_zero' (Eventually.of_forall hnn) (eventually_atTop.mpr ⟨1, hle⟩) hpow

private lemma sup'_Icc_integral_sq_nonneg {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [SeminormedAddCommGroup E] {N : ℕ} (hN : 1 ≤ N) (f : ℕ → Ω → E) :
    0 ≤ (Finset.Icc 1 N).sup' (Finset.nonempty_Icc.mpr hN) fun n ↦ ∫ ω, ‖f n ω‖ ^ 2 ∂P :=
  le_trans (integral_nonneg fun _ ↦ sq_nonneg _)
    (Finset.le_sup' (fun n ↦ ∫ ω, ‖f n ω‖ ^ 2 ∂P) (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩))

private lemma charRoot_sr24_nonneg {rule : SamplingRule} {d : ℕ} {C₁ L_G ΔT : ℝ} {p : ℕ}
    (hΔT : 0 < ΔT) (hB : spararealConstB L_G ΔT < 1) :
    0 ≤ charRoot ((spararealConstA C₁ ΔT p + sr24ConstLambda1 rule d C₁ L_G ΔT p) /
      (1 - spararealConstB L_G ΔT))
      (sr24ConstLambda2 rule d C₁ L_G ΔT p / (1 - spararealConstB L_G ΔT)) :=
  charRoot_nonneg
    (div_nonneg (add_nonneg (spararealConstA_nonneg C₁ hΔT p)
      (sr24ConstLambda1_nonneg rule d C₁ L_G hΔT p)) (sub_pos.mpr hB).le)
    (div_nonneg (sr24ConstLambda2_nonneg rule d C₁ L_G hΔT p) (sub_pos.mpr hB).le)

private lemma charRoot_sr13_nonneg {rule : SamplingRule} {d : ℕ} {C₁ L_G L_F ΔT : ℝ} {p : ℕ}
    (hΔT : 0 < ΔT) (hB : spararealConstB L_G ΔT < 1) :
    0 ≤ charRoot ((spararealConstA C₁ ΔT p + sr13ConstLambda1 rule d C₁ L_G ΔT p +
      sr13ConstLambda3 C₁ ΔT p) / (1 - spararealConstB L_G ΔT))
      (sr13ConstLambda2 rule d C₁ L_G L_F ΔT p / (1 - spararealConstB L_G ΔT)) :=
  charRoot_nonneg
    (div_nonneg (add_nonneg (add_nonneg (spararealConstA_nonneg C₁ hΔT p)
      (sr13ConstLambda1_nonneg rule d C₁ L_G hΔT p)) (sr13ConstLambda3_nonneg C₁ hΔT p))
      (sub_pos.mpr hB).le)
    (div_nonneg (sr13ConstLambda2_nonneg rule d C₁ L_G L_F hΔT p) (sub_pos.mpr hB).le)

end PerturbationHelpers

section PerturbationContraction

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {rule : SamplingRule} {G F : (Fin d → ℝ) → (Fin d → ℝ)} {u₀ : Fin d → ℝ} {N : ℕ}
  {u : ℕ → Fin d → ℝ} {raw : ℕ → ℕ → Ω → Fin d → ℝ} {C₁ L_G ΔT : ℝ} {p : ℕ}

/-- Geometric contraction bound for the state-dependent perturbation second moment under rules
`2` and `4` when $B < 1$, for all $1 \le k$ and $1 \le n \le N$. -/
theorem integral_norm_sampledPerturbation_sq_le_pow_of_rule24
    (hr : rule = .rule2 ∨ rule = .rule4) (hu₀ : u 0 = u₀) (hu : IsExactFlowOn F N u)
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p) (hLipG : HasPropagatorLipschitz G L_G)
    (hDraws : HasIndependentSamplingDraws P rule raw) (hB : spararealConstB L_G ΔT < 1)
    {k n : ℕ} (hk : 1 ≤ k) (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    let U := spararealSamplingIter rule G F u₀ raw
    let r := charRoot ((spararealConstA C₁ ΔT p + sr24ConstLambda1 rule d C₁ L_G ΔT p) /
      (1 - spararealConstB L_G ΔT))
      (sr24ConstLambda2 rule d C₁ L_G ΔT p / (1 - spararealConstB L_G ΔT))
    (∫ ω, ‖sampledPerturbation G F (U k n ω) (sampledAlpha rule G F (U (k - 1) (n - 1) ω)
      (U k (n - 1) ω) (U k n ω) (raw k n ω))‖ ^ 2 ∂P) ≤
      (sr24RawLambda1 rule d C₁ L_G ΔT p * r + sr24RawLambda2 rule d C₁ L_G ΔT p) *
        maxMse P u U N 0 * r ^ (k - 1) := by
  intro U r
  have hΔT : 0 < ΔT := hDefect.step_pos
  have hr_eq : r = (spararealConstA C₁ ΔT p + sr24ConstLambda1 rule d C₁ L_G ΔT p +
      Real.sqrt ((spararealConstA C₁ ΔT p + sr24ConstLambda1 rule d C₁ L_G ΔT p) ^ 2 +
        4 * sr24ConstLambda2 rule d C₁ L_G ΔT p * (1 - spararealConstB L_G ΔT))) /
      (2 * (1 - spararealConstB L_G ΔT)) :=
    charRoot_div_one_sub _ (sr24ConstLambda2_nonneg rule d C₁ L_G hΔT p) hB
  have hpow : r ^ k = r * r ^ (k - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  have hk_max : maxMse P u U N k ≤ maxMse P u U N 0 * (r * r ^ (k - 1)) := by
    have hlin := linear_bound_rule24 hr hu₀ hu hDefect hLipG hDraws hB k
    rwa [← hr_eq, hpow] at hlin
  have hk1_max : maxMse P u U N (k - 1) ≤ maxMse P u U N 0 * r ^ (k - 1) := by
    have hlin := linear_bound_rule24 hr hu₀ hu hDefect hLipG hDraws hB (k - 1)
    rwa [← hr_eq] at hlin
  have hbase := integral_norm_sampledPerturbation_sq_le_of_rule24 hr u₀ u hDefect hLipG hDraws k n
  have hn_sub : n - 1 ≤ N := by omega
  have hm1 := (mse_le_maxMse_of_le P rule G F hu₀ hu raw hn_sub k).trans hk_max
  have hm2 := (mse_le_maxMse_of_le P rule G F hu₀ hu raw hn_sub (k - 1)).trans hk1_max
  have hL1 := sr24RawLambda1_nonneg rule d C₁ L_G hΔT p
  have hL2 := sr24RawLambda2_nonneg rule d C₁ L_G hΔT p
  refine hbase.trans ((add_le_add (mul_le_mul_of_nonneg_left hm1 hL1)
    (mul_le_mul_of_nonneg_left hm2 hL2)).trans_eq ?_)
  ring

/-- Vanishing of the state-dependent perturbation second moment as $k \to \infty$ for rules `2`
and `4` when $B < 1$ and the characteristic root satisfies $r < 1$. -/
theorem tendsto_sampledPerturbation_sq_atTop_zero_of_rule24
    (hr : rule = .rule2 ∨ rule = .rule4) (hu₀ : u 0 = u₀) (hu : IsExactFlowOn F N u)
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p) (hLipG : HasPropagatorLipschitz G L_G)
    (hDraws : HasIndependentSamplingDraws P rule raw) (hB : spararealConstB L_G ΔT < 1)
    (hr_lt : charRoot ((spararealConstA C₁ ΔT p + sr24ConstLambda1 rule d C₁ L_G ΔT p) /
        (1 - spararealConstB L_G ΔT))
      (sr24ConstLambda2 rule d C₁ L_G ΔT p / (1 - spararealConstB L_G ΔT)) < 1)
    {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    let U := spararealSamplingIter rule G F u₀ raw
    Tendsto (fun k ↦ ∫ ω, ‖sampledPerturbation G F (U k n ω)
      (sampledAlpha rule G F (U (k - 1) (n - 1) ω) (U k (n - 1) ω)
        (U k n ω) (raw k n ω))‖ ^ 2 ∂P) atTop (𝓝 0) :=
  let U := spararealSamplingIter rule G F u₀ raw
  let r := charRoot ((spararealConstA C₁ ΔT p + sr24ConstLambda1 rule d C₁ L_G ΔT p) /
    (1 - spararealConstB L_G ΔT))
    (sr24ConstLambda2 rule d C₁ L_G ΔT p / (1 - spararealConstB L_G ΔT))
  tendsto_zero_of_nonneg_of_le_pow
    ((sr24RawLambda1 rule d C₁ L_G ΔT p * r + sr24RawLambda2 rule d C₁ L_G ΔT p) *
      maxMse P u U N 0) r (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (charRoot_sr24_nonneg hDefect.step_pos hB) hr_lt
    (fun _ hk ↦ integral_norm_sampledPerturbation_sq_le_pow_of_rule24
      hr hu₀ hu hDefect hLipG hDraws hB hk hn1 hnN)

/-- Geometric contraction bound for the largest (over $1 \le n \le N$) perturbation second moment
under sampling rules `2` and `4` when $B < 1$ and $1 \le N$. -/
theorem sup_sampledPerturbation_sq_le_pow_of_rule24
    (hr : rule = .rule2 ∨ rule = .rule4) (hN : 1 ≤ N) (hu₀ : u 0 = u₀)
    (hu : IsExactFlowOn F N u) (hDefect : HasCoarseDefectBound G F C₁ ΔT p)
    (hLipG : HasPropagatorLipschitz G L_G) (hDraws : HasIndependentSamplingDraws P rule raw)
    (hB : spararealConstB L_G ΔT < 1) {k : ℕ} (hk : 1 ≤ k) :
    let U := spararealSamplingIter rule G F u₀ raw
    let r := charRoot ((spararealConstA C₁ ΔT p + sr24ConstLambda1 rule d C₁ L_G ΔT p) /
      (1 - spararealConstB L_G ΔT))
      (sr24ConstLambda2 rule d C₁ L_G ΔT p / (1 - spararealConstB L_G ΔT))
    (Finset.Icc 1 N).sup' (Finset.nonempty_Icc.mpr hN) (fun n ↦ ∫ ω, ‖sampledPerturbation G F
      (U k n ω) (sampledAlpha rule G F (U (k - 1) (n - 1) ω) (U k (n - 1) ω)
        (U k n ω) (raw k n ω))‖ ^ 2 ∂P) ≤
      (sr24RawLambda1 rule d C₁ L_G ΔT p * r + sr24RawLambda2 rule d C₁ L_G ΔT p) *
        maxMse P u U N 0 * r ^ (k - 1) :=
  Finset.sup'_le _ _ fun _ hn ↦
    integral_norm_sampledPerturbation_sq_le_pow_of_rule24 hr hu₀ hu hDefect hLipG hDraws hB hk
      (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2

/-- Vanishing of the largest perturbation second moment over $1 \le n \le N$ as $k \to \infty$ for
sampling rules `2` and `4` when $1 \le N$, $B < 1$, and the characteristic root satisfies
$r < 1$. -/
theorem tendsto_sup_sampledPerturbation_sq_atTop_zero_of_rule24
    (hr : rule = .rule2 ∨ rule = .rule4) (hN : 1 ≤ N) (hu₀ : u 0 = u₀)
    (hu : IsExactFlowOn F N u) (hDefect : HasCoarseDefectBound G F C₁ ΔT p)
    (hLipG : HasPropagatorLipschitz G L_G) (hDraws : HasIndependentSamplingDraws P rule raw)
    (hB : spararealConstB L_G ΔT < 1)
    (hr_lt : charRoot ((spararealConstA C₁ ΔT p + sr24ConstLambda1 rule d C₁ L_G ΔT p) /
        (1 - spararealConstB L_G ΔT))
      (sr24ConstLambda2 rule d C₁ L_G ΔT p / (1 - spararealConstB L_G ΔT)) < 1) :
    let U := spararealSamplingIter rule G F u₀ raw
    Tendsto (fun k ↦ (Finset.Icc 1 N).sup' (Finset.nonempty_Icc.mpr hN) fun n ↦
      ∫ ω, ‖sampledPerturbation G F (U k n ω)
        (sampledAlpha rule G F (U (k - 1) (n - 1) ω) (U k (n - 1) ω)
          (U k n ω) (raw k n ω))‖ ^ 2 ∂P) atTop (𝓝 0) :=
  let U := spararealSamplingIter rule G F u₀ raw
  let r := charRoot ((spararealConstA C₁ ΔT p + sr24ConstLambda1 rule d C₁ L_G ΔT p) /
    (1 - spararealConstB L_G ΔT))
    (sr24ConstLambda2 rule d C₁ L_G ΔT p / (1 - spararealConstB L_G ΔT))
  tendsto_zero_of_nonneg_of_le_pow
    ((sr24RawLambda1 rule d C₁ L_G ΔT p * r + sr24RawLambda2 rule d C₁ L_G ΔT p) *
      maxMse P u U N 0) r (fun k ↦ sup'_Icc_integral_sq_nonneg hN fun n ω ↦
        sampledPerturbation G F (U k n ω) (sampledAlpha rule G F (U (k - 1) (n - 1) ω)
          (U k (n - 1) ω) (U k n ω) (raw k n ω)))
    (charRoot_sr24_nonneg hDefect.step_pos hB) hr_lt
    (fun _ hk ↦ sup_sampledPerturbation_sq_le_pow_of_rule24
      hr hN hu₀ hu hDefect hLipG hDraws hB hk)

/-- Geometric contraction bound for the state-dependent perturbation second moment under rules
`1` and `3` when $B < 1$, for all $1 \le k$ and $1 \le n \le N$. -/
theorem integral_norm_sampledPerturbation_sq_le_pow_of_rule13
    (hr : rule = .rule1 ∨ rule = .rule3) (hu₀ : u 0 = u₀) (hu : IsExactFlowOn F N u)
    {L_F : ℝ} (hDefect : HasCoarseDefectBound G F C₁ ΔT p) (hLipG : HasPropagatorLipschitz G L_G)
    (hLipF : HasPropagatorLipschitz F L_F) (hDraws : HasIndependentSamplingDraws P rule raw)
    (hB : spararealConstB L_G ΔT < 1) {k n : ℕ} (hk : 1 ≤ k) (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    let U := spararealSamplingIter rule G F u₀ raw
    let r := charRoot ((spararealConstA C₁ ΔT p + sr13ConstLambda1 rule d C₁ L_G ΔT p +
      sr13ConstLambda3 C₁ ΔT p) / (1 - spararealConstB L_G ΔT))
      (sr13ConstLambda2 rule d C₁ L_G L_F ΔT p / (1 - spararealConstB L_G ΔT))
    (∫ ω, ‖sampledPerturbation G F (U k n ω) (sampledAlpha rule G F (U (k - 1) (n - 1) ω)
      (U k (n - 1) ω) (U k n ω) (raw k n ω))‖ ^ 2 ∂P) ≤
      ((sr13RawLambda1 rule d C₁ L_G ΔT p + sr13RawLambda3 C₁ ΔT p) * r +
        sr13RawLambda2 rule d C₁ L_G L_F ΔT p) * maxMse P u U N 0 * r ^ (k - 1) := by
  intro U r
  have hΔT : 0 < ΔT := hDefect.step_pos
  have hr_eq : r = (spararealConstA C₁ ΔT p + sr13ConstLambda1 rule d C₁ L_G ΔT p +
      sr13ConstLambda3 C₁ ΔT p +
      Real.sqrt ((spararealConstA C₁ ΔT p + sr13ConstLambda1 rule d C₁ L_G ΔT p +
        sr13ConstLambda3 C₁ ΔT p) ^ 2 +
        4 * sr13ConstLambda2 rule d C₁ L_G L_F ΔT p * (1 - spararealConstB L_G ΔT))) /
      (2 * (1 - spararealConstB L_G ΔT)) :=
    charRoot_div_one_sub _ (sr13ConstLambda2_nonneg rule d C₁ L_G L_F hΔT p) hB
  have hpow : r ^ k = r * r ^ (k - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  have hk_max : maxMse P u U N k ≤ maxMse P u U N 0 * (r * r ^ (k - 1)) := by
    have hlin := linear_bound_rule13 hr hu₀ hu hDefect hLipG hLipF hDraws hB k
    rwa [← hr_eq, hpow] at hlin
  have hk1_max : maxMse P u U N (k - 1) ≤ maxMse P u U N 0 * r ^ (k - 1) := by
    have hlin := linear_bound_rule13 hr hu₀ hu hDefect hLipG hLipF hDraws hB (k - 1)
    rwa [← hr_eq] at hlin
  have hbase := integral_norm_sampledPerturbation_sq_le_of_rule13
    hr u₀ hu hDefect hLipG hLipF hDraws k hn1 hnN
  have hn_sub : n - 1 ≤ N := (Nat.sub_le n 1).trans hnN
  have hm1 := (mse_le_maxMse_of_le P rule G F hu₀ hu raw hn_sub k).trans hk_max
  have hm2 := (mse_le_maxMse_of_le P rule G F hu₀ hu raw hn_sub (k - 1)).trans hk1_max
  have hm3 := (mse_le_maxMse P u U hn1 hnN k).trans hk_max
  have hL1 := sr13RawLambda1_nonneg rule d C₁ L_G hΔT p
  have hL2 := sr13RawLambda2_nonneg rule d C₁ L_G L_F hΔT p
  have hL3 := sr13RawLambda3_nonneg C₁ hΔT p
  refine hbase.trans ((add_le_add (add_le_add (mul_le_mul_of_nonneg_left hm1 hL1)
    (mul_le_mul_of_nonneg_left hm2 hL2)) (mul_le_mul_of_nonneg_left hm3 hL3)).trans_eq ?_)
  ring

/-- Vanishing of the state-dependent perturbation second moment as $k \to \infty$ for rules `1`
and `3` when $B < 1$ and the characteristic root satisfies $r < 1$. -/
theorem tendsto_sampledPerturbation_sq_atTop_zero_of_rule13
    (hr : rule = .rule1 ∨ rule = .rule3) (hu₀ : u 0 = u₀) (hu : IsExactFlowOn F N u)
    {L_F : ℝ} (hDefect : HasCoarseDefectBound G F C₁ ΔT p) (hLipG : HasPropagatorLipschitz G L_G)
    (hLipF : HasPropagatorLipschitz F L_F) (hDraws : HasIndependentSamplingDraws P rule raw)
    (hB : spararealConstB L_G ΔT < 1)
    (hr_lt : charRoot ((spararealConstA C₁ ΔT p + sr13ConstLambda1 rule d C₁ L_G ΔT p +
        sr13ConstLambda3 C₁ ΔT p) / (1 - spararealConstB L_G ΔT))
      (sr13ConstLambda2 rule d C₁ L_G L_F ΔT p / (1 - spararealConstB L_G ΔT)) < 1)
    {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    let U := spararealSamplingIter rule G F u₀ raw
    Tendsto (fun k ↦ ∫ ω, ‖sampledPerturbation G F (U k n ω)
      (sampledAlpha rule G F (U (k - 1) (n - 1) ω) (U k (n - 1) ω)
        (U k n ω) (raw k n ω))‖ ^ 2 ∂P) atTop (𝓝 0) :=
  let U := spararealSamplingIter rule G F u₀ raw
  let r := charRoot ((spararealConstA C₁ ΔT p + sr13ConstLambda1 rule d C₁ L_G ΔT p +
    sr13ConstLambda3 C₁ ΔT p) / (1 - spararealConstB L_G ΔT))
    (sr13ConstLambda2 rule d C₁ L_G L_F ΔT p / (1 - spararealConstB L_G ΔT))
  tendsto_zero_of_nonneg_of_le_pow
    (((sr13RawLambda1 rule d C₁ L_G ΔT p + sr13RawLambda3 C₁ ΔT p) * r +
      sr13RawLambda2 rule d C₁ L_G L_F ΔT p) * maxMse P u U N 0) r
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (charRoot_sr13_nonneg hDefect.step_pos hB) hr_lt
    (fun _ hk ↦ integral_norm_sampledPerturbation_sq_le_pow_of_rule13
      hr hu₀ hu hDefect hLipG hLipF hDraws hB hk hn1 hnN)

/-- Geometric contraction bound for the largest (over $1 \le n \le N$) perturbation second moment
under sampling rules `1` and `3` when $B < 1$ and $1 \le N$. -/
theorem sup_sampledPerturbation_sq_le_pow_of_rule13
    (hr : rule = .rule1 ∨ rule = .rule3) (hN : 1 ≤ N) (hu₀ : u 0 = u₀)
    (hu : IsExactFlowOn F N u) {L_F : ℝ} (hDefect : HasCoarseDefectBound G F C₁ ΔT p)
    (hLipG : HasPropagatorLipschitz G L_G) (hLipF : HasPropagatorLipschitz F L_F)
    (hDraws : HasIndependentSamplingDraws P rule raw) (hB : spararealConstB L_G ΔT < 1)
    {k : ℕ} (hk : 1 ≤ k) :
    let U := spararealSamplingIter rule G F u₀ raw
    let r := charRoot ((spararealConstA C₁ ΔT p + sr13ConstLambda1 rule d C₁ L_G ΔT p +
      sr13ConstLambda3 C₁ ΔT p) / (1 - spararealConstB L_G ΔT))
      (sr13ConstLambda2 rule d C₁ L_G L_F ΔT p / (1 - spararealConstB L_G ΔT))
    (Finset.Icc 1 N).sup' (Finset.nonempty_Icc.mpr hN) (fun n ↦ ∫ ω, ‖sampledPerturbation G F
      (U k n ω) (sampledAlpha rule G F (U (k - 1) (n - 1) ω) (U k (n - 1) ω)
        (U k n ω) (raw k n ω))‖ ^ 2 ∂P) ≤
      ((sr13RawLambda1 rule d C₁ L_G ΔT p + sr13RawLambda3 C₁ ΔT p) * r +
        sr13RawLambda2 rule d C₁ L_G L_F ΔT p) * maxMse P u U N 0 * r ^ (k - 1) :=
  Finset.sup'_le _ _ fun _ hn ↦
    integral_norm_sampledPerturbation_sq_le_pow_of_rule13 hr hu₀ hu hDefect hLipG hLipF hDraws hB
      hk (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2

/-- Vanishing of the largest perturbation second moment over $1 \le n \le N$ as $k \to \infty$ for
sampling rules `1` and `3` when $1 \le N$, $B < 1$, and the characteristic root satisfies
$r < 1$. -/
theorem tendsto_sup_sampledPerturbation_sq_atTop_zero_of_rule13
    (hr : rule = .rule1 ∨ rule = .rule3) (hN : 1 ≤ N) (hu₀ : u 0 = u₀)
    (hu : IsExactFlowOn F N u) {L_F : ℝ} (hDefect : HasCoarseDefectBound G F C₁ ΔT p)
    (hLipG : HasPropagatorLipschitz G L_G) (hLipF : HasPropagatorLipschitz F L_F)
    (hDraws : HasIndependentSamplingDraws P rule raw) (hB : spararealConstB L_G ΔT < 1)
    (hr_lt : charRoot ((spararealConstA C₁ ΔT p + sr13ConstLambda1 rule d C₁ L_G ΔT p +
        sr13ConstLambda3 C₁ ΔT p) / (1 - spararealConstB L_G ΔT))
      (sr13ConstLambda2 rule d C₁ L_G L_F ΔT p / (1 - spararealConstB L_G ΔT)) < 1) :
    let U := spararealSamplingIter rule G F u₀ raw
    Tendsto (fun k ↦ (Finset.Icc 1 N).sup' (Finset.nonempty_Icc.mpr hN) fun n ↦
      ∫ ω, ‖sampledPerturbation G F (U k n ω)
        (sampledAlpha rule G F (U (k - 1) (n - 1) ω) (U k (n - 1) ω)
          (U k n ω) (raw k n ω))‖ ^ 2 ∂P) atTop (𝓝 0) :=
  let U := spararealSamplingIter rule G F u₀ raw
  let r := charRoot ((spararealConstA C₁ ΔT p + sr13ConstLambda1 rule d C₁ L_G ΔT p +
    sr13ConstLambda3 C₁ ΔT p) / (1 - spararealConstB L_G ΔT))
    (sr13ConstLambda2 rule d C₁ L_G L_F ΔT p / (1 - spararealConstB L_G ΔT))
  tendsto_zero_of_nonneg_of_le_pow
    (((sr13RawLambda1 rule d C₁ L_G ΔT p + sr13RawLambda3 C₁ ΔT p) * r +
      sr13RawLambda2 rule d C₁ L_G L_F ΔT p) * maxMse P u U N 0) r
    (fun k ↦ sup'_Icc_integral_sq_nonneg hN fun n ω ↦
      sampledPerturbation G F (U k n ω) (sampledAlpha rule G F (U (k - 1) (n - 1) ω)
        (U k (n - 1) ω) (U k n ω) (raw k n ω)))
    (charRoot_sr13_nonneg hDefect.step_pos hB) hr_lt
    (fun _ hk ↦ sup_sampledPerturbation_sq_le_pow_of_rule13
      hr hN hu₀ hu hDefect hLipG hLipF hDraws hB hk)

end PerturbationContraction

/-! ### 2. Section 5.1 Linear ODE Systems under State-Dependent Sampling Rules -/

section LinearODESampling

private lemma linearODESolution_meshNode_zero {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (u₀ : Fin d → ℝ) (ΔT : ℝ) : linearODESolution Q u₀ (meshNode 0 ΔT 0) = u₀ := by
  rw [meshNode_zero, linearODESolution_zero]

private lemma witness_pos_maxMse_of_const {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N : ℕ} (hN : 1 ≤ N) (u : ℕ → Fin d → ℝ)
    (U : ℕ → ℕ → Ω → Fin d → ℝ) (v : Fin d → ℝ) (hU : ∀ ω, U 0 1 ω = v)
    (hpos : 0 < ‖u 1 - v‖ ^ 2) : 0 < maxMse P u U N 0 := by
  have hmse1 : mse P u U 0 1 = ‖u 1 - v‖ ^ 2 := by
    rw [mse_def]
    simp_rw [hU]
    rw [integral_const, probReal_univ, one_smul]
  exact (hpos.trans_eq hmse1.symm).trans_le (mse_le_maxMse P u U le_rfl hN 0)

section LinearBounds

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {rule : SamplingRule}

/-- End-to-end linear maximal MSE bound for linear ODE systems $u'(t) = Q u(t)$ under sampling
rules `2` and `4` when $B < 1$. -/
theorem linearSystem_sampling_rule24_bound (hr : rule = .rule2 ∨ rule = .rule4)
    (Q : Matrix (Fin d) (Fin d) ℝ) (u₀ : Fin d → ℝ) {N : ℕ} {ΔT L_G : ℝ} (hΔT : 0 < ΔT)
    (hLG : 0 < L_G) (hNormG : ‖(Matrix.toLin' (1 + ΔT • Q)).toContinuousLinearMap‖ ≤ L_G)
    (hB : spararealConstB L_G ΔT < 1) {raw : ℕ → ℕ → Ω → Fin d → ℝ}
    (hDraws : HasIndependentSamplingDraws P rule raw) (k : ℕ) :
    let u := fun m ↦ linearODESolution Q u₀ (meshNode 0 ΔT m)
    let U := spararealSamplingIter rule (linearForwardEuler Q ΔT) (linearExactFlow Q ΔT) u₀ raw
    let C₁ := linearEulerDefectConst Q ΔT
    maxMse P u U N k ≤ maxMse P u U N 0 *
      ((spararealConstA C₁ ΔT 1 + sr24ConstLambda1 rule d C₁ L_G ΔT 1 +
          Real.sqrt ((spararealConstA C₁ ΔT 1 + sr24ConstLambda1 rule d C₁ L_G ΔT 1) ^ 2 +
            4 * sr24ConstLambda2 rule d C₁ L_G ΔT 1 * (1 - spararealConstB L_G ΔT))) /
        (2 * (1 - spararealConstB L_G ΔT))) ^ k :=
  linear_bound_rule24 hr (linearODESolution_meshNode_zero Q u₀ ΔT)
    (isExactFlowOn_linearODESolution Q u₀ ΔT N)
    (hasCoarseDefectBound_linearForwardEuler Q hΔT le_rfl)
    (hasPropagatorLipschitz_linearForwardEuler Q ΔT hLG hNormG) hDraws hB k

/-- End-to-end linear maximal MSE bound for linear ODE systems $u'(t) = Q u(t)$ under sampling
rules `1` and `3` when $B < 1$. -/
theorem linearSystem_sampling_rule13_bound (hr : rule = .rule1 ∨ rule = .rule3)
    (Q : Matrix (Fin d) (Fin d) ℝ) (u₀ : Fin d → ℝ) {N : ℕ} {ΔT L_G L_F : ℝ} (hΔT : 0 < ΔT)
    (hLG : 0 < L_G) (hLF : 0 < L_F)
    (hNormG : ‖(Matrix.toLin' (1 + ΔT • Q)).toContinuousLinearMap‖ ≤ L_G)
    (hNormF : ‖(Matrix.toLin' (NormedSpace.exp (ΔT • Q))).toContinuousLinearMap‖ ≤ L_F)
    (hB : spararealConstB L_G ΔT < 1) {raw : ℕ → ℕ → Ω → Fin d → ℝ}
    (hDraws : HasIndependentSamplingDraws P rule raw) (k : ℕ) :
    let u := fun m ↦ linearODESolution Q u₀ (meshNode 0 ΔT m)
    let U := spararealSamplingIter rule (linearForwardEuler Q ΔT) (linearExactFlow Q ΔT) u₀ raw
    let C₁ := linearEulerDefectConst Q ΔT
    maxMse P u U N k ≤ maxMse P u U N 0 *
      ((spararealConstA C₁ ΔT 1 + sr13ConstLambda1 rule d C₁ L_G ΔT 1 +
          sr13ConstLambda3 C₁ ΔT 1 + Real.sqrt ((spararealConstA C₁ ΔT 1 +
            sr13ConstLambda1 rule d C₁ L_G ΔT 1 + sr13ConstLambda3 C₁ ΔT 1) ^ 2 +
            4 * sr13ConstLambda2 rule d C₁ L_G L_F ΔT 1 * (1 - spararealConstB L_G ΔT))) /
        (2 * (1 - spararealConstB L_G ΔT))) ^ k :=
  linear_bound_rule13 hr (linearODESolution_meshNode_zero Q u₀ ΔT)
    (isExactFlowOn_linearODESolution Q u₀ ΔT N)
    (hasCoarseDefectBound_linearForwardEuler Q hΔT le_rfl)
    (hasPropagatorLipschitz_linearForwardEuler Q ΔT hLG hNormG)
    (hasPropagatorLipschitz_linearExactFlow Q ΔT hLF hNormF) hDraws hB k

/-- Unconditional numerical five-term majorization of slicewise MSE for linear ODE systems
$u'(t) = Q u(t)$ under sampling rules `2` and `4`, without any restriction on $B$. -/
theorem linearSystem_sampling_mse_le_fiveTermNumBound_rule24 (hr : rule = .rule2 ∨ rule = .rule4)
    (Q : Matrix (Fin d) (Fin d) ℝ) (u₀ : Fin d → ℝ) {N : ℕ} {ΔT L_G : ℝ} (hΔT : 0 < ΔT)
    (hLG : 0 < L_G) (hNormG : ‖(Matrix.toLin' (1 + ΔT • Q)).toContinuousLinearMap‖ ≤ L_G)
    {raw : ℕ → ℕ → Ω → Fin d → ℝ} (hDraws : HasIndependentSamplingDraws P rule raw)
    (k : ℕ) {n : ℕ} (hn : n ≤ N) :
    let u := fun m ↦ linearODESolution Q u₀ (meshNode 0 ΔT m)
    let U := spararealSamplingIter rule (linearForwardEuler Q ΔT) (linearExactFlow Q ΔT) u₀ raw
    let C₁ := linearEulerDefectConst Q ΔT
    mse P u U k n ≤
      fiveTermNumBound (mse P u U 0) (mse P u U 1) (spararealConstA C₁ ΔT 1)
        (spararealConstB L_G ΔT) (sr24ConstLambda1 rule d C₁ L_G ΔT 1)
        (sr24ConstLambda2 rule d C₁ L_G ΔT 1) k n :=
  mse_spararealSamplingIter_le_fiveTermNumBound_of_rule24 hr
    (linearODESolution_meshNode_zero Q u₀ ΔT) (isExactFlowOn_linearODESolution Q u₀ ΔT N)
    (hasCoarseDefectBound_linearForwardEuler Q hΔT le_rfl)
    (hasPropagatorLipschitz_linearForwardEuler Q ΔT hLG hNormG) hDraws k hn

/-- Unconditional numerical five-term majorization of slicewise MSE for linear ODE systems
$u'(t) = Q u(t)$ under sampling rules `1` and `3`, without any restriction on $B$. -/
theorem linearSystem_sampling_mse_le_fiveTermNumBound_rule13 (hr : rule = .rule1 ∨ rule = .rule3)
    (Q : Matrix (Fin d) (Fin d) ℝ) (u₀ : Fin d → ℝ) {N : ℕ} {ΔT L_G L_F : ℝ} (hΔT : 0 < ΔT)
    (hLG : 0 < L_G) (hLF : 0 < L_F)
    (hNormG : ‖(Matrix.toLin' (1 + ΔT • Q)).toContinuousLinearMap‖ ≤ L_G)
    (hNormF : ‖(Matrix.toLin' (NormedSpace.exp (ΔT • Q))).toContinuousLinearMap‖ ≤ L_F)
    {raw : ℕ → ℕ → Ω → Fin d → ℝ} (hDraws : HasIndependentSamplingDraws P rule raw)
    (k : ℕ) {n : ℕ} (hn : n ≤ N) :
    let u := fun m ↦ linearODESolution Q u₀ (meshNode 0 ΔT m)
    let U := spararealSamplingIter rule (linearForwardEuler Q ΔT) (linearExactFlow Q ΔT) u₀ raw
    let C₁ := linearEulerDefectConst Q ΔT
    mse P u U k n ≤
      fiveTermNumBound (mse P u U 0) (mse P u U 1)
        (spararealConstA C₁ ΔT 1 + sr13ConstLambda3 C₁ ΔT 1)
        (spararealConstB L_G ΔT) (sr13ConstLambda1 rule d C₁ L_G ΔT 1)
        (sr13ConstLambda2 rule d C₁ L_G L_F ΔT 1) k n :=
  mse_spararealSamplingIter_le_fiveTermNumBound_of_rule13 hr
    (linearODESolution_meshNode_zero Q u₀ ΔT) (isExactFlowOn_linearODESolution Q u₀ ΔT N)
    (hasCoarseDefectBound_linearForwardEuler Q hΔT le_rfl)
    (hasPropagatorLipschitz_linearForwardEuler Q ΔT hLG hNormG)
    (hasPropagatorLipschitz_linearExactFlow Q ΔT hLF hNormF) hDraws k hn

/-- Two-sided numerical-majorant sandwich for linear ODE systems $u'(t) = Q u(t)$ under rules `2`
and `4` when $B < 1$, for all $k \in \mathbb{N}$ and $1 \le n \le N$. -/
theorem linearSystem_sampling_fiveTerm_sandwich_rule24 (hr : rule = .rule2 ∨ rule = .rule4)
    (Q : Matrix (Fin d) (Fin d) ℝ) (u₀ : Fin d → ℝ) {N : ℕ} {ΔT L_G : ℝ} (hΔT : 0 < ΔT)
    (hLG : 0 < L_G) (hNormG : ‖(Matrix.toLin' (1 + ΔT • Q)).toContinuousLinearMap‖ ≤ L_G)
    (hB : spararealConstB L_G ΔT < 1) {raw : ℕ → ℕ → Ω → Fin d → ℝ}
    (hDraws : HasIndependentSamplingDraws P rule raw) (k : ℕ) {n : ℕ} (hn1 : 1 ≤ n)
    (hnN : n ≤ N) :
    let u := fun m ↦ linearODESolution Q u₀ (meshNode 0 ΔT m)
    let U := spararealSamplingIter rule (linearForwardEuler Q ΔT) (linearExactFlow Q ΔT) u₀ raw
    let C₁ := linearEulerDefectConst Q ΔT
    let E := fiveTermNumBound (mse P u U 0) (mse P u U 1) (spararealConstA C₁ ΔT 1)
      (spararealConstB L_G ΔT) (sr24ConstLambda1 rule d C₁ L_G ΔT 1)
      (sr24ConstLambda2 rule d C₁ L_G ΔT 1)
    mse P u U k n ≤ E k n ∧
      E k n ≤ maxMse P u U N 0 * charRoot
        ((spararealConstA C₁ ΔT 1 + sr24ConstLambda1 rule d C₁ L_G ΔT 1) /
          (1 - spararealConstB L_G ΔT))
        (sr24ConstLambda2 rule d C₁ L_G ΔT 1 / (1 - spararealConstB L_G ΔT)) ^ k := by
  intro u U C₁ E
  refine ⟨linearSystem_sampling_mse_le_fiveTermNumBound_rule24 hr Q u₀ hΔT hLG hNormG hDraws k hnN,
    ?_⟩
  have he1_max := maxMse_spararealSamplingIter_one_le (P := P) rule
    (linearODESolution_meshNode_zero Q u₀ ΔT) (isExactFlowOn_linearODESolution Q u₀ ΔT N)
    (hasCoarseDefectBound_linearForwardEuler Q hΔT le_rfl)
    (hasPropagatorLipschitz_linearForwardEuler Q ΔT hLG hNormG) hB raw
  exact fiveTermNumBound_le_pow_charRoot hB (spararealConstA_nonneg C₁ hΔT 1)
    (spararealConstB_nonneg L_G hΔT.le) (sr24ConstLambda1_nonneg rule d C₁ L_G hΔT 1)
    (sr24ConstLambda2_nonneg rule d C₁ L_G hΔT 1) (maxMse_nonneg P u U N 0)
    (fun m hm1 hmN ↦ mse_le_maxMse P u U hm1 hmN 0)
    (fun m hm1 hmN ↦ (mse_le_maxMse P u U hm1 hmN 1).trans he1_max) k hn1 hnN

/-- Two-sided numerical-majorant sandwich for linear ODE systems $u'(t) = Q u(t)$ under rules `1`
and `3` when $B < 1$, for all $k \in \mathbb{N}$ and $1 \le n \le N$. -/
theorem linearSystem_sampling_fiveTerm_sandwich_rule13 (hr : rule = .rule1 ∨ rule = .rule3)
    (Q : Matrix (Fin d) (Fin d) ℝ) (u₀ : Fin d → ℝ) {N : ℕ} {ΔT L_G L_F : ℝ} (hΔT : 0 < ΔT)
    (hLG : 0 < L_G) (hLF : 0 < L_F)
    (hNormG : ‖(Matrix.toLin' (1 + ΔT • Q)).toContinuousLinearMap‖ ≤ L_G)
    (hNormF : ‖(Matrix.toLin' (NormedSpace.exp (ΔT • Q))).toContinuousLinearMap‖ ≤ L_F)
    (hB : spararealConstB L_G ΔT < 1) {raw : ℕ → ℕ → Ω → Fin d → ℝ}
    (hDraws : HasIndependentSamplingDraws P rule raw) (k : ℕ) {n : ℕ} (hn1 : 1 ≤ n)
    (hnN : n ≤ N) :
    let u := fun m ↦ linearODESolution Q u₀ (meshNode 0 ΔT m)
    let U := spararealSamplingIter rule (linearForwardEuler Q ΔT) (linearExactFlow Q ΔT) u₀ raw
    let C₁ := linearEulerDefectConst Q ΔT
    let E := fiveTermNumBound (mse P u U 0) (mse P u U 1)
      (spararealConstA C₁ ΔT 1 + sr13ConstLambda3 C₁ ΔT 1) (spararealConstB L_G ΔT)
      (sr13ConstLambda1 rule d C₁ L_G ΔT 1) (sr13ConstLambda2 rule d C₁ L_G L_F ΔT 1)
    mse P u U k n ≤ E k n ∧
      E k n ≤ maxMse P u U N 0 * charRoot
        ((spararealConstA C₁ ΔT 1 + sr13ConstLambda3 C₁ ΔT 1 +
            sr13ConstLambda1 rule d C₁ L_G ΔT 1) / (1 - spararealConstB L_G ΔT))
        (sr13ConstLambda2 rule d C₁ L_G L_F ΔT 1 / (1 - spararealConstB L_G ΔT)) ^ k := by
  intro u U C₁ E
  refine ⟨linearSystem_sampling_mse_le_fiveTermNumBound_rule13 hr Q u₀ hΔT hLG hLF hNormG hNormF
    hDraws k hnN, ?_⟩
  have he1_max := maxMse_spararealSamplingIter_one_le (P := P) rule
    (linearODESolution_meshNode_zero Q u₀ ΔT) (isExactFlowOn_linearODESolution Q u₀ ΔT N)
    (hasCoarseDefectBound_linearForwardEuler Q hΔT le_rfl)
    (hasPropagatorLipschitz_linearForwardEuler Q ΔT hLG hNormG) hB raw
  have h1B : 0 < 1 - spararealConstB L_G ΔT := sub_pos.mpr hB
  have hA_le : spararealConstA C₁ ΔT 1 / (1 - spararealConstB L_G ΔT) ≤
      (spararealConstA C₁ ΔT 1 + sr13ConstLambda3 C₁ ΔT 1) / (1 - spararealConstB L_G ΔT) :=
    div_le_div_of_nonneg_right (le_add_of_nonneg_right (sr13ConstLambda3_nonneg C₁ hΔT 1)) h1B.le
  have he1_eff : ∀ m, 1 ≤ m → m ≤ N → mse P u U 1 m ≤
      ((spararealConstA C₁ ΔT 1 + sr13ConstLambda3 C₁ ΔT 1) / (1 - spararealConstB L_G ΔT)) *
        maxMse P u U N 0 := fun m hm1 hmN ↦
    ((mse_le_maxMse P u U hm1 hmN 1).trans he1_max).trans
      (mul_le_mul_of_nonneg_right hA_le (maxMse_nonneg P u U N 0))
  exact fiveTermNumBound_le_pow_charRoot hB
    (add_nonneg (spararealConstA_nonneg C₁ hΔT 1) (sr13ConstLambda3_nonneg C₁ hΔT 1))
    (spararealConstB_nonneg L_G hΔT.le) (sr13ConstLambda1_nonneg rule d C₁ L_G hΔT 1)
    (sr13ConstLambda2_nonneg rule d C₁ L_G L_F hΔT 1) (maxMse_nonneg P u U N 0)
    (fun m hm1 hmN ↦ mse_le_maxMse P u U hm1 hmN 0) he1_eff k hn1 hnN

end LinearBounds

/-- Exact scalar ($d = 1$) affine-defect identity for linear ODE systems:
`(linearExactFlow Q ΔT x - linearForwardEuler Q ΔT x) 0` is linear in `x 0`. -/
theorem linearExactFlow_sub_linearForwardEuler_dim_one (Q : Matrix (Fin 1) (Fin 1) ℝ)
    (ΔT : ℝ) (x : Fin 1 → ℝ) :
    (linearExactFlow Q ΔT x - linearForwardEuler Q ΔT x) 0 =
      (NormedSpace.exp (ΔT • Q) 0 0 - (1 + ΔT • Q) 0 0) * x 0 + 0 := by
  simp only [Pi.sub_apply, linearExactFlow_apply, linearForwardEuler_apply,
    Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  ring

/-- Scalar ($d = 1$) affine-defect linear maximal MSE bound for linear ODE systems $u'(t) = Q u(t)$
under rules `2` and `4` when $B < 1$, recovering the unmodified un-inflated two-term recurrence via
conditional centering. -/
theorem linearSystem_sampling_rule24_paper_dim_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {rule : SamplingRule}
    (hr : rule = .rule2 ∨ rule = .rule4) (Q : Matrix (Fin 1) (Fin 1) ℝ) (u₀ : Fin 1 → ℝ)
    {N : ℕ} {ΔT L_G : ℝ} (hΔT : 0 < ΔT) (hLG : 0 < L_G)
    (hNormG : ‖(Matrix.toLin' (1 + ΔT • Q)).toContinuousLinearMap‖ ≤ L_G)
    (hB : spararealConstB L_G ΔT < 1) {raw : ℕ → ℕ → Ω → Fin 1 → ℝ}
    (hDraws : HasIndependentSamplingDraws P rule raw) (k : ℕ) :
    let u := fun m ↦ linearODESolution Q u₀ (meshNode 0 ΔT m)
    let U := spararealSamplingIter rule (linearForwardEuler Q ΔT) (linearExactFlow Q ΔT) u₀ raw
    let C₁ := linearEulerDefectConst Q ΔT
    maxMse P u U N k ≤ maxMse P u U N 0 *
      ((spararealConstA C₁ ΔT 1 + C₁ ^ 2 * ΔT ^ 4 * L_G ^ 2 * (1 + ΔT⁻¹) +
          Real.sqrt ((spararealConstA C₁ ΔT 1 + C₁ ^ 2 * ΔT ^ 4 * L_G ^ 2 * (1 + ΔT⁻¹)) ^ 2 +
            4 * (C₁ ^ 2 * ΔT ^ 4 * L_G ^ 2 * (1 + ΔT)) * (1 - spararealConstB L_G ΔT))) /
        (2 * (1 - spararealConstB L_G ΔT))) ^ k :=
  linear_bound_rule24_paper_of_affine_defect_dim_one hr (linearODESolution_meshNode_zero Q u₀ ΔT)
    (isExactFlowOn_linearODESolution Q u₀ ΔT N)
    (hasCoarseDefectBound_linearForwardEuler Q hΔT le_rfl)
    (hasPropagatorLipschitz_linearForwardEuler Q ΔT hLG hNormG) hDraws
    ⟨NormedSpace.exp (ΔT • Q) 0 0 - (1 + ΔT • Q) 0 0, 0,
      linearExactFlow_sub_linearForwardEuler_dim_one Q ΔT⟩ hB k

private lemma matrix_exp_smul_one {d : ℕ} (c : ℝ) :
    NormedSpace.exp (c • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      Real.exp c • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hdiag : c • (1 : Matrix (Fin d) (Fin d) ℝ) = Matrix.diagonal (fun _ ↦ c) := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  have hdiag_exp : Real.exp c • (1 : Matrix (Fin d) (Fin d) ℝ) =
      Matrix.diagonal (fun _ ↦ Real.exp c) := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [hdiag, hdiag_exp, Matrix.exp_diagonal]
  congr 1; ext i; rw [Pi.exp_def, Real.exp_eq_exp_ℝ]

private lemma opNorm_smul_one_fin2 {c : ℝ} (hc : 0 ≤ c) :
    ‖(Matrix.toLin' (c • (1 : Matrix (Fin 2) (Fin 2) ℝ))).toContinuousLinearMap‖ = c := by
  have hclm : (Matrix.toLin' (c • (1 : Matrix (Fin 2) (Fin 2) ℝ))).toContinuousLinearMap =
      c • ContinuousLinearMap.id ℝ (Fin 2 → ℝ) := by ext x i; simp
  rw [hclm, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_of_nonneg hc]

/-- **Intended-domain joint-hypothesis witness for linear state-dependent SParareal**: for every
`rule : SamplingRule`, exhibits $Q = -2 I_2$, $u_0 = (1, -1)$, $N = 20$, and step size
$\Delta T = \mathrm{meshStep}\;0\;2\;20 = 1 / 10$ on `samplingDrawMeasure rule 2`, realizing all
hypotheses simultaneously alongside $B < 1$ and strict non-degeneracy `0 < maxMse P u U 20 0`. -/
theorem exists_witness_linearSystem_stateDependent (rule : SamplingRule) :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (u₀ : Fin 2 → ℝ) (u : ℕ → Fin 2 → ℝ)
      (C₁ L_G L_F : ℝ) (P : Measure (ℕ × ℕ → Fin 2 → ℝ))
      (raw : ℕ → ℕ → (ℕ × ℕ → Fin 2 → ℝ) → Fin 2 → ℝ),
      let ΔT := meshStep 0 2 20
      0 < C₁ ∧ 0 < L_G ∧ 0 < L_F ∧ u 0 = u₀ ∧
      IsExactFlowOn (linearExactFlow Q ΔT) 20 u ∧
      HasCoarseDefectBound (linearForwardEuler Q ΔT) (linearExactFlow Q ΔT) C₁ ΔT 1 ∧
      HasPropagatorLipschitz (linearForwardEuler Q ΔT) L_G ∧
      HasPropagatorLipschitz (linearExactFlow Q ΔT) L_F ∧
      IsProbabilityMeasure P ∧ HasIndependentSamplingDraws P rule raw ∧
      spararealConstB L_G ΔT < 1 ∧
      0 < maxMse P u (spararealSamplingIter rule (linearForwardEuler Q ΔT)
        (linearExactFlow Q ΔT) u₀ raw) 20 0 := by
  let ΔT : ℝ := meshStep 0 2 20
  have hΔT_eq : ΔT = 1 / 10 := meshStep_two_twenty.1
  have hΔT_pos : 0 < ΔT := by rw [hΔT_eq]; norm_num
  let Q : Matrix (Fin 2) (Fin 2) ℝ := (-2 : ℝ) • 1
  let u₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  let u : ℕ → Fin 2 → ℝ := fun m ↦ linearODESolution Q u₀ (meshNode 0 ΔT m)
  let C₁ : ℝ := linearEulerDefectConst Q ΔT
  let L_G : ℝ := 4 / 5
  let L_F : ℝ := Real.exp (-1 / 5)
  let P : Measure (ℕ × ℕ → Fin 2 → ℝ) := samplingDrawMeasure rule 2
  let raw : ℕ → ℕ → (ℕ × ℕ → Fin 2 → ℝ) → Fin 2 → ℝ := fun k n ω ↦ ω (k, n)
  have hG_mat : (1 : Matrix (Fin 2) (Fin 2) ℝ) + ΔT • Q = L_G • 1 := by
    ext i j; simp only [Q, L_G, hΔT_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hNormG : ‖(Matrix.toLin' (1 + ΔT • Q)).toContinuousLinearMap‖ ≤ L_G := by
    rw [hG_mat, opNorm_smul_one_fin2 (by norm_num [L_G])]
  have hΔTQ : ΔT • Q = (-1 / 5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hΔT_eq]; dsimp only [Q]; rw [smul_smul]; norm_num
  have hF_mat : NormedSpace.exp (ΔT • Q) = L_F • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hΔTQ, matrix_exp_smul_one]
  have hNormF : ‖(Matrix.toLin' (NormedSpace.exp (ΔT • Q))).toContinuousLinearMap‖ ≤ L_F := by
    rw [hF_mat, opNorm_smul_one_fin2 (Real.exp_pos _).le]
  refine ⟨Q, u₀, u, C₁, L_G, L_F, P, raw, linearEulerDefectConst_pos Q ΔT,
    by norm_num [L_G], Real.exp_pos _, linearODESolution_meshNode_zero Q u₀ ΔT,
    isExactFlowOn_linearODESolution Q u₀ ΔT 20,
    hasCoarseDefectBound_linearForwardEuler Q hΔT_pos le_rfl,
    hasPropagatorLipschitz_linearForwardEuler Q ΔT (by norm_num [L_G]) hNormG,
    hasPropagatorLipschitz_linearExactFlow Q ΔT (Real.exp_pos _) hNormF,
    inferInstance, hasIndependentSamplingDraws_eval rule 2, ?_, ?_⟩
  · rw [spararealConstB_def, meshStep_two_twenty.1]; norm_num [L_G]
  · let U := spararealSamplingIter rule (linearForwardEuler Q ΔT) (linearExactFlow Q ΔT) u₀ raw
    have hU01 : ∀ ω, U 0 1 ω = L_G • u₀ := fun ω ↦ by
      dsimp only [U]
      rw [spararealSamplingIter_zero_iter, seqTraj_succ, seqTraj_zero,
        linearForwardEuler_apply, hG_mat, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hu1 : u 1 = L_F • u₀ := by
      have hm1 : meshNode 0 ΔT 1 = ΔT := by simp [meshNode_def]
      dsimp only [u]; rw [hm1, linearODESolution_def, hF_mat, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hdiff0 : 0 < (u 1 0 - (L_G • u₀) 0) ^ 2 := by
      rw [hu1]; simp only [Pi.smul_apply, smul_eq_mul, u₀, ↓reduceIte, mul_one, L_F, L_G]
      have hexp : (4 / 5 : ℝ) < Real.exp (-1 / 5) := by
        linarith [Real.add_one_lt_exp (by norm_num : (-1 / 5 : ℝ) ≠ 0)]
      nlinarith
    have hnorm_pos : 0 < ‖u 1 - L_G • u₀‖ ^ 2 := by
      have h0 : |u 1 0 - (L_G • u₀) 0| ≤ ‖u 1 - L_G • u₀‖ := by
        simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (u 1 - L_G • u₀) 0
      exact hdiff0.trans_le (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2)
    exact witness_pos_maxMse_of_const P (by decide) u U (L_G • u₀) hU01 hnorm_pos

end LinearODESampling

/-! ### 3. Section 5.2 Scalar Nonlinear ODE Benchmark under State-Dependent Sampling Rules -/

section NonlinearScalarSampling

private lemma norm_fin_one (v : Fin 1 → ℝ) : ‖v‖ = |v 0| :=
  le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ by
    rw [Subsingleton.elim i 0, Real.norm_eq_abs])
    (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v 0)

/-- Vector-lifted exact solution of $u'(t) = \sqrt{u(t)^2 + 2}$, $u(-1) = 5$ on `Fin 1 → ℝ`. -/
def nonlinearScalarVecSol (t : ℝ) : Fin 1 → ℝ := fun _ ↦ nonlinearScalarSol t

lemma nonlinearScalarVecSol_def (t : ℝ) :
    nonlinearScalarVecSol t = fun _ ↦ nonlinearScalarSol t := by rfl

@[simp, grind =]
lemma nonlinearScalarVecSol_apply (t : ℝ) (i : Fin 1) :
    nonlinearScalarVecSol t i = nonlinearScalarSol t := by rfl

/-- Initial condition `nonlinearScalarVecSol (-1) = fun _ ↦ 5`. -/
@[simp, grind =]
theorem nonlinearScalarVecSol_neg_one : nonlinearScalarVecSol (-1) = fun _ ↦ 5 := by ext i; simp

/-- Vector-lifted exact time-$\Delta T$ propagator on `Fin 1 → ℝ` for the autonomous scalar ODE
$u'(t) = \sqrt{u(t)^2 + 2}$. -/
def nonlinearExactVecFlow (ΔT : ℝ) (u : Fin 1 → ℝ) : Fin 1 → ℝ :=
  fun _ ↦ nonlinearExactFlow ΔT (u 0)

lemma nonlinearExactVecFlow_def (ΔT : ℝ) :
    nonlinearExactVecFlow ΔT = fun u _ ↦ nonlinearExactFlow ΔT (u 0) := by rfl

@[simp, grind =]
lemma nonlinearExactVecFlow_apply (ΔT : ℝ) (u : Fin 1 → ℝ) (i : Fin 1) :
    nonlinearExactVecFlow ΔT u i = nonlinearExactFlow ΔT (u 0) := by rfl

/-- Vector-lifted forward Euler coarse propagator on `Fin 1 → ℝ` for the autonomous scalar ODE
$u'(t) = \sqrt{u(t)^2 + 2}$. -/
def nonlinearForwardEulerVec (ΔT : ℝ) (u : Fin 1 → ℝ) : Fin 1 → ℝ :=
  fun _ ↦ nonlinearForwardEuler ΔT (u 0)

lemma nonlinearForwardEulerVec_def (ΔT : ℝ) :
    nonlinearForwardEulerVec ΔT = fun u _ ↦ nonlinearForwardEuler ΔT (u 0) := by rfl

@[simp, grind =]
lemma nonlinearForwardEulerVec_apply (ΔT : ℝ) (u : Fin 1 → ℝ) (i : Fin 1) :
    nonlinearForwardEulerVec ΔT u i = nonlinearForwardEuler ΔT (u 0) := by rfl

/-- Sampling `nonlinearScalarVecSol` on $t_n = -1 + n \Delta T$ satisfies `IsExactFlowOn` for
`nonlinearExactVecFlow ΔT` over any horizon $N \in \mathbb{N}$. -/
theorem isExactFlowOn_nonlinearScalarVecSol (ΔT : ℝ) (N : ℕ) :
    IsExactFlowOn (nonlinearExactVecFlow ΔT) N
      (fun n ↦ nonlinearScalarVecSol (meshNode (-1) ΔT n)) := by
  rw [isExactFlowOn_iff]; intro n hn; ext i
  simp only [nonlinearScalarVecSol_apply, nonlinearExactVecFlow_apply]
  exact (isExactFlowOn_nonlinearScalarSol ΔT N).succ hn

/-- For every $\Delta T > 0$, `nonlinearForwardEulerVec ΔT` satisfies `HasPropagatorLipschitz` with
constant $1 + \Delta T$ on `Fin 1 → ℝ`. -/
theorem hasPropagatorLipschitz_nonlinearForwardEulerVec {ΔT : ℝ} (hΔT : 0 < ΔT) :
    HasPropagatorLipschitz (nonlinearForwardEulerVec ΔT) (1 + ΔT) := by
  have hLip := hasPropagatorLipschitz_nonlinearForwardEuler hΔT
  rw [hasPropagatorLipschitz_iff]
  refine ⟨hLip.pos, fun u v ↦ ?_⟩
  simpa only [norm_fin_one, Pi.sub_apply, nonlinearForwardEulerVec_apply, Real.norm_eq_abs] using
    hLip.norm_sub_le (u 0) (v 0)

/-- For every $\Delta T > 0$, `nonlinearExactVecFlow ΔT` satisfies `HasPropagatorLipschitz` with
constant $\exp(\Delta T)$ on `Fin 1 → ℝ`. -/
theorem hasPropagatorLipschitz_nonlinearExactVecFlow {ΔT : ℝ} (hΔT : 0 < ΔT) :
    HasPropagatorLipschitz (nonlinearExactVecFlow ΔT) (Real.exp ΔT) := by
  have hLip := hasPropagatorLipschitz_nonlinearExactFlow hΔT
  rw [hasPropagatorLipschitz_iff]
  refine ⟨hLip.pos, fun u v ↦ ?_⟩
  simpa only [norm_fin_one, Pi.sub_apply, nonlinearExactVecFlow_apply, Real.norm_eq_abs] using
    hLip.norm_sub_le (u 0) (v 0)

/-- Necessity of the $B > 1$ regime on `Fin 1 → ℝ`: for every $\Delta T > 0$ and every valid global
Lipschitz bound $L_G$ of `nonlinearForwardEulerVec ΔT`, `1 < spararealConstB L_G ΔT`. -/
theorem one_lt_spararealConstB_nonlinearForwardEulerVec {ΔT L_G : ℝ} (hΔT : 0 < ΔT)
    (hLip : HasPropagatorLipschitz (nonlinearForwardEulerVec ΔT) L_G) :
    1 < spararealConstB L_G ΔT := by
  have hLip_scalar : HasPropagatorLipschitz (nonlinearForwardEuler ΔT) L_G := by
    rw [hasPropagatorLipschitz_iff]; refine ⟨hLip.pos, fun x y ↦ ?_⟩
    simpa only [norm_fin_one, Pi.sub_apply, nonlinearForwardEulerVec_apply, Real.norm_eq_abs] using
      hLip.norm_sub_le (fun _ ↦ x) (fun _ ↦ y)
  exact (one_lt_lipschitz_nonlinearForwardEuler hΔT hLip_scalar).2

/-- Global order-$1$ coarse defect Lipschitz bound on `Fin 1 → ℝ` with $C_1 = \exp(\Delta T) / 2$
and $p = 1$ for every $\Delta T > 0$. -/
theorem hasCoarseDefectBound_nonlinearForwardEulerVec {ΔT : ℝ} (hΔT : 0 < ΔT) :
    HasCoarseDefectBound (nonlinearForwardEulerVec ΔT) (nonlinearExactVecFlow ΔT)
      (Real.exp ΔT / 2) ΔT 1 := by
  have hDef := hasCoarseDefectBound_nonlinearForwardEuler hΔT
  rw [hasCoarseDefectBound_iff]
  refine ⟨hDef.c₁_pos, hDef.step_pos, hDef.one_le_order, fun u v ↦ ?_⟩
  simpa only [norm_fin_one, Pi.sub_apply, nonlinearExactVecFlow_apply,
    nonlinearForwardEulerVec_apply, Real.norm_eq_abs] using hDef.norm_defect_sub_le (u 0) (v 0)

/-- Exact finite-step prefix convergence of state-dependent SParareal for the IVP
$u'(t) = \sqrt{u(t)^2 + 2}$, $u(-1) = 5$ across $n \le \min(k, N)$. -/
theorem mse_nonlinearScalarVec_sampling_eq_zero_of_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (rule : SamplingRule) (ΔT : ℝ) (N : ℕ)
    (raw : ℕ → ℕ → Ω → Fin 1 → ℝ) {k n : ℕ} (hnk : n ≤ k) (hnN : n ≤ N) :
    mse P (fun m ↦ nonlinearScalarVecSol (meshNode (-1) ΔT m))
      (spararealSamplingIter rule (nonlinearForwardEulerVec ΔT)
        (nonlinearExactVecFlow ΔT) (fun _ ↦ 5) raw) k n = 0 :=
  mse_spararealSamplingIter_eq_zero_of_le P rule
    (by rw [meshNode_zero, nonlinearScalarVecSol_neg_one])
    (isExactFlowOn_nonlinearScalarVecSol ΔT N) raw hnk hnN

section NonlinearConvergence

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {rule : SamplingRule} {N : ℕ} {ΔT : ℝ} {raw : ℕ → ℕ → Ω → Fin 1 → ℝ}

/-- Unconditional `fiveTermNumBound` majorization of state-dependent SParareal under rules `2` and
`4` for the IVP $u'(t) = \sqrt{u(t)^2 + 2}$, $u(-1) = 5$, valid for every step size $\Delta T > 0$
without requiring $B < 1$ (indeed `1 < spararealConstB (1 + ΔT) ΔT` holds for all
$\Delta T > 0$). -/
theorem mse_nonlinearScalarVec_le_fiveTermNumBound_of_rule24
    (hr : rule = .rule2 ∨ rule = .rule4) (hΔT : 0 < ΔT)
    (hDraws : HasIndependentSamplingDraws P rule raw) (k : ℕ) {n : ℕ} (hn : n ≤ N) :
    let u := fun m ↦ nonlinearScalarVecSol (meshNode (-1) ΔT m)
    let U := spararealSamplingIter rule (nonlinearForwardEulerVec ΔT)
      (nonlinearExactVecFlow ΔT) (fun _ ↦ 5) raw
    mse P u U k n ≤
      fiveTermNumBound (mse P u U 0) (mse P u U 1) (spararealConstA (Real.exp ΔT / 2) ΔT 1)
        (spararealConstB (1 + ΔT) ΔT)
        (sr24ConstLambda1 rule 1 (Real.exp ΔT / 2) (1 + ΔT) ΔT 1)
        (sr24ConstLambda2 rule 1 (Real.exp ΔT / 2) (1 + ΔT) ΔT 1) k n :=
  mse_spararealSamplingIter_le_fiveTermNumBound_of_rule24 hr
    (by rw [meshNode_zero, nonlinearScalarVecSol_neg_one])
    (isExactFlowOn_nonlinearScalarVecSol ΔT N)
    (hasCoarseDefectBound_nonlinearForwardEulerVec hΔT)
    (hasPropagatorLipschitz_nonlinearForwardEulerVec hΔT) hDraws k hn

/-- Unconditional `fiveTermNumBound` majorization of state-dependent SParareal under rules `1` and
`3` for the IVP $u'(t) = \sqrt{u(t)^2 + 2}$, $u(-1) = 5$, valid for every step size $\Delta T > 0$
without requiring $B < 1$ (indeed `1 < spararealConstB (1 + ΔT) ΔT` holds for all
$\Delta T > 0$). -/
theorem mse_nonlinearScalarVec_le_fiveTermNumBound_of_rule13
    (hr : rule = .rule1 ∨ rule = .rule3) (hΔT : 0 < ΔT)
    (hDraws : HasIndependentSamplingDraws P rule raw) (k : ℕ) {n : ℕ} (hn : n ≤ N) :
    let u := fun m ↦ nonlinearScalarVecSol (meshNode (-1) ΔT m)
    let U := spararealSamplingIter rule (nonlinearForwardEulerVec ΔT)
      (nonlinearExactVecFlow ΔT) (fun _ ↦ 5) raw
    mse P u U k n ≤
      fiveTermNumBound (mse P u U 0) (mse P u U 1)
        (spararealConstA (Real.exp ΔT / 2) ΔT 1 + sr13ConstLambda3 (Real.exp ΔT / 2) ΔT 1)
        (spararealConstB (1 + ΔT) ΔT)
        (sr13ConstLambda1 rule 1 (Real.exp ΔT / 2) (1 + ΔT) ΔT 1)
        (sr13ConstLambda2 rule 1 (Real.exp ΔT / 2) (1 + ΔT) (Real.exp ΔT) ΔT 1) k n :=
  mse_spararealSamplingIter_le_fiveTermNumBound_of_rule13 hr
    (by rw [meshNode_zero, nonlinearScalarVecSol_neg_one])
    (isExactFlowOn_nonlinearScalarVecSol ΔT N)
    (hasCoarseDefectBound_nonlinearForwardEulerVec hΔT)
    (hasPropagatorLipschitz_nonlinearForwardEulerVec hΔT)
    (hasPropagatorLipschitz_nonlinearExactVecFlow hΔT) hDraws k hn

end NonlinearConvergence

/-- **Active benchmark witness for nonlinear state-dependent SParareal**: for every
`rule : SamplingRule`, exhibits $N = 20$, $\Delta T = \mathrm{meshStep}(-1, 1, 20) = 1 / 10$, and
$u_0 = 5$ for $u'(t) = \sqrt{u(t)^2 + 2}$ on `samplingDrawMeasure rule 1`, realizing all
`fiveTermNumBound` hypotheses alongside $1 < B$ and strictly positive initial error
`0 < maxMse P u U 20 0`. -/
theorem exists_witness_nonlinearScalarVec_stateDependent (rule : SamplingRule) :
    ∃ (u₀ : Fin 1 → ℝ) (u : ℕ → Fin 1 → ℝ) (C₁ L_G L_F : ℝ)
      (P : Measure (ℕ × ℕ → Fin 1 → ℝ))
      (raw : ℕ → ℕ → (ℕ × ℕ → Fin 1 → ℝ) → Fin 1 → ℝ),
      let ΔT := meshStep (-1) 1 20
      0 < C₁ ∧ 0 < L_G ∧ 0 < L_F ∧ u 0 = u₀ ∧
      IsExactFlowOn (nonlinearExactVecFlow ΔT) 20 u ∧
      HasCoarseDefectBound (nonlinearForwardEulerVec ΔT) (nonlinearExactVecFlow ΔT) C₁ ΔT 1 ∧
      HasPropagatorLipschitz (nonlinearForwardEulerVec ΔT) L_G ∧
      HasPropagatorLipschitz (nonlinearExactVecFlow ΔT) L_F ∧
      1 < spararealConstB L_G ΔT ∧ IsProbabilityMeasure P ∧
      HasIndependentSamplingDraws P rule raw ∧
      0 < maxMse P u (spararealSamplingIter rule (nonlinearForwardEulerVec ΔT)
        (nonlinearExactVecFlow ΔT) u₀ raw) 20 0 := by
  let ΔT : ℝ := meshStep (-1) 1 20
  have hΔT_eq : ΔT = 1 / 10 := meshStep_neg_one_one_twenty
  have hΔT_pos : 0 < ΔT := by rw [hΔT_eq]; norm_num
  let u₀ : Fin 1 → ℝ := fun _ ↦ 5
  let u : ℕ → Fin 1 → ℝ := fun m ↦ nonlinearScalarVecSol (meshNode (-1) ΔT m)
  let C₁ : ℝ := Real.exp ΔT / 2
  let L_G : ℝ := 1 + ΔT
  let L_F : ℝ := Real.exp ΔT
  let P : Measure (ℕ × ℕ → Fin 1 → ℝ) := samplingDrawMeasure rule 1
  let raw : ℕ → ℕ → (ℕ × ℕ → Fin 1 → ℝ) → Fin 1 → ℝ := fun k n ω ↦ ω (k, n)
  have hLipG := hasPropagatorLipschitz_nonlinearForwardEulerVec hΔT_pos
  refine ⟨u₀, u, C₁, L_G, L_F, P, raw, div_pos (Real.exp_pos _) zero_lt_two,
    by linarith, Real.exp_pos _,
    by dsimp only [u, u₀]; rw [meshNode_zero, nonlinearScalarVecSol_neg_one],
    isExactFlowOn_nonlinearScalarVecSol ΔT 20,
    hasCoarseDefectBound_nonlinearForwardEulerVec hΔT_pos,
    hLipG, hasPropagatorLipschitz_nonlinearExactVecFlow hΔT_pos,
    one_lt_spararealConstB_nonlinearForwardEulerVec hΔT_pos hLipG,
    inferInstance, hasIndependentSamplingDraws_eval rule 1, ?_⟩
  let U := spararealSamplingIter rule (nonlinearForwardEulerVec ΔT)
    (nonlinearExactVecFlow ΔT) u₀ raw
  have hU01 : ∀ ω, U 0 1 ω = nonlinearForwardEulerVec ΔT u₀ := fun ω ↦ by
    dsimp only [U]; rw [spararealSamplingIter_zero_iter, seqTraj_succ, seqTraj_zero]
  have hdiff : nonlinearForwardEuler ΔT 5 < u 1 0 := by
    have hm1 : meshNode (-1) ΔT 1 = -1 + ΔT := by simp [meshNode_def]
    have hu1_eq : u 1 0 = Real.cosh ΔT * 5 + Real.sinh ΔT * nonlinearScalarField 5 := by
      dsimp only [u]
      rw [nonlinearScalarVecSol_apply, hm1, nonlinearScalarSol_eq_nonlinearExactFlow,
        show -1 + ΔT + 1 = ΔT by ring, nonlinearExactFlow_eq_cosh_mul_add_sinh_mul]
    have hcosh : 1 < Real.cosh ΔT := by
      have h1 : ΔT + 1 < Real.exp ΔT := Real.add_one_lt_exp hΔT_pos.ne'
      have h2 : -ΔT + 1 < Real.exp (-ΔT) := Real.add_one_lt_exp (neg_ne_zero.mpr hΔT_pos.ne')
      rw [Real.cosh_eq]; linarith
    have hsinh : ΔT ≤ Real.sinh ΔT := Real.self_le_sinh_iff.mpr hΔT_pos.le
    rw [hu1_eq, nonlinearForwardEuler_apply, ← nonlinearScalarField_apply]
    nlinarith [nonlinearScalarField_pos 5]
  have hnorm_pos : 0 < ‖u 1 - nonlinearForwardEulerVec ΔT u₀‖ ^ 2 := by
    rw [norm_fin_one, Pi.sub_apply, nonlinearForwardEulerVec_apply, sq_abs]; nlinarith
  exact witness_pos_maxMse_of_const P (by decide) u U (nonlinearForwardEulerVec ΔT u₀) hU01
    hnorm_pos

end NonlinearScalarSampling

end Papers.arxiv_2211_05496

end
