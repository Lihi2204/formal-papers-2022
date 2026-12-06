module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Xia, Peter W. Glynn, "Risk-Sensitive
   Markov Decision Processes with Long-Run CVaR Criterion", arXiv:2210.08740 (v1),
   https://arxiv.org/abs/2210.08740v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_08740.DifferenceAndBellman

/-!
# Mixed-Policy Sensitivity and Directional Derivatives of Long-Run CVaR

Formalizes the mixed-policy sensitivity analysis in Section 3 and the
Appendix of Li Xia and Peter W. Glynn, *"Risk-Sensitive Markov Decision Processes with Long-Run
CVaR Criterion"* (`arXiv:2210.08740v1`):

- Mixed policies $d^{\delta, d'} = (1 - \delta) d + \delta d'$ ($\delta \in [0, 1]$) and their
  long-run $\mathrm{CVaR}$ perturbation expansion.
- Continuity of the stationary state distribution $\pi^\delta$ and stationary state-action
  occupancy measure (`ProbabilityTheory.policyStateActionOccupancy`) at $\delta = 0$ via the
  shifted rank-one fundamental inverse $(I - P^\delta + \mathbf{1}\mathbf{1}^T)^{-1}$.
- Directional derivative of long-run $\mathrm{CVaR}$ with respect to $\delta$ at $\delta = 0^+$:
  both the exact single-quantile formula under the quantile-continuity condition
  $F^d(\mathrm{VaR}^d) > \alpha$ and the unconditional Danskin minimum directional derivative over
  all active Rockafellar–Uryasev minimizers $\mathbb{C}^*(d)$ when $F^d(\mathrm{VaR}^d) = \alpha$.

## Main declarations

- `Papers.arxiv_2210_08740.mixedPolicy`: mixed policy $d^{\delta, d'}$ between deterministic
  policies $d$ and $d'$.
- `Papers.arxiv_2210_08740.isStochasticMatrix_mixedPolicy`: row-stochasticity of
  `mixedPolicy d d' δ` for $\delta \in [0, 1]$.
- `Papers.arxiv_2210_08740.policyStationary_eq_sum_inv`,
  `Papers.arxiv_2210_08740.continuousWithinAt_policyStationary_mixedPolicy`,
  `Papers.arxiv_2210_08740.continuousWithinAt_policyStateActionOccupancy_mixedPolicy`,
  `Papers.arxiv_2210_08740.continuousWithinAt_pseudoCVaR_mixedPolicy`: shifted rank-one inverse
  formula and continuity of stationary state distributions, state-action occupancies, and
  pseudo-$\mathrm{CVaR}$ at $\delta = 0^+$.
- `Papers.arxiv_2210_08740.mixedPolicy_cvar_diff`: mixed-policy $\mathrm{CVaR}$ difference
  expansion.
- `Papers.arxiv_2210_08740.hasDerivWithinAt_mixedPolicy_pseudoCVaR`,
  `Papers.arxiv_2210_08740.exists_eventually_longRunVaR_eq_of_cdf_gt`,
  `Papers.arxiv_2210_08740.hasDerivWithinAt_mixedPolicy_longRunCVaR`,
  `Papers.arxiv_2210_08740.hasDerivWithinAt_mixedPolicy_longRunCVaR_general`: right-hand
  directional derivative of $\mathrm{CVaR}^{d^{\delta, d'}}$ at $\delta = 0^+$.

## Source correspondence

- Eq. (23) (`CVaR_MDP_v16.tex:705-711`): `mixedPolicy`, `mixedPolicy_cvar_diff`.
- Lemma 4 (`CVaR_MDP_v16.tex:718-728`) and Appendix (`CVaR_MDP_v16.tex:1523-1624`):
  `hasDerivWithinAt_mixedPolicy_pseudoCVaR`, `exists_eventually_longRunVaR_eq_of_cdf_gt`,
  `hasDerivWithinAt_mixedPolicy_longRunCVaR`, `hasDerivWithinAt_mixedPolicy_longRunCVaR_general`.

## Formalization notes

In Lemma 4 (`CVaR_MDP_v16.tex:718-728`; Appendix `CVaR_MDP_v16.tex:1590-1614`), the paper
assumes that $\mathrm{VaR}^{d^{\delta, d'}}$ varies continuously at $\delta = 0$ and that
$\mathbb{P}^\delta(C \ge \mathrm{VaR}^\delta) = 1 - \alpha$. For discrete cost distributions where
the stationary CDF hits $\alpha$ with equality at $\mathrm{VaR}^d$ ($F^d(\mathrm{VaR}^d) = \alpha$),
$\mathrm{VaR}^{d^{\delta, d'}}$ can jump discontinuously at $\delta = 0^+$, shifting the right-hand
derivative (`counterexample_lemma4_and_theorem5` and `counterexample_lemma4_deriv` in
`Witnesses.lean`). Under the quantile non-degeneracy hypothesis $F^d(\mathrm{VaR}^d) > \alpha$,
Lemma 4 holds verbatim (`hasDerivWithinAt_mixedPolicy_longRunCVaR`); in general, the
right-hand directional derivative equals the minimum over all active minimizers in `costRange c`
(`hasDerivWithinAt_mixedPolicy_longRunCVaR_general`).
-/

public section

namespace Papers.arxiv_2210_08740

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Matrix Topology

/-! ### 1. Mixed Policies and Continuity of Stationary Distributions -/

section MixedPolicies

/-- **Mixed policy** $d^{\delta, d'}$: adopts deterministic policy `d'`
with probability $\delta$ and deterministic policy `d` with probability $1 - \delta$. -/
noncomputable def mixedPolicy {S A : Type*} (d d' : S → A) (δ : ℝ) : Matrix S A ℝ :=
  Matrix.of fun s a ↦
    (1 - δ) * deterministicPolicyMatrix d s a + δ * deterministicPolicyMatrix d' s a

/-- Definitional equality for `Papers.arxiv_2210_08740.mixedPolicy`. -/
lemma mixedPolicy_def {S A : Type*} (d d' : S → A) (δ : ℝ) :
    mixedPolicy d d' δ = Matrix.of fun s a ↦
      (1 - δ) * deterministicPolicyMatrix d s a + δ * deterministicPolicyMatrix d' s a :=
  by rfl

/-- Entrywise evaluation of `Papers.arxiv_2210_08740.mixedPolicy`. -/
@[simp, grind =]
lemma mixedPolicy_apply {S A : Type*} (d d' : S → A) (δ : ℝ) (s : S) (a : A) :
    mixedPolicy d d' δ s a =
      (1 - δ) * deterministicPolicyMatrix d s a + δ * deterministicPolicyMatrix d' s a :=
  by rfl

/-- At $\delta = 0$, `mixedPolicy d d' 0` reduces to `deterministicPolicyMatrix d`. -/
@[simp]
lemma mixedPolicy_zero {S A : Type*} (d d' : S → A) :
    mixedPolicy d d' 0 = deterministicPolicyMatrix d := by
  ext s a; simp

/-- At $\delta = 1$, `mixedPolicy d d' 1` reduces to `deterministicPolicyMatrix d'`. -/
@[simp]
lemma mixedPolicy_one {S A : Type*} (d d' : S → A) :
    mixedPolicy d d' 1 = deterministicPolicyMatrix d' := by
  ext s a; simp

/-- For $\delta \in [0, 1]$, `mixedPolicy d d' δ` is a row-stochastic policy matrix. -/
theorem isStochasticMatrix_mixedPolicy {S A : Type*} [Fintype A] (d d' : S → A)
    {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    IsStochasticMatrix (mixedPolicy d d' δ) := by
  have hd := isStochasticMatrix_deterministicPolicyMatrix d
  have hd' := isStochasticMatrix_deterministicPolicyMatrix d'
  refine ⟨fun s a ↦ ?_, fun s ↦ ?_⟩
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hδ.2) (hd.nonneg s a))
      (mul_nonneg hδ.1 (hd'.nonneg s a))
  · simp only [mixedPolicy_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
      hd.row_sum s, hd'.row_sum s]
    ring

/-- Explicit shifted-ones inverse formula for `policyStationary` of any unichain matrix `M`:
`policyStationary hM s = ∑ i : S, (1 - M + ones)⁻¹ i s`. -/
lemma policyStationary_eq_sum_inv {S : Type*} [Fintype S] [DecidableEq S]
    {M : Matrix S S ℝ} (hM : M.IsUnichain) (s : S) :
    hM.stationary s = ∑ i : S, (1 - M + Matrix.of fun _ _ : S ↦ (1 : ℝ))⁻¹ i s := by
  have hrow := hM.stationary_vecMul_one_sub_add_ones
  have hmul : (hM.stationary ᵥ* (1 - M + Matrix.of fun _ _ : S ↦ (1 : ℝ))) ᵥ*
      (1 - M + Matrix.of fun _ _ : S ↦ (1 : ℝ))⁻¹ =
      (1 : S → ℝ) ᵥ* (1 - M + Matrix.of fun _ _ : S ↦ (1 : ℝ))⁻¹ :=
    congrArg (· ᵥ* _) hrow
  rw [Matrix.vecMul_vecMul, hM.one_sub_add_ones_mul_inv, Matrix.vecMul_one] at hmul
  have hs := congrFun hmul s
  simpa only [Matrix.vecMul, dotProduct, Pi.one_apply, one_mul] using hs

/-- Continuity of `δ ↦ policyStationary` at `δ = 0` along any mixed policy family
`mixedPolicy d d' δ` in a unichain MDP. -/
theorem continuousWithinAt_policyStationary_mixedPolicy {S A : Type*} [Fintype S]
    [DecidableEq S] [Fintype A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (d d' : S → A) (s : S) :
    ContinuousWithinAt
      (fun δ : ℝ ↦
        if hδ : δ ∈ Set.Icc (0 : ℝ) 1 then
          policyStationary (hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ)) s
        else 0)
      (Set.Icc (0 : ℝ) 1) 0 := by
  let A_mat : ℝ → Matrix S S ℝ := fun δ ↦
    1 - mdpPolicyTransitionMatrix P (mixedPolicy d d' δ) + Matrix.of fun _ _ : S ↦ (1 : ℝ)
  have hA_entry (i j : S) : Continuous (fun δ : ℝ ↦ (A_mat δ) i j) := by
    simp only [A_mat, Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply,
      mdpPolicyTransitionMatrix_apply, mixedPolicy_apply]
    fun_prop
  have hA_cont : Continuous A_mat := continuous_pi fun i ↦ continuous_pi fun j ↦ hA_entry i j
  have hA0_unit : IsUnit (A_mat 0) := by
    have hM0 : mdpPolicyTransitionMatrix P (mixedPolicy d d' 0) =
        mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d) := by
      rw [mixedPolicy_zero]
    have hU0 : (mdpPolicyTransitionMatrix P (mixedPolicy d d' 0)).IsUnichain := by
      rw [hM0]; exact hU.isUnichain_deterministic d
    exact hU0.isUnit_one_sub_add_ones
  have hdet0_ne : (A_mat 0).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det (A_mat 0)).mp hA0_unit).ne_zero
  have hdet_cont : Continuous (fun δ : ℝ ↦ (A_mat δ).det) := hA_cont.matrix_det
  have hadj_cont : Continuous (fun δ : ℝ ↦ (A_mat δ).adjugate) := hA_cont.matrix_adjugate
  have hinv_entry (i j : S) : ContinuousAt (fun δ : ℝ ↦ (A_mat δ)⁻¹ i j) 0 := by
    have heq : (fun δ : ℝ ↦ (A_mat δ)⁻¹ i j) =
        fun δ : ℝ ↦ (A_mat δ).det⁻¹ * (A_mat δ).adjugate i j := by
      ext δ; simp [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul]
    rw [heq]
    refine (hdet_cont.continuousAt.inv₀ hdet0_ne).mul ?_
    exact ((continuous_apply j).comp ((continuous_apply i).comp hadj_cont)).continuousAt
  have hsum_cont : ContinuousAt (fun δ : ℝ ↦ ∑ i : S, (A_mat δ)⁻¹ i s) 0 :=
    tendsto_finsetSum Finset.univ fun i _ ↦ hinv_entry i s
  refine hsum_cont.continuousWithinAt.congr (fun δ hδ ↦ ?_) ?_
  · simp only [hδ, ↓reduceDIte, policyStationary_def, policyStationary_eq_sum_inv]; rfl
  · have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    simp only [h0, ↓reduceDIte, policyStationary_def, policyStationary_eq_sum_inv]; rfl

/-- Continuity of `δ ↦ policyStateActionOccupancy` at `δ = 0` along `mixedPolicy d d' δ`. -/
theorem continuousWithinAt_policyStateActionOccupancy_mixedPolicy {S A : Type*} [Fintype S]
    [DecidableEq S] [Fintype A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (d d' : S → A) (sa : S × A) :
    ContinuousWithinAt
      (fun δ : ℝ ↦
        if hδ : δ ∈ Set.Icc (0 : ℝ) 1 then
          policyStateActionOccupancy
            (hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ)) sa
        else 0)
      (Set.Icc (0 : ℝ) 1) 0 := by
  have hπ_cont : ContinuousWithinAt (fun δ : ℝ ↦ mixedPolicy d d' δ sa.1 sa.2)
      (Set.Icc (0 : ℝ) 1) 0 := by
    simp only [mixedPolicy_apply]; fun_prop
  have hmul := (continuousWithinAt_policyStationary_mixedPolicy hU d d' sa.1).mul hπ_cont
  refine hmul.congr (fun δ hδ ↦ ?_) ?_
  · simp only [Pi.mul_apply, hδ, ↓reduceDIte]
    rw [policyStateActionOccupancy_apply]
  · have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    simp only [Pi.mul_apply, h0, ↓reduceDIte]
    rw [policyStateActionOccupancy_apply]

/-- Continuity of `δ ↦ pseudoCVaR c α ... y` at `δ = 0` along `mixedPolicy d d' δ` for any fixed
threshold `y : ℝ`. -/
theorem continuousWithinAt_pseudoCVaR_mixedPolicy {S A : Type*} [Fintype S]
    [DecidableEq S] [Fintype A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c : S → A → ℝ) (α : ℝ) (d d' : S → A) (y : ℝ) :
    ContinuousWithinAt
      (fun δ : ℝ ↦
        if hδ : δ ∈ Set.Icc (0 : ℝ) 1 then
          pseudoCVaR c α
            (hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ)) y
        else 0)
      (Set.Icc (0 : ℝ) 1) 0 := by
  have hsum : ContinuousWithinAt
      (fun δ : ℝ ↦ ∑ sa : S × A,
        (if hδ : δ ∈ Set.Icc (0 : ℝ) 1 then
          policyStateActionOccupancy
            (hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ)) sa
        else 0) * pseudoCost c α y sa.1 sa.2)
      (Set.Icc (0 : ℝ) 1) 0 := by
    rw [ContinuousWithinAt]
    refine tendsto_finsetSum Finset.univ fun sa _ ↦ ?_
    exact (continuousWithinAt_policyStateActionOccupancy_mixedPolicy hU d d' sa).mul
      tendsto_const_nhds
  refine hsum.congr (fun δ hδ ↦ ?_) ?_
  · simp only [hδ, ↓reduceDIte, pseudoCVaR_apply]
  · have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    simp only [h0, ↓reduceDIte, pseudoCVaR_apply]

end MixedPolicies

/-! ### 2. Mixed-Policy CVaR Expansion and Derivative
-/

section MixedSensitivity

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

private lemma mixedPolicy_poisson_row {P : S → A → S → ℝ} (c : S → A → ℝ) (α : ℝ)
    {d : S → A} (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain)
    (d' : S → A) (y δ : ℝ) (i : S) :
    (mdpPolicyCost (pseudoCost c α y) (mixedPolicy d d' δ) +
      mdpPolicyTransitionMatrix P (mixedPolicy d d' δ) *ᵥ pseudoPotential c α hPd y -
      (pseudoCVaR c α hPd y • (1 : S → ℝ) + pseudoPotential c α hPd y)) i =
    δ * ((∑ j : S, (P i (d' i) j - P i (d i) j) * pseudoPotential c α hPd y j) +
      pseudoCost c α y i (d' i) - pseudoCost c α y i (d i)) := by
  let g := pseudoPotential c α hPd y
  have hpi := isPolicyPoisson_pseudoPotential c α hPd y i
  simp only [mdpPolicyCost_deterministicPolicyMatrix,
    mdpPolicyTransitionMatrix_deterministicPolicyMatrix, Matrix.mulVec, dotProduct] at hpi
  have hc_mix : mdpPolicyCost (pseudoCost c α y) (mixedPolicy d d' δ) i =
      (1 - δ) * pseudoCost c α y i (d i) + δ * pseudoCost c α y i (d' i) := by
    classical
    simp only [mdpPolicyCost_apply, mixedPolicy_apply, deterministicPolicyMatrix_apply]
    simp_rw [mul_add, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  have hP_mix : (mdpPolicyTransitionMatrix P (mixedPolicy d d' δ) *ᵥ g) i =
      (1 - δ) * (∑ j : S, P i (d i) j * g j) + δ * ∑ j : S, P i (d' i) j * g j := by
    classical
    simp only [Matrix.mulVec, dotProduct, mdpPolicyTransitionMatrix_apply, mixedPolicy_apply,
      deterministicPolicyMatrix_apply]
    have h_inner (j : S) :
        (∑ a : A, P i a j * ((1 - δ) * (if d i = a then 1 else 0) +
          δ * (if d' i = a then 1 else 0))) * g j =
        (1 - δ) * (P i (d i) j * g j) + δ * (P i (d' i) j * g j) := by
      simp_rw [mul_add, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ↓reduceIte]
      ring
    simp_rw [h_inner, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  rw [hc_mix, hP_mix]
  have hsub_sum : ∑ j : S, (P i (d' i) j - P i (d i) j) * g j =
      (∑ j : S, P i (d' i) j * g j) - ∑ j : S, P i (d i) j * g j := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
  rw [hsub_sum]
  dsimp only [g]
  linear_combination hpi.symm

private lemma isProbabilityMeasure_occupancy_dirac {P : S → A → S → ℝ}
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    let _ : MeasurableSpace (S × A) := ⊤
    IsProbabilityMeasure (Measure.sum fun sa : S × A ↦
      ENNReal.ofReal (policyStateActionOccupancy hPπ sa) • Measure.dirac sa) := by
  let _ : MeasurableSpace (S × A) := ⊤
  refine ⟨?_⟩
  rw [Measure.sum_apply_of_countable, tsum_fintype]
  have hterm (sa : S × A) :
      (ENNReal.ofReal (policyStateActionOccupancy hPπ sa) • Measure.dirac sa) Set.univ =
        ENNReal.ofReal (policyStateActionOccupancy hPπ sa) := by
    rw [smul_apply, Measure.dirac_apply, Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun sa _ ↦ policyStateActionOccupancy_nonneg hπ hPπ sa),
    sum_policyStateActionOccupancy hπ hPπ, ENNReal.ofReal_one]

/-- **Mixed-policy $\mathrm{CVaR}$ difference expansion**:
for $\delta \in [0, 1]$,
$\mathrm{CVaR}^\delta - \mathrm{CVaR}^d = \delta \sum_{i \in S} \pi^\delta(i)
\bigl[\sum_{j \in S} (P(i, d'(i), j) - P(i, d(i), j)) g^d(\mathrm{VaR}^d, j) +
\tilde{c}(\mathrm{VaR}^d, i, d'(i)) - \tilde{c}(\mathrm{VaR}^d, i, d(i))\bigr] +
\Delta_{\mathrm{CVaR}}(d^{\delta, d'}, d)$. -/
theorem mixedPolicy_cvar_diff {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (c : S → A → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (d d' : S → A)
    {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    longRunCVaR c α (hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ)) -
        longRunCVaR c α (hU.isUnichain_deterministic d) =
      δ * (∑ i : S,
        policyStationary (hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ)) i *
          ((∑ j : S, (P i (d' i) j - P i (d i) j) *
              pseudoPotential c α (hU.isUnichain_deterministic d)
                (longRunVaR c α (hU.isUnichain_deterministic d)) j) +
            pseudoCost c α (longRunVaR c α (hU.isUnichain_deterministic d)) i (d' i) -
            pseudoCost c α (longRunVaR c α (hU.isUnichain_deterministic d)) i (d i))) +
      cvarDistortionGap c α (hU.isUnichain_deterministic d)
        (hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ)) := by
  let hPd := hU.isUnichain_deterministic d
  let hPδ := hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ)
  let y₀ := longRunVaR c α hPd
  have h1 := longRunCVaR_eq_pseudoCVaR_longRunVaR c hα
    (isStochasticMatrix_deterministicPolicyMatrix d) hPd
  have h2 := pseudoCVaR_sub_pseudoCVaR_stochastic c α hPd hPδ y₀
  dsimp only [y₀] at h2
  rw [cvarDistortionGap_def, h1,
    show longRunCVaR c α hPδ - pseudoCVaR c α hPd (longRunVaR c α hPd) =
      (pseudoCVaR c α hPδ (longRunVaR c α hPd) - pseudoCVaR c α hPd (longRunVaR c α hPd)) +
        (longRunCVaR c α hPδ - pseudoCVaR c α hPδ (longRunVaR c α hPd)) by ring, h2, dotProduct]
  simp_rw [mixedPolicy_poisson_row c α hPd d' (longRunVaR c α hPd) δ]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Right-hand derivative of $\delta \mapsto \widetilde{\mathrm{CVaR}}^{d^{\delta, d'}}(y)$ at
$\delta = 0$ for any fixed threshold `y : ℝ`. -/
theorem hasDerivWithinAt_mixedPolicy_pseudoCVaR {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c : S → A → ℝ) (α : ℝ) (d d' : S → A) (y : ℝ) :
    HasDerivWithinAt
      (fun δ : ℝ ↦
        if hδ : δ ∈ Set.Icc (0 : ℝ) 1 then
          pseudoCVaR c α
            (hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ)) y
        else 0)
      (∑ i : S, policyStationary (hU.isUnichain_deterministic d) i *
        ((∑ j : S, (P i (d' i) j - P i (d i) j) * pseudoPotential c α
            (hU.isUnichain_deterministic d) y j) +
          pseudoCost c α y i (d' i) - pseudoCost c α y i (d i)))
      (Set.Icc (0 : ℝ) 1) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  let hPd := hU.isUnichain_deterministic d
  let g := pseudoPotential c α hPd y
  let derivVal : ℝ := ∑ i : S, policyStationary hPd i *
    ((∑ j : S, (P i (d' i) j - P i (d i) j) * g j) +
      pseudoCost c α y i (d' i) - pseudoCost c α y i (d i))
  have hlim_stat : Tendsto
      (fun δ : ℝ ↦ ∑ i : S,
        (if hδ : δ ∈ Set.Icc (0 : ℝ) 1 then
          policyStationary (hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ)) i
        else 0) *
        ((∑ j : S, (P i (d' i) j - P i (d i) j) * g j) +
          pseudoCost c α y i (d' i) - pseudoCost c α y i (d i)))
      (𝓝[Set.Icc (0 : ℝ) 1 \ {0}] 0) (𝓝 derivVal) := by
    refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
    have hci := (continuousWithinAt_policyStationary_mixedPolicy hU d d' i).tendsto.mono_left
      (nhdsWithin_mono 0 (Set.sdiff_subset (s := Set.Icc (0 : ℝ) 1) (t := {0})))
    have h0eq : (if hδ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 then
        policyStationary (hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ)) i
      else 0) = policyStationary hPd i := by
      simp only [h0, ↓reduceDIte]
      congr 1
      ext s a; simp
    rw [h0eq] at hci
    exact hci.mul tendsto_const_nhds
  refine hlim_stat.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ_mem
  obtain ⟨hδ, hδ_ne⟩ := hδ_mem
  have hδ_pos : 0 < δ := lt_of_le_of_ne hδ.1 (Ne.symm hδ_ne)
  simp only [slope_def_field, sub_zero, hδ, h0, ↓reduceDIte]
  have hval0 : pseudoCVaR c α
      (hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' h0)) y =
      pseudoCVaR c α hPd y := by
    congr 1; ext s a; simp
  rw [hval0]
  let hPδ := hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ)
  have hdiff := pseudoCVaR_sub_pseudoCVaR_stochastic c α hPd hPδ y
  rw [hdiff, dotProduct]
  simp only [mixedPolicy_poisson_row c α hPd d' y δ]
  have hfactor : ∑ i : S, policyStationary hPδ i *
      (δ * ((∑ j : S, (P i (d' i) j - P i (d i) j) * g j) +
        pseudoCost c α y i (d' i) - pseudoCost c α y i (d i))) =
      δ * ∑ i : S, policyStationary hPδ i *
        ((∑ j : S, (P i (d' i) j - P i (d i) j) * g j) +
          pseudoCost c α y i (d' i) - pseudoCost c α y i (d i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hfactor, mul_div_cancel_left₀ _ hδ_pos.ne']

/-- **Local quantile constancy under non-degeneracy $F^d(\mathrm{VaR}^d) > \alpha$**:
if the steady-state cost CDF under `d` satisfies
$\mathbb{P}^d(c(X, A) \le \mathrm{VaR}^d) > \alpha$,
then there exists $\epsilon > 0$ such that $\mathrm{VaR}^{d^{\delta, d'}} = \mathrm{VaR}^d$ and
$\Delta_{\mathrm{CVaR}}(d^{\delta, d'}, d) = 0$ for all $\delta \in [0, \epsilon]$. -/
theorem exists_eventually_longRunVaR_eq_of_cdf_gt {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c : S → A → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (d d' : S → A)
    (hcdf_gt : α < (steadyCostMeasure c (hU.isUnichain_deterministic d)).real
      (Set.Iic (longRunVaR c α (hU.isUnichain_deterministic d)))) :
    ∃ ε > 0, ∀ {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1), δ ≤ ε →
      longRunVaR c α (hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ)) =
        longRunVaR c α (hU.isUnichain_deterministic d) ∧
      cvarDistortionGap c α (hU.isUnichain_deterministic d)
        (hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ)) = 0 := by
  classical
  let hPd := hU.isUnichain_deterministic d
  let y₀ := longRunVaR c α hPd
  have hIio_lt : (steadyCostMeasure c hPd).real (Set.Iio y₀) < α := by
    let _ : MeasurableSpace (S × A) := ⊤
    let μSA : Measure (S × A) := Measure.sum fun sa : S × A ↦
      ENNReal.ofReal (policyStateActionOccupancy hPd sa) • Measure.dirac sa
    have hμSA : IsProbabilityMeasure μSA :=
      isProbabilityMeasure_occupancy_dirac (isStochasticMatrix_deterministicPolicyMatrix d) hPd
    have hmap : steadyCostMeasure c hPd = μSA.map (fun sa : S × A ↦ c sa.1 sa.2) :=
      steadyCostMeasure_eq_map_discrete c hPd
    have hq : (μSA.map (fun sa : S × A ↦ c sa.1 sa.2)).quantile α = y₀ := by
      dsimp only [y₀]
      rw [← hmap, longRunVaR_def, valueAtRisk_apply]
    have hiff := (Measure.quantile_map_finite_eq_iff μSA (fun sa : S × A ↦ c sa.1 sa.2) hα).mp hq
    have hreal : (steadyCostMeasure c hPd).real (Set.Iio y₀) =
        μSA.real ((fun sa : S × A ↦ c sa.1 sa.2) ⁻¹' Set.Iio y₀) := by
      rw [hmap, Measure.real, Measure.real,
        Measure.map_apply (measurable_of_finite _) measurableSet_Iio]
    rw [hreal]
    exact hiff.1
  let F_Iic : ℝ → ℝ := fun δ ↦ ∑ sa : S × A,
    if c sa.1 sa.2 ≤ y₀ then
      if hδ : δ ∈ Set.Icc (0 : ℝ) 1 then
        policyStateActionOccupancy
          (hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ)) sa
      else 0
    else 0
  let F_Iio : ℝ → ℝ := fun δ ↦ ∑ sa : S × A,
    if c sa.1 sa.2 < y₀ then
      if hδ : δ ∈ Set.Icc (0 : ℝ) 1 then
        policyStateActionOccupancy
          (hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ)) sa
      else 0
    else 0
  have hIic_cont : ContinuousWithinAt F_Iic (Set.Icc (0 : ℝ) 1) 0 := by
    rw [ContinuousWithinAt]
    refine tendsto_finsetSum Finset.univ fun sa _ ↦ ?_
    by_cases hle : c sa.1 sa.2 ≤ y₀
    · simp only [hle, ↓reduceIte]
      exact continuousWithinAt_policyStateActionOccupancy_mixedPolicy hU d d' sa
    · simp only [hle, ↓reduceIte]
      exact tendsto_const_nhds
  have hIio_cont : ContinuousWithinAt F_Iio (Set.Icc (0 : ℝ) 1) 0 := by
    rw [ContinuousWithinAt]
    refine tendsto_finsetSum Finset.univ fun sa _ ↦ ?_
    by_cases hlt : c sa.1 sa.2 < y₀
    · simp only [hlt, ↓reduceIte]
      exact continuousWithinAt_policyStateActionOccupancy_mixedPolicy hU d d' sa
    · simp only [hlt, ↓reduceIte]
      exact tendsto_const_nhds
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hF0_Iic : F_Iic 0 = (steadyCostMeasure c hPd).real (Set.Iic y₀) := by
    rw [steadyCostMeasure_real_Iic c (isStochasticMatrix_deterministicPolicyMatrix d) hPd y₀]
    refine Finset.sum_congr rfl fun sa _ ↦ ?_
    by_cases hle : c sa.1 sa.2 ≤ y₀
    · simp only [hle, ↓reduceIte, h0, ↓reduceDIte]
      congr 1; ext s a; simp
    · simp [hle]
  have hF0_Iio : F_Iio 0 = (steadyCostMeasure c hPd).real (Set.Iio y₀) := by
    rw [steadyCostMeasure_real_Iio c (isStochasticMatrix_deterministicPolicyMatrix d) hPd y₀]
    refine Finset.sum_congr rfl fun sa _ ↦ ?_
    by_cases hlt : c sa.1 sa.2 < y₀
    · simp only [hlt, ↓reduceIte, h0, ↓reduceDIte]
      congr 1; ext s a; simp
    · simp [hlt]
  have hev1 : ∀ᶠ δ in 𝓝[Set.Icc (0 : ℝ) 1] 0, α < F_Iic δ :=
    hIic_cont.eventually (eventually_gt_nhds (hF0_Iic ▸ hcdf_gt))
  have hev2 : ∀ᶠ δ in 𝓝[Set.Icc (0 : ℝ) 1] 0, F_Iio δ < α :=
    hIio_cont.eventually (eventually_lt_nhds (hF0_Iio ▸ hIio_lt))
  rw [Metric.nhdsWithin_basis_ball.eventually_iff] at hev1 hev2
  obtain ⟨r₁, hr₁, hball1⟩ := hev1
  obtain ⟨r₂, hr₂, hball2⟩ := hev2
  refine ⟨min (r₁ / 2) (r₂ / 2), lt_min (half_pos hr₁) (half_pos hr₂), fun {δ} hδ hδ_le ↦ ?_⟩
  have hdist1 : dist δ 0 < r₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ.1]
    linarith [min_le_left (r₁ / 2) (r₂ / 2)]
  have hdist2 : dist δ 0 < r₂ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ.1]
    linarith [min_le_right (r₁ / 2) (r₂ / 2)]
  have hgt_δ : α < F_Iic δ := hball1 ⟨Metric.mem_ball.mpr hdist1, hδ⟩
  have hlt_δ : F_Iio δ < α := hball2 ⟨Metric.mem_ball.mpr hdist2, hδ⟩
  let hPδ := hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ)
  have hvar_eq : longRunVaR c α hPδ = y₀ := by
    let _ : MeasurableSpace (S × A) := ⊤
    let μSA : Measure (S × A) := Measure.sum fun sa : S × A ↦
      ENNReal.ofReal (policyStateActionOccupancy hPδ sa) • Measure.dirac sa
    have hμSA : IsProbabilityMeasure μSA :=
      isProbabilityMeasure_occupancy_dirac (isStochasticMatrix_mixedPolicy d d' hδ) hPδ
    have hmap : steadyCostMeasure c hPδ = μSA.map (fun sa : S × A ↦ c sa.1 sa.2) :=
      steadyCostMeasure_eq_map_discrete c hPδ
    rw [longRunVaR_def, valueAtRisk_apply, hmap,
      Measure.quantile_map_finite_eq_iff μSA (fun sa : S × A ↦ c sa.1 sa.2) hα]
    have hreal_Iio : μSA.real ((fun sa : S × A ↦ c sa.1 sa.2) ⁻¹' Set.Iio y₀) = F_Iio δ := by
      rw [Measure.real_def, ← Measure.map_apply (measurable_of_finite _) measurableSet_Iio,
        ← Measure.real_def, ← hmap,
        steadyCostMeasure_real_Iio c (isStochasticMatrix_mixedPolicy d d' hδ) hPδ y₀]
      refine Finset.sum_congr rfl fun sa _ ↦ ?_
      by_cases hlt : c sa.1 sa.2 < y₀ <;> simp [hlt, hδ]
    have hreal_Iic : μSA.real ((fun sa : S × A ↦ c sa.1 sa.2) ⁻¹' Set.Iic y₀) = F_Iic δ := by
      rw [Measure.real_def, ← Measure.map_apply (measurable_of_finite _) measurableSet_Iic,
        ← Measure.real_def, ← hmap,
        steadyCostMeasure_real_Iic c (isStochasticMatrix_mixedPolicy d d' hδ) hPδ y₀]
      refine Finset.sum_congr rfl fun sa _ ↦ ?_
      by_cases hle : c sa.1 sa.2 ≤ y₀ <;> simp [hle, hδ]
    rw [hreal_Iio, hreal_Iic]
    exact ⟨hlt_δ, hgt_δ.le⟩
  refine ⟨hvar_eq, ?_⟩
  rw [cvarDistortionGap_def,
    longRunCVaR_eq_pseudoCVaR_longRunVaR c hα (isStochasticMatrix_mixedPolicy d d' hδ) hPδ,
    hvar_eq, sub_self]

/-- **Long-run CVaR directional derivative formula**:
under the quantile-continuity condition $F^d(\mathrm{VaR}^d) > \alpha$, the right-hand
derivative of $\delta \mapsto \mathrm{CVaR}^{d^{\delta, d'}}$ at $\delta = 0^+$ equals
$\sum_{i \in S} \pi^d(i) \bigl[\sum_{j \in S} (P(i, d'(i), j) - P(i, d(i), j))
g^d(\mathrm{VaR}^d, j) + \tilde{c}(\mathrm{VaR}^d, i, d'(i)) -
\tilde{c}(\mathrm{VaR}^d, i, d(i))\bigr]$. -/
theorem hasDerivWithinAt_mixedPolicy_longRunCVaR {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c : S → A → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (d d' : S → A)
    (hcdf_gt : α < (steadyCostMeasure c (hU.isUnichain_deterministic d)).real
      (Set.Iic (longRunVaR c α (hU.isUnichain_deterministic d)))) :
    HasDerivWithinAt
      (fun δ : ℝ ↦
        if hδ : δ ∈ Set.Icc (0 : ℝ) 1 then
          longRunCVaR c α
            (hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ))
        else 0)
      (∑ i : S, policyStationary (hU.isUnichain_deterministic d) i *
        ((∑ j : S, (P i (d' i) j - P i (d i) j) *
            pseudoPotential c α (hU.isUnichain_deterministic d)
              (longRunVaR c α (hU.isUnichain_deterministic d)) j) +
          pseudoCost c α (longRunVaR c α (hU.isUnichain_deterministic d)) i (d' i) -
          pseudoCost c α (longRunVaR c α (hU.isUnichain_deterministic d)) i (d i)))
      (Set.Icc (0 : ℝ) 1) 0 := by
  let hPd := hU.isUnichain_deterministic d
  let y₀ := longRunVaR c α hPd
  obtain ⟨ε, hε, hev⟩ := exists_eventually_longRunVaR_eq_of_cdf_gt hU c hα d d' hcdf_gt
  have hbase := hasDerivWithinAt_mixedPolicy_pseudoCVaR hU c α d d' y₀
  refine hbase.congr_of_eventuallyEq ?_ ?_
  · refine Metric.nhdsWithin_basis_ball.eventually_iff.mpr ⟨ε, hε, fun {δ} hmem ↦ ?_⟩
    obtain ⟨hdist, hδ⟩ := hmem
    have hδ_le : δ ≤ ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hδ.1] at hdist
      exact hdist.le
    simp only [hδ, ↓reduceDIte]
    let hPδ := hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ)
    have hvar := (hev hδ hδ_le).1
    rw [longRunCVaR_eq_pseudoCVaR_longRunVaR c hα (isStochasticMatrix_mixedPolicy d d' hδ) hPδ,
      hvar]
  · have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    simp only [h0, ↓reduceDIte]
    let hP0 := hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' h0)
    have hvar := (hev h0 hε.le).1
    rw [longRunCVaR_eq_pseudoCVaR_longRunVaR c hα (isStochasticMatrix_mixedPolicy d d' h0) hP0,
      hvar]

/-- **Unconditional directional derivative upper bound / Danskin minimum formula** (valid for
all policies `d, d'`, even when $F^d(\mathrm{VaR}^d) = \alpha$):
for every active Rockafellar–Uryasev minimizer $y \in \mathbb{C}$ satisfying
$\widetilde{\mathrm{CVaR}}^d(y) = \mathrm{CVaR}^d$, the right-hand difference quotient of
$\mathrm{CVaR}^{d^{\delta, d'}}$ is bounded above by the derivative at $y$, and equals the
minimum over all active minimizers $y \in \mathbb{C}^*(d) := \{y \in \mathbb{C} :
\widetilde{\mathrm{CVaR}}^d(y) = \mathrm{CVaR}^d\}$. -/
theorem hasDerivWithinAt_mixedPolicy_longRunCVaR_general {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c : S → A → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (d d' : S → A) :
    let hPd := hU.isUnichain_deterministic d
    let activeSet : Finset ℝ :=
      (costRange c).filter (fun y ↦ pseudoCVaR c α hPd y = longRunCVaR c α hPd)
    have hact_ne : activeSet.Nonempty :=
      ⟨longRunVaR c α hPd, Finset.mem_filter.mpr
        ⟨longRunVaR_mem_costRange c hα (isStochasticMatrix_deterministicPolicyMatrix d) hPd,
          (longRunCVaR_eq_pseudoCVaR_longRunVaR c hα
            (isStochasticMatrix_deterministicPolicyMatrix d) hPd).symm⟩⟩
    HasDerivWithinAt
      (fun δ : ℝ ↦
        if hδ : δ ∈ Set.Icc (0 : ℝ) 1 then
          longRunCVaR c α
            (hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ))
        else 0)
      (activeSet.inf' hact_ne fun y ↦
        ∑ i : S, policyStationary hPd i *
          ((∑ j : S, (P i (d' i) j - P i (d i) j) * pseudoPotential c α hPd y j) +
            pseudoCost c α y i (d' i) - pseudoCost c α y i (d i)))
      (Set.Icc (0 : ℝ) 1) 0 := by
  classical
  intro hPd activeSet hact_ne
  let D : ℝ → ℝ := fun y ↦ ∑ i : S, policyStationary hPd i *
    ((∑ j : S, (P i (d' i) j - P i (d i) j) * pseudoPotential c α hPd y j) +
      pseudoCost c α y i (d' i) - pseudoCost c α y i (d i))
  let F_CVaR : ℝ → ℝ := fun δ ↦
    if hδ : δ ∈ Set.Icc (0 : ℝ) 1 then
      longRunCVaR c α (hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ))
    else 0
  let F_y : ℝ → ℝ → ℝ := fun y δ ↦
    if hδ : δ ∈ Set.Icc (0 : ℝ) 1 then
      pseudoCVaR c α (hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ)) y
    else 0
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hF0 : F_CVaR 0 = longRunCVaR c α hPd := by
    simp only [F_CVaR, h0, ↓reduceDIte]
    congr 1; ext s a; simp
  have hFy0 (y : ℝ) : F_y y 0 = pseudoCVaR c α hPd y := by
    simp only [F_y, h0, ↓reduceDIte]
    congr 1; ext s a; simp
  let inactiveSet : Finset ℝ :=
    (costRange c).filter (fun y ↦ pseudoCVaR c α hPd y ≠ longRunCVaR c α hPd)
  have hinact_ev : ∀ y ∈ inactiveSet, ∀ᶠ δ in 𝓝[Set.Icc (0 : ℝ) 1] 0,
      F_y (longRunVaR c α hPd) δ < F_y y δ := fun y hy ↦ by
    have hy_ne : pseudoCVaR c α hPd y ≠ longRunCVaR c α hPd := (Finset.mem_filter.mp hy).2
    have hy_ge : longRunCVaR c α hPd ≤ pseudoCVaR c α hPd y :=
      longRunCVaR_le_pseudoCVaR c hα (isStochasticMatrix_deterministicPolicyMatrix d) hPd y
    have hy_gt : F_y (longRunVaR c α hPd) 0 < F_y y 0 := by
      rw [hFy0, hFy0, ← longRunCVaR_eq_pseudoCVaR_longRunVaR c hα
        (isStochasticMatrix_deterministicPolicyMatrix d) hPd]
      exact lt_of_le_of_ne hy_ge hy_ne.symm
    exact ((continuousWithinAt_pseudoCVaR_mixedPolicy hU c α d d'
      (longRunVaR c α hPd)).eventually_lt
      (continuousWithinAt_pseudoCVaR_mixedPolicy hU c α d d' y) hy_gt)
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hex_r : ∀ y ∈ activeSet, ∃ ry > 0, ∀ δ ∈ Set.Icc (0 : ℝ) 1 \ {0},
      dist δ 0 < ry → dist (slope (F_y y) 0 δ) (D y) < ε := fun y _ ↦
    Metric.tendsto_nhdsWithin_nhds.mp
      ((hasDerivWithinAt_iff_tendsto_slope).mp
        (hasDerivWithinAt_mixedPolicy_pseudoCVaR hU c α d d' y)) ε hε
  choose ry hry_pos hry using hex_r
  have hex_ri : ∀ y ∈ inactiveSet, ∃ ri > 0, ∀ ⦃δ : ℝ⦄,
      δ ∈ Metric.ball 0 ri ∩ Set.Icc (0 : ℝ) 1 → F_y (longRunVaR c α hPd) δ < F_y y δ :=
    fun y hy ↦ Metric.nhdsWithin_basis_ball.eventually_iff.mp (hinact_ev y hy)
  choose ri hri_pos hri using hex_ri
  let r_act : ℝ := activeSet.inf' hact_ne fun y ↦ if hy : y ∈ activeSet then ry y hy else 1
  have hr_act_pos : 0 < r_act := by
    rw [Finset.lt_inf'_iff]
    intro y hy; simp [hy, hry_pos y hy]
  let r_inact : ℝ := if hin : inactiveSet.Nonempty then
      inactiveSet.inf' hin fun y ↦ if hy : y ∈ inactiveSet then ri y hy else 1
    else 1
  have hr_inact_pos : 0 < r_inact := by
    dsimp only [r_inact]; split_ifs with hin
    · rw [Finset.lt_inf'_iff]; intro y hy; simp [hy, hri_pos y hy]
    · exact zero_lt_one
  refine ⟨min r_act r_inact, lt_min hr_act_pos hr_inact_pos, fun {δ} hδ_mem hdist ↦ ?_⟩
  obtain ⟨hδ, hδ_ne⟩ := hδ_mem
  have hδ_pos : 0 < δ := lt_of_le_of_ne hδ.1 (Ne.symm hδ_ne)
  let hPδ := hU.isUnichain_stochastic (isStochasticMatrix_mixedPolicy d d' hδ)
  have hmin_eq : F_CVaR δ = activeSet.inf' hact_ne (fun y ↦ F_y y δ) := by
    apply le_antisymm
    · rw [Finset.le_inf'_iff]
      intro y _
      simp only [F_CVaR, F_y, hδ, ↓reduceDIte]
      exact longRunCVaR_le_pseudoCVaR c hα (isStochasticMatrix_mixedPolicy d d' hδ) hPδ y
    · have hvar_mem : longRunVaR c α hPδ ∈ costRange c :=
        longRunVaR_mem_costRange c hα (isStochasticMatrix_mixedPolicy d d' hδ) hPδ
      have hvar_eq : F_CVaR δ = F_y (longRunVaR c α hPδ) δ := by
        simp only [F_CVaR, F_y, hδ, ↓reduceDIte]
        exact longRunCVaR_eq_pseudoCVaR_longRunVaR c hα (isStochasticMatrix_mixedPolicy d d' hδ) hPδ
      by_cases hact : longRunVaR c α hPδ ∈ activeSet
      · rw [hvar_eq]
        exact Finset.inf'_le (fun y ↦ F_y y δ) hact
      · exfalso
        have hinact : longRunVaR c α hPδ ∈ inactiveSet := by
          rw [Finset.mem_filter] at hact ⊢
          exact ⟨hvar_mem, fun heq ↦ hact ⟨hvar_mem, heq⟩⟩
        have hdist_ri : dist δ 0 < ri (longRunVaR c α hPδ) hinact := by
          have hle : r_inact ≤ ri (longRunVaR c α hPδ) hinact := by
            have hin : inactiveSet.Nonempty := ⟨_, hinact⟩
            simp only [r_inact, hin, ↓reduceDIte]
            have hinf :=
              Finset.inf'_le (f := fun y ↦ if hy : y ∈ inactiveSet then ri y hy else 1) hinact
            simp only [hinact, ↓reduceDIte] at hinf
            exact hinf
          exact lt_of_lt_of_le (lt_of_lt_of_le hdist (min_le_right _ _)) hle
        have hlt := hri (longRunVaR c α hPδ) hinact ⟨Metric.mem_ball.mpr hdist_ri, hδ⟩
        have hle := longRunCVaR_le_pseudoCVaR c hα (isStochasticMatrix_mixedPolicy d d' hδ) hPδ
          (longRunVaR c α hPd)
        simp only [F_y, hδ, ↓reduceDIte] at hlt
        rw [← longRunCVaR_eq_pseudoCVaR_longRunVaR c hα
          (isStochasticMatrix_mixedPolicy d d' hδ) hPδ] at hlt
        linarith
  have hslope_eq : slope F_CVaR 0 δ = activeSet.inf' hact_ne (fun y ↦ slope (F_y y) 0 δ) := by
    rw [slope_def_field, sub_zero, hmin_eq, hF0]
    apply le_antisymm
    · rw [Finset.le_inf'_iff]
      intro y hy
      rw [slope_def_field, sub_zero, hFy0, (Finset.mem_filter.mp hy).2]
      exact div_le_div_of_nonneg_right
        (sub_le_sub_right (Finset.inf'_le (fun z ↦ F_y z δ) hy) _) hδ_pos.le
    · obtain ⟨yStar, hyStar, hyStar_min⟩ :=
        Finset.exists_min_image activeSet (fun y ↦ F_y y δ) hact_ne
      have hinf_eq : activeSet.inf' hact_ne (fun y ↦ F_y y δ) = F_y yStar δ :=
        le_antisymm (Finset.inf'_le (fun y ↦ F_y y δ) hyStar)
          ((Finset.le_inf'_iff _ _).mpr hyStar_min)
      rw [hinf_eq]
      calc
        activeSet.inf' hact_ne (fun y ↦ slope (F_y y) 0 δ)
          ≤ slope (F_y yStar) 0 δ := Finset.inf'_le (fun y ↦ slope (F_y y) 0 δ) hyStar
        _ = (F_y yStar δ - longRunCVaR c α hPd) / δ := by
            rw [slope_def_field, sub_zero, hFy0, (Finset.mem_filter.mp hyStar).2]
  rw [hslope_eq, Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, Finset.lt_inf'_iff]
    intro y hy
    have hdist_ry : dist δ 0 < ry y hy := by
      have hle : r_act ≤ ry y hy := by
        have := Finset.inf'_le (f := fun z ↦ if hz : z ∈ activeSet then ry z hz else 1) hy
        simpa [hy] using this
      exact lt_of_lt_of_le (lt_of_lt_of_le hdist (min_le_left _ _)) hle
    have h1 := (abs_lt.mp (Real.dist_eq _ _ ▸ hry y hy δ ⟨hδ, hδ_ne⟩ hdist_ry)).1
    have h2 : activeSet.inf' hact_ne D ≤ D y := Finset.inf'_le D hy
    linarith
  · obtain ⟨yStar, hyStar, hyStar_min⟩ := Finset.exists_min_image activeSet D hact_ne
    have hinf_D : activeSet.inf' hact_ne D = D yStar :=
      le_antisymm (Finset.inf'_le D hyStar) ((Finset.le_inf'_iff _ _).mpr hyStar_min)
    rw [hinf_D]
    have hdist_ry : dist δ 0 < ry yStar hyStar := by
      have hle : r_act ≤ ry yStar hyStar := by
        have := Finset.inf'_le (f := fun z ↦ if hz : z ∈ activeSet then ry z hz else 1) hyStar
        simpa [hyStar] using this
      exact lt_of_lt_of_le (lt_of_lt_of_le hdist (min_le_left _ _)) hle
    have h2 := (abs_lt.mp (Real.dist_eq _ _ ▸ hry yStar hyStar δ ⟨hδ, hδ_ne⟩ hdist_ry)).2
    have hle_y : activeSet.inf' hact_ne (fun y ↦ slope (F_y y) 0 δ) ≤ slope (F_y yStar) 0 δ :=
      Finset.inf'_le (fun y ↦ slope (F_y y) 0 δ) hyStar
    linarith

end MixedSensitivity

end Papers.arxiv_2210_08740
