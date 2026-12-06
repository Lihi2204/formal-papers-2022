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

public import PaperLib.NumericalAnalysis.TimeIntegration.Parareal
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Deterministic and Stochastic Parareal Schemes, Sampling Rules, and Convergence Hypotheses

This module formalizes the uniform time mesh, autonomous classic parareal scheme, convergence
stopping criterion, state-independent and state-dependent stochastic parareal (SParareal) schemes,
componentwise Gaussian and uniform sampling rules, mean-square and maximal mean-square error
functionals, and propagator and noise-moment hypotheses from Sections 2, 3, and 4.0 of Pentland,
Tamborrino, and Sullivan (arXiv:2211.05496):

1. **Uniform time mesh**: step size `Papers.arxiv_2211_05496.meshStep` and time nodes
   `Papers.arxiv_2211_05496.meshNode` on $[t_0, T]$, with positivity and right-endpoint recovery
   `Papers.arxiv_2211_05496.meshNode_meshStep_self`.
2. **Classic parareal and stopping criterion**: autonomous predictor–corrector iteration
   `Papers.arxiv_2211_05496.classicParareal` built on `pararealIter` and `seqTraj`, exact
   finite-step prefix convergence `Papers.arxiv_2211_05496.classicParareal_eq_seqTraj_of_le`, and
   the iterate-difference stopping predicate `Papers.arxiv_2211_05496.MeetsStoppingCriterion`
   together with unconditional termination after $N + 1$ sweeps
   (`Papers.arxiv_2211_05496.meetsStoppingCriterion_classicParareal`).
3. **Stochastic parareal and sampling rules**: single-sweep perturbed rollout
   `Papers.arxiv_2211_05496.perturbedPararealStep`, state-independent SParareal
   `Papers.arxiv_2211_05496.spararealIter` with exact prefix convergence
   `Papers.arxiv_2211_05496.spararealIter_eq_seqTraj_of_le` and zero-noise reduction to
   `Papers.arxiv_2211_05496.classicParareal`, defect-difference perturbation
   `Papers.arxiv_2211_05496.sampledPerturbation`, the four state-dependent sampling rules
   (`Papers.arxiv_2211_05496.SamplingRule`, `Papers.arxiv_2211_05496.samplingStd`,
   `Papers.arxiv_2211_05496.uniformRescale`, `Papers.arxiv_2211_05496.sampledAlpha`), and
   state-dependent SParareal `Papers.arxiv_2211_05496.spararealSamplingIter` together with its
   exact prefix convergence and automatic vanishing of the sampled perturbation on $1 \le n \le k$.
4. **Mean-square error functionals, noise laws, and convergence assumptions**: slicewise mean-square
   error `Papers.arxiv_2211_05496.mse`, finite-horizon maximal mean-square error
   `Papers.arxiv_2211_05496.maxMse`, exact fine flow `Papers.arxiv_2211_05496.IsExactFlowOn`,
   coarse defect Lipschitz bound `Papers.arxiv_2211_05496.HasCoarseDefectBound`, propagator
   Lipschitz continuity `Papers.arxiv_2211_05496.HasPropagatorLipschitz`, uniform absolute
   moment bounds `Papers.arxiv_2211_05496.HasBoundedMoments`, and standard Gaussian and unit-cube
   uniform random vector predicates `Papers.arxiv_2211_05496.IsStdGaussianVec` and
   `Papers.arxiv_2211_05496.IsUnitUniformVec` with product-measure models and non-vacuity and
   non-tautology witnesses.

## Main declarations

- `Papers.arxiv_2211_05496.meshStep`, `Papers.arxiv_2211_05496.meshNode`,
  `Papers.arxiv_2211_05496.meshNode_meshStep_self`: uniform slice width $\Delta T = (T - t_0) / N$
  and grid nodes $t_n = t_0 + n \Delta T$.
- `Papers.arxiv_2211_05496.classicParareal`,
  `Papers.arxiv_2211_05496.classicParareal_eq_seqTraj_of_le`,
  `Papers.arxiv_2211_05496.MeetsStoppingCriterion`,
  `Papers.arxiv_2211_05496.meetsStoppingCriterion_classicParareal`: autonomous classic parareal
  iteration, exactness for $n \le k$, and iterate-difference stopping criterion.
- `Papers.arxiv_2211_05496.perturbedPararealStep`, `Papers.arxiv_2211_05496.spararealIter`,
  `Papers.arxiv_2211_05496.spararealIter_zero_noise`,
  `Papers.arxiv_2211_05496.spararealIter_eq_seqTraj_of_le`: single perturbed predictor–corrector
  sweep and state-independent SParareal iteration.
- `Papers.arxiv_2211_05496.sampledPerturbation`,
  `Papers.arxiv_2211_05496.coarse_add_defect_eq_add_sampledPerturbation`,
  `Papers.arxiv_2211_05496.SamplingRule`, `Papers.arxiv_2211_05496.samplingStd`,
  `Papers.arxiv_2211_05496.uniformRescale`, `Papers.arxiv_2211_05496.sampledAlpha`,
  `Papers.arxiv_2211_05496.spararealSamplingIter`,
  `Papers.arxiv_2211_05496.spararealSamplingIter_eq_seqTraj_of_le`,
  `Papers.arxiv_2211_05496.sampledPerturbation_spararealSamplingIter_eq_zero_of_le`:
  defect-perturbation reformulation, componentwise Gaussian and uniform sampling rules on
  $\mathbb{R}^d$, and state-dependent SParareal iteration.
- `Papers.arxiv_2211_05496.mse`, `Papers.arxiv_2211_05496.maxMse`,
  `Papers.arxiv_2211_05496.IsExactFlowOn`, `Papers.arxiv_2211_05496.HasCoarseDefectBound`,
  `Papers.arxiv_2211_05496.HasPropagatorLipschitz`,
  `Papers.arxiv_2211_05496.HasBoundedMoments`, `Papers.arxiv_2211_05496.IsStdGaussianVec`,
  `Papers.arxiv_2211_05496.IsUnitUniformVec`, `Papers.arxiv_2211_05496.stdGaussianPiMeasure`,
  `Papers.arxiv_2211_05496.unitUniformPiMeasure`: mean-square error functionals, convergence
  hypotheses, and coordinatewise independent Gaussian and uniform laws.

## Source correspondence

- Section 2.1 (`2_Parareal.tex:3–15`): `Papers.arxiv_2211_05496.meshStep`,
  `Papers.arxiv_2211_05496.meshStep_pos`, `Papers.arxiv_2211_05496.meshNode`,
  `Papers.arxiv_2211_05496.meshNode_meshStep_self`.
- Definition 2.1 (`2_Parareal.tex:39–46`): `Papers.arxiv_2211_05496.classicParareal`,
  `Papers.arxiv_2211_05496.classicParareal_succ_succ`.
- Eq. (2.6) (`2_Parareal.tex:51–56`):
  `Papers.arxiv_2211_05496.MeetsStoppingCriterion`,
  `Papers.arxiv_2211_05496.meetsStoppingCriterion_classicParareal`,
  `Papers.arxiv_2211_05496.exists_meetsStoppingCriterion`,
  `Papers.arxiv_2211_05496.exists_not_meetsStoppingCriterion`.
- Remark 2.2 (`2_Parareal.tex:59–63`):
  `Papers.arxiv_2211_05496.classicParareal_eq_seqTraj_of_le`.
- Section 3.1 / Definition 3.1 and Eqs. (3.1)–(3.4)
  (`3_SParareal.tex:3–33`): `Papers.arxiv_2211_05496.perturbedPararealStep`,
  `Papers.arxiv_2211_05496.perturbedPararealStep_zero_noise`,
  `Papers.arxiv_2211_05496.spararealIter`,
  `Papers.arxiv_2211_05496.spararealIter_succ_iter_succ_slice`,
  `Papers.arxiv_2211_05496.spararealIter_zero_noise`,
  `Papers.arxiv_2211_05496.spararealIter_eq_seqTraj_of_le`,
  `Papers.arxiv_2211_05496.spararealIter_congr_of_lt`.
- Eq. (3.5) and Eq. (3.6) (`3_SParareal.tex:37–51`):
  `Papers.arxiv_2211_05496.sampledPerturbation`,
  `Papers.arxiv_2211_05496.coarse_add_defect_eq_add_sampledPerturbation`.
- Section 3.2 / Table 3.1 (`3_SParareal.tex:56–84`): `Papers.arxiv_2211_05496.SamplingRule`,
  `Papers.arxiv_2211_05496.samplingStd`, `Papers.arxiv_2211_05496.norm_samplingStd_eq_norm_sub`,
  `Papers.arxiv_2211_05496.uniformRescale`, `Papers.arxiv_2211_05496.sampledAlpha`,
  `Papers.arxiv_2211_05496.sampledAlpha_eq_of_eq`,
  `Papers.arxiv_2211_05496.spararealSamplingIter`,
  `Papers.arxiv_2211_05496.spararealSamplingIter_succ_iter_succ_slice`,
  `Papers.arxiv_2211_05496.spararealSamplingIter_eq_seqTraj_of_le`,
  `Papers.arxiv_2211_05496.sampledAlpha_spararealSamplingIter_eq_of_le`,
  `Papers.arxiv_2211_05496.sampledPerturbation_spararealSamplingIter_eq_zero_of_le`,
  `Papers.arxiv_2211_05496.spararealSamplingIter_succ_iter_succ_slice_of_one_le`,
  `Papers.arxiv_2211_05496.IsStdGaussianVec`, `Papers.arxiv_2211_05496.IsUnitUniformVec`,
  `Papers.arxiv_2211_05496.stdGaussianPiMeasure`,
  `Papers.arxiv_2211_05496.unitUniformPiMeasure`.
- Eq. (4.1) and Eq. (4.2) (`4_Convergence.tex:5–12`):
  `Papers.arxiv_2211_05496.mse`, `Papers.arxiv_2211_05496.mse_nonneg`,
  `Papers.arxiv_2211_05496.mse_eq_zero_of_eq`, `Papers.arxiv_2211_05496.maxMse`,
  `Papers.arxiv_2211_05496.mse_le_maxMse`, `Papers.arxiv_2211_05496.maxMse_le_iff`,
  `Papers.arxiv_2211_05496.exists_mse_eq_maxMse`, `Papers.arxiv_2211_05496.maxMse_nonneg`.
- Assumption 4.1 (`4_Convergence.tex:17–22`):
  `Papers.arxiv_2211_05496.IsExactFlowOn`, `Papers.arxiv_2211_05496.IsExactFlowOn.eq_seqTraj`,
  `Papers.arxiv_2211_05496.isSeqTrajOn_iff_zero_and_isExactFlowOn`,
  `Papers.arxiv_2211_05496.exists_isExactFlowOn`,
  `Papers.arxiv_2211_05496.exists_not_isExactFlowOn`.
- Assumption 4.2 (`4_Convergence.tex:25–36`):
  `Papers.arxiv_2211_05496.HasCoarseDefectBound`,
  `Papers.arxiv_2211_05496.HasCoarseDefectBound.norm_sampledPerturbation_le`,
  `Papers.arxiv_2211_05496.exists_hasCoarseDefectBound`,
  `Papers.arxiv_2211_05496.exists_not_hasCoarseDefectBound`.
- Assumption 4.3 and Assumption 4.5
  (`4_Convergence.tex:42–48, 79–85`): `Papers.arxiv_2211_05496.HasPropagatorLipschitz`,
  `Papers.arxiv_2211_05496.hasPropagatorLipschitz_iff_lipschitzWith`,
  `Papers.arxiv_2211_05496.exists_hasPropagatorLipschitz`,
  `Papers.arxiv_2211_05496.exists_not_hasPropagatorLipschitz`.
- Assumption 4.4 (`4_Convergence.tex:67–72`):
  `Papers.arxiv_2211_05496.HasBoundedMoments`,
  `Papers.arxiv_2211_05496.HasBoundedMoments.integral_norm_sq_le`,
  `Papers.arxiv_2211_05496.hasBoundedMoments_zeroPad_lt`,
  `Papers.arxiv_2211_05496.exists_hasBoundedMoments`,
  `Papers.arxiv_2211_05496.exists_not_hasBoundedMoments`.

## Formalization notes

- In Assumption 4.4 (`4_Convergence.tex:68–71`), the moment-order upper bound
  $\tilde{r} \in \mathbb{N} \cup \{\infty\}$ is modeled faithfully by `rMax : ℕ∞` with
  `(r : ℕ∞) ≤ rMax`. Note that `rMax = 1` satisfies `1 ≤ r ≤ rMax` vacuously for `r = 2`, so
  mean-square error theorems using second moments (`r = 2`, as in
  `Papers.arxiv_2211_05496.HasBoundedMoments.integral_norm_sq_le`) require `(2 : ℕ∞) ≤ rMax`; see
  `Papers/arxiv_2211_05496/README.md` (`## Formalization Notes`).
- Assumption 4.4 (`4_Convergence.tex:67–72`) states moment bounds without specifying a horizon
  $N$, so `HasBoundedMoments` quantifies over all $1 \le k \le n$. On any finite horizon
  $0 \le n \le N$, `spararealIter` only queries $\xi^k_n$ for $1 \le k < n < N$, so a family
  bounded only on $1 \le k \le n < N$ agrees on $0 \le n \le N$ with its zero-padded extension
  satisfying `HasBoundedMoments` (`spararealIter_congr_of_lt`, `hasBoundedMoments_zeroPad_lt`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2211_05496

/-! ### 1. Uniform Time Mesh -/

section TimeMesh

/-- Uniform slice step size $\Delta T = (T - t_0) / N$ dividing $[t_0, T]$ into $N$ equal slices. -/
noncomputable def meshStep (t₀ T : ℝ) (N : ℕ) : ℝ := (T - t₀) / N

lemma meshStep_def (t₀ T : ℝ) (N : ℕ) : meshStep t₀ T N = (T - t₀) / N := by rfl

/-- The uniform slice step size $\Delta T = (T - t_0) / N$ is strictly positive whenever $t_0 < T$
and $0 < N$. -/
theorem meshStep_pos {t₀ T : ℝ} {N : ℕ} (ht : t₀ < T) (hN : 0 < N) : 0 < meshStep t₀ T N :=
  div_pos (sub_pos.mpr ht) (Nat.cast_pos.mpr hN)

/-- Uniform time-mesh node $t_n = t_0 + n \Delta T$ at slice index $n \in \mathbb{N}$. -/
def meshNode (t₀ ΔT : ℝ) (n : ℕ) : ℝ := t₀ + n * ΔT

lemma meshNode_def (t₀ ΔT : ℝ) (n : ℕ) : meshNode t₀ ΔT n = t₀ + n * ΔT := by rfl

@[simp, grind =]
lemma meshNode_zero (t₀ ΔT : ℝ) : meshNode t₀ ΔT 0 = t₀ := by simp [meshNode]

lemma meshNode_succ (t₀ ΔT : ℝ) (n : ℕ) : meshNode t₀ ΔT (n + 1) = meshNode t₀ ΔT n + ΔT := by
  rw [meshNode_def, meshNode_def, Nat.cast_add, Nat.cast_one]; ring

/-- For $N \neq 0$, the $N$-th uniform mesh node with step size `meshStep t₀ T N` equals the
terminal time $T$. -/
theorem meshNode_meshStep_self (t₀ T : ℝ) {N : ℕ} (hN : N ≠ 0) :
    meshNode t₀ (meshStep t₀ T N) N = T := by
  rw [meshNode_def, meshStep_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN), add_sub_cancel]

end TimeMesh

/-! ### 2. Autonomous Classic Parareal and Stopping Criterion -/

section ClassicParareal

variable {E : Type*} [AddCommGroup E]

/-- Autonomous classic parareal iterate family $U^k_n$ on a commutative additive group $E$ with
coarse propagator $G : E \to E$, fine propagator $F : E \to E$, and initial state $u_0 \in E$,
initialized by the coarse sequential rollout $U^0 = \mathcal{T}_G(u_0)$. -/
def classicParareal (G F : E → E) (u₀ : E) : ℕ → ℕ → E :=
  pararealIter (fun _ ↦ G) (fun _ ↦ F) u₀ (seqTraj (fun _ ↦ G) u₀)

lemma classicParareal_def (G F : E → E) (u₀ : E) :
    classicParareal G F u₀ = pararealIter (fun _ ↦ G) (fun _ ↦ F) u₀ (seqTraj (fun _ ↦ G) u₀) :=
      by rfl

@[simp, grind =]
lemma classicParareal_zero_iter (G F : E → E) (u₀ : E) (n : ℕ) :
    classicParareal G F u₀ 0 n = seqTraj (fun _ ↦ G) u₀ n := by rfl

@[simp, grind =]
lemma classicParareal_zero_slice (G F : E → E) (u₀ : E) (k : ℕ) :
    classicParareal G F u₀ k 0 = u₀ := by
  cases k <;> simp [classicParareal]

/-- Predictor–corrector update
$U^{k+1}_{n+1} = G(U^{k+1}_n) + (F(U^k_n) - G(U^k_n))$ for `classicParareal`. -/
@[simp, grind =]
lemma classicParareal_succ_succ (G F : E → E) (u₀ : E) (k n : ℕ) :
    classicParareal G F u₀ (k + 1) (n + 1) =
      G (classicParareal G F u₀ (k + 1) n) +
        (F (classicParareal G F u₀ k n) - G (classicParareal G F u₀ k n)) := by
  simp [classicParareal]

/-- Exact finite-step prefix convergence of `classicParareal`: at every slice $n \le k$,
the $k$-th parareal iterate equals the fine sequential rollout $\mathcal{T}_F(u_0)(n)$. -/
theorem classicParareal_eq_seqTraj_of_le (G F : E → E) (u₀ : E) {k n : ℕ} (hn : n ≤ k) :
    classicParareal G F u₀ k n = seqTraj (fun _ ↦ F) u₀ n :=
  pararealIter_seqTraj_eq_seqTraj_of_le (fun _ ↦ G) (fun _ ↦ F) u₀ hn

end ClassicParareal

section StoppingCriterionSeminormed

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Consecutive-iterate stopping criterion up to slice index $I$ at sweep $k \ge 1$ with tolerance
$\varepsilon \in \mathbb{R}$: $\|U^k_n - U^{k-1}_n\| < \varepsilon$ for every $1 \le n \le I$. -/
def MeetsStoppingCriterion (ε : ℝ) (I k : ℕ) (U : ℕ → ℕ → E) : Prop :=
  1 ≤ k ∧ ∀ n, 1 ≤ n → n ≤ I → ‖U k n - U (k - 1) n‖ < ε

lemma meetsStoppingCriterion_def (ε : ℝ) (I k : ℕ) (U : ℕ → ℕ → E) :
    MeetsStoppingCriterion ε I k U = (1 ≤ k ∧ ∀ n, 1 ≤ n → n ≤ I → ‖U k n - U (k - 1) n‖ < ε) :=
      by rfl

@[grind =]
lemma meetsStoppingCriterion_iff (ε : ℝ) (I k : ℕ) (U : ℕ → ℕ → E) :
    MeetsStoppingCriterion ε I k U ↔ 1 ≤ k ∧ ∀ n, 1 ≤ n → n ≤ I → ‖U k n - U (k - 1) n‖ < ε :=
  by exact Iff.rfl

lemma MeetsStoppingCriterion.one_le_iter {ε : ℝ} {I k : ℕ} {U : ℕ → ℕ → E}
    (h : MeetsStoppingCriterion ε I k U) : 1 ≤ k := h.1

lemma MeetsStoppingCriterion.norm_sub_lt {ε : ℝ} {I k : ℕ} {U : ℕ → ℕ → E}
    (h : MeetsStoppingCriterion ε I k U) {n : ℕ} (hn1 : 1 ≤ n) (hnI : n ≤ I) :
    ‖U k n - U (k - 1) n‖ < ε := h.2 n hn1 hnI

/-- Unconditional termination of `classicParareal` at sweep $N + 1$: because both sweeps
$N$ and $N + 1$ coincide with $\mathcal{T}_F(u_0)$ on $\{0, \dots, N\}$, consecutive differences
vanish identically up to any horizon $I \le N$, satisfying `MeetsStoppingCriterion` for every
$\varepsilon > 0$. -/
theorem meetsStoppingCriterion_classicParareal (G F : E → E) (u₀ : E) {ε : ℝ} (hε : 0 < ε)
    {I N : ℕ} (hIN : I ≤ N) :
    MeetsStoppingCriterion ε I (N + 1) (classicParareal G F u₀) := by
  refine ⟨Nat.le_add_left 1 N, fun n _ hnI ↦ ?_⟩
  have hnN : n ≤ N := hnI.trans hIN
  rw [Nat.add_sub_cancel, classicParareal_eq_seqTraj_of_le G F u₀ (Nat.le_succ_of_le hnN),
    classicParareal_eq_seqTraj_of_le G F u₀ hnN, sub_self, norm_zero]
  exact hε

/-- On any nonempty seminormed commutative additive group $E$, every tolerance $\varepsilon > 0$
and slice bound $I \in \mathbb{N}$ admit an iterate family and sweep $k$ satisfying
`MeetsStoppingCriterion`. -/
theorem exists_meetsStoppingCriterion [Nonempty E] {ε : ℝ} (hε : 0 < ε) (I : ℕ) :
    ∃ (k : ℕ) (U : ℕ → ℕ → E), MeetsStoppingCriterion ε I k U :=
  let ⟨u₀⟩ := ‹Nonempty E›
  ⟨I + 1, classicParareal id id u₀, meetsStoppingCriterion_classicParareal id id u₀ hε le_rfl⟩

end StoppingCriterionSeminormed

section StoppingCriterionNormed

/-- On any nontrivial normed commutative additive group $E$, for every horizon $I \ge 1$ and sweep
$k \ge 1$, there exist a positive tolerance $\varepsilon > 0$ and an iterate family $U$ that fail
`MeetsStoppingCriterion` at $(I, k)$. -/
theorem exists_not_meetsStoppingCriterion {E : Type*} [NormedAddCommGroup E] [Nontrivial E]
    {I k : ℕ} (hI : 1 ≤ I) (hk : 1 ≤ k) :
    ∃ (ε : ℝ) (U : ℕ → ℕ → E), 0 < ε ∧ ¬ MeetsStoppingCriterion ε I k U := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne E
  refine ⟨‖x - y‖, fun m _ ↦ if m = k then x else y, norm_sub_pos_iff.mpr hxy, fun h ↦ ?_⟩
  have hlt := h.norm_sub_lt le_rfl hI
  rw [ite_eq_left rfl, ite_eq_right (by omega : k - 1 ≠ k)] at hlt
  exact lt_irrefl _ hlt

end StoppingCriterionNormed

/-! ### 3. Perturbed Sweeps and State-Independent Stochastic Parareal -/

section StateIndependentSParareal

variable {Ω E : Type*} [AddCommGroup E]

/-- Single perturbed parareal predictor–corrector sweep on a commutative additive group $E$,
mapping a previous random trajectory $U_{\mathrm{prev}} : \mathbb{N} \to \Omega \to E$ and additive
slice perturbations $\xi : \mathbb{N} \to \Omega \to E$ recursively via $V_0(\omega) = u_0$ and
$V_{n+1}(\omega) = G(V_n(\omega)) + (F(U_{\mathrm{prev}}(n, \omega)) -
G(U_{\mathrm{prev}}(n, \omega))) + \xi_n(\omega)$. -/
def perturbedPararealStep (G F : E → E) (u₀ : E) (Uprev : ℕ → Ω → E) (ξ : ℕ → Ω → E) :
    ℕ → Ω → E
  | 0 => fun _ ↦ u₀
  | n + 1 => fun ω ↦
      G (perturbedPararealStep G F u₀ Uprev ξ n ω) + (F (Uprev n ω) - G (Uprev n ω)) + ξ n ω

lemma perturbedPararealStep_def (G F : E → E) (u₀ : E) (Uprev ξ : ℕ → Ω → E) (n : ℕ) :
    perturbedPararealStep G F u₀ Uprev ξ n =
      match n with
      | 0 => fun _ ↦ u₀
      | m + 1 => fun ω ↦
          G (perturbedPararealStep G F u₀ Uprev ξ m ω) +
            (F (Uprev m ω) - G (Uprev m ω)) + ξ m ω := by
  cases n <;> rfl

@[simp, grind =]
lemma perturbedPararealStep_zero (G F : E → E) (u₀ : E) (Uprev ξ : ℕ → Ω → E) (ω : Ω) :
    perturbedPararealStep G F u₀ Uprev ξ 0 ω = u₀ := by rfl

@[simp, grind =]
lemma perturbedPararealStep_succ (G F : E → E) (u₀ : E) (Uprev ξ : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    perturbedPararealStep G F u₀ Uprev ξ (n + 1) ω =
      G (perturbedPararealStep G F u₀ Uprev ξ n ω) + (F (Uprev n ω) - G (Uprev n ω)) + ξ n ω :=
        by rfl

/-- With zero additive noise $\xi = 0$, `perturbedPararealStep` reduces samplewise to
deterministic `pararealStep`. -/
theorem perturbedPararealStep_zero_noise (G F : E → E) (u₀ : E) (Uprev : ℕ → Ω → E)
    (n : ℕ) (ω : Ω) :
    perturbedPararealStep G F u₀ Uprev 0 n ω =
      pararealStep (fun _ ↦ G) (fun _ ↦ F) u₀ (fun m ↦ Uprev m ω) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

/-- State-independent stochastic parareal (SParareal) iterate family $U^k_n(\omega)$ on a
commutative additive group $E$: sweep $0$ is the coarse rollout $\mathcal{T}_G(u_0)$, sweep $1$ is
the deterministic first parareal sweep, and for $m \ge 0$, sweep $m + 2$ applies
`perturbedPararealStep` to sweep $m + 1$ with noise $\xi^{m+1}_n(\omega)$ restricted to slices
$n > m + 1$ (vanishing for $n \le m + 1$, in particular at $n = m + 1$). -/
def spararealIter (G F : E → E) (u₀ : E) (ξ : ℕ → ℕ → Ω → E) : ℕ → ℕ → Ω → E
  | 0 => fun n _ ↦ seqTraj (fun _ ↦ G) u₀ n
  | 1 => fun n _ ↦ classicParareal G F u₀ 1 n
  | k + 2 =>
      perturbedPararealStep G F u₀ (spararealIter G F u₀ ξ (k + 1))
        (fun n ω ↦ if k + 1 < n then ξ (k + 1) n ω else 0)

lemma spararealIter_def (G F : E → E) (u₀ : E) (ξ : ℕ → ℕ → Ω → E) (k : ℕ) :
    spararealIter G F u₀ ξ k =
      match k with
      | 0 => fun n _ ↦ seqTraj (fun _ ↦ G) u₀ n
      | 1 => fun n _ ↦ classicParareal G F u₀ 1 n
      | m + 2 =>
          perturbedPararealStep G F u₀ (spararealIter G F u₀ ξ (m + 1))
            (fun n ω ↦ if m + 1 < n then ξ (m + 1) n ω else 0) := by
  rcases k with _ | _ | m <;> rfl

@[simp, grind =]
lemma spararealIter_zero_iter (G F : E → E) (u₀ : E) (ξ : ℕ → ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    spararealIter G F u₀ ξ 0 n ω = seqTraj (fun _ ↦ G) u₀ n := by rfl

@[simp, grind =]
lemma spararealIter_one_iter (G F : E → E) (u₀ : E) (ξ : ℕ → ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    spararealIter G F u₀ ξ 1 n ω = classicParareal G F u₀ 1 n := by rfl

@[simp, grind =]
lemma spararealIter_add_two_iter (G F : E → E) (u₀ : E) (ξ : ℕ → ℕ → Ω → E)
    (k n : ℕ) (ω : Ω) :
    spararealIter G F u₀ ξ (k + 2) n ω =
      perturbedPararealStep G F u₀ (spararealIter G F u₀ ξ (k + 1))
        (fun m ω' ↦ if k + 1 < m then ξ (k + 1) m ω' else 0) n ω := by rfl

@[simp, grind =]
lemma spararealIter_zero_slice (G F : E → E) (u₀ : E) (ξ : ℕ → ℕ → Ω → E) (k : ℕ) (ω : Ω) :
    spararealIter G F u₀ ξ k 0 ω = u₀ := by
  rcases k with _ | _ | k <;> simp

lemma spararealIter_one_succ_slice (G F : E → E) (u₀ : E) (ξ : ℕ → ℕ → Ω → E)
    (n : ℕ) (ω : Ω) :
    spararealIter G F u₀ ξ 1 (n + 1) ω =
      G (spararealIter G F u₀ ξ 1 n ω) +
        (F (spararealIter G F u₀ ξ 0 n ω) - G (spararealIter G F u₀ ξ 0 n ω)) := by
  simp

/-- Stochastic predictor–corrector recurrence of `spararealIter` for $k \ge 1$:
$U^{k+1}_{n+1}(\omega) = G(U^{k+1}_n(\omega)) + (F(U^k_n(\omega)) - G(U^k_n(\omega))) +
\mathbf{1}_{k < n}\,\xi^k_n(\omega)$. -/
theorem spararealIter_succ_iter_succ_slice (G F : E → E) (u₀ : E) (ξ : ℕ → ℕ → Ω → E)
    {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (ω : Ω) :
    spararealIter G F u₀ ξ (k + 1) (n + 1) ω =
      G (spararealIter G F u₀ ξ (k + 1) n ω) +
        (F (spararealIter G F u₀ ξ k n ω) - G (spararealIter G F u₀ ξ k n ω)) +
        if k < n then ξ k n ω else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp

/-- With identically zero noise $\xi = 0$, `spararealIter` coincides at every sweep,
slice, and sample with deterministic `classicParareal`. -/
theorem spararealIter_zero_noise (G F : E → E) (u₀ : E) (k n : ℕ) (ω : Ω) :
    spararealIter G F u₀ 0 k n ω = classicParareal G F u₀ k n := by
  induction k using Nat.twoStepInduction generalizing n with
  | zero => simp
  | one => simp
  | more k _ ih1 =>
    have hzero :
        (fun m (ω' : Ω) ↦ if k + 1 < m then (0 : ℕ → ℕ → Ω → E) (k + 1) m ω' else 0) = 0 := by
      ext m ω'; simp
    have hfun : (fun m ↦ spararealIter G F u₀ 0 (k + 1) m ω) = classicParareal G F u₀ (k + 1) := by
      ext m; exact ih1 m
    rw [spararealIter_add_two_iter, hzero, perturbedPararealStep_zero_noise, hfun]
    exact (congr_fun (pararealIter_succ (fun _ ↦ G) (fun _ ↦ F) u₀
      (seqTraj (fun _ ↦ G) u₀) (k + 1)) n).symm

/-- Exact finite-step prefix convergence of `spararealIter`: for every sample $\omega$
and every slice $n \le k$, $U^k_n(\omega)$ equals the deterministic fine rollout
$\mathcal{T}_F(u_0)(n)$. -/
theorem spararealIter_eq_seqTraj_of_le (G F : E → E) (u₀ : E) (ξ : ℕ → ℕ → Ω → E)
    {k n : ℕ} (hn : n ≤ k) (ω : Ω) :
    spararealIter G F u₀ ξ k n ω = seqTraj (fun _ ↦ F) u₀ n := by
  induction k using Nat.twoStepInduction generalizing n with
  | zero =>
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn
    simp
  | one =>
    rw [spararealIter_one_iter]
    exact classicParareal_eq_seqTraj_of_le G F u₀ hn
  | more k _ ih1 =>
    induction n with
    | zero => simp
    | succ m ihm =>
      have hm_le : m ≤ k + 1 := Nat.le_of_succ_le_succ hn
      rw [spararealIter_succ_iter_succ_slice G F u₀ ξ (Nat.le_add_left 1 k) m ω,
        ite_eq_right (not_lt.mpr hm_le), add_zero, ihm (Nat.le_succ_of_le hm_le), ih1 hm_le,
        add_sub_cancel, seqTraj_succ]

/-- Finite-horizon perturbation congruence for `spararealIter`: if two perturbation families
agree on $1 \le j < m < N$, then `spararealIter` agrees identically for all sweeps $k$ and all
slices $n \le N$. -/
theorem spararealIter_congr_of_lt (G F : E → E) (u₀ : E) {ξ₁ ξ₂ : ℕ → ℕ → Ω → E}
    {N : ℕ} (hξ : ∀ j m ω, 1 ≤ j → j < m → m < N → ξ₁ j m ω = ξ₂ j m ω)
    (k : ℕ) {n : ℕ} (hn : n ≤ N) (ω : Ω) :
    spararealIter G F u₀ ξ₁ k n ω = spararealIter G F u₀ ξ₂ k n ω := by
  induction k using Nat.twoStepInduction generalizing n with
  | zero => simp
  | one => simp
  | more k _ ih1 =>
    induction n with
    | zero => simp
    | succ m ihm =>
      have hmN : m < N := hn
      rw [spararealIter_succ_iter_succ_slice G F u₀ ξ₁ (Nat.le_add_left 1 k) m ω,
        spararealIter_succ_iter_succ_slice G F u₀ ξ₂ (Nat.le_add_left 1 k) m ω,
        ihm hmN.le, ih1 hmN.le]
      by_cases hlt : k + 1 < m
      · simp only [hlt, ↓reduceIte, hξ (k + 1) m ω (Nat.le_add_left 1 k) hlt hmN]
      · simp only [hlt, ↓reduceIte]

/-- Sampled defect-difference perturbation
$\Xi(u, \alpha) = (F(\alpha) - G(\alpha)) - (F(u) - G(u))$ on a commutative additive group $E$. -/
@[expose] def sampledPerturbation (G F : E → E) (u α : E) : E := (F α - G α) - (F u - G u)

lemma sampledPerturbation_def (G F : E → E) (u α : E) :
    sampledPerturbation G F u α = (F α - G α) - (F u - G u) := by rfl

@[simp, grind =]
lemma sampledPerturbation_self (G F : E → E) (u : E) : sampledPerturbation G F u u = 0 :=
  sub_self _

/-- Algebraic equivalence between evaluating the defect $F(\alpha) - G(\alpha)$ directly at a
sampled state $\alpha$ and adding `sampledPerturbation G F u α` outside the unperturbed
predictor–corrector update $G(v) + (F(u) - G(u))$. -/
theorem coarse_add_defect_eq_add_sampledPerturbation (G F : E → E) (v u α : E) :
    G v + (F α - G α) = G v + (F u - G u) + sampledPerturbation G F u α := by
  rw [sampledPerturbation_def, add_assoc, add_sub_cancel]

end StateIndependentSParareal

/-! ### 4. State-Dependent Sampling Rules on `Fin d → ℝ` -/

section SamplingRules

/-- Enumeration of the four uncorrelated componentwise state-dependent sampling rules for
stochastic parareal on $\mathbb{R}^d$. -/
inductive SamplingRule : Type
  /-- Gaussian perturbation centered at the propagated previous-sweep state $F(U^{k-1}_{n-1})$. -/
  | rule1
  /-- Gaussian perturbation centered at the current-sweep state $U^k_n$. -/
  | rule2
  /-- Rescaled uniform perturbation centered at the propagated previous-sweep state
  $F(U^{k-1}_{n-1})$. -/
  | rule3
  /-- Rescaled uniform perturbation centered at the current-sweep state $U^k_n$. -/
  | rule4
  deriving DecidableEq

variable {d : ℕ}

/-- Componentwise marginal standard deviation vector
$\sigma(u_{\mathrm{curr}}, u_{\mathrm{prev}}) = |G(u_{\mathrm{curr}}) - G(u_{\mathrm{prev}})|$ on
$\mathbb{R}^d$. -/
@[expose] def samplingStd (G : (Fin d → ℝ) → (Fin d → ℝ)) (uCurr uPrev : Fin d → ℝ) : Fin d → ℝ :=
  |G uCurr - G uPrev|

lemma samplingStd_def (G : (Fin d → ℝ) → (Fin d → ℝ)) (uCurr uPrev : Fin d → ℝ) :
    samplingStd G uCurr uPrev = |G uCurr - G uPrev| := by rfl

@[simp, grind =]
lemma samplingStd_apply (G : (Fin d → ℝ) → (Fin d → ℝ)) (uCurr uPrev : Fin d → ℝ) (i : Fin d) :
    samplingStd G uCurr uPrev i = |G uCurr i - G uPrev i| := by rfl

@[simp]
lemma samplingStd_self (G : (Fin d → ℝ) → (Fin d → ℝ)) (u : Fin d → ℝ) :
    samplingStd G u u = 0 := by ext i; simp

/-- The $L^\infty$ norm of `samplingStd G uCurr uPrev` equals
$\|G(u_{\mathrm{curr}}) - G(u_{\mathrm{prev}})\|$. -/
theorem norm_samplingStd_eq_norm_sub (G : (Fin d → ℝ) → (Fin d → ℝ))
    (uCurr uPrev : Fin d → ℝ) :
    ‖samplingStd G uCurr uPrev‖ = ‖G uCurr - G uPrev‖ := by
  have h : ∀ i : Fin d, ‖samplingStd G uCurr uPrev i‖₊ = ‖(G uCurr - G uPrev) i‖₊ :=
    fun i ↦ NNReal.eq (by simp)
  simp only [Pi.norm_def, h]

/-- Affine rescaling $w \mapsto \sqrt{3}(2w - \mathbf{1})$ mapping $[0, 1]^d$ to
$[-\sqrt{3}, \sqrt{3}]^d$ with zero mean and unit marginal variance. -/
noncomputable def uniformRescale (w : Fin d → ℝ) : Fin d → ℝ :=
  Real.sqrt 3 • ((2 : ℝ) • w - 1)

lemma uniformRescale_def (w : Fin d → ℝ) :
    uniformRescale w = Real.sqrt 3 • ((2 : ℝ) • w - 1) := by rfl

@[simp, grind =]
lemma uniformRescale_apply (w : Fin d → ℝ) (i : Fin d) :
    uniformRescale w i = Real.sqrt 3 * (2 * w i - 1) := by simp [uniformRescale]

/-- Sampled state $\alpha$ produced by `rule : SamplingRule` from coarse and fine propagators
$G, F : \mathbb{R}^d \to \mathbb{R}^d$, previous-slice states $u_{\mathrm{prevSlice}}$
($U^{k-1}_{n-1}$) and $u_{\mathrm{currSlice}}$ ($U^k_{n-1}$), current state $u_{\mathrm{curr}}$
($U^k_n$), and raw noise vector `raw` ($z^k_n$ or $w^k_n$). -/
noncomputable def sampledAlpha (rule : SamplingRule) (G F : (Fin d → ℝ) → (Fin d → ℝ))
    (uPrevSlice uCurrSlice uCurr raw : Fin d → ℝ) : Fin d → ℝ :=
  match rule with
  | .rule1 => F uPrevSlice + samplingStd G uCurrSlice uPrevSlice * raw
  | .rule2 => uCurr + samplingStd G uCurrSlice uPrevSlice * raw
  | .rule3 => F uPrevSlice + samplingStd G uCurrSlice uPrevSlice * uniformRescale raw
  | .rule4 => uCurr + samplingStd G uCurrSlice uPrevSlice * uniformRescale raw

lemma sampledAlpha_def (rule : SamplingRule) (G F : (Fin d → ℝ) → (Fin d → ℝ))
    (uPrevSlice uCurrSlice uCurr raw : Fin d → ℝ) :
    sampledAlpha rule G F uPrevSlice uCurrSlice uCurr raw =
      match rule with
      | .rule1 => F uPrevSlice + samplingStd G uCurrSlice uPrevSlice * raw
      | .rule2 => uCurr + samplingStd G uCurrSlice uPrevSlice * raw
      | .rule3 => F uPrevSlice + samplingStd G uCurrSlice uPrevSlice * uniformRescale raw
      | .rule4 => uCurr + samplingStd G uCurrSlice uPrevSlice * uniformRescale raw := by
  cases rule <;> rfl

@[simp, grind =]
lemma sampledAlpha_rule1 (G F : (Fin d → ℝ) → (Fin d → ℝ))
    (uPrevSlice uCurrSlice uCurr raw : Fin d → ℝ) :
    sampledAlpha .rule1 G F uPrevSlice uCurrSlice uCurr raw =
      F uPrevSlice + samplingStd G uCurrSlice uPrevSlice * raw := by rfl

@[simp, grind =]
lemma sampledAlpha_rule2 (G F : (Fin d → ℝ) → (Fin d → ℝ))
    (uPrevSlice uCurrSlice uCurr raw : Fin d → ℝ) :
    sampledAlpha .rule2 G F uPrevSlice uCurrSlice uCurr raw =
      uCurr + samplingStd G uCurrSlice uPrevSlice * raw := by rfl

@[simp, grind =]
lemma sampledAlpha_rule3 (G F : (Fin d → ℝ) → (Fin d → ℝ))
    (uPrevSlice uCurrSlice uCurr raw : Fin d → ℝ) :
    sampledAlpha .rule3 G F uPrevSlice uCurrSlice uCurr raw =
      F uPrevSlice + samplingStd G uCurrSlice uPrevSlice * uniformRescale raw := by rfl

@[simp, grind =]
lemma sampledAlpha_rule4 (G F : (Fin d → ℝ) → (Fin d → ℝ))
    (uPrevSlice uCurrSlice uCurr raw : Fin d → ℝ) :
    sampledAlpha .rule4 G F uPrevSlice uCurrSlice uCurr raw =
      uCurr + samplingStd G uCurrSlice uPrevSlice * uniformRescale raw := by rfl

/-- Whenever $u_{\mathrm{currSlice}} = u_{\mathrm{prevSlice}}$ and
$u_{\mathrm{curr}} = F(u_{\mathrm{prevSlice}})$, the standard deviation `samplingStd` vanishes and
all four sampling rules collapse identically to $u_{\mathrm{curr}}$ regardless of `raw`. -/
theorem sampledAlpha_eq_of_eq (rule : SamplingRule) (G F : (Fin d → ℝ) → (Fin d → ℝ))
    {uPrevSlice uCurrSlice uCurr : Fin d → ℝ} (raw : Fin d → ℝ)
    (hSlice : uCurrSlice = uPrevSlice) (hCurr : uCurr = F uPrevSlice) :
    sampledAlpha rule G F uPrevSlice uCurrSlice uCurr raw = uCurr := by
  cases rule <;> simp [hSlice, hCurr]

end SamplingRules

end Papers.arxiv_2211_05496

end

public section

namespace Papers.arxiv_2211_05496

section SamplingIter

variable {d : ℕ} {Ω : Type*}

private noncomputable def spararealSamplingPair (rule : SamplingRule)
    (G F : (Fin d → ℝ) → (Fin d → ℝ)) (u₀ : Fin d → ℝ) (raw : ℕ → ℕ → Ω → Fin d → ℝ) :
    ℕ → (ℕ → Ω → Fin d → ℝ) × (ℕ → Ω → Fin d → ℝ)
  | 0 =>
      (fun n _ ↦ seqTraj (fun _ ↦ G) u₀ n,
       fun n _ ↦ classicParareal G F u₀ 1 n)
  | k + 1 =>
      let prev := spararealSamplingPair rule G F u₀ raw k
      (prev.2,
       perturbedPararealStep G F u₀ prev.2 fun n ω ↦
         if k + 1 < n then
           sampledPerturbation G F (prev.2 n ω)
             (sampledAlpha rule G F (prev.1 (n - 1) ω) (prev.2 (n - 1) ω)
               (prev.2 n ω) (raw (k + 1) n ω))
         else 0)

/-- State-dependent stochastic parareal iterate family $U^k_n(\omega)$ on $\mathbb{R}^d$ driven by
`rule : SamplingRule` and raw noise draws `raw : ℕ → ℕ → Ω → Fin d → ℝ`. -/
noncomputable def spararealSamplingIter (rule : SamplingRule)
    (G F : (Fin d → ℝ) → (Fin d → ℝ)) (u₀ : Fin d → ℝ) (raw : ℕ → ℕ → Ω → Fin d → ℝ)
    (k : ℕ) : ℕ → Ω → Fin d → ℝ :=
  (spararealSamplingPair rule G F u₀ raw k).1

lemma spararealSamplingIter_def (rule : SamplingRule) (G F : (Fin d → ℝ) → (Fin d → ℝ))
    (u₀ : Fin d → ℝ) (raw : ℕ → ℕ → Ω → Fin d → ℝ) (k : ℕ) :
    spararealSamplingIter rule G F u₀ raw k =
      match k with
      | 0 => fun n _ ↦ seqTraj (fun _ ↦ G) u₀ n
      | 1 => fun n _ ↦ classicParareal G F u₀ 1 n
      | m + 2 =>
          perturbedPararealStep G F u₀ (spararealSamplingIter rule G F u₀ raw (m + 1)) fun n ω ↦
            if m + 1 < n then
              sampledPerturbation G F (spararealSamplingIter rule G F u₀ raw (m + 1) n ω)
                (sampledAlpha rule G F
                  (spararealSamplingIter rule G F u₀ raw m (n - 1) ω)
                  (spararealSamplingIter rule G F u₀ raw (m + 1) (n - 1) ω)
                  (spararealSamplingIter rule G F u₀ raw (m + 1) n ω)
                  (raw (m + 1) n ω))
            else 0 := by
  rcases k with _ | _ | m <;> rfl

@[simp, grind =]
lemma spararealSamplingIter_zero_iter (rule : SamplingRule) (G F : (Fin d → ℝ) → (Fin d → ℝ))
    (u₀ : Fin d → ℝ) (raw : ℕ → ℕ → Ω → Fin d → ℝ) (n : ℕ) (ω : Ω) :
    spararealSamplingIter rule G F u₀ raw 0 n ω = seqTraj (fun _ ↦ G) u₀ n := by rfl

@[simp, grind =]
lemma spararealSamplingIter_one_iter (rule : SamplingRule) (G F : (Fin d → ℝ) → (Fin d → ℝ))
    (u₀ : Fin d → ℝ) (raw : ℕ → ℕ → Ω → Fin d → ℝ) (n : ℕ) (ω : Ω) :
    spararealSamplingIter rule G F u₀ raw 1 n ω = classicParareal G F u₀ 1 n := by rfl

lemma spararealSamplingIter_add_two_iter (rule : SamplingRule) (G F : (Fin d → ℝ) → (Fin d → ℝ))
    (u₀ : Fin d → ℝ) (raw : ℕ → ℕ → Ω → Fin d → ℝ) (k n : ℕ) (ω : Ω) :
    spararealSamplingIter rule G F u₀ raw (k + 2) n ω =
      perturbedPararealStep G F u₀ (spararealSamplingIter rule G F u₀ raw (k + 1)) (fun m ω' ↦
        if k + 1 < m then
          sampledPerturbation G F (spararealSamplingIter rule G F u₀ raw (k + 1) m ω')
            (sampledAlpha rule G F
              (spararealSamplingIter rule G F u₀ raw k (m - 1) ω')
              (spararealSamplingIter rule G F u₀ raw (k + 1) (m - 1) ω')
              (spararealSamplingIter rule G F u₀ raw (k + 1) m ω')
              (raw (k + 1) m ω'))
        else 0) n ω := by rfl

@[simp, grind =]
lemma spararealSamplingIter_zero_slice (rule : SamplingRule) (G F : (Fin d → ℝ) → (Fin d → ℝ))
    (u₀ : Fin d → ℝ) (raw : ℕ → ℕ → Ω → Fin d → ℝ) (k : ℕ) (ω : Ω) :
    spararealSamplingIter rule G F u₀ raw k 0 ω = u₀ := by
  rcases k with _ | _ | k <;> simp [spararealSamplingIter_add_two_iter]

lemma spararealSamplingIter_one_succ_slice (rule : SamplingRule) (G F : (Fin d → ℝ) → (Fin d → ℝ))
    (u₀ : Fin d → ℝ) (raw : ℕ → ℕ → Ω → Fin d → ℝ) (n : ℕ) (ω : Ω) :
    spararealSamplingIter rule G F u₀ raw 1 (n + 1) ω =
      G (spararealSamplingIter rule G F u₀ raw 1 n ω) +
        (F (spararealSamplingIter rule G F u₀ raw 0 n ω) -
          G (spararealSamplingIter rule G F u₀ raw 0 n ω)) := by
  simp

/-- State-dependent SParareal recurrence for $k \ge 1$: advancing from slice $n$ to $n + 1$ at
sweep $k + 1$ adds the sampled defect perturbation when $k < n$ and zero otherwise. -/
@[simp, grind =]
theorem spararealSamplingIter_succ_iter_succ_slice (rule : SamplingRule)
    (G F : (Fin d → ℝ) → (Fin d → ℝ)) (u₀ : Fin d → ℝ) (raw : ℕ → ℕ → Ω → Fin d → ℝ)
    {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (ω : Ω) :
    spararealSamplingIter rule G F u₀ raw (k + 1) (n + 1) ω =
      G (spararealSamplingIter rule G F u₀ raw (k + 1) n ω) +
        (F (spararealSamplingIter rule G F u₀ raw k n ω) -
          G (spararealSamplingIter rule G F u₀ raw k n ω)) +
        if k < n then
          sampledPerturbation G F (spararealSamplingIter rule G F u₀ raw k n ω)
            (sampledAlpha rule G F
              (spararealSamplingIter rule G F u₀ raw (k - 1) (n - 1) ω)
              (spararealSamplingIter rule G F u₀ raw k (n - 1) ω)
              (spararealSamplingIter rule G F u₀ raw k n ω)
              (raw k n ω))
        else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- Exact finite-step prefix convergence of `spararealSamplingIter`: for every sample
$\omega$ and slice $n \le k$, $U^k_n(\omega) = \mathcal{T}_F(u_0)(n)$. -/
theorem spararealSamplingIter_eq_seqTraj_of_le (rule : SamplingRule)
    (G F : (Fin d → ℝ) → (Fin d → ℝ)) (u₀ : Fin d → ℝ) (raw : ℕ → ℕ → Ω → Fin d → ℝ)
    {k n : ℕ} (hn : n ≤ k) (ω : Ω) :
    spararealSamplingIter rule G F u₀ raw k n ω = seqTraj (fun _ ↦ F) u₀ n := by
  induction k using Nat.twoStepInduction generalizing n with
  | zero =>
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn
    simp
  | one =>
    rw [spararealSamplingIter_one_iter]
    exact classicParareal_eq_seqTraj_of_le G F u₀ hn
  | more k _ ih1 =>
    induction n with
    | zero => simp
    | succ m ihm =>
      have hm_le : m ≤ k + 1 := Nat.le_of_succ_le_succ hn
      rw [spararealSamplingIter_succ_iter_succ_slice rule G F u₀ raw (Nat.le_add_left 1 k) m ω,
        ite_eq_right (not_lt.mpr hm_le), add_zero, ihm (Nat.le_succ_of_le hm_le), ih1 hm_le,
        add_sub_cancel, seqTraj_succ]

/-- Automatic collapse of `sampledAlpha` on the converged prefix $1 \le n \le k$: because both
$U^{k-1}_{n-1}(\omega)$ and $U^k_{n-1}(\omega)$ equal $\mathcal{T}_F(u_0)(n - 1)$ and
$U^k_n(\omega) = F(\mathcal{T}_F(u_0)(n - 1))$, every sampling rule produces
$\alpha^k_n(\omega) = U^k_n(\omega)$ identically without needing an explicit cutoff. -/
theorem sampledAlpha_spararealSamplingIter_eq_of_le (rule : SamplingRule)
    (G F : (Fin d → ℝ) → (Fin d → ℝ)) (u₀ : Fin d → ℝ) (raw : ℕ → ℕ → Ω → Fin d → ℝ)
    {k n : ℕ} (hn1 : 1 ≤ n) (hnk : n ≤ k) (ω : Ω) :
    sampledAlpha rule G F
        (spararealSamplingIter rule G F u₀ raw (k - 1) (n - 1) ω)
        (spararealSamplingIter rule G F u₀ raw k (n - 1) ω)
        (spararealSamplingIter rule G F u₀ raw k n ω)
        (raw k n ω) =
      spararealSamplingIter rule G F u₀ raw k n ω := by
  have hprev :=
    spararealSamplingIter_eq_seqTraj_of_le rule G F u₀ raw (Nat.sub_le_sub_right hnk 1) ω
  have hcurr_prev :=
    spararealSamplingIter_eq_seqTraj_of_le rule G F u₀ raw ((Nat.sub_le n 1).trans hnk) ω
  have hcurr := spararealSamplingIter_eq_seqTraj_of_le rule G F u₀ raw hnk ω
  refine sampledAlpha_eq_of_eq rule G F (raw k n ω) (hcurr_prev.trans hprev.symm) ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  rw [Nat.add_sub_cancel] at hprev
  rw [Nat.add_sub_cancel, hcurr, hprev, seqTraj_succ]

/-- Automatic vanishing of `sampledPerturbation` for `spararealSamplingIter` across the entire
converged prefix $1 \le n \le k$. -/
theorem sampledPerturbation_spararealSamplingIter_eq_zero_of_le (rule : SamplingRule)
    (G F : (Fin d → ℝ) → (Fin d → ℝ)) (u₀ : Fin d → ℝ) (raw : ℕ → ℕ → Ω → Fin d → ℝ)
    {k n : ℕ} (hn1 : 1 ≤ n) (hnk : n ≤ k) (ω : Ω) :
    sampledPerturbation G F (spararealSamplingIter rule G F u₀ raw k n ω)
        (sampledAlpha rule G F
          (spararealSamplingIter rule G F u₀ raw (k - 1) (n - 1) ω)
          (spararealSamplingIter rule G F u₀ raw k (n - 1) ω)
          (spararealSamplingIter rule G F u₀ raw k n ω)
          (raw k n ω)) = 0 := by
  rw [sampledAlpha_spararealSamplingIter_eq_of_le rule G F u₀ raw hn1 hnk ω,
    sampledPerturbation_self]

/-- Uncut recurrence for `spararealSamplingIter` at all slices $n \ge 1$ and sweeps $k \ge 1$:
because the sampled perturbation already vanishes for $1 \le n \le k$, the `if k < n` indicator can
be dropped unconditionally for every $n \ge 1$. -/
theorem spararealSamplingIter_succ_iter_succ_slice_of_one_le (rule : SamplingRule)
    (G F : (Fin d → ℝ) → (Fin d → ℝ)) (u₀ : Fin d → ℝ) (raw : ℕ → ℕ → Ω → Fin d → ℝ)
    {k n : ℕ} (hk : 1 ≤ k) (hn1 : 1 ≤ n) (ω : Ω) :
    spararealSamplingIter rule G F u₀ raw (k + 1) (n + 1) ω =
      G (spararealSamplingIter rule G F u₀ raw (k + 1) n ω) +
        (F (spararealSamplingIter rule G F u₀ raw k n ω) -
          G (spararealSamplingIter rule G F u₀ raw k n ω)) +
        sampledPerturbation G F (spararealSamplingIter rule G F u₀ raw k n ω)
          (sampledAlpha rule G F
            (spararealSamplingIter rule G F u₀ raw (k - 1) (n - 1) ω)
            (spararealSamplingIter rule G F u₀ raw k (n - 1) ω)
            (spararealSamplingIter rule G F u₀ raw k n ω)
            (raw k n ω)) := by
  rw [spararealSamplingIter_succ_iter_succ_slice rule G F u₀ raw hk n ω]
  by_cases hkn : k < n
  · rw [ite_eq_left hkn]
  · rw [ite_eq_right hkn, sampledPerturbation_spararealSamplingIter_eq_zero_of_le rule G F u₀ raw
      hn1 (not_lt.mp hkn) ω]

end SamplingIter

end Papers.arxiv_2211_05496

end

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2211_05496

/-! ### 5. Mean-Square Error and Maximal Mean-Square Error -/

section MeanSquareError

variable {Ω E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]

/-- Slicewise mean-square error $e^k_n = \int_\Omega \|u(n) - U^k_n(\omega)\|^2 \, dP(\omega)$
between a reference trajectory $u : \mathbb{N} \to E$ and a stochastic iterate family
$U : \mathbb{N} \to \mathbb{N} \to \Omega \to E$. -/
@[expose] noncomputable def mse (P : Measure Ω) (u : ℕ → E) (U : ℕ → ℕ → Ω → E) (k n : ℕ) : ℝ :=
  ∫ ω, ‖u n - U k n ω‖ ^ 2 ∂P

lemma mse_def (P : Measure Ω) (u : ℕ → E) (U : ℕ → ℕ → Ω → E) (k n : ℕ) :
    mse P u U k n = ∫ ω, ‖u n - U k n ω‖ ^ 2 ∂P := by rfl

/-- The mean-square error `mse` is always nonnegative. -/
theorem mse_nonneg (P : Measure Ω) (u : ℕ → E) (U : ℕ → ℕ → Ω → E) (k n : ℕ) :
    0 ≤ mse P u U k n :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Whenever $U^k_n(\omega) = u(n)$ for every $\omega \in \Omega$, the mean-square error
`mse P u U k n` vanishes. -/
theorem mse_eq_zero_of_eq (P : Measure Ω) (u : ℕ → E) (U : ℕ → ℕ → Ω → E) {k n : ℕ}
    (h : ∀ ω, U k n ω = u n) :
    mse P u U k n = 0 := by simp [mse_def, h]

/-- Maximal mean-square error $\hat{e}^k = \max_{1 \le n \le N} e^k_n$ across time slices
$1 \le n \le N$ at sweep $k$ (equal to $0$ when $N = 0$). -/
noncomputable def maxMse (P : Measure Ω) (u : ℕ → E) (U : ℕ → ℕ → Ω → E) (N k : ℕ) : ℝ :=
  if hN : 1 ≤ N then (Finset.Icc 1 N).sup' (Finset.nonempty_Icc.mpr hN) (mse P u U k) else 0

lemma maxMse_def (P : Measure Ω) (u : ℕ → E) (U : ℕ → ℕ → Ω → E) (N k : ℕ) :
    maxMse P u U N k =
      if hN : 1 ≤ N then (Finset.Icc 1 N).sup' (Finset.nonempty_Icc.mpr hN) (mse P u U k)
      else 0 := by rfl

@[simp]
lemma maxMse_zero (P : Measure Ω) (u : ℕ → E) (U : ℕ → ℕ → Ω → E) (k : ℕ) :
    maxMse P u U 0 k = 0 := by simp [maxMse]

lemma maxMse_eq_sup' (P : Measure Ω) (u : ℕ → E) (U : ℕ → ℕ → Ω → E) {N : ℕ} (hN : 1 ≤ N)
    (k : ℕ) :
    maxMse P u U N k = (Finset.Icc 1 N).sup' (Finset.nonempty_Icc.mpr hN) (mse P u U k) :=
  dite_eq_left hN

/-- Every slicewise mean-square error $e^k_n$ with $1 \le n \le N$ is bounded above by
`maxMse P u U N k`. -/
theorem mse_le_maxMse (P : Measure Ω) (u : ℕ → E) (U : ℕ → ℕ → Ω → E) {N n : ℕ}
    (hn1 : 1 ≤ n) (hnN : n ≤ N) (k : ℕ) :
    mse P u U k n ≤ maxMse P u U N k := by
  rw [maxMse_eq_sup' P u U (hn1.trans hnN) k]
  exact Finset.le_sup' (mse P u U k) (Finset.mem_Icc.mpr ⟨hn1, hnN⟩)

/-- For $N \ge 1$, `maxMse P u U N k ≤ c` holds if and only if `mse P u U k n ≤ c` for every slice
$1 \le n \le N$. -/
theorem maxMse_le_iff (P : Measure Ω) (u : ℕ → E) (U : ℕ → ℕ → Ω → E) {N : ℕ} (hN : 1 ≤ N)
    (k : ℕ) (c : ℝ) :
    maxMse P u U N k ≤ c ↔ ∀ n, 1 ≤ n → n ≤ N → mse P u U k n ≤ c := by
  rw [maxMse_eq_sup' P u U hN k, Finset.sup'_le_iff]
  simp only [Finset.mem_Icc, and_imp]

/-- For $N \ge 1$, the maximal mean-square error `maxMse P u U N k` is attained at some slice
$1 \le n \le N$. -/
theorem exists_mse_eq_maxMse (P : Measure Ω) (u : ℕ → E) (U : ℕ → ℕ → Ω → E) {N : ℕ} (hN : 1 ≤ N)
    (k : ℕ) :
    ∃ n, 1 ≤ n ∧ n ≤ N ∧ mse P u U k n = maxMse P u U N k := by
  rw [maxMse_eq_sup' P u U hN k]
  obtain ⟨n, hn, heq⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_Icc.mpr hN) (mse P u U k)
  obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
  exact ⟨n, hn1, hnN, heq.symm⟩

/-- Maximal mean-square error `maxMse` is nonnegative for all $N, k \in \mathbb{N}$. -/
theorem maxMse_nonneg (P : Measure Ω) (u : ℕ → E) (U : ℕ → ℕ → Ω → E) (N k : ℕ) :
    0 ≤ maxMse P u U N k := by
  by_cases hN : 1 ≤ N
  · exact (mse_nonneg P u U k 1).trans (mse_le_maxMse P u U le_rfl hN k)
  · rw [maxMse_def, dite_eq_right hN]

end MeanSquareError

/-! ### 6. Propagator and Perturbation Hypotheses -/

section ExactFlowAssumption

variable {E : Type*}

/-- Exact fine-propagator hypothesis on $\{0, \dots, N\}$: the reference solution sequence
$u : \mathbb{N} \to E$ satisfies $u(n + 1) = F(u(n))$ for every slice $n < N$. -/
@[expose] def IsExactFlowOn (F : E → E) (N : ℕ) (u : ℕ → E) : Prop := ∀ n < N, u (n + 1) = F (u n)

lemma isExactFlowOn_def (F : E → E) (N : ℕ) (u : ℕ → E) :
    IsExactFlowOn F N u = (∀ n < N, u (n + 1) = F (u n)) := by rfl

@[grind =]
lemma isExactFlowOn_iff (F : E → E) (N : ℕ) (u : ℕ → E) :
    IsExactFlowOn F N u ↔ ∀ n < N, u (n + 1) = F (u n) := by exact Iff.rfl

lemma IsExactFlowOn.succ {F : E → E} {N : ℕ} {u : ℕ → E} (hu : IsExactFlowOn F N u)
    {n : ℕ} (hn : n < N) : u (n + 1) = F (u n) := hu n hn

lemma IsExactFlowOn.mono {F : E → E} {M N : ℕ} {u : ℕ → E} (hMN : M ≤ N)
    (hu : IsExactFlowOn F N u) : IsExactFlowOn F M u :=
  fun _ hn ↦ hu _ (lt_of_lt_of_le hn hMN)

/-- Autonomous `IsSeqTrajOn` on $\{0, \dots, N\}$ is equivalent to the conjunction of $u(0) = u_0$
and `IsExactFlowOn F N u`. -/
theorem isSeqTrajOn_iff_zero_and_isExactFlowOn (F : E → E) (u₀ : E) (N : ℕ) (u : ℕ → E) :
    IsSeqTrajOn (fun _ ↦ F) u₀ N u ↔ u 0 = u₀ ∧ IsExactFlowOn F N u :=
  isSeqTrajOn_iff (fun _ ↦ F) u₀ N u

/-- Under $u(0) = u_0$ and `IsExactFlowOn F N u`, the reference sequence agrees pointwise with
`seqTraj (fun _ ↦ F) u₀` at every node $n \le N$. -/
theorem IsExactFlowOn.eq_seqTraj {F : E → E} {u₀ : E} {N : ℕ} {u : ℕ → E}
    (hu₀ : u 0 = u₀) (hu : IsExactFlowOn F N u) {n : ℕ} (hn : n ≤ N) :
    u n = seqTraj (fun _ ↦ F) u₀ n :=
  ((isSeqTrajOn_iff_zero_and_isExactFlowOn F u₀ N u).mpr ⟨hu₀, hu⟩).eq_seqTraj hn

lemma isExactFlowOn_seqTraj (F : E → E) (u₀ : E) (N : ℕ) :
    IsExactFlowOn F N (seqTraj (fun _ ↦ F) u₀) := fun _ _ ↦ rfl

/-- On any nonempty type $E$, every propagator $F : E \to E$ and horizon $N \in \mathbb{N}$ admit a
trajectory satisfying `IsExactFlowOn`. -/
theorem exists_isExactFlowOn [Nonempty E] (F : E → E) (N : ℕ) :
    ∃ u : ℕ → E, IsExactFlowOn F N u :=
  let ⟨u₀⟩ := ‹Nonempty E›
  ⟨seqTraj (fun _ ↦ F) u₀, isExactFlowOn_seqTraj F u₀ N⟩

/-- On any nontrivial type $E$, for every propagator $F : E \to E$ and positive horizon $N \ge 1$,
there exists a sequence failing `IsExactFlowOn F N`. -/
theorem exists_not_isExactFlowOn [Nontrivial E] (F : E → E) {N : ℕ} (hN : 1 ≤ N) :
    ∃ u : ℕ → E, ¬ IsExactFlowOn F N u := by
  obtain ⟨x₀, _, _⟩ := exists_pair_ne E
  obtain ⟨y, hy⟩ := exists_ne (F x₀)
  refine ⟨fun n ↦ if n = 0 then x₀ else y, fun h ↦ ?_⟩
  have h0 := h.succ (Nat.pos_of_ne_zero (by omega : N ≠ 0))
  simp only [Nat.zero_add, one_ne_zero, ↓reduceIte] at h0
  exact hy h0

end ExactFlowAssumption

section ExactFlowMse

/-- Under $u(0) = u_0$ and `IsExactFlowOn F N u`, the mean-square error of
`spararealIter` vanishes at every converged prefix node $n \le \min(k, N)$. -/
theorem mse_spararealIter_eq_zero_of_le {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] (P : Measure Ω) {G F : E → E} {u₀ : E} {N : ℕ} {u : ℕ → E}
    (hu₀ : u 0 = u₀) (hu : IsExactFlowOn F N u) (ξ : ℕ → ℕ → Ω → E)
    {k n : ℕ} (hnk : n ≤ k) (hnN : n ≤ N) :
    mse P u (spararealIter G F u₀ ξ) k n = 0 :=
  mse_eq_zero_of_eq P u _ fun ω ↦
    (spararealIter_eq_seqTraj_of_le G F u₀ ξ hnk ω).trans (hu.eq_seqTraj hu₀ hnN).symm

/-- Under $u(0) = u_0$ and `IsExactFlowOn F N u`, the mean-square error of
`spararealSamplingIter` vanishes at every converged prefix node $n \le \min(k, N)$. -/
theorem mse_spararealSamplingIter_eq_zero_of_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (rule : SamplingRule) {G F : (Fin d → ℝ) → (Fin d → ℝ)} {u₀ : Fin d → ℝ}
    {N : ℕ} {u : ℕ → Fin d → ℝ} (hu₀ : u 0 = u₀) (hu : IsExactFlowOn F N u)
    (raw : ℕ → ℕ → Ω → Fin d → ℝ) {k n : ℕ} (hnk : n ≤ k) (hnN : n ≤ N) :
    mse P u (spararealSamplingIter rule G F u₀ raw) k n = 0 :=
  mse_eq_zero_of_eq P u _ fun ω ↦
    (spararealSamplingIter_eq_seqTraj_of_le rule G F u₀ raw hnk ω).trans
      (hu.eq_seqTraj hu₀ hnN).symm

end ExactFlowMse

section PropagatorAssumptionsSeminormed

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Coarse propagator local truncation defect Lipschitz bound of order $p \ge 1$ on a seminormed
commutative additive group $E$: $C_1 > 0$, $\Delta T > 0$, $p \ge 1$, and
$\|(F(u) - G(u)) - (F(v) - G(v))\| \le C_1 \Delta T^{p+1} \|u - v\|$ for all $u, v \in E$. -/
@[expose] def HasCoarseDefectBound (G F : E → E) (C₁ ΔT : ℝ) (p : ℕ) : Prop :=
  0 < C₁ ∧ 0 < ΔT ∧ 1 ≤ p ∧
    ∀ u v : E, ‖(F u - G u) - (F v - G v)‖ ≤ C₁ * ΔT ^ (p + 1) * ‖u - v‖

lemma hasCoarseDefectBound_def (G F : E → E) (C₁ ΔT : ℝ) (p : ℕ) :
    HasCoarseDefectBound G F C₁ ΔT p =
      (0 < C₁ ∧ 0 < ΔT ∧ 1 ≤ p ∧
        ∀ u v : E, ‖(F u - G u) - (F v - G v)‖ ≤ C₁ * ΔT ^ (p + 1) * ‖u - v‖) := by rfl

@[grind =]
lemma hasCoarseDefectBound_iff (G F : E → E) (C₁ ΔT : ℝ) (p : ℕ) :
    HasCoarseDefectBound G F C₁ ΔT p ↔
      0 < C₁ ∧ 0 < ΔT ∧ 1 ≤ p ∧
        ∀ u v : E, ‖(F u - G u) - (F v - G v)‖ ≤ C₁ * ΔT ^ (p + 1) * ‖u - v‖ := by exact Iff.rfl

lemma HasCoarseDefectBound.c₁_pos {G F : E → E} {C₁ ΔT : ℝ} {p : ℕ}
    (h : HasCoarseDefectBound G F C₁ ΔT p) : 0 < C₁ := h.1

lemma HasCoarseDefectBound.step_pos {G F : E → E} {C₁ ΔT : ℝ} {p : ℕ}
    (h : HasCoarseDefectBound G F C₁ ΔT p) : 0 < ΔT := h.2.1

lemma HasCoarseDefectBound.one_le_order {G F : E → E} {C₁ ΔT : ℝ} {p : ℕ}
    (h : HasCoarseDefectBound G F C₁ ΔT p) : 1 ≤ p := h.2.2.1

lemma HasCoarseDefectBound.norm_defect_sub_le {G F : E → E} {C₁ ΔT : ℝ} {p : ℕ}
    (h : HasCoarseDefectBound G F C₁ ΔT p) (u v : E) :
    ‖(F u - G u) - (F v - G v)‖ ≤ C₁ * ΔT ^ (p + 1) * ‖u - v‖ := h.2.2.2 u v

/-- Direct bound on `sampledPerturbation` under `HasCoarseDefectBound`:
$\|\Xi(u, \alpha)\| \le C_1 \Delta T^{p+1} \|\alpha - u\|$. -/
lemma HasCoarseDefectBound.norm_sampledPerturbation_le {G F : E → E} {C₁ ΔT : ℝ} {p : ℕ}
    (h : HasCoarseDefectBound G F C₁ ΔT p) (u α : E) :
    ‖sampledPerturbation G F u α‖ ≤ C₁ * ΔT ^ (p + 1) * ‖α - u‖ :=
  h.norm_defect_sub_le α u

/-- On any nontrivial seminormed commutative additive group $E$, there exist distinct propagators
$G \neq F$ satisfying `HasCoarseDefectBound`. -/
theorem exists_hasCoarseDefectBound [Nontrivial E] :
    ∃ (G F : E → E) (C₁ ΔT : ℝ) (p : ℕ), G ≠ F ∧ HasCoarseDefectBound G F C₁ ΔT p := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  refine ⟨0, id, 1, 1, 1, fun h ↦ hx (congr_fun h x).symm, by norm_num, by norm_num, le_rfl, ?_⟩
  intro u v; simp

/-- Global Lipschitz hypothesis with positive constant $L > 0$ for a propagator $G : E \to E$ on a
seminormed commutative additive group $E$: $\|G(u) - G(v)\| \le L \|u - v\|$ for all
$u, v \in E$. -/
@[expose] def HasPropagatorLipschitz (G : E → E) (L : ℝ) : Prop :=
  0 < L ∧ ∀ u v : E, ‖G u - G v‖ ≤ L * ‖u - v‖

lemma hasPropagatorLipschitz_def (G : E → E) (L : ℝ) :
    HasPropagatorLipschitz G L = (0 < L ∧ ∀ u v : E, ‖G u - G v‖ ≤ L * ‖u - v‖) := by rfl

@[grind =]
lemma hasPropagatorLipschitz_iff (G : E → E) (L : ℝ) :
    HasPropagatorLipschitz G L ↔ 0 < L ∧ ∀ u v : E, ‖G u - G v‖ ≤ L * ‖u - v‖ := by exact Iff.rfl

lemma HasPropagatorLipschitz.pos {G : E → E} {L : ℝ} (h : HasPropagatorLipschitz G L) :
    0 < L := h.1

lemma HasPropagatorLipschitz.norm_sub_le {G : E → E} {L : ℝ} (h : HasPropagatorLipschitz G L)
    (u v : E) : ‖G u - G v‖ ≤ L * ‖u - v‖ := h.2 u v

/-- For $L > 0$, `HasPropagatorLipschitz G L` is equivalent to `LipschitzWith L.toNNReal G`. -/
theorem hasPropagatorLipschitz_iff_lipschitzWith (G : E → E) {L : ℝ} (hL : 0 < L) :
    HasPropagatorLipschitz G L ↔ LipschitzWith L.toNNReal G := by
  rw [hasPropagatorLipschitz_iff, lipschitzWith_iff_norm_sub_le, Real.coe_toNNReal L hL.le]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hL, h⟩⟩

/-- On any nontrivial seminormed commutative additive group $E$, there exists a nonzero propagator
satisfying `HasPropagatorLipschitz`. -/
theorem exists_hasPropagatorLipschitz [Nontrivial E] :
    ∃ (G : E → E) (L : ℝ), G ≠ 0 ∧ HasPropagatorLipschitz G L := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  refine ⟨id, 1, fun h ↦ hx (congr_fun h x), zero_lt_one, fun u v ↦ ?_⟩
  simp

end PropagatorAssumptionsSeminormed

section PropagatorAssumptionsNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

/-- On any nontrivial real normed space $E$, for every $C_1 > 0$, $\Delta T > 0$, and
$p \in \mathbb{N}$, there exist propagators $G, F : E \to E$ failing
`HasCoarseDefectBound G F C₁ ΔT p`. -/
theorem exists_not_hasCoarseDefectBound {C₁ ΔT : ℝ} (hC₁ : 0 < C₁) (hΔT : 0 < ΔT) (p : ℕ) :
    ∃ G F : E → E, ¬ HasCoarseDefectBound G F C₁ ΔT p := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let c : ℝ := C₁ * ΔT ^ (p + 1) + 1
  have hc_nonneg : 0 ≤ c := by positivity
  refine ⟨0, fun u ↦ c • u, fun h ↦ ?_⟩
  have hle := h.norm_defect_sub_le x 0
  simp only [Pi.zero_apply, sub_zero, smul_zero, norm_smul, Real.norm_of_nonneg hc_nonneg] at hle
  nlinarith

/-- On any nontrivial real normed space $E$, for every $L > 0$, there exists a propagator
$G : E \to E$ failing `HasPropagatorLipschitz G L`. -/
theorem exists_not_hasPropagatorLipschitz {L : ℝ} (hL : 0 < L) :
    ∃ G : E → E, ¬ HasPropagatorLipschitz G L := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hL1_nonneg : 0 ≤ L + 1 := by linarith
  refine ⟨fun u ↦ (L + 1) • u, fun h ↦ ?_⟩
  have hle := h.norm_sub_le x 0
  simp only [smul_zero, sub_zero, norm_smul, Real.norm_of_nonneg hL1_nonneg] at hle
  nlinarith

end PropagatorAssumptionsNormed

/-! ### 7. Bounded Absolute Moments Hypothesis -/

section BoundedMomentsSeminormed

variable {Ω E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]

/-- Uniform absolute moment bound up to order `rMax : ℕ∞` for state-independent SParareal
perturbations $\xi : \mathbb{N} \to \mathbb{N} \to \Omega \to E$ under a measure $P$:
$C_2 > 0$, $\Delta T > 0$, $q \ge 0$, each $\xi^k_n$ is $P$-a.e. strongly measurable, and for all
$1 \le k \le n$ and $1 \le r \le r_{\max}$, $\|\xi^k_n\|^r$ is $P$-integrable with
$\int_\Omega \|\xi^k_n(\omega)\|^r \, dP(\omega) \le (C_2 \Delta T^{q + 1/2})^r$. -/
@[expose]
def HasBoundedMoments (P : Measure Ω) (ξ : ℕ → ℕ → Ω → E) (C₂ ΔT q : ℝ) (rMax : ℕ∞) : Prop :=
  0 < C₂ ∧ 0 < ΔT ∧ 0 ≤ q ∧ (∀ k n, AEStronglyMeasurable (ξ k n) P) ∧
    ∀ (k n r : ℕ), 1 ≤ k → k ≤ n → 1 ≤ r → (r : ℕ∞) ≤ rMax →
      Integrable (fun ω ↦ ‖ξ k n ω‖ ^ r) P ∧
        (∫ ω, ‖ξ k n ω‖ ^ r ∂P) ≤ (C₂ * ΔT ^ (q + (1 : ℝ) / 2)) ^ r

lemma hasBoundedMoments_def (P : Measure Ω) (ξ : ℕ → ℕ → Ω → E) (C₂ ΔT q : ℝ) (rMax : ℕ∞) :
    HasBoundedMoments P ξ C₂ ΔT q rMax =
      (0 < C₂ ∧ 0 < ΔT ∧ 0 ≤ q ∧ (∀ k n, AEStronglyMeasurable (ξ k n) P) ∧
        ∀ (k n r : ℕ), 1 ≤ k → k ≤ n → 1 ≤ r → (r : ℕ∞) ≤ rMax →
          Integrable (fun ω ↦ ‖ξ k n ω‖ ^ r) P ∧
            (∫ ω, ‖ξ k n ω‖ ^ r ∂P) ≤ (C₂ * ΔT ^ (q + (1 : ℝ) / 2)) ^ r) := by rfl

@[grind =]
lemma hasBoundedMoments_iff (P : Measure Ω) (ξ : ℕ → ℕ → Ω → E) (C₂ ΔT q : ℝ) (rMax : ℕ∞) :
    HasBoundedMoments P ξ C₂ ΔT q rMax ↔
      0 < C₂ ∧ 0 < ΔT ∧ 0 ≤ q ∧ (∀ k n, AEStronglyMeasurable (ξ k n) P) ∧
        ∀ (k n r : ℕ), 1 ≤ k → k ≤ n → 1 ≤ r → (r : ℕ∞) ≤ rMax →
          Integrable (fun ω ↦ ‖ξ k n ω‖ ^ r) P ∧
            (∫ ω, ‖ξ k n ω‖ ^ r ∂P) ≤ (C₂ * ΔT ^ (q + (1 : ℝ) / 2)) ^ r := by exact Iff.rfl

lemma HasBoundedMoments.c₂_pos {P : Measure Ω} {ξ : ℕ → ℕ → Ω → E} {C₂ ΔT q : ℝ} {rMax : ℕ∞}
    (h : HasBoundedMoments P ξ C₂ ΔT q rMax) : 0 < C₂ := h.1

lemma HasBoundedMoments.step_pos {P : Measure Ω} {ξ : ℕ → ℕ → Ω → E} {C₂ ΔT q : ℝ} {rMax : ℕ∞}
    (h : HasBoundedMoments P ξ C₂ ΔT q rMax) : 0 < ΔT := h.2.1

lemma HasBoundedMoments.exponent_nonneg {P : Measure Ω} {ξ : ℕ → ℕ → Ω → E} {C₂ ΔT q : ℝ}
    {rMax : ℕ∞} (h : HasBoundedMoments P ξ C₂ ΔT q rMax) : 0 ≤ q := h.2.2.1

lemma HasBoundedMoments.aestronglyMeasurable {P : Measure Ω} {ξ : ℕ → ℕ → Ω → E} {C₂ ΔT q : ℝ}
    {rMax : ℕ∞} (h : HasBoundedMoments P ξ C₂ ΔT q rMax) (k n : ℕ) :
    AEStronglyMeasurable (ξ k n) P := h.2.2.2.1 k n

lemma HasBoundedMoments.integrable_norm_pow {P : Measure Ω} {ξ : ℕ → ℕ → Ω → E} {C₂ ΔT q : ℝ}
    {rMax : ℕ∞} (h : HasBoundedMoments P ξ C₂ ΔT q rMax) {k n r : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hr : 1 ≤ r) (hrmax : (r : ℕ∞) ≤ rMax) :
    Integrable (fun ω ↦ ‖ξ k n ω‖ ^ r) P := (h.2.2.2.2 k n r hk hkn hr hrmax).1

lemma HasBoundedMoments.integral_norm_pow_le {P : Measure Ω} {ξ : ℕ → ℕ → Ω → E} {C₂ ΔT q : ℝ}
    {rMax : ℕ∞} (h : HasBoundedMoments P ξ C₂ ΔT q rMax) {k n r : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hr : 1 ≤ r) (hrmax : (r : ℕ∞) ≤ rMax) :
    (∫ ω, ‖ξ k n ω‖ ^ r ∂P) ≤ (C₂ * ΔT ^ (q + (1 : ℝ) / 2)) ^ r :=
  (h.2.2.2.2 k n r hk hkn hr hrmax).2

lemma HasBoundedMoments.integrable_norm_sq {P : Measure Ω} {ξ : ℕ → ℕ → Ω → E} {C₂ ΔT q : ℝ}
    {rMax : ℕ∞} (h : HasBoundedMoments P ξ C₂ ΔT q rMax) (hr₂ : (2 : ℕ∞) ≤ rMax) {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    Integrable (fun ω ↦ ‖ξ k n ω‖ ^ 2) P :=
  h.integrable_norm_pow hk hkn (by decide) hr₂

/-- Second-moment bound $\int \|\xi^k_n\|^2 \, dP \le C_2^2 \Delta T^{2q + 1}$ when
$(2 : \mathbb{N}_\infty) \le r_{\max}$ and $1 \le k \le n$. -/
theorem HasBoundedMoments.integral_norm_sq_le {P : Measure Ω} {ξ : ℕ → ℕ → Ω → E} {C₂ ΔT q : ℝ}
    {rMax : ℕ∞} (h : HasBoundedMoments P ξ C₂ ΔT q rMax) (hr₂ : (2 : ℕ∞) ≤ rMax) {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    (∫ ω, ‖ξ k n ω‖ ^ 2 ∂P) ≤ C₂ ^ 2 * ΔT ^ (2 * q + 1) := by
  refine (h.integral_norm_pow_le hk hkn (by decide) hr₂).trans_eq ?_
  rw [mul_pow, ← Real.rpow_natCast (ΔT ^ (q + (1 : ℝ) / 2)) 2,
    ← Real.rpow_mul h.step_pos.le]
  congr 2
  norm_num
  ring

/-- Zero-padding beyond slice $N - 1$: any perturbation family $\xi$ whose $r$-th absolute moments
satisfy Eq. (4.7) on the active SParareal index range $1 \le k \le n < N$ yields a zero-padded
family `fun k n ω ↦ if n < N then ξ k n ω else 0` satisfying `HasBoundedMoments` for all
$1 \le k \le n$. -/
theorem hasBoundedMoments_zeroPad_lt {P : Measure Ω} {ξ : ℕ → ℕ → Ω → E}
    {C₂ ΔT q : ℝ} {rMax : ℕ∞} (N : ℕ)
    (hC₂ : 0 < C₂) (hΔT : 0 < ΔT) (hq : 0 ≤ q)
    (hmeas : ∀ k n, AEStronglyMeasurable (ξ k n) P)
    (hmom : ∀ (k n r : ℕ), 1 ≤ k → k ≤ n → n < N → 1 ≤ r → (r : ℕ∞) ≤ rMax →
      Integrable (fun ω ↦ ‖ξ k n ω‖ ^ r) P ∧
        (∫ ω, ‖ξ k n ω‖ ^ r ∂P) ≤ (C₂ * ΔT ^ (q + (1 : ℝ) / 2)) ^ r) :
    HasBoundedMoments P (fun k n ω ↦ if n < N then ξ k n ω else 0) C₂ ΔT q rMax := by
  refine ⟨hC₂, hΔT, hq, fun k n ↦ ?_, fun k n r hk hkn hr hrmax ↦ ?_⟩
  · by_cases hn : n < N
    · simpa [hn] using hmeas k n
    · simpa [hn] using aestronglyMeasurable_const
  · by_cases hn : n < N
    · simpa [hn] using hmom k n r hk hkn hn hr hrmax
    · have hr0 : r ≠ 0 := by omega
      have hpow : 0 ≤ (C₂ * ΔT ^ (q + (1 : ℝ) / 2)) ^ r := by
        have hΔT_rpow : 0 ≤ ΔT ^ (q + (1 : ℝ) / 2) := Real.rpow_nonneg hΔT.le _
        positivity
      refine ⟨?_, ?_⟩
      · simp [hn, hr0]
      · simpa [hn, hr0] using hpow

end BoundedMomentsSeminormed

section BoundedMomentsWitnesses

/-- On any probability space $(\Omega, P)$ and nontrivial normed commutative additive group $E$,
there exists a nonzero perturbation family satisfying `HasBoundedMoments` up to order
$r_{\max} = \top$. -/
theorem exists_hasBoundedMoments {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [Nontrivial E] :
    ∃ (ξ : ℕ → ℕ → Ω → E) (C₂ ΔT q : ℝ),
      ξ ≠ 0 ∧ HasBoundedMoments P ξ C₂ ΔT q ⊤ := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hΩ : Nonempty Ω := by
    by_contra! h
    have h1 := measure_univ (μ := P)
    rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1
    exact one_ne_zero h1.symm
  let ⟨ω₀⟩ := hΩ
  refine ⟨fun _ _ _ ↦ x, ‖x‖, 1, 0, fun h ↦ hx (congr_fun (congr_fun (congr_fun h 0) 0) ω₀),
    hx_pos, zero_lt_one, le_rfl, fun _ _ ↦ aestronglyMeasurable_const, fun _ _ _ _ _ _ _ ↦ ?_⟩
  refine ⟨integrable_const _, ?_⟩
  rw [integral_const, probReal_univ, one_smul, Real.one_rpow, mul_one]

/-- On any probability space $(\Omega, P)$ and nontrivial real normed space $E$, for every
$C_2 > 0$, $\Delta T > 0$, $q \in \mathbb{R}$, and $r_{\max} \ge 1$, there exists a measurable
perturbation family failing `HasBoundedMoments P ξ C₂ ΔT q rMax`. -/
theorem exists_not_hasBoundedMoments {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {C₂ ΔT : ℝ} (hC₂ : 0 < C₂) (hΔT : 0 < ΔT) (q : ℝ) {rMax : ℕ∞} (hr : (1 : ℕ∞) ≤ rMax) :
    ∃ ξ : ℕ → ℕ → Ω → E, ¬ HasBoundedMoments P ξ C₂ ΔT q rMax := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let b : ℝ := C₂ * ΔT ^ (q + (1 : ℝ) / 2)
  have hb_pos : 0 < b := mul_pos hC₂ (Real.rpow_pos_of_pos hΔT _)
  let c : ℝ := (b + 1) / ‖x‖
  have hc_nonneg : 0 ≤ c := div_nonneg (by linarith) hx_pos.le
  refine ⟨fun _ _ _ ↦ c • x, fun h ↦ ?_⟩
  have hle := h.integral_norm_pow_le le_rfl le_rfl le_rfl hr
  rw [integral_const, probReal_univ, one_smul, pow_one, pow_one, norm_smul,
    Real.norm_of_nonneg hc_nonneg, div_mul_cancel₀ _ hx_pos.ne'] at hle
  linarith

end BoundedMomentsWitnesses

/-! ### 8. Standard Gaussian and Unit-Uniform Random Vector Laws -/

section NoiseVectorLaws

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Coordinatewise independent standard Gaussian random vector predicate
$Z \sim \mathcal{N}(0, I_d)$ under a measure $P$: $Z$ is measurable, its coordinates
$\omega \mapsto Z(\omega)_i$ are mutually independent under $P$, and each coordinate has pushforward
law `ProbabilityTheory.gaussianReal 0 1`. -/
@[expose] def IsStdGaussianVec {d : ℕ} (P : Measure Ω) (Z : Ω → Fin d → ℝ) : Prop :=
  Measurable Z ∧ ProbabilityTheory.iIndepFun (fun i ω ↦ Z ω i) P ∧
    ∀ i : Fin d, Measure.map (fun ω ↦ Z ω i) P = ProbabilityTheory.gaussianReal 0 1

lemma isStdGaussianVec_def {d : ℕ} (P : Measure Ω) (Z : Ω → Fin d → ℝ) :
    IsStdGaussianVec P Z =
      (Measurable Z ∧ ProbabilityTheory.iIndepFun (fun i ω ↦ Z ω i) P ∧
        ∀ i : Fin d, Measure.map (fun ω ↦ Z ω i) P = ProbabilityTheory.gaussianReal 0 1) := by rfl

@[grind =]
lemma isStdGaussianVec_iff {d : ℕ} (P : Measure Ω) (Z : Ω → Fin d → ℝ) :
    IsStdGaussianVec P Z ↔
      Measurable Z ∧ ProbabilityTheory.iIndepFun (fun i ω ↦ Z ω i) P ∧
        ∀ i : Fin d, Measure.map (fun ω ↦ Z ω i) P = ProbabilityTheory.gaussianReal 0 1 :=
          by exact Iff.rfl

lemma IsStdGaussianVec.measurable {d : ℕ} {P : Measure Ω} {Z : Ω → Fin d → ℝ}
    (hZ : IsStdGaussianVec P Z) : Measurable Z := hZ.1

lemma IsStdGaussianVec.measurable_coord {d : ℕ} {P : Measure Ω} {Z : Ω → Fin d → ℝ}
    (hZ : IsStdGaussianVec P Z) (i : Fin d) : Measurable (fun ω ↦ Z ω i) :=
  (measurable_pi_apply i).comp hZ.measurable

lemma IsStdGaussianVec.iIndepFun {d : ℕ} {P : Measure Ω} {Z : Ω → Fin d → ℝ}
    (hZ : IsStdGaussianVec P Z) : ProbabilityTheory.iIndepFun (fun i ω ↦ Z ω i) P := hZ.2.1

lemma IsStdGaussianVec.map_coord {d : ℕ} {P : Measure Ω} {Z : Ω → Fin d → ℝ}
    (hZ : IsStdGaussianVec P Z) (i : Fin d) :
    Measure.map (fun ω ↦ Z ω i) P = ProbabilityTheory.gaussianReal 0 1 := hZ.2.2 i

lemma IsStdGaussianVec.hasLaw_coord {d : ℕ} {P : Measure Ω} {Z : Ω → Fin d → ℝ}
    (hZ : IsStdGaussianVec P Z) (i : Fin d) :
    HasLaw (fun ω ↦ Z ω i) (ProbabilityTheory.gaussianReal 0 1) P :=
  ⟨(hZ.measurable_coord i).aemeasurable, hZ.map_coord i⟩

/-- Coordinatewise independent unit-cube uniform random vector predicate
$W \sim \mathcal{U}([0, 1]^d)$ under a measure $P$: $W$ is measurable, its coordinates
$\omega \mapsto W(\omega)_i$ are mutually independent under $P$, and each coordinate has pushforward
law `TauCeti.Probability.uniformMeasure 0 1`. -/
@[expose] def IsUnitUniformVec {d : ℕ} (P : Measure Ω) (W : Ω → Fin d → ℝ) : Prop :=
  Measurable W ∧ ProbabilityTheory.iIndepFun (fun i ω ↦ W ω i) P ∧
    ∀ i : Fin d, Measure.map (fun ω ↦ W ω i) P = TauCeti.Probability.uniformMeasure 0 1

lemma isUnitUniformVec_def {d : ℕ} (P : Measure Ω) (W : Ω → Fin d → ℝ) :
    IsUnitUniformVec P W =
      (Measurable W ∧ ProbabilityTheory.iIndepFun (fun i ω ↦ W ω i) P ∧
        ∀ i : Fin d, Measure.map (fun ω ↦ W ω i) P = TauCeti.Probability.uniformMeasure 0 1) :=
          by rfl

@[grind =]
lemma isUnitUniformVec_iff {d : ℕ} (P : Measure Ω) (W : Ω → Fin d → ℝ) :
    IsUnitUniformVec P W ↔
      Measurable W ∧ ProbabilityTheory.iIndepFun (fun i ω ↦ W ω i) P ∧
        ∀ i : Fin d, Measure.map (fun ω ↦ W ω i) P = TauCeti.Probability.uniformMeasure 0 1 :=
  by exact Iff.rfl

lemma IsUnitUniformVec.measurable {d : ℕ} {P : Measure Ω} {W : Ω → Fin d → ℝ}
    (hW : IsUnitUniformVec P W) : Measurable W := hW.1

lemma IsUnitUniformVec.measurable_coord {d : ℕ} {P : Measure Ω} {W : Ω → Fin d → ℝ}
    (hW : IsUnitUniformVec P W) (i : Fin d) : Measurable (fun ω ↦ W ω i) :=
  (measurable_pi_apply i).comp hW.measurable

lemma IsUnitUniformVec.iIndepFun {d : ℕ} {P : Measure Ω} {W : Ω → Fin d → ℝ}
    (hW : IsUnitUniformVec P W) : ProbabilityTheory.iIndepFun (fun i ω ↦ W ω i) P := hW.2.1

lemma IsUnitUniformVec.map_coord {d : ℕ} {P : Measure Ω} {W : Ω → Fin d → ℝ}
    (hW : IsUnitUniformVec P W) (i : Fin d) :
    Measure.map (fun ω ↦ W ω i) P = TauCeti.Probability.uniformMeasure 0 1 := hW.2.2 i

lemma IsUnitUniformVec.hasLaw_coord {d : ℕ} {P : Measure Ω} {W : Ω → Fin d → ℝ}
    (hW : IsUnitUniformVec P W) (i : Fin d) :
    HasLaw (fun ω ↦ W ω i) (TauCeti.Probability.uniformMeasure 0 1) P :=
  ⟨(hW.measurable_coord i).aemeasurable, hW.map_coord i⟩

/-- Under any probability measure $P$ and positive dimension $d \ge 1$, the constant zero vector
fails `IsStdGaussianVec`. -/
theorem not_isStdGaussianVec_const_zero {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    (hd : 1 ≤ d) :
    ¬ IsStdGaussianVec P (fun _ : Ω ↦ (0 : Fin d → ℝ)) := by
  intro hZ
  let i₀ : Fin d := ⟨0, hd⟩
  have hmap := hZ.map_coord i₀
  have hns : NullSingletonClass (ProbabilityTheory.gaussianReal 0 1) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
  have hzero : ProbabilityTheory.gaussianReal 0 1 {(0 : ℝ)} = 0 := measure_singleton (0 : ℝ)
  rw [← hmap, show (fun _ : Ω ↦ (0 : Fin d → ℝ) i₀) = fun _ : Ω ↦ (0 : ℝ) from rfl,
    Measure.map_const, measure_univ, one_smul,
    Measure.dirac_apply_of_mem (Set.mem_singleton 0)] at hzero
  exact one_ne_zero hzero

/-- Under any probability measure $P$ and positive dimension $d \ge 1$, the constant zero vector
fails `IsUnitUniformVec`. -/
theorem not_isUnitUniformVec_const_zero {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    (hd : 1 ≤ d) :
    ¬ IsUnitUniformVec P (fun _ : Ω ↦ (0 : Fin d → ℝ)) := by
  intro hW
  let i₀ : Fin d := ⟨0, hd⟩
  have hmap := hW.map_coord i₀
  have hzero : TauCeti.Probability.uniformMeasure 0 1 {(0 : ℝ)} = 0 := by
    rw [TauCeti.Probability.uniformMeasure_apply]
    have hempty : ({(0 : ℝ)} : Set ℝ) ∩ Set.Ioc 0 1 = ∅ := by ext x; simp
    rw [hempty, measure_empty, mul_zero]
  rw [← hmap, show (fun _ : Ω ↦ (0 : Fin d → ℝ) i₀) = fun _ : Ω ↦ (0 : ℝ) from rfl,
    Measure.map_const, measure_univ, one_smul,
    Measure.dirac_apply_of_mem (Set.mem_singleton 0)] at hzero
  exact one_ne_zero hzero

end NoiseVectorLaws

section NoiseProductMeasures

/-- Canonical $d$-fold product probability measure $\mathcal{N}(0, 1)^{\otimes d}$ on
`Fin d → ℝ`. -/
noncomputable def stdGaussianPiMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 1

lemma stdGaussianPiMeasure_def (d : ℕ) :
    stdGaussianPiMeasure d = Measure.pi fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 1 := by rfl

/-- `stdGaussianPiMeasure d` is a probability measure for every $d \in \mathbb{N}$. -/
instance isProbabilityMeasure_stdGaussianPiMeasure (d : ℕ) :
    IsProbabilityMeasure (stdGaussianPiMeasure d) := by
  rw [stdGaussianPiMeasure_def]; infer_instance

/-- The identity map on `Fin d → ℝ` satisfies `IsStdGaussianVec` under
`stdGaussianPiMeasure d`. -/
theorem isStdGaussianVec_id_stdGaussianPiMeasure (d : ℕ) :
    IsStdGaussianVec (stdGaussianPiMeasure d) id := by
  refine ⟨measurable_id, ?_, fun i ↦ ?_⟩
  · rw [stdGaussianPiMeasure_def]
    exact ProbabilityTheory.iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  · rw [stdGaussianPiMeasure_def]
    exact (MeasureTheory.measurePreserving_eval
      (fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 1) i).map_eq

/-- Canonical $d$-fold product probability measure $\mathcal{U}(0, 1)^{\otimes d}$ on
`Fin d → ℝ`. -/
noncomputable def unitUniformPiMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure 0 1

lemma unitUniformPiMeasure_def (d : ℕ) :
    unitUniformPiMeasure d = Measure.pi fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure 0 1 :=
  by rfl

/-- `unitUniformPiMeasure d` is a probability measure for every $d \in \mathbb{N}$. -/
instance isProbabilityMeasure_unitUniformPiMeasure (d : ℕ) :
    IsProbabilityMeasure (unitUniformPiMeasure d) := by
  rw [unitUniformPiMeasure_def]; infer_instance

/-- The identity map on `Fin d → ℝ` satisfies `IsUnitUniformVec` under
`unitUniformPiMeasure d`. -/
theorem isUnitUniformVec_id_unitUniformPiMeasure (d : ℕ) :
    IsUnitUniformVec (unitUniformPiMeasure d) id := by
  refine ⟨measurable_id, ?_, fun i ↦ ?_⟩
  · rw [unitUniformPiMeasure_def]
    exact ProbabilityTheory.iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  · rw [unitUniformPiMeasure_def]
    exact (MeasureTheory.measurePreserving_eval
      (fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure 0 1) i).map_eq

/-- Positive existence witness for `IsStdGaussianVec` in arbitrary dimension $d \in \mathbb{N}$. -/
theorem exists_isStdGaussianVec (d : ℕ) :
    ∃ (P : Measure (Fin d → ℝ)) (Z : (Fin d → ℝ) → Fin d → ℝ),
      IsProbabilityMeasure P ∧ IsStdGaussianVec P Z :=
  ⟨stdGaussianPiMeasure d, id, inferInstance, isStdGaussianVec_id_stdGaussianPiMeasure d⟩

/-- Positive existence witness for `IsUnitUniformVec` in arbitrary dimension $d \in \mathbb{N}$. -/
theorem exists_isUnitUniformVec (d : ℕ) :
    ∃ (P : Measure (Fin d → ℝ)) (W : (Fin d → ℝ) → Fin d → ℝ),
      IsProbabilityMeasure P ∧ IsUnitUniformVec P W :=
  ⟨unitUniformPiMeasure d, id, inferInstance, isUnitUniformVec_id_unitUniformPiMeasure d⟩

/-- Negative existence witness for `IsStdGaussianVec` on the nontrivial carrier
`Fin d → ℝ` ($d \ge 1$) equipped with `stdGaussianPiMeasure d`. -/
theorem exists_not_isStdGaussianVec {d : ℕ} (hd : 1 ≤ d) :
    ∃ Z : (Fin d → ℝ) → Fin d → ℝ, ¬ IsStdGaussianVec (stdGaussianPiMeasure d) Z :=
  ⟨fun _ ↦ 0, not_isStdGaussianVec_const_zero hd⟩

/-- Negative existence witness for `IsUnitUniformVec` on the nontrivial carrier
`Fin d → ℝ` ($d \ge 1$) equipped with `unitUniformPiMeasure d`. -/
theorem exists_not_isUnitUniformVec {d : ℕ} (hd : 1 ≤ d) :
    ∃ W : (Fin d → ℝ) → Fin d → ℝ, ¬ IsUnitUniformVec (unitUniformPiMeasure d) W :=
  ⟨fun _ ↦ 0, not_isUnitUniformVec_const_zero hd⟩

end NoiseProductMeasures

end Papers.arxiv_2211_05496
