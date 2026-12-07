module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boxin Zhao, Boxiang Lyu, Mladen Kolar,
   "L-SVRG and L-Katyusha with Adaptive Sampling", arXiv:2201.13387 (v3),
   https://arxiv.org/abs/2201.13387. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FinCases

/-!
# Adaptive Online Stochastic Mirror Descent (`AdaOSMD`) on the Truncated Simplex

This module formalizes the `AdaOSMD` adaptive importance-sampling meta-algorithm and its
capped-simplex entropic mirror-descent subproblem solver from Section 2 of Boxin Zhao,
Boxiang Lyu, and Mladen Kolar, *L-SVRG and L-Katyusha with Adaptive Sampling*
(`arXiv:2201.13387v3`). All declarations are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2201_13387.truncatedSimplex`: the truncated probability simplex
  $\mathcal{A} = \mathcal{P}_{n-1} \cap [\alpha/n, \infty)^n$, together with convexity,
  positivity, `uniformDist` membership, and convex-combination closure.
* `Papers.arxiv_2201_13387.unnormNegEntropy` and
  `Papers.arxiv_2201_13387.entropicBregman`: the unnormalized negative entropy $\Phi_e$ and
  associated Bregman divergence $D_{\Phi_e}$, with nonnegativity, zero characterization,
  linearization identity, and three-point identity.
* `Papers.arxiv_2201_13387.adaOsmdInitGradBound`, `Papers.arxiv_2201_13387.adaOsmdNumExperts`,
  `Papers.arxiv_2201_13387.adaOsmdExpertRate`, `Papers.arxiv_2201_13387.adaOsmdMetaRate`, and
  `Papers.arxiv_2201_13387.adaOsmdInitWeight`: hyperparameter schedules and initial expert
  distribution (proved to be a probability distribution via telescoping summation).
* `Papers.arxiv_2201_13387.samplingLoss`, `Papers.arxiv_2201_13387.samplingLossEst`, and
  `Papers.arxiv_2201_13387.samplingLossGradEst`: the importance-sampling objective $l^S_t$ and
  its single-sample importance-weighted estimators, with unbiasedness theorems
  `sum_prob_mul_samplingLossEst` and `sum_prob_smul_samplingLossGradEst` matching
  `hasDerivAt_samplingLoss_coord`.
* `Papers.arxiv_2201_13387.osmdUnnormUpdate` and
  `Papers.arxiv_2201_13387.cappingSimplexSolver`: the unnormalized multiplicative update and
  sorting-threshold KKT projection onto $\mathcal{A}$, proved to lie in `truncatedSimplex n α`
  and uniquely minimize `entropicBregman` and `mirrorDescentObj` on `truncatedSimplex n α`.
* `Papers.arxiv_2201_13387.adaOsmdMixture`, `Papers.arxiv_2201_13387.adaOsmdStep`, and
  `Papers.arxiv_2201_13387.adaOsmdTrajectory`: full `AdaOSMD` ensemble update and trajectory,
  preserving `IsProbDist` on meta-weights and `truncatedSimplex` membership on all experts.

## Source correspondence

* Section 2 (`sec:lsvrg-lkatyusha-as`): `eq:expert-rates-set`, `eq:expert-rates-set-length`,
  `alg:adap-OMSD-sampler-meta` (`eq:sampling-loss-estimate`, `eq:sampling-loss-gradient-estimate`,
  `alg-step:solve-mirror-descent`), and `alg:OMSD-sampler-solver` in `arXiv:2201.13387v3`.

## Formalization Notes

Two statement discrepancies in the pseudocode of `alg:OMSD-sampler-solver` relative to
Line `alg-step:solve-mirror-descent` of `alg:adap-OMSD-sampler-meta` are paired with repaired
optimality proofs and concrete counterexample witnesses:

1. **Exponent factor in the unnormalized multiplicative step (`alg:OMSD-sampler-solver`, Line 3)**:
   the displayed formula $\tilde{p}^{t+1}_{i_t} = p^t_{i_t} \exp(\zeta_t a^t_{i_t} / (p^t_{i_t})^3)$
   omits the $1/n^2$ factor from `eq:sampling-loss-gradient-estimate` (unless absorbed into
   $\zeta_t = \eta_e / n^2$) and writes $(p^t_{i_t})^3$ in place of $p^t_{i_t} (p^t_{e,i_t})^2$.
   `osmdUnnormUpdate` uses $\eta_e a^t_{i_t} / (n^2 p^t_{i_t} (p^t_{e,i_t})^2)$, and
   `exists_alg4_exp_typo_not_isMinOn_mirrorDescentObj` gives a `Fin 2` witness where the literal
   update fails `IsMinOn`.
2. **Sorting-permutation direction in the capping step (`alg:OMSD-sampler-solver`, Line 8)**:
   for a non-decreasing sort $\pi$ ($\tilde{p}_{\pi(1)} \le \dots \le \tilde{p}_{\pi(n)}$),
   clamping when $\pi(i) < i^t_\star$ tests the forward image $\pi(i)$ instead of the sorted rank
   $\pi^{-1}(i) < i^t_\star$. On `Fin 2` every permutation is an involution ($\pi = \pi^{-1}$), so
   $n = 3$ (`Fin 3`) is the minimal dimension where the two tests diverge;
   `exists_alg4_pi_typo_not_mem_truncatedSimplex` gives a `Fin 3` witness where the literal test
   exits `truncatedSimplex 3 (1/2)`, whereas `cappingSimplexSolver` lies in `truncatedSimplex`
   and uniquely minimizes `entropicBregman`.
-/

public section

namespace Papers.arxiv_2201_13387

open scoped BigOperators

/-! ### 1. Truncated probability simplex and unnormalized negative entropy -/

/-- The truncated probability simplex
$\mathcal{A} = \mathcal{P}_{n-1} \cap [\alpha/n, \infty)^n \subseteq \mathbb{R}^n$. -/
def truncatedSimplex (n : ℕ) (α : ℝ) : Set (Fin n → ℝ) :=
  {p | ProbabilityTheory.IsProbDist p ∧ ∀ i : Fin n, α / (n : ℝ) ≤ p i}

lemma truncatedSimplex_def (n : ℕ) (α : ℝ) :
    truncatedSimplex n α =
      {p | ProbabilityTheory.IsProbDist p ∧ ∀ i : Fin n, α / (n : ℝ) ≤ p i} := by rfl

@[simp, grind =]
lemma mem_truncatedSimplex_iff {n : ℕ} {α : ℝ} {p : Fin n → ℝ} :
    p ∈ truncatedSimplex n α ↔
      ProbabilityTheory.IsProbDist p ∧ ∀ i : Fin n, α / (n : ℝ) ≤ p i := by rfl

/-- When $\alpha > 0$, every coordinate of $p \in \mathcal{A}$ is strictly positive. -/
theorem pos_of_mem_truncatedSimplex {n : ℕ} {α : ℝ} {p : Fin n → ℝ}
    (hα : 0 < α) (hp : p ∈ truncatedSimplex n α) (i : Fin n) : 0 < p i :=
  (div_pos hα (Nat.cast_pos.mpr i.pos)).trans_le (hp.2 i)

/-- The uniform probability distribution $(1/n, \dots, 1/n)$ on `Fin n`. -/
noncomputable def uniformDist (n : ℕ) (i : Fin n) : ℝ :=
  have _ := i
  (n : ℝ)⁻¹

lemma uniformDist_def (n : ℕ) : uniformDist n = fun _ ↦ (n : ℝ)⁻¹ := by rfl

@[simp, grind =]
lemma uniformDist_apply (n : ℕ) (i : Fin n) : uniformDist n i = (n : ℝ)⁻¹ := by rfl

/-- For $n > 0$, `uniformDist n` is a valid probability distribution on `Fin n`. -/
theorem isProbDist_uniformDist {n : ℕ} (hn : 0 < n) :
    ProbabilityTheory.IsProbDist (uniformDist n) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg n), ?_⟩
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp [hnR]

/-- For $n > 0$ and $\alpha \le 1$, `uniformDist n` belongs to `truncatedSimplex n α`. -/
theorem uniformDist_mem_truncatedSimplex {n : ℕ} {α : ℝ} (hn : 0 < n) (hα : α ≤ 1) :
    uniformDist n ∈ truncatedSimplex n α := by
  refine ⟨isProbDist_uniformDist hn, fun _ ↦ ?_⟩
  simp only [uniformDist_apply, div_eq_mul_inv]
  simpa using mul_le_mul_of_nonneg_right hα (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- For $n > 0$ and $\alpha \le 1$, the truncated simplex `truncatedSimplex n α` is nonempty. -/
theorem truncatedSimplex_nonempty {n : ℕ} {α : ℝ} (hn : 0 < n) (hα : α ≤ 1) :
    (truncatedSimplex n α).Nonempty :=
  ⟨uniformDist n, uniformDist_mem_truncatedSimplex hn hα⟩

/-- At $\alpha = 1$, the only member of `truncatedSimplex n 1` is `uniformDist n`. -/
theorem eq_uniformDist_of_mem_truncatedSimplex_one {n : ℕ} {p : Fin n → ℝ}
    (hp : p ∈ truncatedSimplex n 1) : p = uniformDist n := by
  funext i
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.pos.ne'
  have hsub : ∀ j : Fin n, 0 ≤ p j - (n : ℝ)⁻¹ := fun j ↦ by
    have hj := hp.2 j; rw [one_div] at hj; linarith
  have hsum : ∑ j : Fin n, (p j - (n : ℝ)⁻¹) = 0 := by
    rw [Finset.sum_sub_distrib, hp.1.sum_eq_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hnR, sub_self]
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hsub j).mp hsum i (Finset.mem_univ i)
  rw [uniformDist_apply]; linarith

/-- The truncated probability simplex `truncatedSimplex n α` is convex. -/
theorem convex_truncatedSimplex (n : ℕ) (α : ℝ) : Convex ℝ (truncatedSimplex n α) := by
  intro p hp q hq a b ha hb hab
  rw [mem_truncatedSimplex_iff, ProbabilityTheory.isProbDist_iff]
  refine ⟨⟨fun i ↦ add_nonneg (mul_nonneg ha (hp.1.nonneg i)) (mul_nonneg hb (hq.1.nonneg i)),
    ?_⟩, fun i ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hp.1.sum_eq_one, hq.1.sum_eq_one, mul_one, mul_one, hab]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      α / (n : ℝ) = (a + b) * (α / (n : ℝ)) := by rw [hab, one_mul]
      _ = a * (α / (n : ℝ)) + b * (α / (n : ℝ)) := by ring
      _ ≤ a * p i + b * q i :=
        add_le_add (mul_le_mul_of_nonneg_left (hp.2 i) ha)
          (mul_le_mul_of_nonneg_left (hq.2 i) hb)

/-- Any convex combination $\sum_e \theta_e p_e$ of distributions $p_e \in \mathcal{A}$ weighted
by a probability distribution $\theta$ belongs to $\mathcal{A}$. -/
theorem convexComb_mem_truncatedSimplex {n numE : ℕ} {α : ℝ} {θ : Fin numE → ℝ}
    {experts : Fin numE → Fin n → ℝ} (hθ : ProbabilityTheory.IsProbDist θ)
    (hexp : ∀ e, experts e ∈ truncatedSimplex n α) :
    (fun i ↦ ∑ e : Fin numE, θ e * experts e i) ∈ truncatedSimplex n α := by
  rw [mem_truncatedSimplex_iff, ProbabilityTheory.isProbDist_iff]
  refine ⟨⟨fun i ↦ Finset.sum_nonneg fun e _ ↦ mul_nonneg (hθ.nonneg e) ((hexp e).1.nonneg i),
    ?_⟩, fun i ↦ ?_⟩
  · rw [Finset.sum_comm]
    have hinner : ∀ e : Fin numE, ∑ i : Fin n, θ e * experts e i = θ e := fun e ↦ by
      rw [← Finset.mul_sum, (hexp e).1.sum_eq_one, mul_one]
    simp [hinner, hθ.sum_eq_one]
  · calc
      α / (n : ℝ) = ∑ e : Fin numE, θ e * (α / (n : ℝ)) := by
        rw [← Finset.sum_mul, hθ.sum_eq_one, one_mul]
      _ ≤ ∑ e : Fin numE, θ e * experts e i :=
        Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left ((hexp e).2 i) (hθ.nonneg e)

/-- The unnormalized negative entropy
$\Phi_e(x) = \sum_{m=1}^M x_m \log x_m - \sum_{m=1}^M x_m$ on $\mathbb{R}^M$ ($0 \log 0 = 0$). -/
noncomputable def unnormNegEntropy {M : ℕ} (x : Fin M → ℝ) : ℝ :=
  ∑ m : Fin M, x m * Real.log (x m) - ∑ m : Fin M, x m

lemma unnormNegEntropy_def {M : ℕ} (x : Fin M → ℝ) :
    unnormNegEntropy x = ∑ m : Fin M, x m * Real.log (x m) - ∑ m : Fin M, x m := by rfl

@[simp, grind =]
lemma unnormNegEntropy_zero {M : ℕ} : unnormNegEntropy (0 : Fin M → ℝ) = 0 := by
  simp [unnormNegEntropy_def]

/-- For $x > 0$, the scalar integrand $t \mapsto t \log t - t$ of $\Phi_e$ has derivative
$\log x$ at $x$. -/
theorem hasDerivAt_unnormNegEntropy_term {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ t * Real.log t - t) (Real.log x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
    (hasDerivAt_id x).mul (Real.hasDerivAt_log hx.ne')
  have h2 : HasDerivAt (fun t : ℝ ↦ t * Real.log t - t) (1 * Real.log x + x * x⁻¹ - 1) x :=
    h1.sub (hasDerivAt_id x)
  rw [one_mul, mul_inv_cancel₀ hx.ne', add_sub_cancel_right] at h2
  exact h2

/-- The Bregman divergence
$D_{\Phi_e}(p \Vert q) = \sum_{m=1}^M (p_m \log(p_m / q_m) - p_m + q_m)$ induced by $\Phi_e$. -/
noncomputable def entropicBregman {M : ℕ} (p q : Fin M → ℝ) : ℝ :=
  ∑ m : Fin M, (p m * Real.log (p m / q m) - p m + q m)

lemma entropicBregman_def {M : ℕ} (p q : Fin M → ℝ) :
    entropicBregman p q = ∑ m : Fin M, (p m * Real.log (p m / q m) - p m + q m) := by rfl

@[simp, grind =]
lemma entropicBregman_self {M : ℕ} (p : Fin M → ℝ) : entropicBregman p p = 0 := by
  rw [entropicBregman_def]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  by_cases hm : p m = 0
  · simp [hm]
  · rw [div_self hm, Real.log_one, mul_zero, zero_sub, neg_add_cancel]

/-- For $p \in [0, \infty)^M$ and $q \in (0, \infty)^M$, `entropicBregman p q` equals the
first-order Bregman linearization
$\Phi_e(p) - \Phi_e(q) - \langle \nabla \Phi_e(q), p - q \rangle$. -/
theorem entropicBregman_eq_sub_linear {M : ℕ} {p q : Fin M → ℝ}
    (hp : ∀ m, 0 ≤ p m) (hq : ∀ m, 0 < q m) :
    entropicBregman p q =
      unnormNegEntropy p - unnormNegEntropy q -
        ∑ m : Fin M, Real.log (q m) * (p m - q m) := by
  rw [entropicBregman_def, unnormNegEntropy_def, unnormNegEntropy_def]
  have hterm : ∀ m : Fin M,
      p m * Real.log (p m / q m) - p m + q m =
        (p m * Real.log (p m) - p m) - (q m * Real.log (q m) - q m) -
          Real.log (q m) * (p m - q m) := fun m ↦ by
    rcases (hp m).eq_or_lt with hm0 | hmpos
    · simp [← hm0]; ring
    · rw [Real.log_div hmpos.ne' (hq m).ne']; ring
  simp only [hterm, Finset.sum_sub_distrib]

/-- Three-point identity for the unnormalized entropic Bregman divergence on $[0, \infty)^M \times
(0, \infty)^M \times (0, \infty)^M$. -/
theorem entropicBregman_sub_entropicBregman {M : ℕ} {p r q : Fin M → ℝ}
    (hp : ∀ m, 0 ≤ p m) (hr : ∀ m, 0 < r m) (hq : ∀ m, 0 < q m) :
    entropicBregman p q - entropicBregman r q =
      entropicBregman p r + ∑ m : Fin M, (p m - r m) * Real.log (r m / q m) := by
  rw [entropicBregman_def, entropicBregman_def, entropicBregman_def, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rcases (hp m).eq_or_lt with hm0 | hmpos
  · simp [← hm0]; ring
  · have hmul : (p m / r m) * (r m / q m) = p m / q m := by field_simp [(hr m).ne', (hq m).ne']
    rw [← hmul, Real.log_mul (div_ne_zero hmpos.ne' (hr m).ne')
      (div_ne_zero (hr m).ne' (hq m).ne')]
    ring

private lemma entropicBregman_term_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    0 ≤ x * Real.log (x / y) - x + y := by
  rcases hx.eq_or_lt with rfl | hxpos
  · simp [hy.le]
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hy hxpos)
    rw [Real.log_div hy.ne' hxpos.ne', ← neg_sub, ← Real.log_div hxpos.ne' hy.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hxpos.le
    have hxy : x * (y / x - 1) = y - x := by field_simp [hxpos.ne']
    linarith

/-- For $p \in [0, \infty)^M$ and $q \in (0, \infty)^M$, $D_{\Phi_e}(p \Vert q) \ge 0$. -/
theorem entropicBregman_nonneg {M : ℕ} {p q : Fin M → ℝ}
    (hp : ∀ m, 0 ≤ p m) (hq : ∀ m, 0 < q m) : 0 ≤ entropicBregman p q := by
  rw [entropicBregman_def]
  exact Finset.sum_nonneg fun m _ ↦ entropicBregman_term_nonneg (hp m) (hq m)

/-- For $p \in [0, \infty)^M$ and $q \in (0, \infty)^M$, $D_{\Phi_e}(p \Vert q) = 0$ if and only if
$p = q$. -/
theorem entropicBregman_eq_zero_iff {M : ℕ} {p q : Fin M → ℝ}
    (hp : ∀ m, 0 ≤ p m) (hq : ∀ m, 0 < q m) :
    entropicBregman p q = 0 ↔ p = q := by
  refine ⟨fun hzero ↦ ?_, fun h ↦ h ▸ entropicBregman_self p⟩
  rw [entropicBregman_def] at hzero
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦
    entropicBregman_term_nonneg (hp m) (hq m)).mp hzero
  funext m
  have hm := hall m (Finset.mem_univ m)
  rcases (hp m).eq_or_lt with hm0 | hmpos
  · rw [← hm0] at hm
    simp only [zero_div, Real.log_zero, mul_zero, sub_zero, zero_add] at hm
    exact absurd hm (hq m).ne'
  · by_contra hne
    have hdiv_ne : q m / p m ≠ 1 := fun h1 ↦ hne ((div_eq_one_iff_eq hmpos.ne').mp h1).symm
    have hstrict := Real.log_lt_sub_one_of_pos (div_pos (hq m) hmpos) hdiv_ne
    rw [Real.log_div (hq m).ne' hmpos.ne', ← neg_sub, ← Real.log_div hmpos.ne' (hq m).ne']
      at hstrict
    have hmul := mul_lt_mul_of_pos_left hstrict hmpos
    have hqp : p m * (q m / p m - 1) = q m - p m := by field_simp [hmpos.ne']
    linarith

/-! ### 2. `AdaOSMD` schedules, unbiased estimators, and exponential weight updates -/

/-- Initial gradient norm bound $\bar{a}^1 = \max_{i \in [n]} \Vert \nabla f_i(x^0) \Vert$. -/
def adaOsmdInitGradBound {E : Type*} [NormedAddCommGroup E] {n : ℕ} (hn : 0 < n)
    (g : Fin n → E → E) (x₀ : E) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (fun i ↦ ‖g i x₀‖)

lemma adaOsmdInitGradBound_def {E : Type*} [NormedAddCommGroup E] {n : ℕ} (hn : 0 < n)
    (g : Fin n → E → E) (x₀ : E) :
    adaOsmdInitGradBound hn g x₀ =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (fun i ↦ ‖g i x₀‖) := by rfl

/-- Every component gradient norm at $x^0$ is bounded by `adaOsmdInitGradBound`. -/
theorem norm_le_adaOsmdInitGradBound {E : Type*} [NormedAddCommGroup E] {n : ℕ} (hn : 0 < n)
    (g : Fin n → E → E) (x₀ : E) (i : Fin n) :
    ‖g i x₀‖ ≤ adaOsmdInitGradBound hn g x₀ :=
  Finset.le_sup' (fun j ↦ ‖g j x₀‖) (Finset.mem_univ i)

/-- `adaOsmdInitGradBound` is nonnegative. -/
theorem adaOsmdInitGradBound_nonneg {E : Type*} [NormedAddCommGroup E] {n : ℕ} (hn : 0 < n)
    (g : Fin n → E → E) (x₀ : E) : 0 ≤ adaOsmdInitGradBound hn g x₀ :=
  (norm_nonneg (g ⟨0, hn⟩ x₀)).trans (norm_le_adaOsmdInitGradBound hn g x₀ ⟨0, hn⟩)

/-- Number of `AdaOSMD` experts
$E = \lfloor \frac{1}{2} \log_2(1 + \frac{4 \log(n/\alpha)}{\log n}(T - 1)) \rfloor + 1$. -/
noncomputable def adaOsmdNumExperts (n T : ℕ) (α : ℝ) : ℕ :=
  Int.toNat ⌊(1 / 2 : ℝ) *
    (Real.log (1 + 4 * Real.log ((n : ℝ) / α) / Real.log (n : ℝ) * ((T : ℝ) - 1)) /
      Real.log 2)⌋ + 1

lemma adaOsmdNumExperts_def (n T : ℕ) (α : ℝ) :
    adaOsmdNumExperts n T α =
      Int.toNat ⌊(1 / 2 : ℝ) *
        (Real.log (1 + 4 * Real.log ((n : ℝ) / α) / Real.log (n : ℝ) * ((T : ℝ) - 1)) /
          Real.log 2)⌋ + 1 := by rfl

@[simp]
lemma adaOsmdNumExperts_pos (n T : ℕ) (α : ℝ) : 0 < adaOsmdNumExperts n T α := by
  rw [adaOsmdNumExperts_def]; exact Nat.succ_pos _

/-- For $n \ge 2$, $T \ge 1$, and $0 < \alpha \le 1$, the floor argument in `adaOsmdNumExperts` is
nonnegative, so `Int.toNat` incurs no truncation and the cast to `ℤ` equals the floor $+ 1$. -/
theorem coe_adaOsmdNumExperts {n T : ℕ} {α : ℝ} (hn : 2 ≤ n) (hT : 1 ≤ T)
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (adaOsmdNumExperts n T α : ℤ) =
      ⌊(1 / 2 : ℝ) *
        (Real.log (1 + 4 * Real.log ((n : ℝ) / α) / Real.log (n : ℝ) * ((T : ℝ) - 1)) /
          Real.log 2)⌋ + 1 := by
  rw [adaOsmdNumExperts_def, Nat.cast_add, Nat.cast_one]
  congr 1
  apply Int.toNat_of_nonneg
  rw [Int.floor_nonneg]
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le one_lt_two hn)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hlognα : 0 ≤ Real.log ((n : ℝ) / α) :=
    Real.log_nonneg ((one_le_div hα0).mpr (hα1.trans hn1.le))
  have hT1 : 0 ≤ (T : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hT)
  have hterm : 0 ≤ 4 * Real.log ((n : ℝ) / α) / Real.log (n : ℝ) * ((T : ℝ) - 1) :=
    mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hlognα) hlogn.le) hT1
  exact mul_nonneg (by norm_num)
    (div_nonneg (Real.log_nonneg (by linarith)) (Real.log_pos one_lt_two).le)

/-- Expert learning rate $\eta_e = 2^e \frac{\alpha^3}{n^3 \bar{a}^1} \sqrt{\frac{\log n}{2 T}}$
for 0-indexed expert $e \in \mathbb{N}$ (matching $2^{(e+1)-1}$ for 1-indexed $e$). -/
noncomputable def adaOsmdExpertRate (n T : ℕ) (α aBar1 : ℝ) (e : ℕ) : ℝ :=
  (2 : ℝ) ^ e * (α ^ 3 / ((n : ℝ) ^ 3 * aBar1)) * Real.sqrt (Real.log (n : ℝ) / (2 * (T : ℝ)))

lemma adaOsmdExpertRate_def (n T : ℕ) (α aBar1 : ℝ) (e : ℕ) :
    adaOsmdExpertRate n T α aBar1 e =
      (2 : ℝ) ^ e * (α ^ 3 / ((n : ℝ) ^ 3 * aBar1)) *
        Real.sqrt (Real.log (n : ℝ) / (2 * (T : ℝ))) := by rfl

/-- Under $n \ge 2$, $T > 0$, $\alpha > 0$, and $\bar{a}^1 > 0$, every expert learning rate is
strictly positive. -/
theorem adaOsmdExpertRate_pos {n T : ℕ} {α aBar1 : ℝ} (hn : 2 ≤ n) (hT : 0 < T)
    (hα : 0 < α) (ha : 0 < aBar1) (e : ℕ) :
    0 < adaOsmdExpertRate n T α aBar1 e := by
  rw [adaOsmdExpertRate_def]
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le one_lt_two hn)
  refine mul_pos (mul_pos (pow_pos zero_lt_two e)
    (div_pos (pow_pos hα 3) (mul_pos (pow_pos (zero_lt_one.trans hn1) 3) ha))) ?_
  exact Real.sqrt_pos.mpr (div_pos (Real.log_pos hn1) (mul_pos zero_lt_two (Nat.cast_pos.mpr hT)))

/-- For $\alpha \ge 0$ and $\bar{a}^1 \ge 0$, `adaOsmdExpertRate n T α aBar1` is monotone. -/
theorem monotone_adaOsmdExpertRate (n T : ℕ) {α aBar1 : ℝ} (hα : 0 ≤ α) (ha : 0 ≤ aBar1) :
    Monotone (adaOsmdExpertRate n T α aBar1) := by
  intro e₁ e₂ he
  rw [adaOsmdExpertRate_def, adaOsmdExpertRate_def]
  have hfac :
      0 ≤ (α ^ 3 / ((n : ℝ) ^ 3 * aBar1)) * Real.sqrt (Real.log (n : ℝ) / (2 * (T : ℝ))) :=
    mul_nonneg (div_nonneg (pow_nonneg hα 3) (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) 3) ha))
      (Real.sqrt_nonneg _)
  simpa [mul_assoc] using mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two he) hfac

/-- Meta-algorithm learning rate $\gamma = \frac{\alpha}{n} \sqrt{\frac{8}{T \bar{a}^1}}$. -/
noncomputable def adaOsmdMetaRate (n T : ℕ) (α aBar1 : ℝ) : ℝ :=
  (α / (n : ℝ)) * Real.sqrt (8 / ((T : ℝ) * aBar1))

lemma adaOsmdMetaRate_def (n T : ℕ) (α aBar1 : ℝ) :
    adaOsmdMetaRate n T α aBar1 = (α / (n : ℝ)) * Real.sqrt (8 / ((T : ℝ) * aBar1)) := by rfl

/-- Under $n > 0$, $T > 0$, $\alpha > 0$, and $\bar{a}^1 > 0$, `adaOsmdMetaRate` is positive. -/
theorem adaOsmdMetaRate_pos {n T : ℕ} {α aBar1 : ℝ} (hn : 0 < n) (hT : 0 < T)
    (hα : 0 < α) (ha : 0 < aBar1) : 0 < adaOsmdMetaRate n T α aBar1 := by
  rw [adaOsmdMetaRate_def]
  exact mul_pos (div_pos hα (Nat.cast_pos.mpr hn))
    (Real.sqrt_pos.mpr (div_pos (by norm_num) (mul_pos (Nat.cast_pos.mpr hT) ha)))

/-- Initial expert weight $\theta^1_e = (1 + 1/E) / ((e + 1)(e + 2))$ for 0-indexed `e : Fin numE`
(corresponding to $(1 + 1/E) / (e(e+1))$ for 1-indexed $e \in [E]$). -/
noncomputable def adaOsmdInitWeight (numE : ℕ) (e : Fin numE) : ℝ :=
  (1 + (numE : ℝ)⁻¹) / (((e.1 : ℝ) + 1) * ((e.1 : ℝ) + 2))

lemma adaOsmdInitWeight_def (numE : ℕ) :
    adaOsmdInitWeight numE =
      fun e : Fin numE ↦ (1 + (numE : ℝ)⁻¹) / (((e.1 : ℝ) + 1) * ((e.1 : ℝ) + 2)) := by rfl

@[simp, grind =]
lemma adaOsmdInitWeight_apply (numE : ℕ) (e : Fin numE) :
    adaOsmdInitWeight numE e =
      (1 + (numE : ℝ)⁻¹) / (((e.1 : ℝ) + 1) * ((e.1 : ℝ) + 2)) := by rfl

/-- Every coordinate of `adaOsmdInitWeight numE` is strictly positive. -/
theorem adaOsmdInitWeight_pos {numE : ℕ} (e : Fin numE) : 0 < adaOsmdInitWeight numE e := by
  rw [adaOsmdInitWeight_apply]
  exact div_pos (add_pos_of_pos_of_nonneg zero_lt_one (inv_nonneg.mpr (Nat.cast_nonneg numE)))
    (mul_pos (by positivity) (by positivity))

private lemma sum_range_inv_mul_succ (m : ℕ) :
    ∑ k ∈ Finset.range m, ((((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹) =
      (m : ℝ) / ((m : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hm2 : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
    push_cast; field_simp [hm1, hm2]; ring

/-- For `0 < numE`, `adaOsmdInitWeight numE` is a valid probability distribution on `Fin numE`. -/
theorem isProbDist_adaOsmdInitWeight {numE : ℕ} (hE : 0 < numE) :
    ProbabilityTheory.IsProbDist (adaOsmdInitWeight numE) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun e ↦ (adaOsmdInitWeight_pos e).le, ?_⟩
  have hER : (numE : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hE.ne'
  have hER1 : (numE : ℝ) + 1 ≠ 0 := by positivity
  simp only [adaOsmdInitWeight_apply, div_eq_mul_inv]
  rw [Fin.sum_univ_eq_sum_range
      (fun k : ℕ ↦ (1 + (numE : ℝ)⁻¹) * (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹),
    ← Finset.mul_sum, sum_range_inv_mul_succ]
  field_simp [hER, hER1]

/-- Importance-sampling loss $l^S_t(q) = \frac{1}{n^2} \sum_{i=1}^n \frac{a_i}{q_i}$. -/
noncomputable def samplingLoss {n : ℕ} (a q : Fin n → ℝ) : ℝ :=
  ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, a i / q i

lemma samplingLoss_def {n : ℕ} (a q : Fin n → ℝ) :
    samplingLoss a q = ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, a i / q i := by rfl

/-- Single-sample importance-weighted estimator
$\hat{l}^S_t(p_e; p) = \frac{1}{n^2} \frac{a_{i_t}}{p_{i_t} p_{e,i_t}}$ of `samplingLoss`. -/
noncomputable def samplingLossEst (n : ℕ) (a_it p_it pe_it : ℝ) : ℝ :=
  ((n : ℝ) ^ 2)⁻¹ * (a_it / (p_it * pe_it))

lemma samplingLossEst_def (n : ℕ) (a_it p_it pe_it : ℝ) :
    samplingLossEst n a_it p_it pe_it = ((n : ℝ) ^ 2)⁻¹ * (a_it / (p_it * pe_it)) := by rfl

/-- Single-coordinate importance-weighted gradient estimator
$[\nabla \hat{l}^S_t(p_e; p)]_j = -\mathbf{1}_{j = i_t} \frac{1}{n^2}
\frac{a_{i_t}}{p_{i_t} p_{e,i_t}^2}$ of `samplingLoss`. -/
noncomputable def samplingLossGradEst {n : ℕ} (i_t : Fin n) (a_it p_it pe_it : ℝ)
    (j : Fin n) : ℝ :=
  if j = i_t then -(((n : ℝ) ^ 2)⁻¹ * (a_it / (p_it * pe_it ^ 2))) else 0

lemma samplingLossGradEst_def {n : ℕ} (i_t : Fin n) (a_it p_it pe_it : ℝ) :
    samplingLossGradEst i_t a_it p_it pe_it =
      fun j ↦ if j = i_t then -(((n : ℝ) ^ 2)⁻¹ * (a_it / (p_it * pe_it ^ 2))) else 0 := by rfl

@[simp, grind =]
lemma samplingLossGradEst_apply {n : ℕ} (i_t : Fin n) (a_it p_it pe_it : ℝ) (j : Fin n) :
    samplingLossGradEst i_t a_it p_it pe_it j =
      if j = i_t then -(((n : ℝ) ^ 2)⁻¹ * (a_it / (p_it * pe_it ^ 2))) else 0 := by rfl

/-- Unbiasedness of `samplingLossEst`: when every coordinate of $p$ is nonzero, the $p$-weighted
expectation of $\hat{l}^S_t(p_e; p)$ equals `samplingLoss a pe`. -/
theorem sum_prob_mul_samplingLossEst {n : ℕ} {a p pe : Fin n → ℝ} (hp : ∀ i, p i ≠ 0) :
    ∑ i : Fin n, p i * samplingLossEst n (a i) (p i) (pe i) = samplingLoss a pe := by
  rw [samplingLoss_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [samplingLossEst_def]
  have hpi := hp i
  calc
    p i * (((n : ℝ) ^ 2)⁻¹ * (a i / (p i * pe i)))
        = ((n : ℝ) ^ 2)⁻¹ * (p i * (a i / (p i * pe i))) := by ring
    _ = ((n : ℝ) ^ 2)⁻¹ * (a i / pe i) := by
          congr 1
          rw [div_eq_mul_inv, mul_inv, ← mul_assoc, mul_comm (p i) (a i), mul_assoc,
            ← mul_assoc (p i), mul_inv_cancel₀ hpi, one_mul, ← div_eq_mul_inv]

/-- Exact partial derivative of `samplingLoss a` with respect to the $j$-th coordinate at any
$q$ with $q_j \ne 0$. -/
theorem hasDerivAt_samplingLoss_coord {n : ℕ} (a pe : Fin n → ℝ) (j : Fin n) (hpe : pe j ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ samplingLoss a (Function.update pe j t))
      (-(((n : ℝ) ^ 2)⁻¹ * (a j / pe j ^ 2))) (pe j) := by
  have hfun :
      (fun t : ℝ ↦ samplingLoss a (Function.update pe j t)) =
        fun t : ℝ ↦
          ((n : ℝ) ^ 2)⁻¹ * (a j * t⁻¹ + ∑ i ∈ Finset.univ.erase j, a i / pe i) := by
    funext t
    rw [samplingLoss_def]
    congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self, div_eq_mul_inv]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hfun]
  convert (((hasDerivAt_inv hpe).const_mul (a j)).add_const _).const_mul (((n : ℝ) ^ 2)⁻¹) using 1
  ring

/-- Unbiasedness of `samplingLossGradEst`: when every coordinate of $p$ is nonzero, the
$p$-weighted expectation of the $j$-th coordinate of $\nabla \hat{l}^S_t(p_e; p)$ equals
$-\frac{1}{n^2} \frac{a_j}{p_{e,j}^2}$, matching `hasDerivAt_samplingLoss_coord`. -/
theorem sum_prob_smul_samplingLossGradEst {n : ℕ} {a p pe : Fin n → ℝ}
    (hp : ∀ i, p i ≠ 0) (j : Fin n) :
    ∑ i : Fin n, p i * samplingLossGradEst i (a i) (p i) (pe i) j =
      -(((n : ℝ) ^ 2)⁻¹ * (a j / pe j ^ 2)) := by
  have hsingle :
      ∑ i : Fin n, p i * samplingLossGradEst i (a i) (p i) (pe i) j =
        p j * samplingLossGradEst j (a j) (p j) (pe j) j :=
    Finset.sum_eq_single j (fun i _ hij ↦ by simp [samplingLossGradEst_apply, hij.symm])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)
  rw [hsingle, samplingLossGradEst_apply]
  simp only [↓reduceIte]
  have hpj := hp j
  calc
    p j * -(((n : ℝ) ^ 2)⁻¹ * (a j / (p j * pe j ^ 2)))
        = -(((n : ℝ) ^ 2)⁻¹ * (p j * (a j / (p j * pe j ^ 2)))) := by ring
    _ = -(((n : ℝ) ^ 2)⁻¹ * (a j / pe j ^ 2)) := by
          congr 2
          rw [div_eq_mul_inv, mul_inv, ← mul_assoc, mul_comm (p j) (a j), mul_assoc,
            ← mul_assoc (p j), mul_inv_cancel₀ hpj, one_mul, ← div_eq_mul_inv]

/-- Exponentially weighted expert meta-distribution update
$\theta^{t+1}_e = \frac{\theta^t_e \exp(-\gamma \hat{l}^S_{t,e})}
{\sum_k \theta^t_k \exp(-\gamma \hat{l}^S_{t,k})}$. -/
noncomputable def adaOsmdWeightUpdate {numE : ℕ} (γ : ℝ) (θ lossEst : Fin numE → ℝ)
    (e : Fin numE) : ℝ :=
  θ e * Real.exp (-γ * lossEst e) / ∑ k : Fin numE, θ k * Real.exp (-γ * lossEst k)

lemma adaOsmdWeightUpdate_def {numE : ℕ} (γ : ℝ) (θ lossEst : Fin numE → ℝ) :
    adaOsmdWeightUpdate γ θ lossEst =
      fun e ↦ θ e * Real.exp (-γ * lossEst e) /
        ∑ k : Fin numE, θ k * Real.exp (-γ * lossEst k) := by rfl

@[simp, grind =]
lemma adaOsmdWeightUpdate_apply {numE : ℕ} (γ : ℝ) (θ lossEst : Fin numE → ℝ) (e : Fin numE) :
    adaOsmdWeightUpdate γ θ lossEst e =
      θ e * Real.exp (-γ * lossEst e) / ∑ k : Fin numE, θ k * Real.exp (-γ * lossEst k) := by rfl

/-- `adaOsmdWeightUpdate` maps any probability distribution $\theta$ on `Fin numE` to a valid
probability distribution on `Fin numE`. -/
theorem isProbDist_adaOsmdWeightUpdate {numE : ℕ} (γ : ℝ) {θ : Fin numE → ℝ}
    (lossEst : Fin numE → ℝ) (hθ : ProbabilityTheory.IsProbDist θ) :
    ProbabilityTheory.IsProbDist (adaOsmdWeightUpdate γ θ lossEst) := by
  obtain ⟨k₀, hk₀⟩ := hθ.exists_pos
  have hterm : ∀ k : Fin numE, 0 ≤ θ k * Real.exp (-γ * lossEst k) :=
    fun k ↦ mul_nonneg (hθ.nonneg k) (Real.exp_pos _).le
  have hZpos : 0 < ∑ k : Fin numE, θ k * Real.exp (-γ * lossEst k) :=
    (mul_pos hk₀ (Real.exp_pos _)).trans_le
      (Finset.single_le_sum (fun k _ ↦ hterm k) (Finset.mem_univ k₀))
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun e ↦ div_nonneg (hterm e) hZpos.le, ?_⟩
  simp only [adaOsmdWeightUpdate_apply, div_eq_mul_inv]
  rw [← Finset.sum_mul, mul_inv_cancel₀ hZpos.ne']

/-- Strictly positive expert weights remain strictly positive after `adaOsmdWeightUpdate`. -/
theorem adaOsmdWeightUpdate_pos {numE : ℕ} (γ : ℝ) {θ : Fin numE → ℝ}
    (lossEst : Fin numE → ℝ) (hθ : ∀ k, 0 < θ k) (e : Fin numE) :
    0 < adaOsmdWeightUpdate γ θ lossEst e := by
  rw [adaOsmdWeightUpdate_apply]
  have hpos : ∀ k : Fin numE, 0 < θ k * Real.exp (-γ * lossEst k) :=
    fun k ↦ mul_pos (hθ k) (Real.exp_pos _)
  exact div_pos (hpos e)
    ((hpos e).trans_le (Finset.single_le_sum (fun k _ ↦ (hpos k).le) (Finset.mem_univ e)))

/-! ### 3. Mirror-descent subproblem, KKT sorting solver, and `AdaOSMD` trajectory -/

/-- The online mirror-descent objective
$p \mapsto \eta \langle p, g \rangle + D_{\Phi_e}(p \Vert p_e)$ on $\mathbb{R}^n$. -/
noncomputable def mirrorDescentObj {n : ℕ} (η : ℝ) (gradEst pe p : Fin n → ℝ) : ℝ :=
  η * (∑ i : Fin n, p i * gradEst i) + entropicBregman p pe

lemma mirrorDescentObj_def {n : ℕ} (η : ℝ) (gradEst pe p : Fin n → ℝ) :
    mirrorDescentObj η gradEst pe p =
      η * (∑ i : Fin n, p i * gradEst i) + entropicBregman p pe := by rfl

/-- Exact unnormalized multiplicative update
$\tilde{p}_i = p_{e,i} \exp(-\eta [\nabla \hat{l}^S_t(p_e; p)]_i)$, equal to
$p_{e,i_t} \exp(\eta a_{i_t} / (n^2 p_{i_t} p_{e,i_t}^2))$ at $i = i_t$ and $p_{e,i}$ otherwise. -/
noncomputable def osmdUnnormUpdate {n : ℕ} (η : ℝ) (pe : Fin n → ℝ) (i_t : Fin n)
    (a_it p_it : ℝ) (i : Fin n) : ℝ :=
  if i = i_t then
    pe i_t * Real.exp (η * a_it / ((n : ℝ) ^ 2 * p_it * pe i_t ^ 2))
  else
    pe i

lemma osmdUnnormUpdate_def {n : ℕ} (η : ℝ) (pe : Fin n → ℝ) (i_t : Fin n) (a_it p_it : ℝ) :
    osmdUnnormUpdate η pe i_t a_it p_it =
      fun i ↦
        if i = i_t then
          pe i_t * Real.exp (η * a_it / ((n : ℝ) ^ 2 * p_it * pe i_t ^ 2))
        else
          pe i := by rfl

@[simp, grind =]
lemma osmdUnnormUpdate_apply {n : ℕ} (η : ℝ) (pe : Fin n → ℝ) (i_t : Fin n)
    (a_it p_it : ℝ) (i : Fin n) :
    osmdUnnormUpdate η pe i_t a_it p_it i =
      if i = i_t then
        pe i_t * Real.exp (η * a_it / ((n : ℝ) ^ 2 * p_it * pe i_t ^ 2))
      else
        pe i := by rfl

/-- `osmdUnnormUpdate` coincides coordinatewise with
$p_{e,i} \exp(-\eta [\nabla \hat{l}^S_t(p_e; p)]_i)$. -/
theorem osmdUnnormUpdate_eq_mul_exp_neg_gradEst {n : ℕ} (η : ℝ) (pe : Fin n → ℝ)
    (i_t : Fin n) (a_it p_it : ℝ) (i : Fin n) :
    osmdUnnormUpdate η pe i_t a_it p_it i =
      pe i * Real.exp (-η * samplingLossGradEst i_t a_it p_it (pe i_t) i) := by
  rw [osmdUnnormUpdate_apply, samplingLossGradEst_apply]
  split_ifs with hi
  · subst hi; congr 2; ring
  · simp

/-- If $p_e \in (0, \infty)^n$, every coordinate of `osmdUnnormUpdate` is strictly positive. -/
theorem osmdUnnormUpdate_pos {n : ℕ} (η : ℝ) {pe : Fin n → ℝ} (hpe : ∀ i, 0 < pe i)
    (i_t : Fin n) (a_it p_it : ℝ) (i : Fin n) :
    0 < osmdUnnormUpdate η pe i_t a_it p_it i := by
  rw [osmdUnnormUpdate_eq_mul_exp_neg_gradEst]
  exact mul_pos (hpe i) (Real.exp_pos _)

/-- For $p \in [0, \infty)^n$ and $p_e \in (0, \infty)^n$, `mirrorDescentObj` at
`samplingLossGradEst` differs from `entropicBregman p (osmdUnnormUpdate ...)` by a $p$-independent
constant. -/
theorem mirrorDescentObj_eq_entropicBregman_sub {n : ℕ} (η : ℝ) {pe p : Fin n → ℝ}
    (hpe : ∀ i, 0 < pe i) (hp : ∀ i, 0 ≤ p i) (i_t : Fin n) (a_it p_it : ℝ) :
    mirrorDescentObj η (samplingLossGradEst i_t a_it p_it (pe i_t)) pe p =
      entropicBregman p (osmdUnnormUpdate η pe i_t a_it p_it) -
        ∑ i : Fin n, (osmdUnnormUpdate η pe i_t a_it p_it i - pe i) := by
  rw [mirrorDescentObj_def, entropicBregman_def, entropicBregman_def, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [osmdUnnormUpdate_eq_mul_exp_neg_gradEst]
  set g := samplingLossGradEst i_t a_it p_it (pe i_t) i
  rcases (hp i).eq_or_lt with hi0 | hipos
  · simp [← hi0]
  · have hdiv : p i / (pe i * Real.exp (-η * g)) = (p i / pe i) * (Real.exp (-η * g))⁻¹ := by
      field_simp [(hpe i).ne', Real.exp_ne_zero _]
    rw [hdiv, Real.log_mul (div_pos hipos (hpe i)).ne' (inv_ne_zero (Real.exp_ne_zero _)),
      Real.log_inv, Real.log_exp]
    ring

/-- Sorted threshold left-hand side $v_r = \tilde{p}_{\sigma(r)} (1 - \frac{r}{n} \alpha)$ for
0-indexed rank `r : Fin n`. -/
noncomputable def osmdSortedVal {n : ℕ} (α : ℝ) (tildeP : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (r : Fin n) : ℝ :=
  tildeP (σ r) * (1 - (r.1 : ℝ) / (n : ℝ) * α)

lemma osmdSortedVal_def {n : ℕ} (α : ℝ) (tildeP : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    osmdSortedVal α tildeP σ =
      fun r : Fin n ↦ tildeP (σ r) * (1 - (r.1 : ℝ) / (n : ℝ) * α) := by rfl

@[simp, grind =]
lemma osmdSortedVal_apply {n : ℕ} (α : ℝ) (tildeP : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (r : Fin n) :
    osmdSortedVal α tildeP σ r = tildeP (σ r) * (1 - (r.1 : ℝ) / (n : ℝ) * α) := by rfl

/-- Sorted tail-sum bound $u_r = \frac{\alpha}{n} \sum_{j \ge r} \tilde{p}_{\sigma(j)}$ for
0-indexed rank `r : Fin n`. -/
noncomputable def osmdTailBound {n : ℕ} (α : ℝ) (tildeP : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (r : Fin n) : ℝ :=
  (α / (n : ℝ)) * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ r ≤ j), tildeP (σ j)

lemma osmdTailBound_def {n : ℕ} (α : ℝ) (tildeP : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    osmdTailBound α tildeP σ =
      fun r : Fin n ↦
        (α / (n : ℝ)) * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ r ≤ j), tildeP (σ j) := by rfl

@[simp, grind =]
lemma osmdTailBound_apply {n : ℕ} (α : ℝ) (tildeP : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (r : Fin n) :
    osmdTailBound α tildeP σ r =
      (α / (n : ℝ)) * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ r ≤ j), tildeP (σ j) := by rfl

/-- 0-indexed KKT threshold $r_\star \in \{0, \dots, n-1\}$ (matching $i_\star^t - 1$ for
1-indexed $i_\star^t$): the smallest rank $r$ with $u_r < v_r$, defaulting to $n - 1$ at the
boundary $\alpha = 1$ where $u_{n-1} = v_{n-1}$. -/
noncomputable def osmdThreshold {n : ℕ} (α : ℝ) (tildeP : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) : ℕ :=
  let S := Finset.univ.filter
    (fun r : Fin n ↦ osmdTailBound α tildeP σ r < osmdSortedVal α tildeP σ r)
  if h : S.Nonempty then (S.min' h).1 else n - 1

lemma osmdThreshold_def {n : ℕ} (α : ℝ) (tildeP : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    osmdThreshold α tildeP σ =
      let S := Finset.univ.filter
        (fun r : Fin n ↦ osmdTailBound α tildeP σ r < osmdSortedVal α tildeP σ r)
      if h : S.Nonempty then (S.min' h).1 else n - 1 := by rfl

/-- For $n > 0$, `osmdThreshold α tildeP σ < n`. -/
theorem osmdThreshold_lt {n : ℕ} (hn : 0 < n) (α : ℝ) (tildeP : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) : osmdThreshold α tildeP σ < n := by
  rw [osmdThreshold_def]; dsimp only
  split_ifs with h
  · exact (_ : Fin n).is_lt
  · exact Nat.sub_lt hn Nat.zero_lt_one

private lemma osmdThreshold_bounds {n : ℕ} (hn : 0 < n) {α : ℝ} (hα1 : α ≤ 1)
    {tildeP : Fin n → ℝ} (hpos : ∀ i, 0 < tildeP i) (σ : Equiv.Perm (Fin n)) :
    let rStar : Fin n := ⟨osmdThreshold α tildeP σ, osmdThreshold_lt hn α tildeP σ⟩
    osmdTailBound α tildeP σ rStar ≤ osmdSortedVal α tildeP σ rStar ∧
      ∀ r : Fin n, r < rStar → osmdSortedVal α tildeP σ r ≤ osmdTailBound α tildeP σ r := by
  classical
  dsimp only
  let rStar : Fin n := ⟨osmdThreshold α tildeP σ, osmdThreshold_lt hn α tildeP σ⟩
  refine ⟨?_, fun r hr ↦ ?_⟩
  · have hrStar_def : osmdThreshold α tildeP σ = rStar.1 := rfl
    rw [osmdThreshold_def] at hrStar_def; dsimp only at hrStar_def
    split_ifs at hrStar_def with hne
    · set S := Finset.univ.filter
        (fun k : Fin n ↦ osmdTailBound α tildeP σ k < osmdSortedVal α tildeP σ k)
      have hmin_eq : rStar = S.min' hne := Fin.ext hrStar_def.symm
      change osmdTailBound α tildeP σ rStar ≤ osmdSortedVal α tildeP σ rStar
      rw [hmin_eq]
      exact (Finset.mem_filter.mp (S.min'_mem hne)).2.le
    · let rLast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
      have hrEq : rStar = rLast := Fin.ext hrStar_def.symm
      have hfilter_last : Finset.univ.filter (fun j : Fin n ↦ rLast ≤ j) = {rLast} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.le_def, Fin.ext_iff, rLast]
        omega
      change osmdTailBound α tildeP σ rStar ≤ osmdSortedVal α tildeP σ rStar
      rw [hrEq, osmdTailBound_apply, osmdSortedVal_apply, hfilter_last, Finset.sum_singleton]
      have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hcast : ((rLast.1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simp [rLast, Nat.cast_sub hn]
      rw [hcast]
      have hdiff :
          tildeP (σ rLast) * (1 - ((n : ℝ) - 1) / (n : ℝ) * α) -
            α / (n : ℝ) * tildeP (σ rLast) =
              tildeP (σ rLast) * (1 - α) := by field_simp [hnR]; ring
      have hnonneg : 0 ≤ tildeP (σ rLast) * (1 - α) :=
        mul_nonneg (hpos (σ rLast)).le (sub_nonneg.mpr hα1)
      linarith
  · by_contra hlt
    push Not at hlt
    have hrStar_def : osmdThreshold α tildeP σ = rStar.1 := rfl
    rw [osmdThreshold_def] at hrStar_def; dsimp only at hrStar_def
    split_ifs at hrStar_def with hne
    · have hr_mem : r ∈ Finset.univ.filter
          (fun k : Fin n ↦ osmdTailBound α tildeP σ k < osmdSortedVal α tildeP σ k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ r, hlt⟩
      have hle : rStar.1 ≤ r.1 := hrStar_def ▸ Fin.le_def.mp (Finset.min'_le _ r hr_mem)
      exact absurd (Fin.lt_def.mp hr) (by omega)
    · exact hne ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hlt⟩⟩

/-- Repaired exact KKT solver for entropic projection onto `truncatedSimplex n α`: given a sorting
permutation `σ` (`Monotone (tildeP ∘ σ)`), coordinates whose sorted rank `σ.symm i` is strictly
below `osmdThreshold α tildeP σ` are clamped to $\alpha / n$, and the remaining coordinates are
rescaled proportionally to `tildeP`. -/
noncomputable def cappingSimplexSolver {n : ℕ} (α : ℝ) (tildeP : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℝ :=
  let rStar := osmdThreshold α tildeP σ
  if (σ.symm i).1 < rStar then
    α / (n : ℝ)
  else
    ((1 - (rStar : ℝ) / (n : ℝ) * α) * tildeP i) /
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ rStar ≤ j.1), tildeP (σ j)

lemma cappingSimplexSolver_def {n : ℕ} (α : ℝ) (tildeP : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    cappingSimplexSolver α tildeP σ =
      fun i : Fin n ↦
        let rStar := osmdThreshold α tildeP σ
        if (σ.symm i).1 < rStar then
          α / (n : ℝ)
        else
          ((1 - (rStar : ℝ) / (n : ℝ) * α) * tildeP i) /
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ rStar ≤ j.1), tildeP (σ j) := by rfl

@[simp, grind =]
lemma cappingSimplexSolver_apply {n : ℕ} (α : ℝ) (tildeP : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    cappingSimplexSolver α tildeP σ i =
      let rStar := osmdThreshold α tildeP σ
      if (σ.symm i).1 < rStar then
        α / (n : ℝ)
      else
        ((1 - (rStar : ℝ) / (n : ℝ) * α) * tildeP i) /
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ rStar ≤ j.1), tildeP (σ j) := by rfl

private lemma cappingSimplexSolver_kkt_scale {n : ℕ} (hn : 0 < n) {α : ℝ} (hα1 : α ≤ 1)
    {tildeP : Fin n → ℝ} (hpos : ∀ i, 0 < tildeP i) {σ : Equiv.Perm (Fin n)}
    (hσ : Monotone (tildeP ∘ σ)) :
    let rStar : Fin n := ⟨osmdThreshold α tildeP σ, osmdThreshold_lt hn α tildeP σ⟩
    let Z : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ rStar ≤ j), tildeP (σ j)
    let c : ℝ := (1 - (rStar.1 : ℝ) / (n : ℝ) * α) / Z
    0 < Z ∧ 0 < c ∧
      (∀ r : Fin n, r < rStar → c * tildeP (σ r) ≤ α / (n : ℝ)) ∧
      (∀ r : Fin n, rStar ≤ r → α / (n : ℝ) ≤ c * tildeP (σ r)) := by
  obtain ⟨hfactA, hfactB⟩ := osmdThreshold_bounds hn hα1 hpos σ
  let rStar : Fin n := ⟨osmdThreshold α tildeP σ, osmdThreshold_lt hn α tildeP σ⟩
  set Z : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ rStar ≤ j), tildeP (σ j)
  have hZpos : 0 < Z :=
    (hpos (σ rStar)).trans_le (Finset.single_le_sum (fun j _ ↦ (hpos (σ j)).le)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ rStar, le_rfl⟩))
  have hnum_pos : 0 < 1 - (rStar.1 : ℝ) / (n : ℝ) * α := by
    have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hdiv_lt : (rStar.1 : ℝ) / (n : ℝ) < 1 :=
      (div_lt_one hnR).mpr (Nat.cast_lt.mpr rStar.is_lt)
    have hmul_le : (rStar.1 : ℝ) / (n : ℝ) * α ≤ (rStar.1 : ℝ) / (n : ℝ) := by
      simpa using mul_le_mul_of_nonneg_left hα1 (div_nonneg (Nat.cast_nonneg _) hnR.le)
    linarith
  set c : ℝ := (1 - (rStar.1 : ℝ) / (n : ℝ) * α) / Z
  have hcpos : 0 < c := div_pos hnum_pos hZpos
  refine ⟨hZpos, hcpos, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · have hrStar_pos : 0 < rStar.1 := (Nat.zero_le r.1).trans_lt (Fin.lt_def.mp hr)
    let r₁ : Fin n := ⟨rStar.1 - 1, by omega⟩
    have hr_le_r₁ : r ≤ r₁ := Fin.le_def.mpr (by have := Fin.lt_def.mp hr; dsimp [r₁]; omega)
    have hr₁_lt : r₁ < rStar := Fin.lt_def.mpr (by dsimp [r₁]; omega)
    have hB := hfactB r₁ hr₁_lt
    rw [osmdSortedVal_apply, osmdTailBound_apply] at hB
    have hfilter_eq :
        Finset.univ.filter (fun j : Fin n ↦ r₁ ≤ j) =
          insert r₁ (Finset.univ.filter (fun j : Fin n ↦ rStar ≤ j)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_def, Fin.ext_iff, r₁]
      omega
    have hr₁_not_mem : r₁ ∉ Finset.univ.filter (fun j : Fin n ↦ rStar ≤ j) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, r₁]; omega
    rw [hfilter_eq, Finset.sum_insert hr₁_not_mem] at hB
    have hr₁_cast : (r₁.1 : ℝ) = (rStar.1 : ℝ) - 1 := by simp [r₁, Nat.cast_sub hrStar_pos]
    rw [hr₁_cast] at hB
    have hlin : tildeP (σ r₁) * (1 - (rStar.1 : ℝ) / (n : ℝ) * α) ≤ α / (n : ℝ) * Z := by
      have hid :
          tildeP (σ r₁) * (1 - ((rStar.1 : ℝ) - 1) / (n : ℝ) * α) -
            α / (n : ℝ) * tildeP (σ r₁) =
              tildeP (σ r₁) * (1 - (rStar.1 : ℝ) / (n : ℝ) * α) := by ring
      linarith
    have hc_r₁ : c * tildeP (σ r₁) ≤ α / (n : ℝ) := by
      dsimp only [c]; rw [div_mul_eq_mul_div, div_le_iff₀ hZpos]; linarith
    exact (mul_le_mul_of_nonneg_left (hσ hr_le_r₁) hcpos.le).trans hc_r₁
  · rw [osmdTailBound_apply, osmdSortedVal_apply] at hfactA
    have hc_rStar : α / (n : ℝ) ≤ c * tildeP (σ rStar) := by
      dsimp only [c]; rw [div_mul_eq_mul_div, le_div_iff₀ hZpos]; linarith
    exact hc_rStar.trans (mul_le_mul_of_nonneg_left (hσ hr) hcpos.le)

/-- For $n > 0$, $0 < \alpha \le 1$, $\tilde{p} \in (0, \infty)^n$, and any sorting permutation
$\sigma$ (`Monotone (tildeP ∘ σ)`), `cappingSimplexSolver α tildeP σ` belongs to
`truncatedSimplex n α`. -/
theorem cappingSimplexSolver_mem_truncatedSimplex {n : ℕ} (hn : 0 < n) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) {tildeP : Fin n → ℝ} (hpos : ∀ i, 0 < tildeP i)
    {σ : Equiv.Perm (Fin n)} (hσ : Monotone (tildeP ∘ σ)) :
    cappingSimplexSolver α tildeP σ ∈ truncatedSimplex n α := by
  obtain ⟨hZpos, _, _, hge⟩ := cappingSimplexSolver_kkt_scale hn hα1 hpos hσ
  let rStar : Fin n := ⟨osmdThreshold α tildeP σ, osmdThreshold_lt hn α tildeP σ⟩
  set Z : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ rStar ≤ j), tildeP (σ j)
  set c : ℝ := (1 - (rStar.1 : ℝ) / (n : ℝ) * α) / Z
  have heval_perm : ∀ r : Fin n,
      cappingSimplexSolver α tildeP σ (σ r) =
        if r < rStar then α / (n : ℝ) else c * tildeP (σ r) := fun r ↦ by
    rw [cappingSimplexSolver_apply, Equiv.symm_apply_apply]
    change (if r < rStar then α / (n : ℝ)
      else ((1 - (rStar.1 : ℝ) / (n : ℝ) * α) * tildeP (σ r)) / Z) = _
    split_ifs
    · rfl
    · dsimp only [c]; ring
  have hfloor : ∀ i : Fin n, α / (n : ℝ) ≤ cappingSimplexSolver α tildeP σ i := fun i ↦ by
    rw [← σ.apply_symm_apply i, heval_perm (σ.symm i)]
    split_ifs with hr
    · exact le_rfl
    · exact hge _ (not_lt.mp hr)
  refine ⟨⟨fun i ↦ (div_pos hα0 (Nat.cast_pos.mpr hn)).le.trans (hfloor i), ?_⟩, hfloor⟩
  rw [← Equiv.sum_comp σ]
  simp only [heval_perm, Finset.sum_ite]
  have hIio : Finset.univ.filter (fun r : Fin n ↦ r < rStar) = Finset.Iio rStar := by ext r; simp
  have hIci : Finset.univ.filter (fun r : Fin n ↦ ¬ r < rStar) =
      Finset.univ.filter (fun r : Fin n ↦ rStar ≤ r) := by ext r; simp [not_lt]
  rw [hIio, hIci, Finset.sum_const, Fin.card_Iio, nsmul_eq_mul, ← Finset.mul_sum]
  change (rStar.1 : ℝ) * (α / (n : ℝ)) + c * Z = 1
  rw [div_mul_cancel₀ _ hZpos.ne']; ring

/-- Generalized Pythagorean inequality for the entropic projection `cappingSimplexSolver` onto
`truncatedSimplex n α`: for every $p \in \mathcal{A}$,
$D_{\Phi_e}(p \Vert p^\star) + D_{\Phi_e}(p^\star \Vert \tilde{p}) \le
D_{\Phi_e}(p \Vert \tilde{p})$. -/
theorem entropicBregman_add_cappingSimplexSolver_le {n : ℕ} (hn : 0 < n) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) {tildeP : Fin n → ℝ} (hpos : ∀ i, 0 < tildeP i)
    {σ : Equiv.Perm (Fin n)} (hσ : Monotone (tildeP ∘ σ)) {p : Fin n → ℝ}
    (hp : p ∈ truncatedSimplex n α) :
    let pStar := cappingSimplexSolver α tildeP σ
    entropicBregman p pStar + entropicBregman pStar tildeP ≤ entropicBregman p tildeP := by
  let pStar := cappingSimplexSolver α tildeP σ
  have hpStar_mem := cappingSimplexSolver_mem_truncatedSimplex hn hα0 hα1 hpos hσ
  have hpStar_pos := pos_of_mem_truncatedSimplex hα0 hpStar_mem
  have h3pt := entropicBregman_sub_entropicBregman hp.1.nonneg hpStar_pos hpos
  obtain ⟨_, hcpos, hle_clamped, _⟩ := cappingSimplexSolver_kkt_scale hn hα1 hpos hσ
  let rStar : Fin n := ⟨osmdThreshold α tildeP σ, osmdThreshold_lt hn α tildeP σ⟩
  set Z : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ rStar ≤ j), tildeP (σ j)
  set c : ℝ := (1 - (rStar.1 : ℝ) / (n : ℝ) * α) / Z
  have hterm_ge : ∀ i : Fin n,
      (p i - pStar i) * Real.log c ≤ (p i - pStar i) * Real.log (pStar i / tildeP i) := fun i ↦ by
    let r := σ.symm i
    have hi : i = σ r := (σ.apply_symm_apply i).symm
    have hpStar_i : pStar i = if r < rStar then α / (n : ℝ) else c * tildeP i := by
      dsimp only [pStar]; rw [cappingSimplexSolver_apply]
      change (if r < rStar then α / (n : ℝ)
        else ((1 - (rStar.1 : ℝ) / (n : ℝ) * α) * tildeP i) / Z) = _
      split_ifs
      · rfl
      · dsimp only [c]; ring
    by_cases hr : r < rStar
    · have hpStar_eq : pStar i = α / (n : ℝ) := by simp [hpStar_i, hr]
      have hdiff_nonneg : 0 ≤ p i - pStar i := hpStar_eq ▸ sub_nonneg.mpr (hp.2 i)
      have hc_le : c ≤ pStar i / tildeP i := by
        rw [le_div_iff₀ (hpos i), hpStar_eq, hi]; exact hle_clamped r hr
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hcpos hc_le) hdiff_nonneg
    · have hpStar_eq : pStar i = c * tildeP i := by simp [hpStar_i, hr]
      rw [hpStar_eq, mul_div_cancel_right₀ c (hpos i).ne']
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, (p i - pStar i) * Real.log (pStar i / tildeP i) := by
    calc
      (0 : ℝ) = ∑ i : Fin n, (p i - pStar i) * Real.log c := by
        rw [← Finset.sum_mul, Finset.sum_sub_distrib,
          hp.1.sum_eq_one, hpStar_mem.1.sum_eq_one, sub_self, zero_mul]
      _ ≤ ∑ i : Fin n, (p i - pStar i) * Real.log (pStar i / tildeP i) :=
        Finset.sum_le_sum fun i _ ↦ hterm_ge i
  dsimp only; linarith

/-- Global KKT optimality of `cappingSimplexSolver`: for $n > 0$, $0 < \alpha \le 1$,
$\tilde{p} \in (0, \infty)^n$, and any sorting permutation $\sigma$ (`Monotone (tildeP ∘ σ)`),
`cappingSimplexSolver α tildeP σ` minimizes `p ↦ entropicBregman p tildeP` over
`truncatedSimplex n α`. -/
theorem isMinOn_cappingSimplexSolver_entropicBregman {n : ℕ} (hn : 0 < n) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) {tildeP : Fin n → ℝ} (hpos : ∀ i, 0 < tildeP i)
    {σ : Equiv.Perm (Fin n)} (hσ : Monotone (tildeP ∘ σ)) :
    IsMinOn (fun p ↦ entropicBregman p tildeP) (truncatedSimplex n α)
      (cappingSimplexSolver α tildeP σ) := by
  rw [isMinOn_iff]
  intro p hp
  have hpStar_pos := pos_of_mem_truncatedSimplex hα0
    (cappingSimplexSolver_mem_truncatedSimplex hn hα0 hα1 hpos hσ)
  have hpyth := entropicBregman_add_cappingSimplexSolver_le hn hα0 hα1 hpos hσ hp
  have hnonneg := entropicBregman_nonneg hp.1.nonneg hpStar_pos
  dsimp only at hpyth; linarith

/-- Strict uniqueness of the entropic projection onto `truncatedSimplex n α`: any global minimizer
of `p ↦ entropicBregman p tildeP` on `truncatedSimplex n α` equals
`cappingSimplexSolver α tildeP σ`. -/
theorem eq_cappingSimplexSolver_of_isMinOn_entropicBregman {n : ℕ} (hn : 0 < n) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) {tildeP : Fin n → ℝ} (hpos : ∀ i, 0 < tildeP i)
    {σ : Equiv.Perm (Fin n)} (hσ : Monotone (tildeP ∘ σ)) {q : Fin n → ℝ}
    (hq_mem : q ∈ truncatedSimplex n α)
    (hq_min : IsMinOn (fun p ↦ entropicBregman p tildeP) (truncatedSimplex n α) q) :
    q = cappingSimplexSolver α tildeP σ := by
  let pStar := cappingSimplexSolver α tildeP σ
  have hpStar_mem := cappingSimplexSolver_mem_truncatedSimplex hn hα0 hα1 hpos hσ
  have hpStar_pos := pos_of_mem_truncatedSimplex hα0 hpStar_mem
  have hpyth := entropicBregman_add_cappingSimplexSolver_le hn hα0 hα1 hpos hσ hq_mem
  have hle : entropicBregman q tildeP ≤ entropicBregman pStar tildeP :=
    isMinOn_iff.mp hq_min pStar hpStar_mem
  have hnonneg := entropicBregman_nonneg hq_mem.1.nonneg hpStar_pos
  have hzero : entropicBregman q pStar = 0 := by dsimp only at hpyth; linarith
  exact (entropicBregman_eq_zero_iff hq_mem.1.nonneg hpStar_pos).mp hzero

/-- Tie-breaking invariance: `cappingSimplexSolver` produces the exact same distribution for any
two sorting permutations of `tildeP`. -/
theorem cappingSimplexSolver_congr_perm {n : ℕ} (hn : 0 < n) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) {tildeP : Fin n → ℝ} (hpos : ∀ i, 0 < tildeP i)
    {σ₁ σ₂ : Equiv.Perm (Fin n)} (hσ₁ : Monotone (tildeP ∘ σ₁))
    (hσ₂ : Monotone (tildeP ∘ σ₂)) :
    cappingSimplexSolver α tildeP σ₁ = cappingSimplexSolver α tildeP σ₂ :=
  eq_cappingSimplexSolver_of_isMinOn_entropicBregman hn hα0 hα1 hpos hσ₂
    (cappingSimplexSolver_mem_truncatedSimplex hn hα0 hα1 hpos hσ₁)
    (isMinOn_cappingSimplexSolver_entropicBregman hn hα0 hα1 hpos hσ₁)

/-- Exact KKT optimality for the online mirror-descent subproblem: applying `cappingSimplexSolver`
to `osmdUnnormUpdate η pe i_t a_it p_it` minimizes `mirrorDescentObj` over
`truncatedSimplex n α`. -/
theorem isMinOn_cappingSimplexSolver_mirrorDescentObj {n : ℕ} (hn : 0 < n) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (η : ℝ) {pe : Fin n → ℝ} (hpe : ∀ i, 0 < pe i)
    (i_t : Fin n) (a_it p_it : ℝ) {σ : Equiv.Perm (Fin n)}
    (hσ : Monotone (osmdUnnormUpdate η pe i_t a_it p_it ∘ σ)) :
    IsMinOn (mirrorDescentObj η (samplingLossGradEst i_t a_it p_it (pe i_t)) pe)
      (truncatedSimplex n α)
      (cappingSimplexSolver α (osmdUnnormUpdate η pe i_t a_it p_it) σ) := by
  rw [isMinOn_iff]
  intro p hp
  have htilde_pos := osmdUnnormUpdate_pos η hpe i_t a_it p_it
  have hpStar_mem := cappingSimplexSolver_mem_truncatedSimplex hn hα0 hα1 htilde_pos hσ
  have hbreg := isMinOn_iff.mp
    (isMinOn_cappingSimplexSolver_entropicBregman hn hα0 hα1 htilde_pos hσ) p hp
  have h1 := mirrorDescentObj_eq_entropicBregman_sub η hpe hp.1.nonneg i_t a_it p_it
  have h2 := mirrorDescentObj_eq_entropicBregman_sub η hpe hpStar_mem.1.nonneg i_t a_it p_it
  linarith

/-- Strict uniqueness of the mirror-descent update on `truncatedSimplex n α`: any global minimizer
of `mirrorDescentObj` on `truncatedSimplex n α` equals
`cappingSimplexSolver α (osmdUnnormUpdate η pe i_t a_it p_it) σ`. -/
theorem eq_cappingSimplexSolver_of_isMinOn_mirrorDescentObj {n : ℕ} (hn : 0 < n) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (η : ℝ) {pe : Fin n → ℝ} (hpe : ∀ i, 0 < pe i)
    (i_t : Fin n) (a_it p_it : ℝ) {σ : Equiv.Perm (Fin n)}
    (hσ : Monotone (osmdUnnormUpdate η pe i_t a_it p_it ∘ σ)) {q : Fin n → ℝ}
    (hq_mem : q ∈ truncatedSimplex n α)
    (hq_min : IsMinOn (mirrorDescentObj η (samplingLossGradEst i_t a_it p_it (pe i_t)) pe)
      (truncatedSimplex n α) q) :
    q = cappingSimplexSolver α (osmdUnnormUpdate η pe i_t a_it p_it) σ := by
  have htilde_pos := osmdUnnormUpdate_pos η hpe i_t a_it p_it
  refine eq_cappingSimplexSolver_of_isMinOn_entropicBregman hn hα0 hα1 htilde_pos hσ hq_mem ?_
  rw [isMinOn_iff]
  intro p hp
  have hmin := isMinOn_iff.mp hq_min p hp
  have h1 := mirrorDescentObj_eq_entropicBregman_sub η hpe hp.1.nonneg i_t a_it p_it
  have h2 := mirrorDescentObj_eq_entropicBregman_sub η hpe hq_mem.1.nonneg i_t a_it p_it
  linarith

/-- Mixture sampling distribution $p^t = \sum_{e=1}^E \theta^t_e p^t_e$ formed by `AdaOSMD`. -/
noncomputable def adaOsmdMixture {n numE : ℕ} (θ : Fin numE → ℝ)
    (experts : Fin numE → Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ e : Fin numE, θ e * experts e i

lemma adaOsmdMixture_def {n numE : ℕ} (θ : Fin numE → ℝ) (experts : Fin numE → Fin n → ℝ) :
    adaOsmdMixture θ experts = fun i : Fin n ↦ ∑ e : Fin numE, θ e * experts e i := by rfl

@[simp, grind =]
lemma adaOsmdMixture_apply {n numE : ℕ} (θ : Fin numE → ℝ) (experts : Fin numE → Fin n → ℝ)
    (i : Fin n) : adaOsmdMixture θ experts i = ∑ e : Fin numE, θ e * experts e i := by rfl

/-- Whenever `θ` is a probability distribution and every expert lies in `truncatedSimplex n α`,
the mixture distribution `adaOsmdMixture θ experts` lies in `truncatedSimplex n α`. -/
theorem adaOsmdMixture_mem_truncatedSimplex {n numE : ℕ} {α : ℝ} {θ : Fin numE → ℝ}
    {experts : Fin numE → Fin n → ℝ} (hθ : ProbabilityTheory.IsProbDist θ)
    (hexp : ∀ e, experts e ∈ truncatedSimplex n α) :
    adaOsmdMixture θ experts ∈ truncatedSimplex n α :=
  convexComb_mem_truncatedSimplex hθ hexp

/-- Initial `AdaOSMD` ensemble $(\theta^1, \{p^1_e\}_{e=1}^E)$, combining `adaOsmdInitWeight numE`
with uniform initial expert distributions `uniformDist n`. -/
noncomputable def adaOsmdInit (n numE : ℕ) : (Fin numE → ℝ) × (Fin numE → Fin n → ℝ) :=
  (adaOsmdInitWeight numE, fun _ ↦ uniformDist n)

lemma adaOsmdInit_def (n numE : ℕ) :
    adaOsmdInit n numE = (adaOsmdInitWeight numE, fun _ ↦ uniformDist n) := by rfl

@[simp, grind =]
lemma adaOsmdInit_fst (n numE : ℕ) : (adaOsmdInit n numE).1 = adaOsmdInitWeight numE := by rfl

@[simp, grind =]
lemma adaOsmdInit_snd (n numE : ℕ) (e : Fin numE) :
    (adaOsmdInit n numE).2 e = uniformDist n := by rfl

/-- Single iteration of `AdaOSMD`: given the current ensemble `(θ, experts)` and feedback
`(i_t, a_it)` sampled from `p = adaOsmdMixture θ experts`, updates every expert via exact entropic
mirror descent (`cappingSimplexSolver` with `Tuple.sort`) and updates the meta-weights via
`adaOsmdWeightUpdate`. -/
noncomputable def adaOsmdStep {n numE : ℕ} (α γ : ℝ) (η : Fin numE → ℝ)
    (ensemble : (Fin numE → ℝ) × (Fin numE → Fin n → ℝ)) (i_t : Fin n) (a_it : ℝ) :
    (Fin numE → ℝ) × (Fin numE → Fin n → ℝ) :=
  let θ := ensemble.1
  let experts := ensemble.2
  let p_it := adaOsmdMixture θ experts i_t
  let lossEst : Fin numE → ℝ := fun e ↦ samplingLossEst n a_it p_it (experts e i_t)
  let nextExperts : Fin numE → Fin n → ℝ := fun e ↦
    let tildeP := osmdUnnormUpdate (η e) (experts e) i_t a_it p_it
    cappingSimplexSolver α tildeP (Tuple.sort tildeP)
  (adaOsmdWeightUpdate γ θ lossEst, nextExperts)

lemma adaOsmdStep_def {n numE : ℕ} (α γ : ℝ) (η : Fin numE → ℝ)
    (ensemble : (Fin numE → ℝ) × (Fin numE → Fin n → ℝ)) (i_t : Fin n) (a_it : ℝ) :
    adaOsmdStep α γ η ensemble i_t a_it =
      let θ := ensemble.1
      let experts := ensemble.2
      let p_it := adaOsmdMixture θ experts i_t
      let lossEst : Fin numE → ℝ := fun e ↦ samplingLossEst n a_it p_it (experts e i_t)
      let nextExperts : Fin numE → Fin n → ℝ := fun e ↦
        let tildeP := osmdUnnormUpdate (η e) (experts e) i_t a_it p_it
        cappingSimplexSolver α tildeP (Tuple.sort tildeP)
      (adaOsmdWeightUpdate γ θ lossEst, nextExperts) := by rfl

/-- `adaOsmdStep` preserves `ProbabilityTheory.IsProbDist` on the meta-distribution $\theta$. -/
theorem isProbDist_adaOsmdStep_fst {n numE : ℕ} (α γ : ℝ) (η : Fin numE → ℝ)
    {ensemble : (Fin numE → ℝ) × (Fin numE → Fin n → ℝ)}
    (hθ : ProbabilityTheory.IsProbDist ensemble.1) (i_t : Fin n) (a_it : ℝ) :
    ProbabilityTheory.IsProbDist (adaOsmdStep α γ η ensemble i_t a_it).1 := by
  rw [adaOsmdStep_def]; exact isProbDist_adaOsmdWeightUpdate γ _ hθ

/-- For $0 < \alpha \le 1$, `adaOsmdStep` preserves `truncatedSimplex n α` membership for every
expert $e$. -/
theorem adaOsmdStep_snd_mem_truncatedSimplex {n numE : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (γ : ℝ) (η : Fin numE → ℝ) {ensemble : (Fin numE → ℝ) × (Fin numE → Fin n → ℝ)}
    (hexp : ∀ e, ensemble.2 e ∈ truncatedSimplex n α) (i_t : Fin n) (a_it : ℝ) (e : Fin numE) :
    (adaOsmdStep α γ η ensemble i_t a_it).2 e ∈ truncatedSimplex n α := by
  rw [adaOsmdStep_def]
  have hpe_pos := pos_of_mem_truncatedSimplex hα0 (hexp e)
  exact cappingSimplexSolver_mem_truncatedSimplex i_t.pos hα0 hα1
    (osmdUnnormUpdate_pos (η e) hpe_pos i_t a_it _) (Tuple.monotone_sort _)

/-- Every updated expert produced by `adaOsmdStep` globally minimizes `mirrorDescentObj` over
`truncatedSimplex n α`. -/
theorem isMinOn_adaOsmdStep_snd_mirrorDescentObj {n numE : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (γ : ℝ) (η : Fin numE → ℝ)
    {ensemble : (Fin numE → ℝ) × (Fin numE → Fin n → ℝ)}
    (hexp : ∀ e, ensemble.2 e ∈ truncatedSimplex n α) (i_t : Fin n) (a_it : ℝ) (e : Fin numE) :
    let p_it := adaOsmdMixture ensemble.1 ensemble.2 i_t
    IsMinOn
      (mirrorDescentObj (η e) (samplingLossGradEst i_t a_it p_it (ensemble.2 e i_t))
        (ensemble.2 e))
      (truncatedSimplex n α)
      ((adaOsmdStep α γ η ensemble i_t a_it).2 e) := by
  dsimp only; rw [adaOsmdStep_def]
  exact isMinOn_cappingSimplexSolver_mirrorDescentObj i_t.pos hα0 hα1 (η e)
    (pos_of_mem_truncatedSimplex hα0 (hexp e)) i_t a_it _ (Tuple.monotone_sort _)

/-- Multi-step `AdaOSMD` trajectory driven by a sequence of sampled index-feedback pairs
`samples : ℕ → Fin n × ℝ`, starting from `adaOsmdInit n numE`. -/
noncomputable def adaOsmdTrajectory {n numE : ℕ} (α γ : ℝ) (η : Fin numE → ℝ)
    (samples : ℕ → Fin n × ℝ) : ℕ → (Fin numE → ℝ) × (Fin numE → Fin n → ℝ)
  | 0 => adaOsmdInit n numE
  | t + 1 =>
    let cur := adaOsmdTrajectory α γ η samples t
    adaOsmdStep α γ η cur (samples t).1 (samples t).2

@[simp, grind =]
lemma adaOsmdTrajectory_zero {n numE : ℕ} (α γ : ℝ) (η : Fin numE → ℝ)
    (samples : ℕ → Fin n × ℝ) :
    adaOsmdTrajectory α γ η samples 0 = adaOsmdInit n numE := by rfl

@[simp, grind =]
lemma adaOsmdTrajectory_succ {n numE : ℕ} (α γ : ℝ) (η : Fin numE → ℝ)
    (samples : ℕ → Fin n × ℝ) (t : ℕ) :
    adaOsmdTrajectory α γ η samples (t + 1) =
      adaOsmdStep α γ η (adaOsmdTrajectory α γ η samples t) (samples t).1 (samples t).2 := by rfl

/-- Along any feedback stream `samples`, `adaOsmdTrajectory` maintains both `IsProbDist` on the
meta-weights and `truncatedSimplex n α` membership for every expert at all times `t : ℕ`. -/
theorem adaOsmdTrajectory_invariant {n numE : ℕ} (hn : 0 < n) (hE : 0 < numE) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (γ : ℝ) (η : Fin numE → ℝ) (samples : ℕ → Fin n × ℝ)
    (t : ℕ) :
    ProbabilityTheory.IsProbDist (adaOsmdTrajectory α γ η samples t).1 ∧
      ∀ e : Fin numE, (adaOsmdTrajectory α γ η samples t).2 e ∈ truncatedSimplex n α := by
  induction t with
  | zero =>
    simp only [adaOsmdTrajectory_zero, adaOsmdInit_fst, adaOsmdInit_snd]
    exact ⟨isProbDist_adaOsmdInitWeight hE, fun _ ↦ uniformDist_mem_truncatedSimplex hn hα1⟩
  | succ t ih =>
    simp only [adaOsmdTrajectory_succ]
    exact ⟨isProbDist_adaOsmdStep_fst α γ η ih.1 (samples t).1 (samples t).2,
      adaOsmdStep_snd_mem_truncatedSimplex hα0 hα1 γ η ih.2 (samples t).1 (samples t).2⟩

/-- At every iteration `t : ℕ` of `adaOsmdTrajectory`, the resulting mixture distribution
`adaOsmdMixture` belongs to `truncatedSimplex n α`. -/
theorem adaOsmdMixture_adaOsmdTrajectory_mem_truncatedSimplex {n numE : ℕ} (hn : 0 < n)
    (hE : 0 < numE) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (γ : ℝ) (η : Fin numE → ℝ)
    (samples : ℕ → Fin n × ℝ) (t : ℕ) :
    let cur := adaOsmdTrajectory α γ η samples t
    adaOsmdMixture cur.1 cur.2 ∈ truncatedSimplex n α := by
  obtain ⟨hθ, hexp⟩ := adaOsmdTrajectory_invariant hn hE hα0 hα1 γ η samples t
  exact adaOsmdMixture_mem_truncatedSimplex hθ hexp

/-! ### 4. Discrepancy analysis and counterexample witnesses for the solver pseudocode -/

/-- The literal capping formula from the solver pseudocode, testing `(π i).1 < rStar` (forward
image of `π`) instead of `(π.symm i).1 < rStar` (sorted rank). -/
noncomputable def alg4LiteralCapping {n : ℕ} (α : ℝ) (tildeP : Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) (i : Fin n) : ℝ :=
  let rStar := osmdThreshold α tildeP π
  if (π i).1 < rStar then
    α / (n : ℝ)
  else
    ((1 - (rStar : ℝ) / (n : ℝ) * α) * tildeP i) /
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ rStar ≤ j.1), tildeP (π j)

lemma alg4LiteralCapping_def {n : ℕ} (α : ℝ) (tildeP : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    alg4LiteralCapping α tildeP π =
      fun i : Fin n ↦
        let rStar := osmdThreshold α tildeP π
        if (π i).1 < rStar then
          α / (n : ℝ)
        else
          ((1 - (rStar : ℝ) / (n : ℝ) * α) * tildeP i) /
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ rStar ≤ j.1), tildeP (π j) := by rfl

/-- On `Fin 2`, every permutation is an involution (`π i = π.symm i`), so `alg4LiteralCapping`
coincides with `cappingSimplexSolver`; thus $n = 3$ is the minimal dimension in which the
forward-vs-inverse permutation discrepancy manifests. -/
theorem alg4LiteralCapping_eq_cappingSimplexSolver_fin_two (α : ℝ) (tildeP : Fin 2 → ℝ)
    (π : Equiv.Perm (Fin 2)) :
    alg4LiteralCapping α tildeP π = cappingSimplexSolver α tildeP π := by
  funext i
  have hinv : π i = π.symm i := by
    rw [Equiv.eq_symm_apply]
    by_cases h : π i = i
    · rw [h, h]
    · have h2 : π (π i) ≠ π i := fun heq ↦ h (π.injective heq)
      generalize π (π i) = x at h2
      generalize π i = y at h h2
      fin_cases i <;> fin_cases x <;> fin_cases y <;> simp_all
  rw [alg4LiteralCapping_def]; dsimp only
  rw [cappingSimplexSolver_apply, hinv]

/-- Concrete minimal-dimension counterexample (`Fin 3`, $\alpha = 1/2$): there exist a strictly
positive vector `tildeP : Fin 3 → ℝ` and its unique sorting permutation `π : Equiv.Perm (Fin 3)`
(`Monotone (tildeP ∘ π)`) such that `alg4LiteralCapping (1/2) tildeP π` violates the
$\alpha / n = 1/6$ floor (hence exits `truncatedSimplex 3 (1/2)`), whereas
`cappingSimplexSolver (1/2) tildeP π` belongs to `truncatedSimplex 3 (1/2)` and minimizes
`entropicBregman · tildeP`. -/
theorem exists_alg4_pi_typo_not_mem_truncatedSimplex :
    ∃ (tildeP : Fin 3 → ℝ) (π : Equiv.Perm (Fin 3)),
      (∀ i, 0 < tildeP i) ∧
      Monotone (tildeP ∘ π) ∧
      alg4LiteralCapping (1 / 2) tildeP π ∉ truncatedSimplex 3 (1 / 2) ∧
      cappingSimplexSolver (1 / 2) tildeP π ∈ truncatedSimplex 3 (1 / 2) ∧
      IsMinOn (fun p ↦ entropicBregman p tildeP) (truncatedSimplex 3 (1 / 2))
        (cappingSimplexSolver (1 / 2) tildeP π) := by
  classical
  let tildeP : Fin 3 → ℝ := ![11, 1, 10]
  let π : Equiv.Perm (Fin 3) := Equiv.addRight (1 : Fin 3)
  have hpos : ∀ i, 0 < tildeP i := fun i ↦ by fin_cases i <;> simp [tildeP]
  have hmono : Monotone (tildeP ∘ π) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [tildeP, π] at hij ⊢; norm_num
  refine ⟨tildeP, π, hpos, hmono, ?_,
    cappingSimplexSolver_mem_truncatedSimplex (by norm_num) (by norm_num) (by norm_num) hpos hmono,
    isMinOn_cappingSimplexSolver_entropicBregman (by norm_num) (by norm_num) (by norm_num) hpos
      hmono⟩
  have hnot0 : ¬ osmdTailBound (1 / 2) tildeP π 0 < osmdSortedVal (1 / 2) tildeP π 0 := by
    have hf0 : Finset.univ.filter (fun j : Fin 3 ↦ (0 : Fin 3) ≤ j) = {0, 1, 2} := by
      ext j; fin_cases j <;> simp
    rw [osmdTailBound_apply, osmdSortedVal_apply, hf0]; simp [tildeP, π]; norm_num
  have hlt1 : osmdTailBound (1 / 2) tildeP π 1 < osmdSortedVal (1 / 2) tildeP π 1 := by
    have hf1 : Finset.univ.filter (fun j : Fin 3 ↦ (1 : Fin 3) ≤ j) = {1, 2} := by
      ext j; fin_cases j <;> simp
    rw [osmdTailBound_apply, osmdSortedVal_apply, hf1]; simp [tildeP, π]; norm_num
  have hthresh : osmdThreshold (1 / 2) tildeP π = 1 := by
    rw [osmdThreshold_def]; dsimp only
    split_ifs with hne
    · have h1_mem : (1 : Fin 3) ∈ Finset.univ.filter
          (fun r : Fin 3 ↦ osmdTailBound (1 / 2) tildeP π r < osmdSortedVal (1 / 2) tildeP π r) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ 1, hlt1⟩
      have hmin_eq : Finset.min' _ hne = (1 : Fin 3) := by
        apply le_antisymm (Finset.min'_le _ 1 h1_mem)
        have hm := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
        generalize Finset.min' _ hne = m at hm ⊢
        fin_cases m
        · exact absurd hm hnot0
        · exact le_rfl
        · decide
      exact congrArg Fin.val hmin_eq
    · exact absurd ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, hlt1⟩⟩ hne
  intro hmem
  have hfloor1 := hmem.2 1
  have hfilter1 : Finset.univ.filter (fun j : Fin 3 ↦ 1 ≤ j.1) = {1, 2} := by
    ext j; fin_cases j <;> simp
  have heval1 : alg4LiteralCapping (1 / 2) tildeP π 1 = 5 / 126 := by
    rw [alg4LiteralCapping_def]; dsimp only
    rw [hthresh, hfilter1]
    have hπ1 : (π 1).1 = 2 := rfl
    rw [hπ1]; simp [tildeP, π]; norm_num
  rw [heval1] at hfloor1
  norm_num at hfloor1

/-- Unnormalized multiplicative update
$\tilde{p}_{i_t} = p_{i_t} \exp(\zeta a_{i_t} / p_{i_t}^3)$ omitting the $1/n^2$ factor and using
$p_{i_t}^3$ in the denominator. -/
noncomputable def alg4LiteralUnnormUpdate {n : ℕ} (ζ : ℝ) (p : Fin n → ℝ) (i_t : Fin n)
    (a_it : ℝ) (i : Fin n) : ℝ :=
  if i = i_t then p i_t * Real.exp (ζ * a_it / p i_t ^ 3) else p i

lemma alg4LiteralUnnormUpdate_def {n : ℕ} (ζ : ℝ) (p : Fin n → ℝ) (i_t : Fin n) (a_it : ℝ) :
    alg4LiteralUnnormUpdate ζ p i_t a_it =
      fun i ↦ if i = i_t then p i_t * Real.exp (ζ * a_it / p i_t ^ 3) else p i := by rfl

private lemma normalized_two_mem_and_eq_solver {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {w : Fin 2 → ℝ} (hw : ∀ i, 0 < w i)
    (hfloor : ∀ i, α / 2 ≤ w i / (w 0 + w 1)) :
    (fun i ↦ w i / (w 0 + w 1)) = cappingSimplexSolver α w (Tuple.sort w) := by
  let q : Fin 2 → ℝ := fun i ↦ w i / (w 0 + w 1)
  have hS : 0 < w 0 + w 1 := add_pos (hw 0) (hw 1)
  have hq_mem : q ∈ truncatedSimplex 2 α := by
    refine ⟨⟨fun i ↦ div_nonneg (hw i).le hS.le, ?_⟩, fun i ↦ by simpa using hfloor i⟩
    simp only [Fin.sum_univ_two, q]; field_simp [hS.ne']
  refine eq_cappingSimplexSolver_of_isMinOn_entropicBregman (by norm_num) hα0 hα1 hw
    (Tuple.monotone_sort w) hq_mem ?_
  rw [isMinOn_iff]
  intro p hp
  have hq_pos := pos_of_mem_truncatedSimplex hα0 hq_mem
  have h3pt := entropicBregman_sub_entropicBregman hp.1.nonneg hq_pos hw
  have hlog_const : ∀ i, Real.log (q i / w i) = Real.log (w 0 + w 1)⁻¹ := fun i ↦ by
    congr 1; simp only [q]; field_simp [(hw i).ne', hS.ne']
  have hlin_zero : ∑ i : Fin 2, (p i - q i) * Real.log (q i / w i) = 0 := by
    simp only [hlog_const, ← Finset.sum_mul, Finset.sum_sub_distrib,
      hp.1.sum_eq_one, hq_mem.1.sum_eq_one, sub_self, zero_mul]
  have hnonneg := entropicBregman_nonneg hp.1.nonneg hq_pos
  linarith

/-- Concrete `Fin 2` counterexample for the unnormalized exponent factor: with $n = 2$,
$\alpha = 1/2$, $p = p_e = (1/2, 1/2)$, $i_t = 0$, $a_0 = 1$, and $\eta = 1/12$, the projection
of `alg4LiteralUnnormUpdate η p 0 1` fails to minimize `mirrorDescentObj` on
`truncatedSimplex 2 (1/2)`, whereas `osmdUnnormUpdate` achieves the exact global minimum. -/
theorem exists_alg4_exp_typo_not_isMinOn_mirrorDescentObj :
    ∃ (α η a_it : ℝ) (pe : Fin 2 → ℝ) (i_t : Fin 2),
      0 < α ∧ α ≤ 1 ∧ 0 < η ∧ pe ∈ truncatedSimplex 2 α ∧
      let tildeLit := alg4LiteralUnnormUpdate η pe i_t a_it
      let tildeExact := osmdUnnormUpdate η pe i_t a_it (pe i_t)
      ¬ IsMinOn (mirrorDescentObj η (samplingLossGradEst i_t a_it (pe i_t) (pe i_t)) pe)
          (truncatedSimplex 2 α) (cappingSimplexSolver α tildeLit (Tuple.sort tildeLit)) ∧
      IsMinOn (mirrorDescentObj η (samplingLossGradEst i_t a_it (pe i_t) (pe i_t)) pe)
          (truncatedSimplex 2 α) (cappingSimplexSolver α tildeExact (Tuple.sort tildeExact)) := by
  let α : ℝ := 1 / 2
  let η : ℝ := 1 / 12
  let a_it : ℝ := 1
  let pe : Fin 2 → ℝ := uniformDist 2
  let i_t : Fin 2 := 0
  have hpe_mem : pe ∈ truncatedSimplex 2 α :=
    uniformDist_mem_truncatedSimplex (by norm_num) (by norm_num)
  have hpe_pos : ∀ i, 0 < pe i := pos_of_mem_truncatedSimplex (by norm_num) hpe_mem
  refine ⟨α, η, a_it, pe, i_t, by norm_num, by norm_num, by norm_num, hpe_mem, ?_,
    isMinOn_cappingSimplexSolver_mirrorDescentObj (by norm_num) (by norm_num) (by norm_num) η
      hpe_pos i_t a_it (pe i_t) (Tuple.monotone_sort _)⟩
  let tildeLit := alg4LiteralUnnormUpdate η pe i_t a_it
  let tildeExact := osmdUnnormUpdate η pe i_t a_it (pe i_t)
  have hexp_two_thirds_le : Real.exp (2 / 3 : ℝ) ≤ 3 := by
    have h1 := Real.add_one_le_exp (-(2 / 3 : ℝ))
    rw [Real.exp_neg] at h1
    have hpos_exp : 0 < Real.exp (2 / 3 : ℝ) := Real.exp_pos _
    have hinv_le : (1 / 3 : ℝ) ≤ (Real.exp (2 / 3 : ℝ))⁻¹ := by linarith
    have hmul := mul_le_mul_of_nonneg_right hinv_le hpos_exp.le
    rw [inv_mul_cancel₀ hpos_exp.ne'] at hmul; linarith
  have hexp_sixth_le : Real.exp (1 / 6 : ℝ) ≤ 3 :=
    (Real.exp_le_exp.mpr (by norm_num)).trans hexp_two_thirds_le
  have htildeLit_0 : tildeLit 0 = (1 / 2 : ℝ) * Real.exp (2 / 3 : ℝ) := by
    simp only [tildeLit, alg4LiteralUnnormUpdate_def, pe, uniformDist_apply, η, a_it, i_t,
      ↓reduceIte]; norm_num
  have htildeLit_1 : tildeLit 1 = (1 / 2 : ℝ) := by
    simp [tildeLit, alg4LiteralUnnormUpdate_def, pe, i_t]
  have htildeExact_0 : tildeExact 0 = (1 / 2 : ℝ) * Real.exp (1 / 6 : ℝ) := by
    simp only [tildeExact, osmdUnnormUpdate_apply, pe, uniformDist_apply, η, a_it, i_t,
      ↓reduceIte]; norm_num
  have htildeExact_1 : tildeExact 1 = (1 / 2 : ℝ) := by
    simp [tildeExact, osmdUnnormUpdate_apply, pe, i_t]
  have htildeLit_pos : ∀ i, 0 < tildeLit i := fun i ↦ by
    fin_cases i
    · change 0 < tildeLit 0; rw [htildeLit_0]; positivity
    · change 0 < tildeLit 1; rw [htildeLit_1]; norm_num
  have htildeExact_pos : ∀ i, 0 < tildeExact i := osmdUnnormUpdate_pos η hpe_pos i_t a_it (pe i_t)
  have hqLit_eq := normalized_two_mem_and_eq_solver (α := α) (by norm_num) (by norm_num)
    htildeLit_pos fun i ↦ by
      fin_cases i
      · change α / 2 ≤ tildeLit 0 / (tildeLit 0 + tildeLit 1)
        rw [htildeLit_0, htildeLit_1, le_div_iff₀ (by linarith [Real.exp_pos (2 / 3 : ℝ)])]
        have := Real.one_le_exp (show (0 : ℝ) ≤ 2 / 3 by norm_num)
        dsimp [α]; linarith
      · change α / 2 ≤ tildeLit 1 / (tildeLit 0 + tildeLit 1)
        rw [htildeLit_0, htildeLit_1, le_div_iff₀ (by linarith [Real.exp_pos (2 / 3 : ℝ)])]
        dsimp [α]; linarith
  have hqExact_eq := normalized_two_mem_and_eq_solver (α := α) (by norm_num) (by norm_num)
    htildeExact_pos fun i ↦ by
      fin_cases i
      · change α / 2 ≤ tildeExact 0 / (tildeExact 0 + tildeExact 1)
        rw [htildeExact_0, htildeExact_1, le_div_iff₀ (by linarith [Real.exp_pos (1 / 6 : ℝ)])]
        have := Real.one_le_exp (show (0 : ℝ) ≤ 1 / 6 by norm_num)
        dsimp [α]; linarith
      · change α / 2 ≤ tildeExact 1 / (tildeExact 0 + tildeExact 1)
        rw [htildeExact_0, htildeExact_1, le_div_iff₀ (by linarith [Real.exp_pos (1 / 6 : ℝ)])]
        dsimp [α]; linarith
  intro hLit_min
  have hLit_mem : cappingSimplexSolver α tildeLit (Tuple.sort tildeLit) ∈ truncatedSimplex 2 α :=
    cappingSimplexSolver_mem_truncatedSimplex (by norm_num) (by norm_num) (by norm_num)
      htildeLit_pos (Tuple.monotone_sort tildeLit)
  have heq_solvers :=
    eq_cappingSimplexSolver_of_isMinOn_mirrorDescentObj (by norm_num) (by norm_num) (by norm_num)
      η hpe_pos i_t a_it (pe i_t) (Tuple.monotone_sort tildeExact) hLit_mem hLit_min
  have hq_eq : tildeLit 1 / (tildeLit 0 + tildeLit 1) =
      tildeExact 1 / (tildeExact 0 + tildeExact 1) :=
    congrFun (hqLit_eq.trans (heq_solvers.trans hqExact_eq.symm)) 1
  rw [htildeLit_0, htildeLit_1, htildeExact_0, htildeExact_1] at hq_eq
  have hpos1 : 0 < (1 / 2 : ℝ) * Real.exp (2 / 3 : ℝ) + 1 / 2 := by positivity
  have hpos2 : 0 < (1 / 2 : ℝ) * Real.exp (1 / 6 : ℝ) + 1 / 2 := by positivity
  field_simp [hpos1.ne', hpos2.ne'] at hq_eq
  have hexp_lt : Real.exp (1 / 6 : ℝ) < Real.exp (2 / 3 : ℝ) := Real.exp_lt_exp.mpr (by norm_num)
  linarith

end Papers.arxiv_2201_13387
