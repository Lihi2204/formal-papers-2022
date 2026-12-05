module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Fereydounian, Aryan Mokhtari,
   Ramtin Pedarsani, Hamed Hassani, "Provably Private Distributed Averaging Consensus: An
   Information-Theoretic Approach", arXiv:2202.09398, https://arxiv.org/abs/2202.09398, DOI:
   https://doi.org/10.1109/tit.2023.3300711. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.ConsensusConvergence
public import Papers.arxiv_2202_09398.Defs

import Papers.arxiv_2202_09398.MatrixDecomposition

/-!
# PPAC Trajectory Convergence, Asymptotic Rate, and Convergence Time

This module formalizes the deterministic convergence-time theory for contracting vector sequences
and the pointwise trajectory limit and asymptotic convergence rate of the Provably Private
Averaging Consensus (PPAC) protocol under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2202_09398.seqConvTime`, `Papers.arxiv_2202_09398.seqConvTime_def`,
  `Papers.arxiv_2202_09398.seqConvTime_mem`,
  `Papers.arxiv_2202_09398.norm_sub_le_of_seqConvTime`,
  `Papers.arxiv_2202_09398.lt_norm_sub_of_lt_seqConvTime`,
  `Papers.arxiv_2202_09398.seqConvTime_anti`: first hitting time of the closed $\varepsilon$-ball
  around a limit point and its monotonicity properties.
* `Papers.arxiv_2202_09398.not_lemma_b5_unrepaired`,
  `Papers.arxiv_2202_09398.seqConvTime_le_ceil_of_le_one`,
  `Papers.arxiv_2202_09398.seqConvTime_le_max_ceil`,
  `Papers.arxiv_2202_09398.seqConvTime_le_add_one`,
  `Papers.arxiv_2202_09398.seqConvTime_le_of_pow_mul_le`: non-degenerate geometric contraction
  witness on $\mathbb{R}^2$ showing failure of the unguarded integer ceiling when
  $\varepsilon > 1 + \|\mathbf{x}(0) - \mathbf{x}^*\|_2$, together with sharp small-$\varepsilon$,
  all-$\varepsilon$, and Gelfand-prefactor convergence-time bounds.
* `Papers.arxiv_2202_09398.ppacConvTime`, `Papers.arxiv_2202_09398.ppacConvTimeRV`,
  `Papers.arxiv_2202_09398.tendsto_ppacState_consensusVec`,
  `Papers.arxiv_2202_09398.tendsto_toLp_ppacState_consensusVec`,
  `Papers.arxiv_2202_09398.surjective_ppacInit`,
  `Papers.arxiv_2202_09398.tendsto_ppac_consensusAsymptoticRate`,
  `Papers.arxiv_2202_09398.sSup_ppac_consensusAsymptoticRate_eq_realSpectralRadius`: PPAC
  convergence time, exact limit $\lim_{t \to \infty} \mathbf{v}(t) = \mathbf{u}^*$, surjectivity of
  the preparation map, and equality of the worst-case PPAC asymptotic convergence rate with
  $\rho(W - \frac{1}{|V|}\mathbf{1}\mathbf{1}^\top)$.

## Source correspondence

*  in `arxiv.tex`: `seqConvTime`, `ppacConvTime`,
  `ppacConvTimeRV`.
* , `\eqref{42}`, `\eqref{a37}` in `appendix.tex`:
  `not_lemma_b5_unrepaired`, `seqConvTime_le_ceil_of_le_one`, `seqConvTime_le_max_ceil`,
  `seqConvTime_le_add_one`, `seqConvTime_le_of_pow_mul_le`.
*  parts (i) and (ii), `\eqref{conv rate}` in
  `arxiv.tex` and `appendix.tex`:
  `tendsto_ppacState_consensusVec`, `tendsto_toLp_ppacState_consensusVec`, `surjective_ppacInit`,
  `tendsto_ppac_consensusAsymptoticRate`,
  `sSup_ppac_consensusAsymptoticRate_eq_realSpectralRadius`.

## Formalization Notes

* In  (`\eqref{a37}`, `appendix.tex`, lines 587–596,
  `arXiv:2202.09398`), the integer ceiling bound
  $(t_\varepsilon : \mathbb{Z}) \le \lceil (1 / \log(1 / \alpha)) \log((1 + \|\mathbf{x}(0) -
  \mathbf{x}^*\|_2) / \varepsilon) \rceil$ is stated for arbitrary $\varepsilon > 0$. Whenever
  $\varepsilon > 1 + \|\mathbf{x}(0) - \mathbf{x}^*\|_2$, the logarithm is strictly negative and
  its integer ceiling can be negative whereas $t_\varepsilon \ge 0$, as witnessed by the
  non-constant geometric contraction in `not_lemma_b5_unrepaired`. The verbatim ceiling bound holds
  for all $0 < \varepsilon \le 1$ (`seqConvTime_le_ceil_of_le_one`), and holds for all
  $\varepsilon > 0$ upon clamping at $0$ (`seqConvTime_le_max_ceil`) or replacing $1$ inside the
  logarithm by $\varepsilon$ (`seqConvTime_le_add_one`).
-/

public section

namespace Papers.arxiv_2202_09398

open Filter Topology MeasureTheory ProbabilityTheory
open scoped Matrix

section SequenceConvTime

/-- First iteration $t \in \mathbb{N}$ at which a sequence $x : \mathbb{N} \to E$ enters the closed
$\varepsilon$-ball around $x^*$, defined as $\inf \{ t \in \mathbb{N} \mid \|x(t) - x^*\| \le
\varepsilon \}$. -/
noncomputable def seqConvTime {E : Type*} [SeminormedAddCommGroup E] (x : ℕ → E) (xStar : E)
    (ε : ℝ) : ℕ :=
  sInf { t : ℕ | ‖x t - xStar‖ ≤ ε }

/-- Explicit `sInf` formula for `seqConvTime`. -/
theorem seqConvTime_def {E : Type*} [SeminormedAddCommGroup E] (x : ℕ → E) (xStar : E) (ε : ℝ) :
    seqConvTime x xStar ε = sInf { t : ℕ | ‖x t - xStar‖ ≤ ε } := by rfl

/-- If $x$ converges to $x^*$ and $0 < \varepsilon$, then $\{ t \in \mathbb{N} \mid \|x(t) - x^*\|
\le \varepsilon \}$ is nonempty. -/
theorem seqConvTime_set_nonempty {E : Type*} [SeminormedAddCommGroup E] {x : ℕ → E}
    {xStar : E} (hx : Tendsto x atTop (nhds xStar)) {ε : ℝ} (hε : 0 < ε) :
    { t : ℕ | ‖x t - xStar‖ ≤ ε }.Nonempty := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hx ε hε
  exact ⟨N, by simpa [dist_eq_norm] using (hN N le_rfl).le⟩

/-- At $t = \mathrm{seqConvTime}(x, x^*, \varepsilon)$, the error satisfies $\|x(t) - x^*\| \le
\varepsilon$ whenever the hitting set is nonempty. -/
theorem norm_sub_le_of_seqConvTime_nonempty {E : Type*} [SeminormedAddCommGroup E]
    {x : ℕ → E} {xStar : E} {ε : ℝ} (hne : { t : ℕ | ‖x t - xStar‖ ≤ ε }.Nonempty) :
    ‖x (seqConvTime x xStar ε) - xStar‖ ≤ ε :=
  Nat.sInf_mem hne

/-- If $x \to x^*$ and $0 < \varepsilon$, then `seqConvTime x xStar ε` belongs to
$\{ t \in \mathbb{N} \mid \|x(t) - x^*\| \le \varepsilon \}$. -/
theorem seqConvTime_mem {E : Type*} [SeminormedAddCommGroup E] {x : ℕ → E} {xStar : E}
    (hx : Tendsto x atTop (nhds xStar)) {ε : ℝ} (hε : 0 < ε) :
    seqConvTime x xStar ε ∈ { t : ℕ | ‖x t - xStar‖ ≤ ε } :=
  Nat.sInf_mem (seqConvTime_set_nonempty hx hε)

/-- If $x \to x^*$ and $0 < \varepsilon$, then $\|x(\mathrm{seqConvTime}(x, x^*, \varepsilon)) -
x^*\| \le \varepsilon$. -/
theorem norm_sub_le_of_seqConvTime {E : Type*} [SeminormedAddCommGroup E] {x : ℕ → E}
    {xStar : E} (hx : Tendsto x atTop (nhds xStar)) {ε : ℝ} (hε : 0 < ε) :
    ‖x (seqConvTime x xStar ε) - xStar‖ ≤ ε :=
  seqConvTime_mem hx hε

/-- Every iteration $t < \mathrm{seqConvTime}(x, x^*, \varepsilon)$ satisfies
$\varepsilon < \|x(t) - x^*\|$. -/
theorem lt_norm_sub_of_lt_seqConvTime {E : Type*} [SeminormedAddCommGroup E] {x : ℕ → E}
    {xStar : E} {ε : ℝ} {t : ℕ} (ht : t < seqConvTime x xStar ε) : ε < ‖x t - xStar‖ := by
  by_contra hle; push Not at hle; exact ht.not_ge (Nat.sInf_le hle)

/-- Upper bound on `seqConvTime` whenever $\|x(t) - x^*\| \le \varepsilon$ holds at time $t$. -/
theorem seqConvTime_le_of_le {E : Type*} [SeminormedAddCommGroup E] {x : ℕ → E} {xStar : E}
    {ε : ℝ} {t : ℕ} (ht : ‖x t - xStar‖ ≤ ε) : seqConvTime x xStar ε ≤ t :=
  Nat.sInf_le ht

/-- Increasing the accuracy threshold from $\varepsilon_1 > 0$ to $\varepsilon_2 \ge \varepsilon_1$
for a convergent sequence does not increase `seqConvTime`. -/
theorem seqConvTime_anti {E : Type*} [SeminormedAddCommGroup E] {x : ℕ → E} {xStar : E}
    (hx : Tendsto x atTop (nhds xStar)) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hle : ε₁ ≤ ε₂) :
    seqConvTime x xStar ε₂ ≤ seqConvTime x xStar ε₁ :=
  seqConvTime_le_of_le ((norm_sub_le_of_seqConvTime hx hε₁).trans hle)

/-- Non-degenerate counterexample on $\mathbb{R}^2$ showing that for a sequence $x$ with
$x(0) \ne x^*$ converging geometrically to $x^*$ at rate $\alpha \in (0, 1)$, the unguarded integer
ceiling $\lceil (1 / \log(1 / \alpha)) \log((1 + \|x(0) - x^*\|) / \varepsilon) \rceil$ can be
strictly negative for large $\varepsilon > 0$, violating $(t_\varepsilon : \mathbb{Z}) \le \lceil
\dots \rceil$. -/
theorem not_lemma_b5_unrepaired :
    ∃ (x : ℕ → EuclideanSpace ℝ (Fin 2)) (xStar : EuclideanSpace ℝ (Fin 2)) (α ε : ℝ),
      x 0 ≠ xStar ∧ Tendsto x atTop (nhds xStar) ∧ α ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < ε ∧
        (∀ t : ℕ, ‖x (t + 1) - xStar‖ ≤ α * ‖x t - xStar‖) ∧
        ¬ ((seqConvTime x xStar ε : ℤ) ≤
          ⌈(1 / Real.log (1 / α)) * Real.log ((1 + ‖x 0 - xStar‖) / ε)⌉) := by
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then ((1 / 2 : ℝ) ^ t) else 0)
  have hnorm : ∀ t : ℕ, ‖x t - (0 : EuclideanSpace ℝ (Fin 2))‖ = (1 / 2 : ℝ) ^ t := fun t ↦ by
    rw [sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
    simp only [x, ite_true, h10, ite_false, Real.norm_eq_abs, abs_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, sq_abs]
    exact Real.sqrt_sq (by positivity)
  have hx_ne : x 0 ≠ 0 := fun h0 ↦ by
    have := hnorm 0
    rw [h0, sub_self, norm_zero, pow_zero] at this
    norm_num at this
  have htend : Tendsto x atTop (nhds 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <|
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).congr
        fun t ↦ (hnorm t).symm
  have hcontr : ∀ t : ℕ, ‖x (t + 1) - 0‖ ≤ (1 / 2 : ℝ) * ‖x t - 0‖ := fun t ↦ by
    rw [hnorm (t + 1), hnorm t, pow_succ']
  refine ⟨x, 0, 1 / 2, 8, hx_ne, htend, ⟨by norm_num, by norm_num⟩, by norm_num, hcontr, ?_⟩
  have hzero : seqConvTime x 0 8 = 0 :=
    Nat.eq_zero_of_le_zero (seqConvTime_le_of_le (by rw [hnorm 0]; norm_num))
  rw [hzero, Nat.cast_zero, not_le, Int.ceil_lt_iff, Int.cast_zero, zero_sub]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h8 : Real.log ((1 + ‖x 0 - 0‖) / 8) = -(2 * Real.log 2) := by
    rw [hnorm 0, pow_zero, show ((1 : ℝ) + 1) / 8 = (2 : ℝ) ^ (-2 : ℤ) by norm_num,
      Real.log_zpow]
    norm_num
  have hval : (1 / Real.log (1 / (1 / 2 : ℝ))) * Real.log ((1 + ‖x 0 - 0‖) / 8) = -2 := by
    rw [show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num, h8, one_div_mul_eq_div, neg_div,
      mul_div_cancel_right₀ _ hlog2.ne']
  rw [hval]
  norm_num

private lemma seqConvTime_le_ceil_div_log_of_pow_le {E : Type*} [SeminormedAddCommGroup E]
    {x : ℕ → E} {xStar : E} {α C ε : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hC : 0 < C) (hε : 0 < ε)
    (hCe : ε ≤ C) (hx : ∀ t : ℕ, ‖x t - xStar‖ ≤ C * α ^ t) :
    (seqConvTime x xStar ε : ℤ) ≤ ⌈(1 / Real.log (1 / α)) * Real.log (C / ε)⌉ := by
  have hlog_pos : 0 < Real.log (1 / α) := Real.log_pos (one_lt_one_div hα.1 hα.2)
  let r : ℝ := (1 / Real.log (1 / α)) * Real.log (C / ε)
  have hr_nn : 0 ≤ r :=
    mul_nonneg (one_div_nonneg.mpr hlog_pos.le) (Real.log_nonneg ((one_le_div hε).mpr hCe))
  let N : ℕ := ⌈r⌉.toNat
  have hN_cast : (N : ℤ) = ⌈r⌉ := Int.toNat_of_nonneg (Int.ceil_nonneg hr_nn)
  have hr_le_N : r ≤ (N : ℝ) := by
    have := Int.le_ceil r; rwa [← hN_cast, Int.cast_natCast] at this
  have hpow_le : C * α ^ N ≤ ε := by
    have hlog_le : Real.log (C / ε) ≤ (N : ℝ) * Real.log (1 / α) :=
      (div_le_iff₀ hlog_pos).mp (one_div_mul_eq_div (Real.log (1 / α)) _ ▸ hr_le_N)
    have hle_neg : Real.log (C / ε) ≤ -((N : ℝ) * Real.log α) := by
      simpa [Real.log_div one_ne_zero hα.1.ne', Real.log_one, zero_sub, mul_neg] using hlog_le
    have hlog_C : Real.log C + (N : ℝ) * Real.log α ≤ Real.log ε := by
      rw [Real.log_div hC.ne' hε.ne'] at hle_neg; linarith
    have hlog_lhs : Real.log (C * α ^ N) ≤ Real.log ε := by
      rwa [Real.log_mul hC.ne' (pow_ne_zero N hα.1.ne'), Real.log_pow]
    exact (Real.log_le_log_iff (mul_pos hC (pow_pos hα.1 N)) hε).mp hlog_lhs
  exact (Int.ofNat_le.mpr (seqConvTime_le_of_le ((hx N).trans hpow_le))).trans_eq hN_cast

private lemma norm_sub_le_pow_mul_of_contraction {E : Type*} [SeminormedAddCommGroup E]
    {x : ℕ → E} {xStar : E} {α : ℝ} (hα : 0 ≤ α)
    (hx : ∀ t : ℕ, ‖x (t + 1) - xStar‖ ≤ α * ‖x t - xStar‖) :
    ∀ t : ℕ, ‖x t - xStar‖ ≤ α ^ t * ‖x 0 - xStar‖
  | 0 => by simp
  | t + 1 => (hx t).trans ((mul_le_mul_of_nonneg_left
      (norm_sub_le_pow_mul_of_contraction hα hx t) hα).trans_eq (by rw [pow_succ', mul_assoc]))

/-- For $0 < \varepsilon \le 1$ and any sequence satisfying $\|x(t + 1) - x^*\| \le \alpha \|x(t) -
x^*\|$ with $\alpha \in (0, 1)$, the integer convergence time is at most
$\lceil (1 / \log(1 / \alpha)) \log((1 + \|x(0) - x^*\|) / \varepsilon) \rceil$. -/
theorem seqConvTime_le_ceil_of_le_one {E : Type*} [SeminormedAddCommGroup E] {x : ℕ → E}
    {xStar : E} {α ε : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hx : ∀ t : ℕ, ‖x (t + 1) - xStar‖ ≤ α * ‖x t - xStar‖) :
    (seqConvTime x xStar ε : ℤ) ≤
      ⌈(1 / Real.log (1 / α)) * Real.log ((1 + ‖x 0 - xStar‖) / ε)⌉ := by
  refine seqConvTime_le_ceil_div_log_of_pow_le hα (by positivity) hε_pos
    (hε_le.trans (le_add_of_nonneg_right (norm_nonneg _))) fun t ↦ ?_
  exact (norm_sub_le_pow_mul_of_contraction hα.1.le hx t).trans
    ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      (pow_nonneg hα.1.le t)).trans_eq (mul_comm _ _))

/-- For every $\varepsilon > 0$ and any sequence satisfying $\|x(t + 1) - x^*\| \le \alpha \|x(t) -
x^*\|$ with $\alpha \in (0, 1)$, the integer convergence time is bounded by
$\max(0, \lceil (1 / \log(1 / \alpha)) \log((1 + \|x(0) - x^*\|) / \varepsilon) \rceil)$. -/
theorem seqConvTime_le_max_ceil {E : Type*} [SeminormedAddCommGroup E] {x : ℕ → E} {xStar : E}
    {α ε : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε)
    (hx : ∀ t : ℕ, ‖x (t + 1) - xStar‖ ≤ α * ‖x t - xStar‖) :
    (seqConvTime x xStar ε : ℤ) ≤
      max 0 ⌈(1 / Real.log (1 / α)) * Real.log ((1 + ‖x 0 - xStar‖) / ε)⌉ := by
  by_cases hle : ε ≤ 1 + ‖x 0 - xStar‖
  · refine le_trans ?_ (le_max_right _ _)
    refine seqConvTime_le_ceil_div_log_of_pow_le hα (by positivity) hε hle fun t ↦ ?_
    exact (norm_sub_le_pow_mul_of_contraction hα.1.le hx t).trans
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
        (pow_nonneg hα.1.le t)).trans_eq (mul_comm _ _))
  · rw [Nat.eq_zero_of_le_zero (seqConvTime_le_of_le (by linarith)), Nat.cast_zero]
    exact le_max_left _ _

/-- Real-valued convergence-time upper bound valid for every $\varepsilon > 0$ under geometric
contraction $\|x(t + 1) - x^*\| \le \alpha \|x(t) - x^*\|$ with $\alpha \in (0, 1)$. -/
theorem seqConvTime_le_add_one {E : Type*} [SeminormedAddCommGroup E] {x : ℕ → E} {xStar : E}
    {α ε : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε)
    (hx : ∀ t : ℕ, ‖x (t + 1) - xStar‖ ≤ α * ‖x t - xStar‖) :
    (seqConvTime x xStar ε : ℝ) ≤
      (1 / Real.log (1 / α)) * Real.log ((ε + ‖x 0 - xStar‖) / ε) + 1 := by
  have hceil : (seqConvTime x xStar ε : ℤ) ≤
      ⌈(1 / Real.log (1 / α)) * Real.log ((ε + ‖x 0 - xStar‖) / ε)⌉ := by
    refine seqConvTime_le_ceil_div_log_of_pow_le hα (by positivity) hε
      (le_add_of_nonneg_right (norm_nonneg _)) fun t ↦ ?_
    exact (norm_sub_le_pow_mul_of_contraction hα.1.le hx t).trans
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hε.le)
        (pow_nonneg hα.1.le t)).trans_eq (mul_comm _ _))
  have hcast : ((seqConvTime x xStar ε : ℤ) : ℝ) ≤
      (⌈(1 / Real.log (1 / α)) * Real.log ((ε + ‖x 0 - xStar‖) / ε)⌉ : ℝ) := by
    exact_mod_cast hceil
  simpa using hcast.trans (Int.ceil_lt_add_one _).le

/-- Convergence-time upper bound with a prefactor $K \ge 1$: if $\|x(t) - x^*\| \le K \alpha^t
\|x(0) - x^*\|$ for all $t \in \mathbb{N}$ with $\alpha \in (0, 1)$, then for all
$0 < \varepsilon \le 2$, `seqConvTime x xStar ε` is at most
$(1 / \log(1 / \alpha)) \log(2 K (1 + \|x(0) - x^*\|^2) / \varepsilon) + 1$. -/
theorem seqConvTime_le_of_pow_mul_le {E : Type*} [SeminormedAddCommGroup E] {x : ℕ → E}
    {xStar : E} {K α ε : ℝ} (hK : 1 ≤ K) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hε_pos : 0 < ε)
    (hε_le : ε ≤ 2) (hx : ∀ t : ℕ, ‖x t - xStar‖ ≤ K * α ^ t * ‖x 0 - xStar‖) :
    (seqConvTime x xStar ε : ℝ) ≤
      (1 / Real.log (1 / α)) * Real.log (2 * K * (1 + ‖x 0 - xStar‖ ^ 2) / ε) + 1 := by
  have hsq : ‖x 0 - xStar‖ ≤ 1 + ‖x 0 - xStar‖ ^ 2 := by nlinarith [sq_nonneg (‖x 0 - xStar‖ - 1)]
  have hk1 : (1 : ℝ) ≤ K * (1 + ‖x 0 - xStar‖ ^ 2) :=
    one_le_mul_of_one_le_of_one_le hK (by linarith [sq_nonneg ‖x 0 - xStar‖])
  have hceil := seqConvTime_le_ceil_div_log_of_pow_le (x := x) (xStar := xStar)
    (C := 2 * K * (1 + ‖x 0 - xStar‖ ^ 2)) hα (by positivity) hε_pos (by linarith) fun t ↦ by
      have hn : 0 ≤ K * α ^ t := mul_nonneg (by linarith) (pow_nonneg hα.1.le t)
      calc
        ‖x t - xStar‖ ≤ K * α ^ t * ‖x 0 - xStar‖ := hx t
        _ ≤ K * α ^ t * (1 + ‖x 0 - xStar‖ ^ 2) := mul_le_mul_of_nonneg_left hsq hn
        _ ≤ 2 * K * (1 + ‖x 0 - xStar‖ ^ 2) * α ^ t := by
            nlinarith [mul_nonneg hn (by positivity : 0 ≤ 1 + ‖x 0 - xStar‖ ^ 2)]
  have hcast : ((seqConvTime x xStar ε : ℤ) : ℝ) ≤
      (⌈(1 / Real.log (1 / α)) * Real.log (2 * K * (1 + ‖x 0 - xStar‖ ^ 2) / ε)⌉ : ℝ) := by
    exact_mod_cast hceil
  simpa using hcast.trans (Int.ceil_lt_add_one _).le

end SequenceConvTime

section PPACConvTimeAndLimits

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The deterministic convergence time $t_\varepsilon$ of the PPAC trajectory, defined as the first
iteration $t \in \mathbb{N}$ at which the Euclidean error $\|\mathbf{v}(t) - \mathbf{u}^*\|_2$ is at
most $\varepsilon$. -/
noncomputable def ppacConvTime (G : SimpleGraph V) [DecidableRel G.Adj] (m : V → V)
    (W : Matrix V V ℝ) (u : V → ℝ) (η : PPACNoiseIdx G m → ℝ) (ε : ℝ) : ℕ :=
  seqConvTime (fun t ↦ WithLp.toLp 2 (ppacState G m W u η t))
    (WithLp.toLp 2 (Matrix.consensusVec u)) ε

/-- Explicit `seqConvTime` formula for `ppacConvTime`. -/
theorem ppacConvTime_def (G : SimpleGraph V) [DecidableRel G.Adj] (m : V → V) (W : Matrix V V ℝ)
    (u : V → ℝ) (η : PPACNoiseIdx G m → ℝ) (ε : ℝ) :
    ppacConvTime G m W u η ε =
      seqConvTime (fun t ↦ WithLp.toLp 2 (ppacState G m W u η t))
        (WithLp.toLp 2 (Matrix.consensusVec u)) ε := by rfl

/-- Random-variable lift $t_\varepsilon(\omega)$ of the PPAC convergence time on a sample space
$\Omega$. -/
noncomputable def ppacConvTimeRV {Ω : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (m : V → V)
    (W : Matrix V V ℝ) (u : Ω → V → ℝ) (η : Ω → PPACNoiseIdx G m → ℝ) (ε : ℝ) (ω : Ω) : ℕ :=
  ppacConvTime G m W (u ω) (η ω) ε

/-- Explicit function formula for `ppacConvTimeRV`. -/
theorem ppacConvTimeRV_def {Ω : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (m : V → V)
    (W : Matrix V V ℝ) (u : Ω → V → ℝ) (η : Ω → PPACNoiseIdx G m → ℝ) (ε : ℝ) :
    ppacConvTimeRV G m W u η ε = fun ω ↦ ppacConvTime G m W (u ω) (η ω) ε := by rfl

@[simp, grind =] theorem ppacConvTimeRV_apply {Ω : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (m : V → V) (W : Matrix V V ℝ) (u : Ω → V → ℝ)
    (η : Ω → PPACNoiseIdx G m → ℝ) (ε : ℝ) (ω : Ω) :
    ppacConvTimeRV G m W u η ε ω = ppacConvTime G m W (u ω) (η ω) ε := by rfl

/-- Under a neighbor choice $m$ and a consensus matrix $W$ on a nonempty finite vertex type $V$,
the PPAC state trajectory $\mathbf{v}(t) = W^t \mathbf{v}(0)$ converges to the exact average
consensus vector $\mathbf{u}^*$ for every realization of $(u, \eta)$. -/
theorem tendsto_ppacState_consensusVec [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : V → V} (hm : IsNeighborChoice G m) {W : Matrix V V ℝ} (hW : W.IsConsensusMatrix)
    (u : V → ℝ) (η : PPACNoiseIdx G m → ℝ) :
    Tendsto (fun t : ℕ ↦ ppacState G m W u η t) atTop (nhds (Matrix.consensusVec u)) := by
  have hpow : Tendsto (fun t : ℕ ↦ W ^ t) atTop (nhds (Matrix.completeConsensus V)) :=
    (Matrix.tendsto_pow_completeConsensus_iff_isConsensusMatrix W).mpr hW
  have hcont : Continuous (fun A : Matrix V V ℝ ↦ A *ᵥ ppacInit G m u η) :=
    continuous_pi fun i ↦ by simp only [Matrix.mulVec, dotProduct]; fun_prop
  have hmul := (hcont.tendsto (Matrix.completeConsensus V)).comp hpow
  have hlim : Matrix.completeConsensus V *ᵥ ppacInit G m u η = Matrix.consensusVec u := by
    ext i
    rw [Matrix.completeConsensus_mulVec_eq_consensusVec, Matrix.consensusVec_apply,
      Matrix.consensusVec_apply, sum_ppacInit G hm u η]
  simpa only [Function.comp_def, ← ppacState_def, hlim] using hmul

/-- Under a neighbor choice $m$ and a consensus matrix $W$ on a nonempty finite vertex type $V$,
the Euclidean trajectory `WithLp.toLp 2 (ppacState G m W u η t)` converges to
`WithLp.toLp 2 (Matrix.consensusVec u)` in `EuclideanSpace ℝ V`. -/
theorem tendsto_toLp_ppacState_consensusVec [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : V → V} (hm : IsNeighborChoice G m) {W : Matrix V V ℝ} (hW : W.IsConsensusMatrix)
    (u : V → ℝ) (η : PPACNoiseIdx G m → ℝ) :
    Tendsto (fun t : ℕ ↦ WithLp.toLp 2 (ppacState G m W u η t)) atTop
      (nhds (WithLp.toLp 2 (Matrix.consensusVec u))) :=
  (PiLp.continuous_toLp 2 (fun _ : V ↦ ℝ)).continuousAt.tendsto.comp
    (tendsto_ppacState_consensusVec G hm hW u η)

/-- Under a neighbor choice $m$ and a consensus matrix $W$ on a nonempty finite vertex type $V$,
at time $t = \mathrm{ppacConvTime}(G, m, W, u, \eta, \varepsilon)$ with $\varepsilon > 0$ the
Euclidean error is at most $\varepsilon$. -/
theorem ppacConvTime_mem [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {m : V → V}
    (hm : IsNeighborChoice G m) {W : Matrix V V ℝ} (hW : W.IsConsensusMatrix)
    (u : V → ℝ) (η : PPACNoiseIdx G m → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ‖WithLp.toLp 2 (ppacState G m W u η (ppacConvTime G m W u η ε)) -
      WithLp.toLp 2 (Matrix.consensusVec u)‖ ≤ ε :=
  seqConvTime_mem (tendsto_toLp_ppacState_consensusVec G hm hW u η) hε

/-- Increasing the accuracy threshold from $\varepsilon_1 > 0$ to $\varepsilon_2 \ge \varepsilon_1$
does not increase `ppacConvTime`. -/
theorem ppacConvTime_anti [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {m : V → V}
    (hm : IsNeighborChoice G m) {W : Matrix V V ℝ} (hW : W.IsConsensusMatrix)
    (u : V → ℝ) (η : PPACNoiseIdx G m → ℝ) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hle : ε₁ ≤ ε₂) :
    ppacConvTime G m W u η ε₂ ≤ ppacConvTime G m W u η ε₁ :=
  seqConvTime_anti (tendsto_toLp_ppacState_consensusVec G hm hW u η) hε₁ hle

private noncomputable def ppacInitLinearMap (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : V → V) : ((V → ℝ) × (PPACNoiseIdx G m → ℝ)) →ₗ[ℝ] (V → ℝ) where
  toFun p i := (∑ j : V, ppacAlpha G m 1 i 0 j * p.1 j) +
    ∑ q : PPACNoiseIdx G m, ppacBeta G m 1 i 0 q * p.2 q
  map_add' p q := by
    ext i; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c p := by
    ext i
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_add, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma ppacInitLinearMap_apply (G : SimpleGraph V) [DecidableRel G.Adj] {m : V → V}
    (hm : IsNeighborChoice G m) (p : (V → ℝ) × (PPACNoiseIdx G m → ℝ)) :
    ppacInitLinearMap G m p = ppacInit G m p.1 p.2 := by
  ext i
  have hz : ppacInit G m p.1 p.2 = ppacState G m 1 p.1 p.2 0 :=
    (ppacState_zero G m 1 p.1 p.2).symm
  rw [hz, ppacState_eq_sum_alpha_add_sum_beta G hm 1 p.1 p.2 i 0]
  rfl

/-- For any neighbor choice $m$ on $G$, every initial consensus vector $v \in \mathbb{R}^V$ is
realized as `ppacInit G m u η` for some pair $(u, \eta)$. -/
theorem surjective_ppacInit (G : SimpleGraph V) [DecidableRel G.Adj] {m : V → V}
    (hm : IsNeighborChoice G m) :
    Function.Surjective (fun p : (V → ℝ) × (PPACNoiseIdx G m → ℝ) ↦ ppacInit G m p.1 p.2) := by
  have hsurj : Function.Surjective (ppacInitLinearMap G m) := by
    rw [← LinearMap.range_eq_top, ← Submodule.dualAnnihilator_eq_bot_iff, eq_bot_iff]
    intro φ hφ
    rw [Submodule.mem_dualAnnihilator] at hφ
    let w : V → ℝ := fun i ↦ φ (Pi.single i 1)
    have hphi_apply : ∀ v : V → ℝ, φ v = ∑ i : V, v i * w i := fun v ↦ by
      conv_lhs => rw [show v = ∑ i : V, v i • Pi.single i (1 : ℝ) by
        ext k; simp [Finset.sum_apply, Pi.single_apply]]
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
    have hw_m : ∀ j : V, w (m j) = 0 := fun j ↦ by
      have h0 := hφ (ppacInitLinearMap G m (Pi.single j 1, 0)) ⟨(Pi.single j 1, 0), rfl⟩
      have hid : ∀ i : V, ppacInitLinearMap G m (Pi.single j 1, 0) i =
          if i = m j then 1 else 0 := fun i ↦ by
        dsimp [ppacInitLinearMap]; simp [ppacAlpha_def, Matrix.one_apply, Pi.single_apply]
      rw [hphi_apply] at h0; simpa [hid] using h0
    have hw_diff : ∀ q : PPACNoiseIdx G m, w q.1.2 - w (m q.1.1) = 0 := fun q ↦ by
      have h0 := hφ (ppacInitLinearMap G m (0, Pi.single q 1)) ⟨(0, Pi.single q 1), rfl⟩
      have hid : ∀ i : V, ppacInitLinearMap G m (0, Pi.single q 1) i =
          ((if i = q.1.2 then (1 : ℝ) else 0) - if i = m q.1.1 then 1 else 0) := fun i ↦ by
        dsimp [ppacInitLinearMap]; simp [ppacBeta_def, Matrix.one_apply, Pi.single_apply]
      rw [hphi_apply] at h0
      have hterm : ∑ i : V, ppacInitLinearMap G m (0, Pi.single q 1) i * w i =
          w q.1.2 - w (m q.1.1) := by
        simp_rw [hid, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rwa [hterm] at h0
    have hw_zero : ∀ i : V, w i = 0 := fun i ↦ by
      by_cases hi : i = m (m i)
      · exact hi ▸ hw_m (m i)
      · linarith [hw_diff ⟨(m i, i), (hm.adj i).symm, hi⟩, hw_m (m i)]
    refine LinearMap.ext fun v ↦ ?_
    change φ v = 0; rw [hphi_apply]; simp [hw_zero]
  intro v
  obtain ⟨p, hp⟩ := hsurj v
  exact ⟨p, (ppacInitLinearMap_apply G hm p).symm.trans hp⟩

/-- For any non-consensus initial PPAC state `ppacInit G m u η ≠ Matrix.consensusVec u` under a
neighbor choice $m$, $W \mathbf{1} = \mathbf{1}$, and $W^\top \mathbf{1} = \mathbf{1}$, the
normalized $t$-th root Euclidean error converges to
`Matrix.consensusAsymptoticRate W (ppacInit G m u η)`. -/
theorem tendsto_ppac_consensusAsymptoticRate (G : SimpleGraph V) [DecidableRel G.Adj] {m : V → V}
    (hm : IsNeighborChoice G m) {W : Matrix V V ℝ}
    (hW1 : (W *ᵥ fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ))
    (hW2 : (Wᵀ *ᵥ fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ))
    {u : V → ℝ} {η : PPACNoiseIdx G m → ℝ} (hne : ppacInit G m u η ≠ Matrix.consensusVec u) :
    Tendsto (fun t : ℕ ↦ (‖WithLp.toLp 2 (ppacState G m W u η t - Matrix.consensusVec u)‖ /
      ‖WithLp.toLp 2 (ppacInit G m u η - Matrix.consensusVec u)‖) ^ (1 / (t : ℝ)))
      atTop (nhds (Matrix.consensusAsymptoticRate W (ppacInit G m u η))) := by
  have hcons : Matrix.consensusVec (ppacInit G m u η) = Matrix.consensusVec u := by
    ext i; rw [Matrix.consensusVec_apply, Matrix.consensusVec_apply, sum_ppacInit G hm]
  have hne' : ppacInit G m u η ≠ Matrix.consensusVec (ppacInit G m u η) := hcons ▸ hne
  simpa only [ppacState_def, hcons] using Matrix.tendsto_consensusAsymptoticRate hW1 hW2 hne'

/-- When $2 \le |V|$, $m$ is a neighbor choice on $G$, $W \mathbf{1} = \mathbf{1}$, and
$W^\top \mathbf{1} = \mathbf{1}$, the supremum of the PPAC asymptotic convergence rate over all
non-consensus pairs $(u, \eta)$ equals `(W - Matrix.completeConsensus V).realSpectralRadius`. -/
theorem sSup_ppac_consensusAsymptoticRate_eq_realSpectralRadius (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : V → V} (hm : IsNeighborChoice G m)
    (hcard : 2 ≤ Fintype.card V) {W : Matrix V V ℝ}
    (hW1 : (W *ᵥ fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ))
    (hW2 : (Wᵀ *ᵥ fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ)) :
    sSup ((fun p : (V → ℝ) × (PPACNoiseIdx G m → ℝ) ↦
        Matrix.consensusAsymptoticRate W (ppacInit G m p.1 p.2)) ''
      { p : (V → ℝ) × (PPACNoiseIdx G m → ℝ) |
        ppacInit G m p.1 p.2 ≠ Matrix.consensusVec p.1 }) =
      (W - Matrix.completeConsensus V).realSpectralRadius := by
  have himg : ((fun p : (V → ℝ) × (PPACNoiseIdx G m → ℝ) ↦
        Matrix.consensusAsymptoticRate W (ppacInit G m p.1 p.2)) ''
      { p : (V → ℝ) × (PPACNoiseIdx G m → ℝ) |
        ppacInit G m p.1 p.2 ≠ Matrix.consensusVec p.1 }) =
      (Matrix.consensusAsymptoticRate W) ''
        { v₀ : V → ℝ | v₀ ≠ Matrix.consensusVec v₀ } := by
    ext r
    constructor
    · rintro ⟨p, hp_ne, rfl⟩
      refine ⟨ppacInit G m p.1 p.2, ?_, rfl⟩
      have hcons : Matrix.consensusVec (ppacInit G m p.1 p.2) = Matrix.consensusVec p.1 := by
        ext i; rw [Matrix.consensusVec_apply, Matrix.consensusVec_apply, sum_ppacInit G hm]
      change ppacInit G m p.1 p.2 ≠ Matrix.consensusVec p.1 at hp_ne
      change ppacInit G m p.1 p.2 ≠ Matrix.consensusVec (ppacInit G m p.1 p.2)
      rwa [hcons]
    · rintro ⟨v₀, hv₀, rfl⟩
      obtain ⟨p, hp⟩ := surjective_ppacInit G hm v₀
      have hp' : ppacInit G m p.1 p.2 = v₀ := hp
      have hcons : Matrix.consensusVec p.1 = Matrix.consensusVec v₀ := by
        ext i
        rw [Matrix.consensusVec_apply, Matrix.consensusVec_apply,
          ← sum_ppacInit G hm p.1 p.2, hp']
      refine ⟨p, ?_, by dsimp; rw [hp']⟩
      change ppacInit G m p.1 p.2 ≠ Matrix.consensusVec p.1
      rw [hp', hcons]
      exact hv₀
  rw [himg]
  exact Matrix.sSup_consensusAsymptoticRate_eq_realSpectralRadius hcard hW1 hW2

end PPACConvTimeAndLimits

end Papers.arxiv_2202_09398
