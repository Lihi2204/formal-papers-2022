module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conor Snedeker, "Optimal AdaBoost
   Converges", arXiv:2210.07808 (v4), https://arxiv.org/abs/2210.07808. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_07808.EntropyBounds

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform Edge Bounds, Fixed-Lag Asymptotic Dynamics, and Convergence Criteria

Constructive uniform edge upper bound $r_t \le 1 - (n \cdot 2^{2n - 1})^{-1} < 1$, fixed-lag
difference identities and vanishing $\lim_{t \to \infty}(x_t - x_{t+l}) = 0$, the connected
compact $\omega$-limit interval theorem, signed/dichotomy weight decompositions, and convergence
theorems for Optimal AdaBoost.

## Main declarations

- `Papers.«arxiv-2210.07808».OptimalAdaBoostOrbit.edge_le_one_sub_inv_card_mul_pow`,
  `Papers.«arxiv-2210.07808».OptimalAdaBoostOrbit.exists_edge_le_lt_one`,
  `Papers.«arxiv-2210.07808».OptimalAdaBoostOrbit.exists_learningCoeff_le`:
  constructive uniform upper bounds $r_t \le r_{\max} < 1$ and $\alpha_t \le \alpha_{\max}$ valid
  at every iteration $t \in \mathbb{N}$ of any Optimal AdaBoost orbit.
- `Papers.«arxiv-2210.07808».OptimalAdaBoostOrbit.normMargin_sub_normMargin_add`,
  `Papers.«arxiv-2210.07808».OptimalAdaBoostOrbit.tendsto_normMargin_sub_normMargin_add`:
  fixed-lag margin difference identity and unconditional vanishing
  $\lim_{t \to \infty}(\overline{\mathrm{mar}}_{t,i} - \overline{\mathrm{mar}}_{t+l,i}) = 0$.
- `Papers.«arxiv-2210.07808».omegaLimit_eq_Icc_of_tendsto_sub_add`:
  general topological $\omega$-limit theorem showing that any bounded sequence with
  $\forall l \in \mathbb{N}, \lim_{t \to \infty}(f(t) - f(t+l)) = 0$ has cluster-point set equal
  to $[\liminf_{t \to \infty} f(t), \limsup_{t \to \infty} f(t)]$, and converges iff
  $\liminf f = \limsup f$.
- `Papers.«arxiv-2210.07808».OptimalAdaBoostOrbit.dichotomyCoeff`,
  `Papers.«arxiv-2210.07808».OptimalAdaBoostOrbit.tendsto_dichotomyCoeff_sub_dichotomyCoeff_add`:
  normalized dichotomy weights $\lambda_{t,\mu}$, their exact fixed-lag identity, and fixed-lag
  vanishing.
- `Papers.«arxiv-2210.07808».OptimalAdaBoostOrbit.posCoeffSum`,
  `Papers.«arxiv-2210.07808».OptimalAdaBoostOrbit.negCoeffSum`,
  `Papers.«arxiv-2210.07808».OptimalAdaBoostOrbit.normPosCoeffSum`,
  `Papers.«arxiv-2210.07808».OptimalAdaBoostOrbit.normNegCoeffSum`:
  unnormalized and normalized signed coefficient sums $\beta^{\pm}_{t,i}$ and
  $\overline{\beta}^{\pm}_{t,i} = \beta^{\pm}_{t,i} / A_t$, identities
  $\pm \overline{\beta}^{\pm}_{t,i} =
    \overline{\mathrm{mar}}_{t,i} \pm \overline{\beta}^{\mp}_{t,i}$,
  and asymptotic equivalence with $\overline{\mathrm{mar}}_{t,i}$.
- `Papers.«arxiv-2210.07808».OptimalAdaBoostOrbit.tendsto_normMargin_of_bddAbove`,
  `OptimalAdaBoostOrbit.tendsto_normClassifier_features_of_tendsto_normMargin`,
  `OptimalAdaBoostOrbit.tendsto_normClassifier_of_tendsto_dichotomyCoeff`:
  convergence criteria for normalized margins, expected normalized margins, dichotomy weights, and
  normalized classifiers $f_t(x)$.

## Source correspondence

In `main.tex` (`arXiv:2210.07808v4`):
- Lemma 8 (`main.tex:293–326`): `normMargin_sub_normMargin_add`,
  `abs_normMargin_sub_normMargin_add_le`, `tendsto_normMargin_sub_normMargin_add`,
  `omegaLimit_eq_Icc_of_tendsto_sub_add`, `tendsto_normMargin_of_bddAbove`.
- Corollary 9 (`main.tex:327–332`): `tendsto_expectedNormMargin_sub_expectedNormMargin_add`,
  `tendsto_expectedNormMargin_of_bddAbove`.
- Definition 10 & Proposition 12 (`main.tex:333–338, 346–377`): `dichotomyWeightSum`,
  `dichotomyCoeff`, `dichotomyCoeff_sub_dichotomyCoeff_add`,
  `tendsto_dichotomyCoeff_sub_dichotomyCoeff_add`, `tendsto_dichotomyCoeff_of_bddAbove`.
- Definition 11 & Proposition 13 (`main.tex:339–345, 379–384`): `posCoeffSum`, `negCoeffSum`,
  `posCoeffSum_add_negCoeffSum`, `posCoeffSum_sub_negCoeffSum`, `normPosCoeffSum`,
  `normNegCoeffSum`, `normPosCoeffSum_eq_normMargin_add`, `neg_normNegCoeffSum_eq_normMargin_sub`,
  `tendsto_normPosCoeffSum_sub_add`, `tendsto_normNegCoeffSum_sub_add`,
  `tendsto_normPosCoeffSum_iff_tendsto_normMargin`.
- Theorem 16 (`main.tex:411–416`):
  `tendsto_normClassifier_features_of_tendsto_normMargin`,
  `tendsto_normClassifier_of_tendsto_dichotomyCoeff`, `tendsto_normClassifier_of_bddAbove`.
-/

@[expose] public section

open scoped BigOperators Topology
open Filter Finset

namespace Papers.arxiv_2210_07808

private lemma tendsto_sum_of_forall_tendsto {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → ℝ) (L : ι → ℝ) (hf : ∀ x ∈ s, Tendsto (f x) atTop (𝓝 (L x))) :
    Tendsto (fun t ↦ ∑ x ∈ s, f x t) atTop (𝓝 (∑ x ∈ s, L x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    simpa [Finset.sum_insert ha] using h1.add h2

namespace OptimalAdaBoostOrbit

variable {X : Type*}

private lemma edge_eq_one_sub_two_sum_neg_hyp (O : OptimalAdaBoostOrbit X) (s : ℕ)
    (h : X → Bool)
    [DecidablePred
      (fun i ↦ Papers.arxiv_2210_07808.mistakeSign O.labels h O.features i = -1)] :
    (∑ i : Fin O.numExamples,
        O.weight s i * Papers.arxiv_2210_07808.mistakeSign O.labels h O.features i) =
      1 - 2 * ∑ i ∈ Finset.univ.filter
        (fun i ↦ Papers.arxiv_2210_07808.mistakeSign O.labels h O.features i = -1),
        O.weight s i := by
  let N := Finset.univ.filter
    (fun i : Fin O.numExamples ↦
      Papers.arxiv_2210_07808.mistakeSign O.labels h O.features i = -1)
  have hsplit : (∑ i : Fin O.numExamples,
        O.weight s i * Papers.arxiv_2210_07808.mistakeSign O.labels h O.features i) =
      ∑ i : Fin O.numExamples, (O.weight s i - if i ∈ N then 2 * O.weight s i else 0) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · have hneg : Papers.arxiv_2210_07808.mistakeSign O.labels h O.features i = -1 :=
        (Finset.mem_filter.mp hi).2
      rw [hneg]
      ring
    · rcases Papers.arxiv_2210_07808.mistakeSign_mem O.labels h O.features i with h1 | h1
      · rw [h1]
        ring
      · exact False.elim (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩))
  rw [hsplit, Finset.sum_sub_distrib, O.sum_weight_eq_one s, Finset.sum_ite_mem,
    Finset.univ_inter, ← Finset.mul_sum]

private lemma edge_eq_one_sub_two_sum_neg (O : OptimalAdaBoostOrbit X) (s : ℕ)
    [DecidablePred (fun i ↦ O.mistakeSign s i = -1)] :
    O.edge s = 1 - 2 * ∑ i ∈ Finset.univ.filter (fun i ↦ O.mistakeSign s i = -1),
      O.weight s i := by
  rw [edge_def]
  convert O.edge_eq_one_sub_two_sum_neg_hyp s (O.selectedHyp s) <;> rfl

private lemma weight_le_two_mul_weight_succ (O : OptimalAdaBoostOrbit X) (m : ℕ)
    (i : Fin O.numExamples) : O.weight m i ≤ 2 * O.weight (m + 1) i := by
  have hden := O.one_add_mistakeSign_mul_edge_pos m i
  have hsucc := O.weight_succ_eq_div m i
  have hwpos := O.weight_pos (m + 1) i
  have hfac : 1 + O.mistakeSign m i * O.edge m ≤ 2 := by
    rcases O.mistakeSign_mem m i with h | h <;> rw [h] <;>
      linarith [O.edge_pos' m, O.edge_lt_one' m]
  have hwm : O.weight m i = O.weight (m + 1) i * (1 + O.mistakeSign m i * O.edge m) := by
    rw [hsucc, div_mul_cancel₀ _ hden.ne']
  calc
    O.weight m i = O.weight (m + 1) i * (1 + O.mistakeSign m i * O.edge m) := hwm
    _ ≤ O.weight (m + 1) i * 2 := mul_le_mul_of_nonneg_left hfac hwpos.le
    _ = 2 * O.weight (m + 1) i := by ring

private lemma weight_le_pow_mul_weight_add (O : OptimalAdaBoostOrbit X) (m d : ℕ)
    (i : Fin O.numExamples) : O.weight m i ≤ (2 : ℝ) ^ d * O.weight (m + d) i := by
  induction d generalizing m with
  | zero => simp
  | succ d ih =>
    have hstep := O.weight_le_two_mul_weight_succ m i
    have ih' := ih (m + 1)
    calc
      O.weight m i ≤ 2 * O.weight (m + 1) i := hstep
      _ ≤ 2 * ((2 : ℝ) ^ d * O.weight (m + 1 + d) i) := mul_le_mul_of_nonneg_left ih' (by norm_num)
      _ = (2 : ℝ) ^ (d + 1) * O.weight (m + (d + 1)) i := by
          rw [add_assoc, add_comm 1 d, pow_succ']
          ring

private lemma sum_neg_weight_succ_eq_half (O : OptimalAdaBoostOrbit X) (s : ℕ)
    [DecidablePred (fun i ↦ O.mistakeSign s i = -1)] :
    ∑ i ∈ Finset.univ.filter (fun i ↦ O.mistakeSign s i = -1),
      O.weight (s + 1) i = 1 / 2 := by
  let N := Finset.univ.filter (fun i : Fin O.numExamples ↦ O.mistakeSign s i = -1)
  have hedge : O.edge s = 1 - 2 * ∑ i ∈ N, O.weight s i := O.edge_eq_one_sub_two_sum_neg s
  have hsum_s : ∑ i ∈ N, O.weight s i = (1 - O.edge s) / 2 := by linarith
  have h1m : 1 - O.edge s ≠ 0 := sub_ne_zero.mpr (O.edge_lt_one' s).ne'
  have hterm : ∑ i ∈ N, O.weight (s + 1) i =
      ∑ i ∈ N, O.weight s i / (1 - O.edge s) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hneg : O.mistakeSign s i = -1 := (Finset.mem_filter.mp hi).2
    rw [O.weight_succ_eq_div s i, hneg]
    ring
  rw [hterm, ← Finset.sum_div, hsum_s, div_div, mul_comm, ← div_div, div_self h1m]

private lemma neg_half_log_one_sub_sq_le_learningCoeff (O : OptimalAdaBoostOrbit X) (k : ℕ) :
    -((1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2)) ≤ O.learningCoeff k := by
  have hr0 : 0 < O.edge k := O.edge_pos' k
  have hr1 : O.edge k < 1 := O.edge_lt_one' k
  have h1 : 0 < 1 - O.edge k ^ 2 := O.one_sub_edge_sq_pos k
  have hlog : -Real.log (1 - O.edge k ^ 2) ≤ Real.log ((1 + O.edge k) / (1 - O.edge k)) := by
    rw [← Real.log_inv, ← one_div]
    refine Real.log_le_log (one_div_pos.mpr h1) ?_
    rw [div_le_div_iff₀ h1 (by linarith)]
    nlinarith
  rw [learningCoeff_def]
  linarith

private lemma abs_neg_half_log_one_sub_sq (O : OptimalAdaBoostOrbit X) (k : ℕ) :
    |(1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2)| =
      -((1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2)) := by
  have h1 : 0 < 1 - O.edge k ^ 2 := O.one_sub_edge_sq_pos k
  have h2 : 1 - O.edge k ^ 2 < 1 := sub_lt_self 1 (sq_pos_of_pos (O.edge_pos' k))
  have hnonpos : (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by norm_num) (Real.log_nonpos h1.le h2.le)
  exact abs_of_nonpos hnonpos

private lemma summable_learningCoeff_of_bddAbove (O : OptimalAdaBoostOrbit X)
    (hBdd : BddAbove (Set.range O.normConst)) : Summable O.learningCoeff := by
  rcases hBdd with ⟨M, hM⟩
  refine summable_of_sum_range_le O.learningCoeff_nonneg (c := max M 0) fun N ↦ ?_
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    exact le_trans (hM ⟨t, (O.normConst_def t).symm⟩) (le_max_left M 0)

private lemma tendsto_normConst_of_not_bddAbove (O : OptimalAdaBoostOrbit X)
    (hnot : ¬ BddAbove (Set.range O.normConst)) : Tendsto O.normConst atTop atTop := by
  rw [bddAbove_def] at hnot
  rw [tendsto_atTop_atTop]
  push Not at hnot
  intro b
  rcases hnot b with ⟨_, ⟨t₀, rfl⟩, ht₀⟩
  exact ⟨t₀, fun t ht ↦ le_trans ht₀.le (O.normConst_strictMono.monotone ht)⟩

private lemma tendsto_normConst_of_summable (O : OptimalAdaBoostOrbit X)
    (hsum : Summable O.learningCoeff) :
    Tendsto O.normConst atTop (𝓝 (∑' k, O.learningCoeff k)) := by
  change Tendsto (fun t ↦ ∑ k ∈ Finset.range (t + 1), O.learningCoeff k) atTop
    (𝓝 (∑' k, O.learningCoeff k))
  exact hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

private lemma tendsto_ratio_of_summable_bound (O : OptimalAdaBoostOrbit X)
    (hsum : Summable O.learningCoeff) {g : ℕ → ℝ} (hg_nonneg : ∀ k, 0 ≤ g k)
    (hg_le : ∀ k, g k ≤ O.learningCoeff k) :
    Tendsto (fun t ↦ (∑ k ∈ Finset.range (t + 1), g k) / O.normConst t) atTop
      (𝓝 ((∑' k, g k) / (∑' k, O.learningCoeff k))) := by
  have hsum_g : Summable g := Summable.of_nonneg_of_le hg_nonneg hg_le hsum
  have hlim_g : Tendsto (fun t ↦ ∑ k ∈ Finset.range (t + 1), g k) atTop (𝓝 (∑' k, g k)) :=
    hsum_g.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hlim_A := O.tendsto_normConst_of_summable hsum
  have hA_pos : 0 < ∑' k, O.learningCoeff k :=
    hsum.tsum_pos O.learningCoeff_nonneg 0 (O.learningCoeff_pos 0)
  exact hlim_g.div hlim_A hA_pos.ne'

private lemma sum_range_add_Icc_eq (f : ℕ → ℝ) (t l : ℕ) :
    (∑ k ∈ Finset.range (t + 1), f k) + ∑ k ∈ Finset.Icc (t + 1) (t + l), f k =
      ∑ k ∈ Finset.range (t + l + 1), f k := by
  have hIco : Finset.Ico (t + 1) (t + l + 1) = Finset.Icc (t + 1) (t + l) := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [← hIco, Finset.sum_range_add_sum_Ico f (by omega)]

private lemma abs_sum_Icc_le_mul_of_abs_le {f : ℕ → ℝ} {amax : ℝ} (t l : ℕ)
    (hf : ∀ k, |f k| ≤ amax) :
    |∑ k ∈ Finset.Icc (t + 1) (t + l), f k| ≤ (l : ℝ) * amax := by
  calc
    |∑ k ∈ Finset.Icc (t + 1) (t + l), f k|
        ≤ ∑ k ∈ Finset.Icc (t + 1) (t + l), |f k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.Icc (t + 1) (t + l), amax := Finset.sum_le_sum fun k _ ↦ hf k
    _ = (l : ℝ) * amax := by simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]

private lemma abs_mul_sum_Icc_sub_sum_Icc_le {a b : ℕ → ℝ} {C : ℝ} {t l : ℕ}
    (h1 : |∑ k ∈ Finset.Icc (t + 1) (t + l), a k| ≤ C)
    (h2 : |∑ k ∈ Finset.Icc (t + 1) (t + l), b k| ≤ C)
    {x : ℝ} (hx : |x| ≤ 1) :
    |x * ∑ k ∈ Finset.Icc (t + 1) (t + l), a k -
      ∑ k ∈ Finset.Icc (t + 1) (t + l), b k| ≤ 2 * C := by
  calc
    |x * ∑ k ∈ Finset.Icc (t + 1) (t + l), a k -
        ∑ k ∈ Finset.Icc (t + 1) (t + l), b k|
        ≤ |x * ∑ k ∈ Finset.Icc (t + 1) (t + l), a k| +
            |∑ k ∈ Finset.Icc (t + 1) (t + l), b k| := abs_sub _ _
    _ ≤ 1 * C + C := by
        rw [abs_mul]
        exact add_le_add (mul_le_mul hx h1 (abs_nonneg _) zero_le_one) h2
    _ = 2 * C := by ring

private lemma tendsto_zero_of_abs_le_const_div_normConst (O : OptimalAdaBoostOrbit X)
    (hA : Tendsto O.normConst atTop atTop) (l : ℕ) {g : ℕ → ℝ} {C : ℝ}
    (hg : ∀ t, |g t| ≤ C / O.normConst (t + l)) :
    Tendsto g atTop (𝓝 0) := by
  have hzero : Tendsto (fun t ↦ C / O.normConst (t + l)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hA.comp (tendsto_add_atTop_nat l))
  have hzero_neg : Tendsto (fun t ↦ -(C / O.normConst (t + l))) atTop (𝓝 0) := by
    simpa using hzero.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hzero_neg hzero ?_ ?_
  · filter_upwards with t
    linarith [(abs_le.mp (hg t)).1]
  · filter_upwards with t
    exact (abs_le.mp (hg t)).2

/-- Constructive uniform edge upper bound valid for every Optimal AdaBoost orbit and every
iteration $t \in \mathbb{N}$:
$$r_t \le 1 - \frac{1}{n \cdot 2^{2n - 1}} < 1.$$ -/
theorem edge_le_one_sub_inv_card_mul_pow (O : OptimalAdaBoostOrbit X) (t : ℕ) :
    O.edge t ≤ 1 - ((O.numExamples : ℝ) * (2 : ℝ) ^ (2 * O.numExamples - 1))⁻¹ := by
  classical
  set n := O.numExamples
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr O.numExamples_pos
  have hn2 : 2 ≤ n := O.two_le_numExamples
  let ε₀ : ℝ := ((n : ℝ) * (2 : ℝ) ^ (2 * n))⁻¹
  have hε₀_pos : 0 < ε₀ := by positivity
  have h2ε₀ : 2 * ε₀ = ((n : ℝ) * (2 : ℝ) ^ (2 * n - 1))⁻¹ := by
    have hexp : (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ (2 * n - 1) * 2 := by
      have h1le : 1 ≤ 2 * n := by omega
      conv_lhs => rw [← Nat.sub_add_cancel h1le, pow_succ]
    dsimp [ε₀]
    rw [hexp]
    have hne1 : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hne2 : (2 : ℝ) ^ (2 * n - 1) ≠ 0 := by positivity
    field_simp [hne1, hne2]
  rw [← h2ε₀]
  by_contra! hgt
  let M : Finset (Fin n) := Finset.univ.filter (fun i ↦ O.mistakeSign t i = -1)
  have hedge_t : O.edge t = 1 - 2 * ∑ i ∈ M, O.weight t i := O.edge_eq_one_sub_two_sum_neg t
  have hM_sum : ∑ i ∈ M, O.weight t i < ε₀ := by linarith
  have hM_ne : M.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hM
    rw [hM, Finset.sum_empty, mul_zero, sub_zero] at hedge_t
    linarith [O.edge_lt_one' t]
  rcases hM_ne with ⟨i₀, hi₀⟩
  have hi₀_lt : O.weight t i₀ < ε₀ := by
    have hle : O.weight t i₀ ≤ ∑ i ∈ M, O.weight t i :=
      Finset.single_le_sum (fun j _ ↦ O.weight_nonneg t j) hi₀
    linarith
  have hone_sub_lt : ∀ s < t, 1 - O.edge s < (2 : ℝ) ^ (t - s + 1) * ε₀ := by
    intro s hst
    have hopt := O.edge_optimal s (O.selectedHyp_mem t)
    have hedge_ht : (∑ i : Fin n,
          O.weight s i * Papers.arxiv_2210_07808.mistakeSign O.labels (O.selectedHyp t)
            O.features i) = 1 - 2 * ∑ i ∈ M, O.weight s i :=
      O.edge_eq_one_sub_two_sum_neg_hyp s (O.selectedHyp t)
    have hle_sum : ∑ i ∈ M, O.weight s i ≤ (2 : ℝ) ^ (t - s) * ∑ i ∈ M, O.weight t i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hw := O.weight_le_pow_mul_weight_add s (t - s) i
      rwa [Nat.add_sub_cancel' hst.le] at hw
    have hmul : (2 : ℝ) ^ (t - s) * ∑ i ∈ M, O.weight t i < (2 : ℝ) ^ (t - s) * ε₀ :=
      mul_lt_mul_of_pos_left hM_sum (by positivity)
    have hpow : 2 * ((2 : ℝ) ^ (t - s) * ε₀) = (2 : ℝ) ^ (t - s + 1) * ε₀ := by
      rw [pow_succ']
      ring
    linarith
  let Z : ℕ → Finset (Fin n) :=
    fun k ↦ Finset.univ.filter (fun i ↦ O.weight (t - k) i < (2 : ℝ) ^ (2 * k) * ε₀)
  have hZ_card : ∀ k : ℕ, k ≤ min t n → k + 1 ≤ (Z k).card := by
    intro k
    induction k with
    | zero =>
      intro _
      have hi₀Z : i₀ ∈ Z 0 := by simp [Z, hi₀_lt]
      exact Finset.card_pos.mpr ⟨i₀, hi₀Z⟩
    | succ k ih =>
      intro hk
      have hk_le : k ≤ min t n := le_trans (Nat.le_succ k) hk
      have hcard_k : k + 1 ≤ (Z k).card := ih hk_le
      have hk_lt_t : k + 1 ≤ t := le_trans hk (min_le_left t n)
      have hk_lt_n : k + 1 ≤ n := le_trans hk (min_le_right t n)
      set s := t - (k + 1)
      have hst : s < t := Nat.sub_lt (by omega) (by omega)
      have hs1 : s + 1 = t - k := by omega
      have hts : t - s = k + 1 := by omega
      have hsub : Z k ⊆ Z (k + 1) := by
        intro i hi
        have hlt_k : O.weight (s + 1) i < (2 : ℝ) ^ (2 * k) * ε₀ := by
          simpa [Z, hs1] using (Finset.mem_filter.mp hi).2
        have hstep := O.weight_le_two_mul_weight_succ s i
        have hpow : 2 * ((2 : ℝ) ^ (2 * k) * ε₀) ≤ (2 : ℝ) ^ (2 * (k + 1)) * ε₀ := by
          have hpow2 : (2 : ℝ) ^ (2 * k + 1) ≤ (2 : ℝ) ^ (2 * k + 2) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          calc
            2 * ((2 : ℝ) ^ (2 * k) * ε₀) = (2 : ℝ) ^ (2 * k + 1) * ε₀ := by
              rw [pow_succ']
              ring
            _ ≤ (2 : ℝ) ^ (2 * k + 2) * ε₀ := mul_le_mul_of_nonneg_right hpow2 hε₀_pos.le
            _ = (2 : ℝ) ^ (2 * (k + 1)) * ε₀ := by ring_nf
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
        change O.weight s i < (2 : ℝ) ^ (2 * (k + 1)) * ε₀
        linarith
      let N := Finset.univ.filter (fun i : Fin n ↦ O.mistakeSign s i = -1)
      have hN_not_sub : ¬ N ⊆ Z k := by
        intro hNZ
        have hhalf : (1 / 2 : ℝ) = ∑ i ∈ N, O.weight (s + 1) i :=
          (O.sum_neg_weight_succ_eq_half s).symm
        have hle_Z : ∑ i ∈ N, O.weight (s + 1) i ≤ ∑ i ∈ Z k, O.weight (s + 1) i :=
          Finset.sum_le_sum_of_subset_of_nonneg hNZ (fun i _ _ ↦ O.weight_nonneg (s + 1) i)
        have hZ_ne : (Z k).Nonempty := Finset.card_pos.mp (by omega)
        have hlt_Z : ∑ i ∈ Z k, O.weight (s + 1) i <
            ∑ _ ∈ Z k, ((2 : ℝ) ^ (2 * k) * ε₀) := by
          refine Finset.sum_lt_sum_of_nonempty hZ_ne fun i hi ↦ ?_
          simpa [Z, hs1] using (Finset.mem_filter.mp hi).2
        have hcard_le : ((Z k).card : ℝ) ≤ n := by
          exact_mod_cast (Z k).card_le_univ.trans_eq (Fintype.card_fin n)
        have hpow_le : (2 : ℝ) ^ (2 * k) ≤ (2 : ℝ) ^ (2 * n - 2) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hbound : ∑ _ ∈ Z k, ((2 : ℝ) ^ (2 * k) * ε₀) ≤ 1 / 4 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hmul1 : ((Z k).card : ℝ) * ((2 : ℝ) ^ (2 * k) * ε₀) ≤
              (n : ℝ) * ((2 : ℝ) ^ (2 * n - 2) * ε₀) := by
            refine mul_le_mul hcard_le
              (mul_le_mul_of_nonneg_right hpow_le hε₀_pos.le)
              (by positivity) hn_pos.le
          have hexp2 : (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ (2 * n - 2) * 4 := by
            have h2le : 2 ≤ 2 * n := by omega
            conv_lhs => rw [← Nat.sub_add_cancel h2le, pow_add]
            norm_num
          have heq4 : (n : ℝ) * ((2 : ℝ) ^ (2 * n - 2) * ε₀) = 1 / 4 := by
            dsimp [ε₀]
            rw [hexp2]
            have hne1 : (n : ℝ) ≠ 0 := hn_pos.ne'
            have hne2 : (2 : ℝ) ^ (2 * n - 2) ≠ 0 := by positivity
            field_simp [hne1, hne2]
          linarith
        linarith
      rw [Finset.not_subset] at hN_not_sub
      rcases hN_not_sub with ⟨j, hjN, hjZk⟩
      have hj_neg : O.mistakeSign s j = -1 := (Finset.mem_filter.mp hjN).2
      have h1m_pos : 0 < 1 - O.edge s := sub_pos.mpr (O.edge_lt_one' s)
      have hw_sj : O.weight s j = (1 - O.edge s) * O.weight (s + 1) j := by
        have hsucc := O.weight_succ_eq_div s j
        rw [hj_neg] at hsucc
        have hdiv : O.weight (s + 1) j = O.weight s j / (1 - O.edge s) := by
          simpa [sub_eq_add_neg, neg_one_mul] using hsucc
        rw [hdiv, mul_div_cancel₀ _ h1m_pos.ne']
      have hw_sj_le : O.weight s j ≤ 1 - O.edge s := by
        calc
          O.weight s j = (1 - O.edge s) * O.weight (s + 1) j := hw_sj
          _ ≤ (1 - O.edge s) * 1 := mul_le_mul_of_nonneg_left (O.weight_le_one (s + 1) j) h1m_pos.le
          _ = 1 - O.edge s := mul_one _
      have h1m_lt := hone_sub_lt s hst
      have hpow_le : (2 : ℝ) ^ (t - s + 1) ≤ (2 : ℝ) ^ (2 * (k + 1)) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hjZk1 : j ∈ Z (k + 1) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
        change O.weight s j < (2 : ℝ) ^ (2 * (k + 1)) * ε₀
        have hmul_le : (2 : ℝ) ^ (t - s + 1) * ε₀ ≤ (2 : ℝ) ^ (2 * (k + 1)) * ε₀ :=
          mul_le_mul_of_nonneg_right hpow_le hε₀_pos.le
        linarith
      have hcard_lt : (Z k).card < (Z (k + 1)).card :=
        Finset.card_lt_card (Finset.ssubset_iff_of_subset hsub |>.mpr ⟨j, hjZk1, hjZk⟩)
      omega
  by_cases htn : n ≤ t
  · have hmin : min t n = n := min_eq_right htn
    have hcard := hZ_card n hmin.ge
    have huniv : (Z n).card ≤ n := (Z n).card_le_univ.trans_eq (Fintype.card_fin n)
    omega
  · push Not at htn
    have hmin : min t n = t := min_eq_left htn.le
    have hcard := hZ_card t hmin.ge
    have hne : (Z t).Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨i, hi⟩
    have hlt0 : O.weight 0 i < (2 : ℝ) ^ (2 * t) * ε₀ := by
      simpa [Z] using (Finset.mem_filter.mp hi).2
    have hw0 : O.weight 0 i = (n : ℝ)⁻¹ := O.weight_zero i
    have hpow_le : (2 : ℝ) ^ (2 * t) ≤ (2 : ℝ) ^ (2 * n - 2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hexp2 : (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ (2 * n - 2) * 4 := by
      have h2le : 2 ≤ 2 * n := by omega
      conv_lhs => rw [← Nat.sub_add_cancel h2le, pow_add]
      norm_num
    have hbound : (2 : ℝ) ^ (2 * t) * ε₀ ≤ (4 * (n : ℝ))⁻¹ := by
      have hmul1 : (2 : ℝ) ^ (2 * t) * ε₀ ≤ (2 : ℝ) ^ (2 * n - 2) * ε₀ :=
        mul_le_mul_of_nonneg_right hpow_le hε₀_pos.le
      have heq : (2 : ℝ) ^ (2 * n - 2) * ε₀ = (4 * (n : ℝ))⁻¹ := by
        dsimp [ε₀]
        rw [hexp2]
        have hne1 : (n : ℝ) ≠ 0 := hn_pos.ne'
        have hne2 : (2 : ℝ) ^ (2 * n - 2) ≠ 0 := by positivity
        field_simp [hne1, hne2]
      linarith
    have hlt_inv : (n : ℝ)⁻¹ < (4 * (n : ℝ))⁻¹ := by linarith
    rw [inv_lt_inv₀ hn_pos (by positivity)] at hlt_inv
    linarith

/-- Uniform edge upper bound: for every Optimal AdaBoost orbit, there exists $r_{\max} < 1$
such that $r_t \le r_{\max}$ for all $t \in \mathbb{N}$. -/
theorem exists_edge_le_lt_one (O : OptimalAdaBoostOrbit X) :
    ∃ rmax < 1, ∀ t : ℕ, O.edge t ≤ rmax := by
  refine ⟨1 - ((O.numExamples : ℝ) * (2 : ℝ) ^ (2 * O.numExamples - 1))⁻¹, ?_,
    O.edge_le_one_sub_inv_card_mul_pow⟩
  have hn_pos : (0 : ℝ) < O.numExamples := Nat.cast_pos.mpr O.numExamples_pos
  have hpos : 0 < ((O.numExamples : ℝ) * (2 : ℝ) ^ (2 * O.numExamples - 1))⁻¹ := by positivity
  linarith

/-- Uniform learning-coefficient upper bound: for every Optimal AdaBoost orbit, there exists
$\alpha_{\max} > 0$ such that $\alpha_t \le \alpha_{\max}$ for all $t \in \mathbb{N}$
(`main.tex:322–323`). -/
theorem exists_learningCoeff_le (O : OptimalAdaBoostOrbit X) :
    ∃ amax : ℝ, 0 < amax ∧ ∀ t : ℕ, O.learningCoeff t ≤ amax := by
  rcases O.exists_edge_le_lt_one with ⟨rmax, hrmax_lt, hrmax_le⟩
  have hrmax_pos : 0 < rmax := lt_of_lt_of_le (O.edge_pos' 0) (hrmax_le 0)
  have h1m_pos : 0 < 1 - rmax := sub_pos.mpr hrmax_lt
  have hgt1 : 1 < (1 + rmax) / (1 - rmax) := by
    rw [one_lt_div h1m_pos]
    linarith
  refine ⟨(1 / 2 : ℝ) * Real.log ((1 + rmax) / (1 - rmax)),
    mul_pos (by norm_num) (Real.log_pos hgt1), fun t ↦ ?_⟩
  have hrt_pos : 0 < O.edge t := O.edge_pos' t
  have hrt_lt : O.edge t < 1 := O.edge_lt_one' t
  have hratio_pos : 0 < (1 + O.edge t) / (1 - O.edge t) :=
    div_pos (by linarith) (by linarith)
  have hratio_le : (1 + O.edge t) / (1 - O.edge t) ≤ (1 + rmax) / (1 - rmax) := by
    rw [div_le_div_iff₀ (by linarith) h1m_pos]
    nlinarith [hrmax_le t]
  rw [learningCoeff_def]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hratio_pos hratio_le) (by norm_num)

/-- Exact fixed-lag difference identity for normalized margins (`main.tex:300–319`):
$$\overline{\mathrm{mar}}_{t,i} - \overline{\mathrm{mar}}_{t+l,i} =
  \frac{\overline{\mathrm{mar}}_{t,i} \sum_{k=t+1}^{t+l} \alpha_k}{A_{t+l}} -
  \frac{\sum_{k=t+1}^{t+l} \eta_{k,i} \alpha_k}{A_{t+l}}.$$ -/
theorem normMargin_sub_normMargin_add (O : OptimalAdaBoostOrbit X) (t l : ℕ)
    (i : Fin O.numExamples) :
    O.normMargin t i - O.normMargin (t + l) i =
      (O.normMargin t i * ∑ k ∈ Finset.Icc (t + 1) (t + l), O.learningCoeff k -
        ∑ k ∈ Finset.Icc (t + 1) (t + l), O.mistakeSign k i * O.learningCoeff k) /
          O.normConst (t + l) := by
  have hAt : 0 < O.normConst t := O.normConst_pos t
  have hAtl : 0 < O.normConst (t + l) := O.normConst_pos (t + l)
  have hA_split : O.normConst (t + l) =
      O.normConst t + ∑ k ∈ Finset.Icc (t + 1) (t + l), O.learningCoeff k := by
    simpa [normConst_def] using (sum_range_add_Icc_eq O.learningCoeff t l).symm
  have hmar_split : O.margin (t + l) i =
      O.margin t i + ∑ k ∈ Finset.Icc (t + 1) (t + l), O.mistakeSign k i * O.learningCoeff k := by
    simpa [margin_eq_sum_mistakeSign_mul_learningCoeff] using
      (sum_range_add_Icc_eq (fun k ↦ O.mistakeSign k i * O.learningCoeff k) t l).symm
  rw [normMargin_def, normMargin_def, hmar_split]
  have hmar_t : O.margin t i = O.normMargin t i * O.normConst t := by
    rw [normMargin_def, div_mul_cancel₀ _ hAt.ne']
  have hsum_ne : O.normConst t + ∑ k ∈ Finset.Icc (t + 1) (t + l), O.learningCoeff k ≠ 0 :=
    hA_split ▸ hAtl.ne'
  rw [hmar_t, hA_split]
  field_simp [hsum_ne]
  ring

/-- Explicit $O(l / A_{t+l})$ uniform fixed-lag bound on
$|\overline{\mathrm{mar}}_{t,i} - \overline{\mathrm{mar}}_{t+l,i}|$. -/
theorem abs_normMargin_sub_normMargin_add_le (O : OptimalAdaBoostOrbit X)
    {amax : ℝ} (hamax : ∀ k, O.learningCoeff k ≤ amax) (t l : ℕ)
    (i : Fin O.numExamples) :
    |O.normMargin t i - O.normMargin (t + l) i| ≤ 2 * (l : ℝ) * amax / O.normConst (t + l) := by
  have hAtl : 0 < O.normConst (t + l) := O.normConst_pos (t + l)
  rw [O.normMargin_sub_normMargin_add t l i, abs_div, abs_of_pos hAtl]
  refine div_le_div_of_nonneg_right ?_ hAtl.le
  have h1 : |∑ k ∈ Finset.Icc (t + 1) (t + l), O.learningCoeff k| ≤ (l : ℝ) * amax :=
    abs_sum_Icc_le_mul_of_abs_le t l fun k ↦ by
      rw [abs_of_pos (O.learningCoeff_pos k)]; exact hamax k
  have h2 : |∑ k ∈ Finset.Icc (t + 1) (t + l), O.mistakeSign k i * O.learningCoeff k| ≤
      (l : ℝ) * amax :=
    abs_sum_Icc_le_mul_of_abs_le t l fun k ↦ by
      rw [abs_mul, O.abs_mistakeSign k i, one_mul, abs_of_pos (O.learningCoeff_pos k)]
      exact hamax k
  simpa [mul_assoc] using abs_mul_sum_Icc_sub_sum_Icc_le h1 h2 (O.abs_normMargin_le_one t i)

/-- Fixed-lag vanishing of normalized margins when $A_t \to \infty$ (`main.tex:324`):
for every $i \in [n]$ and $l \in \mathbb{N}$,
$$\lim_{t \to \infty} (\overline{\mathrm{mar}}_{t,i} - \overline{\mathrm{mar}}_{t+l,i}) = 0.$$ -/
theorem tendsto_normMargin_sub_normMargin_add_of_tendsto (O : OptimalAdaBoostOrbit X)
    (hA : Tendsto O.normConst atTop atTop) (l : ℕ) (i : Fin O.numExamples) :
    Tendsto (fun t ↦ O.normMargin t i - O.normMargin (t + l) i) atTop (𝓝 0) := by
  rcases O.exists_learningCoeff_le with ⟨amax, _, hamax⟩
  exact O.tendsto_zero_of_abs_le_const_div_normConst hA l
    fun t ↦ O.abs_normMargin_sub_normMargin_add_le hamax t l i

/-- Convergence of all normalized margins when $A_t$ is bounded above (`BddAbove`). -/
theorem tendsto_normMargin_of_bddAbove (O : OptimalAdaBoostOrbit X)
    (hBdd : BddAbove (Set.range O.normConst)) (i : Fin O.numExamples) :
    ∃ L : ℝ, Tendsto (fun t ↦ O.normMargin t i) atTop (𝓝 L) := by
  have hsum := O.summable_learningCoeff_of_bddAbove hBdd
  have hsum_mar : Summable (fun k ↦ O.mistakeSign k i * O.learningCoeff k) := by
    refine Summable.of_norm_bounded hsum fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, O.abs_mistakeSign k i, one_mul,
      abs_of_pos (O.learningCoeff_pos k)]
  have hlim_mar : Tendsto (fun t ↦ O.margin t i) atTop
      (𝓝 (∑' k, O.mistakeSign k i * O.learningCoeff k)) := by
    simp_rw [O.margin_eq_sum_mistakeSign_mul_learningCoeff]
    exact hsum_mar.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hlim_A := O.tendsto_normConst_of_summable hsum
  have hA_pos : 0 < ∑' k, O.learningCoeff k :=
    hsum.tsum_pos O.learningCoeff_nonneg 0 (O.learningCoeff_pos 0)
  exact ⟨_, hlim_mar.div hlim_A hA_pos.ne'⟩

/-- Unconditional fixed-lag vanishing of normalized margins across all Optimal AdaBoost orbits:
for every $i \in [n]$ and $l \in \mathbb{N}$,
$$\lim_{t \to \infty} (\overline{\mathrm{mar}}_{t,i} - \overline{\mathrm{mar}}_{t+l,i}) = 0.$$ -/
theorem tendsto_normMargin_sub_normMargin_add (O : OptimalAdaBoostOrbit X) (l : ℕ)
    (i : Fin O.numExamples) :
    Tendsto (fun t ↦ O.normMargin t i - O.normMargin (t + l) i) atTop (𝓝 0) := by
  by_cases hBdd : BddAbove (Set.range O.normConst)
  · rcases O.tendsto_normMargin_of_bddAbove hBdd i with ⟨L, hL⟩
    simpa using hL.sub (hL.comp (tendsto_add_atTop_nat l))
  · exact O.tendsto_normMargin_sub_normMargin_add_of_tendsto
      (O.tendsto_normConst_of_not_bddAbove hBdd) l i

/-- Convergence of expected normalized margins when $A_t$ is bounded above (`BddAbove`). -/
theorem tendsto_expectedNormMargin_of_bddAbove (O : OptimalAdaBoostOrbit X)
    (hBdd : BddAbove (Set.range O.normConst)) :
    ∃ L : ℝ, Tendsto O.expectedNormMargin atTop (𝓝 L) := by
  have hsum_A := O.summable_learningCoeff_of_bddAbove hBdd
  have hA_lim := O.tendsto_normConst_of_summable hsum_A
  have hsum_kl : Summable (fun k ↦ (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2)) := by
    refine Summable.of_norm_bounded hsum_A fun k ↦ ?_
    rw [Real.norm_eq_abs, O.abs_neg_half_log_one_sub_sq k]
    exact O.neg_half_log_one_sub_sq_le_learningCoeff k
  have hkl_lim : Tendsto (fun t ↦
      ∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2))
      atTop (𝓝 (∑' k, (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2))) :=
    hsum_kl.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hterm_lim : ∀ i : Fin O.numExamples,
      ∃ Lᵢ : ℝ, Tendsto (fun t ↦ O.weight (t + 1) i * O.normMargin t i) atTop (𝓝 Lᵢ) := by
    intro i
    rcases O.tendsto_normMargin_of_bddAbove hBdd i with ⟨Mi, hMi⟩
    have hmar_lim : Tendsto (fun t ↦ O.margin t i) atTop
        (𝓝 (Mi * ∑' k, O.learningCoeff k)) := by
      have heq : (fun t ↦ O.margin t i) = fun t ↦ O.normMargin t i * O.normConst t := by
        ext t
        rw [normMargin_def, div_mul_cancel₀ _ (O.normConst_pos t).ne']
      rw [heq]
      exact hMi.mul hA_lim
    have hlogw_lim : Tendsto (fun t ↦ -Real.log (O.weight (t + 1) i)) atTop
        (𝓝 (Real.log O.numExamples + (Mi * ∑' k, O.learningCoeff k) +
          ∑' k, (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2))) := by
      simp_rw [O.neg_log_weight_succ_eq_half_log]
      exact (tendsto_const_nhds.add hmar_lim).add hkl_lim
    have hw_lim : Tendsto (fun t ↦ O.weight (t + 1) i) atTop
        (𝓝 (Real.exp (-(Real.log O.numExamples + (Mi * ∑' k, O.learningCoeff k) +
          ∑' k, (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2))))) := by
      have heq : (fun t ↦ O.weight (t + 1) i) =
          fun t ↦ Real.exp (-(-Real.log (O.weight (t + 1) i))) := by
        ext t
        rw [neg_neg, Real.exp_log (O.weight_pos (t + 1) i)]
      rw [heq]
      exact Real.continuous_exp.continuousAt.tendsto.comp hlogw_lim.neg
    exact ⟨_, hw_lim.mul hMi⟩
  choose L hL using hterm_lim
  refine ⟨∑ i, L i, ?_⟩
  change Tendsto (fun t ↦ O.expectedNormMargin t) atTop (𝓝 (∑ i, L i))
  simp_rw [expectedNormMargin_def]
  exact tendsto_sum_of_forall_tendsto Finset.univ
    (fun i t ↦ O.weight (t + 1) i * O.normMargin t i) L fun i _ ↦ hL i

/-- Fixed-lag vanishing for expected normalized margins (`main.tex:327–332`): for every
$l \in \mathbb{N}$,
$$\lim_{t \to \infty} \left(\mathbb{E}_{\vec{w}_{t+1}}[\overline{\mathrm{mar}}_t] -
  \mathbb{E}_{\vec{w}_{t+l+1}}[\overline{\mathrm{mar}}_{t+l}]\right) = 0.$$ -/
theorem tendsto_expectedNormMargin_sub_expectedNormMargin_add (O : OptimalAdaBoostOrbit X)
    (l : ℕ) :
    Tendsto (fun t ↦ O.expectedNormMargin t - O.expectedNormMargin (t + l)) atTop (𝓝 0) := by
  by_cases hBdd : BddAbove (Set.range O.normConst)
  · rcases O.tendsto_expectedNormMargin_of_bddAbove hBdd with ⟨L, hL⟩
    simpa using hL.sub (hL.comp (tendsto_add_atTop_nat l))
  · have hA : Tendsto O.normConst atTop atTop := O.tendsto_normConst_of_not_bddAbove hBdd
    let kl : ℕ → ℝ := fun t ↦
      -(O.normConst t)⁻¹ * ∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2)
    have hdiff1 := O.tendsto_expectedNormMargin_sub_neg_inv_normConst_sum_halfLog hA
    have hdiff2 := hdiff1.comp (tendsto_add_atTop_nat l)
    rcases O.exists_learningCoeff_le with ⟨amax, _, hamax⟩
    have habs_kl : ∀ t : ℕ, |kl t| ≤ 1 := by
      intro t
      have hAt : 0 < O.normConst t := O.normConst_pos t
      have hsum_nn :
          0 ≤ -∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2) := by
        rw [neg_nonneg]
        exact Finset.sum_nonpos fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos (by norm_num)
          (Real.log_nonpos (O.one_sub_edge_sq_pos k).le (sub_le_self 1 (sq_nonneg _)))
      have hsum_le : -∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2) ≤
          O.normConst t := by
        rw [← Finset.sum_neg_distrib, normConst_def]
        exact Finset.sum_le_sum fun k _ ↦ O.neg_half_log_one_sub_sq_le_learningCoeff k
      have hkl_eq : kl t =
          (-∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2)) /
            O.normConst t := by
        dsimp [kl]
        ring
      rw [hkl_eq, abs_of_nonneg (div_nonneg hsum_nn hAt.le), div_le_one hAt]
      exact hsum_le
    have hkl_diff_eq : ∀ t : ℕ, kl t - kl (t + l) =
        (kl t * ∑ k ∈ Finset.Icc (t + 1) (t + l), O.learningCoeff k -
          ∑ k ∈ Finset.Icc (t + 1) (t + l),
            -((1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2))) /
            O.normConst (t + l) := by
      intro t
      have hAt : 0 < O.normConst t := O.normConst_pos t
      have hAtl_pos : 0 < O.normConst (t + l) := O.normConst_pos (t + l)
      set s₁ := ∑ k ∈ Finset.Icc (t + 1) (t + l), O.learningCoeff k
      set s₂ := ∑ k ∈ Finset.Icc (t + 1) (t + l), (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2)
      have hA_split : O.normConst (t + l) = O.normConst t + s₁ := by
        simpa [normConst_def, s₁] using (sum_range_add_Icc_eq O.learningCoeff t l).symm
      have hkl_split : ∑ k ∈ Finset.range (t + l + 1),
            (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2) =
          (∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2)) + s₂ :=
        (sum_range_add_Icc_eq (fun k ↦ (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2)) t l).symm
      have hsum_t : ∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2) =
          -kl t * O.normConst t := by
        dsimp [kl]
        field_simp [hAt.ne']
      have hsum_ne : O.normConst t + s₁ ≠ 0 := hA_split ▸ hAtl_pos.ne'
      rw [Finset.sum_neg_distrib]
      change -(O.normConst t)⁻¹ *
          (∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2)) -
        -(O.normConst (t + l))⁻¹ *
          (∑ k ∈ Finset.range (t + l + 1), (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2)) =
        (kl t * s₁ - (-s₂)) / O.normConst (t + l)
      rw [hkl_split, hsum_t, hA_split]
      field_simp [hAt.ne', hsum_ne]
      ring
    have habs_diff : ∀ t : ℕ, |kl t - kl (t + l)| ≤ 2 * (l : ℝ) * amax / O.normConst (t + l) := by
      intro t
      have hAtl_pos : 0 < O.normConst (t + l) := O.normConst_pos (t + l)
      rw [hkl_diff_eq t, abs_div, abs_of_pos hAtl_pos]
      refine div_le_div_of_nonneg_right ?_ hAtl_pos.le
      have h1 : |∑ k ∈ Finset.Icc (t + 1) (t + l), O.learningCoeff k| ≤ (l : ℝ) * amax :=
        abs_sum_Icc_le_mul_of_abs_le t l fun k ↦ by
          rw [abs_of_pos (O.learningCoeff_pos k)]; exact hamax k
      have h2 : |∑ k ∈ Finset.Icc (t + 1) (t + l),
            -((1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2))| ≤ (l : ℝ) * amax :=
        abs_sum_Icc_le_mul_of_abs_le t l fun k ↦ by
          rw [abs_neg, O.abs_neg_half_log_one_sub_sq k]
          exact O.neg_half_log_one_sub_sq_le_learningCoeff k |>.trans (hamax k)
      simpa [mul_assoc] using abs_mul_sum_Icc_sub_sum_Icc_le h1 h2 (habs_kl t)
    have hkl_diff : Tendsto (fun t ↦ kl t - kl (t + l)) atTop (𝓝 0) :=
      O.tendsto_zero_of_abs_le_const_div_normConst hA l habs_diff
    have hcomb : (fun t ↦ O.expectedNormMargin t - O.expectedNormMargin (t + l)) =
        fun t ↦ (O.expectedNormMargin t - kl t) + (kl t - kl (t + l)) -
          (O.expectedNormMargin (t + l) - kl (t + l)) := by
      ext t; ring
    rw [hcomb]
    simpa [kl] using (hdiff1.add hkl_diff).sub hdiff2

end OptimalAdaBoostOrbit

/-- General $\omega$-limit interval theorem for bounded sequences with vanishing fixed-lag
differences (`main.tex:299`): if $f : \mathbb{N} \to \mathbb{R}$ is bounded and
$\lim_{t \to \infty} (f(t) - f(t + l)) = 0$ for every $l \in \mathbb{N}$, then every point
$c \in [\liminf_{t \to \infty} f(t), \limsup_{t \to \infty} f(t)]$ is a cluster point of $f$
as $t \to \infty$. -/
theorem omegaLimit_eq_Icc_of_tendsto_sub_add {f : ℕ → ℝ} (hbdd : ∃ C, ∀ t, |f t| ≤ C)
    (hlag : ∀ l : ℕ, Tendsto (fun t ↦ f t - f (t + l)) atTop (𝓝 0)) :
    ∀ c ∈ Set.Icc (Filter.liminf f atTop) (Filter.limsup f atTop), MapClusterPt c atTop f := by
  rcases hbdd with ⟨C, hC⟩
  have hu_le : atTop.IsBoundedUnder (· ≤ ·) f :=
    ⟨C, eventually_atTop.mpr ⟨0, fun t _ ↦ (abs_le.mp (hC t)).2⟩⟩
  have hu_ge : atTop.IsBoundedUnder (· ≥ ·) f :=
    ⟨-C, eventually_atTop.mpr ⟨0, fun t _ ↦ (abs_le.mp (hC t)).1⟩⟩
  have hcob_le : atTop.IsCoboundedUnder (· ≤ ·) f := hu_ge.isCoboundedUnder_le
  have hcob_ge : atTop.IsCoboundedUnder (· ≥ ·) f := hu_le.isCoboundedUnder_ge
  set a := Filter.liminf f atTop
  set b := Filter.limsup f atTop
  rintro c ⟨hac, hcb⟩
  rw [mapClusterPt_iff_frequently]
  intro U hU
  rcases Metric.mem_nhds_iff.mp hU with ⟨ε, hε, hball⟩
  rw [Filter.frequently_atTop]
  intro N
  have hev_low : ∀ᶠ t in atTop, a - ε / 2 < f t :=
    eventually_lt_of_lt_liminf (by linarith : a - ε / 2 < Filter.liminf f atTop) hu_ge
  have hev_high : ∀ᶠ t in atTop, f t < b + ε / 2 :=
    eventually_lt_of_limsup_lt (by linarith : Filter.limsup f atTop < b + ε / 2) hu_le
  have hev_step : ∀ᶠ t in atTop, |f t - f (t + 1)| < ε := by
    simpa [Metric.mem_ball, Real.dist_eq] using (hlag 1).eventually (Metric.ball_mem_nhds 0 hε)
  rcases eventually_atTop.mp ((hev_low.and hev_high).and hev_step) with ⟨N₁, hN₁⟩
  set M := max N N₁
  by_cases hca : c - a < ε / 2
  · have hfreq := frequently_lt_of_liminf_lt hcob_ge (by linarith : Filter.liminf f atTop < c + ε)
    rcases (Filter.frequently_atTop.mp hfreq) M with ⟨t, htM, hft⟩
    have htN₁ : N₁ ≤ t := le_trans (le_max_right N N₁) htM
    have hlow : a - ε / 2 < f t := (hN₁ t htN₁).1.1
    refine ⟨t, le_trans (le_max_left N N₁) htM, hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  · by_cases hbc : b - c < ε / 2
    · have hfreq := frequently_lt_of_lt_limsup hcob_le (by linarith : c - ε < Filter.limsup f atTop)
      rcases (Filter.frequently_atTop.mp hfreq) M with ⟨t, htM, hft⟩
      have htN₁ : N₁ ≤ t := le_trans (le_max_right N N₁) htM
      have hhigh : f t < b + ε / 2 := (hN₁ t htN₁).1.2
      refine ⟨t, le_trans (le_max_left N N₁) htM, hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    · have hac_lt : a < c := by linarith
      have hcb_lt : c < b := by linarith
      have hfreq1 := frequently_lt_of_liminf_lt hcob_ge hac_lt
      rcases (Filter.frequently_atTop.mp hfreq1) M with ⟨t₁, ht₁M, hft₁⟩
      have hfreq2 := frequently_lt_of_lt_limsup hcob_le hcb_lt
      rcases (Filter.frequently_atTop.mp hfreq2) t₁ with ⟨t₂, ht₁₂, hft₂⟩
      classical
      let S := (Finset.Icc t₁ t₂).filter (fun t ↦ f t ≤ c)
      have ht₁S : t₁ ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨le_rfl, ht₁₂⟩, hft₁.le⟩
      have hSne : S.Nonempty := ⟨t₁, ht₁S⟩
      set t₀ := S.max' hSne
      have ht₀S : t₀ ∈ S := Finset.max'_mem S hSne
      have ht₀Icc : t₀ ∈ Finset.Icc t₁ t₂ := (Finset.mem_filter.mp ht₀S).1
      have ht₁t₀ : t₁ ≤ t₀ := (Finset.mem_Icc.mp ht₀Icc).1
      have ht₀t₂ : t₀ ≤ t₂ := (Finset.mem_Icc.mp ht₀Icc).2
      have hft₀_le : f t₀ ≤ c := (Finset.mem_filter.mp ht₀S).2
      have ht₀_lt : t₀ < t₂ := by
        rcases eq_or_lt_of_le ht₀t₂ with heq | hlt
        · rw [heq] at hft₀_le
          linarith
        · exact hlt
      have ht₀1_not : t₀ + 1 ∉ S := fun hmem ↦ by
        have hle : t₀ + 1 ≤ t₀ := Finset.le_max' S (t₀ + 1) hmem
        omega
      have hc_lt_ft₀1 : c < f (t₀ + 1) := by
        by_contra! hle
        exact ht₀1_not (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hle⟩)
      have ht₀N₁ : N₁ ≤ t₀ := le_trans (le_max_right N N₁) (le_trans ht₁M ht₁t₀)
      have hstep : |f t₀ - f (t₀ + 1)| < ε := (hN₁ t₀ ht₀N₁).2
      refine ⟨t₀, le_trans (le_max_left N N₁) (le_trans ht₁M ht₁t₀), hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      rcases abs_lt.mp hstep with ⟨hs1, hs2⟩
      constructor <;> linarith

/-- Equivalence between convergence and $\liminf f = \limsup f$ for bounded sequences. -/
theorem tendsto_iff_liminf_eq_limsup {f : ℕ → ℝ} (hbdd : ∃ C, ∀ t, |f t| ≤ C) :
    (∃ L : ℝ, Tendsto f atTop (𝓝 L)) ↔ Filter.liminf f atTop = Filter.limsup f atTop := by
  rcases hbdd with ⟨C, hC⟩
  have hu_le : atTop.IsBoundedUnder (· ≤ ·) f :=
    ⟨C, eventually_atTop.mpr ⟨0, fun t _ ↦ (abs_le.mp (hC t)).2⟩⟩
  have hu_ge : atTop.IsBoundedUnder (· ≥ ·) f :=
    ⟨-C, eventually_atTop.mpr ⟨0, fun t _ ↦ (abs_le.mp (hC t)).1⟩⟩
  constructor
  · rintro ⟨L, hL⟩
    rw [hL.liminf_eq, hL.limsup_eq]
  · intro heq
    exact ⟨Filter.limsup f atTop, tendsto_of_liminf_eq_limsup heq rfl hu_le hu_ge⟩

namespace OptimalAdaBoostOrbit

variable {X : Type*}

/-- Finite set $\mathcal{C}$ of labeling dichotomies induced by $\mathcal{H}$ on the training set
(`main.tex:335`):
$$\mathcal{C} = \{\langle h(x_i) \rangle_{i=0}^{n-1} : h \in \mathcal{H}\}.$$ -/
def dichotomies (O : OptimalAdaBoostOrbit X) :
    Set (Fin O.numExamples → Bool) :=
  {μ | ∃ h ∈ O.hypotheses, (fun i ↦ h (O.features i)) = μ}

/-- Unfolding lemma for `OptimalAdaBoostOrbit.dichotomies`. -/
lemma mem_dichotomies_iff (O : OptimalAdaBoostOrbit X) (μ : Fin O.numExamples → Bool) :
    μ ∈ O.dichotomies ↔ ∃ h ∈ O.hypotheses, (fun i ↦ h (O.features i)) = μ := Iff.rfl

/-- Unnormalized cumulative weight $\sum_{k \in K_{\mu, t}} \alpha_k$ assigned to dichotomy
$\mu$ up to iteration $t$ (`main.tex:336–337`). -/
noncomputable def dichotomyWeightSum (O : OptimalAdaBoostOrbit X) (t : ℕ)
    (μ : Fin O.numExamples → Bool) : ℝ :=
  ∑ k ∈ Finset.range (t + 1),
    if (fun i ↦ O.selectedHyp k (O.features i)) = μ then O.learningCoeff k else 0

/-- Unfolding lemma for `OptimalAdaBoostOrbit.dichotomyWeightSum`. -/
lemma dichotomyWeightSum_def (O : OptimalAdaBoostOrbit X) (t : ℕ)
    (μ : Fin O.numExamples → Bool) :
    O.dichotomyWeightSum t μ =
      ∑ k ∈ Finset.range (t + 1),
        if (fun i ↦ O.selectedHyp k (O.features i)) = μ then O.learningCoeff k else 0 := rfl

/-- Normalized dichotomy coefficient $\lambda_{t, \mu} = A_t^{-1} \sum_{k \in K_{\mu, t}} \alpha_k$
(`main.tex:337`). -/
noncomputable def dichotomyCoeff (O : OptimalAdaBoostOrbit X) (t : ℕ)
    (μ : Fin O.numExamples → Bool) : ℝ :=
  O.dichotomyWeightSum t μ / O.normConst t

/-- Unfolding lemma for `OptimalAdaBoostOrbit.dichotomyCoeff`. -/
lemma dichotomyCoeff_def (O : OptimalAdaBoostOrbit X) (t : ℕ)
    (μ : Fin O.numExamples → Bool) :
    O.dichotomyCoeff t μ = O.dichotomyWeightSum t μ / O.normConst t := rfl

/-- Boundedness $0 \le \lambda_{t, \mu} \le 1$. -/
lemma dichotomyCoeff_mem_Icc (O : OptimalAdaBoostOrbit X) (t : ℕ)
    (μ : Fin O.numExamples → Bool) : O.dichotomyCoeff t μ ∈ Set.Icc (0 : ℝ) 1 := by
  have hA : 0 < O.normConst t := O.normConst_pos t
  rw [Set.mem_Icc, dichotomyCoeff_def]
  refine ⟨div_nonneg ?_ hA.le, (div_le_one hA).mpr ?_⟩
  · refine Finset.sum_nonneg fun k _ ↦ ?_
    split_ifs <;> [exact O.learningCoeff_nonneg k; exact le_rfl]
  · rw [dichotomyWeightSum_def, normConst_def]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    split_ifs <;> [exact le_rfl; exact O.learningCoeff_nonneg k]

/-- Exact fixed-lag difference identity for dichotomy coefficients $\lambda_{t, \mu}$
(`main.tex:353–373`):
$$\lambda_{t, \mu} - \lambda_{t+l, \mu} =
  \frac{\lambda_{t, \mu} \sum_{k=t+1}^{t+l} \alpha_k}{A_{t+l}} -
  \frac{\sum_{k \in K_{\mu, t+l} \setminus K_{\mu, t}} \alpha_k}{A_{t+l}}.$$ -/
theorem dichotomyCoeff_sub_dichotomyCoeff_add (O : OptimalAdaBoostOrbit X) (t l : ℕ)
    (μ : Fin O.numExamples → Bool) :
    O.dichotomyCoeff t μ - O.dichotomyCoeff (t + l) μ =
      (O.dichotomyCoeff t μ * ∑ k ∈ Finset.Icc (t + 1) (t + l), O.learningCoeff k -
        ∑ k ∈ Finset.Icc (t + 1) (t + l),
          if (fun i ↦ O.selectedHyp k (O.features i)) = μ then O.learningCoeff k else 0) /
          O.normConst (t + l) := by
  have hAt : 0 < O.normConst t := O.normConst_pos t
  have hAtl : 0 < O.normConst (t + l) := O.normConst_pos (t + l)
  have hA_split : O.normConst (t + l) =
      O.normConst t + ∑ k ∈ Finset.Icc (t + 1) (t + l), O.learningCoeff k := by
    simpa [normConst_def] using (sum_range_add_Icc_eq O.learningCoeff t l).symm
  have hw_split : O.dichotomyWeightSum (t + l) μ =
      O.dichotomyWeightSum t μ + ∑ k ∈ Finset.Icc (t + 1) (t + l),
        if (fun i ↦ O.selectedHyp k (O.features i)) = μ then O.learningCoeff k else 0 := by
    simpa [dichotomyWeightSum_def] using
      (sum_range_add_Icc_eq
        (fun k ↦ if (fun i ↦ O.selectedHyp k (O.features i)) = μ then O.learningCoeff k else 0)
        t l).symm
  rw [dichotomyCoeff_def, dichotomyCoeff_def, hw_split]
  have hwt : O.dichotomyWeightSum t μ = O.dichotomyCoeff t μ * O.normConst t := by
    rw [dichotomyCoeff_def, div_mul_cancel₀ _ hAt.ne']
  have hsum_ne : O.normConst t + ∑ k ∈ Finset.Icc (t + 1) (t + l), O.learningCoeff k ≠ 0 :=
    hA_split ▸ hAtl.ne'
  rw [hwt, hA_split]
  field_simp [hsum_ne]
  ring

/-- Convergence of all dichotomy coefficients $\lambda_{t,\mu}$ when $A_t$ is bounded above. -/
theorem tendsto_dichotomyCoeff_of_bddAbove (O : OptimalAdaBoostOrbit X)
    (hBdd : BddAbove (Set.range O.normConst)) (μ : Fin O.numExamples → Bool) :
    ∃ L : ℝ, Tendsto (fun t ↦ O.dichotomyCoeff t μ) atTop (𝓝 L) := by
  have hsum := O.summable_learningCoeff_of_bddAbove hBdd
  let f : ℕ → ℝ := fun k ↦
    if (fun i ↦ O.selectedHyp k (O.features i)) = μ then O.learningCoeff k else 0
  have hf_nn : ∀ k, 0 ≤ f k := fun k ↦ by
    dsimp [f]
    split_ifs <;> [exact O.learningCoeff_nonneg k; exact le_rfl]
  have hf_le : ∀ k, f k ≤ O.learningCoeff k := fun k ↦ by
    dsimp [f]
    split_ifs <;> [exact le_rfl; exact O.learningCoeff_nonneg k]
  exact ⟨_, O.tendsto_ratio_of_summable_bound hsum hf_nn hf_le⟩

/-- Explicit $O(l / A_{t+l})$ uniform fixed-lag bound on $|\lambda_{t,\mu} - \lambda_{t+l,\mu}|$. -/
theorem abs_dichotomyCoeff_sub_dichotomyCoeff_add_le (O : OptimalAdaBoostOrbit X)
    {amax : ℝ} (hamax : ∀ k, O.learningCoeff k ≤ amax) (t l : ℕ)
    (μ : Fin O.numExamples → Bool) :
    |O.dichotomyCoeff t μ - O.dichotomyCoeff (t + l) μ| ≤
      2 * (l : ℝ) * amax / O.normConst (t + l) := by
  have hAtl_pos : 0 < O.normConst (t + l) := O.normConst_pos (t + l)
  have hmem := O.dichotomyCoeff_mem_Icc t μ
  rw [O.dichotomyCoeff_sub_dichotomyCoeff_add t l μ, abs_div, abs_of_pos hAtl_pos]
  refine div_le_div_of_nonneg_right ?_ hAtl_pos.le
  have h1 : |∑ k ∈ Finset.Icc (t + 1) (t + l), O.learningCoeff k| ≤ (l : ℝ) * amax :=
    abs_sum_Icc_le_mul_of_abs_le t l fun k ↦ by
      rw [abs_of_pos (O.learningCoeff_pos k)]; exact hamax k
  have h2 : |∑ k ∈ Finset.Icc (t + 1) (t + l),
        if (fun i ↦ O.selectedHyp k (O.features i)) = μ then O.learningCoeff k else 0| ≤
      (l : ℝ) * amax :=
    abs_sum_Icc_le_mul_of_abs_le t l fun k ↦ by
      split_ifs
      · rw [abs_of_pos (O.learningCoeff_pos k)]; exact hamax k
      · simp [le_trans (O.learningCoeff_nonneg 0) (hamax 0)]
  have habs_lam : |O.dichotomyCoeff t μ| ≤ 1 := abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩
  simpa [mul_assoc] using abs_mul_sum_Icc_sub_sum_Icc_le h1 h2 habs_lam

/-- Unconditional fixed-lag vanishing for dichotomy coefficients $\lambda_{t,\mu}$
(`main.tex:375`): for every dichotomy $\mu$ and $l \in \mathbb{N}$,
$$\lim_{t \to \infty} (\lambda_{t, \mu} - \lambda_{t+l, \mu}) = 0.$$ -/
theorem tendsto_dichotomyCoeff_sub_dichotomyCoeff_add (O : OptimalAdaBoostOrbit X) (l : ℕ)
    (μ : Fin O.numExamples → Bool) :
    Tendsto (fun t ↦ O.dichotomyCoeff t μ - O.dichotomyCoeff (t + l) μ) atTop (𝓝 0) := by
  by_cases hBdd : BddAbove (Set.range O.normConst)
  · rcases O.tendsto_dichotomyCoeff_of_bddAbove hBdd μ with ⟨L, hL⟩
    simpa using hL.sub (hL.comp (tendsto_add_atTop_nat l))
  · rcases O.exists_learningCoeff_le with ⟨amax, _, hamax⟩
    exact O.tendsto_zero_of_abs_le_const_div_normConst
      (O.tendsto_normConst_of_not_bddAbove hBdd) l
      fun t ↦ O.abs_dichotomyCoeff_sub_dichotomyCoeff_add_le hamax t l μ

/-- Unnormalized positive signed coefficient sum
$\beta^+_{t,i} = \sum_{k \le t,\, \eta_{k,i} = +1} \alpha_k$ (`main.tex:341`). -/
noncomputable def posCoeffSum (O : OptimalAdaBoostOrbit X) (t : ℕ)
    (i : Fin O.numExamples) : ℝ :=
  ∑ k ∈ Finset.range (t + 1), if O.mistakeSign k i = 1 then O.learningCoeff k else 0

/-- Unfolding lemma for `OptimalAdaBoostOrbit.posCoeffSum`. -/
lemma posCoeffSum_def (O : OptimalAdaBoostOrbit X) (t : ℕ) (i : Fin O.numExamples) :
    O.posCoeffSum t i =
      ∑ k ∈ Finset.range (t + 1), if O.mistakeSign k i = 1 then O.learningCoeff k else 0 := rfl

/-- Unnormalized negative signed coefficient sum
$\beta^-_{t,i} = \sum_{k \le t,\, \eta_{k,i} = -1} \alpha_k$ (`main.tex:341`). -/
noncomputable def negCoeffSum (O : OptimalAdaBoostOrbit X) (t : ℕ)
    (i : Fin O.numExamples) : ℝ :=
  ∑ k ∈ Finset.range (t + 1), if O.mistakeSign k i = -1 then O.learningCoeff k else 0

/-- Unfolding lemma for `OptimalAdaBoostOrbit.negCoeffSum`. -/
lemma negCoeffSum_def (O : OptimalAdaBoostOrbit X) (t : ℕ) (i : Fin O.numExamples) :
    O.negCoeffSum t i =
      ∑ k ∈ Finset.range (t + 1), if O.mistakeSign k i = -1 then O.learningCoeff k else 0 := rfl

/-- Partition identity $\beta^+_{t,i} + \beta^-_{t,i} = A_t$. -/
lemma posCoeffSum_add_negCoeffSum (O : OptimalAdaBoostOrbit X) (t : ℕ)
    (i : Fin O.numExamples) :
    O.posCoeffSum t i + O.negCoeffSum t i = O.normConst t := by
  rw [posCoeffSum_def, negCoeffSum_def, normConst_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases O.mistakeSign_mem k i with h | h <;> simp [h] <;> norm_num

/-- Signed margin identity $\beta^+_{t,i} - \beta^-_{t,i} = \mathrm{mar}_{t,i}$
(`main.tex:344`, unnormalized). -/
lemma posCoeffSum_sub_negCoeffSum (O : OptimalAdaBoostOrbit X) (t : ℕ)
    (i : Fin O.numExamples) :
    O.posCoeffSum t i - O.negCoeffSum t i = O.margin t i := by
  rw [posCoeffSum_def, negCoeffSum_def, O.margin_eq_sum_mistakeSign_mul_learningCoeff t i,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases O.mistakeSign_mem k i with h | h <;> simp [h] <;> norm_num

/-- Normalized positive signed coefficient sum $\overline{\beta}^+_{t,i} = \beta^+_{t,i} / A_t$
(`main.tex:344, 380` repaired). -/
noncomputable def normPosCoeffSum (O : OptimalAdaBoostOrbit X) (t : ℕ)
    (i : Fin O.numExamples) : ℝ :=
  O.posCoeffSum t i / O.normConst t

/-- Unfolding lemma for `OptimalAdaBoostOrbit.normPosCoeffSum`. -/
lemma normPosCoeffSum_def (O : OptimalAdaBoostOrbit X) (t : ℕ) (i : Fin O.numExamples) :
    O.normPosCoeffSum t i = O.posCoeffSum t i / O.normConst t := rfl

/-- Normalized negative signed coefficient sum $\overline{\beta}^-_{t,i} = \beta^-_{t,i} / A_t$
(`main.tex:344, 380` repaired). -/
noncomputable def normNegCoeffSum (O : OptimalAdaBoostOrbit X) (t : ℕ)
    (i : Fin O.numExamples) : ℝ :=
  O.negCoeffSum t i / O.normConst t

/-- Unfolding lemma for `OptimalAdaBoostOrbit.normNegCoeffSum`. -/
lemma normNegCoeffSum_def (O : OptimalAdaBoostOrbit X) (t : ℕ) (i : Fin O.numExamples) :
    O.normNegCoeffSum t i = O.negCoeffSum t i / O.normConst t := rfl

/-- Normalized partition identity $\overline{\beta}^+_{t,i} + \overline{\beta}^-_{t,i} = 1$. -/
lemma normPosCoeffSum_add_normNegCoeffSum (O : OptimalAdaBoostOrbit X) (t : ℕ)
    (i : Fin O.numExamples) :
    O.normPosCoeffSum t i + O.normNegCoeffSum t i = 1 := by
  have hA : O.normConst t ≠ 0 := (O.normConst_pos t).ne'
  rw [normPosCoeffSum_def, normNegCoeffSum_def, ← add_div, O.posCoeffSum_add_negCoeffSum t i,
    div_self hA]

/-- Normalized signed identity $+\overline{\beta}^+_{t,i} =
\overline{\mathrm{mar}}_{t,i} + \overline{\beta}^-_{t,i}$ (`main.tex:344` repaired). -/
lemma normPosCoeffSum_eq_normMargin_add (O : OptimalAdaBoostOrbit X) (t : ℕ)
    (i : Fin O.numExamples) :
    O.normPosCoeffSum t i = O.normMargin t i + O.normNegCoeffSum t i := by
  rw [normPosCoeffSum_def, normMargin_def, normNegCoeffSum_def,
    ← O.posCoeffSum_sub_negCoeffSum t i, sub_div, sub_add_cancel]

/-- Normalized signed identity $-\overline{\beta}^-_{t,i} =
\overline{\mathrm{mar}}_{t,i} - \overline{\beta}^+_{t,i}$ (`main.tex:344` repaired). -/
lemma neg_normNegCoeffSum_eq_normMargin_sub (O : OptimalAdaBoostOrbit X) (t : ℕ)
    (i : Fin O.numExamples) :
    -O.normNegCoeffSum t i = O.normMargin t i - O.normPosCoeffSum t i := by
  linarith [O.normPosCoeffSum_eq_normMargin_add t i]

/-- Closed-form expression $\overline{\beta}^+_{t,i} = (1 + \overline{\mathrm{mar}}_{t,i}) / 2$. -/
lemma normPosCoeffSum_eq_one_add_normMargin_div_two (O : OptimalAdaBoostOrbit X) (t : ℕ)
    (i : Fin O.numExamples) :
    O.normPosCoeffSum t i = (1 + O.normMargin t i) / 2 := by
  linarith [O.normPosCoeffSum_add_normNegCoeffSum t i, O.normPosCoeffSum_eq_normMargin_add t i]

/-- Closed-form expression $\overline{\beta}^-_{t,i} = (1 - \overline{\mathrm{mar}}_{t,i}) / 2$. -/
lemma normNegCoeffSum_eq_one_sub_normMargin_div_two (O : OptimalAdaBoostOrbit X) (t : ℕ)
    (i : Fin O.numExamples) :
    O.normNegCoeffSum t i = (1 - O.normMargin t i) / 2 := by
  linarith [O.normPosCoeffSum_add_normNegCoeffSum t i, O.normPosCoeffSum_eq_normMargin_add t i]

/-- Unconditional fixed-lag vanishing for $\overline{\beta}^+_{t,i}$
(`main.tex:380` repaired). -/
theorem tendsto_normPosCoeffSum_sub_add (O : OptimalAdaBoostOrbit X) (l : ℕ)
    (i : Fin O.numExamples) :
    Tendsto (fun t ↦ O.normPosCoeffSum t i - O.normPosCoeffSum (t + l) i) atTop (𝓝 0) := by
  have heq : (fun t ↦ O.normPosCoeffSum t i - O.normPosCoeffSum (t + l) i) =
      fun t ↦ (O.normMargin t i - O.normMargin (t + l) i) / 2 := by
    ext t
    rw [O.normPosCoeffSum_eq_one_add_normMargin_div_two t i,
      O.normPosCoeffSum_eq_one_add_normMargin_div_two (t + l) i]
    ring
  rw [heq]
  simpa using (O.tendsto_normMargin_sub_normMargin_add l i).div_const 2

/-- Unconditional fixed-lag vanishing for $\overline{\beta}^-_{t,i}$ (`main.tex:380` repaired). -/
theorem tendsto_normNegCoeffSum_sub_add (O : OptimalAdaBoostOrbit X) (l : ℕ)
    (i : Fin O.numExamples) :
    Tendsto (fun t ↦ O.normNegCoeffSum t i - O.normNegCoeffSum (t + l) i) atTop (𝓝 0) := by
  have heq : (fun t ↦ O.normNegCoeffSum t i - O.normNegCoeffSum (t + l) i) =
      fun t ↦ -(O.normMargin t i - O.normMargin (t + l) i) / 2 := by
    ext t
    rw [O.normNegCoeffSum_eq_one_sub_normMargin_div_two t i,
      O.normNegCoeffSum_eq_one_sub_normMargin_div_two (t + l) i]
    ring
  rw [heq]
  simpa using (O.tendsto_normMargin_sub_normMargin_add l i).neg.div_const 2

/-- Repaired Proposition 5 (`main.tex:380`): $\overline{\beta}^+_{t,i} \to (1 + L) / 2$ if and
only if $\overline{\mathrm{mar}}_{t,i} \to L$. -/
theorem tendsto_normPosCoeffSum_iff_tendsto_normMargin (O : OptimalAdaBoostOrbit X)
    (i : Fin O.numExamples) (L : ℝ) :
    Tendsto (fun t ↦ O.normPosCoeffSum t i) atTop (𝓝 ((1 + L) / 2)) ↔
      Tendsto (fun t ↦ O.normMargin t i) atTop (𝓝 L) := by
  simp_rw [O.normPosCoeffSum_eq_one_add_normMargin_div_two]
  constructor
  · intro h
    have h2 : Tendsto (fun t ↦ 2 * ((1 + O.normMargin t i) / 2) - 1) atTop
        (𝓝 (2 * ((1 + L) / 2) - 1)) :=
      (tendsto_const_nhds.mul h).sub tendsto_const_nhds
    have h1 : (fun t ↦ 2 * ((1 + O.normMargin t i) / 2) - 1) = fun t ↦ O.normMargin t i := by
      ext t; ring
    have h3 : 2 * ((1 + L) / 2) - 1 = L := by ring
    rwa [h1, h3] at h2
  · intro h
    exact (tendsto_const_nhds.add h).div_const 2

/-- Repaired Proposition 5 (`main.tex:380`): $\overline{\beta}^-_{t,i} \to (1 - L) / 2$ if and
only if $\overline{\mathrm{mar}}_{t,i} \to L$. -/
theorem tendsto_normNegCoeffSum_iff_tendsto_normMargin (O : OptimalAdaBoostOrbit X)
    (i : Fin O.numExamples) (L : ℝ) :
    Tendsto (fun t ↦ O.normNegCoeffSum t i) atTop (𝓝 ((1 - L) / 2)) ↔
      Tendsto (fun t ↦ O.normMargin t i) atTop (𝓝 L) := by
  simp_rw [O.normNegCoeffSum_eq_one_sub_normMargin_div_two]
  constructor
  · intro h
    have h2 : Tendsto (fun t ↦ 1 - 2 * ((1 - O.normMargin t i) / 2)) atTop
        (𝓝 (1 - 2 * ((1 - L) / 2))) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul h)
    have h1 : (fun t ↦ 1 - 2 * ((1 - O.normMargin t i) / 2)) = fun t ↦ O.normMargin t i := by
      ext t; ring
    have h3 : 1 - 2 * ((1 - L) / 2) = L := by ring
    rwa [h1, h3] at h2
  · intro h
    exact (tendsto_const_nhds.sub h).div_const 2

/-- Theorem 2 on training features (`\label{thm:AB_conv}`, `main.tex:415`): whenever the normalized
margin $\overline{\mathrm{mar}}_{t,i}$ converges to $L$, the normalized classifier $f_t(x_i)$
converges to $y_i L$. -/
theorem tendsto_normClassifier_features_of_tendsto_normMargin (O : OptimalAdaBoostOrbit X)
    (i : Fin O.numExamples) {L : ℝ} (hL : Tendsto (fun t ↦ O.normMargin t i) atTop (𝓝 L)) :
    Tendsto (fun t ↦ O.normClassifier t (O.features i)) atTop (𝓝 (signVal (O.labels i) * L)) := by
  simp_rw [O.normClassifier_features_eq]
  exact tendsto_const_nhds.mul hL

/-- Convergence of the normalized classifier $f_t(x)$ at every feature point $x \in X$ when $A_t$
is bounded above. -/
theorem tendsto_normClassifier_of_bddAbove (O : OptimalAdaBoostOrbit X)
    (hBdd : BddAbove (Set.range O.normConst)) (x : X) :
    ∃ L : ℝ, Tendsto (fun t ↦ O.normClassifier t x) atTop (𝓝 L) := by
  have hsum := O.summable_learningCoeff_of_bddAbove hBdd
  have hsum_F : Summable (fun k ↦ O.learningCoeff k * signVal (O.selectedHyp k x)) := by
    refine Summable.of_norm_bounded hsum fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (O.learningCoeff_pos k), abs_signVal, mul_one]
  have hlim_F : Tendsto (fun t ↦ O.combinedClassifier t x) atTop
      (𝓝 (∑' k, O.learningCoeff k * signVal (O.selectedHyp k x))) := by
    change Tendsto (fun t ↦ ∑ k ∈ Finset.range (t + 1),
        O.learningCoeff k * signVal (O.selectedHyp k x)) atTop
      (𝓝 (∑' k, O.learningCoeff k * signVal (O.selectedHyp k x)))
    exact hsum_F.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hlim_A := O.tendsto_normConst_of_summable hsum
  have hA_pos : 0 < ∑' k, O.learningCoeff k :=
    hsum.tsum_pos O.learningCoeff_nonneg 0 (O.learningCoeff_pos 0)
  exact ⟨_, hlim_F.div hlim_A hA_pos.ne'⟩

/-- Explicit $O(l / A_{t+l})$ uniform fixed-lag bound on $|f_t(x) - f_{t+l}(x)|$. -/
theorem abs_normClassifier_sub_normClassifier_add_le (O : OptimalAdaBoostOrbit X)
    {amax : ℝ} (hamax : ∀ k, O.learningCoeff k ≤ amax) (t l : ℕ) (x : X) :
    |O.normClassifier t x - O.normClassifier (t + l) x| ≤
      2 * (l : ℝ) * amax / O.normConst (t + l) := by
  have hAt : 0 < O.normConst t := O.normConst_pos t
  have hAtl_pos : 0 < O.normConst (t + l) := O.normConst_pos (t + l)
  have hA_split : O.normConst (t + l) =
      O.normConst t + ∑ k ∈ Finset.Icc (t + 1) (t + l), O.learningCoeff k := by
    simpa [normConst_def] using (sum_range_add_Icc_eq O.learningCoeff t l).symm
  have hF_split : O.combinedClassifier (t + l) x =
      O.combinedClassifier t x +
        ∑ k ∈ Finset.Icc (t + 1) (t + l), O.learningCoeff k * signVal (O.selectedHyp k x) := by
    simpa [combinedClassifier_def] using
      (sum_range_add_Icc_eq (fun k ↦ O.learningCoeff k * signVal (O.selectedHyp k x)) t l).symm
  have hFt : O.combinedClassifier t x = O.normClassifier t x * O.normConst t := by
    rw [normClassifier_def, div_mul_cancel₀ _ hAt.ne']
  have hsum_ne : O.normConst t + ∑ k ∈ Finset.Icc (t + 1) (t + l), O.learningCoeff k ≠ 0 :=
    hA_split ▸ hAtl_pos.ne'
  have hdiff_eq : O.normClassifier t x - O.normClassifier (t + l) x =
      (O.normClassifier t x * ∑ k ∈ Finset.Icc (t + 1) (t + l), O.learningCoeff k -
        ∑ k ∈ Finset.Icc (t + 1) (t + l), O.learningCoeff k * signVal (O.selectedHyp k x)) /
          O.normConst (t + l) := by
    rw [normClassifier_def, normClassifier_def, hF_split, hFt, hA_split]
    field_simp [hsum_ne]
    ring
  rw [hdiff_eq, abs_div, abs_of_pos hAtl_pos]
  refine div_le_div_of_nonneg_right ?_ hAtl_pos.le
  have h1 : |∑ k ∈ Finset.Icc (t + 1) (t + l), O.learningCoeff k| ≤ (l : ℝ) * amax :=
    abs_sum_Icc_le_mul_of_abs_le t l fun k ↦ by
      rw [abs_of_pos (O.learningCoeff_pos k)]; exact hamax k
  have h2 : |∑ k ∈ Finset.Icc (t + 1) (t + l), O.learningCoeff k * signVal (O.selectedHyp k x)| ≤
      (l : ℝ) * amax :=
    abs_sum_Icc_le_mul_of_abs_le t l fun k ↦ by
      rw [abs_mul, abs_of_pos (O.learningCoeff_pos k), abs_signVal, mul_one]
      exact hamax k
  simpa [mul_assoc] using abs_mul_sum_Icc_sub_sum_Icc_le h1 h2 (O.abs_normClassifier_le_one t x)

/-- Unconditional fixed-lag vanishing of the normalized classifier $f_t(x)$ at every feature point
$x \in X$. -/
theorem tendsto_normClassifier_sub_normClassifier_add (O : OptimalAdaBoostOrbit X) (l : ℕ)
    (x : X) :
    Tendsto (fun t ↦ O.normClassifier t x - O.normClassifier (t + l) x) atTop (𝓝 0) := by
  by_cases hBdd : BddAbove (Set.range O.normConst)
  · rcases O.tendsto_normClassifier_of_bddAbove hBdd x with ⟨L, hL⟩
    simpa using hL.sub (hL.comp (tendsto_add_atTop_nat l))
  · rcases O.exists_learningCoeff_le with ⟨amax, _, hamax⟩
    exact O.tendsto_zero_of_abs_le_const_div_normConst
      (O.tendsto_normConst_of_not_bddAbove hBdd) l
      fun t ↦ O.abs_normClassifier_sub_normClassifier_add_le hamax t l x

/-- Dichotomy coefficients vanish identically outside the realized dichotomy set $\mathcal{C}$. -/
lemma dichotomyCoeff_eq_zero_of_notMem_dichotomies (O : OptimalAdaBoostOrbit X) (t : ℕ)
    {μ : Fin O.numExamples → Bool} (hμ : μ ∉ O.dichotomies) :
    O.dichotomyCoeff t μ = 0 := by
  have hsum : O.dichotomyWeightSum t μ = 0 := by
    rw [dichotomyWeightSum_def]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with heq
    · exact False.elim (hμ ⟨O.selectedHyp k, O.selectedHyp_mem k, heq⟩)
    · rfl
  rw [dichotomyCoeff_def, hsum, zero_div]

/-- $\omega$-limit interval characterization for normalized margins (`main.tex:293–326`). -/
theorem omegaLimit_normMargin_eq_Icc (O : OptimalAdaBoostOrbit X) (i : Fin O.numExamples) :
    ∀ c ∈ Set.Icc (Filter.liminf (fun t ↦ O.normMargin t i) atTop)
        (Filter.limsup (fun t ↦ O.normMargin t i) atTop),
      MapClusterPt c atTop (fun t ↦ O.normMargin t i) :=
  omegaLimit_eq_Icc_of_tendsto_sub_add ⟨1, fun t ↦ O.abs_normMargin_le_one t i⟩
    fun l ↦ O.tendsto_normMargin_sub_normMargin_add l i

/-- $\omega$-limit interval characterization for expected normalized margins
(`main.tex:327–332`). -/
theorem omegaLimit_expectedNormMargin_eq_Icc (O : OptimalAdaBoostOrbit X) :
    ∀ c ∈ Set.Icc (Filter.liminf O.expectedNormMargin atTop)
        (Filter.limsup O.expectedNormMargin atTop),
      MapClusterPt c atTop O.expectedNormMargin :=
  omegaLimit_eq_Icc_of_tendsto_sub_add ⟨1, O.abs_expectedNormMargin_le_one⟩
    O.tendsto_expectedNormMargin_sub_expectedNormMargin_add

/-- $\omega$-limit interval characterization for dichotomy coefficients (`main.tex:346–377`). -/
theorem omegaLimit_dichotomyCoeff_eq_Icc (O : OptimalAdaBoostOrbit X)
    (μ : Fin O.numExamples → Bool) :
    ∀ c ∈ Set.Icc (Filter.liminf (fun t ↦ O.dichotomyCoeff t μ) atTop)
        (Filter.limsup (fun t ↦ O.dichotomyCoeff t μ) atTop),
      MapClusterPt c atTop (fun t ↦ O.dichotomyCoeff t μ) :=
  omegaLimit_eq_Icc_of_tendsto_sub_add
    ⟨1, fun t ↦ abs_le.mpr ⟨by linarith [(O.dichotomyCoeff_mem_Icc t μ).1],
      (O.dichotomyCoeff_mem_Icc t μ).2⟩⟩
    fun l ↦ O.tendsto_dichotomyCoeff_sub_dichotomyCoeff_add l μ

/-- $\omega$-limit interval characterization for the normalized classifier $f_t(x)$
(`main.tex:411–416`). -/
theorem omegaLimit_normClassifier_eq_Icc (O : OptimalAdaBoostOrbit X) (x : X) :
    ∀ c ∈ Set.Icc (Filter.liminf (fun t ↦ O.normClassifier t x) atTop)
        (Filter.limsup (fun t ↦ O.normClassifier t x) atTop),
      MapClusterPt c atTop (fun t ↦ O.normClassifier t x) :=
  omegaLimit_eq_Icc_of_tendsto_sub_add ⟨1, fun t ↦ O.abs_normClassifier_le_one t x⟩
    fun l ↦ O.tendsto_normClassifier_sub_normClassifier_add l x

/-- Global convergence of the normalized classifier $f_t(x)$ across all $x \in X$ whenever each
dichotomy $\mu$ has converging weight $\lambda_{t,\mu} \to L_\mu$ and hypotheses in $\mathcal{H}$
are uniquely determined by their restriction to training features. -/
theorem tendsto_normClassifier_of_tendsto_dichotomyCoeff (O : OptimalAdaBoostOrbit X)
    (hinj : ∀ h₁ ∈ O.hypotheses, ∀ h₂ ∈ O.hypotheses,
      (∀ i, h₁ (O.features i) = h₂ (O.features i)) → h₁ = h₂)
    (L : (Fin O.numExamples → Bool) → ℝ)
    (hL : ∀ μ, Tendsto (fun t ↦ O.dichotomyCoeff t μ) atTop (𝓝 (L μ)))
    (x : X) :
    ∃ Lx : ℝ, Tendsto (fun t ↦ O.normClassifier t x) atTop (𝓝 Lx) := by
  classical
  let eval : (Fin O.numExamples → Bool) → ℝ := fun μ ↦
    if h : ∃ hyp ∈ O.hypotheses, (fun i ↦ hyp (O.features i)) = μ then
      signVal (Classical.choose h x)
    else 0
  have hcomb_eq : ∀ t : ℕ, O.combinedClassifier t x =
      ∑ μ : Fin O.numExamples → Bool, O.dichotomyWeightSum t μ * eval μ := by
    intro t
    rw [combinedClassifier_def]
    have hterm : ∀ k ∈ Finset.range (t + 1),
        O.learningCoeff k * signVal (O.selectedHyp k x) =
          ∑ μ : Fin O.numExamples → Bool,
            (if (fun i ↦ O.selectedHyp k (O.features i)) = μ then O.learningCoeff k else 0) *
              eval μ := by
      intro k _
      set μk : Fin O.numExamples → Bool := fun i ↦ O.selectedHyp k (O.features i)
      rw [Fintype.sum_eq_single μk (fun μ hμ ↦ by simp [hμ.symm])]
      simp only [↓reduceIte]
      have hex : ∃ hyp ∈ O.hypotheses, (fun i ↦ hyp (O.features i)) = μk :=
        ⟨O.selectedHyp k, O.selectedHyp_mem k, rfl⟩
      have heval : eval μk = signVal (O.selectedHyp k x) := by
        dsimp [eval]
        rw [dite_eq_left hex]
        have hspec := Classical.choose_spec hex
        have heq : Classical.choose hex = O.selectedHyp k :=
          hinj _ hspec.1 _ (O.selectedHyp_mem k) fun i ↦ congrFun hspec.2 i
        rw [heq]
      rw [heval]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [dichotomyWeightSum_def, Finset.sum_mul]
  have hnorm_eq : ∀ t : ℕ, O.normClassifier t x =
      ∑ μ : Fin O.numExamples → Bool, O.dichotomyCoeff t μ * eval μ := by
    intro t
    rw [normClassifier_def, hcomb_eq t, Finset.sum_div]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [dichotomyCoeff_def, div_mul_eq_mul_div]
  refine ⟨∑ μ : Fin O.numExamples → Bool, L μ * eval μ, ?_⟩
  simp_rw [hnorm_eq]
  exact tendsto_sum_of_forall_tendsto Finset.univ
    (fun μ t ↦ O.dichotomyCoeff t μ * eval μ) (fun μ ↦ L μ * eval μ)
    fun μ _ ↦ (hL μ).mul tendsto_const_nhds

end OptimalAdaBoostOrbit

end Papers.arxiv_2210_07808
