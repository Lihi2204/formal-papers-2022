module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saylé C. Sigarreta, Saylí M. Sigarreta,
   Hugo Cruz-Suárez, "Probabilistic Methods in the Study of Topological Indices on Random Spider
   Trees", arXiv:2204.10840v1, https://arxiv.org/abs/2204.10840v1. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10840.Leaves
import PaperLib.Probability.Distributions.PoissonFactorialLimit
import PaperLib.Probability.Moments.Central

/-!
# Zagreb, Gordon–Scantlebury, Platt, and Forgotten Indices on Random Spider Trees

Exact means, exact variances, asymptotic normality (central limit theorems), and $L^r$
convergence ($r > 0$) for the first Zagreb index $Z_n$, the Gordon–Scantlebury index $S_n$, the
Platt index $P_n$, and the forgotten topological index $F_n$ on random spider trees in
`arXiv:2204.10840` (Sections 3.1.1 and 3.1.2), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_10840.zagrebRV`,
  `Papers.arxiv_2204_10840.gordonScantleburyRV`,
  `Papers.arxiv_2204_10840.plattRV`,
  `Papers.arxiv_2204_10840.forgottenRV`: stochastic topological index processes at stage
  $n \ge 1$ as polynomials in the leaf count $L_n$.
* `Papers.arxiv_2204_10840.zagreb_mean`,
  `Papers.arxiv_2204_10840.zagreb_variance`,
  `Papers.arxiv_2204_10840.zagreb_clt_cdf`,
  `Papers.arxiv_2204_10840.zagreb_tendsto_Lp`: Section 3.1.1 (`\label{sub3.1}`) and
  Proposition 5 (`\label{kk}`) for the Zagreb index $Z_n$.
* `Papers.arxiv_2204_10840.gordonScantlebury_mean`,
  `Papers.arxiv_2204_10840.gordonScantlebury_variance`,
  `Papers.arxiv_2204_10840.gordonScantlebury_clt_cdf`,
  `Papers.arxiv_2204_10840.gordonScantlebury_tendsto_Lp`: Proposition 6 (`\label{p8}`) for the
  Gordon–Scantlebury index $S_n$.
* `Papers.arxiv_2204_10840.platt_mean`,
  `Papers.arxiv_2204_10840.platt_variance`,
  `Papers.arxiv_2204_10840.platt_clt_cdf`,
  `Papers.arxiv_2204_10840.platt_tendsto_Lp`: Proposition 7 for the Platt index $P_n$.
* `Papers.arxiv_2204_10840.forgotten_mean`,
  `Papers.arxiv_2204_10840.forgotten_variance`,
  `Papers.arxiv_2204_10840.forgotten_tendsto_Lp`: Section 3.1.2 and Corollary 3 for the forgotten
  topological index $F_n$.

## Source correspondence

* Section 3.1.1 (`\label{sub3.1}`, `\label{e5}`), Proposition 5 (`\label{kk}`): mean, variance,
  central limit theorem, and $L^r$ convergence of $Z_n$.
* Section 3.1.1, Proposition 6 (`\label{p8}`), Proposition 7: mean, variance, central limit
  theorem, and $L^r$ convergence of $S_n$ and $P_n$.
* Section 3.1.2, Corollary 3: mean, variance, and $L^r$ convergence of $F_n$.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace Papers.arxiv_2204_10840

public section

/-! ### Topological Index Random Variables on Spider Trees -/

section IndexDefinitions

variable {Ω : Type*}

/-- The first Zagreb index $Z_n = L_n^2 - 3 L_n + 4(n + 2)$ of a stage-$n$ random spider tree
(equation `(\ref{e5})`). -/
noncomputable def zagrebRV (L : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : ℝ :=
  (leafReal L n ω) ^ 2 - 3 * leafReal L n ω + 4 * ((n : ℝ) + 2)

@[simp]
theorem zagrebRV_apply (L : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    zagrebRV L n ω = (leafReal L n ω) ^ 2 - 3 * leafReal L n ω + 4 * ((n : ℝ) + 2) := by
  unfold zagrebRV; rfl

/-- The Gordon–Scantlebury index $S_n = \frac{1}{2} Z_n - (n + 2)$ of a stage-$n$ random spider
tree (Section 3.1.1). -/
noncomputable def gordonScantleburyRV (L : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : ℝ :=
  zagrebRV L n ω / 2 - ((n : ℝ) + 2)

@[simp]
theorem gordonScantleburyRV_apply (L : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    gordonScantleburyRV L n ω = zagrebRV L n ω / 2 - ((n : ℝ) + 2) := by
  unfold gordonScantleburyRV; rfl

/-- The Platt index $P_n = 2 S_n$ of a stage-$n$ random spider tree (Section 3.1.1). -/
noncomputable def plattRV (L : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : ℝ :=
  2 * gordonScantleburyRV L n ω

@[simp]
theorem plattRV_apply (L : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    plattRV L n ω = 2 * gordonScantleburyRV L n ω := by
  unfold plattRV; rfl

/-- The forgotten topological index $F_n = L_n^3 - 7 L_n + 8(n + 2)$ of a stage-$n$ random spider
tree (Section 3.1.2). -/
noncomputable def forgottenRV (L : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : ℝ :=
  (leafReal L n ω) ^ 3 - 7 * leafReal L n ω + 8 * ((n : ℝ) + 2)

@[simp]
theorem forgottenRV_apply (L : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    forgottenRV L n ω = (leafReal L n ω) ^ 3 - 7 * leafReal L n ω + 8 * ((n : ℝ) + 2) := by
  unfold forgottenRV; rfl

/-- On any stage-$n$ spider leg configuration with $L_n(\omega)$ leaves, `zagrebRV L n ω` agrees
with `SimpleGraph.firstZagrebIndex`. -/
theorem SpiderLegConfig.zagrebRV_eq {L : ℕ → Ω → ℕ} {n : ℕ} {ω : Ω}
    (c : SpiderLegConfig n (L n ω)) :
    zagrebRV L n ω = c.graph.firstZagrebIndex := by
  rw [zagrebRV_apply, leafReal_apply, c.firstZagrebIndex_eq]

/-- On any stage-$n$ spider leg configuration with $L_n(\omega)$ leaves,
`gordonScantleburyRV L n ω` agrees with `gordonScantleburyIndex`. -/
theorem SpiderLegConfig.gordonScantleburyRV_eq {L : ℕ → Ω → ℕ} {n : ℕ} {ω : Ω}
    (c : SpiderLegConfig n (L n ω)) :
    gordonScantleburyRV L n ω = gordonScantleburyIndex c.graph := by
  rw [gordonScantleburyRV_apply, c.zagrebRV_eq, gordonScantleburyIndex_def, c.card_edges]
  push_cast; ring

/-- On any stage-$n$ spider leg configuration with $L_n(\omega)$ leaves, `plattRV L n ω` agrees
with `plattIndex`. -/
theorem SpiderLegConfig.plattRV_eq {L : ℕ → Ω → ℕ} {n : ℕ} {ω : Ω}
    (c : SpiderLegConfig n (L n ω)) :
    plattRV L n ω = plattIndex c.graph := by
  rw [plattRV_apply, c.gordonScantleburyRV_eq, plattIndex_def]

/-- On any stage-$n$ spider leg configuration with $L_n(\omega)$ leaves, `forgottenRV L n ω` agrees
with `SimpleGraph.forgottenIndex`. -/
theorem SpiderLegConfig.forgottenRV_eq {L : ℕ → Ω → ℕ} {n : ℕ} {ω : Ω}
    (c : SpiderLegConfig n (L n ω)) :
    forgottenRV L n ω = c.graph.forgottenIndex := by
  rw [forgottenRV_apply, leafReal_apply, c.forgottenIndex_eq]

end IndexDefinitions

/-! ### Exact Polynomial Moments of $L_n - 3$ and $L_n$ -/

section PolynomialMoments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {p : unitInterval} {L : ℕ → Ω → ℕ}

private lemma cast_descFactorial_succ (m r : ℕ) :
    (m.descFactorial (r + 1) : ℝ) = (m.descFactorial r : ℝ) * ((m : ℝ) - (r : ℝ)) := by
  rw [Nat.descFactorial_succ, Nat.cast_mul, mul_comm]
  by_cases h : r ≤ m
  · rw [Nat.cast_sub h]
  · have hlt : m < r := Nat.lt_of_not_ge h
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, zero_mul]
    ring

/-- Every power of `shiftedLeafReal L n` is Bochner integrable for $n \ge 1$. -/
theorem IsRSTLeafProcess.integrable_shiftedLeafReal_pow (hL : IsRSTLeafProcess P p L)
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    Integrable (fun ω ↦ shiftedLeafReal L n ω ^ k) P := by
  have heq : shiftedLeafReal L n = fun ω ↦ ((L n ω - 3 : ℕ) : ℝ) :=
    funext (shiftedLeafReal_apply L n)
  have hm : Measurable (fun ω ↦ shiftedLeafReal L n ω ^ k) := by
    rw [heq]
    exact Measurable.pow_const
      (measurable_from_top.comp (Measurable.sub_const (hL.measurable n hn) 3)) k
  refine Integrable.of_bound hm.aestronglyMeasurable ((n : ℝ) ^ k) (ae_of_all _ fun ω ↦ ?_)
  have hnn : 0 ≤ shiftedLeafReal L n ω := by rw [shiftedLeafReal_apply]; exact Nat.cast_nonneg _
  rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg hnn]
  have hle : shiftedLeafReal L n ω ≤ (n : ℝ) := by
    have hb : L n ω ≤ n + 2 := (hL.bounds n hn ω).2
    rw [shiftedLeafReal_apply]
    exact_mod_cast (show L n ω - 3 ≤ n by omega)
  exact pow_le_pow_left₀ hnn hle k

omit [IsProbabilityMeasure P] in
private lemma factorialMoment_shiftedLeafReal (hL : IsRSTLeafProcess P p L)
    {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    factorialMoment (shiftedLeafReal L n) r P = ((n - 1).descFactorial r : ℝ) * (p : ℝ) ^ r := by
  have heq : shiftedLeafReal L n = fun ω ↦ ((L n ω - 3 : ℕ) : ℝ) :=
    funext (shiftedLeafReal_apply L n)
  rw [factorialMoment_def, heq]
  simp_rw [descPochhammer_eval_eq_descFactorial]
  have hmap : Measure.map (fun ω ↦ L n ω - 3) P = ProbabilityTheory.binomial (n - 1) p :=
    (hL.hasLaw_sub_three n hn).map_eq
  have hint_map :
      ∫ k : ℕ, (k.descFactorial r : ℝ) ∂(Measure.map (fun ω ↦ L n ω - 3) P) =
        ∫ ω : Ω, ((L n ω - 3).descFactorial r : ℝ) ∂P :=
    integral_map (Measurable.sub_const (hL.measurable n hn) 3).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable
  have hbin : factorialMoment (fun k : ℕ ↦ (k : ℝ)) r (ProbabilityTheory.binomial (n - 1) p) =
      ((n - 1).descFactorial r : ℝ) * (p : ℝ) ^ r :=
    factorialMoment_natCast_binomial (n - 1) p r
  rw [factorialMoment_def] at hbin
  simp_rw [descPochhammer_eval_eq_descFactorial] at hbin
  calc ∫ ω : Ω, ((L n ω - 3).descFactorial r : ℝ) ∂P
      = ∫ k : ℕ, (k.descFactorial r : ℝ) ∂(Measure.map (fun ω ↦ L n ω - 3) P) := hint_map.symm
    _ = ∫ k : ℕ, (k.descFactorial r : ℝ) ∂(ProbabilityTheory.binomial (n - 1) p) := by rw [hmap]
    _ = ((n - 1).descFactorial r : ℝ) * (p : ℝ) ^ r := hbin

private lemma integral_shiftedLeafReal_pow_eq_sum (hL : IsRSTLeafProcess P p L)
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    P[fun ω ↦ shiftedLeafReal L n ω ^ k] =
      ∑ r ∈ Finset.range (k + 1),
        (Nat.stirlingSecond k r : ℝ) * (((n - 1).descFactorial r : ℝ) * (p : ℝ) ^ r) := by
  have hmom := moment_eq_sum_stirlingSecond_factorialMoment (X := shiftedLeafReal L n) (μ := P)
    (n := k) (fun j _ ↦ hL.integrable_shiftedLeafReal_pow hn j)
  rw [moment_def] at hmom
  simp_rw [Pi.pow_apply, factorialMoment_shiftedLeafReal hL hn] at hmom
  exact hmom

private lemma integral_shiftedLeafReal_pow_zero (L : ℕ → Ω → ℕ) (n : ℕ) :
    P[fun ω ↦ shiftedLeafReal L n ω ^ 0] = 1 := by
  simp only [pow_zero, integral_const, probReal_univ, one_smul]
private lemma integral_shiftedLeafReal_pow_one (hL : IsRSTLeafProcess P p L)
    {n : ℕ} (hn : 1 ≤ n) :
    P[fun ω ↦ shiftedLeafReal L n ω ^ 1] = ((n : ℝ) - 1) * (p : ℝ) := by
  rw [integral_shiftedLeafReal_pow_eq_sum hL hn 1]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.descFactorial_zero,
    Nat.descFactorial_one, Nat.cast_one, pow_zero, pow_one]
  have hst : Nat.stirlingSecond 1 0 = 0 ∧ Nat.stirlingSecond 1 1 = 1 := by decide
  rw [hst.1, hst.2, Nat.cast_sub hn]; push_cast; ring
private lemma integral_shiftedLeafReal_pow_two (hL : IsRSTLeafProcess P p L)
    {n : ℕ} (hn : 1 ≤ n) :
    P[fun ω ↦ shiftedLeafReal L n ω ^ 2] =
      ((n : ℝ) - 1) * (p : ℝ) + ((n : ℝ) - 1) * ((n : ℝ) - 2) * (p : ℝ) ^ 2 := by
  rw [integral_shiftedLeafReal_pow_eq_sum hL hn 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.descFactorial_zero,
    Nat.descFactorial_one, cast_descFactorial_succ _ 1, Nat.cast_one, pow_zero, pow_one]
  have hst : Nat.stirlingSecond 2 0 = 0 ∧ Nat.stirlingSecond 2 1 = 1 ∧
      Nat.stirlingSecond 2 2 = 1 := by decide
  rw [hst.1, hst.2.1, hst.2.2, Nat.cast_sub hn]; push_cast; ring
private lemma integral_shiftedLeafReal_pow_three (hL : IsRSTLeafProcess P p L)
    {n : ℕ} (hn : 1 ≤ n) :
    P[fun ω ↦ shiftedLeafReal L n ω ^ 3] =
      ((n : ℝ) - 1) * (p : ℝ) + 3 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (p : ℝ) ^ 2 +
        ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * (p : ℝ) ^ 3 := by
  rw [integral_shiftedLeafReal_pow_eq_sum hL hn 3]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.descFactorial_zero,
    Nat.descFactorial_one, cast_descFactorial_succ _ 1, cast_descFactorial_succ _ 2,
    Nat.cast_one, pow_zero, pow_one]
  have hst : Nat.stirlingSecond 3 0 = 0 ∧ Nat.stirlingSecond 3 1 = 1 ∧
      Nat.stirlingSecond 3 2 = 3 ∧ Nat.stirlingSecond 3 3 = 1 := by decide
  rw [hst.1, hst.2.1, hst.2.2.1, hst.2.2.2, Nat.cast_sub hn]; push_cast; ring
private lemma integral_shiftedLeafReal_pow_four (hL : IsRSTLeafProcess P p L)
    {n : ℕ} (hn : 1 ≤ n) :
    P[fun ω ↦ shiftedLeafReal L n ω ^ 4] =
      ((n : ℝ) - 1) * (p : ℝ) + 7 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (p : ℝ) ^ 2 +
        6 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * (p : ℝ) ^ 3 +
        ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) * (p : ℝ) ^ 4 := by
  rw [integral_shiftedLeafReal_pow_eq_sum hL hn 4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.descFactorial_zero,
    Nat.descFactorial_one, cast_descFactorial_succ _ 1, cast_descFactorial_succ _ 2,
    cast_descFactorial_succ _ 3, Nat.cast_one, pow_zero, pow_one]
  have hst : Nat.stirlingSecond 4 0 = 0 ∧ Nat.stirlingSecond 4 1 = 1 ∧
      Nat.stirlingSecond 4 2 = 7 ∧ Nat.stirlingSecond 4 3 = 6 ∧
      Nat.stirlingSecond 4 4 = 1 := by decide
  rw [hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2, Nat.cast_sub hn]; push_cast; ring
private lemma integral_shiftedLeafReal_pow_five (hL : IsRSTLeafProcess P p L)
    {n : ℕ} (hn : 1 ≤ n) :
    P[fun ω ↦ shiftedLeafReal L n ω ^ 5] =
      ((n : ℝ) - 1) * (p : ℝ) + 15 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (p : ℝ) ^ 2 +
        25 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * (p : ℝ) ^ 3 +
        10 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) * (p : ℝ) ^ 4 +
        ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) * ((n : ℝ) - 5) *
          (p : ℝ) ^ 5 := by
  rw [integral_shiftedLeafReal_pow_eq_sum hL hn 5]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.descFactorial_zero,
    Nat.descFactorial_one, cast_descFactorial_succ _ 1, cast_descFactorial_succ _ 2,
    cast_descFactorial_succ _ 3, cast_descFactorial_succ _ 4, Nat.cast_one, pow_zero, pow_one]
  have hst : Nat.stirlingSecond 5 0 = 0 ∧ Nat.stirlingSecond 5 1 = 1 ∧
      Nat.stirlingSecond 5 2 = 15 ∧ Nat.stirlingSecond 5 3 = 25 ∧
      Nat.stirlingSecond 5 4 = 10 ∧ Nat.stirlingSecond 5 5 = 1 := by decide
  rw [hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2, Nat.cast_sub hn]
  push_cast; ring
private lemma integral_shiftedLeafReal_pow_six (hL : IsRSTLeafProcess P p L)
    {n : ℕ} (hn : 1 ≤ n) :
    P[fun ω ↦ shiftedLeafReal L n ω ^ 6] =
      ((n : ℝ) - 1) * (p : ℝ) + 31 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (p : ℝ) ^ 2 +
        90 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * (p : ℝ) ^ 3 +
        65 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) * (p : ℝ) ^ 4 +
        15 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) * ((n : ℝ) - 5) *
          (p : ℝ) ^ 5 +
        ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) * ((n : ℝ) - 5) *
          ((n : ℝ) - 6) * (p : ℝ) ^ 6 := by
  rw [integral_shiftedLeafReal_pow_eq_sum hL hn 6]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.descFactorial_zero,
    Nat.descFactorial_one, cast_descFactorial_succ _ 1, cast_descFactorial_succ _ 2,
    cast_descFactorial_succ _ 3, cast_descFactorial_succ _ 4, cast_descFactorial_succ _ 5,
    Nat.cast_one, pow_zero, pow_one]
  have hst : Nat.stirlingSecond 6 0 = 0 ∧ Nat.stirlingSecond 6 1 = 1 ∧
      Nat.stirlingSecond 6 2 = 31 ∧ Nat.stirlingSecond 6 3 = 90 ∧
      Nat.stirlingSecond 6 4 = 65 ∧ Nat.stirlingSecond 6 5 = 15 ∧
      Nat.stirlingSecond 6 6 = 1 := by decide
  rw [hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2.1,
    hst.2.2.2.2.2.2, Nat.cast_sub hn]
  push_cast; ring

private lemma integral_three_add_pow (hL : IsRSTLeafProcess P p L)
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    P[fun ω ↦ leafReal L n ω ^ k] =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * (3 : ℝ) ^ (k - j) * P[fun ω ↦ shiftedLeafReal L n ω ^ j] := by
  have hpoint : (fun ω ↦ leafReal L n ω ^ k) =
      fun ω ↦ ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℝ) * (3 : ℝ) ^ (k - j)) * shiftedLeafReal L n ω ^ j := by
    ext ω
    rw [hL.leafReal_eq_three_add hn ω, add_comm 3, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp only [hpoint]
  rw [integral_finsetSum (Finset.range (k + 1)) fun j _ ↦
    (hL.integrable_shiftedLeafReal_pow hn j).const_mul _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul]

/-- First raw moment $\mathbb{E}[L_n]$ for $n \ge 1$. -/
theorem IsRSTLeafProcess.integral_leafReal_pow_one (hL : IsRSTLeafProcess P p L)
    {n : ℕ} (hn : 1 ≤ n) :
    P[fun ω ↦ leafReal L n ω ^ 1] = 3 + ((n : ℝ) - 1) * (p : ℝ) := by
  rw [integral_three_add_pow hL hn 1]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
    Nat.choose_self, integral_shiftedLeafReal_pow_zero, integral_shiftedLeafReal_pow_one hL hn]
  norm_num

/-- Second raw moment $\mathbb{E}[L_n^2]$ for $n \ge 1$. -/
theorem IsRSTLeafProcess.integral_leafReal_pow_two (hL : IsRSTLeafProcess P p L)
    {n : ℕ} (hn : 1 ≤ n) :
    P[fun ω ↦ leafReal L n ω ^ 2] =
      9 + 7 * ((n : ℝ) - 1) * (p : ℝ) + ((n : ℝ) - 1) * ((n : ℝ) - 2) * (p : ℝ) ^ 2 := by
  rw [integral_three_add_pow hL hn 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
    Nat.choose_self, Nat.choose_succ_succ,
    integral_shiftedLeafReal_pow_zero, integral_shiftedLeafReal_pow_one hL hn,
    integral_shiftedLeafReal_pow_two hL hn]
  norm_num; ring

/-- Third raw moment $\mathbb{E}[L_n^3]$ for $n \ge 1$. -/
theorem IsRSTLeafProcess.integral_leafReal_pow_three (hL : IsRSTLeafProcess P p L)
    {n : ℕ} (hn : 1 ≤ n) :
    P[fun ω ↦ leafReal L n ω ^ 3] =
      27 + 37 * ((n : ℝ) - 1) * (p : ℝ) + 12 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (p : ℝ) ^ 2 +
        ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * (p : ℝ) ^ 3 := by
  rw [integral_three_add_pow hL hn 3]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
    Nat.choose_self, Nat.choose_succ_succ,
    integral_shiftedLeafReal_pow_zero, integral_shiftedLeafReal_pow_one hL hn,
    integral_shiftedLeafReal_pow_two hL hn, integral_shiftedLeafReal_pow_three hL hn]
  norm_num; ring

/-- Fourth raw moment $\mathbb{E}[L_n^4]$ for $n \ge 1$. -/
theorem IsRSTLeafProcess.integral_leafReal_pow_four (hL : IsRSTLeafProcess P p L)
    {n : ℕ} (hn : 1 ≤ n) :
    P[fun ω ↦ leafReal L n ω ^ 4] =
      81 + 175 * ((n : ℝ) - 1) * (p : ℝ) + 97 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (p : ℝ) ^ 2 +
        18 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * (p : ℝ) ^ 3 +
        ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) * (p : ℝ) ^ 4 := by
  rw [integral_three_add_pow hL hn 4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
    Nat.choose_self, Nat.choose_succ_succ,
    integral_shiftedLeafReal_pow_zero, integral_shiftedLeafReal_pow_one hL hn,
    integral_shiftedLeafReal_pow_two hL hn, integral_shiftedLeafReal_pow_three hL hn,
    integral_shiftedLeafReal_pow_four hL hn]
  norm_num; ring

/-- Fifth raw moment $\mathbb{E}[L_n^5]$ for $n \ge 1$. -/
theorem IsRSTLeafProcess.integral_leafReal_pow_five (hL : IsRSTLeafProcess P p L)
    {n : ℕ} (hn : 1 ≤ n) :
    P[fun ω ↦ leafReal L n ω ^ 5] =
      243 + 781 * ((n : ℝ) - 1) * (p : ℝ) + 660 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (p : ℝ) ^ 2 +
        205 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * (p : ℝ) ^ 3 +
        25 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) * (p : ℝ) ^ 4 +
        ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) * ((n : ℝ) - 5) *
          (p : ℝ) ^ 5 := by
  rw [integral_three_add_pow hL hn 5]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
    Nat.choose_self, Nat.choose_succ_succ,
    integral_shiftedLeafReal_pow_zero, integral_shiftedLeafReal_pow_one hL hn,
    integral_shiftedLeafReal_pow_two hL hn, integral_shiftedLeafReal_pow_three hL hn,
    integral_shiftedLeafReal_pow_four hL hn, integral_shiftedLeafReal_pow_five hL hn]
  norm_num; ring

/-- Sixth raw moment $\mathbb{E}[L_n^6]$ for $n \ge 1$. -/
theorem IsRSTLeafProcess.integral_leafReal_pow_six (hL : IsRSTLeafProcess P p L)
    {n : ℕ} (hn : 1 ≤ n) :
    P[fun ω ↦ leafReal L n ω ^ 6] =
      729 + 3367 * ((n : ℝ) - 1) * (p : ℝ) +
        4081 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (p : ℝ) ^ 2 +
        1890 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * (p : ℝ) ^ 3 +
        380 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) * (p : ℝ) ^ 4 +
        33 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) * ((n : ℝ) - 5) *
          (p : ℝ) ^ 5 +
        ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) * ((n : ℝ) - 5) *
          ((n : ℝ) - 6) * (p : ℝ) ^ 6 := by
  rw [integral_three_add_pow hL hn 6]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
    Nat.choose_self, Nat.choose_succ_succ,
    integral_shiftedLeafReal_pow_zero, integral_shiftedLeafReal_pow_one hL hn,
    integral_shiftedLeafReal_pow_two hL hn, integral_shiftedLeafReal_pow_three hL hn,
    integral_shiftedLeafReal_pow_four hL hn, integral_shiftedLeafReal_pow_five hL hn,
    integral_shiftedLeafReal_pow_six hL hn]
  norm_num; ring

end PolynomialMoments

/-! ### Private Probability, $L^2$, and Rational Asymptotic Helpers -/

section ConvergenceHelpers

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma tendstoInMeasure_zero_of_tendsto_integral_abs
    {f : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (f n))
    (hint : ∀ n, Integrable (fun ω ↦ |f n ω|) P)
    (htend : Tendsto (fun n ↦ P[fun ω ↦ |f n ω|]) atTop (𝓝 0)) :
    TendstoInMeasure P f atTop (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have hdiv : Tendsto (fun n ↦ P[fun ω ↦ |f n ω|] / ε) atTop (𝓝 0) := by
    simpa using htend.div_const ε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv
    (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
  let A : Set Ω := {ω | ε ≤ ‖f n ω - 0‖}
  have hA : MeasurableSet A :=
    measurableSet_le measurable_const (Measurable.norm (Measurable.sub_const (hmeas n) (0 : ℝ)))
  have hle : ∀ ω, A.indicator (fun _ ↦ ε) ω ≤ |f n ω| := fun ω ↦ by
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      simp only [A, Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hω
      exact hω
    · rw [Set.indicator_of_notMem hω]
      exact abs_nonneg _
  have hmono : P[A.indicator (fun _ ↦ ε)] ≤ P[fun ω ↦ |f n ω|] :=
    integral_mono ((integrable_const ε).indicator hA) (hint n) hle
  rw [integral_indicator_const ε hA, smul_eq_mul] at hmono
  exact (le_div_iff₀ hε).mpr hmono

private lemma tendstoInMeasure_of_tendsto_mean_and_variance
    {Y : ℕ → Ω → ℝ} {c : ℝ}
    (hmeas : ∀ n, Measurable (Y n))
    (hY : ∀ n, MemLp (Y n) 2 P)
    (hmean : Tendsto (fun n ↦ P[Y n]) atTop (𝓝 c))
    (hvar : Tendsto (fun n ↦ Var[Y n; P]) atTop (𝓝 0)) :
    TendstoInMeasure P Y atTop (fun _ ↦ c) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have hsq_tend : Tendsto (fun n ↦ (Var[Y n; P] + (P[Y n] - c) ^ 2) / ε ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ P[Y n] - c) atTop (𝓝 0) := by
      simpa using hmean.sub_const c
    have h2 : Tendsto (fun n ↦ Var[Y n; P] + (P[Y n] - c) ^ 2) atTop (𝓝 0) := by
      simpa using hvar.add (h1.pow 2)
    simpa using h2.div_const (ε ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsq_tend
    (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
  let A : Set Ω := {ω | ε ≤ ‖Y n ω - c‖}
  have hA : MeasurableSet A :=
    measurableSet_le measurable_const (Measurable.norm (Measurable.sub_const (hmeas n) c))
  have hY1 : Integrable (Y n) P := (hY n).integrable one_le_two
  have hY2 : Integrable (fun ω ↦ Y n ω ^ 2) P := (hY n).integrable_sq
  have hint_sq : Integrable (fun ω ↦ (Y n ω - c) ^ 2) P := by
    have heq : (fun ω ↦ (Y n ω - c) ^ 2) = fun ω ↦ Y n ω ^ 2 - (2 * c * Y n ω - c ^ 2) := by
      ext ω; ring
    simp only [heq]
    exact hY2.sub ((hY1.const_mul (2 * c)).sub (integrable_const (c ^ 2)))
  have hle : ∀ ω, A.indicator (fun _ ↦ ε ^ 2) ω ≤ (Y n ω - c) ^ 2 := fun ω ↦ by
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      simp only [A, Set.mem_ofPred_eq, Real.norm_eq_abs] at hω
      calc ε ^ 2 ≤ |Y n ω - c| ^ 2 := pow_le_pow_left₀ hε.le hω 2
        _ = (Y n ω - c) ^ 2 := sq_abs _
    · rw [Set.indicator_of_notMem hω]
      exact sq_nonneg _
  have hmono : P[A.indicator (fun _ ↦ ε ^ 2)] ≤ P[fun ω ↦ (Y n ω - c) ^ 2] :=
    integral_mono ((integrable_const (ε ^ 2)).indicator hA) hint_sq hle
  rw [integral_indicator_const (ε ^ 2) hA, smul_eq_mul] at hmono
  have hexp_sq : P[fun ω ↦ (Y n ω - c) ^ 2] = Var[Y n; P] + (P[Y n] - c) ^ 2 := by
    have heq : (fun ω ↦ (Y n ω - c) ^ 2) = fun ω ↦ Y n ω ^ 2 - (2 * c * Y n ω - c ^ 2) := by
      ext ω; ring
    simp only [heq]
    have hsub1 := integral_sub hY2 ((hY1.const_mul (2 * c)).sub (integrable_const (c ^ 2)))
    have hsub2 := integral_sub (hY1.const_mul (2 * c)) (integrable_const (c ^ 2))
    dsimp only [Pi.sub_apply] at hsub1 hsub2
    rw [hsub1, hsub2, integral_const_mul, integral_const, probReal_univ, one_smul,
      variance_eq_sub (hY n)]
    simp only [Pi.pow_apply]
    ring
  rw [hexp_sq] at hmono
  exact (le_div_iff₀ (sq_pos_of_pos hε)).mpr hmono

private lemma tendsto_eLpNorm_div_pow_zero
    {Y : ℕ → Ω → ℝ} {d : ℕ} (hd : 1 ≤ d) {c M r : ℝ} (hr : 0 < r)
    (hmeas : ∀ n, 1 ≤ n → Measurable (Y n))
    (hmem2 : ∀ n, 1 ≤ n → MemLp (Y n) 2 P)
    (hmean : Tendsto (fun n : ℕ ↦ P[Y n] / (n : ℝ) ^ d) atTop (𝓝 c))
    (hvar : Tendsto (fun n : ℕ ↦ Var[Y n; P] / (n : ℝ) ^ (2 * d)) atTop (𝓝 0))
    (hbound : ∀ᶠ n : ℕ in atTop, ∀ ω, |Y n ω / (n : ℝ) ^ d - c| ≤ M) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ Y n ω / (n : ℝ) ^ d - c) (ENNReal.ofReal r) P)
      atTop (𝓝 0) := by
  have hd0 : d ≠ 0 := by omega
  let X : ℕ → Ω → ℝ := fun n ω ↦ Y n ω / (n : ℝ) ^ d
  have hX_meas : ∀ n, Measurable (X n) := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [X, zero_pow hd0]
    · exact Measurable.div_const (hmeas n (Nat.one_le_iff_ne_zero.mpr hn0)) _
  have hX_mem2 : ∀ n, MemLp (X n) 2 P := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [X, zero_pow hd0]
    · have heq : X n = fun ω ↦ ((n : ℝ) ^ d)⁻¹ * Y n ω := by
        ext ω; simp [X, div_eq_inv_mul]
      rw [heq]
      exact (hmem2 n (Nat.one_le_iff_ne_zero.mpr hn0)).const_mul _
  have hX_mean : Tendsto (fun n : ℕ ↦ P[X n]) atTop (𝓝 c) :=
    hmean.congr fun n ↦ by dsimp [X]; rw [integral_div]
  have hX_var : Tendsto (fun n : ℕ ↦ Var[X n; P]) atTop (𝓝 0) :=
    hvar.congr fun n ↦ by
      have heq : X n = fun ω ↦ (1 / (n : ℝ) ^ d) * Y n ω := by
        ext ω; simp [X, div_eq_inv_mul]
      rw [heq, variance_const_mul]
      ring
  have hprob : TendstoInMeasure P X atTop (fun _ ↦ c) :=
    tendstoInMeasure_of_tendsto_mean_and_variance hX_meas hX_mem2 hX_mean hX_var
  exact tendsto_eLpNorm_zero_of_tendstoInMeasure_of_bound hr
    (fun n ↦ (hX_meas n).aestronglyMeasurable) hbound hprob

private lemma eventually_natCast_ne_zero : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≠ 0 := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact Nat.cast_ne_zero.mpr (by omega)
private lemma tendsto_const_div_natCast_pow_zero (c : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ ↦ c / (n : ℝ) ^ m) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    ((tendsto_pow_atTop (by omega : m ≠ 0)).comp tendsto_natCast_atTop_atTop)
private lemma tendsto_poly_div_pow_two_zero (a b c : ℝ) :
    Tendsto (fun n : ℕ ↦ (a * (n : ℝ) ^ 2 + b * (n : ℝ) + c) / (n : ℝ) ^ 2 - a) atTop (𝓝 0) := by
  have h1 : ∀ᶠ n : ℕ in atTop,
      (a * (n : ℝ) ^ 2 + b * (n : ℝ) + c) / (n : ℝ) ^ 2 - a =
        b / (n : ℝ) ^ 1 + c / (n : ℝ) ^ 2 := by
    filter_upwards [eventually_natCast_ne_zero] with n hn0
    field_simp [hn0]; ring
  refine Tendsto.congr' (EventuallyEq.symm h1) ?_
  simpa using (tendsto_const_div_natCast_pow_zero b le_rfl).add
    (tendsto_const_div_natCast_pow_zero c (by norm_num))
private lemma tendsto_poly_div_pow_three_zero (a b c d : ℝ) :
    Tendsto (fun n : ℕ ↦
      (a * (n : ℝ) ^ 3 + b * (n : ℝ) ^ 2 + c * (n : ℝ) + d) / (n : ℝ) ^ 3 - a)
      atTop (𝓝 0) := by
  have h1 : ∀ᶠ n : ℕ in atTop,
      (a * (n : ℝ) ^ 3 + b * (n : ℝ) ^ 2 + c * (n : ℝ) + d) / (n : ℝ) ^ 3 - a =
        b / (n : ℝ) ^ 1 + c / (n : ℝ) ^ 2 + d / (n : ℝ) ^ 3 := by
    filter_upwards [eventually_natCast_ne_zero] with n hn0
    field_simp [hn0]; ring
  refine Tendsto.congr' (EventuallyEq.symm h1) ?_
  simpa using ((tendsto_const_div_natCast_pow_zero b le_rfl).add
    (tendsto_const_div_natCast_pow_zero c (by norm_num))).add
    (tendsto_const_div_natCast_pow_zero d (by norm_num))
private lemma tendsto_poly_div_pow_four_zero (a b c d : ℝ) :
    Tendsto (fun n : ℕ ↦
      (a * (n : ℝ) ^ 3 + b * (n : ℝ) ^ 2 + c * (n : ℝ) + d) / (n : ℝ) ^ 4)
      atTop (𝓝 0) := by
  have h1 : ∀ᶠ n : ℕ in atTop,
      (a * (n : ℝ) ^ 3 + b * (n : ℝ) ^ 2 + c * (n : ℝ) + d) / (n : ℝ) ^ 4 =
        a / (n : ℝ) ^ 1 + b / (n : ℝ) ^ 2 + c / (n : ℝ) ^ 3 + d / (n : ℝ) ^ 4 := by
    filter_upwards [eventually_natCast_ne_zero] with n hn0
    field_simp [hn0]
  refine Tendsto.congr' (EventuallyEq.symm h1) ?_
  simpa using (((tendsto_const_div_natCast_pow_zero a le_rfl).add
    (tendsto_const_div_natCast_pow_zero b (by norm_num))).add
    (tendsto_const_div_natCast_pow_zero c (by norm_num))).add
    (tendsto_const_div_natCast_pow_zero d (by norm_num))
private lemma tendsto_poly_div_pow_six_zero (a b c d e f : ℝ) :
    Tendsto (fun n : ℕ ↦
      (a * (n : ℝ) ^ 5 + b * (n : ℝ) ^ 4 + c * (n : ℝ) ^ 3 + d * (n : ℝ) ^ 2 +
        e * (n : ℝ) + f) / (n : ℝ) ^ 6)
      atTop (𝓝 0) := by
  have h1 : ∀ᶠ n : ℕ in atTop,
      (a * (n : ℝ) ^ 5 + b * (n : ℝ) ^ 4 + c * (n : ℝ) ^ 3 + d * (n : ℝ) ^ 2 +
        e * (n : ℝ) + f) / (n : ℝ) ^ 6 =
        a / (n : ℝ) ^ 1 + b / (n : ℝ) ^ 2 + c / (n : ℝ) ^ 3 +
          d / (n : ℝ) ^ 4 + e / (n : ℝ) ^ 5 + f / (n : ℝ) ^ 6 := by
    filter_upwards [eventually_natCast_ne_zero] with n hn0
    have h6 : (n : ℝ) ^ 6 ≠ 0 := pow_ne_zero 6 hn0
    have ht1 : a / (n : ℝ) ^ 1 = (a * (n : ℝ) ^ 5) / (n : ℝ) ^ 6 := by
      rw [div_eq_div_iff (pow_ne_zero 1 hn0) h6]; ring
    have ht2 : b / (n : ℝ) ^ 2 = (b * (n : ℝ) ^ 4) / (n : ℝ) ^ 6 := by
      rw [div_eq_div_iff (pow_ne_zero 2 hn0) h6]; ring
    have ht3 : c / (n : ℝ) ^ 3 = (c * (n : ℝ) ^ 3) / (n : ℝ) ^ 6 := by
      rw [div_eq_div_iff (pow_ne_zero 3 hn0) h6]; ring
    have ht4 : d / (n : ℝ) ^ 4 = (d * (n : ℝ) ^ 2) / (n : ℝ) ^ 6 := by
      rw [div_eq_div_iff (pow_ne_zero 4 hn0) h6]; ring
    have ht5 : e / (n : ℝ) ^ 5 = (e * (n : ℝ)) / (n : ℝ) ^ 6 := by
      rw [div_eq_div_iff (pow_ne_zero 5 hn0) h6]; ring
    rw [ht1, ht2, ht3, ht4, ht5, ← add_div, ← add_div, ← add_div, ← add_div, ← add_div]
  refine Tendsto.congr' (EventuallyEq.symm h1) ?_
  simpa using (((((tendsto_const_div_natCast_pow_zero a le_rfl).add
    (tendsto_const_div_natCast_pow_zero b (by norm_num))).add
    (tendsto_const_div_natCast_pow_zero c (by norm_num))).add
    (tendsto_const_div_natCast_pow_zero d (by norm_num))).add
    (tendsto_const_div_natCast_pow_zero e (by norm_num))).add
    (tendsto_const_div_natCast_pow_zero f (by norm_num))

private lemma tendsto_linear_div_sqrt_cube_zero (c₁ c₂ k : ℝ) :
    Tendsto (fun n : ℕ ↦ (c₁ * (n : ℝ) + c₂) / Real.sqrt (((n : ℝ) + k) ^ 3))
      atTop (𝓝 0) := by
  let N₀ : ℕ := max 1 (Nat.ceil (max 0 (-k)) + 1)
  have heq : ∀ᶠ n : ℕ in atTop,
      (c₁ * (n : ℝ) + c₂) / Real.sqrt (((n : ℝ) + k) ^ 3) =
        ((c₁ + c₂ / (n : ℝ)) / (1 + k / (n : ℝ)) ^ (3 / 2 : ℝ)) * (1 / Real.sqrt (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop N₀] with n hn
    dsimp only [N₀] at hn
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnk_pos : 0 < (n : ℝ) + k := by
      have hgt : Nat.ceil (max 0 (-k)) + 1 ≤ n := le_trans (le_max_right _ _) hn
      have hceil : max 0 (-k) ≤ (Nat.ceil (max 0 (-k)) : ℝ) := Nat.le_ceil _
      have hn_cast : (Nat.ceil (max 0 (-k)) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hgt
      linarith [le_max_right (0 : ℝ) (-k)]
    have h1k_pos : 0 < 1 + k / (n : ℝ) := by
      have : 1 + k / (n : ℝ) = ((n : ℝ) + k) / (n : ℝ) := by field_simp [hn_pos.ne']
      rw [this]; positivity
    have hsqrt_cube : Real.sqrt (((n : ℝ) + k) ^ 3) =
        ((n : ℝ) * Real.sqrt (n : ℝ)) * ((1 + k / (n : ℝ)) * Real.sqrt (1 + k / (n : ℝ))) := by
      have h1 : ((n : ℝ) + k) ^ 3 = (n : ℝ) ^ 3 * (1 + k / (n : ℝ)) ^ 3 := by
        field_simp [hn_pos.ne']
      have h3 : ∀ {u : ℝ}, 0 ≤ u → Real.sqrt (u ^ 3) = u * Real.sqrt u := fun {u} hu ↦ by
        rw [show u ^ 3 = u ^ 2 * u by ring, Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu]
      rw [h1, Real.sqrt_mul (by positivity), h3 hn_pos.le, h3 h1k_pos.le]
    have hpow32 : (1 + k / (n : ℝ)) ^ (3 / 2 : ℝ) =
        (1 + k / (n : ℝ)) * Real.sqrt (1 + k / (n : ℝ)) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h1k_pos, Real.rpow_one,
        Real.sqrt_eq_rpow]
    rw [hsqrt_cube, hpow32]
    have hsqrt1k_ne : Real.sqrt (1 + k / (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr h1k_pos).ne'
    have hsqrtn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    field_simp [hn_pos.ne', h1k_pos.ne', hsqrt1k_ne, hsqrtn_ne]
  refine Tendsto.congr' (EventuallyEq.symm heq) ?_
  have htop : Tendsto (fun n : ℕ ↦ c₁ + c₂ / (n : ℝ)) atTop (𝓝 c₁) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_natCast_pow_zero c₂ le_rfl)
  have hbot_base : Tendsto (fun n : ℕ ↦ 1 + k / (n : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_natCast_pow_zero k le_rfl)
  have hbot : Tendsto (fun n : ℕ ↦ (1 + k / (n : ℝ)) ^ (3 / 2 : ℝ)) atTop (𝓝 1) := by
    have hc : Tendsto (fun n : ℕ ↦ (1 + k / (n : ℝ)) ^ (3 / 2 : ℝ)) atTop
        (𝓝 ((1 : ℝ) ^ (3 / 2 : ℝ))) :=
      (Real.continuousAt_rpow_const (1 : ℝ) (3 / 2 : ℝ) (Or.inl one_ne_zero)).tendsto.comp
        hbot_base
    simpa using hc
  have hsqrt_inv : Tendsto (fun n : ℕ ↦ 1 / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hprod := Tendsto.congr (fun _ ↦ rfl) ((htop.div hbot one_ne_zero).mul hsqrt_inv)
  simpa using hprod

end ConvergenceHelpers

/-! ### Zagreb, Gordon–Scantlebury, and Platt Indices (Section 3.1.1) -/

section ZagrebGordonPlatt

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : unitInterval} {L : ℕ → Ω → ℕ}

private lemma measurable_leafReal (hL : IsRSTLeafProcess P p L) {n : ℕ} (hn : 1 ≤ n) :
    Measurable (leafReal L n) := by
  have heq : leafReal L n = (Nat.cast : ℕ → ℝ) ∘ L n := funext (leafReal_apply L n)
  rw [heq]
  exact measurable_from_top.comp (hL.measurable n hn)

private lemma measurable_zagrebRV (hL : IsRSTLeafProcess P p L) {n : ℕ} (hn : 1 ≤ n) :
    Measurable (zagrebRV L n) := by
  have hm := measurable_leafReal hL hn
  have heq : zagrebRV L n =
      fun ω ↦ (leafReal L n ω) ^ 2 - 3 * leafReal L n ω + 4 * ((n : ℝ) + 2) :=
    funext (zagrebRV_apply L n)
  rw [heq]
  exact Measurable.add
    (Measurable.sub (Measurable.pow_const hm 2) (measurable_const.mul hm)) measurable_const

private lemma memLp_zagrebRV [IsProbabilityMeasure P] (hL : IsRSTLeafProcess P p L)
    {n : ℕ} (hn : 1 ≤ n) (q : ℝ≥0∞) :
    MemLp (zagrebRV L n) q P := by
  have h1 := hL.memLp_leafReal_pow hn 1 q
  have h2 := hL.memLp_leafReal_pow hn 2 q
  have heq : zagrebRV L n =
      fun ω ↦ (leafReal L n ω ^ 2 - 3 * leafReal L n ω ^ 1) + 4 * ((n : ℝ) + 2) := by
    ext ω; simp [zagrebRV_apply]
  rw [heq]
  exact (h2.sub (h1.const_mul 3)).add (memLp_const _)

/-- **Section 3.1.1 (`\label{sub3.1}`)**: Exact expected value of the Zagreb index $Z_n$ at stage
$n \ge 1$:
$\mathbb{E}(Z_n) = n^2 p^2 + (-3p^2 + 4p + 4)n + 2p^2 - 4p + 8$. -/
theorem zagreb_mean [IsProbabilityMeasure P] (hL : IsRSTLeafProcess P p L)
    {n : ℕ} (hn : 1 ≤ n) :
    P[zagrebRV L n] =
      (n : ℝ) ^ 2 * (p : ℝ) ^ 2 + (-3 * (p : ℝ) ^ 2 + 4 * (p : ℝ) + 4) * (n : ℝ) +
        2 * (p : ℝ) ^ 2 - 4 * (p : ℝ) + 8 := by
  have heq : zagrebRV L n =
      fun ω ↦ (leafReal L n ω ^ 2 - 3 * leafReal L n ω ^ 1) + 4 * ((n : ℝ) + 2) := by
    ext ω; simp [zagrebRV_apply]
  simp only [heq]
  have h1 := hL.integrable_leafReal_pow hn 1
  have h2 := hL.integrable_leafReal_pow hn 2
  have hadd := integral_add (h2.sub (h1.const_mul 3)) (integrable_const (4 * ((n : ℝ) + 2)))
  have hsub := integral_sub h2 (h1.const_mul 3)
  dsimp only [Pi.add_apply, Pi.sub_apply] at hadd hsub
  rw [hadd, hsub, integral_const_mul, integral_const, probReal_univ, one_smul,
    hL.integral_leafReal_pow_one hn, hL.integral_leafReal_pow_two hn]
  ring

/-- **Section 3.1.1 (`\label{sub3.1}`)**: Exact variance of the Zagreb index $Z_n$ at stage
$n \ge 1$:
$\mathbb{V}(Z_n) = (-4p^4 + 4p^3)n^3 + (22p^4 - 40p^3 + 18p^2)n^2 +
(-38p^4 + 92p^3 - 70p^2 + 16p)n + 20p^4 - 56p^3 + 52p^2 - 16p$. -/
theorem zagreb_variance [IsProbabilityMeasure P] (hL : IsRSTLeafProcess P p L)
    {n : ℕ} (hn : 1 ≤ n) :
    Var[zagrebRV L n; P] =
      (-4 * (p : ℝ) ^ 4 + 4 * (p : ℝ) ^ 3) * (n : ℝ) ^ 3 +
        (22 * (p : ℝ) ^ 4 - 40 * (p : ℝ) ^ 3 + 18 * (p : ℝ) ^ 2) * (n : ℝ) ^ 2 +
        (-38 * (p : ℝ) ^ 4 + 92 * (p : ℝ) ^ 3 - 70 * (p : ℝ) ^ 2 + 16 * (p : ℝ)) * (n : ℝ) +
        20 * (p : ℝ) ^ 4 - 56 * (p : ℝ) ^ 3 + 52 * (p : ℝ) ^ 2 - 16 * (p : ℝ) := by
  have h1 := hL.integrable_leafReal_pow hn 1
  have h2 := hL.integrable_leafReal_pow hn 2
  have h3 := hL.integrable_leafReal_pow hn 3
  have h4 := hL.integrable_leafReal_pow hn 4
  have hsq : (zagrebRV L n) ^ 2 = fun ω ↦
      leafReal L n ω ^ 4 + (-6 * leafReal L n ω ^ 3 +
        ((8 * (n : ℝ) + 25) * leafReal L n ω ^ 2 +
          ((-24 * (n : ℝ) - 48) * leafReal L n ω ^ 1 + 16 * ((n : ℝ) + 2) ^ 2))) := by
    ext ω; simp only [Pi.pow_apply, zagrebRV_apply]; ring
  rw [variance_eq_sub (memLp_zagrebRV hL hn 2)]
  simp only [hsq]
  have i4 := (h1.const_mul (-24 * (n : ℝ) - 48)).add (integrable_const (16 * ((n : ℝ) + 2) ^ 2))
  have i3 := (h2.const_mul (8 * (n : ℝ) + 25)).add i4
  have i2 := (h3.const_mul (-6)).add i3
  have ha1 := integral_add h4 i2
  have ha2 := integral_add (h3.const_mul (-6)) i3
  have ha3 := integral_add (h2.const_mul (8 * (n : ℝ) + 25)) i4
  have ha4 := integral_add (h1.const_mul (-24 * (n : ℝ) - 48))
    (integrable_const (16 * ((n : ℝ) + 2) ^ 2))
  dsimp only [Pi.add_apply] at ha1 ha2 ha3 ha4
  rw [ha1, ha2, ha3, ha4, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul,
    hL.integral_leafReal_pow_one hn, hL.integral_leafReal_pow_two hn,
    hL.integral_leafReal_pow_three hn, hL.integral_leafReal_pow_four hn,
    zagreb_mean hL hn]
  ring

/-- **Proposition 5(1) (`\label{kk}`)**: For $p \in (0, 1)$ and every $k \in \mathbb{R}$,
$\frac{Z_n - n^2 p^2}{2\sqrt{p^3(1-p)(n+k)^3}} \xrightarrow{D} N(0, 1)$ as $n \to \infty$. -/
theorem zagreb_clt_cdf [IsProbabilityMeasure P] (hL : IsRSTLeafProcess P p L) (k x : ℝ) :
    Tendsto (fun n : ℕ ↦
      P.real {ω | (zagrebRV L n ω - (n : ℝ) ^ 2 * (p : ℝ) ^ 2) /
        (2 * Real.sqrt ((p : ℝ) ^ 3 * (1 - (p : ℝ)) * ((n : ℝ) + k) ^ 3)) ≤ x})
      atTop (𝓝 (cdf (gaussianReal 0 1) x)) := by
  let N₀ : ℕ := max 2 (Nat.ceil (max 0 (-k)) + 1)
  have hN₀_ge2 : 2 ≤ N₀ := le_max_left _ _
  have hp_pos : 0 < (p : ℝ) := hL.p_pos
  have h1p_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hL.p_lt_one
  have hnk_pos_of_ge : ∀ {n : ℕ}, N₀ ≤ n → 0 < (n : ℝ) + k := fun {n} hn ↦ by
    have hgt : Nat.ceil (max 0 (-k)) + 1 ≤ n := le_trans (le_max_right _ _) hn
    have hceil : max 0 (-k) ≤ (Nat.ceil (max 0 (-k)) : ℝ) := Nat.le_ceil _
    have hn_cast : (Nat.ceil (max 0 (-k)) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hgt
    linarith [le_max_right (0 : ℝ) (-k)]
  let W : ℕ → Ω → ℝ := fun n ω ↦ if n < N₀ then 0 else standardizedLeaves L p k n ω
  let D : ℕ → ℝ := fun n ↦ Real.sqrt ((p : ℝ) * (1 - (p : ℝ)) * ((n : ℝ) + k))
  let μ : ℕ → ℝ := fun n ↦ 3 + ((n - 1 : ℕ) : ℝ) * (p : ℝ)
  let a : ℕ → ℝ := fun n ↦ if n < N₀ then 1 else (2 * μ n - 3) / (2 * ((p : ℝ) * ((n : ℝ) + k)))
  let R : ℕ → Ω → ℝ := fun n ω ↦
    if n < N₀ then 0
    else (D n ^ 2 * (W n ω) ^ 2 +
        (μ n ^ 2 - 3 * μ n + 4 * ((n : ℝ) + 2) - (n : ℝ) ^ 2 * (p : ℝ) ^ 2)) /
      (2 * ((p : ℝ) * ((n : ℝ) + k)) * D n)
  have hW_meas (n : ℕ) : Measurable (W n) := by
    dsimp [W]
    split_ifs with hlt
    · exact measurable_const
    · have hn1 : 1 ≤ n := by omega
      have heq_s : standardizedLeaves L p k n = fun ω ↦
          (leafReal L n ω - 3 - ((n - 1 : ℕ) : ℝ) * (p : ℝ)) /
            Real.sqrt ((p : ℝ) * (1 - (p : ℝ)) * ((n : ℝ) + k)) :=
        funext (standardizedLeaves_apply L p k n)
      rw [heq_s]
      exact Measurable.div_const
        (Measurable.sub_const (Measurable.sub_const (measurable_leafReal hL hn1) _) _) _
  have hR_meas (n : ℕ) : Measurable (R n) := by
    dsimp [R]
    split_ifs
    · exact measurable_const
    · exact Measurable.div_const
        (Measurable.add (Measurable.const_mul (Measurable.pow_const (hW_meas n) 2) _)
          measurable_const) _
  have hW_cdf (y : ℝ) : Tendsto (fun n ↦ P.real {ω | W n ω ≤ y}) atTop
      (𝓝 (cdf (gaussianReal 0 1) y)) := by
    refine (rst_clt_leaves_cdf hL k y).congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with n hn
    simp only [W, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hn))]
  have ha_tendsto : Tendsto a atTop (𝓝 1) := by
    have hnum : Tendsto (fun n : ℕ ↦ (2 * μ n - 3) / (2 * ((p : ℝ) * ((n : ℝ) + k))))
        atTop (𝓝 1) := by
      have heq : ∀ᶠ n : ℕ in atTop,
          (2 * μ n - 3) / (2 * ((p : ℝ) * ((n : ℝ) + k))) =
            (2 * (p : ℝ) + (3 - 2 * (p : ℝ)) / (n : ℝ) ^ 1) /
              (2 * (p : ℝ) + (2 * (p : ℝ) * k) / (n : ℝ) ^ 1) := by
        filter_upwards [eventually_ge_atTop N₀] with n hn
        have hn2 : 2 ≤ n := le_trans hN₀_ge2 hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hnk : (n : ℝ) + k ≠ 0 := (hnk_pos_of_ge hn).ne'
        dsimp [μ]
        rw [Nat.cast_sub (by omega : 1 ≤ n)]
        push_cast
        field_simp [hn0, hnk, hp_pos.ne']
        ring
      refine Tendsto.congr' (EventuallyEq.symm heq) ?_
      have ht_top : Tendsto (fun n : ℕ ↦ 2 * (p : ℝ) + (3 - 2 * (p : ℝ)) / (n : ℝ) ^ 1)
          atTop (𝓝 (2 * (p : ℝ))) := by
        simpa using tendsto_const_nhds.add
          (tendsto_const_div_natCast_pow_zero (3 - 2 * (p : ℝ)) le_rfl)
      have ht_bot : Tendsto (fun n : ℕ ↦ 2 * (p : ℝ) + (2 * (p : ℝ) * k) / (n : ℝ) ^ 1)
          atTop (𝓝 (2 * (p : ℝ))) := by
        simpa using tendsto_const_nhds.add
          (tendsto_const_div_natCast_pow_zero (2 * (p : ℝ) * k) le_rfl)
      have hdiv : Tendsto (fun n : ℕ ↦
          (2 * (p : ℝ) + (3 - 2 * (p : ℝ)) / (n : ℝ) ^ 1) /
            (2 * (p : ℝ) + (2 * (p : ℝ) * k) / (n : ℝ) ^ 1))
          atTop (𝓝 ((2 * (p : ℝ)) / (2 * (p : ℝ)))) :=
        Tendsto.congr (fun _ ↦ rfl) (ht_top.div ht_bot (mul_ne_zero two_ne_zero hp_pos.ne'))
      simpa [div_self (mul_ne_zero two_ne_zero hp_pos.ne')] using hdiv
    refine hnum.congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with n hn
    simp only [a, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hn))]
  have hR_tendsto : TendstoInMeasure P R atTop (fun _ ↦ 0) := by
    have hW2_int_of_ge : ∀ {n : ℕ}, N₀ ≤ n → Integrable (fun ω ↦ (W n ω) ^ 2) P := fun {n} hn ↦ by
      have hn1 : 1 ≤ n := by omega
      have heq : (fun ω ↦ (W n ω) ^ 2) = fun ω ↦
          (1 / D n ^ 2) * leafReal L n ω ^ 2 +
            ((-2 * (3 + ((n - 1 : ℕ) : ℝ) * (p : ℝ)) / D n ^ 2) * leafReal L n ω ^ 1 +
              (3 + ((n - 1 : ℕ) : ℝ) * (p : ℝ)) ^ 2 / D n ^ 2) := by
        ext ω
        simp only [W, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hn)),
          standardizedLeaves_apply, D, pow_one]
        ring
      simp only [heq]
      exact ((hL.integrable_leafReal_pow hn1 2).const_mul _).add
        (((hL.integrable_leafReal_pow hn1 1).const_mul _).add (integrable_const _))
    have hint_R : ∀ n, Integrable (fun ω ↦ |R n ω|) P := fun n ↦ by
      by_cases hn : N₀ ≤ n
      · have hraw : Integrable (fun ω ↦
            (D n ^ 2 * (W n ω) ^ 2 +
              (μ n ^ 2 - 3 * μ n + 4 * ((n : ℝ) + 2) - (n : ℝ) ^ 2 * (p : ℝ) ^ 2)) /
            (2 * ((p : ℝ) * ((n : ℝ) + k)) * D n)) P :=
          (((hW2_int_of_ge hn).const_mul _).add (integrable_const _)).div_const _
        have heq_n : (fun ω ↦ |R n ω|) = fun ω ↦
            |(D n ^ 2 * (W n ω) ^ 2 +
              (μ n ^ 2 - 3 * μ n + 4 * ((n : ℝ) + 2) - (n : ℝ) ^ 2 * (p : ℝ) ^ 2)) /
            (2 * ((p : ℝ) * ((n : ℝ) + k)) * D n)| := by
          ext ω; simp only [R, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hn))]
        rw [heq_n]
        exact hraw.norm
      · have heq_n : (fun ω ↦ |R n ω|) = fun _ ↦ (0 : ℝ) := by
          ext ω; simp only [R, ite_eq_left_iff.mpr (fun h ↦ absurd (not_le.mp hn) h), abs_zero]
        rw [heq_n]
        exact integrable_const 0
    let s₀ : ℝ := Real.sqrt ((p : ℝ) * (1 - (p : ℝ)))
    have hs₀_pos : 0 < s₀ := Real.sqrt_pos.mpr (by positivity)
    let q₁ : ℝ := (1 - (p : ℝ)) / (2 * s₀)
    let q₀ : ℝ := -(1 - (p : ℝ)) / (2 * s₀)
    let d₁ : ℝ := (2 * (p : ℝ) * (3 - (p : ℝ)) - 3 * (p : ℝ) + 4) / (2 * (p : ℝ) * s₀)
    let d₀ : ℝ := ((3 - (p : ℝ)) ^ 2 - 3 * (3 - (p : ℝ)) + 8) / (2 * (p : ℝ) * s₀)
    have hbound_abs : ∀ᶠ n : ℕ in atTop,
        P[fun ω ↦ |R n ω|] ≤
          (q₁ * (n : ℝ) + q₀) / Real.sqrt (((n : ℝ) + k) ^ 3) +
          |d₁ * (n : ℝ) + d₀| / Real.sqrt (((n : ℝ) + k) ^ 3) := by
      filter_upwards [eventually_ge_atTop N₀] with n hn
      have hn1 : 1 ≤ n := by omega
      have hnk : 0 < (n : ℝ) + k := hnk_pos_of_ge hn
      have hD_pos : 0 < D n := Real.sqrt_pos.mpr (by positivity)
      have hden_pos : 0 < 2 * ((p : ℝ) * ((n : ℝ) + k)) * D n := by positivity
      have hW_int : P[fun ω ↦ (W n ω) ^ 2] =
          ((n - 1 : ℕ) : ℝ) * (1 - (p : ℝ)) * (p : ℝ) / D n ^ 2 := by
        have heq_W2 : (fun ω ↦ (W n ω) ^ 2) = fun ω ↦
            (1 / D n ^ 2) * leafReal L n ω ^ 2 +
              ((-2 * (3 + ((n - 1 : ℕ) : ℝ) * (p : ℝ)) / D n ^ 2) * leafReal L n ω ^ 1 +
                (3 + ((n - 1 : ℕ) : ℝ) * (p : ℝ)) ^ 2 / D n ^ 2) := by
          ext ω
          simp only [W, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hn)),
            standardizedLeaves_apply, D, pow_one]
          ring
        simp only [heq_W2]
        have ha1 := integral_add ((hL.integrable_leafReal_pow hn1 2).const_mul (1 / D n ^ 2))
          (((hL.integrable_leafReal_pow hn1 1).const_mul
            (-2 * (3 + ((n - 1 : ℕ) : ℝ) * (p : ℝ)) / D n ^ 2)).add
            (integrable_const ((3 + ((n - 1 : ℕ) : ℝ) * (p : ℝ)) ^ 2 / D n ^ 2)))
        have ha2 := integral_add
          ((hL.integrable_leafReal_pow hn1 1).const_mul
            (-2 * (3 + ((n - 1 : ℕ) : ℝ) * (p : ℝ)) / D n ^ 2))
          (integrable_const ((3 + ((n - 1 : ℕ) : ℝ) * (p : ℝ)) ^ 2 / D n ^ 2))
        dsimp only [Pi.add_apply] at ha1 ha2
        rw [ha1, ha2, integral_const_mul, integral_const_mul, integral_const,
          probReal_univ, one_smul,
          hL.integral_leafReal_pow_one hn1, hL.integral_leafReal_pow_two hn1,
          Real.sq_sqrt (by positivity), Nat.cast_sub hn1]
        push_cast
        have hD_sq_ne : (p : ℝ) * (1 - (p : ℝ)) * ((n : ℝ) + k) ≠ 0 := by positivity
        field_simp [hD_sq_ne]
        ring
      have hD_prod : D n = s₀ * Real.sqrt ((n : ℝ) + k) := by
        dsimp [D, s₀]; rw [Real.sqrt_mul (by positivity)]
      have hsqrt_cube : Real.sqrt (((n : ℝ) + k) ^ 3) =
          ((n : ℝ) + k) * Real.sqrt ((n : ℝ) + k) := by
        rw [show ((n : ℝ) + k) ^ 3 = ((n : ℝ) + k) ^ 2 * ((n : ℝ) + k) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnk.le]
      let c_det : ℝ := |μ n ^ 2 - 3 * μ n + 4 * ((n : ℝ) + 2) - (n : ℝ) ^ 2 * (p : ℝ) ^ 2| /
        (2 * ((p : ℝ) * ((n : ℝ) + k)) * D n)
      let q_coef : ℝ := D n ^ 2 / (2 * ((p : ℝ) * ((n : ℝ) + k)) * D n)
      have hpt : ∀ ω, |R n ω| ≤ q_coef * (W n ω) ^ 2 + c_det := fun ω ↦ by
        simp only [R, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hn)), abs_div,
          abs_of_pos hden_pos, q_coef, c_det]
        calc |D n ^ 2 * (W n ω) ^ 2 +
                (μ n ^ 2 - 3 * μ n + 4 * ((n : ℝ) + 2) - (n : ℝ) ^ 2 * (p : ℝ) ^ 2)| /
              (2 * ((p : ℝ) * ((n : ℝ) + k)) * D n)
            ≤ (|D n ^ 2 * (W n ω) ^ 2| +
                |μ n ^ 2 - 3 * μ n + 4 * ((n : ℝ) + 2) - (n : ℝ) ^ 2 * (p : ℝ) ^ 2|) /
              (2 * ((p : ℝ) * ((n : ℝ) + k)) * D n) :=
              div_le_div_of_nonneg_right (abs_add_le _ _) hden_pos.le
          _ = D n ^ 2 / (2 * ((p : ℝ) * ((n : ℝ) + k)) * D n) * (W n ω) ^ 2 +
                |μ n ^ 2 - 3 * μ n + 4 * ((n : ℝ) + 2) - (n : ℝ) ^ 2 * (p : ℝ) ^ 2| /
                  (2 * ((p : ℝ) * ((n : ℝ) + k)) * D n) := by
              rw [abs_of_nonneg (by positivity : 0 ≤ D n ^ 2 * (W n ω) ^ 2)]; ring
      have hq_eq : q_coef * P[fun ω ↦ (W n ω) ^ 2] =
          (q₁ * (n : ℝ) + q₀) / Real.sqrt (((n : ℝ) + k) ^ 3) := by
        dsimp [q_coef, q₁, q₀]
        rw [hW_int, hD_prod, hsqrt_cube, Nat.cast_sub hn1]; push_cast
        have hsqrt_nk_ne : Real.sqrt ((n : ℝ) + k) ≠ 0 := (Real.sqrt_pos.mpr hnk).ne'
        field_simp [hnk.ne', hp_pos.ne', hs₀_pos.ne', hsqrt_nk_ne]; ring
      have hc_eq : c_det = |d₁ * (n : ℝ) + d₀| / Real.sqrt (((n : ℝ) + k) ^ 3) := by
        have hpoly : μ n ^ 2 - 3 * μ n + 4 * ((n : ℝ) + 2) - (n : ℝ) ^ 2 * (p : ℝ) ^ 2 =
            (2 * (p : ℝ) * s₀) * (d₁ * (n : ℝ) + d₀) := by
          dsimp [μ, d₁, d₀]; rw [Nat.cast_sub hn1]; push_cast
          field_simp [hp_pos.ne', hs₀_pos.ne']; ring
        dsimp [c_det]
        rw [hpoly, abs_mul, abs_of_pos (by positivity : 0 < 2 * (p : ℝ) * s₀),
          hD_prod, hsqrt_cube]
        have hsqrt_nk_ne : Real.sqrt ((n : ℝ) + k) ≠ 0 := (Real.sqrt_pos.mpr hnk).ne'
        field_simp [hnk.ne', hp_pos.ne', hs₀_pos.ne', hsqrt_nk_ne]
      have ha_rhs := integral_add ((hW2_int_of_ge hn).const_mul q_coef) (integrable_const c_det)
      calc P[fun ω ↦ |R n ω|]
          ≤ P[fun ω ↦ q_coef * (W n ω) ^ 2 + c_det] :=
            integral_mono (g := fun ω ↦ q_coef * (W n ω) ^ 2 + c_det) (hint_R n)
              (((hW2_int_of_ge hn).const_mul q_coef).add (integrable_const c_det)) hpt
        _ = q_coef * P[fun ω ↦ (W n ω) ^ 2] + c_det := by
            rw [ha_rhs, integral_const_mul, integral_const, probReal_univ, one_smul]
        _ = (q₁ * (n : ℝ) + q₀) / Real.sqrt (((n : ℝ) + k) ^ 3) +
              |d₁ * (n : ℝ) + d₀| / Real.sqrt (((n : ℝ) + k) ^ 3) := by
            rw [hq_eq, hc_eq]
    have hq_tend := tendsto_linear_div_sqrt_cube_zero q₁ q₀ k
    have hc_tend : Tendsto (fun n : ℕ ↦
        |d₁ * (n : ℝ) + d₀| / Real.sqrt (((n : ℝ) + k) ^ 3)) atTop (𝓝 0) := by
      have h1 := (tendsto_linear_div_sqrt_cube_zero d₁ d₀ k).abs
      rw [abs_zero] at h1
      refine h1.congr fun n ↦ ?_
      rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsum_tend : Tendsto (fun n : ℕ ↦
        (q₁ * (n : ℝ) + q₀) / Real.sqrt (((n : ℝ) + k) ^ 3) +
        |d₁ * (n : ℝ) + d₀| / Real.sqrt (((n : ℝ) + k) ^ 3)) atTop (𝓝 0) := by
      simpa using hq_tend.add hc_tend
    exact tendstoInMeasure_zero_of_tendsto_integral_abs hR_meas hint_R
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tend
        (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) hbound_abs)
  have hmain := tendsto_cdf_gaussian_of_affine_perturbation hW_cdf ha_tendsto hR_tendsto x
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop N₀] with n hn
  have hnot : ¬ n < N₀ := not_lt.mpr hn
  have hnk_pos : 0 < (n : ℝ) + k := hnk_pos_of_ge hn
  have hden_eq : 2 * Real.sqrt ((p : ℝ) ^ 3 * (1 - (p : ℝ)) * ((n : ℝ) + k) ^ 3) =
      2 * ((p : ℝ) * ((n : ℝ) + k)) * D n := by
    have hprod_nonneg : 0 ≤ (p : ℝ) * ((n : ℝ) + k) := by positivity
    have hinner : (p : ℝ) ^ 3 * (1 - (p : ℝ)) * ((n : ℝ) + k) ^ 3 =
        ((p : ℝ) * ((n : ℝ) + k)) ^ 2 * ((p : ℝ) * (1 - (p : ℝ)) * ((n : ℝ) + k)) := by ring
    rw [hinner, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hprod_nonneg]; dsimp [D]; ring
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, hden_eq]
  suffices h_eq : a n * W n ω + R n ω =
      (zagrebRV L n ω - (n : ℝ) ^ 2 * (p : ℝ) ^ 2) / (2 * ((p : ℝ) * ((n : ℝ) + k)) * D n) by
    rw [h_eq]
  simp only [a, W, R, μ, D, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
    standardizedLeaves_apply, zagrebRV_apply]
  have hden_ne : 2 * ((p : ℝ) * ((n : ℝ) + k)) *
      Real.sqrt ((p : ℝ) * (1 - (p : ℝ)) * ((n : ℝ) + k)) ≠ 0 := by positivity
  field_simp [hden_ne]
  ring

private lemma tendsto_eLpNorm_affine_zagreb_div_pow_two_zero [IsProbabilityMeasure P] (c d : ℝ)
    (hL : IsRSTLeafProcess P p L) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦
      eLpNorm (fun ω ↦ (c * zagrebRV L n ω + d * ((n : ℝ) + 2)) / (n : ℝ) ^ 2 - c * (p : ℝ) ^ 2)
        (ENNReal.ofReal r) P)
      atTop (𝓝 0) := by
  let X : ℕ → Ω → ℝ := fun n ω ↦ c * zagrebRV L n ω + d * ((n : ℝ) + 2)
  have hmean : Tendsto (fun n : ℕ ↦ P[X n] / (n : ℝ) ^ 2) atTop (𝓝 (c * (p : ℝ) ^ 2)) := by
    have heq : ∀ᶠ n : ℕ in atTop,
        P[X n] / (n : ℝ) ^ 2 - c * (p : ℝ) ^ 2 =
          ((c * (p : ℝ) ^ 2) * (n : ℝ) ^ 2 +
            (c * (-3 * (p : ℝ) ^ 2 + 4 * (p : ℝ) + 4) + d) * (n : ℝ) +
            (c * (2 * (p : ℝ) ^ 2 - 4 * (p : ℝ) + 8) + 2 * d)) / (n : ℝ) ^ 2 -
            c * (p : ℝ) ^ 2 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hZ := (memLp_zagrebRV hL hn 1).integrable le_rfl
      have hadd := integral_add (hZ.const_mul c) (integrable_const (d * ((n : ℝ) + 2)))
      have hX_int : P[X n] = c * P[zagrebRV L n] + d * ((n : ℝ) + 2) := by
        dsimp [X]; rw [hadd, integral_const_mul, integral_const, probReal_univ, one_smul]
      rw [hX_int, zagreb_mean hL hn]; ring
    have h0 := (tendsto_poly_div_pow_two_zero (c * (p : ℝ) ^ 2)
      (c * (-3 * (p : ℝ) ^ 2 + 4 * (p : ℝ) + 4) + d)
      (c * (2 * (p : ℝ) ^ 2 - 4 * (p : ℝ) + 8) + 2 * d)).congr' (EventuallyEq.symm heq)
    have h2 : Tendsto (fun n : ℕ ↦ P[X n] / (n : ℝ) ^ 2 - c * (p : ℝ) ^ 2 + c * (p : ℝ) ^ 2)
        atTop (𝓝 (0 + c * (p : ℝ) ^ 2)) :=
      Tendsto.congr (fun _ ↦ rfl) (h0.add_const (c * (p : ℝ) ^ 2))
    simpa only [sub_add_cancel, zero_add] using h2
  have hvar : Tendsto (fun n : ℕ ↦ Var[X n; P] / (n : ℝ) ^ (2 * 2)) atTop (𝓝 0) := by
    have heq : ∀ᶠ n : ℕ in atTop,
        Var[X n; P] / (n : ℝ) ^ (2 * 2) =
          ((c ^ 2 * (-4 * (p : ℝ) ^ 4 + 4 * (p : ℝ) ^ 3)) * (n : ℝ) ^ 3 +
            (c ^ 2 * (22 * (p : ℝ) ^ 4 - 40 * (p : ℝ) ^ 3 + 18 * (p : ℝ) ^ 2)) * (n : ℝ) ^ 2 +
            (c ^ 2 * (-38 * (p : ℝ) ^ 4 + 92 * (p : ℝ) ^ 3 - 70 * (p : ℝ) ^ 2 + 16 * (p : ℝ))) *
              (n : ℝ) +
            (c ^ 2 * (20 * (p : ℝ) ^ 4 - 56 * (p : ℝ) ^ 3 + 52 * (p : ℝ) ^ 2 - 16 * (p : ℝ)))) /
            (n : ℝ) ^ 4 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hX_var : Var[X n; P] = c ^ 2 * Var[zagrebRV L n; P] := by
        dsimp [X]
        rw [variance_add_const ((measurable_zagrebRV hL hn).const_mul c).aestronglyMeasurable _,
          variance_const_mul]
      rw [hX_var, zagreb_variance hL hn]; ring
    exact (tendsto_poly_div_pow_four_zero
      (c ^ 2 * (-4 * (p : ℝ) ^ 4 + 4 * (p : ℝ) ^ 3))
      (c ^ 2 * (22 * (p : ℝ) ^ 4 - 40 * (p : ℝ) ^ 3 + 18 * (p : ℝ) ^ 2))
      (c ^ 2 * (-38 * (p : ℝ) ^ 4 + 92 * (p : ℝ) ^ 3 - 70 * (p : ℝ) ^ 2 + 16 * (p : ℝ)))
      (c ^ 2 * (20 * (p : ℝ) ^ 4 - 56 * (p : ℝ) ^ 3 + 52 * (p : ℝ) ^ 2 - 16 * (p : ℝ)))).congr'
      (EventuallyEq.symm heq)
  let M : ℝ := 15 * |c| + 3 * |d| + |c|
  have hbound : ∀ᶠ n : ℕ in atTop, ∀ ω, |X n ω / (n : ℝ) ^ 2 - c * (p : ℝ) ^ 2| ≤ M := by
    filter_upwards [eventually_ge_atTop 1] with n hn ω
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : 0 < (n : ℝ) := by linarith
    have hn2_pos : 0 < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
    have hL_nn : 0 ≤ leafReal L n ω := by rw [leafReal_apply]; exact Nat.cast_nonneg _
    have hL_le : leafReal L n ω ≤ 3 * (n : ℝ) := by
      have hb : (L n ω : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast (hL.bounds n hn ω).2
      rw [leafReal_apply]; linarith
    have hZ_lo : -3 * (3 * (n : ℝ)) ≤ zagrebRV L n ω := by
      rw [zagrebRV_apply]; nlinarith [sq_nonneg (leafReal L n ω)]
    have hZ_hi : zagrebRV L n ω ≤ 15 * (n : ℝ) ^ 2 := by
      rw [zagrebRV_apply]; nlinarith
    have hZ_abs : |zagrebRV L n ω| ≤ 15 * (n : ℝ) ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith
    have hp_nn : 0 ≤ (p : ℝ) ^ 2 := sq_nonneg _
    have hp_le : (p : ℝ) ^ 2 ≤ 1 := pow_le_one₀ hL.p_pos.le hL.p_lt_one.le
    calc |X n ω / (n : ℝ) ^ 2 - c * (p : ℝ) ^ 2|
        ≤ |X n ω / (n : ℝ) ^ 2| + |c * (p : ℝ) ^ 2| := abs_sub _ _
      _ ≤ (|c| * |zagrebRV L n ω| + |d| * |(n : ℝ) + 2|) / (n : ℝ) ^ 2 + |c| * |(p : ℝ) ^ 2| := by
          rw [abs_div, abs_of_pos hn2_pos, abs_mul]
          gcongr
          dsimp [X]
          calc |c * zagrebRV L n ω + d * ((n : ℝ) + 2)|
              ≤ |c * zagrebRV L n ω| + |d * ((n : ℝ) + 2)| := abs_add_le _ _
            _ = |c| * |zagrebRV L n ω| + |d| * |(n : ℝ) + 2| := by rw [abs_mul, abs_mul]
      _ ≤ (|c| * (15 * (n : ℝ) ^ 2) + |d| * (3 * (n : ℝ) ^ 2)) / (n : ℝ) ^ 2 + |c| * 1 := by
          have habs_n2 : |(n : ℝ) + 2| ≤ 3 * (n : ℝ) ^ 2 := by
            rw [abs_of_pos (by positivity)]; nlinarith
          have habs_p2 : |(p : ℝ) ^ 2| ≤ 1 := by
            rw [abs_of_nonneg hp_nn]; exact hp_le
          gcongr
      _ = M := by
          dsimp [M]
          field_simp [hn2_pos.ne']
  exact tendsto_eLpNorm_div_pow_zero (by norm_num : 1 ≤ 2) hr
    (fun n hn ↦ Measurable.add (Measurable.const_mul (measurable_zagrebRV hL hn) c)
      measurable_const)
    (fun n hn ↦ ((memLp_zagrebRV hL hn 2).const_mul c).add (memLp_const _))
    hmean hvar hbound

/-- **Proposition 5(2) (`\label{kk}`)**: For $p \in (0, 1)$ and every $r > 0$,
$\frac{Z_n}{n^2} \xrightarrow{L_r} p^2$ as $n \to \infty$. -/
theorem zagreb_tendsto_Lp [IsProbabilityMeasure P] (hL : IsRSTLeafProcess P p L)
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦
      eLpNorm (fun ω ↦ zagrebRV L n ω / (n : ℝ) ^ 2 - (p : ℝ) ^ 2) (ENNReal.ofReal r) P)
      atTop (𝓝 0) := by
  convert tendsto_eLpNorm_affine_zagreb_div_pow_two_zero 1 0 hL hr using 4
  ring

/-- **Section 3.1.1**: Exact expected value of the Gordon–Scantlebury index $S_n$ at stage
$n \ge 1$:
$\mathbb{E}(S_n) = \frac{n^2 p^2}{2} + (-\frac{3}{2}p^2 + 2p + 1)n + p^2 - 2p + 2$. -/
theorem gordonScantlebury_mean [IsProbabilityMeasure P] (hL : IsRSTLeafProcess P p L)
    {n : ℕ} (hn : 1 ≤ n) :
    P[gordonScantleburyRV L n] =
      (n : ℝ) ^ 2 * (p : ℝ) ^ 2 / 2 +
        (-(3 / 2 : ℝ) * (p : ℝ) ^ 2 + 2 * (p : ℝ) + 1) * (n : ℝ) +
        (p : ℝ) ^ 2 - 2 * (p : ℝ) + 2 := by
  have hZ := (memLp_zagrebRV hL hn 1).integrable le_rfl
  have heq : gordonScantleburyRV L n = fun ω ↦ zagrebRV L n ω / 2 - ((n : ℝ) + 2) :=
    funext (gordonScantleburyRV_apply L n)
  simp only [heq]
  have hsub := integral_sub (hZ.div_const 2) (integrable_const ((n : ℝ) + 2))
  rw [hsub, integral_div, integral_const, probReal_univ, one_smul, zagreb_mean hL hn]
  ring

/-- **Section 3.1.1**: Exact variance of the Gordon–Scantlebury index $S_n$ at stage $n \ge 1$:
$\mathbb{V}(S_n) = (-p^4 + p^3)n^3 + (\frac{11}{2}p^4 - 10p^3 + \frac{9}{2}p^2)n^2 +
(-\frac{19}{2}p^4 + 23p^3 - \frac{35}{2}p^2 + 4p)n + 5p^4 - 14p^3 + 13p^2 - 4p$. -/
theorem gordonScantlebury_variance [IsProbabilityMeasure P] (hL : IsRSTLeafProcess P p L)
    {n : ℕ} (hn : 1 ≤ n) :
    Var[gordonScantleburyRV L n; P] =
      (-(p : ℝ) ^ 4 + (p : ℝ) ^ 3) * (n : ℝ) ^ 3 +
        ((11 / 2 : ℝ) * (p : ℝ) ^ 4 - 10 * (p : ℝ) ^ 3 +
          (9 / 2 : ℝ) * (p : ℝ) ^ 2) * (n : ℝ) ^ 2 +
        (-(19 / 2 : ℝ) * (p : ℝ) ^ 4 + 23 * (p : ℝ) ^ 3 - (35 / 2 : ℝ) * (p : ℝ) ^ 2 +
          4 * (p : ℝ)) * (n : ℝ) +
        5 * (p : ℝ) ^ 4 - 14 * (p : ℝ) ^ 3 + 13 * (p : ℝ) ^ 2 - 4 * (p : ℝ) := by
  have heq : gordonScantleburyRV L n = fun ω ↦ (1 / 2 : ℝ) * zagrebRV L n ω - ((n : ℝ) + 2) := by
    ext ω; rw [gordonScantleburyRV_apply]; ring
  rw [heq, variance_sub_const ((measurable_zagrebRV hL hn).const_mul _).aestronglyMeasurable _,
    variance_const_mul, zagreb_variance hL hn]
  ring

/-- **Proposition 6(1) (`\label{p8}`)**: For $p \in (0, 1)$ and every $k \in \mathbb{R}$,
$\frac{S_n - \frac{n^2 p^2}{2}}{\sqrt{p^3(1-p)(n+k)^3}} \xrightarrow{D} N(0, 1)$
as $n \to \infty$. -/
theorem gordonScantlebury_clt_cdf [IsProbabilityMeasure P] (hL : IsRSTLeafProcess P p L)
    (k x : ℝ) :
    Tendsto (fun n : ℕ ↦
      P.real {ω | (gordonScantleburyRV L n ω - (n : ℝ) ^ 2 * (p : ℝ) ^ 2 / 2) /
        Real.sqrt ((p : ℝ) ^ 3 * (1 - (p : ℝ)) * ((n : ℝ) + k) ^ 3) ≤ x})
      atTop (𝓝 (cdf (gaussianReal 0 1) x)) := by
  let N₀ : ℕ := max 2 (Nat.ceil (max 0 (-k)) + 1)
  have hp_pos : 0 < (p : ℝ) := hL.p_pos
  have h1p_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hL.p_lt_one
  let W : ℕ → Ω → ℝ := fun n ω ↦
    if n < N₀ then 0
    else (zagrebRV L n ω - (n : ℝ) ^ 2 * (p : ℝ) ^ 2) /
      (2 * Real.sqrt ((p : ℝ) ^ 3 * (1 - (p : ℝ)) * ((n : ℝ) + k) ^ 3))
  let R : ℕ → Ω → ℝ := fun n _ ↦
    if n < N₀ then 0
    else -((n : ℝ) + 2) / Real.sqrt ((p : ℝ) ^ 3 * (1 - (p : ℝ)) * ((n : ℝ) + k) ^ 3)
  have hW_cdf (y : ℝ) : Tendsto (fun n ↦ P.real {ω | W n ω ≤ y}) atTop
      (𝓝 (cdf (gaussianReal 0 1) y)) := by
    refine (zagreb_clt_cdf hL k y).congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with n hn
    simp only [W, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hn))]
  have hR_tendsto : TendstoInMeasure P R atTop (fun _ ↦ 0) := by
    let s₀ : ℝ := Real.sqrt ((p : ℝ) ^ 3 * (1 - (p : ℝ)))
    have hs₀_pos : 0 < s₀ := Real.sqrt_pos.mpr (by positivity)
    have hdet : Tendsto (fun n : ℕ ↦
        if n < N₀ then (0 : ℝ)
        else -((n : ℝ) + 2) / Real.sqrt ((p : ℝ) ^ 3 * (1 - (p : ℝ)) * ((n : ℝ) + k) ^ 3))
        atTop (𝓝 0) := by
      have heq : ∀ᶠ n : ℕ in atTop,
          (if n < N₀ then (0 : ℝ)
          else -((n : ℝ) + 2) / Real.sqrt ((p : ℝ) ^ 3 * (1 - (p : ℝ)) * ((n : ℝ) + k) ^ 3)) =
          ((-1 / s₀) * (n : ℝ) + (-2 / s₀)) / Real.sqrt (((n : ℝ) + k) ^ 3) := by
        filter_upwards [eventually_ge_atTop N₀] with n hn
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hn))]
        have hnk_pos : 0 < (n : ℝ) + k := by
          have hgt : Nat.ceil (max 0 (-k)) + 1 ≤ n := le_trans (le_max_right _ _) hn
          have hceil : max 0 (-k) ≤ (Nat.ceil (max 0 (-k)) : ℝ) := Nat.le_ceil _
          have hn_cast : (Nat.ceil (max 0 (-k)) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hgt
          linarith [le_max_right (0 : ℝ) (-k)]
        have hsplit : Real.sqrt ((p : ℝ) ^ 3 * (1 - (p : ℝ)) * ((n : ℝ) + k) ^ 3) =
            s₀ * Real.sqrt (((n : ℝ) + k) ^ 3) := by
          dsimp [s₀]; rw [Real.sqrt_mul (by positivity)]
        rw [hsplit]; field_simp [hs₀_pos.ne']; ring
      refine Tendsto.congr' (EventuallyEq.symm heq) ?_
      exact tendsto_linear_div_sqrt_cube_zero (-1 / s₀) (-2 / s₀) k
    have habs_tend : Tendsto (fun n : ℕ ↦ P[fun ω ↦ |R n ω|]) atTop (𝓝 0) := by
      have heq_int : (fun n : ℕ ↦ P[fun ω ↦ |R n ω|]) = fun n : ℕ ↦
          |if n < N₀ then (0 : ℝ)
          else -((n : ℝ) + 2) / Real.sqrt ((p : ℝ) ^ 3 * (1 - (p : ℝ)) * ((n : ℝ) + k) ^ 3)| := by
        ext n; dsimp [R]; rw [integral_const, probReal_univ, one_smul]
      rw [heq_int]
      have h1 := hdet.abs
      rw [abs_zero] at h1
      exact h1
    exact tendstoInMeasure_zero_of_tendsto_integral_abs
      (fun _ ↦ measurable_const)
      (fun n ↦ by dsimp [R]; exact integrable_const _)
      habs_tend
  have hmain := tendsto_cdf_gaussian_of_affine_perturbation hW_cdf tendsto_const_nhds hR_tendsto x
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop N₀] with n hn
  have hnot : ¬ n < N₀ := not_lt.mpr hn
  have hnk_pos : 0 < (n : ℝ) + k := by
    have hgt : Nat.ceil (max 0 (-k)) + 1 ≤ n := le_trans (le_max_right _ _) hn
    have hceil : max 0 (-k) ≤ (Nat.ceil (max 0 (-k)) : ℝ) := Nat.le_ceil _
    have hn_cast : (Nat.ceil (max 0 (-k)) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hgt
    linarith [le_max_right (0 : ℝ) (-k)]
  have hsqrt_ne : Real.sqrt ((p : ℝ) ^ 3 * (1 - (p : ℝ)) * ((n : ℝ) + k) ^ 3) ≠ 0 := by
    positivity
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  suffices h_eq : 1 * W n ω + R n ω =
      (gordonScantleburyRV L n ω - (n : ℝ) ^ 2 * (p : ℝ) ^ 2 / 2) /
        Real.sqrt ((p : ℝ) ^ 3 * (1 - (p : ℝ)) * ((n : ℝ) + k) ^ 3) by
    rw [h_eq]
  simp only [W, R, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), gordonScantleburyRV_apply]
  field_simp [two_ne_zero, hsqrt_ne]
  ring

/-- **Proposition 6(2) (`\label{p8}`)**: For $p \in (0, 1)$ and every $r > 0$,
$\frac{S_n}{n^2} \xrightarrow{L_r} \frac{p^2}{2}$ as $n \to \infty$. -/
theorem gordonScantlebury_tendsto_Lp [IsProbabilityMeasure P] (hL : IsRSTLeafProcess P p L)
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦
      eLpNorm (fun ω ↦ gordonScantleburyRV L n ω / (n : ℝ) ^ 2 - (p : ℝ) ^ 2 / 2)
        (ENNReal.ofReal r) P)
      atTop (𝓝 0) := by
  convert tendsto_eLpNorm_affine_zagreb_div_pow_two_zero
    (1 / 2 : ℝ) (-1) hL hr using 4
  rw [gordonScantleburyRV_apply]; ring

/-- **Section 3.1.1**: Exact expected value of the Platt index $P_n = 2 S_n$ at stage $n \ge 1$:
$\mathbb{E}(P_n) = n^2 p^2 + (-3p^2 + 4p + 2)n + 2p^2 - 4p + 4$. -/
theorem platt_mean [IsProbabilityMeasure P] (hL : IsRSTLeafProcess P p L)
    {n : ℕ} (hn : 1 ≤ n) :
    P[plattRV L n] =
      (n : ℝ) ^ 2 * (p : ℝ) ^ 2 + (-3 * (p : ℝ) ^ 2 + 4 * (p : ℝ) + 2) * (n : ℝ) +
        2 * (p : ℝ) ^ 2 - 4 * (p : ℝ) + 4 := by
  have heq : plattRV L n = fun ω ↦ 2 * gordonScantleburyRV L n ω :=
    funext (plattRV_apply L n)
  rw [heq, integral_const_mul, gordonScantlebury_mean hL hn]
  ring

/-- **Section 3.1.1**: Exact variance of the Platt index $P_n$ at stage $n \ge 1$:
$\mathbb{V}(P_n) = \mathbb{V}(Z_n)$. -/
theorem platt_variance [IsProbabilityMeasure P] (hL : IsRSTLeafProcess P p L)
    {n : ℕ} (hn : 1 ≤ n) :
    Var[plattRV L n; P] = Var[zagrebRV L n; P] := by
  have heq : plattRV L n = fun ω ↦ 2 * gordonScantleburyRV L n ω :=
    funext (plattRV_apply L n)
  rw [heq, variance_const_mul, gordonScantlebury_variance hL hn, zagreb_variance hL hn]
  ring

/-- **Proposition 7(1)**: For $p \in (0, 1)$ and every $k \in \mathbb{R}$,
$\frac{P_n - n^2 p^2}{2\sqrt{p^3(1-p)(n+k)^3}} \xrightarrow{D} N(0, 1)$ as $n \to \infty$. -/
theorem platt_clt_cdf [IsProbabilityMeasure P] (hL : IsRSTLeafProcess P p L) (k x : ℝ) :
    Tendsto (fun n : ℕ ↦
      P.real {ω | (plattRV L n ω - (n : ℝ) ^ 2 * (p : ℝ) ^ 2) /
        (2 * Real.sqrt ((p : ℝ) ^ 3 * (1 - (p : ℝ)) * ((n : ℝ) + k) ^ 3)) ≤ x})
      atTop (𝓝 (cdf (gaussianReal 0 1) x)) := by
  refine (gordonScantlebury_clt_cdf hL k x).congr fun n ↦ ?_
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, plattRV_apply]
  suffices h_eq : (gordonScantleburyRV L n ω - (n : ℝ) ^ 2 * (p : ℝ) ^ 2 / 2) /
      Real.sqrt ((p : ℝ) ^ 3 * (1 - (p : ℝ)) * ((n : ℝ) + k) ^ 3) =
      (2 * gordonScantleburyRV L n ω - (n : ℝ) ^ 2 * (p : ℝ) ^ 2) /
      (2 * Real.sqrt ((p : ℝ) ^ 3 * (1 - (p : ℝ)) * ((n : ℝ) + k) ^ 3)) by
    rw [h_eq]
  ring

/-- **Proposition 7(2)**: For $p \in (0, 1)$ and every $r > 0$,
$\frac{P_n}{n^2} \xrightarrow{L_r} p^2$ as $n \to \infty$. -/
theorem platt_tendsto_Lp [IsProbabilityMeasure P] (hL : IsRSTLeafProcess P p L)
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦
      eLpNorm (fun ω ↦ plattRV L n ω / (n : ℝ) ^ 2 - (p : ℝ) ^ 2) (ENNReal.ofReal r) P)
      atTop (𝓝 0) := by
  convert tendsto_eLpNorm_affine_zagreb_div_pow_two_zero 1 (-2) hL hr using 4
  rw [plattRV_apply, gordonScantleburyRV_apply]; ring

end ZagrebGordonPlatt

/-! ### Forgotten Topological Index (Section 3.1.2) -/

section ForgottenIndex

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {p : unitInterval} {L : ℕ → Ω → ℕ}

omit [IsProbabilityMeasure P] in
private lemma measurable_forgottenRV (hL : IsRSTLeafProcess P p L) {n : ℕ} (hn : 1 ≤ n) :
    Measurable (forgottenRV L n) := by
  have hm := measurable_leafReal hL hn
  have heq : forgottenRV L n =
      fun ω ↦ (leafReal L n ω) ^ 3 - 7 * leafReal L n ω + 8 * ((n : ℝ) + 2) :=
    funext (forgottenRV_apply L n)
  rw [heq]
  exact Measurable.add
    (Measurable.sub (Measurable.pow_const hm 3) (measurable_const.mul hm)) measurable_const

private lemma memLp_forgottenRV (hL : IsRSTLeafProcess P p L) {n : ℕ} (hn : 1 ≤ n) (q : ℝ≥0∞) :
    MemLp (forgottenRV L n) q P := by
  have h1 := hL.memLp_leafReal_pow hn 1 q
  have h3 := hL.memLp_leafReal_pow hn 3 q
  have heq : forgottenRV L n =
      fun ω ↦ (leafReal L n ω ^ 3 - 7 * leafReal L n ω ^ 1) + 8 * ((n : ℝ) + 2) := by
    ext ω; simp [forgottenRV_apply]
  rw [heq]
  exact (h3.sub (h1.const_mul 7)).add (memLp_const _)

/-- **Section 3.1.2**: Exact expected value of the forgotten topological index $F_n$ at stage
$n \ge 1$:
$\mathbb{E}(F_n) = n^3 p^3 + (12p^2 - 6p^3)n^2 + (11p^3 - 36p^2 + 30p + 8)n -
6p^3 + 24p^2 - 30p + 22$. -/
theorem forgotten_mean (hL : IsRSTLeafProcess P p L) {n : ℕ} (hn : 1 ≤ n) :
    P[forgottenRV L n] =
      (n : ℝ) ^ 3 * (p : ℝ) ^ 3 + (12 * (p : ℝ) ^ 2 - 6 * (p : ℝ) ^ 3) * (n : ℝ) ^ 2 +
        (11 * (p : ℝ) ^ 3 - 36 * (p : ℝ) ^ 2 + 30 * (p : ℝ) + 8) * (n : ℝ) -
        6 * (p : ℝ) ^ 3 + 24 * (p : ℝ) ^ 2 - 30 * (p : ℝ) + 22 := by
  have h1 := hL.integrable_leafReal_pow hn 1
  have h3 := hL.integrable_leafReal_pow hn 3
  have heq : forgottenRV L n =
      fun ω ↦ (leafReal L n ω ^ 3 - 7 * leafReal L n ω ^ 1) + 8 * ((n : ℝ) + 2) := by
    ext ω; simp [forgottenRV_apply]
  simp only [heq]
  have hadd := integral_add (h3.sub (h1.const_mul 7)) (integrable_const (8 * ((n : ℝ) + 2)))
  have hsub := integral_sub h3 (h1.const_mul 7)
  dsimp only [Pi.add_apply, Pi.sub_apply] at hadd hsub
  rw [hadd, hsub, integral_const_mul, integral_const, probReal_univ, one_smul,
    hL.integral_leafReal_pow_one hn, hL.integral_leafReal_pow_three hn]
  ring

/-- **Section 3.1.2**: Exact variance of the forgotten topological index $F_n$ at stage $n \ge 1$:
$\mathbb{V}(F_n) = 9p^5(1-p)n^5 - 9p^4(1-p)(13p-18)n^4 + 3p^3(1-p)(197p^2-490p+302)n^3 -
9p^2(1-p)(159p^3-530p^2+572p-192)n^2 - 6p(1-p)^2(272p^3-803p^2+714p-150)n +
36p(1-p)^2(19p^3-64p^2+71p-25)$. -/
theorem forgotten_variance (hL : IsRSTLeafProcess P p L) {n : ℕ} (hn : 1 ≤ n) :
    Var[forgottenRV L n; P] =
      9 * (p : ℝ) ^ 5 * (1 - (p : ℝ)) * (n : ℝ) ^ 5 -
        9 * (p : ℝ) ^ 4 * (1 - (p : ℝ)) * (13 * (p : ℝ) - 18) * (n : ℝ) ^ 4 +
        3 * (p : ℝ) ^ 3 * (1 - (p : ℝ)) * (197 * (p : ℝ) ^ 2 - 490 * (p : ℝ) + 302) *
          (n : ℝ) ^ 3 -
        9 * (p : ℝ) ^ 2 * (1 - (p : ℝ)) *
          (159 * (p : ℝ) ^ 3 - 530 * (p : ℝ) ^ 2 + 572 * (p : ℝ) - 192) * (n : ℝ) ^ 2 -
        6 * (p : ℝ) * (1 - (p : ℝ)) ^ 2 *
          (272 * (p : ℝ) ^ 3 - 803 * (p : ℝ) ^ 2 + 714 * (p : ℝ) - 150) * (n : ℝ) +
        36 * (p : ℝ) * (1 - (p : ℝ)) ^ 2 *
          (19 * (p : ℝ) ^ 3 - 64 * (p : ℝ) ^ 2 + 71 * (p : ℝ) - 25) := by
  have h1 := hL.integrable_leafReal_pow hn 1
  have h2 := hL.integrable_leafReal_pow hn 2
  have h3 := hL.integrable_leafReal_pow hn 3
  have h4 := hL.integrable_leafReal_pow hn 4
  have h6 := hL.integrable_leafReal_pow hn 6
  have hsq : (forgottenRV L n) ^ 2 = fun ω ↦
      leafReal L n ω ^ 6 + (-14 * leafReal L n ω ^ 4 +
        ((16 * (n : ℝ) + 32) * leafReal L n ω ^ 3 +
          (49 * leafReal L n ω ^ 2 +
            ((-112 * (n : ℝ) - 224) * leafReal L n ω ^ 1 + 64 * ((n : ℝ) + 2) ^ 2)))) := by
    ext ω; simp only [Pi.pow_apply, forgottenRV_apply]; ring
  rw [variance_eq_sub (memLp_forgottenRV hL hn 2)]
  simp only [hsq]
  have i5 := (h1.const_mul (-112 * (n : ℝ) - 224)).add (integrable_const (64 * ((n : ℝ) + 2) ^ 2))
  have i4 := (h2.const_mul 49).add i5
  have i3 := (h3.const_mul (16 * (n : ℝ) + 32)).add i4
  have i2 := (h4.const_mul (-14)).add i3
  have ha1 := integral_add h6 i2
  have ha2 := integral_add (h4.const_mul (-14)) i3
  have ha3 := integral_add (h3.const_mul (16 * (n : ℝ) + 32)) i4
  have ha4 := integral_add (h2.const_mul 49) i5
  have ha5 := integral_add (h1.const_mul (-112 * (n : ℝ) - 224))
    (integrable_const (64 * ((n : ℝ) + 2) ^ 2))
  dsimp only [Pi.add_apply] at ha1 ha2 ha3 ha4 ha5
  rw [ha1, ha2, ha3, ha4, ha5,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul,
    hL.integral_leafReal_pow_one hn, hL.integral_leafReal_pow_two hn,
    hL.integral_leafReal_pow_three hn, hL.integral_leafReal_pow_four hn,
    hL.integral_leafReal_pow_six hn, forgotten_mean hL hn]
  ring

/-- **Corollary 3**: For $p \in (0, 1)$ and every $r > 0$,
$\frac{F_n}{n^3} \xrightarrow{L_r} p^3$ as $n \to \infty$. -/
theorem forgotten_tendsto_Lp (hL : IsRSTLeafProcess P p L) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦
      eLpNorm (fun ω ↦ forgottenRV L n ω / (n : ℝ) ^ 3 - (p : ℝ) ^ 3) (ENNReal.ofReal r) P)
      atTop (𝓝 0) := by
  have hmean : Tendsto (fun n : ℕ ↦ P[forgottenRV L n] / (n : ℝ) ^ 3) atTop (𝓝 ((p : ℝ) ^ 3)) := by
    have heq : ∀ᶠ n : ℕ in atTop,
        P[forgottenRV L n] / (n : ℝ) ^ 3 - (p : ℝ) ^ 3 =
          ((p : ℝ) ^ 3 * (n : ℝ) ^ 3 + (12 * (p : ℝ) ^ 2 - 6 * (p : ℝ) ^ 3) * (n : ℝ) ^ 2 +
            (11 * (p : ℝ) ^ 3 - 36 * (p : ℝ) ^ 2 + 30 * (p : ℝ) + 8) * (n : ℝ) +
            (-6 * (p : ℝ) ^ 3 + 24 * (p : ℝ) ^ 2 - 30 * (p : ℝ) + 22)) / (n : ℝ) ^ 3 -
            (p : ℝ) ^ 3 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [forgotten_mean hL hn]; ring
    have h0 := (tendsto_poly_div_pow_three_zero ((p : ℝ) ^ 3)
      (12 * (p : ℝ) ^ 2 - 6 * (p : ℝ) ^ 3)
      (11 * (p : ℝ) ^ 3 - 36 * (p : ℝ) ^ 2 + 30 * (p : ℝ) + 8)
      (-6 * (p : ℝ) ^ 3 + 24 * (p : ℝ) ^ 2 - 30 * (p : ℝ) + 22)).congr' (EventuallyEq.symm heq)
    have h2 : Tendsto (fun n : ℕ ↦ P[forgottenRV L n] / (n : ℝ) ^ 3 - (p : ℝ) ^ 3 + (p : ℝ) ^ 3)
        atTop (𝓝 (0 + (p : ℝ) ^ 3)) :=
      Tendsto.congr (fun _ ↦ rfl) (h0.add_const ((p : ℝ) ^ 3))
    simpa only [sub_add_cancel, zero_add] using h2
  have hvar : Tendsto (fun n : ℕ ↦ Var[forgottenRV L n; P] / (n : ℝ) ^ (2 * 3)) atTop (𝓝 0) := by
    have heq : ∀ᶠ n : ℕ in atTop,
        Var[forgottenRV L n; P] / (n : ℝ) ^ (2 * 3) =
          ((9 * (p : ℝ) ^ 5 * (1 - (p : ℝ))) * (n : ℝ) ^ 5 +
            (-9 * (p : ℝ) ^ 4 * (1 - (p : ℝ)) * (13 * (p : ℝ) - 18)) * (n : ℝ) ^ 4 +
            (3 * (p : ℝ) ^ 3 * (1 - (p : ℝ)) *
              (197 * (p : ℝ) ^ 2 - 490 * (p : ℝ) + 302)) * (n : ℝ) ^ 3 +
            (-9 * (p : ℝ) ^ 2 * (1 - (p : ℝ)) *
              (159 * (p : ℝ) ^ 3 - 530 * (p : ℝ) ^ 2 + 572 * (p : ℝ) - 192)) * (n : ℝ) ^ 2 +
            (-6 * (p : ℝ) * (1 - (p : ℝ)) ^ 2 *
              (272 * (p : ℝ) ^ 3 - 803 * (p : ℝ) ^ 2 + 714 * (p : ℝ) - 150)) * (n : ℝ) +
            (36 * (p : ℝ) * (1 - (p : ℝ)) ^ 2 *
              (19 * (p : ℝ) ^ 3 - 64 * (p : ℝ) ^ 2 + 71 * (p : ℝ) - 25))) / (n : ℝ) ^ 6 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [forgotten_variance hL hn]; ring
    exact (tendsto_poly_div_pow_six_zero
      (9 * (p : ℝ) ^ 5 * (1 - (p : ℝ)))
      (-9 * (p : ℝ) ^ 4 * (1 - (p : ℝ)) * (13 * (p : ℝ) - 18))
      (3 * (p : ℝ) ^ 3 * (1 - (p : ℝ)) * (197 * (p : ℝ) ^ 2 - 490 * (p : ℝ) + 302))
      (-9 * (p : ℝ) ^ 2 * (1 - (p : ℝ)) *
        (159 * (p : ℝ) ^ 3 - 530 * (p : ℝ) ^ 2 + 572 * (p : ℝ) - 192))
      (-6 * (p : ℝ) * (1 - (p : ℝ)) ^ 2 *
        (272 * (p : ℝ) ^ 3 - 803 * (p : ℝ) ^ 2 + 714 * (p : ℝ) - 150))
      (36 * (p : ℝ) * (1 - (p : ℝ)) ^ 2 *
        (19 * (p : ℝ) ^ 3 - 64 * (p : ℝ) ^ 2 + 71 * (p : ℝ) - 25))).congr'
      (EventuallyEq.symm heq)
  have hbound : ∀ᶠ n : ℕ in atTop, ∀ ω, |forgottenRV L n ω / (n : ℝ) ^ 3 - (p : ℝ) ^ 3| ≤ 55 := by
    filter_upwards [eventually_ge_atTop 1] with n hn ω
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : 0 < (n : ℝ) := by linarith
    have hn_le_n3 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith [sq_nonneg ((n : ℝ) - 1)]
    have hL_nn : 0 ≤ leafReal L n ω := by rw [leafReal_apply]; exact Nat.cast_nonneg _
    have hL_le : leafReal L n ω ≤ 3 * (n : ℝ) := by
      have hb : (L n ω : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast (hL.bounds n hn ω).2
      rw [leafReal_apply]; linarith
    have hF_lo : -7 * (3 * (n : ℝ)) ≤ forgottenRV L n ω := by
      rw [forgottenRV_apply]; nlinarith [pow_nonneg hL_nn 3]
    have hF_hi : forgottenRV L n ω ≤ 51 * (n : ℝ) ^ 3 := by
      rw [forgottenRV_apply]
      have hL3 : leafReal L n ω ^ 3 ≤ (3 * (n : ℝ)) ^ 3 := pow_le_pow_left₀ hL_nn hL_le 3
      linarith
    have hp_nn : 0 ≤ (p : ℝ) ^ 3 := pow_nonneg hL.p_pos.le 3
    have hp_le : (p : ℝ) ^ 3 ≤ 1 := pow_le_one₀ hL.p_pos.le hL.p_lt_one.le
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ (pow_pos hn_pos 3)]; nlinarith
    · rw [sub_le_iff_le_add, div_le_iff₀ (pow_pos hn_pos 3)]; nlinarith
  exact tendsto_eLpNorm_div_pow_zero (by norm_num : 1 ≤ 3) hr
    (fun n hn ↦ measurable_forgottenRV hL hn)
    (fun n hn ↦ memLp_forgottenRV hL hn 2) hmean hvar hbound

end ForgottenIndex

/-! ### Canonical Instantiation on `(rstMeasure p, rstLeafCount)` -/

section CanonicalInstantiation
variable {p : unitInterval}
/-- Canonical expected Zagreb index on `(rstMeasure p, rstLeafCount)` ($0 < p < 1$, $n \ge 1$). -/
theorem rst_zagreb_mean (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {n : ℕ} (hn : 1 ≤ n) :
    (rstMeasure p)[zagrebRV rstLeafCount n] =
      (n : ℝ) ^ 2 * (p : ℝ) ^ 2 + (-3 * (p : ℝ) ^ 2 + 4 * (p : ℝ) + 4) * (n : ℝ) +
        2 * (p : ℝ) ^ 2 - 4 * (p : ℝ) + 8 :=
  zagreb_mean (isRSTLeafProcess_canonical hp0 hp1) hn
/-- Canonical Zagreb CLT on `(rstMeasure p, rstLeafCount)` ($0 < p < 1$). -/
theorem rst_zagreb_clt_cdf (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (k x : ℝ) :
    Tendsto (fun n : ℕ ↦
      (rstMeasure p).real {ω | (zagrebRV rstLeafCount n ω - (n : ℝ) ^ 2 * (p : ℝ) ^ 2) /
        (2 * Real.sqrt ((p : ℝ) ^ 3 * (1 - (p : ℝ)) * ((n : ℝ) + k) ^ 3)) ≤ x})
      atTop (𝓝 (cdf (gaussianReal 0 1) x)) :=
  zagreb_clt_cdf (isRSTLeafProcess_canonical hp0 hp1) k x
/-- Canonical expected Gordon–Scantlebury index ($0 < p < 1$, $n \ge 1$). -/
theorem rst_gordonScantlebury_mean (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {n : ℕ} (hn : 1 ≤ n) :
    (rstMeasure p)[gordonScantleburyRV rstLeafCount n] =
      (n : ℝ) ^ 2 * (p : ℝ) ^ 2 / 2 +
        (-(3 / 2 : ℝ) * (p : ℝ) ^ 2 + 2 * (p : ℝ) + 1) * (n : ℝ) +
        (p : ℝ) ^ 2 - 2 * (p : ℝ) + 2 :=
  gordonScantlebury_mean (isRSTLeafProcess_canonical hp0 hp1) hn
/-- Canonical expected forgotten index ($0 < p < 1$, $n \ge 1$). -/
theorem rst_forgotten_mean (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {n : ℕ} (hn : 1 ≤ n) :
    (rstMeasure p)[forgottenRV rstLeafCount n] =
      (n : ℝ) ^ 3 * (p : ℝ) ^ 3 + (12 * (p : ℝ) ^ 2 - 6 * (p : ℝ) ^ 3) * (n : ℝ) ^ 2 +
        (11 * (p : ℝ) ^ 3 - 36 * (p : ℝ) ^ 2 + 30 * (p : ℝ) + 8) * (n : ℝ) -
        6 * (p : ℝ) ^ 3 + 24 * (p : ℝ) ^ 2 - 30 * (p : ℝ) + 22 :=
  forgotten_mean (isRSTLeafProcess_canonical hp0 hp1) hn
end CanonicalInstantiation
end
end Papers.arxiv_2204_10840
