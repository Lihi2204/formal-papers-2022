module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. A. Konidas, "Double algebraic genericity
   of universal harmonic functions on trees", arXiv:2201.00268,
   https://arxiv.org/abs/2201.00268. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.KyFanMetric
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Bounded Quotient Metrics, Sequence and Tree-Vertex Products, and $L^0(\mu; E)$

This module develops the metric and topological vector space infrastructure underlying the space
of functions on a tree and the space $L^0(\mu; E)$ of $\mu$-almost-everywhere equivalence
classes of measurable functions with values in a metrizable topological vector space $E$:

1. **Bounded quotient metric (`boundedDist`)**: Given a pseudometric space $(E, d)$, the bounded
   pseudometric $d_b(x, y) := d(x, y) / (1 + d(x, y)) \in [0, 1)$ generates the same topology
   as $d$, preserves translation invariance (`IsTranslationInvariantDist`), and satisfies the
   rescaling bound $(C t) / (1 + C t) \le C \, t / (1 + t)$ for $C \ge 1$ and $t \ge 0$.
2. **Countable sequence product metric (`seqProdDist`, `seqProdMetricSpace`)**: On $\mathbb{N} \to
   E$, the series $\sum_{n=0}^{\infty} 2^{-(n+1)} d_b(x_n, y_n)$ defines a translation-invariant
   metric whose metric topology coincides definitionally with the product topology.
3. **Vertex product metric (`vertexProdDist`, `vertexProdMetricSpace`)**: Pulling back
   `seqProdDist` along an enumeration $\mathbb{N} \simeq V$ equips $V \to E$ with a metric
   compatible with the product topology and translation-invariant whenever $d$ is.
4. **Integral probability metric space (`L0Prob`, `probDist`)**: On a finite measure space
   $(\alpha, \mu)$, the space `L0Prob α E μ` of $\mu$-almost-everywhere equivalence classes of
   strongly measurable functions is metrized by
   $P(\psi, \varphi) := \int_{\alpha} d_b(\psi(e), \varphi(e)) \, d\mu(e)$.
   We establish its `AddCommGroup` and $\mathbb{C}$-`Module` structures, continuity of addition
   under translation invariance, continuity of scalar multiplication in the normed case and in the
   scalar variable for general metrizable topological vector spaces, uniform equivalence and
   homeomorphism with `MeasureTheory.KyFanInMeasure`, and the coordinate linear homeomorphism
   `L0Prob α (ℕ → E) μ ≃ₜ (ℕ → L0Prob α E μ)` for separable $E$.

## Main declarations

- `boundedDist`, `boundedDist_def`, `boundedDist_self`, `boundedDist_comm`, `boundedDist_nonneg`,
  `boundedDist_lt_one`, `boundedDist_le_one`, `boundedDist_le_dist`, `boundedDist_mono`,
  `boundedDist_triangle`, `boundedDist_eq_zero_iff`, `dist_lt_of_boundedDist_lt`,
  `boundedDist_lt_of_dist_lt`, `boundedDist_mul_le`: bounded quotient metric and quantitative
  bounds.
- `IsTranslationInvariantDist`, `instIsTranslationInvariantDistOfSeminormed`,
  `boundedDist_add_right`: right-translation invariance of distances and `boundedDist`.
- `seqProdDist`, `seqProdDist_def`, `seqProdDist_summable`, `seqProdDist_self`, `seqProdDist_comm`,
  `seqProdDist_nonneg`, `seqProdDist_le_one`, `seqProdDist_triangle`, `eq_of_seqProdDist_eq_zero`,
  `isOpen_iff_seqProdDist`, `seqProdMetricSpace`, `seqProdMetricSpace_dist_eq`,
  `seqProdDist_add_right`, `instIsTranslationInvariantDistSeqProd`: countable sequence product
  metric and scoped `MetricSpace (ℕ → E)` instance.
- `vertexProdDist`, `vertexProdDist_def`, `vertexProdDist_self`, `vertexProdDist_comm`,
  `vertexProdDist_nonneg`, `vertexProdDist_le_one`, `vertexProdDist_triangle`,
  `eq_of_vertexProdDist_eq_zero`, `isOpen_iff_vertexProdDist`, `vertexProdMetricSpace`,
  `vertexProdMetricSpace_dist_eq`, `vertexProdDist_lt_of_eqOn`, `vertexProdDist_add_right`,
  `instIsTranslationInvariantDistVertexProd`: product metric on `V → E` along `ℕ ≃ V`.
- `L0Prob`, `L0Prob.equivAEEqFun`, `L0Prob.mk`, `L0Prob.mk_eq_mk`, `L0Prob.coeFn_mk`,
  `L0Prob.aestronglyMeasurable`, `L0Prob.const`, `L0Prob.coeFn_const`, `L0Prob.coeFn_zero`,
  `L0Prob.coeFn_add`, `L0Prob.coeFn_neg`, `L0Prob.coeFn_sub`, `L0Prob.coeFn_smul`,
  `L0Prob.mk_zero`, `L0Prob.mk_add_mk`, `L0Prob.neg_mk`, `L0Prob.mk_sub_mk`, `L0Prob.smul_mk`:
  carrier and algebraic operations on $L^0(\mu; E)$.
- `probDist`, `integrable_boundedDist`, `probDist_def`, `probDist_congr_ae`, `probDist_mk_mk`,
  `probDist_self`, `probDist_comm`, `probDist_nonneg`, `probDist_le_measureReal_univ`,
  `probDist_triangle`, `eq_of_probDist_eq_zero`, `instMetricSpaceL0Prob`, `L0Prob.dist_eq`,
  `probDist_add_right`, `continuousAdd_L0Prob_of_translationInvariant`,
  `probDist_smul_le_of_normed`, `continuous_smul_left_L0Prob`, `continuousSMul_L0Prob_of_normed`,
  `uniformEquivKyFanInMeasure`, `homeomorphKyFanInMeasure`, `tendsto_L0Prob_iff_tendstoInMeasure`,
  `piNatLinearEquiv`, `piNatHomeomorph`: metrization of convergence in probability, topological
  vector space structure, and countable product decomposition.

## Source correspondence

Corresponds to Sections 1–3
of C. A. Konidas, "Double algebraic genericity of universal harmonic functions on trees",
`arXiv:2201.00268`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal NNReal

namespace Papers.arxiv_2201_00268

/-! ### 1. Bounded Quotient Metric and Translation Invariance -/

section BoundedDist

private lemma div_one_add_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / (1 + a) ≤ b / (1 + b) := by
  have hb : 0 ≤ b := ha.trans hab
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- The bounded quotient distance $d(x, y) / (1 + d(x, y))$ on a pseudometric space $E$. -/
noncomputable def boundedDist {E : Type*} [PseudoMetricSpace E] (x y : E) : ℝ :=
  dist x y / (1 + dist x y)

/-- Definitional unfolding of `boundedDist`. -/
theorem boundedDist_def {E : Type*} [PseudoMetricSpace E] (x y : E) :
    boundedDist x y = dist x y / (1 + dist x y) := rfl

/-- Self-distance vanishes for `boundedDist`. -/
@[simp, grind =]
theorem boundedDist_self {E : Type*} [PseudoMetricSpace E] (x : E) :
    boundedDist x x = 0 := by
  simp [boundedDist]

/-- Symmetry of `boundedDist`. -/
theorem boundedDist_comm {E : Type*} [PseudoMetricSpace E] (x y : E) :
    boundedDist x y = boundedDist y x := by
  simp only [boundedDist, dist_comm]

/-- Nonnegativity of `boundedDist`. -/
theorem boundedDist_nonneg {E : Type*} [PseudoMetricSpace E] (x y : E) :
    0 ≤ boundedDist x y := by
  rw [boundedDist_def]
  positivity

/-- Strict upper bound `boundedDist x y < 1`. -/
theorem boundedDist_lt_one {E : Type*} [PseudoMetricSpace E] (x y : E) :
    boundedDist x y < 1 := by
  rw [boundedDist_def, div_lt_one (by positivity)]
  exact lt_one_add (dist x y)

/-- Upper bound `boundedDist x y ≤ 1`. -/
theorem boundedDist_le_one {E : Type*} [PseudoMetricSpace E] (x y : E) :
    boundedDist x y ≤ 1 :=
  (boundedDist_lt_one x y).le

/-- Domination `boundedDist x y ≤ dist x y`. -/
theorem boundedDist_le_dist {E : Type*} [PseudoMetricSpace E] (x y : E) :
    boundedDist x y ≤ dist x y := by
  rw [boundedDist_def]
  exact div_le_self dist_nonneg (le_add_of_nonneg_right (dist_nonneg : 0 ≤ dist x y))

/-- Monotonicity of `boundedDist` with respect to the underlying distance. -/
theorem boundedDist_mono {E₁ E₂ : Type*} [PseudoMetricSpace E₁] [PseudoMetricSpace E₂]
    {x₁ y₁ : E₁} {x₂ y₂ : E₂} (h : dist x₁ y₁ ≤ dist x₂ y₂) :
    boundedDist x₁ y₁ ≤ boundedDist x₂ y₂ :=
  div_one_add_mono dist_nonneg h

/-- Triangle inequality for `boundedDist`. -/
theorem boundedDist_triangle {E : Type*} [PseudoMetricSpace E] (x y z : E) :
    boundedDist x z ≤ boundedDist x y + boundedDist y z := by
  have h₁ : boundedDist x z ≤ (dist x y + dist y z) / (1 + (dist x y + dist y z)) :=
    div_one_add_mono dist_nonneg (dist_triangle x y z)
  have h₂ : (dist x y + dist y z) / (1 + (dist x y + dist y z)) ≤
      boundedDist x y + boundedDist y z := by
    rw [boundedDist_def, boundedDist_def, add_div]
    have ha : dist x y / (1 + (dist x y + dist y z)) ≤ dist x y / (1 + dist x y) :=
      div_le_div_of_nonneg_left dist_nonneg (by positivity)
        (by linarith [dist_nonneg (x := y) (y := z)])
    have hb : dist y z / (1 + (dist x y + dist y z)) ≤ dist y z / (1 + dist y z) :=
      div_le_div_of_nonneg_left dist_nonneg (by positivity)
        (by linarith [dist_nonneg (x := x) (y := y)])
    exact add_le_add ha hb
  exact h₁.trans h₂

/-- Separation of points by `boundedDist` on a metric space. -/
theorem boundedDist_eq_zero_iff {E : Type*} [MetricSpace E] (x y : E) :
    boundedDist x y = 0 ↔ x = y := by
  rw [boundedDist_def, div_eq_zero_iff]
  have hpos : (0 : ℝ) < 1 + dist x y := by positivity
  simp [hpos.ne', dist_eq_zero]

/-- Recovering a small `dist` bound from a small `boundedDist` bound. -/
theorem dist_lt_of_boundedDist_lt {E : Type*} [PseudoMetricSpace E] {x y : E} {δ : ℝ}
    (hδ : 0 < δ) (h : boundedDist x y < δ / (1 + δ)) : dist x y < δ := by
  by_contra! hle
  exact h.not_ge (div_one_add_mono hδ.le hle)

/-- Translating a strict `dist` bound into a strict `boundedDist` bound. -/
theorem boundedDist_lt_of_dist_lt {E : Type*} [PseudoMetricSpace E] {x y : E} {r : ℝ}
    (hr : 0 ≤ r) (h : dist x y < r) : boundedDist x y < r / (1 + r) := by
  rw [boundedDist_def, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Rescaling inequality for $t \mapsto t / (1 + t)$ under factors $C \ge 1$. -/
theorem boundedDist_mul_le {C t : ℝ} (hC : 1 ≤ C) (ht : 0 ≤ t) :
    (C * t) / (1 + C * t) ≤ C * (t / (1 + t)) := by
  have hmul : t ≤ C * t := le_mul_of_one_le_left ht hC
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

/-- Typeclass asserting right-translation invariance of the pseudometric on `E`. -/
class IsTranslationInvariantDist (E : Type*) [PseudoMetricSpace E] [Add E] : Prop where
  /-- Right translation by any `z : E` preserves `dist`. -/
  dist_add_right : ∀ x y z : E, dist (x + z) (y + z) = dist x y

/-- Every seminormed additive commutative group has right-translation-invariant distance. -/
instance instIsTranslationInvariantDistOfSeminormed {E : Type*} [SeminormedAddCommGroup E] :
    IsTranslationInvariantDist E where
  dist_add_right x y z := by simp [dist_eq_norm]

/-- Right-translation invariance of `boundedDist`. -/
lemma boundedDist_add_right {E : Type*} [PseudoMetricSpace E] [Add E]
    [IsTranslationInvariantDist E] (x y z : E) :
    boundedDist (x + z) (y + z) = boundedDist x y := by
  simp only [boundedDist, IsTranslationInvariantDist.dist_add_right]

end BoundedDist

/-! ### 2. Countable Sequence Product Metric on `ℕ → E` -/

section SeqProdMetric

private lemma summable_half_pow_succ : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) := by
  simpa [pow_succ] using (summable_geometric_two).mul_right (1 / 2 : ℝ)

private lemma tsum_half_pow_succ : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) = 1 := by
  have h : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) = (∑' n : ℕ, (1 / 2 : ℝ) ^ n) * (1 / 2 : ℝ) := by
    simpa [pow_succ] using (summable_geometric_two).tsum_mul_right (1 / 2 : ℝ)
  rw [h, tsum_geometric_two]
  norm_num

/-- Product metric on `ℕ → E` defined by $\sum_{n=0}^{\infty} 2^{-(n+1)} d_b(x_n, y_n)$. -/
noncomputable def seqProdDist {E : Type*} [PseudoMetricSpace E] (x y : ℕ → E) : ℝ :=
  ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * boundedDist (x n) (y n)

/-- Definitional unfolding of `seqProdDist`. -/
theorem seqProdDist_def {E : Type*} [PseudoMetricSpace E] (x y : ℕ → E) :
    seqProdDist x y = ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * boundedDist (x n) (y n) := rfl

/-- Summability of the series defining `seqProdDist`. -/
theorem seqProdDist_summable {E : Type*} [PseudoMetricSpace E] (x y : ℕ → E) :
    Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * boundedDist (x n) (y n) := by
  refine .of_nonneg_of_le (fun n ↦ mul_nonneg (by positivity) (boundedDist_nonneg _ _))
    (fun n ↦ mul_le_of_le_one_right (by positivity) (boundedDist_le_one _ _))
    summable_half_pow_succ

private lemma seqProdDist_tail_le {E : Type*} [PseudoMetricSpace E] (x y : ℕ → E) (N : ℕ) :
    (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + N + 1) * boundedDist (x (k + N)) (y (k + N))) ≤
      (1 / 2 : ℝ) ^ N := by
  have hsum : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ (k + 1) :=
    summable_half_pow_succ.mul_left ((1 / 2 : ℝ) ^ N)
  have hterm : ∀ k : ℕ,
      (1 / 2 : ℝ) ^ (k + N + 1) * boundedDist (x (k + N)) (y (k + N)) ≤
        (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ (k + 1) := by
    intro k
    have hpow : (1 / 2 : ℝ) ^ (k + N + 1) = (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ (k + 1) := by
      ring
    rw [hpow]
    exact mul_le_of_le_one_right (by positivity) (boundedDist_le_one _ _)
  have hle := Summable.tsum_le_tsum hterm
    ((seqProdDist_summable x y).comp_injective (add_left_injective N)) hsum
  have htsum : (∑' k : ℕ, (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ (k + 1)) = (1 / 2 : ℝ) ^ N := by
    rw [tsum_mul_left, tsum_half_pow_succ, mul_one]
  exact hle.trans_eq htsum

/-- Self-distance vanishes for `seqProdDist`. -/
@[simp]
theorem seqProdDist_self {E : Type*} [PseudoMetricSpace E] (x : ℕ → E) :
    seqProdDist x x = 0 := by
  simp [seqProdDist]

/-- Symmetry of `seqProdDist`. -/
theorem seqProdDist_comm {E : Type*} [PseudoMetricSpace E] (x y : ℕ → E) :
    seqProdDist x y = seqProdDist y x := by
  simp only [seqProdDist, boundedDist_comm]

/-- Nonnegativity of `seqProdDist`. -/
theorem seqProdDist_nonneg {E : Type*} [PseudoMetricSpace E] (x y : ℕ → E) :
    0 ≤ seqProdDist x y := by
  rw [seqProdDist_def]
  exact tsum_nonneg fun n ↦ mul_nonneg (by positivity) (boundedDist_nonneg _ _)

/-- Upper bound `seqProdDist x y ≤ 1`. -/
theorem seqProdDist_le_one {E : Type*} [PseudoMetricSpace E] (x y : ℕ → E) :
    seqProdDist x y ≤ 1 := by
  calc seqProdDist x y
      = ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * boundedDist (x n) (y n) := seqProdDist_def x y
    _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) :=
        Summable.tsum_le_tsum
          (fun n ↦ mul_le_of_le_one_right (by positivity) (boundedDist_le_one _ _))
          (seqProdDist_summable x y) summable_half_pow_succ
    _ = 1 := tsum_half_pow_succ

/-- Triangle inequality for `seqProdDist`. -/
theorem seqProdDist_triangle {E : Type*} [PseudoMetricSpace E] (x y z : ℕ → E) :
    seqProdDist x z ≤ seqProdDist x y + seqProdDist y z := by
  simp only [seqProdDist_def]
  rw [← Summable.tsum_add (seqProdDist_summable x y) (seqProdDist_summable y z)]
  refine Summable.tsum_le_tsum (fun n ↦ ?_) (seqProdDist_summable x z)
    ((seqProdDist_summable x y).add (seqProdDist_summable y z))
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (boundedDist_triangle (x n) (y n) (z n)) (by positivity)

/-- Separation of sequences by `seqProdDist` when `E` is a metric space. -/
theorem eq_of_seqProdDist_eq_zero {E : Type*} [MetricSpace E] {x y : ℕ → E}
    (h : seqProdDist x y = 0) : x = y := by
  ext n
  have hle : (1 / 2 : ℝ) ^ (n + 1) * boundedDist (x n) (y n) ≤ seqProdDist x y :=
    (seqProdDist_summable x y).le_tsum n
      (fun k _ ↦ mul_nonneg (by positivity) (boundedDist_nonneg _ _))
  have hnonneg : 0 ≤ (1 / 2 : ℝ) ^ (n + 1) * boundedDist (x n) (y n) :=
    mul_nonneg (by positivity) (boundedDist_nonneg _ _)
  have hn : (1 / 2 : ℝ) ^ (n + 1) * boundedDist (x n) (y n) = 0 := by linarith
  have hpow : (1 / 2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
  rcases mul_eq_zero.mp hn with h0 | h0
  · exact absurd h0 hpow
  · exact (boundedDist_eq_zero_iff (x n) (y n)).mp h0

/-- Open sets for `seqProdDist` coincide with open sets in the product topology on `ℕ → E`. -/
theorem isOpen_iff_seqProdDist {E : Type*} [MetricSpace E] (s : Set (ℕ → E)) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, seqProdDist x y < ε → y ∈ s := by
  classical
  constructor
  · intro hs x hx
    rw [isOpen_pi_iff] at hs
    obtain ⟨I, u, hu, hsub⟩ := hs x hx
    have hr : ∀ i ∈ I, ∃ r > 0, Metric.ball (x i) r ⊆ u i := fun i hi ↦
      Metric.mem_nhds_iff.mp ((hu i hi).1.mem_nhds (hu i hi).2)
    choose! r hr_pos hr_ball using hr
    let w : ℕ → ℝ := fun i ↦ (1 / 2 : ℝ) ^ (i + 1) * (r i / (1 + r i))
    have hw_pos : ∀ i ∈ I, 0 < w i := fun i hi ↦ by
      have hri := hr_pos i hi
      dsimp only [w]
      positivity
    let ε : ℝ := if hI : I.Nonempty then I.inf' hI w else 1
    have hε_pos : 0 < ε := by
      dsimp only [ε]
      split_ifs with hI
      · exact (Finset.lt_inf'_iff hI).mpr hw_pos
      · exact zero_lt_one
    refine ⟨ε, hε_pos, fun y hy ↦ hsub fun i hi ↦ hr_ball i hi ?_⟩
    have hterm_le : (1 / 2 : ℝ) ^ (i + 1) * boundedDist (x i) (y i) ≤ seqProdDist x y :=
      (seqProdDist_summable x y).le_tsum i
        (fun j _ ↦ mul_nonneg (by positivity) (boundedDist_nonneg _ _))
    have hε_le : ε ≤ w i := by
      dsimp only [ε]
      split_ifs with hI
      · exact Finset.inf'_le w hi
      · exact absurd ⟨i, hi⟩ hI
    have hlt : (1 / 2 : ℝ) ^ (i + 1) * boundedDist (x i) (y i) < w i :=
      (hterm_le.trans_lt hy).trans_le hε_le
    have hbd : boundedDist (x i) (y i) < r i / (1 + r i) :=
      lt_of_mul_lt_mul_left hlt (by positivity)
    rw [Metric.mem_ball, dist_comm]
    exact dist_lt_of_boundedDist_lt (hr_pos i hi) hbd
  · intro H
    rw [isOpen_pi_iff]
    intro x hx
    obtain ⟨ε, hε, hy⟩ := H x hx
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨Finset.range N, fun i ↦ Metric.ball (x i) (ε / 2),
      fun i _ ↦ ⟨Metric.isOpen_ball, Metric.mem_ball_self (half_pos hε)⟩, fun y hy_mem ↦ hy y ?_⟩
    rw [seqProdDist_def, ← Summable.sum_add_tsum_nat_add N (seqProdDist_summable x y)]
    have hhead : (∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ (i + 1) * boundedDist (x i) (y i)) ≤
        ε / 2 := by
      have hterm : ∀ i ∈ Finset.range N,
          (1 / 2 : ℝ) ^ (i + 1) * boundedDist (x i) (y i) ≤ (1 / 2 : ℝ) ^ (i + 1) * (ε / 2) := by
        intro i hi
        have hball : dist (x i) (y i) < ε / 2 := by
          rw [dist_comm]
          exact Metric.mem_ball.mp (hy_mem i (Finset.mem_coe.mpr hi))
        exact mul_le_mul_of_nonneg_left
          ((boundedDist_le_dist (x i) (y i)).trans hball.le) (by positivity)
      calc (∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ (i + 1) * boundedDist (x i) (y i))
          ≤ ∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ (i + 1) * (ε / 2) := Finset.sum_le_sum hterm
        _ = (∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ (i + 1)) * (ε / 2) := by rw [← Finset.sum_mul]
        _ ≤ 1 * (ε / 2) := by
            gcongr
            exact (Summable.sum_le_tsum (Finset.range N)
              (fun _ _ ↦ by positivity) summable_half_pow_succ).trans_eq tsum_half_pow_succ
        _ = ε / 2 := one_mul _
    have htail := seqProdDist_tail_le x y N
    linarith

/-- Metric space structure on `ℕ → E` induced by `seqProdDist`, whose underlying topology is
definitionally the product topology `Pi.topologicalSpace`. -/
@[instance_reducible]
noncomputable def seqProdMetricSpace (E : Type*) [MetricSpace E] : MetricSpace (ℕ → E) :=
  MetricSpace.ofDistTopology seqProdDist seqProdDist_self seqProdDist_comm
    seqProdDist_triangle isOpen_iff_seqProdDist fun _ _ ↦ eq_of_seqProdDist_eq_zero

/-- Scoped `MetricSpace` instance on `ℕ → E` induced by `seqProdMetricSpace E`. -/
noncomputable scoped instance (E : Type*) [MetricSpace E] : MetricSpace (ℕ → E) :=
  seqProdMetricSpace E

/-- The distance function of `seqProdMetricSpace E` is `seqProdDist`. -/
theorem seqProdMetricSpace_dist_eq {E : Type*} [MetricSpace E] (x y : ℕ → E) :
    dist x y = seqProdDist x y := rfl

/-- Right-translation invariance of `seqProdDist`. -/
theorem seqProdDist_add_right {E : Type*} [PseudoMetricSpace E] [Add E]
    [IsTranslationInvariantDist E] (x y z : ℕ → E) :
    seqProdDist (x + z) (y + z) = seqProdDist x y := by
  simp only [seqProdDist, Pi.add_apply, boundedDist_add_right]

/-- Right-translation invariance of `seqProdMetricSpace E` when `E` is translation-invariant. -/
scoped instance instIsTranslationInvariantDistSeqProd {E : Type*} [MetricSpace E] [Add E]
    [IsTranslationInvariantDist E] : IsTranslationInvariantDist (ℕ → E) where
  dist_add_right x y z := by
    rw [seqProdMetricSpace_dist_eq, seqProdMetricSpace_dist_eq, seqProdDist_add_right]

end SeqProdMetric

/-! ### 3. Vertex Product Metric on `V → E` -/

section VertexProdMetric

/-- Product distance on `V → E` pulled back along an enumeration `enum : ℕ ≃ V`. -/
noncomputable def vertexProdDist {V E : Type*} [PseudoMetricSpace E] (enum : ℕ ≃ V)
    (f g : V → E) : ℝ :=
  seqProdDist (f ∘ enum) (g ∘ enum)

/-- Definitional unfolding of `vertexProdDist`. -/
theorem vertexProdDist_def {V E : Type*} [PseudoMetricSpace E] (enum : ℕ ≃ V)
    (f g : V → E) :
    vertexProdDist enum f g = seqProdDist (f ∘ enum) (g ∘ enum) := rfl

/-- Self-distance vanishes for `vertexProdDist`. -/
@[simp]
theorem vertexProdDist_self {V E : Type*} [PseudoMetricSpace E] (enum : ℕ ≃ V)
    (f : V → E) : vertexProdDist enum f f = 0 := by
  simp [vertexProdDist]

/-- Symmetry of `vertexProdDist`. -/
theorem vertexProdDist_comm {V E : Type*} [PseudoMetricSpace E] (enum : ℕ ≃ V)
    (f g : V → E) : vertexProdDist enum f g = vertexProdDist enum g f :=
  seqProdDist_comm (f ∘ enum) (g ∘ enum)

/-- Nonnegativity of `vertexProdDist`. -/
theorem vertexProdDist_nonneg {V E : Type*} [PseudoMetricSpace E] (enum : ℕ ≃ V)
    (f g : V → E) : 0 ≤ vertexProdDist enum f g :=
  seqProdDist_nonneg (f ∘ enum) (g ∘ enum)

/-- Upper bound `vertexProdDist enum f g ≤ 1`. -/
theorem vertexProdDist_le_one {V E : Type*} [PseudoMetricSpace E] (enum : ℕ ≃ V)
    (f g : V → E) : vertexProdDist enum f g ≤ 1 :=
  seqProdDist_le_one (f ∘ enum) (g ∘ enum)

/-- Triangle inequality for `vertexProdDist`. -/
theorem vertexProdDist_triangle {V E : Type*} [PseudoMetricSpace E] (enum : ℕ ≃ V)
    (f g h : V → E) :
    vertexProdDist enum f h ≤ vertexProdDist enum f g + vertexProdDist enum g h :=
  seqProdDist_triangle (f ∘ enum) (g ∘ enum) (h ∘ enum)

/-- Separation of functions by `vertexProdDist` when `E` is a metric space. -/
theorem eq_of_vertexProdDist_eq_zero {V E : Type*} [MetricSpace E] (enum : ℕ ≃ V)
    {f g : V → E} (h : vertexProdDist enum f g = 0) : f = g := by
  have hcomp : f ∘ enum = g ∘ enum := eq_of_seqProdDist_eq_zero h
  ext v
  simpa using congr_fun hcomp (enum.symm v)

/-- Open sets for `vertexProdDist` coincide with open sets in the product topology on `V → E`. -/
theorem isOpen_iff_vertexProdDist {V E : Type*} [MetricSpace E] (enum : ℕ ≃ V)
    (s : Set (V → E)) :
    IsOpen s ↔ ∀ f ∈ s, ∃ ε > 0, ∀ g, vertexProdDist enum f g < ε → g ∈ s := by
  let h : (ℕ → E) ≃ₜ (V → E) := Homeomorph.piCongrLeft (Y := fun _ : V ↦ E) enum
  have hs : IsOpen s ↔ IsOpen (h ⁻¹' s) := h.isOpen_preimage.symm
  rw [hs, isOpen_iff_seqProdDist]
  constructor
  · intro H f hf
    have hf' : (f ∘ enum) ∈ h ⁻¹' s := by
      change h (f ∘ enum) ∈ s
      have h_eq : h (f ∘ enum) = f := by
        ext v
        simp [h, Homeomorph.piCongrLeft, Equiv.piCongrLeft]
      rwa [h_eq]
    obtain ⟨ε, hε, hy⟩ := H (f ∘ enum) hf'
    refine ⟨ε, hε, fun g hg ↦ ?_⟩
    have hg' := hy (g ∘ enum) hg
    change h (g ∘ enum) ∈ s at hg'
    have h_eq : h (g ∘ enum) = g := by
      ext v
      simp [h, Homeomorph.piCongrLeft, Equiv.piCongrLeft]
    rwa [h_eq] at hg'
  · intro H x hx
    obtain ⟨ε, hε, hg⟩ := H (h x) hx
    refine ⟨ε, hε, fun y hy ↦ hg (h y) ?_⟩
    have hcomp_x : (h x) ∘ enum = x := by
      ext n
      simp [h, Homeomorph.piCongrLeft, Equiv.piCongrLeft]
    have hcomp_y : (h y) ∘ enum = y := by
      ext n
      simp [h, Homeomorph.piCongrLeft, Equiv.piCongrLeft]
    rw [vertexProdDist_def, hcomp_x, hcomp_y]
    exact hy

/-- Metric space structure on `V → E` induced by `vertexProdDist enum`, whose underlying topology
is definitionally `Pi.topologicalSpace`. -/
@[instance_reducible]
noncomputable def vertexProdMetricSpace {V E : Type*} [MetricSpace E] (enum : ℕ ≃ V) :
    MetricSpace (V → E) :=
  MetricSpace.ofDistTopology (vertexProdDist enum) (vertexProdDist_self enum)
    (vertexProdDist_comm enum) (vertexProdDist_triangle enum) (isOpen_iff_vertexProdDist enum)
    fun _ _ ↦ eq_of_vertexProdDist_eq_zero enum

/-- The distance function of `vertexProdMetricSpace enum` is `vertexProdDist enum`. -/
theorem vertexProdMetricSpace_dist_eq {V E : Type*} [MetricSpace E] (enum : ℕ ≃ V)
    (f g : V → E) :
    @dist (V → E) (vertexProdMetricSpace enum).toDist f g = vertexProdDist enum f g := rfl

/-- Quantitative proximity bound: if `f` and `g` agree on the first `N` enumerated vertices and
`(1 / 2 : ℝ) ^ N < ε`, then `vertexProdDist enum f g < ε`. -/
theorem vertexProdDist_lt_of_eqOn {V E : Type*} [PseudoMetricSpace E] (enum : ℕ ≃ V)
    {f g : V → E} {N : ℕ} {ε : ℝ}
    (heq : ∀ n < N, f (enum n) = g (enum n)) (hN : (1 / 2 : ℝ) ^ N < ε) :
    vertexProdDist enum f g < ε := by
  rw [vertexProdDist_def, seqProdDist_def,
    ← Summable.sum_add_tsum_nat_add N (seqProdDist_summable (f ∘ enum) (g ∘ enum))]
  have hhead : (∑ n ∈ Finset.range N,
      (1 / 2 : ℝ) ^ (n + 1) * boundedDist ((f ∘ enum) n) ((g ∘ enum) n)) = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    simp [heq n (Finset.mem_range.mp hn)]
  rw [hhead, zero_add]
  exact (seqProdDist_tail_le (f ∘ enum) (g ∘ enum) N).trans_lt hN

/-- Right-translation invariance of `vertexProdDist`. -/
theorem vertexProdDist_add_right {V E : Type*} [PseudoMetricSpace E] [Add E]
    [IsTranslationInvariantDist E] (enum : ℕ ≃ V) (f g h : V → E) :
    vertexProdDist enum (f + h) (g + h) = vertexProdDist enum f g :=
  seqProdDist_add_right (f ∘ enum) (g ∘ enum) (h ∘ enum)

/-- Right-translation invariance of `vertexProdMetricSpace enum`. -/
theorem instIsTranslationInvariantDistVertexProd {V E : Type*} [MetricSpace E] [Add E]
    [IsTranslationInvariantDist E] (enum : ℕ ≃ V) :
    @IsTranslationInvariantDist (V → E) (vertexProdMetricSpace enum).toPseudoMetricSpace
      Pi.instAdd :=
  @IsTranslationInvariantDist.mk (V → E) (vertexProdMetricSpace enum).toPseudoMetricSpace
    Pi.instAdd fun f g h ↦ vertexProdDist_add_right enum f g h

end VertexProdMetric

/-! ### 4. Integral Probability Metric Space `L0Prob` -/

/-- The space $L^0(\mu; E)$ of $\mu$-almost-everywhere equivalence classes of $\mu$-almost
everywhere strongly measurable functions $\alpha \to E$, equipped with the
convergence-in-probability integral metric. -/
@[ext]
structure L0Prob (α E : Type*) [MeasurableSpace α] (μ : Measure α) [TopologicalSpace E] where
  /-- Construct an element of `L0Prob α E μ` from an `AEEqFun` equivalence class. -/
  ofAEEqFun ::
  /-- The underlying `AEEqFun` equivalence class in `α →ₘ[μ] E`. -/
  toAEEqFun : α →ₘ[μ] E

namespace L0Prob

section Basic

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [TopologicalSpace E]

/-- Canonical equivalence between `L0Prob α E μ` and `α →ₘ[μ] E`. -/
def equivAEEqFun : L0Prob α E μ ≃ (α →ₘ[μ] E) where
  toFun := toAEEqFun
  invFun := ofAEEqFun
  left_inv _ := rfl
  right_inv _ := rfl

/-- Applying `L0Prob.equivAEEqFun` returns `toAEEqFun`. -/
@[simp, grind =]
theorem equivAEEqFun_apply (ψ : L0Prob α E μ) : equivAEEqFun ψ = ψ.toAEEqFun := rfl

/-- Applying the inverse of `L0Prob.equivAEEqFun` wraps an `AEEqFun` via `ofAEEqFun`. -/
@[simp, grind =]
theorem equivAEEqFun_symm_apply (f : α →ₘ[μ] E) : equivAEEqFun.symm f = ofAEEqFun f := rfl

/-- Extracting `toAEEqFun` from `ofAEEqFun f` recovers `f`. -/
@[simp]
theorem toAEEqFun_ofAEEqFun (f : α →ₘ[μ] E) : (ofAEEqFun f).toAEEqFun = f := rfl

/-- Wrapping `ψ.toAEEqFun` with `ofAEEqFun` recovers `ψ`. -/
@[simp]
theorem ofAEEqFun_toAEEqFun (ψ : L0Prob α E μ) : ofAEEqFun ψ.toAEEqFun = ψ := rfl

/-- Coercion of an element of `L0Prob α E μ` to its canonical strongly measurable function
representative via `AEEqFun`. -/
noncomputable instance instCoeFun : CoeFun (L0Prob α E μ) fun _ ↦ α → E := ⟨fun ψ ↦ ψ.toAEEqFun⟩

/-- Coercing `ofAEEqFun f` to a function agrees definitionally with coercing `f`. -/
@[simp]
theorem coeFn_ofAEEqFun (f : α →ₘ[μ] E) : ⇑(ofAEEqFun f) = ⇑f := rfl

/-- Construct an element of `L0Prob α E μ` from a function `f : α → E` and a proof that `f` is
`μ`-almost everywhere strongly measurable. -/
def mk (f : α → E) (hf : AEStronglyMeasurable f μ) : L0Prob α E μ :=
  ofAEEqFun (AEEqFun.mk f hf)

/-- Definitional unfolding of `L0Prob.mk`. -/
theorem mk_def (f : α → E) (hf : AEStronglyMeasurable f μ) :
    mk f hf = ofAEEqFun (AEEqFun.mk f hf) := rfl

/-- The underlying `AEEqFun` class of `L0Prob.mk f hf` is `AEEqFun.mk f hf`. -/
@[simp, grind =]
theorem toAEEqFun_mk (f : α → E) (hf : AEStronglyMeasurable f μ) :
    (mk f hf).toAEEqFun = AEEqFun.mk f hf := rfl

/-- Reconstructing `L0Prob.mk` from the coerced representative recovers `ψ`. -/
@[simp, grind =]
theorem mk_coeFn (ψ : L0Prob α E μ) : mk ψ ψ.toAEEqFun.aestronglyMeasurable = ψ := by
  ext1
  exact AEEqFun.mk_coeFn ψ.toAEEqFun

/-- Two classes `L0Prob.mk f hf` and `L0Prob.mk g hg` are equal iff `f =ᵐ[μ] g`. -/
@[simp, grind =]
theorem mk_eq_mk {f g : α → E} {hf : AEStronglyMeasurable f μ} {hg : AEStronglyMeasurable g μ} :
    mk f hf = mk g hg ↔ f =ᵐ[μ] g := by
  rw [L0Prob.ext_iff, toAEEqFun_mk, toAEEqFun_mk, AEEqFun.mk_eq_mk]

/-- The coerced representative of `L0Prob.mk f hf` agrees `μ`-almost everywhere with `f`. -/
theorem coeFn_mk (f : α → E) (hf : AEStronglyMeasurable f μ) : (mk f hf : α → E) =ᵐ[μ] f :=
  AEEqFun.coeFn_mk f hf

/-- Every element of `L0Prob α E μ` is `μ`-almost everywhere strongly measurable. -/
theorem aestronglyMeasurable (ψ : L0Prob α E μ) : AEStronglyMeasurable ψ μ :=
  ψ.toAEEqFun.aestronglyMeasurable

/-- The equivalence class of a constant function in `L0Prob α E μ`. -/
def const (c : E) : L0Prob α E μ :=
  mk (Function.const α c) aestronglyMeasurable_const

/-- The coerced representative of `L0Prob.const c` agrees `μ`-almost everywhere with `c`. -/
theorem coeFn_const (c : E) : (const (α := α) (μ := μ) c : α → E) =ᵐ[μ] Function.const α c :=
  coeFn_mk _ _

/-- Inhabited instance on `L0Prob α E μ` inherited from `E`. -/
instance instInhabited [Inhabited E] : Inhabited (L0Prob α E μ) := ⟨ofAEEqFun default⟩

end Basic

section Algebra

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [TopologicalSpace E]

/-- Zero element of `L0Prob α E μ`. -/
instance instZero [Zero E] : Zero (L0Prob α E μ) := ⟨ofAEEqFun 0⟩

/-- Addition on `L0Prob α E μ`. -/
instance instAdd [Add E] [ContinuousAdd E] : Add (L0Prob α E μ) :=
  ⟨fun ψ φ ↦ ofAEEqFun (ψ.toAEEqFun + φ.toAEEqFun)⟩

/-- Scalar multiplication on `L0Prob α E μ`. -/
instance instSMul {𝕜 : Type*} [SMul 𝕜 E] [ContinuousConstSMul 𝕜 E] : SMul 𝕜 (L0Prob α E μ) :=
  ⟨fun c ψ ↦ ofAEEqFun (c • ψ.toAEEqFun)⟩

/-- Additive commutative monoid structure on `L0Prob α E μ`. -/
instance instAddCommMonoid [AddCommMonoid E] [ContinuousAdd E] :
    AddCommMonoid (L0Prob α E μ) :=
  equivAEEqFun.injective.addCommMonoid toAEEqFun rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Negation on `L0Prob α E μ`. -/
instance instNeg [AddGroup E] [ContinuousAdd E] [ContinuousNeg E] : Neg (L0Prob α E μ) :=
  have : IsTopologicalAddGroup E := ⟨⟩
  ⟨fun ψ ↦ ofAEEqFun (-ψ.toAEEqFun)⟩

/-- Subtraction on `L0Prob α E μ`. -/
instance instSub [AddGroup E] [ContinuousAdd E] [ContinuousNeg E] : Sub (L0Prob α E μ) :=
  have : IsTopologicalAddGroup E := ⟨⟩
  ⟨fun ψ φ ↦ ofAEEqFun (ψ.toAEEqFun - φ.toAEEqFun)⟩

/-- Additive commutative group structure on `L0Prob α E μ`. -/
instance instAddCommGroup [AddCommGroup E] [ContinuousAdd E] [ContinuousNeg E] :
    AddCommGroup (L0Prob α E μ) :=
  have : IsTopologicalAddGroup E := ⟨⟩
  equivAEEqFun.injective.addCommGroup toAEEqFun rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Module structure on `L0Prob α E μ` over any semiring `𝕜` acting continuously on `E`. -/
instance instModule {𝕜 : Type*} [Semiring 𝕜] [AddCommMonoid E] [ContinuousAdd E]
    [Module 𝕜 E] [ContinuousConstSMul 𝕜 E] : Module 𝕜 (L0Prob α E μ) :=
  equivAEEqFun.injective.module 𝕜
    ({ toFun := toAEEqFun, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
      L0Prob α E μ →+ (α →ₘ[μ] E))
    (fun _ _ ↦ rfl)

/-- Coercing `0 : L0Prob α E μ` agrees `μ`-almost everywhere with `0`. -/
theorem coeFn_zero [Zero E] : ((0 : L0Prob α E μ) : α → E) =ᵐ[μ] 0 :=
  AEEqFun.coeFn_zero

/-- Coercing `ψ + φ` agrees `μ`-almost everywhere with `⇑ψ + ⇑φ`. -/
theorem coeFn_add [Add E] [ContinuousAdd E] (ψ φ : L0Prob α E μ) :
    (⇑(ψ + φ) : α → E) =ᵐ[μ] ⇑ψ + ⇑φ :=
  AEEqFun.coeFn_add ψ.toAEEqFun φ.toAEEqFun

/-- Coercing `-ψ` agrees `μ`-almost everywhere with `-⇑ψ`. -/
theorem coeFn_neg [AddGroup E] [ContinuousAdd E] [ContinuousNeg E] (ψ : L0Prob α E μ) :
    (⇑(-ψ) : α → E) =ᵐ[μ] -⇑ψ :=
  have : IsTopologicalAddGroup E := ⟨⟩
  AEEqFun.coeFn_neg ψ.toAEEqFun

/-- Coercing `ψ - φ` agrees `μ`-almost everywhere with `⇑ψ - ⇑φ`. -/
theorem coeFn_sub [AddGroup E] [ContinuousAdd E] [ContinuousNeg E] (ψ φ : L0Prob α E μ) :
    (⇑(ψ - φ) : α → E) =ᵐ[μ] ⇑ψ - ⇑φ :=
  have : IsTopologicalAddGroup E := ⟨⟩
  AEEqFun.coeFn_sub ψ.toAEEqFun φ.toAEEqFun

/-- Coercing `c • ψ` agrees `μ`-almost everywhere with `c • ⇑ψ`. -/
theorem coeFn_smul {𝕜 : Type*} [SMul 𝕜 E] [ContinuousConstSMul 𝕜 E] (c : 𝕜) (ψ : L0Prob α E μ) :
    (⇑(c • ψ) : α → E) =ᵐ[μ] c • ⇑ψ :=
  AEEqFun.coeFn_smul c ψ.toAEEqFun

/-- Equivalence class of the zero function equals `0`. -/
@[simp]
theorem mk_zero [Zero E] :
    mk (0 : α → E) aestronglyMeasurable_const = (0 : L0Prob α E μ) :=
  rfl

/-- Addition of `L0Prob.mk` classes commutes with pointwise addition. -/
@[simp]
theorem mk_add_mk [Add E] [ContinuousAdd E] (f g : α → E)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    mk f hf + mk g hg = mk (f + g) (hf.add hg) :=
  rfl

/-- Negation of `L0Prob.mk` commutes with pointwise negation. -/
@[simp]
theorem neg_mk [AddGroup E] [ContinuousAdd E] [ContinuousNeg E] (f : α → E)
    (hf : AEStronglyMeasurable f μ) :
    -mk f hf = mk (-f) (have : IsTopologicalAddGroup E := ⟨⟩; hf.neg) :=
  rfl

/-- Subtraction of `L0Prob.mk` classes commutes with pointwise subtraction. -/
@[simp]
theorem mk_sub_mk [AddGroup E] [ContinuousAdd E] [ContinuousNeg E] (f g : α → E)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    mk f hf - mk g hg = mk (f - g) (have : IsTopologicalAddGroup E := ⟨⟩; hf.sub hg) :=
  rfl

/-- Scalar multiplication of `L0Prob.mk` commutes with pointwise scalar multiplication. -/
@[simp]
theorem smul_mk {𝕜 : Type*} [SMul 𝕜 E] [ContinuousConstSMul 𝕜 E] (c : 𝕜) (f : α → E)
    (hf : AEStronglyMeasurable f μ) :
    c • mk f hf = mk (c • f) (hf.const_smul c) :=
  rfl

end Algebra

end L0Prob

section ContinuousNegHelpers

/-- A complex topological vector space has continuous negation. -/
scoped instance (priority := 50) instContinuousNegOfComplexModule {E : Type*} [TopologicalSpace E]
    [AddCommGroup E] [Module ℂ E] [ContinuousConstSMul ℂ E] : ContinuousNeg E :=
  ContinuousNeg.of_continuousConstSMul ℂ E

/-- A right-translation-invariant pseudometric group has continuous negation. -/
scoped instance (priority := 40) instContinuousNegOfTranslationInvariant {E : Type*}
    [PseudoMetricSpace E] [AddCommGroup E] [IsTranslationInvariantDist E] :
    ContinuousNeg E where
  continuous_neg := by
    refine Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε, hε, fun y hy ↦ ?_⟩
    have hdist : dist (-y) (-x) = dist x y := by
      calc dist (-y) (-x)
          = dist (-y + (x + y)) (-x + (x + y)) :=
            (IsTranslationInvariantDist.dist_add_right (-y) (-x) (x + y)).symm
        _ = dist x y := by simp [add_comm]
    rw [hdist, dist_comm]
    exact hy

/-- Additive commutative group structure on `L0Prob α E μ` when `E` is a complex topological
vector space. -/
instance (priority := 50) instAddCommGroupOfComplexModule {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [TopologicalSpace E] [AddCommGroup E] [Module ℂ E] [ContinuousAdd E]
    [ContinuousSMul ℂ E] : AddCommGroup (L0Prob α E μ) :=
  @L0Prob.instAddCommGroup α E _ μ _ _ _ (ContinuousNeg.of_continuousConstSMul ℂ E)

/-- Additive commutative group structure on `L0Prob α E μ` when `E` is a right-translation-invariant
pseudometric group. -/
instance (priority := 40) instAddCommGroupOfTranslationInvariant {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [PseudoMetricSpace E] [AddCommGroup E] [ContinuousAdd E]
    [IsTranslationInvariantDist E] : AddCommGroup (L0Prob α E μ) :=
  @L0Prob.instAddCommGroup α E _ μ _ _ _ instContinuousNegOfTranslationInvariant

end ContinuousNegHelpers

section ProbDist

/-- Integral convergence-in-probability metric on `L0Prob α E μ`:
$P(\psi, \varphi) = \int_{\alpha} d_b(\psi(e), \varphi(e)) \, d\mu(e)$. -/
noncomputable def probDist {α E : Type*} [MeasurableSpace α] {μ : Measure α} [MetricSpace E]
    (ψ φ : L0Prob α E μ) : ℝ :=
  ∫ e, boundedDist (ψ e) (φ e) ∂μ

private lemma integrable_boundedDist_of_aestronglyMeasurable {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] [MetricSpace E] {f g : α → E}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    Integrable (fun e ↦ boundedDist (f e) (g e)) μ := by
  have hmeas : AEStronglyMeasurable (fun e ↦ boundedDist (f e) (g e)) μ := by
    simp only [boundedDist]
    exact ((hf.dist hg).aemeasurable.div
      (aemeasurable_const.add (hf.dist hg).aemeasurable)).aestronglyMeasurable
  refine Integrable.of_bound hmeas 1 (Eventually.of_forall fun e ↦ ?_)
  rw [Real.norm_of_nonneg (boundedDist_nonneg _ _)]
  exact boundedDist_le_one _ _

/-- Integrability of $e \mapsto d_b(\psi(e), \varphi(e))$ on a finite measure space. -/
theorem integrable_boundedDist {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [MetricSpace E] (ψ φ : L0Prob α E μ) :
    Integrable (fun e ↦ boundedDist (ψ e) (φ e)) μ :=
  integrable_boundedDist_of_aestronglyMeasurable ψ.aestronglyMeasurable φ.aestronglyMeasurable

/-- Definitional unfolding of `probDist`. -/
theorem probDist_def {α E : Type*} [MeasurableSpace α] {μ : Measure α} [MetricSpace E]
    (ψ φ : L0Prob α E μ) :
    probDist ψ φ = ∫ e, boundedDist (ψ e) (φ e) ∂μ := rfl

/-- Almost-everywhere congruence invariance of `probDist`. -/
theorem probDist_congr_ae {α E : Type*} [MeasurableSpace α] {μ : Measure α} [MetricSpace E]
    {ψ φ : L0Prob α E μ} {f g : α → E}
    (hf : (ψ : α → E) =ᵐ[μ] f) (hg : (φ : α → E) =ᵐ[μ] g) :
    probDist ψ φ = ∫ e, boundedDist (f e) (g e) ∂μ := by
  simp only [probDist_def]
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with e he₁ he₂
  rw [he₁, he₂]

/-- Integral formula for `probDist` on `L0Prob.mk` classes. -/
theorem probDist_mk_mk {α E : Type*} [MeasurableSpace α] {μ : Measure α} [MetricSpace E]
    {f g : α → E} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    probDist (L0Prob.mk f hf) (L0Prob.mk g hg) = ∫ e, boundedDist (f e) (g e) ∂μ :=
  probDist_congr_ae (L0Prob.coeFn_mk f hf) (L0Prob.coeFn_mk g hg)

/-- Self-distance vanishes for `probDist`. -/
@[simp]
theorem probDist_self {α E : Type*} [MeasurableSpace α] {μ : Measure α} [MetricSpace E]
    (ψ : L0Prob α E μ) : probDist ψ ψ = 0 := by
  simp [probDist_def]

/-- Symmetry of `probDist`. -/
theorem probDist_comm {α E : Type*} [MeasurableSpace α] {μ : Measure α} [MetricSpace E]
    (ψ φ : L0Prob α E μ) : probDist ψ φ = probDist φ ψ := by
  simp only [probDist_def, boundedDist_comm]

/-- Nonnegativity of `probDist`. -/
theorem probDist_nonneg {α E : Type*} [MeasurableSpace α] {μ : Measure α} [MetricSpace E]
    (ψ φ : L0Prob α E μ) : 0 ≤ probDist ψ φ := by
  rw [probDist_def]
  exact integral_nonneg fun e ↦ boundedDist_nonneg (ψ e) (φ e)

/-- Universal upper bound `probDist ψ φ ≤ μ.real univ`. -/
theorem probDist_le_measureReal_univ {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [MetricSpace E] (ψ φ : L0Prob α E μ) :
    probDist ψ φ ≤ μ.real univ := by
  rw [probDist_def]
  calc ∫ e, boundedDist (ψ e) (φ e) ∂μ
      ≤ ∫ _, (1 : ℝ) ∂μ :=
        integral_mono (integrable_boundedDist ψ φ) (integrable_const 1)
          fun e ↦ boundedDist_le_one (ψ e) (φ e)
    _ = μ.real univ := by simp

/-- Triangle inequality for `probDist`. -/
theorem probDist_triangle {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [MetricSpace E] (ψ φ χ : L0Prob α E μ) :
    probDist ψ χ ≤ probDist ψ φ + probDist φ χ := by
  simp only [probDist_def]
  calc ∫ e, boundedDist (ψ e) (χ e) ∂μ
      ≤ ∫ e, (boundedDist (ψ e) (φ e) + boundedDist (φ e) (χ e)) ∂μ :=
        integral_mono (integrable_boundedDist ψ χ)
          ((integrable_boundedDist ψ φ).add (integrable_boundedDist φ χ))
          fun e ↦ boundedDist_triangle (ψ e) (φ e) (χ e)
    _ = (∫ e, boundedDist (ψ e) (φ e) ∂μ) + ∫ e, boundedDist (φ e) (χ e) ∂μ :=
        integral_add (integrable_boundedDist ψ φ) (integrable_boundedDist φ χ)

/-- Separation of equivalence classes by `probDist` on a finite measure space. -/
theorem eq_of_probDist_eq_zero {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [MetricSpace E] {ψ φ : L0Prob α E μ} (h : probDist ψ φ = 0) :
    ψ = φ := by
  rw [probDist_def, integral_eq_zero_iff_of_nonneg (fun e ↦ boundedDist_nonneg (ψ e) (φ e))
    (integrable_boundedDist ψ φ)] at h
  ext1
  apply AEEqFun.ext
  filter_upwards [h] with e he
  exact (boundedDist_eq_zero_iff (ψ e) (φ e)).mp he

/-- Metric space structure on `L0Prob α E μ` induced by `probDist`. -/
noncomputable instance instMetricSpaceL0Prob {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [MetricSpace E] : MetricSpace (L0Prob α E μ) where
  dist := probDist
  dist_self := probDist_self
  dist_comm := probDist_comm
  dist_triangle := probDist_triangle
  eq_of_dist_eq_zero := eq_of_probDist_eq_zero

/-- The distance function on `L0Prob α E μ` is `probDist`. -/
theorem L0Prob.dist_eq {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [MetricSpace E] (ψ φ : L0Prob α E μ) :
    dist ψ φ = probDist ψ φ := rfl

/-- Right-translation invariance of `probDist`. -/
theorem probDist_add_right {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [MetricSpace E] [AddCommGroup E] [ContinuousAdd E] [IsTranslationInvariantDist E]
    (ψ φ χ : L0Prob α E μ) :
    probDist (ψ + χ) (φ + χ) = probDist ψ φ := by
  rw [probDist_congr_ae (L0Prob.coeFn_add ψ χ) (L0Prob.coeFn_add φ χ)]
  simp only [probDist_def, Pi.add_apply, boundedDist_add_right]

/-- Addition on `L0Prob α E μ` is continuous whenever the metric on `E` is right-translation
invariant. -/
instance continuousAdd_L0Prob_of_translationInvariant {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] [MetricSpace E] [AddCommGroup E] [ContinuousAdd E]
    [IsTranslationInvariantDist E] : ContinuousAdd (L0Prob α E μ) where
  continuous_add := by
    refine Metric.continuous_iff.mpr fun p ε hε ↦ ⟨ε / 2, half_pos hε, fun q hq ↦ ?_⟩
    have h₁ : dist q.1 p.1 < ε / 2 := (le_max_left _ _).trans_lt hq
    have h₂ : dist q.2 p.2 < ε / 2 := (le_max_right _ _).trans_lt hq
    have hadd₁ : dist (q.1 + q.2) (p.1 + q.2) = dist q.1 p.1 := by
      simp only [L0Prob.dist_eq, probDist_add_right]
    have hadd₂ : dist (p.1 + q.2) (p.1 + p.2) = dist q.2 p.2 := by
      rw [add_comm p.1 q.2, add_comm p.1 p.2]
      simp only [L0Prob.dist_eq, probDist_add_right]
    calc dist (q.1 + q.2) (p.1 + p.2)
        ≤ dist (q.1 + q.2) (p.1 + q.2) + dist (p.1 + q.2) (p.1 + p.2) := dist_triangle _ _ _
      _ = dist q.1 p.1 + dist q.2 p.2 := by rw [hadd₁, hadd₂]
      _ < ε / 2 + ε / 2 := add_lt_add h₁ h₂
      _ = ε := add_halves ε

/-- Lipschitz-type bound for scalar multiplication on `L0Prob α E μ` when `E` is normed. -/
theorem probDist_smul_le_of_normed {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ℂ) (ψ φ : L0Prob α E μ) :
    dist (c • ψ) (c • φ) ≤ max ‖c‖ 1 * dist ψ φ := by
  rw [L0Prob.dist_eq, L0Prob.dist_eq]
  rw [probDist_congr_ae (L0Prob.coeFn_smul c ψ) (L0Prob.coeFn_smul c φ), probDist_def,
    ← integral_const_mul]
  refine integral_mono
    (integrable_boundedDist_of_aestronglyMeasurable
      (ψ.aestronglyMeasurable.const_smul c) (φ.aestronglyMeasurable.const_smul c))
    ((integrable_boundedDist ψ φ).const_mul (max ‖c‖ 1)) fun e ↦ ?_
  have h1 : boundedDist (c • ψ e) (c • φ e) ≤
      (max ‖c‖ 1 * dist (ψ e) (φ e)) / (1 + max ‖c‖ 1 * dist (ψ e) (φ e)) := by
    refine div_one_add_mono dist_nonneg ?_
    rw [dist_smul₀]
    exact mul_le_mul_of_nonneg_right (le_max_left ‖c‖ 1) dist_nonneg
  exact h1.trans (boundedDist_mul_le (le_max_right ‖c‖ 1) dist_nonneg)

/-- For any metric space `E` with `AddCommGroup E`, `Module ℂ E`, and `ContinuousSMul ℂ E` and
any fixed `ψ ∈ L^0(μ; E)`, the scalar map `a ↦ a • ψ` is continuous. -/
theorem continuous_smul_left_L0Prob {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [MetricSpace E] [AddCommGroup E] [Module ℂ E]
    [ContinuousSMul ℂ E] (ψ : L0Prob α E μ) :
    Continuous (fun a : ℂ ↦ a • ψ) := by
  refine continuous_iff_seqContinuous.mpr fun a a₀ ha ↦ ?_
  rw [tendsto_iff_dist_tendsto_zero]
  dsimp only [Function.comp_def]
  have h_eq : (fun n : ℕ ↦ dist (a n • ψ) (a₀ • ψ)) =
      fun n : ℕ ↦ ∫ e, boundedDist (a n • ψ e) (a₀ • ψ e) ∂μ := by
    ext n
    rw [L0Prob.dist_eq]
    exact probDist_congr_ae (L0Prob.coeFn_smul (a n) ψ) (L0Prob.coeFn_smul a₀ ψ)
  rw [h_eq]
  have hlim : Tendsto (fun n : ℕ ↦ ∫ e, boundedDist (a n • ψ e) (a₀ • ψ e) ∂μ) atTop
      (𝓝 (∫ _, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ ?_) (integrable_const 1)
      (fun n ↦ Eventually.of_forall fun e ↦ ?_)
      (Eventually.of_forall fun e ↦ ?_)
    · simp only [boundedDist]
      have hsmul₁ : AEStronglyMeasurable (fun e ↦ a n • ψ e) μ :=
        ψ.aestronglyMeasurable.const_smul (a n)
      have hsmul₂ : AEStronglyMeasurable (fun e ↦ a₀ • ψ e) μ :=
        ψ.aestronglyMeasurable.const_smul a₀
      exact ((hsmul₁.dist hsmul₂).aemeasurable.div
        (aemeasurable_const.add (hsmul₁.dist hsmul₂).aemeasurable)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (boundedDist_nonneg _ _)]
      exact boundedDist_le_one _ _
    · have hpt : Tendsto (fun n : ℕ ↦ dist (a n • ψ e) (a₀ • ψ e)) atTop (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.mp (ha.smul_const (ψ e))
      exact squeeze_zero (fun n ↦ boundedDist_nonneg _ _) (fun n ↦ boundedDist_le_dist _ _) hpt
  simpa using hlim

/-- Joint continuity of $\mathbb{C}$-scalar multiplication on `L0Prob α E μ` when $E$ is a complex
normed space. -/
instance continuousSMul_L0Prob_of_normed {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ContinuousSMul ℂ (L0Prob α E μ) where
  continuous_smul := by
    refine Metric.continuous_iff.mpr fun p ε hε ↦ ?_
    obtain ⟨δ₁, hδ₁, hleft⟩ :=
      Metric.continuous_iff.mp (continuous_smul_left_L0Prob p.2) p.1 (ε / 2) (half_pos hε)
    let M : ℝ := ‖p.1‖ + 1
    have hM_pos : 0 < M := by positivity
    let δ₂ : ℝ := (ε / 2) / M
    have hδ₂ : 0 < δ₂ := div_pos (half_pos hε) hM_pos
    refine ⟨min (min 1 δ₁) δ₂, lt_min (lt_min zero_lt_one hδ₁) hδ₂, fun q hq ↦ ?_⟩
    have hc_dist : dist q.1 p.1 < min (min 1 δ₁) δ₂ := (le_max_left _ _).trans_lt hq
    have hψ_dist : dist q.2 p.2 < min (min 1 δ₁) δ₂ := (le_max_right _ _).trans_lt hq
    have hc1 : dist q.1 p.1 < 1 := hc_dist.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hcδ₁ : dist q.1 p.1 < δ₁ := hc_dist.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hψδ₂ : dist q.2 p.2 < δ₂ := hψ_dist.trans_le (min_le_right _ _)
    have hnorm_c : ‖q.1‖ ≤ M := by
      have htri : ‖q.1‖ ≤ ‖p.1‖ + dist q.1 p.1 := by
        simpa [dist_eq_norm, dist_comm] using norm_le_insert' q.1 p.1
      linarith
    have hmax_le : max ‖q.1‖ 1 ≤ M := max_le hnorm_c (by simp [M])
    have hterm₁ : dist (q.1 • q.2) (q.1 • p.2) < ε / 2 := by
      calc dist (q.1 • q.2) (q.1 • p.2)
          ≤ max ‖q.1‖ 1 * dist q.2 p.2 := probDist_smul_le_of_normed q.1 q.2 p.2
        _ ≤ M * dist q.2 p.2 := mul_le_mul_of_nonneg_right hmax_le dist_nonneg
        _ < M * δ₂ := mul_lt_mul_of_pos_left hψδ₂ hM_pos
        _ = ε / 2 := mul_div_cancel₀ (ε / 2) hM_pos.ne'
    have hterm₂ : dist (q.1 • p.2) (p.1 • p.2) < ε / 2 := hleft q.1 hcδ₁
    calc dist (q.1 • q.2) (p.1 • p.2)
        ≤ dist (q.1 • q.2) (q.1 • p.2) + dist (q.1 • p.2) (p.1 • p.2) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hterm₁ hterm₂
      _ = ε := add_halves ε

/-! ### 5. Uniform Equivalence with `KyFanInMeasure` and Countable Product Decomposition -/

private lemma probDist_le_of_kyFan_lt {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [MetricSpace E] {ψ φ : L0Prob α E μ} {δ : ℝ} (hδ : 0 < δ)
    (h : (kyFanEDist μ ψ φ).toReal < δ) :
    probDist ψ φ ≤ δ * (1 + μ.real univ) := by
  have hkf_lt : kyFanEDist μ ψ φ < ENNReal.ofReal δ :=
    (ENNReal.lt_ofReal_iff_toReal_lt (kyFanEDist_ne_top μ ψ φ)).mpr h
  have hmeas_lt : μ {e | ENNReal.ofReal δ < edist (ψ e) (φ e)} ≤ ENNReal.ofReal δ :=
    kyFanEDist_le_iff.mp hkf_lt.le
  let A : Set α := {e | δ < dist (ψ e) (φ e)}
  have hA_eq : A = {e | ENNReal.ofReal δ < edist (ψ e) (φ e)} := by
    ext e
    simp only [A, mem_ofPred_eq]
    rw [edist_dist (ψ e) (φ e)]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hδ.le).symm
  have hmeas_A : μ A ≤ ENNReal.ofReal δ := hA_eq ▸ hmeas_lt
  have hdist_meas : Measurable (fun e ↦ dist (ψ e) (φ e)) :=
    (ψ.toAEEqFun.stronglyMeasurable.dist φ.toAEEqFun.stronglyMeasurable).measurable
  have hA_meas : MeasurableSet A := measurableSet_lt measurable_const hdist_meas
  rw [probDist_def, ← integral_add_compl hA_meas (integrable_boundedDist ψ φ)]
  have h_on_A : (∫ e in A, boundedDist (ψ e) (φ e) ∂μ) ≤ δ := by
    have hle : (∫ e in A, boundedDist (ψ e) (φ e) ∂μ) ≤ ∫ _ in A, (1 : ℝ) ∂μ :=
      setIntegral_mono_on (integrable_boundedDist ψ φ).integrableOn
        (integrable_const 1).integrableOn hA_meas fun e _ ↦ boundedDist_le_one _ _
    rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def] at hle
    exact hle.trans (ENNReal.toReal_le_of_le_ofReal hδ.le hmeas_A)
  have h_on_Ac : (∫ e in Aᶜ, boundedDist (ψ e) (φ e) ∂μ) ≤ δ * μ.real univ := by
    have hle : (∫ e in Aᶜ, boundedDist (ψ e) (φ e) ∂μ) ≤ ∫ _ in Aᶜ, δ ∂μ := by
      refine setIntegral_mono_on (integrable_boundedDist ψ φ).integrableOn
        (integrable_const δ).integrableOn hA_meas.compl fun e he ↦ ?_
      have hle_δ : dist (ψ e) (φ e) ≤ δ := not_lt.mp he
      exact (boundedDist_le_dist (ψ e) (φ e)).trans hle_δ
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ Aᶜ)) hδ.le)
  linarith

private lemma kyFan_le_of_probDist_lt {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [MetricSpace E] {ψ φ : L0Prob α E μ} {r : ℝ} (hr : 0 < r)
    (h : probDist ψ φ < r * (r / (1 + r))) :
    (kyFanEDist μ ψ φ).toReal ≤ r := by
  suffices hkf : kyFanEDist μ ψ φ ≤ ENNReal.ofReal r from
    ENNReal.toReal_le_of_le_ofReal hr.le hkf
  rw [kyFanEDist_le_iff]
  let B : Set α := {e | r < dist (ψ e) (φ e)}
  have hB_eq : {e | ENNReal.ofReal r < edist (ψ e) (φ e)} = B := by
    ext e
    simp only [B, mem_ofPred_eq]
    rw [edist_dist (ψ e) (φ e)]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.le
  rw [hB_eq]
  have hdist_meas : Measurable (fun e ↦ dist (ψ e) (φ e)) :=
    (ψ.toAEEqFun.stronglyMeasurable.dist φ.toAEEqFun.stronglyMeasurable).measurable
  have hB_meas : MeasurableSet B := measurableSet_lt measurable_const hdist_meas
  let c : ℝ := r / (1 + r)
  have hc_pos : 0 < c := by positivity
  have hmul_le : c * μ.real B ≤ probDist ψ φ := by
    have h1 : c * μ.real B = ∫ _ in B, c ∂μ := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    have h2 : (∫ _ in B, c ∂μ) ≤ ∫ e in B, boundedDist (ψ e) (φ e) ∂μ := by
      refine setIntegral_mono_on (integrable_const c).integrableOn
        (integrable_boundedDist ψ φ).integrableOn hB_meas fun e he ↦ ?_
      exact div_one_add_mono hr.le (le_of_lt he)
    have h3 : (∫ e in B, boundedDist (ψ e) (φ e) ∂μ) ≤ probDist ψ φ := by
      rw [probDist_def]
      exact setIntegral_le_integral (integrable_boundedDist ψ φ)
        (Eventually.of_forall fun e ↦ boundedDist_nonneg _ _)
    exact (h1.trans_le h2).trans h3
  have hB_lt : μ.real B < r := by
    have hmul_lt : c * μ.real B < c * r := hmul_le.trans_lt (by simpa [c, mul_comm] using h)
    exact lt_of_mul_lt_mul_left hmul_lt hc_pos.le
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ B), ← measureReal_def]
  exact ENNReal.ofReal_le_ofReal hB_lt.le

/-- Uniform equivalence between `L0Prob α E μ` and `MeasureTheory.KyFanInMeasure α E μ`. -/
noncomputable def uniformEquivKyFanInMeasure {α E : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] [MetricSpace E] :
    L0Prob α E μ ≃ᵤ MeasureTheory.KyFanInMeasure α E μ where
  toFun ψ := MeasureTheory.KyFanInMeasure.ofAEEqFun ψ.toAEEqFun
  invFun u := L0Prob.ofAEEqFun u.toAEEqFun
  left_inv _ := rfl
  right_inv _ := rfl
  uniformContinuous_toFun := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    let r : ℝ := min (ε / 2) 1
    have hr_pos : 0 < r := lt_min (half_pos hε) zero_lt_one
    refine ⟨r * (r / (1 + r)), by positivity, fun {ψ φ} h ↦ ?_⟩
    rw [L0Prob.dist_eq] at h
    rw [MeasureTheory.KyFanInMeasure.dist_eq]
    exact (kyFan_le_of_probDist_lt hr_pos h).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))
  uniformContinuous_invFun := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    let M : ℝ := 1 + μ.real univ
    have hM_pos : 0 < M := by positivity
    let δ : ℝ := (ε / 2) / M
    have hδ_pos : 0 < δ := div_pos (half_pos hε) hM_pos
    refine ⟨δ, hδ_pos, fun {u v} h ↦ ?_⟩
    rw [MeasureTheory.KyFanInMeasure.dist_eq] at h
    rw [L0Prob.dist_eq]
    have hle : probDist (L0Prob.ofAEEqFun u.toAEEqFun) (L0Prob.ofAEEqFun v.toAEEqFun) ≤ δ * M :=
      probDist_le_of_kyFan_lt hδ_pos h
    have hlt : δ * M < ε := by
      rw [div_mul_cancel₀ (ε / 2) hM_pos.ne']
      exact half_lt_self hε
    exact hle.trans_lt hlt

/-- Homeomorphism between `L0Prob α E μ` and `MeasureTheory.KyFanInMeasure α E μ`. -/
noncomputable def homeomorphKyFanInMeasure {α E : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] [MetricSpace E] :
    L0Prob α E μ ≃ₜ MeasureTheory.KyFanInMeasure α E μ :=
  (uniformEquivKyFanInMeasure μ).toHomeomorph

/-- Applying `homeomorphKyFanInMeasure μ` wraps `ψ.toAEEqFun` as a `KyFanInMeasure` class. -/
@[simp]
theorem homeomorphKyFanInMeasure_apply {α E : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] [MetricSpace E] (ψ : L0Prob α E μ) :
    homeomorphKyFanInMeasure μ ψ = MeasureTheory.KyFanInMeasure.ofAEEqFun ψ.toAEEqFun := rfl

/-- Applying the inverse of `homeomorphKyFanInMeasure μ` wraps `u.toAEEqFun` as an `L0Prob`
class. -/
@[simp]
theorem homeomorphKyFanInMeasure_symm_apply {α E : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] [MetricSpace E]
    (u : MeasureTheory.KyFanInMeasure α E μ) :
    (homeomorphKyFanInMeasure μ).symm u = L0Prob.ofAEEqFun u.toAEEqFun := rfl

/-- Convergence in `L0Prob α E μ` along any filter coincides with convergence in `μ`-measure
of the underlying function representatives. -/
theorem tendsto_L0Prob_iff_tendstoInMeasure {α ι E : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] [MetricSpace E]
    {ψ : ι → L0Prob α E μ} {l : Filter ι} {φ : L0Prob α E μ} :
    Tendsto ψ l (𝓝 φ) ↔ TendstoInMeasure μ (fun i ↦ (ψ i : α → E)) l φ := by
  have hind := (homeomorphKyFanInMeasure μ).isInducing.tendsto_nhds_iff (f := ψ) (y := φ) (l := l)
  rw [hind]
  exact MeasureTheory.KyFanInMeasure.tendsto_kyFanInMeasure_iff_tendstoInMeasure

private lemma aestronglyMeasurable_piNat_of_coords {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [MetricSpace E] [SeparableSpace E] (Φ : ℕ → L0Prob α E μ) :
    AEStronglyMeasurable (fun e n ↦ Φ n e) μ := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have _ : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  have hae : AEMeasurable (fun e n ↦ Φ n e) μ :=
    aemeasurable_pi_iff.mpr fun n ↦ (Φ n).aestronglyMeasurable.aemeasurable
  exact hae.aestronglyMeasurable

/-- Coordinatewise $\mathbb{C}$-linear isomorphism between `L0Prob α (ℕ → E) μ` and
`ℕ → L0Prob α E μ` when $E$ is a separable metrizable complex topological vector space. -/
noncomputable def piNatLinearEquiv {α E : Type*} [MeasurableSpace α] (μ : Measure α)
    [MetricSpace E] [AddCommGroup E] [Module ℂ E] [ContinuousAdd E] [ContinuousSMul ℂ E]
    [SeparableSpace E] :
    L0Prob α (ℕ → E) μ ≃ₗ[ℂ] (ℕ → L0Prob α E μ) where
  toFun ψ n := L0Prob.mk (fun e ↦ ψ e n) ((continuous_apply n).comp_aestronglyMeasurable
    ψ.aestronglyMeasurable)
  invFun Φ := L0Prob.mk (fun e n ↦ Φ n e) (by
    let _ : MeasurableSpace E := borel E
    have _ : BorelSpace E := ⟨rfl⟩
    have _ : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
    exact (aemeasurable_pi_iff.mpr
      fun n ↦ (Φ n).aestronglyMeasurable.aemeasurable).aestronglyMeasurable)
  left_inv ψ := by
    refine L0Prob.ext (AEEqFun.ext ?_)
    have hcoords : ∀ n : ℕ, (fun e ↦ (L0Prob.mk (fun e' ↦ ψ e' n)
        ((continuous_apply n).comp_aestronglyMeasurable ψ.aestronglyMeasurable) : α → E) e) =ᵐ[μ]
        fun e ↦ ψ e n :=
      fun n ↦ L0Prob.coeFn_mk (fun e ↦ ψ e n) _
    filter_upwards [L0Prob.coeFn_mk (fun e n ↦ (L0Prob.mk (fun e' ↦ ψ e' n)
        ((continuous_apply n).comp_aestronglyMeasurable ψ.aestronglyMeasurable) : α → E) e) _,
      ae_all_iff.mpr hcoords] with e he₁ he₂
    rw [he₁]
    ext n
    exact he₂ n
  right_inv Φ := by
    funext n
    refine L0Prob.ext (AEEqFun.ext ?_)
    filter_upwards [L0Prob.coeFn_mk (fun e ↦ (L0Prob.mk (fun e' k ↦ Φ k e')
        (aestronglyMeasurable_piNat_of_coords Φ) : α → ℕ → E) e n) _,
      L0Prob.coeFn_mk (fun e' k ↦ Φ k e')
      (aestronglyMeasurable_piNat_of_coords Φ)] with e he₁ he₂
    rw [he₁]
    exact congr_fun he₂ n
  map_add' ψ φ := by
    funext n
    let ψn : L0Prob α E μ :=
      L0Prob.mk (fun e ↦ ψ e n) ((continuous_apply n).comp_aestronglyMeasurable
        ψ.aestronglyMeasurable)
    let φn : L0Prob α E μ :=
      L0Prob.mk (fun e ↦ φ e n) ((continuous_apply n).comp_aestronglyMeasurable
        φ.aestronglyMeasurable)
    refine L0Prob.ext (AEEqFun.ext ?_)
    filter_upwards [L0Prob.coeFn_mk (fun e ↦ (ψ + φ) e n) _, L0Prob.coeFn_add ψn φn,
      L0Prob.coeFn_mk (fun e ↦ ψ e n) _, L0Prob.coeFn_mk (fun e ↦ φ e n) _,
      L0Prob.coeFn_add ψ φ] with e h₁ h₂ h₃ h₄ h₅
    rw [h₁, Pi.add_apply, h₂, Pi.add_apply, h₃, h₄, h₅]
    rfl
  map_smul' c ψ := by
    funext n
    let ψn : L0Prob α E μ :=
      L0Prob.mk (fun e ↦ ψ e n) ((continuous_apply n).comp_aestronglyMeasurable
        ψ.aestronglyMeasurable)
    refine L0Prob.ext (AEEqFun.ext ?_)
    filter_upwards [L0Prob.coeFn_mk (fun e ↦ (c • ψ) e n) _, L0Prob.coeFn_smul c ψn,
      L0Prob.coeFn_mk (fun e ↦ ψ e n) _, L0Prob.coeFn_smul c ψ] with e h₁ h₂ h₃ h₄
    rw [h₁, RingHom.id_apply, Pi.smul_apply, h₂, Pi.smul_apply, h₃, h₄]
    rfl

/-- Coordinatewise homeomorphism between `L0Prob α (ℕ → E) μ` and `ℕ → L0Prob α E μ` when
$\mu$ is finite and $E$ is a separable metrizable complex topological vector space. -/
noncomputable def piNatHomeomorph {α E : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] [MetricSpace E] [AddCommGroup E] [Module ℂ E] [ContinuousAdd E]
    [ContinuousSMul ℂ E] [SeparableSpace E] :
    L0Prob α (ℕ → E) μ ≃ₜ (ℕ → L0Prob α E μ) where
  toEquiv := (piNatLinearEquiv μ).toEquiv
  continuous_toFun := by
    rw [continuous_pi_iff]
    intro n
    refine Metric.continuous_iff.mpr fun ψ ε hε ↦ ⟨(1 / 2 : ℝ) ^ (n + 2) * ε, by positivity, ?_⟩
    intro φ hφ
    have hcoord_le : dist (piNatLinearEquiv μ φ n) (piNatLinearEquiv μ ψ n) ≤
        2 ^ (n + 2) * dist φ ψ := by
      rw [L0Prob.dist_eq, L0Prob.dist_eq]
      change probDist
          (L0Prob.mk (fun e ↦ φ e n)
            ((continuous_apply n).comp_aestronglyMeasurable φ.aestronglyMeasurable))
          (L0Prob.mk (fun e ↦ ψ e n)
            ((continuous_apply n).comp_aestronglyMeasurable ψ.aestronglyMeasurable)) ≤
        2 ^ (n + 2) * probDist φ ψ
      rw [probDist_mk_mk, probDist_def, ← integral_const_mul]
      refine integral_mono
        (integrable_boundedDist_of_aestronglyMeasurable
          ((continuous_apply n).comp_aestronglyMeasurable φ.aestronglyMeasurable)
          ((continuous_apply n).comp_aestronglyMeasurable ψ.aestronglyMeasurable))
        ((integrable_boundedDist φ ψ).const_mul ((2 : ℝ) ^ (n + 2))) fun e ↦ ?_
      set b : ℝ := boundedDist (φ e n) (ψ e n)
      have hb_nonneg : 0 ≤ b := boundedDist_nonneg _ _
      have hb_le_one : b ≤ 1 := boundedDist_le_one _ _
      have hterm_le : (1 / 2 : ℝ) ^ (n + 1) * b ≤ dist (φ e) (ψ e) := by
        rw [seqProdMetricSpace_dist_eq, seqProdDist_def]
        exact (seqProdDist_summable (φ e) (ψ e)).le_tsum n
          (fun k _ ↦ mul_nonneg (by positivity) (boundedDist_nonneg _ _))
      have hbd_ge : ((1 / 2 : ℝ) ^ (n + 1) * b) / (1 + (1 / 2 : ℝ) ^ (n + 1) * b) ≤
          boundedDist (φ e) (ψ e) :=
        div_one_add_mono (by positivity) hterm_le
      have hden_le : 1 + (1 / 2 : ℝ) ^ (n + 1) * b ≤ 2 := by
        have hp : (1 / 2 : ℝ) ^ (n + 1) * b ≤ 1 := by
          calc (1 / 2 : ℝ) ^ (n + 1) * b ≤ 1 * 1 :=
                mul_le_mul (pow_le_one₀ (by positivity) (by norm_num)) hb_le_one hb_nonneg
                  zero_le_one
            _ = 1 := one_mul 1
        linarith
      have hdiv_ge : ((1 / 2 : ℝ) ^ (n + 1) * b) / 2 ≤
          ((1 / 2 : ℝ) ^ (n + 1) * b) / (1 + (1 / 2 : ℝ) ^ (n + 1) * b) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
      have hpow_one : (2 : ℝ) ^ (n + 2) * (1 / 2 : ℝ) ^ (n + 2) = 1 := by
        rw [← mul_pow]
        norm_num
      have hpow_eq : (2 : ℝ) ^ (n + 2) * (((1 / 2 : ℝ) ^ (n + 1) * b) / 2) = b := by
        calc (2 : ℝ) ^ (n + 2) * (((1 / 2 : ℝ) ^ (n + 1) * b) / 2)
            = ((2 : ℝ) ^ (n + 2) * (1 / 2 : ℝ) ^ (n + 2)) * b := by ring
          _ = 1 * b := by rw [hpow_one]
          _ = b := one_mul b
      calc b = (2 : ℝ) ^ (n + 2) * (((1 / 2 : ℝ) ^ (n + 1) * b) / 2) := hpow_eq.symm
        _ ≤ (2 : ℝ) ^ (n + 2) * boundedDist (φ e) (ψ e) :=
            mul_le_mul_of_nonneg_left (hdiv_ge.trans hbd_ge) (by positivity)
    have hmul_lt : (2 : ℝ) ^ (n + 2) * dist φ ψ < ε := by
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (n + 2) := by positivity
      have hpow_one : (2 : ℝ) ^ (n + 2) * (1 / 2 : ℝ) ^ (n + 2) = 1 := by
        rw [← mul_pow]
        norm_num
      calc (2 : ℝ) ^ (n + 2) * dist φ ψ
          < (2 : ℝ) ^ (n + 2) * ((1 / 2 : ℝ) ^ (n + 2) * ε) :=
            mul_lt_mul_of_pos_left hφ hpow_pos
        _ = ((2 : ℝ) ^ (n + 2) * (1 / 2 : ℝ) ^ (n + 2)) * ε := by ring
        _ = ε := by rw [hpow_one, one_mul]
    exact hcoord_le.trans_lt hmul_lt
  continuous_invFun := by
    rw [continuous_iff_continuousAt]
    intro Φ₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hM_pos : 0 < μ.real univ + 1 := by positivity
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos (half_pos hε) hM_pos)
      (by norm_num : (1 / 2 : ℝ) < 1)
    have hN_tail : (1 / 2 : ℝ) ^ N * μ.real univ < ε / 2 := by
      calc (1 / 2 : ℝ) ^ N * μ.real univ
          ≤ (1 / 2 : ℝ) ^ N * (μ.real univ + 1) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
        _ < ((ε / 2) / (μ.real univ + 1)) * (μ.real univ + 1) :=
            mul_lt_mul_of_pos_right hN hM_pos
        _ = ε / 2 := div_mul_cancel₀ (ε / 2) hM_pos.ne'
    have hnhds : {Φ : ℕ → L0Prob α E μ | ∀ n ∈ Finset.range N, dist (Φ n) (Φ₀ n) < ε / 2} ∈
        𝓝 Φ₀ := by
      rw [nhds_pi, Filter.mem_pi]
      refine ⟨(Finset.range N : Set ℕ), Finset.finite_toSet _,
        fun n ↦ Metric.ball (Φ₀ n) (ε / 2),
        fun n ↦ Metric.ball_mem_nhds (Φ₀ n) (half_pos hε), fun Φ hΦ n hn ↦ ?_⟩
      exact Metric.mem_ball.mp (hΦ n (Finset.mem_coe.mpr hn))
    refine Filter.mem_of_superset hnhds fun Φ hΦ ↦ ?_
    change dist ((piNatLinearEquiv μ).symm Φ) ((piNatLinearEquiv μ).symm Φ₀) < ε
    rw [L0Prob.dist_eq]
    change probDist
        (L0Prob.mk (fun e n ↦ Φ n e) (aestronglyMeasurable_piNat_of_coords Φ))
        (L0Prob.mk (fun e n ↦ Φ₀ n e) (aestronglyMeasurable_piNat_of_coords Φ₀)) < ε
    rw [probDist_mk_mk (aestronglyMeasurable_piNat_of_coords Φ)
      (aestronglyMeasurable_piNat_of_coords Φ₀)]
    have h_int_le : (∫ e, boundedDist (fun n ↦ Φ n e) (fun n ↦ Φ₀ n e) ∂μ) ≤
        (∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 1) * dist (Φ n) (Φ₀ n)) +
          (1 / 2 : ℝ) ^ N * μ.real univ := by
      have h_integrable_sum : ∀ m : ℕ, Integrable
          (fun e ↦ ∑ n ∈ Finset.range m, (1 / 2 : ℝ) ^ (n + 1) * boundedDist (Φ n e) (Φ₀ n e))
          μ := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          simp_rw [Finset.sum_range_succ]
          exact ih.add ((integrable_boundedDist (Φ m) (Φ₀ m)).const_mul _)
      have h_integral_sum : ∀ m : ℕ, (∫ e, ∑ n ∈ Finset.range m,
          (1 / 2 : ℝ) ^ (n + 1) * boundedDist (Φ n e) (Φ₀ n e) ∂μ) =
          ∑ n ∈ Finset.range m, (1 / 2 : ℝ) ^ (n + 1) * dist (Φ n) (Φ₀ n) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          simp_rw [Finset.sum_range_succ]
          rw [integral_add (h_integrable_sum m)
            ((integrable_boundedDist (Φ m) (Φ₀ m)).const_mul _), ih, integral_const_mul,
            L0Prob.dist_eq, probDist_def]
      have h_pt : ∀ e : α, boundedDist (fun n ↦ Φ n e) (fun n ↦ Φ₀ n e) ≤
          (∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 1) * boundedDist (Φ n e) (Φ₀ n e)) +
            (1 / 2 : ℝ) ^ N := by
        intro e
        have h1 : boundedDist (fun n ↦ Φ n e) (fun n ↦ Φ₀ n e) ≤
            seqProdDist (fun n ↦ Φ n e) (fun n ↦ Φ₀ n e) :=
          boundedDist_le_dist _ _
        have h2 : seqProdDist (fun n ↦ Φ n e) (fun n ↦ Φ₀ n e) =
            (∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 1) * boundedDist (Φ n e) (Φ₀ n e)) +
              ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + N + 1) *
                boundedDist (Φ (k + N) e) (Φ₀ (k + N) e) := by
          rw [seqProdDist_def, ← Summable.sum_add_tsum_nat_add N (seqProdDist_summable _ _)]
        have h3 := seqProdDist_tail_le (fun n ↦ Φ n e) (fun n ↦ Φ₀ n e) N
        linarith
      calc (∫ e, boundedDist (fun n ↦ Φ n e) (fun n ↦ Φ₀ n e) ∂μ)
          ≤ ∫ e, ((∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 1) * boundedDist (Φ n e) (Φ₀ n e)) +
              (1 / 2 : ℝ) ^ N) ∂μ :=
            integral_mono
              (integrable_boundedDist_of_aestronglyMeasurable
                (aestronglyMeasurable_piNat_of_coords Φ)
                (aestronglyMeasurable_piNat_of_coords Φ₀))
              ((h_integrable_sum N).add (integrable_const _)) h_pt
        _ = (∫ e, ∑ n ∈ Finset.range N,
              (1 / 2 : ℝ) ^ (n + 1) * boundedDist (Φ n e) (Φ₀ n e) ∂μ) +
              (1 / 2 : ℝ) ^ N * μ.real univ := by
            rw [integral_add (h_integrable_sum N) (integrable_const _), integral_const, smul_eq_mul,
              mul_comm (μ.real univ)]
        _ = (∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 1) * dist (Φ n) (Φ₀ n)) +
              (1 / 2 : ℝ) ^ N * μ.real univ := by
            rw [h_integral_sum N]
    have h_sum_le : (∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 1) * dist (Φ n) (Φ₀ n)) ≤
        ε / 2 := by
      calc (∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 1) * dist (Φ n) (Φ₀ n))
          ≤ ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 1) * (ε / 2) :=
            Finset.sum_le_sum fun n hn ↦
              mul_le_mul_of_nonneg_left (hΦ n hn).le (by positivity)
        _ = (∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 1)) * (ε / 2) := by rw [← Finset.sum_mul]
        _ ≤ 1 * (ε / 2) := by
            gcongr
            exact (Summable.sum_le_tsum (Finset.range N)
              (fun _ _ ↦ by positivity) summable_half_pow_succ).trans_eq tsum_half_pow_succ
        _ = ε / 2 := one_mul _
    linarith

/-- Applying `piNatHomeomorph μ` agrees with `piNatLinearEquiv μ`. -/
@[simp]
theorem piNatHomeomorph_apply {α E : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] [MetricSpace E] [AddCommGroup E] [Module ℂ E] [ContinuousAdd E]
    [ContinuousSMul ℂ E] [SeparableSpace E] (ψ : L0Prob α (ℕ → E) μ) :
    piNatHomeomorph μ ψ = piNatLinearEquiv μ ψ := rfl

/-- Applying the inverse of `piNatHomeomorph μ` agrees with `(piNatLinearEquiv μ).symm`. -/
@[simp]
theorem piNatHomeomorph_symm_apply {α E : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] [MetricSpace E] [AddCommGroup E] [Module ℂ E] [ContinuousAdd E]
    [ContinuousSMul ℂ E] [SeparableSpace E] (Φ : ℕ → L0Prob α E μ) :
    (piNatHomeomorph μ).symm Φ = (piNatLinearEquiv μ).symm Φ := rfl

end ProbDist

end Papers.arxiv_2201_00268
