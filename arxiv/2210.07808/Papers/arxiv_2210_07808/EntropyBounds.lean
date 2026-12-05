module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conor Snedeker, "Optimal AdaBoost
   Converges", arXiv:2210.07808 (v1), https://arxiv.org/abs/2210.07808. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2210_07808.Orbit

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entropy Identities, Support Vector Bounds, and Asymptotic Margin Limits

Shannon entropy identity for the AdaBoost weight vector, information-theoretic bounds on expected
margins, support-vector weight lower bounds, finite-time margin bounds, and asymptotic margin
equivalences as the cumulative learning coefficient $A_t \to \infty$.

## Main declarations

- `Papers.«arxiv-2210.07808».OptimalAdaBoostOrbit.finiteShannonEntropy_weight_succ`:
  exact identity
  $H(\vec{w}_{t+1}) = \log n + \mathbb{E}_{\vec{w}_{t+1}}[\mathrm{mar}_t] +
  \sum_{k=0}^t \frac{1}{2}\log(1 - r_k^2)$.
- `Papers.«arxiv-2210.07808».OptimalAdaBoostOrbit.expectedMargin_bounds`,
  `Papers.«arxiv-2210.07808».OptimalAdaBoostOrbit.expectedNormMargin_bounds`:
  finite-time lower and upper bounds on $\mathbb{E}_{\vec{w}_{t+1}}[\mathrm{mar}_t]$ and
  $\mathbb{E}_{\vec{w}_{t+1}}[\overline{\mathrm{mar}}_t]$.
- `Papers.«arxiv-2210.07808».OptimalAdaBoostOrbit.IsSupportVector`,
  `Papers.«arxiv-2210.07808».OptimalAdaBoostOrbit.supportVectorIndices`,
  `Papers.«arxiv-2210.07808».OptimalAdaBoostOrbit.supportVectors`,
  `Papers.«arxiv-2210.07808».OptimalAdaBoostOrbit.inv_numExamples_le_weight_of_isSupportVector`:
  support vectors achieving and maintaining the minimum normalized margin, together with the
  automatic lower bound $w_{t+1,i} \ge 1 / n$ for $t$ sufficiently large.
- `Papers.«arxiv-2210.07808».OptimalAdaBoostOrbit.margin_add_halfLog_bounds`,
  `Papers.«arxiv-2210.07808».OptimalAdaBoostOrbit.margin_add_halfLog_bounds_of_isSupportVector`:
  repaired finite-time bounds on $\mathrm{mar}_{t,i} + \sum_{k=0}^t \frac{1}{2}\log(1 - r_k^2)$.
- `OptimalAdaBoostOrbit.tendsto_normMargin_iff_tendsto_neg_inv_normConst_sum_halfLog`,
  `OptimalAdaBoostOrbit.tendsto_expectedNormMargin_iff_tendsto_neg_inv_normConst_sum_halfLog`:
  asymptotic equivalences as $A_t \to \infty$ for support-vector normalized margins and expected
  normalized margins.

## Source correspondence

In `main.tex` (`arXiv:2210.07808v1`):
- Proposition 1 (`main.tex:167–194`): `finiteShannonEntropy_weight_succ`,
  `expectedMargin_lower_bound`, `expectedMargin_upper_bound`, `expectedMargin_bounds`.
- Definition 2 (`main.tex:197–201`): `minNormMargin`, `IsSupportVector`, `supportVectorIndices`,
  `supportVectors`.
- Proposition 5 (`main.tex:240–253`): `margin_add_halfLog_bounds`,
  `margin_add_halfLog_bounds_of_isSupportVector`.
- Lemma 6 (`main.tex:254–265`): `tendsto_normMargin_sub_neg_inv_normConst_sum_halfLog`,
  `tendsto_normMargin_iff_tendsto_neg_inv_normConst_sum_halfLog`.
- Proposition 7 (`main.tex:275–288`):
  `tendsto_expectedNormMargin_sub_neg_inv_normConst_sum_halfLog`,
  `tendsto_expectedNormMargin_iff_tendsto_neg_inv_normConst_sum_halfLog`.
-/

@[expose] public section

namespace InformationTheory

noncomputable def finiteShannonEntropy {X : Type*} [Fintype X] (ν : X → ℝ) : ℝ :=
  -∑ x : X, ν x * Real.log (ν x)

end InformationTheory

open scoped BigOperators Topology
open Filter Finset InformationTheory

private lemma finiteShannonEntropy_def {X : Type*} [Fintype X] (ν : X → ℝ) :
    finiteShannonEntropy ν = -∑ x : X, ν x * Real.log (ν x) := rfl

private lemma finiteShannonEntropy_nonneg {X : Type*} [Fintype X] {ν : X → ℝ}
    (hν : ProbabilityTheory.IsProbDist ν) :
    0 ≤ finiteShannonEntropy ν := by
  rw [finiteShannonEntropy_def, neg_nonneg]
  refine Finset.sum_nonpos fun x _ ↦ ?_
  exact mul_nonpos_of_nonneg_of_nonpos (hν.nonneg x)
    (Real.log_nonpos (hν.nonneg x) (hν.le_one x))

private lemma finiteShannonEntropy_le_log_card {X : Type*} [Fintype X] {ν : X → ℝ}
    (hν : ProbabilityTheory.IsProbDist ν) :
    finiteShannonEntropy ν ≤ Real.log (Fintype.card X) := by
  have : Nonempty X := hν.nonempty
  have hcard : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hterm : ∀ x : X, -(ν x * Real.log (ν x)) - ν x * Real.log (Fintype.card X) ≤
      (Fintype.card X : ℝ)⁻¹ - ν x := by
    intro x
    rcases eq_or_lt_of_le (hν.nonneg x) with hx0 | hxpos
    · rw [← hx0]
      simp [inv_nonneg.mpr hcard.le]
    · have hlog := Real.log_le_sub_one_of_pos (div_pos (inv_pos.mpr hcard) hxpos)
      rw [Real.log_div (inv_ne_zero hcard.ne') hxpos.ne', Real.log_inv] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hxpos.le
      have hrhs : ν x * ((Fintype.card X : ℝ)⁻¹ / ν x - 1) = (Fintype.card X : ℝ)⁻¹ - ν x := by
        field_simp [hxpos.ne']
      linarith
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hterm x
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hν.sum_eq_one, one_mul,
    Finset.sum_neg_distrib, ← finiteShannonEntropy_def, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_inv_cancel₀ hcard.ne', sub_self] at hsum
  linarith

namespace Papers.arxiv_2210_07808

namespace OptimalAdaBoostOrbit

variable {X : Type*}

/-- Shannon entropy identity for the AdaBoost weight vector at iteration $t + 1$
(`main.tex:174–185`):
$$H(\vec{w}_{t+1}) = \log n + \mathbb{E}_{\vec{w}_{t+1}}[\mathrm{mar}_t] +
  \sum_{k=0}^t \frac{1}{2}\log(1 - r_k^2).$$ -/
theorem finiteShannonEntropy_weight_succ (O : OptimalAdaBoostOrbit X) (t : ℕ) :
    finiteShannonEntropy (O.weight (t + 1)) =
      Real.log O.numExamples + O.expectedMargin t +
        ∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2) := by
  rw [finiteShannonEntropy_def, ← Finset.sum_neg_distrib]
  have hterm : ∑ i : Fin O.numExamples, -(O.weight (t + 1) i * Real.log (O.weight (t + 1) i)) =
      ∑ i : Fin O.numExamples, (O.weight (t + 1) i * Real.log O.numExamples +
        O.weight (t + 1) i * O.margin t i +
        O.weight (t + 1) i *
          ∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlog := O.neg_log_weight_succ_eq_half_log t i
    calc
      -(O.weight (t + 1) i * Real.log (O.weight (t + 1) i))
          = O.weight (t + 1) i * (-Real.log (O.weight (t + 1) i)) := by ring
      _ = O.weight (t + 1) i * (Real.log O.numExamples + O.margin t i +
            ∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2)) := by
          rw [hlog]
      _ = _ := by ring
  rw [hterm, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, O.sum_weight_eq_one (t + 1), one_mul, one_mul, ← expectedMargin_def]

/-- Lower bound in Proposition 1 (`\label{prop:kl_bounds}`, `main.tex:169`):
$$-\log n - \sum_{k=0}^t \frac{1}{2}\log(1 - r_k^2) \le
  \mathbb{E}_{\vec{w}_{t+1}}[\mathrm{mar}_t].$$ -/
theorem expectedMargin_lower_bound (O : OptimalAdaBoostOrbit X) (t : ℕ) :
    -Real.log O.numExamples -
        ∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2) ≤
      O.expectedMargin t := by
  have h0 : 0 ≤ finiteShannonEntropy (O.weight (t + 1)) :=
    finiteShannonEntropy_nonneg (O.isProbDist_weight (t + 1))
  rw [O.finiteShannonEntropy_weight_succ t] at h0
  linarith

/-- Upper bound in Proposition 1 (`\label{prop:kl_bounds}`, `main.tex:169`):
$$\mathbb{E}_{\vec{w}_{t+1}}[\mathrm{mar}_t] \le
  -\sum_{k=0}^t \frac{1}{2}\log(1 - r_k^2).$$ -/
theorem expectedMargin_upper_bound (O : OptimalAdaBoostOrbit X) (t : ℕ) :
    O.expectedMargin t ≤
      -∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2) := by
  have hle : finiteShannonEntropy (O.weight (t + 1)) ≤ Real.log O.numExamples := by
    simpa [Fintype.card_fin] using finiteShannonEntropy_le_log_card (O.isProbDist_weight (t + 1))
  rw [O.finiteShannonEntropy_weight_succ t] at hle
  linarith

/-- Two-sided information-theoretic bounds of Proposition 1 (`\label{prop:kl_bounds}`,
`main.tex:169`). -/
theorem expectedMargin_bounds (O : OptimalAdaBoostOrbit X) (t : ℕ) :
    -Real.log O.numExamples -
        ∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2) ≤
      O.expectedMargin t ∧
    O.expectedMargin t ≤
      -∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2) :=
  ⟨O.expectedMargin_lower_bound t, O.expectedMargin_upper_bound t⟩

/-- Normalized two-sided bounds on $\mathbb{E}_{\vec{w}_{t+1}}[\overline{\mathrm{mar}}_t]$
(`main.tex:286`):
$$-\frac{\log n}{A_t} - A_t^{-1} \sum_{k=0}^t \frac{1}{2}\log(1 - r_k^2) \le
  \mathbb{E}_{\vec{w}_{t+1}}[\overline{\mathrm{mar}}_t] \le
  -A_t^{-1} \sum_{k=0}^t \frac{1}{2}\log(1 - r_k^2).$$ -/
theorem expectedNormMargin_bounds (O : OptimalAdaBoostOrbit X) (t : ℕ) :
    -Real.log O.numExamples / O.normConst t -
        (O.normConst t)⁻¹ *
          ∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2) ≤
      O.expectedNormMargin t ∧
    O.expectedNormMargin t ≤
      -(O.normConst t)⁻¹ *
        ∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2) := by
  have hA : 0 < O.normConst t := O.normConst_pos t
  have hlow := O.expectedMargin_lower_bound t
  have hhigh := O.expectedMargin_upper_bound t
  rw [O.expectedNormMargin_eq_expectedMargin_div t]
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hA]
    calc
      (-Real.log O.numExamples / O.normConst t -
          (O.normConst t)⁻¹ *
            ∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2)) *
          O.normConst t
          = -Real.log O.numExamples -
              ∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2) := by
            field_simp [hA.ne']
      _ ≤ O.expectedMargin t := hlow
  · rw [div_le_iff₀ hA]
    calc
      O.expectedMargin t
          ≤ -∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2) := hhigh
      _ = (-(O.normConst t)⁻¹ *
            ∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2)) *
            O.normConst t := by
          field_simp [hA.ne']

/-- Minimum normalized margin $\theta_t = \min_{j \in [n]} \overline{\mathrm{mar}}_{t,j}$ at
iteration $t$ (`main.tex:198, 396`). -/
noncomputable def minNormMargin (O : OptimalAdaBoostOrbit X) (t : ℕ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (O.normMargin t)

/-- Unfolding lemma for `OptimalAdaBoostOrbit.minNormMargin`. -/
lemma minNormMargin_def (O : OptimalAdaBoostOrbit X) (t : ℕ) :
    O.minNormMargin t = Finset.univ.inf' Finset.univ_nonempty (O.normMargin t) := rfl

/-- Every normalized margin is at least `O.minNormMargin t`. -/
lemma minNormMargin_le (O : OptimalAdaBoostOrbit X) (t : ℕ) (i : Fin O.numExamples) :
    O.minNormMargin t ≤ O.normMargin t i :=
  Finset.inf'_le (O.normMargin t) (Finset.mem_univ i)

/-- At every iteration $t$, some training example attains `O.minNormMargin t`. -/
lemma exists_eq_minNormMargin (O : OptimalAdaBoostOrbit X) (t : ℕ) :
    ∃ i : Fin O.numExamples, O.normMargin t i = O.minNormMargin t := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (O.normMargin t)
  exact ⟨i, hi.symm⟩

/-- Characterization of attaining the minimum normalized margin at iteration $t$. -/
lemma normMargin_eq_minNormMargin_iff (O : OptimalAdaBoostOrbit X) (t : ℕ)
    (i : Fin O.numExamples) :
    O.normMargin t i = O.minNormMargin t ↔ ∀ j, O.normMargin t i ≤ O.normMargin t j := by
  refine ⟨fun h j ↦ h ▸ O.minNormMargin_le t j, fun h ↦ ?_⟩
  exact le_antisymm (Finset.le_inf' Finset.univ_nonempty (O.normMargin t) fun j _ ↦ h j)
    (O.minNormMargin_le t i)

/-- Support-vector predicate on training example index $i$: there exists $t_0 \in \mathbb{N}$ such
that $\overline{\mathrm{mar}}_{t,i} = \min_j \overline{\mathrm{mar}}_{t,j}$ for all $t \ge t_0$
(`main.tex:197–200`). -/
def IsSupportVector (O : OptimalAdaBoostOrbit X) (i : Fin O.numExamples) : Prop :=
  ∃ t₀ : ℕ, ∀ t ≥ t₀, O.normMargin t i = O.minNormMargin t

/-- Unfolding lemma for `OptimalAdaBoostOrbit.IsSupportVector`. -/
lemma isSupportVector_def (O : OptimalAdaBoostOrbit X) (i : Fin O.numExamples) :
    O.IsSupportVector i = ∃ t₀ : ℕ, ∀ t ≥ t₀, O.normMargin t i = O.minNormMargin t := rfl

/-- Characterization of `OptimalAdaBoostOrbit.IsSupportVector` via pairwise comparisons. -/
lemma isSupportVector_iff_forall_le (O : OptimalAdaBoostOrbit X) (i : Fin O.numExamples) :
    O.IsSupportVector i ↔ ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ j, O.normMargin t i ≤ O.normMargin t j := by
  simp_rw [isSupportVector_def, normMargin_eq_minNormMargin_iff]

/-- Finite set $I(V)$ of support-vector indices (`main.tex:205, 241`). -/
noncomputable def supportVectorIndices (O : OptimalAdaBoostOrbit X) :
    Finset (Fin O.numExamples) := by
  classical
  exact Finset.univ.filter (O.IsSupportVector)

/-- Unfolding lemma for `OptimalAdaBoostOrbit.supportVectorIndices`. -/
lemma mem_supportVectorIndices_iff (O : OptimalAdaBoostOrbit X) (i : Fin O.numExamples) :
    i ∈ O.supportVectorIndices ↔ O.IsSupportVector i := by
  classical
  simp [supportVectorIndices]

/-- Set $V \subseteq X$ of unlabeled support vectors (`main.tex:199`). -/
def supportVectors (O : OptimalAdaBoostOrbit X) : Set X :=
  {x | ∃ i, O.IsSupportVector i ∧ O.features i = x}

/-- Unfolding lemma for `OptimalAdaBoostOrbit.supportVectors`. -/
lemma mem_supportVectors_iff (O : OptimalAdaBoostOrbit X) (x : X) :
    x ∈ O.supportVectors ↔ ∃ i, O.IsSupportVector i ∧ O.features i = x := Iff.rfl

/-- Every support vector automatically has sample weight $w_{t+1,i} \ge 1 / n$ for all
sufficiently large $t$, since minimal normalized margin corresponds to maximal sample weight
(`main.tex:202, 241`). -/
lemma inv_numExamples_le_weight_of_isSupportVector (O : OptimalAdaBoostOrbit X)
    {i : Fin O.numExamples} (hi : O.IsSupportVector i) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀, (O.numExamples : ℝ)⁻¹ ≤ O.weight (t + 1) i := by
  rw [O.isSupportVector_iff_forall_le i] at hi
  rcases hi with ⟨t₀, ht₀⟩
  refine ⟨t₀, fun t ht ↦ ?_⟩
  have hn : (0 : ℝ) < O.numExamples := Nat.cast_pos.mpr O.numExamples_pos
  have hle : ∀ j, O.weight (t + 1) j ≤ O.weight (t + 1) i := fun j ↦
    (O.normMargin_le_normMargin_iff_weight_le t i j).mp (ht₀ t ht j)
  have hsum : (1 : ℝ) ≤ O.weight (t + 1) i * O.numExamples := by
    calc
      (1 : ℝ) = ∑ j : Fin O.numExamples, O.weight (t + 1) j := (O.sum_weight_eq_one (t + 1)).symm
      _ ≤ ∑ _ : Fin O.numExamples, O.weight (t + 1) i :=
        Finset.sum_le_sum fun j _ ↦ hle j
      _ = O.weight (t + 1) i * O.numExamples := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  rw [inv_le_iff_one_le_mul₀ hn]
  exact hsum

/-- Strict positive lower bound witness for support vectors (`ε < w_{t+1,i}` for all large $t$). -/
lemma exists_pos_lt_weight_of_isSupportVector (O : OptimalAdaBoostOrbit X)
    {i : Fin O.numExamples} (hi : O.IsSupportVector i) :
    ∃ ε > 0, ∃ t₀ : ℕ, ∀ t ≥ t₀, ε < O.weight (t + 1) i := by
  rcases O.inv_numExamples_le_weight_of_isSupportVector hi with ⟨t₀, ht₀⟩
  have hn : (0 : ℝ) < O.numExamples := Nat.cast_pos.mpr O.numExamples_pos
  refine ⟨(2 * (O.numExamples : ℝ))⁻¹, by positivity, t₀, fun t ht ↦ ?_⟩
  have h1 : (2 * (O.numExamples : ℝ))⁻¹ < (O.numExamples : ℝ)⁻¹ := by
    rw [inv_lt_inv₀ (by positivity) hn]
    linarith
  exact lt_of_lt_of_le h1 (ht₀ t ht)

/-- Repaired Proposition 2 (`\label{prop:up_low_bd}`, `main.tex:240–253`): whenever
$\epsilon \le w_{t+1,i}$ for $t \ge t_0$,
$-\log n \le \mathrm{mar}_{t,i} + \sum_{k=0}^t \frac{1}{2}\log(1 - r_k^2) \le -\log(n\epsilon)$. -/
theorem margin_add_halfLog_bounds (O : OptimalAdaBoostOrbit X) (i : Fin O.numExamples)
    {ε : ℝ} (hε : 0 < ε) {t₀ : ℕ} (hw : ∀ t ≥ t₀, ε ≤ O.weight (t + 1) i)
    (t : ℕ) (ht : t₀ ≤ t) :
    -Real.log O.numExamples ≤
        O.margin t i + ∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2) ∧
      O.margin t i + ∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2) ≤
        -Real.log (O.numExamples * ε) := by
  have hn : (0 : ℝ) < O.numExamples := Nat.cast_pos.mpr O.numExamples_pos
  have hwpos : 0 < O.weight (t + 1) i := O.weight_pos (t + 1) i
  have hwle1 : O.weight (t + 1) i ≤ 1 := O.weight_le_one (t + 1) i
  have hid := O.neg_log_weight_succ_eq_half_log t i
  have hlog_le0 : Real.log (O.weight (t + 1) i) ≤ 0 := Real.log_nonpos hwpos.le hwle1
  have hlog_ge : Real.log ε ≤ Real.log (O.weight (t + 1) i) :=
    Real.log_le_log hε (hw t ht)
  have hlog_prod : Real.log (O.numExamples * ε) = Real.log O.numExamples + Real.log ε :=
    Real.log_mul hn.ne' hε.ne'
  refine ⟨?_, ?_⟩ <;> linarith

/-- Strict upper-bound variant of Repaired Proposition 2 when $\epsilon < w_{t+1,i}$
(`main.tex:251`). -/
theorem margin_add_halfLog_lt_of_lt (O : OptimalAdaBoostOrbit X) (i : Fin O.numExamples)
    {ε : ℝ} (hε : 0 < ε) {t₀ : ℕ} (hw : ∀ t ≥ t₀, ε < O.weight (t + 1) i)
    (t : ℕ) (ht : t₀ ≤ t) :
    -Real.log O.numExamples ≤
        O.margin t i + ∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2) ∧
      O.margin t i + ∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2) <
        -Real.log (O.numExamples * ε) := by
  have hn : (0 : ℝ) < O.numExamples := Nat.cast_pos.mpr O.numExamples_pos
  have hwpos : 0 < O.weight (t + 1) i := O.weight_pos (t + 1) i
  have hwle1 : O.weight (t + 1) i ≤ 1 := O.weight_le_one (t + 1) i
  have hid := O.neg_log_weight_succ_eq_half_log t i
  have hlog_le0 : Real.log (O.weight (t + 1) i) ≤ 0 := Real.log_nonpos hwpos.le hwle1
  have hlog_lt : Real.log ε < Real.log (O.weight (t + 1) i) :=
    Real.log_lt_log hε (hw t ht)
  have hlog_prod : Real.log (O.numExamples * ε) = Real.log O.numExamples + Real.log ε :=
    Real.log_mul hn.ne' hε.ne'
  refine ⟨?_, ?_⟩ <;> linarith

/-- Support-vector specialization of Repaired Proposition 2: for $i \in I(V)$ (`IsSupportVector`),
$$-\log n \le \mathrm{mar}_{t,i} + \sum_{k=0}^t \frac{1}{2}\log(1 - r_k^2) \le 0$$
for all sufficiently large $t$. -/
theorem margin_add_halfLog_bounds_of_isSupportVector (O : OptimalAdaBoostOrbit X)
    {i : Fin O.numExamples} (hi : O.IsSupportVector i) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀,
      -Real.log O.numExamples ≤
          O.margin t i + ∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2) ∧
        O.margin t i + ∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2) ≤
          0 := by
  rcases O.inv_numExamples_le_weight_of_isSupportVector hi with ⟨t₀, ht₀⟩
  have hn : (0 : ℝ) < O.numExamples := Nat.cast_pos.mpr O.numExamples_pos
  refine ⟨t₀, fun t ht ↦ ?_⟩
  have hb := O.margin_add_halfLog_bounds i (inv_pos.mpr hn) ht₀ t ht
  have hprod : (O.numExamples : ℝ) * (O.numExamples : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hn.ne'
  rw [hprod, Real.log_one, neg_zero] at hb
  exact hb

/-- Finite-time normalized margin bounds (`main.tex:263`):
$$-\frac{\log n}{A_t} \le
  \overline{\mathrm{mar}}_{t,i} - \left(-A_t^{-1}\sum_{k=0}^t \frac{1}{2}\log(1 - r_k^2)\right) \le
  -\frac{\log(n\epsilon)}{A_t}.$$ -/
theorem normMargin_sub_neg_inv_normConst_sum_halfLog_bounds (O : OptimalAdaBoostOrbit X)
    (i : Fin O.numExamples) {ε : ℝ} (hε : 0 < ε) {t₀ : ℕ}
    (hw : ∀ t ≥ t₀, ε ≤ O.weight (t + 1) i) (t : ℕ) (ht : t₀ ≤ t) :
    -Real.log O.numExamples / O.normConst t ≤
        O.normMargin t i - (-(O.normConst t)⁻¹ *
          ∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2)) ∧
      O.normMargin t i - (-(O.normConst t)⁻¹ *
          ∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2)) ≤
        -Real.log (O.numExamples * ε) / O.normConst t := by
  have hA : 0 < O.normConst t := O.normConst_pos t
  obtain ⟨hlow, hhigh⟩ := O.margin_add_halfLog_bounds i hε hw t ht
  have heq : O.normMargin t i - (-(O.normConst t)⁻¹ *
        ∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2)) =
      (O.margin t i + ∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2)) /
        O.normConst t := by
    rw [normMargin_def]
    field_simp [hA.ne']
    ring
  rw [heq]
  exact ⟨div_le_div_of_nonneg_right hlow hA.le, div_le_div_of_nonneg_right hhigh hA.le⟩

/-- Repaired Lemma 1 (`main.tex:254–265`, difference convergence): for any support vector $i$,
when $A_t \to \infty$,
$$\lim_{t \to \infty} \left(\overline{\mathrm{mar}}_{t,i} -
  \left(-A_t^{-1}\sum_{k=0}^t \frac{1}{2}\log(1 - r_k^2)\right)\right) = 0.$$ -/
theorem tendsto_normMargin_sub_neg_inv_normConst_sum_halfLog (O : OptimalAdaBoostOrbit X)
    {i : Fin O.numExamples} (hi : O.IsSupportVector i)
    (hA : Tendsto O.normConst atTop atTop) :
    Tendsto (fun t ↦ O.normMargin t i - (-(O.normConst t)⁻¹ *
      ∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2))) atTop (𝓝 0) := by
  rcases O.inv_numExamples_le_weight_of_isSupportVector hi with ⟨t₀, ht₀⟩
  have hn : (0 : ℝ) < O.numExamples := Nat.cast_pos.mpr O.numExamples_pos
  have hlower : Tendsto (fun t ↦ -Real.log O.numExamples / O.normConst t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hA
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop t₀] with t ht
    exact (O.normMargin_sub_neg_inv_normConst_sum_halfLog_bounds i (inv_pos.mpr hn) ht₀ t ht).1
  · filter_upwards [eventually_ge_atTop t₀] with t ht
    have h2 :=
      (O.normMargin_sub_neg_inv_normConst_sum_halfLog_bounds i (inv_pos.mpr hn) ht₀ t ht).2
    have hprod : (O.numExamples : ℝ) * (O.numExamples : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hn.ne'
    simpa [hprod] using h2

/-- Repaired Lemma 1 (`main.tex:254–265`, limit equivalence): for any support vector $i$, when
$A_t \to \infty$, $\overline{\mathrm{mar}}_{t,i} \to L$ if and only if
$-A_t^{-1}\sum_{k=0}^t \frac{1}{2}\log(1 - r_k^2) \to L$. -/
theorem tendsto_normMargin_iff_tendsto_neg_inv_normConst_sum_halfLog
    (O : OptimalAdaBoostOrbit X) {i : Fin O.numExamples} (hi : O.IsSupportVector i)
    (hA : Tendsto O.normConst atTop atTop) (L : ℝ) :
    Tendsto (fun t ↦ O.normMargin t i) atTop (𝓝 L) ↔
      Tendsto (fun t ↦ -(O.normConst t)⁻¹ *
        ∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2))
        atTop (𝓝 L) := by
  have hdiff := O.tendsto_normMargin_sub_neg_inv_normConst_sum_halfLog hi hA
  constructor
  · intro hmar
    have hsub := hmar.sub hdiff
    simp only [sub_sub_cancel, sub_zero] at hsub
    exact hsub
  · intro hkl
    have hadd := hdiff.add hkl
    simp only [sub_add_cancel, zero_add] at hadd
    exact hadd

/-- Repaired Proposition 3 (`\label{prop:expect_kl}`, `main.tex:275–288`, difference convergence):
when $A_t \to \infty$,
$$\lim_{t \to \infty} \left(\mathbb{E}_{\vec{w}_{t+1}}[\overline{\mathrm{mar}}_t] -
  \left(-A_t^{-1}\sum_{k=0}^t \frac{1}{2}\log(1 - r_k^2)\right)\right) = 0.$$ -/
theorem tendsto_expectedNormMargin_sub_neg_inv_normConst_sum_halfLog
    (O : OptimalAdaBoostOrbit X) (hA : Tendsto O.normConst atTop atTop) :
    Tendsto (fun t ↦ O.expectedNormMargin t - (-(O.normConst t)⁻¹ *
      ∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2))) atTop (𝓝 0) := by
  have hlower : Tendsto (fun t ↦ -Real.log O.numExamples / O.normConst t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hA
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards with t
    linarith [(O.expectedNormMargin_bounds t).1]
  · filter_upwards with t
    linarith [(O.expectedNormMargin_bounds t).2]

/-- Repaired Proposition 3 (`\label{prop:expect_kl}`, `main.tex:275–288`, limit equivalence):
when $A_t \to \infty$, $\mathbb{E}_{\vec{w}_{t+1}}[\overline{\mathrm{mar}}_t] \to L$ if and only
if $-A_t^{-1}\sum_{k=0}^t \frac{1}{2}\log(1 - r_k^2) \to L$. -/
theorem tendsto_expectedNormMargin_iff_tendsto_neg_inv_normConst_sum_halfLog
    (O : OptimalAdaBoostOrbit X) (hA : Tendsto O.normConst atTop atTop) (L : ℝ) :
    Tendsto O.expectedNormMargin atTop (𝓝 L) ↔
      Tendsto (fun t ↦ -(O.normConst t)⁻¹ *
        ∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2))
        atTop (𝓝 L) := by
  have hdiff := O.tendsto_expectedNormMargin_sub_neg_inv_normConst_sum_halfLog hA
  constructor
  · intro hexp
    have hsub := hexp.sub hdiff
    simp only [sub_sub_cancel, sub_zero] at hsub
    exact hsub
  · intro hkl
    have hadd := hdiff.add hkl
    simp only [sub_add_cancel, zero_add] at hadd
    exact hadd

/-- Alternative quotient expression (`main.tex:269`):
$$-A_t^{-1}\sum_{k=0}^t \frac{1}{2}\log(1 - r_k^2) =
  \frac{-\sum_{k=0}^t \log(1 - r_k^2)}{\sum_{k=0}^t \log\bigl(\frac{1 + r_k}{1 - r_k}\bigr)}.$$ -/
lemma neg_inv_normConst_sum_halfLog_eq_neg_sum_log_div (O : OptimalAdaBoostOrbit X) (t : ℕ) :
    -(O.normConst t)⁻¹ * ∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2) =
      (-∑ k ∈ Finset.range (t + 1), Real.log (1 - O.edge k ^ 2)) /
        ∑ k ∈ Finset.range (t + 1), Real.log ((1 + O.edge k) / (1 - O.edge k)) := by
  have hA : O.normConst t ≠ 0 := (O.normConst_pos t).ne'
  have hA2 : ∑ k ∈ Finset.range (t + 1), Real.log ((1 + O.edge k) / (1 - O.edge k)) =
      2 * O.normConst t := by
    rw [O.normConst_def t, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [O.learningCoeff_def k]
    ring
  have hnum : ∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2) =
      (1 / 2 : ℝ) * ∑ k ∈ Finset.range (t + 1), Real.log (1 - O.edge k ^ 2) :=
    (Finset.mul_sum _ _ _).symm
  rw [hA2, hnum]
  field_simp [hA]

/-- Finite-time rate bound for Lemma 1 (`main.tex:257`): for any support vector
$i \in I(V)$, $\overline{\mathrm{mar}}_{t,i} - (-A_t^{-1}\sum_{k=0}^t \frac{1}{2}\log(1 - r_k^2))$
lies in $[-\log n / A_t, 0]$ for all sufficiently large $t$, depending only on $n$ and
$(r_k)_{k=0}^\infty$. -/
theorem normMargin_sub_neg_inv_normConst_sum_halfLog_bounds_of_isSupportVector
    (O : OptimalAdaBoostOrbit X) {i : Fin O.numExamples} (hi : O.IsSupportVector i) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀,
      -Real.log O.numExamples / O.normConst t ≤
          O.normMargin t i - (-(O.normConst t)⁻¹ *
            ∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2)) ∧
        O.normMargin t i - (-(O.normConst t)⁻¹ *
            ∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2)) ≤ 0 := by
  rcases O.inv_numExamples_le_weight_of_isSupportVector hi with ⟨t₀, ht₀⟩
  have hn : (0 : ℝ) < O.numExamples := Nat.cast_pos.mpr O.numExamples_pos
  refine ⟨t₀, fun t ht ↦ ?_⟩
  have hb := O.normMargin_sub_neg_inv_normConst_sum_halfLog_bounds i (inv_pos.mpr hn) ht₀ t ht
  have hprod : (O.numExamples : ℝ) * (O.numExamples : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hn.ne'
  rw [hprod, Real.log_one, neg_zero, zero_div] at hb
  exact hb

/-- Asymptotic equality between the expected normalized margin and any support vector's
normalized margin when $A_t \to \infty$ (`main.tex:331`). -/
theorem tendsto_expectedNormMargin_sub_normMargin_of_isSupportVector
    (O : OptimalAdaBoostOrbit X) {i : Fin O.numExamples} (hi : O.IsSupportVector i)
    (hA : Tendsto O.normConst atTop atTop) :
    Tendsto (fun t ↦ O.expectedNormMargin t - O.normMargin t i) atTop (𝓝 0) := by
  have h1 := O.tendsto_expectedNormMargin_sub_neg_inv_normConst_sum_halfLog hA
  have h2 := O.tendsto_normMargin_sub_neg_inv_normConst_sum_halfLog hi hA
  have heq : (fun t ↦ O.expectedNormMargin t - O.normMargin t i) = fun t ↦
      (O.expectedNormMargin t - (-(O.normConst t)⁻¹ *
        ∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2))) -
      (O.normMargin t i - (-(O.normConst t)⁻¹ *
        ∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2))) := by
    ext t
    ring
  rw [heq]
  simpa using h1.sub h2

/-- Limit equivalence between the expected normalized margin and any support vector's normalized
margin when $A_t \to \infty$ (`main.tex:331`). -/
theorem tendsto_expectedNormMargin_iff_tendsto_normMargin_of_isSupportVector
    (O : OptimalAdaBoostOrbit X) {i : Fin O.numExamples} (hi : O.IsSupportVector i)
    (hA : Tendsto O.normConst atTop atTop) (L : ℝ) :
    Tendsto O.expectedNormMargin atTop (𝓝 L) ↔
      Tendsto (fun t ↦ O.normMargin t i) atTop (𝓝 L) := by
  exact (O.tendsto_expectedNormMargin_iff_tendsto_neg_inv_normConst_sum_halfLog hA L).trans
    (O.tendsto_normMargin_iff_tendsto_neg_inv_normConst_sum_halfLog hi hA L).symm

end OptimalAdaBoostOrbit

end Papers.arxiv_2210_07808
