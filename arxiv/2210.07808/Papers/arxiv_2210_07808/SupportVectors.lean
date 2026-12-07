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

import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Support Vectors, Exponential Weight Decay, and Support-Vector Cardinality

Asymptotic support vectors
$V_\infty = \{x_i \mid \liminf_{t \to \infty}
(\overline{\mathrm{mar}}_{t,i} - \min_j \overline{\mathrm{mar}}_{t,j}) = 0\}$,
unconditional nonemptiness of $V_\infty$, exponential weight decay $w_{t+1,j} \to 0$ outside
$V_\infty$ as $A_t \to \infty$, support-vector dominance in expected normalized margins, and the
strict lower bound $|V_\infty| > 1$.

## Main declarations

- `Papers.«arxiv-2210.07808».OptimalAdaBoostOrbit.marginGap`:
  nonnegative gap $\overline{\mathrm{mar}}_{t,i} - \min_j \overline{\mathrm{mar}}_{t,j}$.
- `Papers.«arxiv-2210.07808».OptimalAdaBoostOrbit.IsAsymptoticSupportVector`,
  `Papers.«arxiv-2210.07808».OptimalAdaBoostOrbit.asymptoticSupportVectorIndices`,
  `Papers.«arxiv-2210.07808».OptimalAdaBoostOrbit.asymptoticSupportVectors`:
  asymptotic support-vector predicate and sets $I(V_\infty)$ and $V_\infty$.
- `Papers.«arxiv-2210.07808».OptimalAdaBoostOrbit.exists_isAsymptoticSupportVector`,
  `Papers.«arxiv-2210.07808».OptimalAdaBoostOrbit.asymptoticSupportVectors_nonempty`:
  repaired Proposition 14 establishing unconditionally that $V_\infty \ne \emptyset$.
- `OptimalAdaBoostOrbit.weight_succ_le_exp_of_not_isAsymptoticSupportVector`,
  `OptimalAdaBoostOrbit.tendsto_weight_succ_zero_of_not_isAsymptoticSupportVector`:
  exponential decay $w_{t+1,j} \le \exp(-c A_t)$ and $w_{t+1,j} \to 0$ for $j \notin I(V_\infty)$.
- `Papers.«arxiv-2210.07808».OptimalAdaBoostOrbit.expectedNormMargin_sub_minNormMargin_le`,
  `OptimalAdaBoostOrbit.tendsto_expectedNormMargin_sub_sum_asymptoticSupportVectors`,
  `Papers.«arxiv-2210.07808».OptimalAdaBoostOrbit.one_lt_card_asymptoticSupportVectorIndices`,
  `Papers.«arxiv-2210.07808».OptimalAdaBoostOrbit.one_lt_ncard_asymptoticSupportVectors`:
  repaired Theorem 15 showing that only asymptotic support vectors contribute to
  $\mathbb{E}_{\vec{w}_{t+1}}[\overline{\mathrm{mar}}_t]$ and that $|I(V_\infty)| > 1$ (and
  $|V_\infty| > 1$ when training features are distinct) whenever $A_t \to \infty$.

## Source correspondence

In `main.tex` (`arXiv:2210.07808v4`):
- Proposition 14 (`main.tex:386–390`): `exists_isAsymptoticSupportVector`,
  `asymptoticSupportVectorIndices_nonempty`, `asymptoticSupportVectors_nonempty`.
- Theorem 15 (`main.tex:391–410`):
  `weight_succ_le_exp_of_not_isAsymptoticSupportVector`,
  `tendsto_weight_succ_zero_of_not_isAsymptoticSupportVector`,
  `tendsto_sum_weight_asymptoticSupportVectors`,
  `tendsto_expectedNormMargin_sub_sum_asymptoticSupportVectors`,
  `expectedNormMargin_sub_minNormMargin_le`,
  `one_lt_card_asymptoticSupportVectorIndices`,
  `one_lt_ncard_asymptoticSupportVectors`.
-/

@[expose] public section

open scoped BigOperators Topology
open Filter Finset

namespace Papers.arxiv_2210_07808

namespace OptimalAdaBoostOrbit

variable {X : Type*}

/-- Nonnegative normalized margin gap
$\overline{\mathrm{mar}}_{t,i} - \min_j \overline{\mathrm{mar}}_{t,j}$ at iteration $t$. -/
noncomputable def marginGap (O : OptimalAdaBoostOrbit X) (t : ℕ) (i : Fin O.numExamples) : ℝ :=
  O.normMargin t i - O.minNormMargin t

/-- Unfolding lemma for `OptimalAdaBoostOrbit.marginGap`. -/
lemma marginGap_def (O : OptimalAdaBoostOrbit X) (t : ℕ) (i : Fin O.numExamples) :
    O.marginGap t i = O.normMargin t i - O.minNormMargin t := rfl

/-- Nonnegativity of `OptimalAdaBoostOrbit.marginGap`. -/
lemma marginGap_nonneg (O : OptimalAdaBoostOrbit X) (t : ℕ) (i : Fin O.numExamples) :
    0 ≤ O.marginGap t i :=
  sub_nonneg.mpr (O.minNormMargin_le t i)

/-- Uniform upper bound `O.marginGap t i ≤ 2`. -/
lemma marginGap_le_two (O : OptimalAdaBoostOrbit X) (t : ℕ) (i : Fin O.numExamples) :
    O.marginGap t i ≤ 2 := by
  obtain ⟨j, hj⟩ := O.exists_eq_minNormMargin t
  have hi := abs_le.mp (O.abs_normMargin_le_one t i)
  have hj' := abs_le.mp (O.abs_normMargin_le_one t j)
  rw [marginGap_def, ← hj]
  linarith

/-- At every iteration $t$, some training example has zero margin gap. -/
lemma exists_marginGap_eq_zero (O : OptimalAdaBoostOrbit X) (t : ℕ) :
    ∃ i : Fin O.numExamples, O.marginGap t i = 0 := by
  obtain ⟨i, hi⟩ := O.exists_eq_minNormMargin t
  exact ⟨i, sub_eq_zero.mpr hi⟩

/-- Decomposition of $\mathbb{E}_{\vec{w}_{t+1}}[\overline{\mathrm{mar}}_t] - \theta_t$ into
nonnegative weight-gap products (`main.tex:406`). -/
lemma expectedNormMargin_sub_minNormMargin (O : OptimalAdaBoostOrbit X) (t : ℕ) :
    O.expectedNormMargin t - O.minNormMargin t =
      ∑ j : Fin O.numExamples, O.weight (t + 1) j * O.marginGap t j := by
  have hsum : O.minNormMargin t =
      ∑ j : Fin O.numExamples, O.weight (t + 1) j * O.minNormMargin t := by
    rw [← Finset.sum_mul, O.sum_weight_eq_one (t + 1), one_mul]
  rw [expectedNormMargin_def, hsum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [marginGap_def]
  ring

/-- Nonnegativity $\theta_t \le \mathbb{E}_{\vec{w}_{t+1}}[\overline{\mathrm{mar}}_t]$. -/
lemma minNormMargin_le_expectedNormMargin (O : OptimalAdaBoostOrbit X) (t : ℕ) :
    O.minNormMargin t ≤ O.expectedNormMargin t := by
  have h0 : 0 ≤ ∑ j : Fin O.numExamples, O.weight (t + 1) j * O.marginGap t j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (O.weight_nonneg (t + 1) j) (O.marginGap_nonneg t j)
  linarith [O.expectedNormMargin_sub_minNormMargin t]

/-- Finite-time upper bound $\mathbb{E}_{\vec{w}_{t+1}}[\overline{\mathrm{mar}}_t] - \theta_t \le
\frac{\log n}{A_t}$ valid at every iteration $t \in \mathbb{N}$. -/
theorem expectedNormMargin_sub_minNormMargin_le (O : OptimalAdaBoostOrbit X) (t : ℕ) :
    O.expectedNormMargin t - O.minNormMargin t ≤ Real.log O.numExamples / O.normConst t := by
  have hA : 0 < O.normConst t := O.normConst_pos t
  obtain ⟨i, hi⟩ := O.exists_eq_minNormMargin t
  have hlog_le : Real.log (O.weight (t + 1) i) ≤ 0 :=
    Real.log_nonpos (O.weight_pos (t + 1) i).le (O.weight_le_one (t + 1) i)
  have hid := O.neg_log_weight_succ_eq_half_log t i
  have hmar_ge : -Real.log O.numExamples -
      ∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2) ≤ O.margin t i := by
    linarith
  set kl := -(O.normConst t)⁻¹ *
    ∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2)
  have hmin_ge : -Real.log O.numExamples / O.normConst t + kl ≤ O.minNormMargin t := by
    rw [← hi, normMargin_def, le_div_iff₀ hA]
    have hEq : (-Real.log O.numExamples / O.normConst t + kl) * O.normConst t =
        -Real.log O.numExamples -
          ∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2) := by
      dsimp [kl]
      field_simp [hA.ne']
      ring
    linarith
  have hexp_le : O.expectedNormMargin t ≤ kl := (O.expectedNormMargin_bounds t).2
  have hdiv_eq : -Real.log O.numExamples / O.normConst t =
      -(Real.log O.numExamples / O.normConst t) := neg_div _ _
  linarith

/-- Asymptotic support-vector predicate on training example index $i$:
$\liminf_{t \to \infty} (\overline{\mathrm{mar}}_{t,i} -
\min_j \overline{\mathrm{mar}}_{t,j}) = 0$. -/
def IsAsymptoticSupportVector (O : OptimalAdaBoostOrbit X) (i : Fin O.numExamples) : Prop :=
  Filter.liminf (fun t ↦ O.marginGap t i) atTop = 0

/-- Unfolding lemma for `OptimalAdaBoostOrbit.IsAsymptoticSupportVector`. -/
lemma isAsymptoticSupportVector_def (O : OptimalAdaBoostOrbit X) (i : Fin O.numExamples) :
    O.IsAsymptoticSupportVector i =
      (Filter.liminf (fun t ↦ O.marginGap t i) atTop = 0) := rfl

/-- Frequent near-minimality characterization of `OptimalAdaBoostOrbit.IsAsymptoticSupportVector`:
$i \in I(V_\infty) \iff \forall \varepsilon > 0,\ \exists^\infty t,\ \overline{\mathrm{mar}}_{t,i} -
\min_j \overline{\mathrm{mar}}_{t,j} < \varepsilon$. -/
theorem isAsymptoticSupportVector_iff_frequently_lt (O : OptimalAdaBoostOrbit X)
    (i : Fin O.numExamples) :
    O.IsAsymptoticSupportVector i ↔ ∀ ε > 0, ∃ᶠ t in atTop, O.marginGap t i < ε := by
  have hu_le : atTop.IsBoundedUnder (· ≤ ·) (fun t ↦ O.marginGap t i) :=
    ⟨2, eventually_atTop.mpr ⟨0, fun t _ ↦ O.marginGap_le_two t i⟩⟩
  have hu_ge : atTop.IsBoundedUnder (· ≥ ·) (fun t ↦ O.marginGap t i) :=
    ⟨0, eventually_atTop.mpr ⟨0, fun t _ ↦ O.marginGap_nonneg t i⟩⟩
  have hcob_ge : atTop.IsCoboundedUnder (· ≥ ·) (fun t ↦ O.marginGap t i) :=
    hu_le.isCoboundedUnder_ge
  rw [isAsymptoticSupportVector_def]
  constructor
  · intro hlim ε hε
    exact frequently_lt_of_liminf_lt hcob_ge (hlim ▸ hε)
  · intro hfreq
    have hge0 : 0 ≤ Filter.liminf (fun t ↦ O.marginGap t i) atTop :=
      le_liminf_of_le hu_le.isCoboundedUnder_ge
        (eventually_atTop.mpr ⟨0, fun t _ ↦ O.marginGap_nonneg t i⟩)
    refine le_antisymm ?_ hge0
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    exact liminf_le_of_frequently_le ((hfreq ε hε).mono fun _ h ↦ h.le) hu_ge

/-- Any index attaining zero margin gap infinitely often is an asymptotic support vector. -/
lemma isAsymptoticSupportVector_of_frequently_eq_zero (O : OptimalAdaBoostOrbit X)
    {i : Fin O.numExamples} (hfreq : ∃ᶠ t in atTop, O.marginGap t i = 0) :
    O.IsAsymptoticSupportVector i := by
  rw [O.isAsymptoticSupportVector_iff_frequently_lt i]
  intro ε hε
  exact hfreq.mono fun _ h ↦ h ▸ hε

/-- Every strict support vector (`IsSupportVector`) is an asymptotic support vector. -/
lemma isAsymptoticSupportVector_of_isSupportVector (O : OptimalAdaBoostOrbit X)
    {i : Fin O.numExamples} (hi : O.IsSupportVector i) : O.IsAsymptoticSupportVector i := by
  rcases hi with ⟨t₀, ht₀⟩
  refine O.isAsymptoticSupportVector_of_frequently_eq_zero ?_
  rw [Filter.frequently_atTop]
  intro N
  refine ⟨max N t₀, le_max_left N t₀, ?_⟩
  rw [marginGap_def, ht₀ (max N t₀) (le_max_right N t₀), sub_self]

/-- Finite set $I(V_\infty)$ of asymptotic support-vector indices. -/
noncomputable def asymptoticSupportVectorIndices (O : OptimalAdaBoostOrbit X) :
    Finset (Fin O.numExamples) := by
  classical
  exact Finset.univ.filter (O.IsAsymptoticSupportVector)

/-- Unfolding lemma for `OptimalAdaBoostOrbit.asymptoticSupportVectorIndices`. -/
lemma mem_asymptoticSupportVectorIndices_iff (O : OptimalAdaBoostOrbit X)
    (i : Fin O.numExamples) :
    i ∈ O.asymptoticSupportVectorIndices ↔ O.IsAsymptoticSupportVector i := by
  classical
  simp [asymptoticSupportVectorIndices]

/-- Inclusion $I(V) \subseteq I(V_\infty)$. -/
lemma supportVectorIndices_subset_asymptoticSupportVectorIndices
    (O : OptimalAdaBoostOrbit X) :
    O.supportVectorIndices ⊆ O.asymptoticSupportVectorIndices := by
  intro i hi
  rw [O.mem_supportVectorIndices_iff i] at hi
  rw [O.mem_asymptoticSupportVectorIndices_iff i]
  exact O.isAsymptoticSupportVector_of_isSupportVector hi

/-- Set $V_\infty \subseteq X$ of unlabeled asymptotic support vectors. -/
def asymptoticSupportVectors (O : OptimalAdaBoostOrbit X) : Set X :=
  {x | ∃ i, O.IsAsymptoticSupportVector i ∧ O.features i = x}

/-- Unfolding lemma for `OptimalAdaBoostOrbit.asymptoticSupportVectors`. -/
lemma mem_asymptoticSupportVectors_iff (O : OptimalAdaBoostOrbit X) (x : X) :
    x ∈ O.asymptoticSupportVectors ↔ ∃ i, O.IsAsymptoticSupportVector i ∧ O.features i = x :=
  Iff.rfl

/-- Inclusion $V \subseteq V_\infty$. -/
lemma supportVectors_subset_asymptoticSupportVectors (O : OptimalAdaBoostOrbit X) :
    O.supportVectors ⊆ O.asymptoticSupportVectors := by
  rintro x ⟨i, hi, rfl⟩
  exact ⟨i, O.isAsymptoticSupportVector_of_isSupportVector hi, rfl⟩

/-- Repaired Proposition 6 (`main.tex:386–390`): for every Optimal AdaBoost orbit, there exists at
least one asymptotic support vector. -/
theorem exists_isAsymptoticSupportVector (O : OptimalAdaBoostOrbit X) :
    ∃ i : Fin O.numExamples, O.IsAsymptoticSupportVector i := by
  by_contra! hno
  have hev : ∀ i : Fin O.numExamples, ∀ᶠ t in atTop, O.marginGap t i ≠ 0 := by
    intro i
    by_contra! hfreq
    exact hno i (O.isAsymptoticSupportVector_of_frequently_eq_zero hfreq)
  have hall : ∀ᶠ t in atTop, ∀ i ∈ (Finset.univ : Finset (Fin O.numExamples)),
      O.marginGap t i ≠ 0 :=
    Finset.univ.eventually_all.mpr fun i _ ↦ hev i
  rcases eventually_atTop.mp hall with ⟨T, hT⟩
  obtain ⟨i, hi⟩ := O.exists_marginGap_eq_zero T
  exact hT T le_rfl i (Finset.mem_univ i) hi

/-- Repaired Proposition 6 (`main.tex:386–390`, index-set form): $I(V_\infty)$ is nonempty. -/
theorem asymptoticSupportVectorIndices_nonempty (O : OptimalAdaBoostOrbit X) :
    O.asymptoticSupportVectorIndices.Nonempty := by
  obtain ⟨i, hi⟩ := O.exists_isAsymptoticSupportVector
  exact ⟨i, (O.mem_asymptoticSupportVectorIndices_iff i).mpr hi⟩

/-- Repaired Proposition 6 (`main.tex:386–390`, set form): $V_\infty \ne \emptyset$. -/
theorem asymptoticSupportVectors_nonempty (O : OptimalAdaBoostOrbit X) :
    O.asymptoticSupportVectors.Nonempty := by
  obtain ⟨i, hi⟩ := O.exists_isAsymptoticSupportVector
  exact ⟨O.features i, ⟨i, hi, rfl⟩⟩

/-- Exponential decay of non-asymptotic-support-vector weights (`main.tex:202, 409`): if
$j \notin I(V_\infty)$, there exist $c > 0$ and $t_0 \in \mathbb{N}$ such that
$w_{t+1,j} \le \exp(-c A_t)$ for all $t \ge t_0$. -/
theorem weight_succ_le_exp_of_not_isAsymptoticSupportVector (O : OptimalAdaBoostOrbit X)
    {j : Fin O.numExamples} (hj : ¬ O.IsAsymptoticSupportVector j) :
    ∃ c > 0, ∃ t₀ : ℕ, ∀ t ≥ t₀, O.weight (t + 1) j ≤ Real.exp (-c * O.normConst t) := by
  have hu_le : atTop.IsBoundedUnder (· ≤ ·) (fun t ↦ O.marginGap t j) :=
    ⟨2, eventually_atTop.mpr ⟨0, fun t _ ↦ O.marginGap_le_two t j⟩⟩
  have hu_ge : atTop.IsBoundedUnder (· ≥ ·) (fun t ↦ O.marginGap t j) :=
    ⟨0, eventually_atTop.mpr ⟨0, fun t _ ↦ O.marginGap_nonneg t j⟩⟩
  have hge0 : 0 ≤ Filter.liminf (fun t ↦ O.marginGap t j) atTop :=
    le_liminf_of_le hu_le.isCoboundedUnder_ge
      (eventually_atTop.mpr ⟨0, fun t _ ↦ O.marginGap_nonneg t j⟩)
  have hpos : 0 < Filter.liminf (fun t ↦ O.marginGap t j) atTop :=
    lt_of_le_of_ne hge0 (Ne.symm hj)
  set c := Filter.liminf (fun t ↦ O.marginGap t j) atTop / 2
  have hc : 0 < c := by positivity
  have hev : ∀ᶠ t in atTop, c < O.marginGap t j :=
    eventually_lt_of_lt_liminf (half_lt_self hpos) hu_ge
  rcases eventually_atTop.mp hev with ⟨t₀, ht₀⟩
  refine ⟨c, hc, t₀, fun t ht ↦ ?_⟩
  obtain ⟨i, hi⟩ := O.exists_eq_minNormMargin t
  have hAt : 0 < O.normConst t := O.normConst_pos t
  have hgap : c < O.normMargin t j - O.normMargin t i := by
    have h1 := ht₀ t ht
    rw [marginGap_def, ← hi] at h1
    exact h1
  have hmar : O.margin t i - O.margin t j ≤ -c * O.normConst t := by
    have hdiff : O.margin t i - O.margin t j =
        -(O.normMargin t j - O.normMargin t i) * O.normConst t := by
      rw [normMargin_def, normMargin_def]
      field_simp [hAt.ne']
      ring
    rw [hdiff]
    nlinarith
  have hdiv := O.weight_succ_div_weight_succ t i j
  have hw_j : O.weight (t + 1) j =
      O.weight (t + 1) i * Real.exp (O.margin t i - O.margin t j) := by
    rw [← hdiv, mul_div_cancel₀ _ (O.weight_pos (t + 1) i).ne']
  calc
    O.weight (t + 1) j = O.weight (t + 1) i * Real.exp (O.margin t i - O.margin t j) := hw_j
    _ ≤ 1 * Real.exp (O.margin t i - O.margin t j) :=
        mul_le_mul_of_nonneg_right (O.weight_le_one (t + 1) i) (Real.exp_pos _).le
    _ = Real.exp (O.margin t i - O.margin t j) := one_mul _
    _ ≤ Real.exp (-c * O.normConst t) := Real.exp_le_exp.mpr hmar

/-- Vanishing of sample weights outside $I(V_\infty)$ when $A_t \to \infty$
(`main.tex:202, 409`). -/
theorem tendsto_weight_succ_zero_of_not_isAsymptoticSupportVector
    (O : OptimalAdaBoostOrbit X) {j : Fin O.numExamples}
    (hj : ¬ O.IsAsymptoticSupportVector j) (hA : Tendsto O.normConst atTop atTop) :
    Tendsto (fun t ↦ O.weight (t + 1) j) atTop (𝓝 0) := by
  rcases O.weight_succ_le_exp_of_not_isAsymptoticSupportVector hj with ⟨c, hc, t₀, ht₀⟩
  have hbot : Tendsto (fun t ↦ -c * O.normConst t) atTop atBot := by
    rw [tendsto_atTop_atBot]
    intro b
    rcases tendsto_atTop_atTop.mp hA (-b / c) with ⟨t₁, ht₁⟩
    refine ⟨t₁, fun t ht ↦ ?_⟩
    have h1 := ht₁ t ht
    have h2 : -b ≤ c * O.normConst t := by
      have hmul := mul_le_mul_of_nonneg_left h1 hc.le
      have hEq : c * (-b / c) = -b := mul_div_cancel₀ (-b) hc.ne'
      linarith
    linarith
  have hexp : Tendsto (fun t ↦ Real.exp (-c * O.normConst t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hbot
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp ?_ ?_
  · filter_upwards with t
    exact O.weight_nonneg (t + 1) j
  · filter_upwards [eventually_ge_atTop t₀] with t ht
    exact ht₀ t ht

private lemma tendsto_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ x ∈ s, Tendsto (f x) atTop (𝓝 0)) :
    Tendsto (fun t ↦ ∑ x ∈ s, f x t) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha' := hf a (Finset.mem_insert_self a s)
    have hs' := ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    simpa [Finset.sum_insert ha] using ha'.add hs'

/-- Total weight on asymptotic support vectors converges to $1$ as $A_t \to \infty$. -/
theorem tendsto_sum_weight_asymptoticSupportVectors (O : OptimalAdaBoostOrbit X)
    (hA : Tendsto O.normConst atTop atTop) :
    Tendsto (fun t ↦ ∑ i ∈ O.asymptoticSupportVectorIndices, O.weight (t + 1) i)
      atTop (𝓝 1) := by
  classical
  have hsplit : ∀ t : ℕ,
      (∑ i ∈ O.asymptoticSupportVectorIndices, O.weight (t + 1) i) =
        1 - ∑ j ∈ Finset.univ \ O.asymptoticSupportVectorIndices, O.weight (t + 1) j := by
    intro t
    have hadd := Finset.sum_sdiff (s₁ := O.asymptoticSupportVectorIndices)
      (s₂ := (Finset.univ : Finset (Fin O.numExamples))) (f := fun i ↦ O.weight (t + 1) i)
      (Finset.subset_univ _)
    rw [O.sum_weight_eq_one (t + 1)] at hadd
    linarith
  simp_rw [hsplit]
  have hzero : Tendsto (fun t ↦
      ∑ j ∈ Finset.univ \ O.asymptoticSupportVectorIndices, O.weight (t + 1) j)
      atTop (𝓝 0) := by
    refine tendsto_sum_zero _ _ fun j hj ↦ ?_
    have hnot : ¬ O.IsAsymptoticSupportVector j := fun his ↦
      (Finset.mem_sdiff.mp hj).2 ((O.mem_asymptoticSupportVectorIndices_iff j).mpr his)
    exact O.tendsto_weight_succ_zero_of_not_isAsymptoticSupportVector hnot hA
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hzero

/-- Repaired Theorem 1, Part A (`\label{thm:sup_vecs}`, `main.tex:392`): only asymptotic
support vectors contribute to $\mathbb{E}_{\vec{w}_{t+1}}[\overline{\mathrm{mar}}_t]$ as
$A_t \to \infty$. -/
theorem tendsto_expectedNormMargin_sub_sum_asymptoticSupportVectors
    (O : OptimalAdaBoostOrbit X) (hA : Tendsto O.normConst atTop atTop) :
    Tendsto (fun t ↦ O.expectedNormMargin t -
      ∑ i ∈ O.asymptoticSupportVectorIndices, O.weight (t + 1) i * O.normMargin t i)
      atTop (𝓝 0) := by
  classical
  have hsplit : ∀ t : ℕ,
      O.expectedNormMargin t -
          ∑ i ∈ O.asymptoticSupportVectorIndices, O.weight (t + 1) i * O.normMargin t i =
        ∑ j ∈ Finset.univ \ O.asymptoticSupportVectorIndices,
          O.weight (t + 1) j * O.normMargin t j := by
    intro t
    have hadd := Finset.sum_sdiff (s₁ := O.asymptoticSupportVectorIndices)
      (s₂ := (Finset.univ : Finset (Fin O.numExamples)))
      (f := fun i ↦ O.weight (t + 1) i * O.normMargin t i) (Finset.subset_univ _)
    rw [← expectedNormMargin_def] at hadd
    linarith
  simp_rw [hsplit]
  refine tendsto_sum_zero _ _ fun j hj ↦ ?_
  have hnot : ¬ O.IsAsymptoticSupportVector j := fun his ↦
    (Finset.mem_sdiff.mp hj).2 ((O.mem_asymptoticSupportVectorIndices_iff j).mpr his)
  have hw0 := O.tendsto_weight_succ_zero_of_not_isAsymptoticSupportVector hnot hA
  have hw0_neg : Tendsto (fun t ↦ -O.weight (t + 1) j) atTop (𝓝 0) := by
    simpa using hw0.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hw0_neg hw0 ?_ ?_
  · filter_upwards with t
    have hm := (abs_le.mp (O.abs_normMargin_le_one t j)).1
    nlinarith [O.weight_nonneg (t + 1) j]
  · filter_upwards with t
    have hm := (abs_le.mp (O.abs_normMargin_le_one t j)).2
    nlinarith [O.weight_nonneg (t + 1) j]

/-- Asymptotic equality of expected normalized margin and minimum normalized margin as
$A_t \to \infty$ (`main.tex:402`). -/
theorem tendsto_expectedNormMargin_sub_minNormMargin (O : OptimalAdaBoostOrbit X)
    (hA : Tendsto O.normConst atTop atTop) :
    Tendsto (fun t ↦ O.expectedNormMargin t - O.minNormMargin t) atTop (𝓝 0) := by
  have hzero : Tendsto (fun t ↦ Real.log O.numExamples / O.normConst t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hA
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero ?_ ?_
  · filter_upwards with t
    linarith [O.minNormMargin_le_expectedNormMargin t]
  · filter_upwards with t
    exact O.expectedNormMargin_sub_minNormMargin_le t

/-- Repaired Theorem 1, Part B (`\label{thm:sup_vecs}`, `main.tex:392, 409`, index-set form):
when $A_t \to \infty$, there are strictly more than one asymptotic support-vector index
($1 < |I(V_\infty)|$). -/
theorem one_lt_card_asymptoticSupportVectorIndices (O : OptimalAdaBoostOrbit X)
    (hA : Tendsto O.normConst atTop atTop) :
    1 < O.asymptoticSupportVectorIndices.card := by
  by_contra! hle
  obtain ⟨i₀, hi₀⟩ := O.asymptoticSupportVectorIndices_nonempty
  have hcard1 : O.asymptoticSupportVectorIndices.card = 1 :=
    le_antisymm hle (Finset.card_pos.mpr ⟨i₀, hi₀⟩)
  have hsing : O.asymptoticSupportVectorIndices = {i₀} :=
    Finset.card_eq_one.mp hcard1 |> fun ⟨a, ha⟩ ↦ by
      have ha0 : i₀ = a := Finset.mem_singleton.mp (ha ▸ hi₀)
      exact ha0 ▸ ha
  have hsum_lim := O.tendsto_sum_weight_asymptoticSupportVectors hA
  rw [hsing] at hsum_lim
  simp only [Finset.sum_singleton] at hsum_lim
  have hev : ∀ᶠ t in atTop, (3 / 4 : ℝ) < O.weight (t + 1) i₀ :=
    hsum_lim.eventually (Ioi_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1))
  rcases eventually_atTop.mp hev with ⟨T, hT⟩
  have hw1 : (3 / 4 : ℝ) < O.weight (T + 1) i₀ := hT T le_rfl
  have hw2 : (3 / 4 : ℝ) < O.weight (T + 2) i₀ := hT (T + 1) (by omega)
  have hrest : ∑ j ∈ Finset.univ.erase i₀, O.weight (T + 1) j < 1 / 4 := by
    have hadd := Finset.add_sum_erase (Finset.univ : Finset (Fin O.numExamples))
      (fun j ↦ O.weight (T + 1) j) (Finset.mem_univ i₀)
    rw [O.sum_weight_eq_one (T + 1)] at hadd
    linarith
  have hsign : O.mistakeSign (T + 1) i₀ = 1 := by
    rcases O.mistakeSign_mem (T + 1) i₀ with h | h
    · exact h
    · exfalso
      have hedge : O.edge (T + 1) =
          O.weight (T + 1) i₀ * (-1) +
            ∑ j ∈ Finset.univ.erase i₀, O.weight (T + 1) j * O.mistakeSign (T + 1) j := by
        rw [edge_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), h]
      have hsum_le : ∑ j ∈ Finset.univ.erase i₀, O.weight (T + 1) j * O.mistakeSign (T + 1) j ≤
          ∑ j ∈ Finset.univ.erase i₀, O.weight (T + 1) j := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact mul_le_of_le_one_right (O.weight_nonneg (T + 1) j)
          (O.mistakeSign_le_one (T + 1) j)
      linarith [O.edge_pos' (T + 1)]
  have hedge_gt : 1 / 2 < O.edge (T + 1) := by
    have hedge : O.edge (T + 1) =
        O.weight (T + 1) i₀ * 1 +
          ∑ j ∈ Finset.univ.erase i₀, O.weight (T + 1) j * O.mistakeSign (T + 1) j := by
      rw [edge_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hsign]
    have hsum_ge : -∑ j ∈ Finset.univ.erase i₀, O.weight (T + 1) j ≤
        ∑ j ∈ Finset.univ.erase i₀, O.weight (T + 1) j * O.mistakeSign (T + 1) j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hm := O.neg_one_le_mistakeSign (T + 1) j
      nlinarith [O.weight_nonneg (T + 1) j]
    linarith
  have hsucc : O.weight (T + 2) i₀ = O.weight (T + 1) i₀ / (1 + O.edge (T + 1)) := by
    simpa [hsign] using O.weight_succ_eq_div (T + 1) i₀
  have hlt_23 : O.weight (T + 2) i₀ < 2 / 3 := by
    rw [hsucc]
    have hw1_le : O.weight (T + 1) i₀ ≤ 1 := O.weight_le_one (T + 1) i₀
    have hden : (3 / 2 : ℝ) < 1 + O.edge (T + 1) := by linarith
    calc
      O.weight (T + 1) i₀ / (1 + O.edge (T + 1))
          ≤ 1 / (1 + O.edge (T + 1)) := div_le_div_of_nonneg_right hw1_le (by linarith)
      _ < 1 / (3 / 2 : ℝ) := one_div_lt_one_div_of_lt (by norm_num) hden
      _ = 2 / 3 := by norm_num
  linarith

/-- Repaired Theorem 1, Part B (`\label{thm:sup_vecs}`, `main.tex:392`, set form): when
$A_t \to \infty$ and training feature points are distinct, the set $V_\infty$ of unlabeled
asymptotic support vectors satisfies $1 < |V_\infty|$. -/
theorem one_lt_ncard_asymptoticSupportVectors (O : OptimalAdaBoostOrbit X)
    (hinj : Function.Injective O.features) (hA : Tendsto O.normConst atTop atTop) :
    1 < O.asymptoticSupportVectors.ncard := by
  have himg : (O.asymptoticSupportVectorIndices : Set (Fin O.numExamples)).image O.features =
      O.asymptoticSupportVectors := by
    ext x
    simp only [Set.mem_image, Finset.mem_coe, O.mem_asymptoticSupportVectorIndices_iff,
      O.mem_asymptoticSupportVectors_iff]
  rw [← himg, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]
  exact O.one_lt_card_asymptoticSupportVectorIndices hA

end OptimalAdaBoostOrbit

end Papers.arxiv_2210_07808
