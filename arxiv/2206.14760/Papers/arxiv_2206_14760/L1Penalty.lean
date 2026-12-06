module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimiliano Kaucic, Filippo Piccotto,
   Gabriele Sbaiz, Giorgio Valentinuz, "A hybrid level-based learning swarm algorithm with
   mutation operator for solving large-scale cardinality-constrained portfolio optimization
   problems", arXiv:2206.14760 (v1), https://arxiv.org/abs/2206.14760. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_14760.Defs

import Mathlib.Algebra.Order.Star.Real

/-!
# Exact $\ell_1$-Penalty Formulation and Adaptive Parameter Schedules

Formalization of Appendix B (`ArXiv_KPS.tex:1021-1078`, Eqs. (B.1)–(B.4)) of Kaucic, Piccotto,
Sbaiz, and Valentinuz (`arXiv:2206.14760v1`):

1. **Individual constraint violations and exact $\ell_1$-penalty (Eq. (B.1))**:
   `l1CV1` (budget), `l1CV2` (cardinality), `l1CV3` (lower box), `l1CV4` (upper box),
   `l1CV5` ($0$–$1$ integrality), `l1CV6` (turnover), and weighted $\ell_1$-penalty `l1Penalty`.
2. **Exact feasibility equivalence**:
   `l1CV_zero_iff_mem_mixedFeasibleSet` proving that all six violations vanish iff
   `delta_i ∈ {0, 1}` for all `i` and `(fun i ↦ decide (delta i = 1), x) ∈ mixedFeasibleSet`; plus
   `l1Penalty_eq_of_mem_mixedFeasibleSet` showing `l1Penalty` reduces to `f x` on feasible pairs.
3. **Adaptive penalty schedules and splitting/refining rules (Eqs. (B.2)–(B.4))**:
   `updateEps0` (Eq. (B.2)) preserving `[10⁻¹⁵, 1]`, `updateEpsI` (Eq. (B.3)) preserving
   `[10⁻⁴, 10⁴]`, binary indicator update `l1UpdateDelta` (ll. 1068–1073), and weight refinement
   normalization `l1RefineWeights` (Eq. (B.4), l. 1076) preserving `SatisfiesBudget`.

## Main declarations

- `Papers.arxiv_2206_14760.l1CV1`, `Papers.arxiv_2206_14760.l1CV2`,
  `Papers.arxiv_2206_14760.l1CV3`, `Papers.arxiv_2206_14760.l1CV4`,
  `Papers.arxiv_2206_14760.l1CV5`, `Papers.arxiv_2206_14760.l1CV6`,
  `Papers.arxiv_2206_14760.l1Penalty`
- `Papers.arxiv_2206_14760.l1CV_zero_iff_mem_mixedFeasibleSet`,
  `Papers.arxiv_2206_14760.l1Penalty_eq_of_mem_mixedFeasibleSet`
- `Papers.arxiv_2206_14760.updateEps0`, `Papers.arxiv_2206_14760.updateEps0_mem_Icc`,
  `Papers.arxiv_2206_14760.updateEpsI`, `Papers.arxiv_2206_14760.updateEpsI_mem_Icc`
- `Papers.arxiv_2206_14760.l1UpdateDelta`, `Papers.arxiv_2206_14760.l1RefineWeights`,
  `Papers.arxiv_2206_14760.l1RefineWeights_budget`

## Source correspondence

- `ArXiv_KPS.tex` (`arXiv:2206.14760v1`), Appendix B:
  - Constraint violations $CV_1$–$CV_6$ (ll. 1024–1031):
    `Papers.arxiv_2206_14760.l1CV1`–`Papers.arxiv_2206_14760.l1CV6`,
    `Papers.arxiv_2206_14760.l1CV_zero_iff_mem_mixedFeasibleSet`
  - Eq. (B.1) (ll. 1034–1039): `Papers.arxiv_2206_14760.l1Penalty`,
    `Papers.arxiv_2206_14760.l1Penalty_eq_of_mem_mixedFeasibleSet`
  - Eq. (B.2) (ll. 1046–1052): `Papers.arxiv_2206_14760.updateEps0`,
    `Papers.arxiv_2206_14760.updateEps0_mem_Icc`
  - Eq. (B.3) (ll. 1054–1060): `Papers.arxiv_2206_14760.updateEpsI`,
    `Papers.arxiv_2206_14760.updateEpsI_mem_Icc`
  - Splitting and refining rules (Eq. (B.4), ll. 1068–1078):
    `Papers.arxiv_2206_14760.l1UpdateDelta`, `Papers.arxiv_2206_14760.l1RefineWeights`,
    `Papers.arxiv_2206_14760.l1RefineWeights_budget`

## Formalization Notes

When `fPrev < 0` (which occurs whenever `MSR > 0`), the two literal conditions
`fCurr ≥ fPrev` and `fCurr < 0.9 * fPrev` in Eq. (B.2) overlap on `[fPrev, 0.9 * fPrev)`.
`updateEps0` resolves this overlap by checking `fPrev ≤ fCurr` first (matching the top-to-bottom
case order in Eq. (B.2) and the prose at ll. 1064–1065). See `README.md#formalization-notes`
(Item 7).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2206_14760

section L1ExactPenalty

variable {n : ℕ}

/-- Budget constraint violation $CV_1(x) = |\sum_{i=1}^n x_i - 1|$. -/
@[nolint defsWithUnderscore]
def l1CV1 (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  |∑ i : Fin n, x i - 1|

lemma l1CV1_def (x : EuclideanSpace ℝ (Fin n)) :
    l1CV1 x = |∑ i : Fin n, x i - 1| := by rfl

@[simp, grind =]
lemma l1CV1_apply (x : EuclideanSpace ℝ (Fin n)) :
    l1CV1 x = |∑ i : Fin n, x i - 1| := by rfl

lemma l1CV1_nonneg (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ l1CV1 x := abs_nonneg _

/-- Cardinality constraint violation $CV_2(\delta) = \max\{\sum_{i=1}^n \delta_i - k, 0\}$. -/
@[nolint defsWithUnderscore]
def l1CV2 (k : ℕ) (delta : Fin n → ℝ) : ℝ :=
  max ((∑ i : Fin n, delta i) - k) 0

lemma l1CV2_def (k : ℕ) (delta : Fin n → ℝ) :
    l1CV2 k delta = max ((∑ i : Fin n, delta i) - k) 0 := by rfl

@[simp, grind =]
lemma l1CV2_apply (k : ℕ) (delta : Fin n → ℝ) :
    l1CV2 k delta = max ((∑ i : Fin n, delta i) - k) 0 := by rfl

lemma l1CV2_nonneg (k : ℕ) (delta : Fin n → ℝ) : 0 ≤ l1CV2 k delta := le_max_right _ _

/-- Lower box constraint violation
$CV_3(l, \delta, x) = \sum_{i=1}^n \max\{\delta_i l_i - x_i, 0\}$. -/
@[nolint defsWithUnderscore]
def l1CV3 (l delta : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, max (delta i * l i - x i) 0

lemma l1CV3_def (l delta : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    l1CV3 l delta x = ∑ i : Fin n, max (delta i * l i - x i) 0 := by rfl

@[simp, grind =]
lemma l1CV3_apply (l delta : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    l1CV3 l delta x = ∑ i : Fin n, max (delta i * l i - x i) 0 := by rfl

lemma l1CV3_nonneg (l delta : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ l1CV3 l delta x :=
  Finset.sum_nonneg fun _ _ ↦ le_max_right _ _

/-- Upper box constraint violation
$CV_4(u, \delta, x) = \sum_{i=1}^n \max\{x_i - \delta_i u_i, 0\}$. -/
@[nolint defsWithUnderscore]
def l1CV4 (u delta : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, max (x i - delta i * u i) 0

lemma l1CV4_def (u delta : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    l1CV4 u delta x = ∑ i : Fin n, max (x i - delta i * u i) 0 := by rfl

@[simp, grind =]
lemma l1CV4_apply (u delta : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    l1CV4 u delta x = ∑ i : Fin n, max (x i - delta i * u i) 0 := by rfl

lemma l1CV4_nonneg (u delta : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ l1CV4 u delta x :=
  Finset.sum_nonneg fun _ _ ↦ le_max_right _ _

/-- Binary integrality violation $CV_5(\delta) = \sum_{i=1}^n |\delta_i(1 - \delta_i)|$. -/
@[nolint defsWithUnderscore]
def l1CV5 (delta : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, |delta i * (1 - delta i)|

lemma l1CV5_def (delta : Fin n → ℝ) :
    l1CV5 delta = ∑ i : Fin n, |delta i * (1 - delta i)| := by rfl

@[simp, grind =]
lemma l1CV5_apply (delta : Fin n → ℝ) :
    l1CV5 delta = ∑ i : Fin n, |delta i * (1 - delta i)| := by rfl

lemma l1CV5_nonneg (delta : Fin n → ℝ) : 0 ≤ l1CV5 delta :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Turnover constraint violation $CV_6(x_0, TR, x) = \max\{\sum_{i=1}^n |x_i - x_{0,i}| - TR, 0\}$.
-/
@[nolint defsWithUnderscore]
def l1CV6 (x₀ : EuclideanSpace ℝ (Fin n)) (tr : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  max ((∑ i : Fin n, |x i - x₀ i|) - tr) 0

lemma l1CV6_def (x₀ : EuclideanSpace ℝ (Fin n)) (tr : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    l1CV6 x₀ tr x = max ((∑ i : Fin n, |x i - x₀ i|) - tr) 0 := by rfl

@[simp, grind =]
lemma l1CV6_apply (x₀ : EuclideanSpace ℝ (Fin n)) (tr : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    l1CV6 x₀ tr x = max ((∑ i : Fin n, |x i - x₀ i|) - tr) 0 := by rfl

lemma l1CV6_nonneg (x₀ : EuclideanSpace ℝ (Fin n)) (tr : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ l1CV6 x₀ tr x :=
  le_max_right _ _

/-- Exact $\ell_1$-penalty function
$F_{\ell_1}(x, \delta; \varepsilon) = f(x) + \varepsilon_0^{-1} \sum_{j=1}^6 \varepsilon_j CV_j$.
-/
@[nolint defsWithUnderscore]
noncomputable def l1Penalty (f : EuclideanSpace ℝ (Fin n) → ℝ) (l u : Fin n → ℝ) (k : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (tr : ℝ) (eps₀ : ℝ) (eps : Fin 6 → ℝ)
    (delta : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f x + (1 / eps₀) * (eps 0 * l1CV1 x + eps 1 * l1CV2 k delta +
    eps 2 * l1CV3 l delta x + eps 3 * l1CV4 u delta x +
    eps 4 * l1CV5 delta + eps 5 * l1CV6 x₀ tr x)

lemma l1Penalty_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (l u : Fin n → ℝ) (k : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (tr : ℝ) (eps₀ : ℝ) (eps : Fin 6 → ℝ)
    (delta : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    l1Penalty f l u k x₀ tr eps₀ eps delta x =
      f x + (1 / eps₀) * (eps 0 * l1CV1 x + eps 1 * l1CV2 k delta +
        eps 2 * l1CV3 l delta x + eps 3 * l1CV4 u delta x +
        eps 4 * l1CV5 delta + eps 5 * l1CV6 x₀ tr x) := by rfl

/-- Zero-violation characterization: a relaxed pair `(delta : Fin n → ℝ, x)` has
`l1CV1 = l1CV2 = l1CV3 = l1CV4 = l1CV5 = l1CV6 = 0` iff every `delta i ∈ {0, 1}` and
`(fun i ↦ decide (delta i = 1), x) ∈ mixedFeasibleSet l u k x₀ tr`. -/
theorem l1CV_zero_iff_mem_mixedFeasibleSet (l u : Fin n → ℝ) (k : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (tr : ℝ) (delta : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (l1CV1 x = 0 ∧ l1CV2 k delta = 0 ∧ l1CV3 l delta x = 0 ∧
      l1CV4 u delta x = 0 ∧ l1CV5 delta = 0 ∧ l1CV6 x₀ tr x = 0) ↔
    ((∀ i, delta i = 0 ∨ delta i = 1) ∧
      (fun i ↦ decide (delta i = 1), x) ∈ mixedFeasibleSet l u k x₀ tr) := by
  classical
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    have hbin : ∀ i, delta i = 0 ∨ delta i = 1 := by
      intro i
      rw [l1CV5_def] at h5
      have hterm : |delta i * (1 - delta i)| = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ abs_nonneg _)).mp h5 i (Finset.mem_univ i)
      have hmul : delta i * (1 - delta i) = 0 := abs_eq_zero.mp hterm
      rcases mul_eq_zero.mp hmul with h0 | h1'
      · exact Or.inl h0
      · exact Or.inr (by linarith)
    refine ⟨hbin, mem_mixedFeasibleSet_iff.mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [satisfiesBudget_iff]
      rw [l1CV1_def, abs_eq_zero, sub_eq_zero] at h1
      exact h1
    · rw [satisfiesCardinality_iff_sum_ite]
      rw [l1CV2_def, max_eq_right_iff, sub_nonpos] at h2
      have hsum_eq : ∑ i : Fin n, (if decide (delta i = 1) then (1 : ℝ) else 0) =
          ∑ i : Fin n, delta i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rcases hbin i with h0 | h1'
        · simp [h0]
        · simp [h1']
      linarith
    · rw [satisfiesBox_iff]
      intro i
      rw [l1CV3_def] at h3
      rw [l1CV4_def] at h4
      have h3i : max (delta i * l i - x i) 0 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ le_max_right _ _)).mp h3 i
          (Finset.mem_univ i)
      have h4i : max (x i - delta i * u i) 0 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ le_max_right _ _)).mp h4 i
          (Finset.mem_univ i)
      rw [max_eq_right_iff, sub_nonpos] at h3i h4i
      rcases hbin i with h0 | h1'
      · have hdec : decide (delta i = 1) = false := by simp [h0]
        rw [h0, zero_mul] at h3i h4i
        simpa [hdec] using And.intro h3i h4i
      · have hdec : decide (delta i = 1) = true := by simp [h1']
        rw [h1', one_mul] at h3i h4i
        simpa [hdec] using And.intro h3i h4i
    · rw [satisfiesTurnover_iff]
      rw [l1CV6_def, max_eq_right_iff, sub_nonpos] at h6
      exact h6
  · rintro ⟨hbin, hmem⟩
    rw [mem_mixedFeasibleSet_iff, satisfiesBudget_iff, satisfiesCardinality_iff_sum_ite,
      satisfiesBox_iff, satisfiesTurnover_iff] at hmem
    rcases hmem with ⟨hbudg, hcard, hbox, hturn⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hbudg]
    · rw [l1CV2_def, max_eq_right_iff, sub_nonpos]
      have hsum_eq : ∑ i : Fin n, delta i =
          ∑ i : Fin n, (if decide (delta i = 1) then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rcases hbin i with h0 | h1'
        · simp [h0]
        · simp [h1']
      linarith
    · rw [l1CV3_def]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [max_eq_right_iff, sub_nonpos]
      have hb := (hbox i).1
      rcases hbin i with h0 | h1'
      · simpa [h0] using hb
      · simpa [h1'] using hb
    · rw [l1CV4_def]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [max_eq_right_iff, sub_nonpos]
      have hb := (hbox i).2
      rcases hbin i with h0 | h1'
      · simpa [h0] using hb
      · simpa [h1'] using hb
    · rw [l1CV5_def]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rcases hbin i with hi | hi <;> simp [hi]
    · rw [l1CV6_def, max_eq_right_iff, sub_nonpos]
      exact hturn

/-- On any feasible pair `(delta, x) ∈ mixedFeasibleSet l u k x₀ tr`, `l1Penalty` coincides with
the objective value `f x`. -/
theorem l1Penalty_eq_of_mem_mixedFeasibleSet (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (l u : Fin n → ℝ) (k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (tr eps₀ : ℝ)
    (eps : Fin 6 → ℝ) (delta : Fin n → Bool) (x : EuclideanSpace ℝ (Fin n))
    (hmem : (delta, x) ∈ mixedFeasibleSet l u k x₀ tr) :
    l1Penalty f l u k x₀ tr eps₀ eps (fun i ↦ if delta i then 1 else 0) x = f x := by
  let dR : Fin n → ℝ := fun i ↦ if delta i then 1 else 0
  have hbin : ∀ i, dR i = 0 ∨ dR i = 1 := fun i ↦ by cases h : delta i <;> simp [dR, h]
  have hdec : (fun i ↦ decide (dR i = 1)) = delta := by
    funext i; cases h : delta i <;> simp [dR, h]
  have hcv := (l1CV_zero_iff_mem_mixedFeasibleSet l u k x₀ tr dR x).mpr
    ⟨hbin, by simpa [hdec] using hmem⟩
  rcases hcv with ⟨h1, h2, h3, h4, h5, h6⟩
  rw [l1Penalty_def, h1, h2, h3, h4, h5, h6]
  ring

/-- Adaptive update rule for the master penalty parameter $\varepsilon_0(g+1)$ based on objective
progress between consecutive checkpoints. -/
@[nolint defsWithUnderscore]
noncomputable def updateEps0 (eps₀ fCurr fPrev : ℝ) : ℝ :=
  if fPrev ≤ fCurr then min (3 * eps₀) 1
  else if fCurr < (9 / 10 : ℝ) * fPrev then max ((3 / 5 : ℝ) * eps₀) (10 ^ (-15 : ℤ))
  else eps₀

lemma updateEps0_def (eps₀ fCurr fPrev : ℝ) :
    updateEps0 eps₀ fCurr fPrev =
      if fPrev ≤ fCurr then min (3 * eps₀) 1
      else if fCurr < (9 / 10 : ℝ) * fPrev then max ((3 / 5 : ℝ) * eps₀) (10 ^ (-15 : ℤ))
      else eps₀ := by rfl

/-- `updateEps0` preserves membership in `[10⁻¹⁵, 1]`. -/
theorem updateEps0_mem_Icc {eps₀ : ℝ} (heps : eps₀ ∈ Set.Icc (10 ^ (-15 : ℤ)) 1)
    (fCurr fPrev : ℝ) :
    updateEps0 eps₀ fCurr fPrev ∈ Set.Icc (10 ^ (-15 : ℤ)) 1 := by
  have hlo : (10 ^ (-15 : ℤ) : ℝ) ≤ eps₀ := heps.1
  have hhi : eps₀ ≤ 1 := heps.2
  have hpos_lo : (0 : ℝ) < 10 ^ (-15 : ℤ) := by positivity
  have hlo_le1 : (10 ^ (-15 : ℤ) : ℝ) ≤ 1 := by norm_num
  rw [updateEps0_def]
  split_ifs with h1 h2
  · exact ⟨le_min (by linarith) hlo_le1, min_le_right _ _⟩
  · exact ⟨le_max_right _ _, max_le (by linarith) hlo_le1⟩
  · exact heps

/-- Adaptive update rule for constraint-specific penalty weights $\varepsilon_i(g+1)$ (`i = 1..6`)
based on constraint-violation progress. -/
@[nolint defsWithUnderscore]
noncomputable def updateEpsI (epsI cvCurr cvPrev : ℝ) : ℝ :=
  if (19 / 20 : ℝ) * cvPrev < cvCurr then min (2 * epsI) (10 ^ 4)
  else if cvCurr < (9 / 10 : ℝ) * cvPrev then max ((1 / 2 : ℝ) * epsI) (10 ^ (-4 : ℤ))
  else epsI

lemma updateEpsI_def (epsI cvCurr cvPrev : ℝ) :
    updateEpsI epsI cvCurr cvPrev =
      if (19 / 20 : ℝ) * cvPrev < cvCurr then min (2 * epsI) (10 ^ 4)
      else if cvCurr < (9 / 10 : ℝ) * cvPrev then max ((1 / 2 : ℝ) * epsI) (10 ^ (-4 : ℤ))
      else epsI := by rfl

/-- `updateEpsI` preserves membership in `[10⁻⁴, 10⁴]`. -/
theorem updateEpsI_mem_Icc {epsI : ℝ} (heps : epsI ∈ Set.Icc (10 ^ (-4 : ℤ)) (10 ^ 4))
    (cvCurr cvPrev : ℝ) :
    updateEpsI epsI cvCurr cvPrev ∈ Set.Icc (10 ^ (-4 : ℤ)) (10 ^ 4) := by
  have hlo : (10 ^ (-4 : ℤ) : ℝ) ≤ epsI := heps.1
  have hhi : epsI ≤ 10 ^ 4 := heps.2
  have hpos_lo : (0 : ℝ) < 10 ^ (-4 : ℤ) := by positivity
  have hlo_le : (10 ^ (-4 : ℤ) : ℝ) ≤ 10 ^ 4 := by norm_num
  rw [updateEpsI_def]
  split_ifs with h1 h2
  · exact ⟨le_min (by linarith) hlo_le, min_le_right _ _⟩
  · exact ⟨le_max_right _ _, max_le (by linarith) hlo_le⟩
  · exact heps

/-- Binary indicator update rule setting $\delta_i(g+1) = 1$ iff $x_i(g) \in [l_i, u_i]$. -/
@[nolint defsWithUnderscore]
noncomputable def l1UpdateDelta (l u : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Fin n → Bool := by
  classical exact fun i ↦ decide (l i ≤ x i ∧ x i ≤ u i)

@[simp, grind =]
lemma l1UpdateDelta_apply (l u : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    l1UpdateDelta l u x i = true ↔ l i ≤ x i ∧ x i ≤ u i := by
  classical simp [l1UpdateDelta]

/-- Weight refinement normalization $x_i = (\widetilde{x}_i \delta_i) / \sum_j \widetilde{x}_j
\delta_j$, guarded to `xTilde` when the masked sum vanishes. -/
@[nolint defsWithUnderscore]
noncomputable def l1RefineWeights (xTilde : EuclideanSpace ℝ (Fin n)) (delta : Fin n → Bool) :
    EuclideanSpace ℝ (Fin n) :=
  let den := ∑ j : Fin n, xTilde j * (if delta j then (1 : ℝ) else 0)
  if den = 0 then xTilde
  else WithLp.toLp 2 fun i ↦ (xTilde i * (if delta i then (1 : ℝ) else 0)) / den

lemma l1RefineWeights_def (xTilde : EuclideanSpace ℝ (Fin n)) (delta : Fin n → Bool) :
    l1RefineWeights xTilde delta =
      if ∑ j : Fin n, xTilde j * (if delta j then (1 : ℝ) else 0) = 0 then xTilde
      else WithLp.toLp 2 fun i ↦ (xTilde i * (if delta i then (1 : ℝ) else 0)) /
        (∑ j : Fin n, xTilde j * (if delta j then (1 : ℝ) else 0)) := by rfl

/-- Whenever the masked weight sum is nonzero, `l1RefineWeights` satisfies `SatisfiesBudget`. -/
theorem l1RefineWeights_budget {xTilde : EuclideanSpace ℝ (Fin n)} {delta : Fin n → Bool}
    (hden : ∑ j : Fin n, xTilde j * (if delta j then (1 : ℝ) else 0) ≠ 0) :
    SatisfiesBudget (l1RefineWeights xTilde delta) := by
  rw [satisfiesBudget_iff, l1RefineWeights_def, ite_eq_right_iff.mpr fun h ↦ (hden h).elim]
  change (∑ i : Fin n, (xTilde i * (if delta i then (1 : ℝ) else 0)) /
    ∑ j : Fin n, xTilde j * (if delta j then (1 : ℝ) else 0)) = 1
  rw [← Finset.sum_div, div_self hden]

/-- On excluded assets (`delta i = false`), `l1RefineWeights` assigns zero weight whenever the
masked sum is nonzero. -/
lemma l1RefineWeights_apply_of_false (xTilde : EuclideanSpace ℝ (Fin n)) {delta : Fin n → Bool}
    {i : Fin n} (hden : ∑ j : Fin n, xTilde j * (if delta j then (1 : ℝ) else 0) ≠ 0)
    (hi : delta i = false) :
    l1RefineWeights xTilde delta i = 0 := by
  rw [l1RefineWeights_def, ite_eq_right_iff.mpr fun h ↦ (hden h).elim]
  change (xTilde i * (if delta i then (1 : ℝ) else 0)) /
    (∑ j : Fin n, xTilde j * (if delta j then (1 : ℝ) else 0)) = 0
  simp [hi]

end L1ExactPenalty

end Papers.arxiv_2206_14760
