module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jannis Kurtz, "Ensemble Methods for Robust
   Support Vector Machines using Integer Programming", arXiv:2203.01606 (v1),
   https://arxiv.org/abs/2203.01606. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2203_01606.EnsembleExact
public import Papers.arxiv_2203_01606.RelaxedAdversarial

/-!
# Heuristic Adversarial Perturbations, Iterative Ensemble Training, and Evaluation Metrics

Formalization of the heuristic adversarial perturbation algorithm, its worked two-dimensional
two-hyperplane benchmark, feature standardization and worst-case attacked test accuracy, and the
end-to-end iterative ensemble methods (`Ens-E`, `Ens-R`, `Ens-H`) from Jannis Kurtz, *Ensemble
Methods for Robust Support Vector Machines using Integer Programming* (`arXiv:2203.01606v1`),
formalized under standard Lean axioms.

## Main declarations

- **Adversarial weights & normalization**: `heuristicBeta`, `heuristicBeta_eq_hingeLoss_neg`,
  `heuristicBeta_nonneg`, `heuristicBeta_pos_iff`, `heuristicBeta_eq_zero_iff`,
  `heuristicBeta_eq_one_of_mem_hyperplane`, `IsBinaryLabel.heuristicBeta_eq_one_iff`,
  `one_lt_heuristicBeta_iff`, `heuristicBeta_mem_Icc_of_misclassified`, `convexOn_heuristicBeta`,
  `continuous_heuristicBeta`, `heuristicTildeBeta`, `heuristicTildeBeta_nonneg`,
  `heuristicTildeBeta_le_one`, `sum_heuristicTildeBeta_eq_one`.
- **Heuristic direction & perturbation**: `heuristicDirection`, `heuristicDirection_mem_convexHull`,
  `heuristicDirection_ne_zero_iff`, `heuristicPerturbation`,
  `heuristicPerturbation_eq_of_unnormalized`, `heuristicPerturbation_mem_uncertaintySet`,
  `seminorm_heuristicPerturbation_eq`, `seminorm_heuristicPerturbation_zero_radius`.
- **Two-hyperplane 2D benchmark**: `ex5W`, `ex5B`, `ex5X`, `ex5Y`, `ex5Delta`,
  `ex5_clean_hyperplanePredict`, `ex5_heuristicBeta`, `ex5_heuristicTildeBeta`,
  `ex5_heuristicDirection`, `ex5Delta_eq`, `lpSeminorm_ex5Delta`, `ex5_perturbed_strict_fooling`,
  `ex5_perturbed_hyperplanePredict`.
- **Standardization & attacked test accuracy**: `empiricalMean`, `empiricalVariance`,
  `empiricalStd`, `standardizeDataset`, `empiricalMean_standardizeDataset_eq_zero`,
  `empiricalVariance_standardizeDataset_eq_one`, `empiricalStd_standardizeDataset_eq_one`,
  `IsAttackRobustAt`, `worstCaseAccuracy`, `cleanAccuracy`,
  `worstCaseAccuracy_zero_eq_cleanAccuracy`, `worstCaseAccuracy_mem_Icc`,
  `worstCaseAccuracy_antitone`, `isAttackRobustAt_hyperplanePredict_of_dualNorm_lt`,
  `isAttackRobustAt_hyperplanePredict_pos_one_iff`,
  `isAttackRobustAt_hyperplanePredict_neg_one_iff`.
- **Iterative ensemble training (`Ens-E`, `Ens-R`, `Ens-H`) & ensemble accuracy**:
  `robustEnsemble`, `robustEnsemble_zero`, `robustEnsemble_succ`, `robustEnsemble_castLE`,
  `robustEnsemble_zero_idx`, `robustEnsemble_last`, `isLeast_roSvmObjective_robustEnsemble_zero`,
  `isLeast_svmObjective_robustEnsemble_last`, `isLeast_svmObjective_robustEnsemble_step`,
  `heuristicAdvRule`, `exactAdvRule`, `relaxedAdvRule`,
  `algPerturbation_heuristicAdvRule_mem_uncertaintySet`,
  `algPerturbation_exactAdvRule_mem_uncertaintySet`,
  `isGreatest_fooledCount_algPerturbation_exactAdvRule`,
  `algPerturbation_relaxedAdvRule_mem_uncertaintySet`,
  `isGreatest_relaxedAdvObj_algPerturbation_relaxedAdvRule`, `ensExact`, `ensRelaxed`,
  `ensHeuristic`, `not_isAttackRobustAt_ensemblePredict_of_minNonFooledCount_le_floor`,
  `isAttackRobustAt_ensemblePredict_of_strictNonFooledCount`,
  `isAttackRobustAt_ensemblePredict_pos_one_iff_ceil_le_minNonFooledCount`,
  `worstCaseAccuracy_fig1Ensemble_eq_one`, `worstCaseAccuracy_single_hyperplane_fig1_le`,
  `worstCaseAccuracy_single_hyperplane_fig1_lt_fig1Ensemble`.

## Source correspondence

Source file: `main_paper.tex`:
- Section 3.0 (, Algorithm 1 , lines 303–323):
  `robustEnsemble`, `robustEnsemble_zero_idx`, `robustEnsemble_last`,
  `isLeast_roSvmObjective_robustEnsemble_zero`, `isLeast_svmObjective_robustEnsemble_last`,
  `isLeast_svmObjective_robustEnsemble_step`.
- Section 3.3 (, ,
  , , ,
  Example 5 , Figure 2 ,
  lines 514–589): `heuristicBeta`, `heuristicTildeBeta`, `heuristicDirection`,
  `heuristicPerturbation`, `ex5W`, `ex5B`, `ex5X`, `ex5Y`, `ex5Delta`.
- Section 4 and Section 4.2 (, lines 644–686): `exactAdvRule`,
  `relaxedAdvRule`, `heuristicAdvRule`, `ensExact`, `ensRelaxed`, `ensHeuristic`, `empiricalMean`,
  `empiricalVariance`, `empiricalStd`, `standardizeDataset`, `IsAttackRobustAt`,
  `worstCaseAccuracy`, `cleanAccuracy`,
  `not_isAttackRobustAt_ensemblePredict_of_minNonFooledCount_le_floor`,
  `isAttackRobustAt_ensemblePredict_of_strictNonFooledCount`,
  `isAttackRobustAt_ensemblePredict_pos_one_iff_ceil_le_minNonFooledCount`,
  `worstCaseAccuracy_fig1Ensemble_eq_one`, `worstCaseAccuracy_single_hyperplane_fig1_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_01606

/-! ### Adversarial hyperplane weights and normalization -/

/-- Unnormalized adversarial hyperplane weight `[1 + y (wᵀ x + b)]_+` for sample `(x, y)` and
hyperplane `(w, b)`. -/
def heuristicBeta {n : ℕ} (y : ℝ) (x : Fin n → ℝ) (w : Fin n → ℝ) (b : ℝ) : ℝ :=
  posPart (1 + y * hyperplaneScore w b x)

/-- Definitional unfolding of `heuristicBeta`. -/
theorem heuristicBeta_def {n : ℕ} (y : ℝ) (x : Fin n → ℝ) (w : Fin n → ℝ) (b : ℝ) :
    heuristicBeta y x w b = posPart (1 + y * hyperplaneScore w b x) := by rfl

/-- Exact duality `heuristicBeta y x w b = hingeLoss (-y) w b x` under label negation. -/
theorem heuristicBeta_eq_hingeLoss_neg {n : ℕ} (y : ℝ) (x : Fin n → ℝ) (w : Fin n → ℝ) (b : ℝ) :
    heuristicBeta y x w b = hingeLoss (-y) w b x := by
  rw [heuristicBeta_def, hingeLoss_def]; congr 1; ring

/-- Symmetric form expressing `hingeLoss` as `heuristicBeta` at negated label `-y`. -/
theorem hingeLoss_eq_heuristicBeta_neg {n : ℕ} (y : ℝ) (x : Fin n → ℝ) (w : Fin n → ℝ) (b : ℝ) :
    hingeLoss y w b x = heuristicBeta (-y) x w b := by rw [heuristicBeta_eq_hingeLoss_neg, neg_neg]

/-- `heuristicBeta` is nonnegative for all labels, points, and hyperplanes. -/
theorem heuristicBeta_nonneg {n : ℕ} (y : ℝ) (x : Fin n → ℝ) (w : Fin n → ℝ) (b : ℝ) :
    0 ≤ heuristicBeta y x w b := posPart_nonneg _

/-- For `-1 ≤ y * hyperplaneScore w b x`, `heuristicBeta` equals `1 + y * hyperplaneScore w b x`. -/
theorem heuristicBeta_of_neg_one_le {n : ℕ} {y : ℝ} {x : Fin n → ℝ} {w : Fin n → ℝ} {b : ℝ}
    (h : -1 ≤ y * hyperplaneScore w b x) :
    heuristicBeta y x w b = 1 + y * hyperplaneScore w b x := posPart_of_nonneg (by linarith)

/-- `heuristicBeta y x w b = 0` holds iff `y * hyperplaneScore w b x ≤ -1`. -/
theorem heuristicBeta_eq_zero_iff {n : ℕ} {y : ℝ} {x : Fin n → ℝ} {w : Fin n → ℝ} {b : ℝ} :
    heuristicBeta y x w b = 0 ↔ y * hyperplaneScore w b x ≤ -1 := by
  rw [heuristicBeta_eq_hingeLoss_neg, hingeLoss_eq_zero_iff]; constructor <;> intro h <;> linarith

/-- `0 < heuristicBeta y x w b` holds iff `-1 < y * hyperplaneScore w b x`. -/
theorem heuristicBeta_pos_iff {n : ℕ} {y : ℝ} {x : Fin n → ℝ} {w : Fin n → ℝ} {b : ℝ} :
    0 < heuristicBeta y x w b ↔ -1 < y * hyperplaneScore w b x := by
  rw [(heuristicBeta_nonneg y x w b).lt_iff_ne', ne_eq, heuristicBeta_eq_zero_iff, not_le]

/-- Every `x ∈ hyperplane w b` receives unit weight `heuristicBeta y x w b = 1`. -/
theorem heuristicBeta_eq_one_of_mem_hyperplane {n : ℕ} (y : ℝ) {x : Fin n → ℝ}
    {w : Fin n → ℝ} {b : ℝ} (hx : x ∈ hyperplane w b) : heuristicBeta y x w b = 1 := by
  rw [heuristicBeta_def, mem_hyperplane.mp hx]; simpa using posPart_of_nonneg zero_le_one

/-- `heuristicBeta y x w b = 1` holds iff the signed score `y * hyperplaneScore w b x` vanishes. -/
theorem heuristicBeta_eq_one_iff_mul_score_eq_zero {n : ℕ} {y : ℝ} {x : Fin n → ℝ}
    {w : Fin n → ℝ} {b : ℝ} :
    heuristicBeta y x w b = 1 ↔ y * hyperplaneScore w b x = 0 := by
  rw [heuristicBeta_def, posPart_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, add_zero, max_eq_left zero_le_one]⟩
  rcases le_or_gt 0 (1 + y * hyperplaneScore w b x) with hnn | hneg
  · rw [max_eq_left hnn] at h; linarith
  · rw [max_eq_right hneg.le] at h; norm_num at h

/-- For any nonzero label `y ≠ 0`, `heuristicBeta y x w b = 1` holds iff `x ∈ hyperplane w b`. -/
theorem heuristicBeta_eq_one_iff_of_ne_zero {n : ℕ} {y : ℝ} (hy : y ≠ 0) {x : Fin n → ℝ}
    {w : Fin n → ℝ} {b : ℝ} :
    heuristicBeta y x w b = 1 ↔ x ∈ hyperplane w b := by
  rw [heuristicBeta_eq_one_iff_mul_score_eq_zero, mul_eq_zero, or_iff_right hy, mem_hyperplane]

/-- For any binary label `y ∈ {-1, 1}`, `heuristicBeta y x w b = 1` holds iff
`x ∈ hyperplane w b`. -/
theorem IsBinaryLabel.heuristicBeta_eq_one_iff {n : ℕ} {y : ℝ} (hy : IsBinaryLabel y)
    {x : Fin n → ℝ} {w : Fin n → ℝ} {b : ℝ} :
    heuristicBeta y x w b = 1 ↔ x ∈ hyperplane w b :=
  heuristicBeta_eq_one_iff_of_ne_zero hy.ne_zero

/-- `1 < heuristicBeta y x w b` holds iff `0 < y * hyperplaneScore w b x` (`x` lies strictly on
the correct side of the hyperplane). -/
theorem one_lt_heuristicBeta_iff {n : ℕ} {y : ℝ} {x : Fin n → ℝ} {w : Fin n → ℝ} {b : ℝ} :
    1 < heuristicBeta y x w b ↔ 0 < y * hyperplaneScore w b x := by
  rw [heuristicBeta_def, posPart_def, lt_max_iff]
  exact ⟨fun h ↦ h.elim (by intro; linarith) (by intro; linarith), fun h ↦ Or.inl (by linarith)⟩

/-- `1 ≤ heuristicBeta y x w b` holds iff `0 ≤ y * hyperplaneScore w b x`. -/
theorem one_le_heuristicBeta_iff {n : ℕ} {y : ℝ} {x : Fin n → ℝ} {w : Fin n → ℝ} {b : ℝ} :
    1 ≤ heuristicBeta y x w b ↔ 0 ≤ y * hyperplaneScore w b x := by
  rw [heuristicBeta_def, posPart_def, le_max_iff]
  exact ⟨fun h ↦ h.elim (by intro; linarith) (by intro; linarith), fun h ↦ Or.inl (by linarith)⟩

/-- `heuristicBeta y x w b ≤ 1` holds iff `y * hyperplaneScore w b x ≤ 0`. -/
theorem heuristicBeta_le_one_iff {n : ℕ} {y : ℝ} {x : Fin n → ℝ} {w : Fin n → ℝ} {b : ℝ} :
    heuristicBeta y x w b ≤ 1 ↔ y * hyperplaneScore w b x ≤ 0 := by
  rw [← not_lt, one_lt_heuristicBeta_iff, not_lt]

/-- `heuristicBeta y x w b < 1` holds iff `y * hyperplaneScore w b x < 0`. -/
theorem heuristicBeta_lt_one_iff {n : ℕ} {y : ℝ} {x : Fin n → ℝ} {w : Fin n → ℝ} {b : ℝ} :
    heuristicBeta y x w b < 1 ↔ y * hyperplaneScore w b x < 0 := by
  rw [← not_le, one_le_heuristicBeta_iff, not_le]

/-- Whenever `x` lies on the wrong side (or boundary) of the hyperplane
(`y * hyperplaneScore w b x ≤ 0`), `heuristicBeta y x w b` belongs to `[0, 1]`. -/
theorem heuristicBeta_mem_Icc_of_misclassified {n : ℕ} {y : ℝ} {x : Fin n → ℝ}
    {w : Fin n → ℝ} {b : ℝ} (hmis : y * hyperplaneScore w b x ≤ 0) :
    heuristicBeta y x w b ∈ Set.Icc 0 1 :=
  ⟨heuristicBeta_nonneg y x w b, heuristicBeta_le_one_iff.mpr hmis⟩

/-- `heuristicBeta y x w b ∈ (0, 1]` holds iff `y * hyperplaneScore w b x ∈ (-1, 0]` (wrong side
or boundary, yet within unit signed margin of the hyperplane). -/
theorem heuristicBeta_mem_Ioc_iff {n : ℕ} {y : ℝ} {x : Fin n → ℝ} {w : Fin n → ℝ} {b : ℝ} :
    heuristicBeta y x w b ∈ Set.Ioc 0 1 ↔ y * hyperplaneScore w b x ∈ Set.Ioc (-1) 0 := by
  rw [Set.mem_Ioc, Set.mem_Ioc, heuristicBeta_pos_iff, heuristicBeta_le_one_iff]

/-- Monotonicity of `heuristicBeta` with respect to the signed hyperplane score
`y * hyperplaneScore w b x`. -/
theorem heuristicBeta_mono_margin {n : ℕ} {y₁ y₂ : ℝ} {x₁ x₂ : Fin n → ℝ}
    {w₁ w₂ : Fin n → ℝ} {b₁ b₂ : ℝ}
    (h : y₁ * hyperplaneScore w₁ b₁ x₁ ≤ y₂ * hyperplaneScore w₂ b₂ x₂) :
    heuristicBeta y₁ x₁ w₁ b₁ ≤ heuristicBeta y₂ x₂ w₂ b₂ := by
  rw [heuristicBeta_def, heuristicBeta_def]; exact monotone_posPart (by linarith)

/-- Joint convexity of `heuristicBeta y x w b` in the hyperplane parameters `(w, b)`. -/
theorem convexOn_heuristicBeta {n : ℕ} (y : ℝ) (x : Fin n → ℝ) :
    ConvexOn ℝ Set.univ (fun wb : (Fin n → ℝ) × ℝ ↦ heuristicBeta y x wb.1 wb.2) := by
  simp_rw [heuristicBeta_eq_hingeLoss_neg]; exact convexOn_hingeLoss (-y) x

/-- Joint continuity of `heuristicBeta y x w b` in the hyperplane parameters `(w, b)`. -/
theorem continuous_heuristicBeta {n : ℕ} (y : ℝ) (x : Fin n → ℝ) :
    Continuous (fun wb : (Fin n → ℝ) × ℝ ↦ heuristicBeta y x wb.1 wb.2) := by
  simp_rw [heuristicBeta_eq_hingeLoss_neg]; exact continuous_hingeLoss (-y) x

/-- Normalized adversarial hyperplane weight `β_i / ∑ i', β_{i'}` for ensemble index `i : Fin k`. -/
noncomputable def heuristicTildeBeta {k n : ℕ} (y : ℝ) (x : Fin n → ℝ)
    (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) (i : Fin k) : ℝ :=
  heuristicBeta y x (w i) (b i) / ∑ i' : Fin k, heuristicBeta y x (w i') (b i')

/-- Definitional unfolding of `heuristicTildeBeta`. -/
theorem heuristicTildeBeta_def {k n : ℕ} (y : ℝ) (x : Fin n → ℝ)
    (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) (i : Fin k) :
    heuristicTildeBeta y x w b i =
      heuristicBeta y x (w i) (b i) / ∑ i' : Fin k, heuristicBeta y x (w i') (b i') := by rfl

/-- `heuristicTildeBeta` is always nonnegative. -/
theorem heuristicTildeBeta_nonneg {k n : ℕ} (y : ℝ) (x : Fin n → ℝ)
    (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) (i : Fin k) :
    0 ≤ heuristicTildeBeta y x w b i :=
  div_nonneg (heuristicBeta_nonneg y x (w i) (b i))
    (Finset.sum_nonneg fun i' _ ↦ heuristicBeta_nonneg y x (w i') (b i'))

/-- `heuristicTildeBeta` never exceeds `1`. -/
theorem heuristicTildeBeta_le_one {k n : ℕ} (y : ℝ) (x : Fin n → ℝ)
    (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) (i : Fin k) :
    heuristicTildeBeta y x w b i ≤ 1 := by
  rw [heuristicTildeBeta_def]
  have hsum_nn : 0 ≤ ∑ i' : Fin k, heuristicBeta y x (w i') (b i') :=
    Finset.sum_nonneg fun i' _ ↦ heuristicBeta_nonneg y x (w i') (b i')
  rcases hsum_nn.eq_or_lt with hzero | hpos
  · rw [← hzero, div_zero]; exact zero_le_one
  · exact (div_le_one hpos).mpr <|
      Finset.single_le_sum (fun i' _ ↦ heuristicBeta_nonneg y x (w i') (b i')) (Finset.mem_univ i)

/-- Every normalized weight `heuristicTildeBeta y x w b i` lies in `[0, 1]`. -/
theorem heuristicTildeBeta_mem_Icc {k n : ℕ} (y : ℝ) (x : Fin n → ℝ)
    (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) (i : Fin k) :
    heuristicTildeBeta y x w b i ∈ Set.Icc 0 1 :=
  ⟨heuristicTildeBeta_nonneg y x w b i, heuristicTildeBeta_le_one y x w b i⟩

/-- `0 < heuristicTildeBeta y x w b i` holds iff `0 < heuristicBeta y x (w i) (b i)`. -/
theorem heuristicTildeBeta_pos_iff {k n : ℕ} {y : ℝ} {x : Fin n → ℝ}
    {w : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {i : Fin k} :
    0 < heuristicTildeBeta y x w b i ↔ 0 < heuristicBeta y x (w i) (b i) := by
  rw [heuristicTildeBeta_def]; refine ⟨fun h ↦ ?_, fun h ↦ div_pos h ?_⟩
  · by_contra hle
    rw [le_antisymm (not_lt.mp hle) (heuristicBeta_nonneg y x (w i) (b i)), zero_div] at h
    exact lt_irrefl 0 h
  · exact lt_of_lt_of_le h <|
      Finset.single_le_sum (fun i' _ ↦ heuristicBeta_nonneg y x (w i') (b i')) (Finset.mem_univ i)

/-- `heuristicTildeBeta y x w b i = 0` holds iff `heuristicBeta y x (w i) (b i) = 0`. -/
theorem heuristicTildeBeta_eq_zero_iff {k n : ℕ} {y : ℝ} {x : Fin n → ℝ}
    {w : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {i : Fin k} :
    heuristicTildeBeta y x w b i = 0 ↔ heuristicBeta y x (w i) (b i) = 0 := by
  rw [← not_iff_not, ← ne_eq, ← ne_eq, ← (heuristicTildeBeta_nonneg y x w b i).lt_iff_ne',
    ← (heuristicBeta_nonneg y x (w i) (b i)).lt_iff_ne']
  exact heuristicTildeBeta_pos_iff

/-- Whenever at least one hyperplane has strictly positive weight `heuristicBeta`, the normalized
weights `heuristicTildeBeta` sum to `1`. -/
theorem sum_heuristicTildeBeta_eq_one {k n : ℕ} {y : ℝ} {x : Fin n → ℝ}
    {w : Fin k → Fin n → ℝ} {b : Fin k → ℝ}
    (hpos : ∃ i : Fin k, 0 < heuristicBeta y x (w i) (b i)) :
    ∑ i : Fin k, heuristicTildeBeta y x w b i = 1 := by
  obtain ⟨i₀, hi₀⟩ := hpos
  have hsum_pos : 0 < ∑ i' : Fin k, heuristicBeta y x (w i') (b i') := lt_of_lt_of_le hi₀ <|
    Finset.single_le_sum (fun i' _ ↦ heuristicBeta_nonneg y x (w i') (b i')) (Finset.mem_univ i₀)
  simp_rw [heuristicTildeBeta_def, ← Finset.sum_div]; exact div_self hsum_pos.ne'

/-- When all unnormalized weights `heuristicBeta` vanish, the normalized weights sum to `0`. -/
theorem sum_heuristicTildeBeta_eq_zero_of_forall_eq_zero {k n : ℕ} {y : ℝ} {x : Fin n → ℝ}
    {w : Fin k → Fin n → ℝ} {b : Fin k → ℝ}
    (hz : ∀ i : Fin k, heuristicBeta y x (w i) (b i) = 0) :
    ∑ i : Fin k, heuristicTildeBeta y x w b i = 0 :=
  Finset.sum_eq_zero fun i _ ↦ heuristicTildeBeta_eq_zero_iff.mpr (hz i)

/-! ### Heuristic adversarial direction and perturbation -/

/-- Weighted average `∑ i : Fin k, heuristicTildeBeta y x w b i • w i` of the ensemble hyperplane
normal vectors. -/
noncomputable def heuristicDirection {k n : ℕ} (y : ℝ) (x : Fin n → ℝ)
    (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) : Fin n → ℝ :=
  ∑ i : Fin k, heuristicTildeBeta y x w b i • w i

/-- Definitional unfolding of `heuristicDirection`. -/
theorem heuristicDirection_def {k n : ℕ} (y : ℝ) (x : Fin n → ℝ)
    (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) :
    heuristicDirection y x w b = ∑ i : Fin k, heuristicTildeBeta y x w b i • w i := by rfl

/-- Coordinatewise evaluation of `heuristicDirection`. -/
@[simp, grind =]
theorem heuristicDirection_apply {k n : ℕ} (y : ℝ) (x : Fin n → ℝ)
    (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) (l : Fin n) :
    heuristicDirection y x w b l = ∑ i : Fin k, heuristicTildeBeta y x w b i * w i l := by
  simp [heuristicDirection_def]

/-- Factorization of `heuristicDirection` through the unnormalized sum
`∑ i : Fin k, heuristicBeta y x (w i) (b i) • w i`. -/
theorem heuristicDirection_eq_inv_sum_smul {k n : ℕ} (y : ℝ) (x : Fin n → ℝ)
    (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) :
    heuristicDirection y x w b =
      (∑ i' : Fin k, heuristicBeta y x (w i') (b i'))⁻¹ •
        ∑ i : Fin k, heuristicBeta y x (w i) (b i) • w i := by
  rw [heuristicDirection_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [heuristicTildeBeta_def, div_eq_inv_mul, mul_smul]

/-- Whenever at least one hyperplane has strictly positive weight `heuristicBeta`,
`heuristicDirection y x w b` lies in the convex hull of the ensemble normal vectors. -/
theorem heuristicDirection_mem_convexHull {k n : ℕ} {y : ℝ} {x : Fin n → ℝ}
    {w : Fin k → Fin n → ℝ} {b : Fin k → ℝ}
    (hpos : ∃ i : Fin k, 0 < heuristicBeta y x (w i) (b i)) :
    heuristicDirection y x w b ∈ convexHull ℝ (Set.range w) :=
  (convex_convexHull ℝ (Set.range w)).sum_mem (fun i _ ↦ heuristicTildeBeta_nonneg y x w b i)
    (sum_heuristicTildeBeta_eq_one hpos) (fun i _ ↦ subset_convexHull ℝ (Set.range w) ⟨i, rfl⟩)

/-- `heuristicDirection y x w b = 0` holds iff the unnormalized weighted sum
`∑ i : Fin k, heuristicBeta y x (w i) (b i) • w i` vanishes. -/
theorem heuristicDirection_eq_zero_iff {k n : ℕ} {y : ℝ} {x : Fin n → ℝ}
    {w : Fin k → Fin n → ℝ} {b : Fin k → ℝ} :
    heuristicDirection y x w b = 0 ↔ ∑ i : Fin k, heuristicBeta y x (w i) (b i) • w i = 0 := by
  rw [heuristicDirection_eq_inv_sum_smul]
  set S := ∑ i' : Fin k, heuristicBeta y x (w i') (b i')
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i' _ ↦ heuristicBeta_nonneg y x (w i') (b i')
  rcases hS_nn.eq_or_lt with hS0 | hS_pos
  · have hall : ∀ i : Fin k, heuristicBeta y x (w i) (b i) = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
        heuristicBeta_nonneg y x (w i') (b i')).mp hS0.symm i (Finset.mem_univ i)
    simp [hall]
  · exact smul_eq_zero_iff_right (inv_ne_zero hS_pos.ne')

/-- `heuristicDirection y x w b ≠ 0` holds iff the unnormalized weighted sum
`∑ i : Fin k, heuristicBeta y x (w i) (b i) • w i` is nonzero. -/
theorem heuristicDirection_ne_zero_iff {k n : ℕ} {y : ℝ} {x : Fin n → ℝ}
    {w : Fin k → Fin n → ℝ} {b : Fin k → ℝ} :
    heuristicDirection y x w b ≠ 0 ↔ ∑ i : Fin k, heuristicBeta y x (w i) (b i) • w i ≠ 0 :=
  not_congr heuristicDirection_eq_zero_iff

/-- Heuristic adversarial perturbation `(r / N (heuristicDirection y x w b)) • heuristicDirection`
normalized to radius `r` under seminorm `N`. -/
noncomputable def heuristicPerturbation {k n : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) (r y : ℝ)
    (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) : Fin n → ℝ :=
  (r / N (heuristicDirection y x w b)) • heuristicDirection y x w b

/-- Definitional unfolding of `heuristicPerturbation`. -/
theorem heuristicPerturbation_def {k n : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) (r y : ℝ)
    (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) :
    heuristicPerturbation N r y x w b =
      (r / N (heuristicDirection y x w b)) • heuristicDirection y x w b := by rfl

/-- Scale invariance of normalization: `heuristicPerturbation` is unchanged when normalized weights
`heuristicTildeBeta` are replaced directly by unnormalized weights `heuristicBeta`. -/
theorem heuristicPerturbation_eq_of_unnormalized {k n : ℕ} (N : Seminorm ℝ (Fin n → ℝ))
    (r y : ℝ) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) :
    heuristicPerturbation N r y x w b =
      (r / N (∑ i : Fin k, heuristicBeta y x (w i) (b i) • w i)) •
        ∑ i : Fin k, heuristicBeta y x (w i) (b i) • w i := by
  rw [heuristicPerturbation_def, heuristicDirection_eq_inv_sum_smul]
  set S := ∑ i' : Fin k, heuristicBeta y x (w i') (b i')
  set u := ∑ i : Fin k, heuristicBeta y x (w i) (b i) • w i
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i' _ ↦ heuristicBeta_nonneg y x (w i') (b i')
  rcases hS_nn.eq_or_lt with hS0 | hS_pos
  · have hall : ∀ i : Fin k, heuristicBeta y x (w i) (b i) = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
        heuristicBeta_nonneg y x (w i') (b i')).mp hS0.symm i (Finset.mem_univ i)
    have hu0 : u = 0 := by simp [u, hall]
    simp [hu0]
  · rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hS_pos.le), smul_smul]
    rcases eq_or_ne (N u) 0 with hNu0 | hNu
    · simp [hNu0]
    · congr 1; field_simp [hS_pos.ne', hNu]

/-- `heuristicPerturbation N r y x w b` belongs to `uncertaintySet N r` for every `0 ≤ r`
(unconditionally, including the degenerate case `N (heuristicDirection y x w b) = 0`). -/
theorem heuristicPerturbation_mem_uncertaintySet {k n : ℕ} (N : Seminorm ℝ (Fin n → ℝ))
    {r : ℝ} (hr : 0 ≤ r) (y : ℝ) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) :
    heuristicPerturbation N r y x w b ∈ uncertaintySet N r := by
  rw [mem_uncertaintySet, heuristicPerturbation_def, map_smul_eq_mul]
  rcases (apply_nonneg N (heuristicDirection y x w b)).eq_or_lt with h0 | hpos
  · simp [← h0, hr]
  · rw [Real.norm_of_nonneg (div_nonneg hr hpos.le), div_mul_cancel₀ r hpos.ne']

/-- Whenever `0 ≤ r` and `N (heuristicDirection y x w b) ≠ 0`, `heuristicPerturbation` lies on the
boundary sphere `N (heuristicPerturbation N r y x w b) = r`. -/
theorem seminorm_heuristicPerturbation_eq_of_map_ne_zero {k n : ℕ} (N : Seminorm ℝ (Fin n → ℝ))
    {r : ℝ} (hr : 0 ≤ r) {y : ℝ} {x : Fin n → ℝ} {w : Fin k → Fin n → ℝ} {b : Fin k → ℝ}
    (hd : N (heuristicDirection y x w b) ≠ 0) :
    N (heuristicPerturbation N r y x w b) = r := by
  rw [heuristicPerturbation_def, map_smul_eq_mul]
  rw [Real.norm_of_nonneg (div_nonneg hr ((apply_nonneg N _).lt_of_ne' hd).le),
    div_mul_cancel₀ r hd]

/-- Under `[IsDefinite N]`, `0 ≤ r`, and `heuristicDirection y x w b ≠ 0`, the heuristic
perturbation has exact seminorm `r`. -/
theorem seminorm_heuristicPerturbation_eq {k n : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) [IsDefinite N]
    {r : ℝ} (hr : 0 ≤ r) {y : ℝ} {x : Fin n → ℝ} {w : Fin k → Fin n → ℝ} {b : Fin k → ℝ}
    (hd : heuristicDirection y x w b ≠ 0) :
    N (heuristicPerturbation N r y x w b) = r :=
  seminorm_heuristicPerturbation_eq_of_map_ne_zero N hr ((seminorm_pos_iff N).mpr hd).ne'

/-- At zero uncertainty radius `r = 0`, `heuristicPerturbation` vanishes identically. -/
theorem seminorm_heuristicPerturbation_zero_radius {k n : ℕ} (N : Seminorm ℝ (Fin n → ℝ))
    {r : ℝ} (hr : r = 0) (y : ℝ) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) :
    heuristicPerturbation N r y x w b = 0 := by
  subst hr; simp [heuristicPerturbation_def]

/-- Simp specialization `heuristicPerturbation N 0 y x w b = 0`. -/
@[simp]
theorem heuristicPerturbation_zero_radius {k n : ℕ} (N : Seminorm ℝ (Fin n → ℝ))
    (y : ℝ) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) :
    heuristicPerturbation N 0 y x w b = 0 :=
  seminorm_heuristicPerturbation_zero_radius N rfl y x w b

/-- When `heuristicDirection y x w b = 0`, `heuristicPerturbation` vanishes. -/
theorem heuristicPerturbation_of_direction_eq_zero {k n : ℕ} (N : Seminorm ℝ (Fin n → ℝ))
    (r : ℝ) {y : ℝ} {x : Fin n → ℝ} {w : Fin k → Fin n → ℝ} {b : Fin k → ℝ}
    (hd : heuristicDirection y x w b = 0) :
    heuristicPerturbation N r y x w b = 0 := by
  rw [heuristicPerturbation_def, hd, smul_zero]

/-- Positive homogeneity of `heuristicPerturbation` with respect to the uncertainty radius `r`. -/
theorem heuristicPerturbation_mul_radius {k n : ℕ} (N : Seminorm ℝ (Fin n → ℝ))
    (c r y : ℝ) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) :
    heuristicPerturbation N (c * r) y x w b = c • heuristicPerturbation N r y x w b := by
  rw [heuristicPerturbation_def, heuristicPerturbation_def, mul_div_assoc, mul_smul]

/-- Perturbed hyperplane score at `x + heuristicPerturbation N r y x w b`. -/
theorem hyperplaneScore_add_heuristicPerturbation {k n : ℕ} (N : Seminorm ℝ (Fin n → ℝ))
    (r y : ℝ) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) (i : Fin k) :
    hyperplaneScore (w i) (b i) (x + heuristicPerturbation N r y x w b) =
      hyperplaneScore (w i) (b i) x + (r / N (heuristicDirection y x w b)) *
        dotProduct (w i) (heuristicDirection y x w b) := by
  rw [hyperplaneScore_add_right, heuristicPerturbation_def, dotProduct_smul, smul_eq_mul]

/-! ### Worked two-hyperplane 2D benchmark -/

/-- Normal vectors `w_1 = (-1, 1)` and `w_2 = (1, 1)` for the worked 2D two-hyperplane instance. -/
def ex5W : Fin 2 → Fin 2 → ℝ := ![![-1, 1], ![1, 1]]

/-- Definitional unfolding of `ex5W`. -/
theorem ex5W_def : ex5W = ![![-1, 1], ![1, 1]] := by rfl

/-- Intercepts `b_1 = 0` and `b_2 = -2` for the worked 2D two-hyperplane instance. -/
def ex5B : Fin 2 → ℝ := ![0, -2]

/-- Definitional unfolding of `ex5B`. -/
theorem ex5B_def : ex5B = ![0, -2] := by rfl

/-- Clean feature vector `x = (3 / 5, 1 / 2)` for the worked 2D two-hyperplane instance. -/
noncomputable def ex5X : Fin 2 → ℝ := ![3 / 5, 1 / 2]

/-- Definitional unfolding of `ex5X`. -/
theorem ex5X_def : ex5X = ![3 / 5, 1 / 2] := by rfl

/-- True binary class label `y = -1` for the worked 2D two-hyperplane instance. -/
def ex5Y : ℝ := -1

/-- Definitional unfolding of `ex5Y`. -/
theorem ex5Y_def : ex5Y = -1 := by rfl

/-- `ex5Y = -1` is a valid binary label in `{-1, 1}`. -/
theorem isBinaryLabel_ex5Y : IsBinaryLabel ex5Y := isBinaryLabel_iff.mpr (Or.inr ex5Y_def)

/-- Unit-radius Euclidean heuristic adversarial perturbation for `(ex5X, ex5Y)` against
`(ex5W, ex5B)`. -/
noncomputable def ex5Delta : Fin 2 → ℝ :=
  heuristicPerturbation (lpSeminorm 2 2) 1 ex5Y ex5X ex5W ex5B

/-- Definitional unfolding of `ex5Delta`. -/
theorem ex5Delta_def :
    ex5Delta = heuristicPerturbation (lpSeminorm 2 2) 1 ex5Y ex5X ex5W ex5B := by rfl

/-- Exact clean hyperplane scores `-1 / 10` and `-9 / 10` at `ex5X`. -/
theorem ex5_clean_hyperplaneScore :
    hyperplaneScore (ex5W 0) (ex5B 0) ex5X = -1 / 10 ∧
      hyperplaneScore (ex5W 1) (ex5B 1) ex5X = -9 / 10 := by
  rw [hyperplaneScore_def, hyperplaneScore_def, ex5W_def, ex5B_def, ex5X_def]
  simp [dotProduct, Fin.sum_univ_two]; norm_num

/-- Both hyperplanes classify the unperturbed point `ex5X` with its true label `ex5Y = -1`. -/
theorem ex5_clean_hyperplanePredict :
    hyperplanePredict (ex5W 0) (ex5B 0) ex5X = -1 ∧
      hyperplanePredict (ex5W 1) (ex5B 1) ex5X = -1 := by
  obtain ⟨hs0, hs1⟩ := ex5_clean_hyperplaneScore
  rw [hyperplanePredict_def, hyperplanePredict_def, hs0, hs1]
  exact ⟨binarySign_of_neg (by norm_num), binarySign_of_neg (by norm_num)⟩

/-- Unnormalized adversarial hyperplane weights `β_1 = 11 / 10` and `β_2 = 19 / 10` at `ex5X`. -/
theorem ex5_heuristicBeta :
    heuristicBeta ex5Y ex5X (ex5W 0) (ex5B 0) = 11 / 10 ∧
      heuristicBeta ex5Y ex5X (ex5W 1) (ex5B 1) = 19 / 10 := by
  obtain ⟨hs0, hs1⟩ := ex5_clean_hyperplaneScore
  rw [heuristicBeta_def, heuristicBeta_def, hs0, hs1, ex5Y_def]
  exact ⟨(posPart_of_nonneg (by norm_num)).trans (by norm_num),
    (posPart_of_nonneg (by norm_num)).trans (by norm_num)⟩

/-- Normalized adversarial hyperplane weights `β̃_1 = 11 / 30` and `β̃_2 = 19 / 30` at `ex5X`. -/
theorem ex5_heuristicTildeBeta :
    heuristicTildeBeta ex5Y ex5X ex5W ex5B 0 = 11 / 30 ∧
      heuristicTildeBeta ex5Y ex5X ex5W ex5B 1 = 19 / 30 := by
  obtain ⟨hb0, hb1⟩ := ex5_heuristicBeta
  rw [heuristicTildeBeta_def, heuristicTildeBeta_def, Fin.sum_univ_two, hb0, hb1]; norm_num

/-- Weighted normal direction `heuristicDirection ex5Y ex5X ex5W ex5B = ![4 / 15, 1]`. -/
theorem ex5_heuristicDirection :
    heuristicDirection ex5Y ex5X ex5W ex5B = ![4 / 15, 1] := by
  obtain ⟨ht0, ht1⟩ := ex5_heuristicTildeBeta
  ext l; rw [heuristicDirection_apply, Fin.sum_univ_two, ht0, ht1]
  fin_cases l <;> simp [ex5W_def] <;> norm_num

/-- Euclidean norm `lpSeminorm 2 2 (heuristicDirection ex5Y ex5X ex5W ex5B)` equals
`Real.sqrt ((4 / 15 : ℝ) ^ 2 + 1)`. -/
theorem lpSeminorm_ex5_heuristicDirection :
    lpSeminorm 2 2 (heuristicDirection ex5Y ex5X ex5W ex5B) =
      Real.sqrt ((4 / 15 : ℝ) ^ 2 + 1) := by
  rw [ex5_heuristicDirection, ← Real.sqrt_sq (apply_nonneg (lpSeminorm 2 2) _),
    lpSeminorm_two_sq, Fin.sum_univ_two]; simp

/-- Closed-form vector expression
`ex5Delta = (1 / Real.sqrt ((4 / 15 : ℝ) ^ 2 + 1)) • ![4 / 15, 1]`. -/
theorem ex5Delta_eq :
    ex5Delta = (1 / Real.sqrt ((4 / 15 : ℝ) ^ 2 + 1)) • ![4 / 15, 1] := by
  rw [ex5Delta_def, heuristicPerturbation_def, lpSeminorm_ex5_heuristicDirection,
    ex5_heuristicDirection]

/-- `ex5Delta` has exact Euclidean norm `1` and belongs to `uncertaintySet (lpSeminorm 2 2) 1`. -/
theorem lpSeminorm_ex5Delta :
    lpSeminorm 2 2 ex5Delta = 1 ∧ ex5Delta ∈ uncertaintySet (lpSeminorm 2 2) 1 := by
  have hd_ne : heuristicDirection ex5Y ex5X ex5W ex5B ≠ 0 := by
    rw [ex5_heuristicDirection]; intro h; have h1 := congr_fun h 1; simp at h1
  exact ⟨ex5Delta_def ▸ seminorm_heuristicPerturbation_eq (lpSeminorm 2 2) zero_le_one hd_ne,
    ex5Delta_def ▸ heuristicPerturbation_mem_uncertaintySet (lpSeminorm 2 2) zero_le_one _ _ _ _⟩

/-- Both hyperplanes evaluate to strictly positive affine scores at the perturbed point
`ex5X + ex5Delta`. -/
theorem ex5_perturbed_hyperplaneScore_pos :
    ∀ i : Fin 2, 0 < hyperplaneScore (ex5W i) (ex5B i) (ex5X + ex5Delta) := by
  obtain ⟨hs0, hs1⟩ := ex5_clean_hyperplaneScore
  set s : ℝ := Real.sqrt ((4 / 15 : ℝ) ^ 2 + 1) with hs_def
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_lt : s < 11 / 10 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h15s_pos : 0 < 15 * s := by positivity
  intro i; fin_cases i
  · change 0 < hyperplaneScore (ex5W 0) (ex5B 0) (ex5X + ex5Delta)
    rw [hyperplaneScore_add_right, hs0, ex5Delta_eq, ← hs_def, dotProduct_smul, smul_eq_mul]
    have hdot : dotProduct (ex5W 0) ![(4 / 15 : ℝ), 1] = 11 / 15 := by
      simp [ex5W_def, dotProduct, Fin.sum_univ_two]; norm_num
    have hgt : 1 / 10 < (1 / s) * (11 / 15) := by
      rw [one_div_mul_eq_div, div_div, lt_div_iff₀ h15s_pos]; linarith
    rw [hdot]; linarith
  · change 0 < hyperplaneScore (ex5W 1) (ex5B 1) (ex5X + ex5Delta)
    rw [hyperplaneScore_add_right, hs1, ex5Delta_eq, ← hs_def, dotProduct_smul, smul_eq_mul]
    have hdot : dotProduct (ex5W 1) ![(4 / 15 : ℝ), 1] = 19 / 15 := by
      simp [ex5W_def, dotProduct, Fin.sum_univ_two]; norm_num
    have hgt : 9 / 10 < (1 / s) * (19 / 15) := by
      rw [one_div_mul_eq_div, div_div, lt_div_iff₀ h15s_pos]; linarith
    rw [hdot]; linarith

/-- Strict adversarial fooling: `ex5X + ex5Delta` has strictly negative signed margin
`ex5Y * hyperplaneScore (ex5W i) (ex5B i) (ex5X + ex5Delta) < 0` on both hyperplanes. -/
theorem ex5_perturbed_strict_fooling :
    ∀ i : Fin 2, ex5Y * hyperplaneScore (ex5W i) (ex5B i) (ex5X + ex5Delta) < 0 := fun i ↦ by
  have hpos := ex5_perturbed_hyperplaneScore_pos i; rw [ex5Y_def]; linarith

/-- Both hyperplanes classify the perturbed point `ex5X + ex5Delta` with opposite label `1`. -/
theorem ex5_perturbed_hyperplanePredict :
    ∀ i : Fin 2, hyperplanePredict (ex5W i) (ex5B i) (ex5X + ex5Delta) = 1 := fun i ↦ by
  rw [hyperplanePredict_def]; exact binarySign_of_nonneg (ex5_perturbed_hyperplaneScore_pos i).le

/-! ### Feature standardization and attacked test-set empirical accuracy -/

/-- Empirical sample mean `(∑ j : Fin m, u j) / m` of a one-dimensional attribute vector `u`. -/
noncomputable def empiricalMean {m : ℕ} (u : Fin m → ℝ) : ℝ := (∑ j : Fin m, u j) / m

/-- Definitional unfolding of `empiricalMean`. -/
theorem empiricalMean_def {m : ℕ} (u : Fin m → ℝ) :
    empiricalMean u = (∑ j : Fin m, u j) / m := by rfl

/-- Empirical sample variance `(∑ j : Fin m, (u j - empiricalMean u) ^ 2) / m`. -/
noncomputable def empiricalVariance {m : ℕ} (u : Fin m → ℝ) : ℝ :=
  (∑ j : Fin m, (u j - empiricalMean u) ^ 2) / m

/-- Definitional unfolding of `empiricalVariance`. -/
theorem empiricalVariance_def {m : ℕ} (u : Fin m → ℝ) :
    empiricalVariance u = (∑ j : Fin m, (u j - empiricalMean u) ^ 2) / m := by rfl

/-- Empirical sample standard deviation `Real.sqrt (empiricalVariance u)`. -/
noncomputable def empiricalStd {m : ℕ} (u : Fin m → ℝ) : ℝ := Real.sqrt (empiricalVariance u)

/-- Definitional unfolding of `empiricalStd`. -/
theorem empiricalStd_def {m : ℕ} (u : Fin m → ℝ) :
    empiricalStd u = Real.sqrt (empiricalVariance u) := by rfl

/-- Columnwise feature standardization subtracting each feature's empirical mean and dividing by
its empirical standard deviation across the `m` samples. -/
noncomputable def standardizeDataset {m n : ℕ} (x : Fin m → Fin n → ℝ) : Fin m → Fin n → ℝ :=
  fun j l ↦ (x j l - empiricalMean (fun j' ↦ x j' l)) / empiricalStd (fun j' ↦ x j' l)

/-- Definitional unfolding of `standardizeDataset`. -/
theorem standardizeDataset_def {m n : ℕ} (x : Fin m → Fin n → ℝ) :
    standardizeDataset x =
      fun j l ↦ (x j l - empiricalMean (fun j' ↦ x j' l)) / empiricalStd (fun j' ↦ x j' l) := by rfl

/-- Coordinate evaluation of `standardizeDataset`. -/
@[simp, grind =]
theorem standardizeDataset_apply {m n : ℕ} (x : Fin m → Fin n → ℝ) (j : Fin m) (l : Fin n) :
    standardizeDataset x j l =
      (x j l - empiricalMean (fun j' ↦ x j' l)) / empiricalStd (fun j' ↦ x j' l) := by rfl

/-- On a nonempty sample (`[NeZero m]`), the empirical mean of a constant vector `c` is `c`. -/
theorem empiricalMean_const {m : ℕ} [NeZero m] (c : ℝ) :
    empiricalMean (fun _ : Fin m ↦ c) = c := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [empiricalMean_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ c hm]

/-- Additivity of `empiricalMean`. -/
theorem empiricalMean_add {m : ℕ} (u v : Fin m → ℝ) :
    empiricalMean (u + v) = empiricalMean u + empiricalMean v := by
  simp [empiricalMean_def, Finset.sum_add_distrib, add_div]

/-- Division of a vector by a constant scales `empiricalMean` by the same constant. -/
theorem empiricalMean_div_const {m : ℕ} (u : Fin m → ℝ) (c : ℝ) :
    empiricalMean (fun j ↦ u j / c) = empiricalMean u / c := by
  rw [empiricalMean_def, empiricalMean_def, ← Finset.sum_div, div_right_comm]

/-- On a nonempty sample (`[NeZero m]`), centered entries `u j - empiricalMean u` sum to zero. -/
theorem sum_sub_empiricalMean_eq_zero {m : ℕ} [NeZero m] (u : Fin m → ℝ) :
    ∑ j : Fin m, (u j - empiricalMean u) = 0 := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    empiricalMean_def, mul_div_cancel₀ _ hm, sub_self]

/-- `empiricalVariance u` is always nonnegative. -/
theorem empiricalVariance_nonneg {m : ℕ} (u : Fin m → ℝ) : 0 ≤ empiricalVariance u :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg m)

/-- `empiricalStd u` is always nonnegative. -/
theorem empiricalStd_nonneg {m : ℕ} (u : Fin m → ℝ) : 0 ≤ empiricalStd u := Real.sqrt_nonneg _

/-- Squaring `empiricalStd u` recovers `empiricalVariance u`. -/
@[simp]
theorem empiricalStd_sq {m : ℕ} (u : Fin m → ℝ) :
    empiricalStd u ^ 2 = empiricalVariance u := Real.sq_sqrt (empiricalVariance_nonneg u)

/-- `0 < empiricalStd u` holds iff `0 < empiricalVariance u`. -/
theorem empiricalStd_pos_iff {m : ℕ} {u : Fin m → ℝ} :
    0 < empiricalStd u ↔ 0 < empiricalVariance u := Real.sqrt_pos

/-- On a nonempty sample (`[NeZero m]`), `empiricalVariance u = 0` holds iff `u` is constant
across all sample indices. -/
theorem empiricalVariance_eq_zero_iff {m : ℕ} [NeZero m] {u : Fin m → ℝ} :
    empiricalVariance u = 0 ↔ ∀ j : Fin m, u j = empiricalMean u := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  rw [empiricalVariance_def, div_eq_zero_iff, or_iff_left hm_pos.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)]
  exact ⟨fun h j ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (h j (Finset.mem_univ j))),
    fun h j _ ↦ by rw [h j, sub_self, sq, mul_zero]⟩

/-- For any nonempty dataset (`[NeZero m]`), every standardized feature column has empirical mean
zero. -/
theorem empiricalMean_standardizeDataset_eq_zero {m n : ℕ} [NeZero m]
    (x : Fin m → Fin n → ℝ) (l : Fin n) :
    empiricalMean (fun j ↦ standardizeDataset x j l) = 0 := by
  simp_rw [standardizeDataset_apply]
  rw [empiricalMean_div_const, empiricalMean_def, sum_sub_empiricalMean_eq_zero, zero_div, zero_div]

/-- For any nonempty dataset (`[NeZero m]`), every feature column with strictly positive empirical
variance has standardized empirical variance equal to `1`. -/
theorem empiricalVariance_standardizeDataset_eq_one {m n : ℕ} [NeZero m]
    {x : Fin m → Fin n → ℝ} {l : Fin n}
    (hvar : 0 < empiricalVariance (fun j' ↦ x j' l)) :
    empiricalVariance (fun j ↦ standardizeDataset x j l) = 1 := by
  rw [empiricalVariance_def, empiricalMean_standardizeDataset_eq_zero]
  simp_rw [sub_zero, standardizeDataset_apply, div_pow, empiricalStd_sq]
  rw [← Finset.sum_div, div_right_comm, ← empiricalVariance_def]; exact div_self hvar.ne'

/-- For any nonempty dataset (`[NeZero m]`), every feature column with strictly positive empirical
variance has standardized empirical standard deviation equal to `1`. -/
theorem empiricalStd_standardizeDataset_eq_one {m n : ℕ} [NeZero m]
    {x : Fin m → Fin n → ℝ} {l : Fin n}
    (hvar : 0 < empiricalVariance (fun j' ↦ x j' l)) :
    empiricalStd (fun j ↦ standardizeDataset x j l) = 1 := by
  rw [empiricalStd_def, empiricalVariance_standardizeDataset_eq_one hvar, Real.sqrt_one]

/-- Sample-level adversarial robustness predicate stating that classifier `pred` predicts `y₀` on
every perturbed point `x₀ + δ` with `δ ∈ uncertaintySet N r_a`. -/
def IsAttackRobustAt {n : ℕ} (pred : (Fin n → ℝ) → ℝ) (N : Seminorm ℝ (Fin n → ℝ))
    (r_a : ℝ) (x₀ : Fin n → ℝ) (y₀ : ℝ) : Prop :=
  ∀ δ ∈ uncertaintySet N r_a, pred (x₀ + δ) = y₀

/-- Definitional unfolding of `IsAttackRobustAt`. -/
theorem isAttackRobustAt_def {n : ℕ} (pred : (Fin n → ℝ) → ℝ) (N : Seminorm ℝ (Fin n → ℝ))
    (r_a : ℝ) (x₀ : Fin n → ℝ) (y₀ : ℝ) :
    IsAttackRobustAt pred N r_a x₀ y₀ =
      (∀ δ ∈ uncertaintySet N r_a, pred (x₀ + δ) = y₀) := by rfl

/-- Equivalence characterization for `IsAttackRobustAt`. -/
@[simp, grind =]
theorem isAttackRobustAt_iff {n : ℕ} {pred : (Fin n → ℝ) → ℝ} {N : Seminorm ℝ (Fin n → ℝ)}
    {r_a : ℝ} {x₀ : Fin n → ℝ} {y₀ : ℝ} :
    IsAttackRobustAt pred N r_a x₀ y₀ ↔
      ∀ δ ∈ uncertaintySet N r_a, pred (x₀ + δ) = y₀ := by rfl

/-- For `0 ≤ r_a`, adversarial robustness at `(x₀, y₀)` implies clean correctness `pred x₀ = y₀`. -/
theorem IsAttackRobustAt.predict_eq {n : ℕ} {pred : (Fin n → ℝ) → ℝ}
    {N : Seminorm ℝ (Fin n → ℝ)} {r_a : ℝ} {x₀ : Fin n → ℝ} {y₀ : ℝ}
    (hrob : IsAttackRobustAt pred N r_a x₀ y₀) (hr : 0 ≤ r_a) :
    pred x₀ = y₀ := by simpa using hrob 0 (zero_mem_uncertaintySet N hr)

/-- Antitonicity of `IsAttackRobustAt` in the attack radius `r_a`. -/
theorem IsAttackRobustAt.mono_radius {n : ℕ} {pred : (Fin n → ℝ) → ℝ}
    {N : Seminorm ℝ (Fin n → ℝ)} {r₁ r₂ : ℝ} {x₀ : Fin n → ℝ} {y₀ : ℝ}
    (hr : r₁ ≤ r₂) (hrob : IsAttackRobustAt pred N r₂ x₀ y₀) :
    IsAttackRobustAt pred N r₁ x₀ y₀ :=
  fun δ hδ ↦ hrob δ (uncertaintySet_mono N hr hδ)

/-- Under `[IsDefinite N]`, zero-radius attack robustness coincides with clean correctness
`pred x₀ = y₀`. -/
theorem isAttackRobustAt_zero_iff {n : ℕ} (pred : (Fin n → ℝ) → ℝ)
    (N : Seminorm ℝ (Fin n → ℝ)) [IsDefinite N] (x₀ : Fin n → ℝ) (y₀ : ℝ) :
    IsAttackRobustAt pred N 0 x₀ y₀ ↔ pred x₀ = y₀ := by
  rw [isAttackRobustAt_iff]
  refine ⟨fun h ↦ by simpa using h 0 (zero_mem_uncertaintySet N le_rfl), fun h δ hδ ↦ ?_⟩
  have hδ0 : δ = 0 := (seminorm_eq_zero_iff N).mp
    (le_antisymm (mem_uncertaintySet.mp hδ) (apply_nonneg N δ))
  simpa [hδ0] using h

/-- Attacked test-set empirical accuracy: fraction of samples `(x j, y j)` satisfying
`IsAttackRobustAt pred N r_a (x j) (y j)`. -/
noncomputable def worstCaseAccuracy {m n : ℕ} (pred : (Fin n → ℝ) → ℝ)
    (N : Seminorm ℝ (Fin n → ℝ)) (r_a : ℝ) (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ) : ℝ :=
  ((@Finset.filter (Fin m) (fun j ↦ IsAttackRobustAt pred N r_a (x j) (y j))
    (Classical.decPred _) Finset.univ).card : ℝ) / m

/-- Unfolding of `worstCaseAccuracy` with respect to any `DecidablePred` instance. -/
theorem worstCaseAccuracy_def {m n : ℕ} (pred : (Fin n → ℝ) → ℝ)
    (N : Seminorm ℝ (Fin n → ℝ)) (r_a : ℝ) (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ)
    [DecidablePred fun j : Fin m ↦ IsAttackRobustAt pred N r_a (x j) (y j)] :
    worstCaseAccuracy pred N r_a x y =
      ((Finset.univ.filter fun j : Fin m ↦ IsAttackRobustAt pred N r_a (x j) (y j)).card : ℝ) /
        m :=
  congrArg (fun d ↦ ((@Finset.filter _ _ d Finset.univ).card : ℝ) / m) (Subsingleton.elim _ _)

/-- Unattacked empirical accuracy: fraction of samples `(x j, y j)` with `pred (x j) = y j`. -/
noncomputable def cleanAccuracy {m n : ℕ} (pred : (Fin n → ℝ) → ℝ)
    (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ) : ℝ :=
  ((@Finset.filter (Fin m) (fun j ↦ pred (x j) = y j)
    (Classical.decPred _) Finset.univ).card : ℝ) / m

/-- Unfolding of `cleanAccuracy` with respect to any `DecidablePred` instance. -/
theorem cleanAccuracy_def {m n : ℕ} (pred : (Fin n → ℝ) → ℝ)
    (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ)
    [DecidablePred fun j : Fin m ↦ pred (x j) = y j] :
    cleanAccuracy pred x y =
      ((Finset.univ.filter fun j : Fin m ↦ pred (x j) = y j).card : ℝ) / m :=
  congrArg (fun d ↦ ((@Finset.filter _ _ d Finset.univ).card : ℝ) / m) (Subsingleton.elim _ _)

/-- Under `[IsDefinite N]`, `worstCaseAccuracy` at attack radius `r_a = 0` equals
`cleanAccuracy`. -/
theorem worstCaseAccuracy_zero_eq_cleanAccuracy {m n : ℕ} (pred : (Fin n → ℝ) → ℝ)
    (N : Seminorm ℝ (Fin n → ℝ)) [IsDefinite N] (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ) :
    worstCaseAccuracy pred N 0 x y = cleanAccuracy pred x y := by
  classical
  rw [worstCaseAccuracy_def, cleanAccuracy_def]; congr 3
  exact Finset.filter_congr fun j _ ↦ isAttackRobustAt_zero_iff pred N (x j) (y j)

/-- For any nonnegative attack radius `0 ≤ r_a`, `worstCaseAccuracy` is bounded above by
`cleanAccuracy`. -/
theorem worstCaseAccuracy_le_cleanAccuracy {m n : ℕ} (pred : (Fin n → ℝ) → ℝ)
    (N : Seminorm ℝ (Fin n → ℝ)) {r_a : ℝ} (hr : 0 ≤ r_a)
    (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ) :
    worstCaseAccuracy pred N r_a x y ≤ cleanAccuracy pred x y := by
  classical
  rw [worstCaseAccuracy_def, cleanAccuracy_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m)
  exact_mod_cast Finset.card_le_card fun j hj ↦ by
    rw [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.predict_eq hr⟩

/-- `worstCaseAccuracy` always lies in `[0, 1]`. -/
theorem worstCaseAccuracy_mem_Icc {m n : ℕ} (pred : (Fin n → ℝ) → ℝ)
    (N : Seminorm ℝ (Fin n → ℝ)) (r_a : ℝ) (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ) :
    worstCaseAccuracy pred N r_a x y ∈ Set.Icc 0 1 := by
  classical
  rw [worstCaseAccuracy_def, Set.mem_Icc]
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg m), ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr hm)]
    exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq
      (by rw [Finset.card_univ, Fintype.card_fin])

/-- `cleanAccuracy` always lies in `[0, 1]`. -/
theorem cleanAccuracy_mem_Icc {m n : ℕ} (pred : (Fin n → ℝ) → ℝ)
    (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ) :
    cleanAccuracy pred x y ∈ Set.Icc 0 1 :=
  worstCaseAccuracy_zero_eq_cleanAccuracy pred (lpSeminorm 2 n) x y ▸
    worstCaseAccuracy_mem_Icc pred (lpSeminorm 2 n) 0 x y

/-- `worstCaseAccuracy` is antitone (monotone non-increasing) in the attack radius `r_a`. -/
theorem worstCaseAccuracy_antitone {m n : ℕ} (pred : (Fin n → ℝ) → ℝ)
    (N : Seminorm ℝ (Fin n → ℝ)) (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ) :
    Antitone (fun r_a : ℝ ↦ worstCaseAccuracy pred N r_a x y) := fun _ _ hr ↦ by
  dsimp only
  classical
  rw [worstCaseAccuracy_def, worstCaseAccuracy_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m)
  exact_mod_cast Finset.card_le_card fun j hj ↦ by
    rw [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.mono_radius hr⟩

/-- On a nonempty dataset (`[NeZero m]`), `worstCaseAccuracy = 1` holds iff every sample is
attack-robust at radius `r_a`. -/
theorem worstCaseAccuracy_eq_one_iff {m n : ℕ} [NeZero m] (pred : (Fin n → ℝ) → ℝ)
    (N : Seminorm ℝ (Fin n → ℝ)) (r_a : ℝ) (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ) :
    worstCaseAccuracy pred N r_a x y = 1 ↔
      ∀ j : Fin m, IsAttackRobustAt pred N r_a (x j) (y j) := by
  classical
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  rw [worstCaseAccuracy_def, div_eq_one_iff_eq hm_pos.ne']; norm_cast
  refine ⟨fun hcard j ↦ ?_, fun hall ↦ ?_⟩
  · by_contra hj
    have hlt : (Finset.univ.filter fun j' : Fin m ↦
        IsAttackRobustAt pred N r_a (x j') (y j')).card < Finset.univ.card :=
      Finset.card_lt_card ⟨Finset.filter_subset _ Finset.univ, fun hsub ↦
        hj (Finset.mem_filter.mp (hsub (Finset.mem_univ j))).2⟩
    rw [Finset.card_univ, Fintype.card_fin] at hlt; omega
  · rw [Finset.filter_true_of_mem fun j _ ↦ hall j, Finset.card_univ, Fintype.card_fin]

/-- Dual-norm sufficient condition for single-hyperplane attack robustness: if `[IsDefinite N]`,
`0 ≤ r_a`, `IsBinaryLabel y₀`, and `r_a * dualNorm N w < y₀ * hyperplaneScore w b x₀`, then
`(x₀, y₀)` is attack-robust for `hyperplanePredict w b` at radius `r_a`. -/
theorem isAttackRobustAt_hyperplanePredict_of_dualNorm_lt {n : ℕ}
    (N : Seminorm ℝ (Fin n → ℝ)) [IsDefinite N] {r_a : ℝ} (hr : 0 ≤ r_a)
    {y₀ : ℝ} (hy : IsBinaryLabel y₀) (w : Fin n → ℝ) (b : ℝ) (x₀ : Fin n → ℝ)
    (hmargin : r_a * dualNorm N w < y₀ * hyperplaneScore w b x₀) :
    IsAttackRobustAt (hyperplanePredict w b) N r_a x₀ y₀ := fun δ hδ ↦ by
  have hle := (isGreatest_neg_signedScore_uncertaintySet N hr hy w b x₀).2 ⟨δ, hδ, rfl⟩
  dsimp only at hle; rw [hyperplanePredict_def, ← hy.mul_binarySign_eq_one_iff]
  exact hy.mul_binarySign_of_mul_pos (by linarith)

/-- Necessary dual-norm margin condition for single-hyperplane attack robustness: if
`IsAttackRobustAt (hyperplanePredict w b) N r_a x₀ y₀` holds with `[IsDefinite N]`, `0 ≤ r_a`,
and `IsBinaryLabel y₀`, then `r_a * dualNorm N w ≤ y₀ * hyperplaneScore w b x₀`. -/
theorem dualNorm_mul_le_of_isAttackRobustAt_hyperplanePredict {n : ℕ}
    (N : Seminorm ℝ (Fin n → ℝ)) [IsDefinite N] {r_a : ℝ} (hr : 0 ≤ r_a)
    {y₀ : ℝ} (hy : IsBinaryLabel y₀) {w : Fin n → ℝ} {b : ℝ} {x₀ : Fin n → ℝ}
    (hrob : IsAttackRobustAt (hyperplanePredict w b) N r_a x₀ y₀) :
    r_a * dualNorm N w ≤ y₀ * hyperplaneScore w b x₀ := by
  obtain ⟨⟨δ₀, hδ₀, hδ₀_eq⟩, _⟩ := isGreatest_neg_signedScore_uncertaintySet N hr hy w b x₀
  dsimp only at hδ₀_eq; have hpred := hrob δ₀ hδ₀
  rw [hyperplanePredict_def, hy.binarySign_eq_iff] at hpred
  rcases hpred with ⟨rfl, hscore⟩ | ⟨rfl, hscore⟩ <;> linarith

/-- Exact dual-norm characterization of single-hyperplane attack robustness for positive label
`y₀ = 1` (incorporating the convention `binarySign 0 = 1`). -/
theorem isAttackRobustAt_hyperplanePredict_pos_one_iff {n : ℕ}
    (N : Seminorm ℝ (Fin n → ℝ)) [IsDefinite N] {r_a : ℝ} (hr : 0 ≤ r_a)
    (w : Fin n → ℝ) (b : ℝ) (x₀ : Fin n → ℝ) :
    IsAttackRobustAt (hyperplanePredict w b) N r_a x₀ 1 ↔
      r_a * dualNorm N w ≤ hyperplaneScore w b x₀ := by
  have hy1 : IsBinaryLabel (1 : ℝ) := isBinaryLabel_iff.mpr (Or.inl rfl)
  refine ⟨fun h ↦ by simpa using dualNorm_mul_le_of_isAttackRobustAt_hyperplanePredict N hr hy1 h,
    fun h δ hδ ↦ ?_⟩
  have hle := (isGreatest_neg_signedScore_uncertaintySet N hr hy1 w b x₀).2 ⟨δ, hδ, rfl⟩
  dsimp only at hle; rw [hyperplanePredict_def]; exact binarySign_of_nonneg (by linarith)

/-- Exact dual-norm characterization of single-hyperplane attack robustness for negative label
`y₀ = -1` (where boundary score `0` predicts `1 ≠ -1`, requiring strict dual-norm margin). -/
theorem isAttackRobustAt_hyperplanePredict_neg_one_iff {n : ℕ}
    (N : Seminorm ℝ (Fin n → ℝ)) [IsDefinite N] {r_a : ℝ} (hr : 0 ≤ r_a)
    (w : Fin n → ℝ) (b : ℝ) (x₀ : Fin n → ℝ) :
    IsAttackRobustAt (hyperplanePredict w b) N r_a x₀ (-1) ↔
      r_a * dualNorm N w < -hyperplaneScore w b x₀ := by
  have hy_neg : IsBinaryLabel (-1 : ℝ) := isBinaryLabel_iff.mpr (Or.inr rfl)
  refine ⟨fun h ↦ ?_, fun h ↦
    isAttackRobustAt_hyperplanePredict_of_dualNorm_lt N hr hy_neg w b x₀ (by linarith)⟩
  obtain ⟨⟨δ₀, hδ₀, hδ₀_eq⟩, _⟩ := isGreatest_neg_signedScore_uncertaintySet N hr hy_neg w b x₀
  dsimp only at hδ₀_eq; have hpred := h δ₀ hδ₀
  rw [hyperplanePredict_def, hy_neg.binarySign_eq_iff] at hpred
  rcases hpred with ⟨heq, _⟩ | ⟨_, hneg⟩
  · norm_num at heq
  · linarith

/-- Witnessed non-robustness in the worked 2D benchmark: `ex5Delta` certifies that neither
hyperplane in `(ex5W, ex5B)` is attack-robust at `(ex5X, ex5Y)` under unit Euclidean attacks. -/
theorem ex5_not_isAttackRobustAt (i : Fin 2) :
    ¬ IsAttackRobustAt (hyperplanePredict (ex5W i) (ex5B i)) (lpSeminorm 2 2) 1 ex5X ex5Y := by
  intro hrob; have h1 := hrob ex5Delta lpSeminorm_ex5Delta.2
  rw [ex5_perturbed_hyperplanePredict i, ex5Y_def] at h1; norm_num at h1

/-! ### End-to-end iterative ensemble training (`Ens-E`, `Ens-R`, `Ens-H`) and
ensemble attack accuracy -/

open scoped ENNReal

section IterativeEnsemble

variable {m n : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) (r : Fin m → ℝ)
  (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ)
  (adv : ∀ s : ℕ, (Fin s → Fin n → ℝ) → (Fin s → ℝ) → Fin m → Fin n → ℝ)
  (w₀ : Fin n → ℝ) (b₀ : ℝ)

/-- Full `k`-step iterative ensemble training procedure: initializes at `(w₀, b₀)` for `k = 0`,
and at step `k + 1` appends `robustEnsembleStep` computed from the `k`-step ensemble. -/
noncomputable def robustEnsemble : ∀ k : ℕ, (Fin (k + 1) → Fin n → ℝ) × (Fin (k + 1) → ℝ)
  | 0 => (fun _ ↦ w₀, fun _ ↦ b₀)
  | k + 1 =>
    let prev := robustEnsemble k
    let next := robustEnsembleStep N r x y adv prev.1 prev.2
    (Fin.snoc prev.1 next.1, Fin.snoc prev.2 next.2)

/-- Base step `k = 0` of `robustEnsemble` returns the singleton ensemble `(w₀, b₀)`. -/
@[simp]
theorem robustEnsemble_zero : robustEnsemble N r x y adv w₀ b₀ 0 = (fun _ ↦ w₀, fun _ ↦ b₀) := by
  rfl

/-- Step `k + 1` of `robustEnsemble` appends `robustEnsembleStep` via `Fin.snoc`. -/
@[simp]
theorem robustEnsemble_succ (k : ℕ) :
    robustEnsemble N r x y adv w₀ b₀ (k + 1) =
      (Fin.snoc (robustEnsemble N r x y adv w₀ b₀ k).1
        (robustEnsembleStep N r x y adv (robustEnsemble N r x y adv w₀ b₀ k).1
          (robustEnsemble N r x y adv w₀ b₀ k).2).1,
      Fin.snoc (robustEnsemble N r x y adv w₀ b₀ k).2
        (robustEnsembleStep N r x y adv (robustEnsemble N r x y adv w₀ b₀ k).1
          (robustEnsemble N r x y adv w₀ b₀ k).2).2) := by rfl

/-- Prefix compatibility of normal vectors under `Fin.castSucc` from step `k + 1` to step `k`. -/
theorem robustEnsemble_fst_castSucc (k : ℕ) (i : Fin (k + 1)) :
    (robustEnsemble N r x y adv w₀ b₀ (k + 1)).1 i.castSucc =
      (robustEnsemble N r x y adv w₀ b₀ k).1 i := by simp [Fin.snoc_castSucc]

/-- Prefix compatibility of intercepts under `Fin.castSucc` from step `k + 1` to step `k`. -/
theorem robustEnsemble_snd_castSucc (k : ℕ) (i : Fin (k + 1)) :
    (robustEnsemble N r x y adv w₀ b₀ (k + 1)).2 i.castSucc =
      (robustEnsemble N r x y adv w₀ b₀ k).2 i := by simp [Fin.snoc_castSucc]

/-- General prefix compatibility of `robustEnsemble` under `Fin.castLE`. -/
theorem robustEnsemble_castLE {t k : ℕ} (ht : t + 1 ≤ k + 1) (i : Fin (t + 1)) :
    ((robustEnsemble N r x y adv w₀ b₀ k).1 (Fin.castLE ht i),
      (robustEnsemble N r x y adv w₀ b₀ k).2 (Fin.castLE ht i)) =
      ((robustEnsemble N r x y adv w₀ b₀ t).1 i, (robustEnsemble N r x y adv w₀ b₀ t).2 i) := by
  induction k with
  | zero => obtain rfl : t = 0 := (by omega); simp
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ ht) with rfl | hlt
    · simp
    · have hidx : Fin.castLE ht i = (Fin.castLE hlt i).castSucc := by ext; rfl
      rw [hidx, robustEnsemble_fst_castSucc, robustEnsemble_snd_castSucc]; exact ih hlt

/-- Normal-vector projection of `robustEnsemble_castLE`. -/
theorem robustEnsemble_fst_castLE {t k : ℕ} (ht : t + 1 ≤ k + 1) (i : Fin (t + 1)) :
    (robustEnsemble N r x y adv w₀ b₀ k).1 (Fin.castLE ht i) =
      (robustEnsemble N r x y adv w₀ b₀ t).1 i :=
  congrArg Prod.fst (robustEnsemble_castLE N r x y adv w₀ b₀ ht i)

/-- Intercept projection of `robustEnsemble_castLE`. -/
theorem robustEnsemble_snd_castLE {t k : ℕ} (ht : t + 1 ≤ k + 1) (i : Fin (t + 1)) :
    (robustEnsemble N r x y adv w₀ b₀ k).2 (Fin.castLE ht i) =
      (robustEnsemble N r x y adv w₀ b₀ t).2 i :=
  congrArg Prod.snd (robustEnsemble_castLE N r x y adv w₀ b₀ ht i)

/-- Index `0` of `robustEnsemble` at any step `k` retains the initial hyperplane `(w₀, b₀)`. -/
theorem robustEnsemble_zero_idx (k : ℕ) :
    ((robustEnsemble N r x y adv w₀ b₀ k).1 0, (robustEnsemble N r x y adv w₀ b₀ k).2 0) =
      (w₀, b₀) := by
  have h0 : (0 : Fin (k + 1)) = Fin.castLE (Nat.succ_le_succ (Nat.zero_le k)) (0 : Fin 1) := by
    ext; simp
  rw [h0]; exact robustEnsemble_castLE N r x y adv w₀ b₀ _ 0

/-- Normal vector at index `0` of `robustEnsemble` equals `w₀`. -/
theorem robustEnsemble_fst_zero_idx (k : ℕ) : (robustEnsemble N r x y adv w₀ b₀ k).1 0 = w₀ :=
  congrArg Prod.fst (robustEnsemble_zero_idx N r x y adv w₀ b₀ k)

/-- Intercept at index `0` of `robustEnsemble` equals `b₀`. -/
theorem robustEnsemble_snd_zero_idx (k : ℕ) : (robustEnsemble N r x y adv w₀ b₀ k).2 0 = b₀ :=
  congrArg Prod.snd (robustEnsemble_zero_idx N r x y adv w₀ b₀ k)

/-- Evaluation of `robustEnsemble` at `Fin.last (k + 1)` recovers `robustEnsembleStep` on step `k`.
-/
theorem robustEnsemble_last (k : ℕ) :
    ((robustEnsemble N r x y adv w₀ b₀ (k + 1)).1 (Fin.last (k + 1)),
      (robustEnsemble N r x y adv w₀ b₀ (k + 1)).2 (Fin.last (k + 1))) =
      robustEnsembleStep N r x y adv
        (robustEnsemble N r x y adv w₀ b₀ k).1 (robustEnsemble N r x y adv w₀ b₀ k).2 := by
  simp [Fin.snoc_last]

/-- Whenever `(w₀, b₀)` minimizes `roSvmObjective N r x y`, index `0` of `robustEnsemble` at every
iteration `k` is a global minimizer of `roSvmObjective N r x y`. -/
theorem isLeast_roSvmObjective_robustEnsemble_zero
    (h₀ : IsLeast (Set.range fun p : (Fin n → ℝ) × ℝ ↦ roSvmObjective N r x y p.1 p.2)
      (roSvmObjective N r x y w₀ b₀)) (k : ℕ) :
    IsLeast (Set.range fun p : (Fin n → ℝ) × ℝ ↦ roSvmObjective N r x y p.1 p.2)
      (roSvmObjective N r x y ((robustEnsemble N r x y adv w₀ b₀ k).1 0)
        ((robustEnsemble N r x y adv w₀ b₀ k).2 0)) := by
  rw [robustEnsemble_fst_zero_idx, robustEnsemble_snd_zero_idx]; exact h₀

end IterativeEnsemble

/-- For binary labels `y`, hyperplane `Fin.last (t + 1)` of `robustEnsemble` at step `t + 1`
globally minimizes `svmObjective` on the perturbed dataset and boosting weights from step `t`. -/
theorem isLeast_svmObjective_robustEnsemble_last {m n : ℕ} (N : Seminorm ℝ (Fin n → ℝ))
    (r : Fin m → ℝ) (x : Fin m → Fin n → ℝ) {y : Fin m → ℝ} (hy : ∀ j : Fin m, IsBinaryLabel (y j))
    (adv : ∀ s : ℕ, (Fin s → Fin n → ℝ) → (Fin s → ℝ) → Fin m → Fin n → ℝ)
    (w₀ : Fin n → ℝ) (b₀ : ℝ) (t : ℕ) :
    let prev := robustEnsemble N r x y adv w₀ b₀ t
    let ens := robustEnsemble N r x y adv w₀ b₀ (t + 1)
    IsLeast
      (Set.range fun p : (Fin n → ℝ) × ℝ ↦ svmObjective
        (algSampleWeights N r x y adv prev.1 prev.2)
        (algPerturbedData N r x y adv prev.1 prev.2) y p.1 p.2)
      (svmObjective (algSampleWeights N r x y adv prev.1 prev.2)
        (algPerturbedData N r x y adv prev.1 prev.2) y
        (ens.1 (Fin.last (t + 1))) (ens.2 (Fin.last (t + 1)))) := by
  intro prev ens; have hlast := robustEnsemble_last N r x y adv w₀ b₀ t
  have h1 : ens.1 (Fin.last (t + 1)) = (robustEnsembleStep N r x y adv prev.1 prev.2).1 :=
    congrArg Prod.fst hlast
  have h2 : ens.2 (Fin.last (t + 1)) = (robustEnsembleStep N r x y adv prev.1 prev.2).2 :=
    congrArg Prod.snd hlast
  rw [h1, h2]; exact isLeast_svmObjective_robustEnsembleStep N r x hy adv prev.1 prev.2

/-- For binary labels `y` and `t : Fin k`, the `(t.succ)`-th hyperplane of `robustEnsemble` at step
`k` equals `robustEnsembleStep` on its `(t.val + 1)`-prefix and globally minimizes `svmObjective` on
that prefix's perturbed dataset and boosting weights. -/
theorem isLeast_svmObjective_robustEnsemble_step {m n : ℕ} (N : Seminorm ℝ (Fin n → ℝ))
    (r : Fin m → ℝ) (x : Fin m → Fin n → ℝ) {y : Fin m → ℝ} (hy : ∀ j : Fin m, IsBinaryLabel (y j))
    (adv : ∀ s : ℕ, (Fin s → Fin n → ℝ) → (Fin s → ℝ) → Fin m → Fin n → ℝ)
    (w₀ : Fin n → ℝ) (b₀ : ℝ) (k : ℕ) (t : Fin k) :
    let ens := robustEnsemble N r x y adv w₀ b₀ k
    let prefW : Fin (t.val + 1) → Fin n → ℝ := fun i ↦ ens.1 (Fin.castLE (by omega) i)
    let prefB : Fin (t.val + 1) → ℝ := fun i ↦ ens.2 (Fin.castLE (by omega) i)
    (ens.1 t.succ, ens.2 t.succ) = robustEnsembleStep N r x y adv prefW prefB ∧
      IsLeast
        (Set.range fun p : (Fin n → ℝ) × ℝ ↦ svmObjective
          (algSampleWeights N r x y adv prefW prefB)
          (algPerturbedData N r x y adv prefW prefB) y p.1 p.2)
        (svmObjective (algSampleWeights N r x y adv prefW prefB)
          (algPerturbedData N r x y adv prefW prefB) y (ens.1 t.succ) (ens.2 t.succ)) := by
  intro ens prefW prefB
  have ht1 : t.val + 1 ≤ k + 1 := by omega
  have ht2 : t.val + 2 ≤ k + 1 := by omega
  have hprefW : prefW = (robustEnsemble N r x y adv w₀ b₀ t.val).1 :=
    funext fun i ↦ robustEnsemble_fst_castLE N r x y adv w₀ b₀ ht1 i
  have hprefB : prefB = (robustEnsemble N r x y adv w₀ b₀ t.val).2 :=
    funext fun i ↦ robustEnsemble_snd_castLE N r x y adv w₀ b₀ ht1 i
  have hsucc : (t.succ : Fin (k + 1)) = Fin.castLE ht2 (Fin.last (t.val + 1)) := by ext; simp
  have heq : (ens.1 t.succ, ens.2 t.succ) = robustEnsembleStep N r x y adv prefW prefB := by
    rw [hsucc, robustEnsemble_castLE N r x y adv w₀ b₀ ht2 (Fin.last (t.val + 1)),
      robustEnsemble_last, hprefW, hprefB]
  have heq1 : ens.1 t.succ = (robustEnsembleStep N r x y adv prefW prefB).1 :=
    congrArg Prod.fst heq
  have heq2 : ens.2 t.succ = (robustEnsembleStep N r x y adv prefW prefB).2 :=
    congrArg Prod.snd heq
  refine ⟨heq, ?_⟩
  rw [heq1, heq2]; exact isLeast_svmObjective_robustEnsembleStep N r x hy adv prefW prefB

section ConcreteMethods

variable {t m n : ℕ} (N : Seminorm ℝ (Fin n → ℝ))

/-- Heuristic adversarial rule mapping `(ws, bs, j)` to `heuristicPerturbation`. -/
noncomputable def heuristicAdvRule (r : Fin m → ℝ) (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ)
    (s : ℕ) (ws : Fin s → Fin n → ℝ) (bs : Fin s → ℝ) (j : Fin m) : Fin n → ℝ :=
  heuristicPerturbation N (r j) (y j) (x j) ws bs

/-- Definitional unfolding of `heuristicAdvRule`. -/
theorem heuristicAdvRule_def (r : Fin m → ℝ) (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ)
    (s : ℕ) (ws : Fin s → Fin n → ℝ) (bs : Fin s → ℝ) (j : Fin m) :
    heuristicAdvRule N r x y s ws bs j = heuristicPerturbation N (r j) (y j) (x j) ws bs := by rfl

/-- Evaluation of `heuristicAdvRule`. -/
@[simp, grind =]
theorem heuristicAdvRule_apply (r : Fin m → ℝ) (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ)
    (s : ℕ) (ws : Fin s → Fin n → ℝ) (bs : Fin s → ℝ) (j : Fin m) :
    heuristicAdvRule N r x y s ws bs j = heuristicPerturbation N (r j) (y j) (x j) ws bs := by rfl

/-- Under `0 ≤ r j`, `algPerturbation` with `heuristicAdvRule` lies in `uncertaintySet N (r j)`. -/
theorem algPerturbation_heuristicAdvRule_mem_uncertaintySet {r : Fin m → ℝ}
    (hr : ∀ j : Fin m, 0 ≤ r j) (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ)
    (w : Fin t → Fin n → ℝ) (b : Fin t → ℝ) (j : Fin m) :
    algPerturbation N r x y (heuristicAdvRule N r x y) w b j ∈ uncertaintySet N (r j) := by
  rw [algPerturbation_def]; exact heuristicPerturbation_mem_uncertaintySet N (hr j) (y j) (x j) _ _

/-- Under `0 ≤ r j`, `algPerturbedData - x` with `heuristicAdvRule` lies in `uncertaintySet`. -/
theorem algPerturbedData_heuristicAdvRule_sub_mem_uncertaintySet {r : Fin m → ℝ}
    (hr : ∀ j : Fin m, 0 ≤ r j) (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ)
    (w : Fin t → Fin n → ℝ) (b : Fin t → ℝ) (j : Fin m) :
    algPerturbedData N r x y (heuristicAdvRule N r x y) w b j - x j ∈ uncertaintySet N (r j) :=
  algPerturbedData_sub_mem_uncertaintySet N r x y w b
    (algPerturbation_heuristicAdvRule_mem_uncertaintySet N hr x y w b) j

/-- Exact adversarial rule selecting a maximizer of `fooledCount` on `uncertaintySet N (r j)`. -/
noncomputable def exactAdvRule (r : Fin m → ℝ) (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ)
    (s : ℕ) (ws : Fin s → Fin n → ℝ) (bs : Fin s → ℝ) (j : Fin m) : Fin n → ℝ :=
  @dite _ (∃ δ ∈ uncertaintySet N (r j),
      IsGreatest ((fooledCount (y j) (x j) ws bs) '' uncertaintySet N (r j))
        (fooledCount (y j) (x j) ws bs δ))
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- Definitional unfolding of `exactAdvRule`. -/
theorem exactAdvRule_def (r : Fin m → ℝ) (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ)
    (s : ℕ) (ws : Fin s → Fin n → ℝ) (bs : Fin s → ℝ) (j : Fin m) :
    exactAdvRule N r x y s ws bs j =
      @dite _ (∃ δ ∈ uncertaintySet N (r j),
          IsGreatest ((fooledCount (y j) (x j) ws bs) '' uncertaintySet N (r j))
            (fooledCount (y j) (x j) ws bs δ))
        (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0) := by rfl

private lemma exactAdvRule_spec {r : Fin m → ℝ} (hr : ∀ j : Fin m, 0 ≤ r j)
    (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ) (s : ℕ) (ws : Fin s → Fin n → ℝ)
    (bs : Fin s → ℝ) (j : Fin m) :
    exactAdvRule N r x y s ws bs j ∈ uncertaintySet N (r j) ∧
      IsGreatest ((fooledCount (y j) (x j) ws bs) '' uncertaintySet N (r j))
        (fooledCount (y j) (x j) ws bs (exactAdvRule N r x y s ws bs j)) := by
  have hex := exists_isGreatest_fooledCount N (hr j) (y j) (x j) ws bs
  simp only [exactAdvRule, hex, ↓reduceDIte]; exact Classical.choose_spec hex

/-- Under `0 ≤ r j`, `algPerturbation` with `exactAdvRule` lies in `uncertaintySet N (r j)`. -/
theorem algPerturbation_exactAdvRule_mem_uncertaintySet {r : Fin m → ℝ}
    (hr : ∀ j : Fin m, 0 ≤ r j) (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ)
    (w : Fin t → Fin n → ℝ) (b : Fin t → ℝ) (j : Fin m) :
    algPerturbation N r x y (exactAdvRule N r x y) w b j ∈ uncertaintySet N (r j) := by
  rw [algPerturbation_def]; exact (exactAdvRule_spec N hr x y _ _ _ j).1

/-- Under `0 ≤ r j`, `algPerturbedData - x` with `exactAdvRule` lies in `uncertaintySet N (r j)`. -/
theorem algPerturbedData_exactAdvRule_sub_mem_uncertaintySet {r : Fin m → ℝ}
    (hr : ∀ j : Fin m, 0 ≤ r j) (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ)
    (w : Fin t → Fin n → ℝ) (b : Fin t → ℝ) (j : Fin m) :
    algPerturbedData N r x y (exactAdvRule N r x y) w b j - x j ∈ uncertaintySet N (r j) :=
  algPerturbedData_sub_mem_uncertaintySet N r x y w b
    (algPerturbation_exactAdvRule_mem_uncertaintySet N hr x y w b) j

/-- Solving the Exact Adversarial Problem on the filtered foolable sub-ensemble via `exactAdvRule`
yields a global maximizer of `fooledCount` for the entire ensemble `(w, b)` over
`uncertaintySet N (r j)`. -/
theorem isGreatest_fooledCount_algPerturbation_exactAdvRule {r : Fin m → ℝ}
    (hr : ∀ j : Fin m, 0 ≤ r j) (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ)
    (w : Fin t → Fin n → ℝ) (b : Fin t → ℝ) (j : Fin m) :
    IsGreatest ((fooledCount (y j) (x j) w b) '' uncertaintySet N (r j))
      (fooledCount (y j) (x j) w b (algPerturbation N r x y (exactAdvRule N r x y) w b j)) := by
  rw [algPerturbation_def]
  obtain ⟨hmem, hG⟩ := exactAdvRule_spec N hr x y
    (foolableIndices N (r j) (y j) (x j) w b).card
    (foolableSubW N (r j) (y j) (x j) w b) (foolableSubB N (r j) (y j) (x j) w b) j
  have himg : (fooledCount (y j) (x j) (foolableSubW N (r j) (y j) (x j) w b)
      (foolableSubB N (r j) (y j) (x j) w b)) '' uncertaintySet N (r j) =
      (fooledCount (y j) (x j) w b) '' uncertaintySet N (r j) :=
    Set.image_congr fun δ hδ ↦ fooledCount_foolableSub_eq_fooledCount N (r j) (y j) (x j) w b hδ
  rwa [himg, fooledCount_foolableSub_eq_fooledCount N (r j) (y j) (x j) w b hmem] at hG

/-- Relaxed adversarial rule selecting a maximizer of `relaxedAdvObj` on `uncertaintySet N (r j)`.
-/
noncomputable def relaxedAdvRule (r : Fin m → ℝ) (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ)
    (s : ℕ) (ws : Fin s → Fin n → ℝ) (bs : Fin s → ℝ) (j : Fin m) : Fin n → ℝ :=
  @dite _ (∃ δ ∈ uncertaintySet N (r j),
      IsGreatest (relaxedAdvObj (y j) (x j) ws bs '' uncertaintySet N (r j))
        (relaxedAdvObj (y j) (x j) ws bs δ))
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- Definitional unfolding of `relaxedAdvRule`. -/
theorem relaxedAdvRule_def (r : Fin m → ℝ) (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ)
    (s : ℕ) (ws : Fin s → Fin n → ℝ) (bs : Fin s → ℝ) (j : Fin m) :
    relaxedAdvRule N r x y s ws bs j =
      @dite _ (∃ δ ∈ uncertaintySet N (r j),
          IsGreatest (relaxedAdvObj (y j) (x j) ws bs '' uncertaintySet N (r j))
            (relaxedAdvObj (y j) (x j) ws bs δ))
        (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0) := by rfl

private lemma relaxedAdvRule_spec [IsDefinite N] {r : Fin m → ℝ} (hr : ∀ j : Fin m, 0 ≤ r j)
    (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ) (s : ℕ) (ws : Fin s → Fin n → ℝ)
    (bs : Fin s → ℝ) (j : Fin m) :
    relaxedAdvRule N r x y s ws bs j ∈ uncertaintySet N (r j) ∧
      IsGreatest (relaxedAdvObj (y j) (x j) ws bs '' uncertaintySet N (r j))
        (relaxedAdvObj (y j) (x j) ws bs (relaxedAdvRule N r x y s ws bs j)) := by
  have hex := exists_isGreatest_relaxedAdvObj_uncertaintySet N (hr j) (y j) (x j) ws bs
  simp only [relaxedAdvRule, hex, ↓reduceDIte]; exact Classical.choose_spec hex

/-- Under `[IsDefinite N]` and `0 ≤ r j`, `algPerturbation` with `relaxedAdvRule` lies in
`uncertaintySet N (r j)`. -/
theorem algPerturbation_relaxedAdvRule_mem_uncertaintySet [IsDefinite N] {r : Fin m → ℝ}
    (hr : ∀ j : Fin m, 0 ≤ r j) (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ)
    (w : Fin t → Fin n → ℝ) (b : Fin t → ℝ) (j : Fin m) :
    algPerturbation N r x y (relaxedAdvRule N r x y) w b j ∈ uncertaintySet N (r j) := by
  rw [algPerturbation_def]; exact (relaxedAdvRule_spec N hr x y _ _ _ j).1

/-- Under `[IsDefinite N]` and `0 ≤ r j`, `algPerturbedData - x` with `relaxedAdvRule` lies in
`uncertaintySet N (r j)`. -/
theorem algPerturbedData_relaxedAdvRule_sub_mem_uncertaintySet [IsDefinite N] {r : Fin m → ℝ}
    (hr : ∀ j : Fin m, 0 ≤ r j) (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ)
    (w : Fin t → Fin n → ℝ) (b : Fin t → ℝ) (j : Fin m) :
    algPerturbedData N r x y (relaxedAdvRule N r x y) w b j - x j ∈ uncertaintySet N (r j) :=
  algPerturbedData_sub_mem_uncertaintySet N r x y w b
    (algPerturbation_relaxedAdvRule_mem_uncertaintySet N hr x y w b) j

/-- Under `[IsDefinite N]` and `0 ≤ r j`, `algPerturbation` instantiated with `relaxedAdvRule`
attains `IsGreatest` of `relaxedAdvObj` on the filtered foolable sub-ensemble over
`uncertaintySet N (r j)`. -/
theorem isGreatest_relaxedAdvObj_algPerturbation_relaxedAdvRule [IsDefinite N] {r : Fin m → ℝ}
    (hr : ∀ j : Fin m, 0 ≤ r j) (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ)
    (w : Fin t → Fin n → ℝ) (b : Fin t → ℝ) (j : Fin m) :
    IsGreatest
      (relaxedAdvObj (y j) (x j) (foolableSubW N (r j) (y j) (x j) w b)
        (foolableSubB N (r j) (y j) (x j) w b) '' uncertaintySet N (r j))
      (relaxedAdvObj (y j) (x j) (foolableSubW N (r j) (y j) (x j) w b)
        (foolableSubB N (r j) (y j) (x j) w b)
        (algPerturbation N r x y (relaxedAdvRule N r x y) w b j)) := by
  rw [algPerturbation_def]; exact (relaxedAdvRule_spec N hr x y _ _ _ j).2

/-- Iterative robust ensemble method `Ens-E` pairing `robustEnsemble` with `exactAdvRule`. -/
noncomputable def ensExact (r : Fin m → ℝ) (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ)
    (w₀ : Fin n → ℝ) (b₀ : ℝ) (k : ℕ) : (Fin (k + 1) → Fin n → ℝ) × (Fin (k + 1) → ℝ) :=
  robustEnsemble N r x y (exactAdvRule N r x y) w₀ b₀ k

/-- Definitional unfolding of `ensExact`. -/
theorem ensExact_def (r : Fin m → ℝ) (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ)
    (w₀ : Fin n → ℝ) (b₀ : ℝ) (k : ℕ) :
    ensExact N r x y w₀ b₀ k = robustEnsemble N r x y (exactAdvRule N r x y) w₀ b₀ k := by rfl

/-- Iterative robust ensemble method `Ens-R` pairing `robustEnsemble` with `relaxedAdvRule`. -/
noncomputable def ensRelaxed (r : Fin m → ℝ) (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ)
    (w₀ : Fin n → ℝ) (b₀ : ℝ) (k : ℕ) : (Fin (k + 1) → Fin n → ℝ) × (Fin (k + 1) → ℝ) :=
  robustEnsemble N r x y (relaxedAdvRule N r x y) w₀ b₀ k

/-- Definitional unfolding of `ensRelaxed`. -/
theorem ensRelaxed_def (r : Fin m → ℝ) (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ)
    (w₀ : Fin n → ℝ) (b₀ : ℝ) (k : ℕ) :
    ensRelaxed N r x y w₀ b₀ k = robustEnsemble N r x y (relaxedAdvRule N r x y) w₀ b₀ k := by rfl

/-- Iterative robust ensemble method `Ens-H` pairing `robustEnsemble` with `heuristicAdvRule`. -/
noncomputable def ensHeuristic (r : Fin m → ℝ) (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ)
    (w₀ : Fin n → ℝ) (b₀ : ℝ) (k : ℕ) : (Fin (k + 1) → Fin n → ℝ) × (Fin (k + 1) → ℝ) :=
  robustEnsemble N r x y (heuristicAdvRule N r x y) w₀ b₀ k

/-- Definitional unfolding of `ensHeuristic`. -/
theorem ensHeuristic_def (r : Fin m → ℝ) (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ)
    (w₀ : Fin n → ℝ) (b₀ : ℝ) (k : ℕ) :
    ensHeuristic N r x y w₀ b₀ k =
      robustEnsemble N r x y (heuristicAdvRule N r x y) w₀ b₀ k := by rfl

end ConcreteMethods

/-- When `0 ≤ r_a`, `IsBinaryLabel y₀`, and `(minNonFooledCount : ℤ) ≤ ⌊((k : ℝ) - 1) / 2⌋`, the
majority-vote classifier `ensemblePredict w b` is not attack-robust at `(x₀, y₀)`. -/
theorem not_isAttackRobustAt_ensemblePredict_of_minNonFooledCount_le_floor {k n : ℕ}
    (N : Seminorm ℝ (Fin n → ℝ)) {r_a : ℝ} (hr : 0 ≤ r_a) {y₀ : ℝ} (hy : IsBinaryLabel y₀)
    (x₀ : Fin n → ℝ) (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ)
    (hle : (minNonFooledCount N r_a y₀ x₀ w b : ℤ) ≤ ⌊((k : ℝ) - 1) / 2⌋) :
    ¬ IsAttackRobustAt (ensemblePredict w b) N r_a x₀ y₀ := by
  obtain ⟨δ, hδ, hf⟩ := (minNonFooledCount_le_floor_iff_exists_foolsEnsemble N hr y₀ x₀ w b).mp hle
  exact fun hrob ↦ hf.ensemblePredict_ne hy (isAttackRobustAt_iff.mp hrob δ hδ)

/-- Whenever strictly more than `k / 2` hyperplanes maintain a strictly positive signed score
across all `δ ∈ uncertaintySet N r_a` for a binary label `y₀`, `ensemblePredict w b` is
attack-robust at `(x₀, y₀)`. -/
theorem isAttackRobustAt_ensemblePredict_of_strictNonFooledCount {k n : ℕ}
    (N : Seminorm ℝ (Fin n → ℝ)) (r_a : ℝ) {y₀ : ℝ} (hy : IsBinaryLabel y₀)
    (x₀ : Fin n → ℝ) (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ)
    (hmaj : ∀ δ ∈ uncertaintySet N r_a, k < 2 * strictNonFooledCount y₀ x₀ w b δ) :
    IsAttackRobustAt (ensemblePredict w b) N r_a x₀ y₀ := by
  rw [isAttackRobustAt_iff]; intro δ hδ
  refine ensemblePredict_eq_of_majority hy (lt_of_lt_of_le (hmaj δ hδ) (Nat.mul_le_mul_left 2 ?_))
  rw [strictNonFooledCount_def]
  refine Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
  rw [hyperplanePredict_def, ← hy.mul_binarySign_eq_one_iff]
  exact hy.mul_binarySign_of_mul_pos (Finset.mem_filter.mp hi).2

/-- Exact characterization of majority-vote attack robustness for positive label `y₀ = 1` under
`0 ≤ r_a`: `IsAttackRobustAt (ensemblePredict w b) N r_a x₀ 1` holds iff
`⌈(k : ℝ) / 2⌉ ≤ (minNonFooledCount N r_a 1 x₀ w b : ℤ)` (incorporating `binarySign 0 = 1`). -/
theorem isAttackRobustAt_ensemblePredict_pos_one_iff_ceil_le_minNonFooledCount {k n : ℕ}
    (N : Seminorm ℝ (Fin n → ℝ)) {r_a : ℝ} (hr : 0 ≤ r_a)
    (x₀ : Fin n → ℝ) (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) :
    IsAttackRobustAt (ensemblePredict w b) N r_a x₀ 1 ↔
      (⌈(k : ℝ) / 2⌉ : ℤ) ≤ (minNonFooledCount N r_a 1 x₀ w b : ℤ) := by
  have hy1 : IsBinaryLabel (1 : ℝ) := isBinaryLabel_iff.mpr (Or.inl rfl)
  rw [ceil_div_two_le_minNonFooledCount_iff_not_exists_foolsEnsemble N hr 1 x₀ w b,
    isAttackRobustAt_iff, not_exists]
  refine forall_congr' fun δ ↦ ⟨fun h ⟨hδ, hf⟩ ↦ hf.ensemblePredict_ne hy1 (h hδ), fun h hδ ↦ ?_⟩
  have hnf : ¬ FoolsEnsemble 1 x₀ w b δ := fun hf ↦ h ⟨hδ, hf⟩
  rw [foolsEnsemble_iff, not_lt] at hnf
  have hpart := fooledCount_add_nonFooledCount 1 x₀ w b δ
  have hcard : (Finset.univ.filter fun i : Fin k ↦
      hyperplanePredict (w i) (b i) (x₀ + δ) = 1).card = nonFooledCount 1 x₀ w b δ := by
    rw [nonFooledCount_def]; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, one_mul, hyperplanePredict_def,
      binarySign_def]
    split_ifs with hs
    · simp [hs]
    · simp [hs]; norm_num
  have hcast : (k : ℝ) ≤ 2 * (nonFooledCount 1 x₀ w b δ : ℝ) := by exact_mod_cast (by omega : k ≤ _)
  rw [ensemblePredict_def, ensembleVoteSum_eq_two_mul_posCard_sub, hcard]
  exact binarySign_of_nonneg (by linarith)

/-- The three-hyperplane majority-vote ensemble `(fig1EnsembleW, fig1EnsembleB)` achieves perfect
worst-case accuracy `1` on `(fig1Data, fig1Labels)` under $\ell_\infty$ attacks of radius `1`. -/
theorem worstCaseAccuracy_fig1Ensemble_eq_one :
    worstCaseAccuracy (ensemblePredict fig1EnsembleW fig1EnsembleB)
      (lpSeminorm ∞ 2) 1 fig1Data fig1Labels = 1 := by
  rw [worstCaseAccuracy_eq_one_iff]; intro j; rw [isAttackRobustAt_iff]
  exact fun _ hδ ↦ ensemblePredict_fig1_eq_labels j hδ

/-- Every single hyperplane `(w, b)` in `ℝ²` achieves worst-case accuracy at most `2 / 3` on
`(fig1Data, fig1Labels)` under $\ell_\infty$ attacks of radius `1`. -/
theorem worstCaseAccuracy_single_hyperplane_fig1_le (w : Fin 2 → ℝ) (b : ℝ) :
    worstCaseAccuracy (hyperplanePredict w b) (lpSeminorm ∞ 2) 1 fig1Data fig1Labels ≤ 2 / 3 := by
  classical
  rw [worstCaseAccuracy_def]
  set S := Finset.univ.filter fun j : Fin 3 ↦
    IsAttackRobustAt (hyperplanePredict w b) (lpSeminorm ∞ 2) 1 (fig1Data j) (fig1Labels j)
  have hcard : S.card ≤ 2 := by
    by_contra hgt
    have hle3 : S.card ≤ 3 :=
      (Finset.card_filter_le Finset.univ _).trans_eq (by rw [Finset.card_univ, Fintype.card_fin])
    have heq : S = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    refine not_exists_single_hyperplane_fig1 ⟨w, b, fun j δ hδ ↦ ?_⟩
    have hjS : j ∈ S := heq ▸ Finset.mem_univ j
    exact isAttackRobustAt_iff.mp (Finset.mem_filter.mp hjS).2 δ hδ
  have hcast : (S.card : ℝ) ≤ 2 := by exact_mod_cast hcard
  linarith

/-- Strict worst-case accuracy separation on `(fig1Data, fig1Labels)` under unit $\ell_\infty$
attacks: every single hyperplane scores strictly below `(fig1EnsembleW, fig1EnsembleB)`. -/
theorem worstCaseAccuracy_single_hyperplane_fig1_lt_fig1Ensemble (w : Fin 2 → ℝ) (b : ℝ) :
    worstCaseAccuracy (hyperplanePredict w b) (lpSeminorm ∞ 2) 1 fig1Data fig1Labels <
      worstCaseAccuracy (ensemblePredict fig1EnsembleW fig1EnsembleB)
        (lpSeminorm ∞ 2) 1 fig1Data fig1Labels := by
  rw [worstCaseAccuracy_fig1Ensemble_eq_one]
  linarith [worstCaseAccuracy_single_hyperplane_fig1_le w b]

end Papers.arxiv_2203_01606
