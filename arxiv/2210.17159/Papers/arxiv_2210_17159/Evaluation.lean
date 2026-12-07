module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong-Min Shin, Sun-Woo Kim, Won-Yong Shin,
   "PAGE: Prototype-Based Model-Level Explanations for Graph Neural Networks", arXiv:2210.17159
   (v1), https://arxiv.org/abs/2210.17159. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.EmpiricalBernstein
public import PaperLib.Statistics.Dependence.Concordance.Kendall
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.MeanInequalities
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Evaluation Metrics and Complexity Bounds for PAGE

This module formalizes the quantitative evaluation metrics, agreement measures, alternative
prototype scoring bounds, and computational complexity bounds from Sections 5.4.2, 5.4.4, 5.4.6,
and 5.4.7 of Shin, Kim, and Shin (`arXiv:2210.17159v2`). All results are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `explanationAccuracy`, `explanationAccuracy_mem_Icc`, `explanationAccuracy_eq_one_iff`:
  prototype accuracy relative to ground-truth nodes and edges, unit-interval containment, and
  characterization of exact recovery.
* `explanationDensity`, `explanationDensity_nonneg`, `explanationDensity_le_half`:
  graph edge-to-squared-node-count density and its strict `1 / 2` upper bound via handshaking.
* `explanationConsistency`, `explanationConsistency_nonneg`,
  `explanationConsistency_eq_zero_iff`, `explanationConsistency_le_inv_sqrt_two`:
  sample standard deviation across model hyperparameter settings, zero-variance characterization,
  and boundedness on `[0, 1]` probability outputs.
* `explanationFaithfulness`, `abs_explanationFaithfulness_le_one`,
  `explanationFaithfulness_eq_one_of_strictMono`:
  Kendall U-statistic faithfulness bound `|τ| ≤ 1` and monotone attainment.
* `concentrationScore`, `concentrationScore_mem_Icc`, `concentrationScore_eq_zero_of_disjoint`,
  `concentrationScore_eq_one_of_subset`, `relativeTrainingGain`, `relativeTrainingGain_pos_iff`,
  `neg_one_le_relativeTrainingGain`: instance-level attribution concentration and relative
  training gain.
* `arithMeanPairwiseScore`, `geomMeanPairwiseScore`,
  `geomMeanPairwiseScore_le_arithMeanPairwiseScore`, `rq4_rq6_metrics_witness`:
  arithmetic and geometric mean pairwise prototype scores on nonnegative embeddings and AM-GM.
* `tensorNonzeros`, `phase1Bound`, `phase2Bound`, `totalComplexityBound`,
  `phase1_ops_le_bound`, `phase2_evalCount_le`, `phase2_sortOps_le_bound`:
  sparsity-aware Phase 1 and Phase 2 operation-count bounds.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_17159

/-! ### 1. Quantitative Evaluation Metrics (Section 5.4.2, RQ2) -/

/-- Accuracy of a model-level explanation comparing true positives `tp`, false positives `fp`,
and false negatives `fn`. -/
def explanationAccuracy (tp fp fn : ℝ) : ℝ := tp / (tp + fp + fn)

/-- Definitional unfolding of `explanationAccuracy`. -/
theorem explanationAccuracy_def (tp fp fn : ℝ) :
    explanationAccuracy tp fp fn = tp / (tp + fp + fn) := (rfl)

/-- Nonnegativity of `explanationAccuracy` for nonnegative confusion counts. -/
theorem explanationAccuracy_nonneg {tp fp fn : ℝ} (htp : 0 ≤ tp) (hfp : 0 ≤ fp)
    (hfn : 0 ≤ fn) : 0 ≤ explanationAccuracy tp fp fn := by
  rw [explanationAccuracy_def]
  exact div_nonneg htp (add_nonneg (add_nonneg htp hfp) hfn)

/-- Unit upper bound `explanationAccuracy tp fp fn ≤ 1` for nonnegative counts. -/
theorem explanationAccuracy_le_one {tp fp fn : ℝ} (htp : 0 ≤ tp) (hfp : 0 ≤ fp)
    (hfn : 0 ≤ fn) : explanationAccuracy tp fp fn ≤ 1 := by
  rw [explanationAccuracy_def]
  exact div_le_one_of_le₀ (by linarith) (by linarith)

/-- Unit-interval containment `explanationAccuracy tp fp fn ∈ [0, 1]`. -/
theorem explanationAccuracy_mem_Icc {tp fp fn : ℝ} (htp : 0 ≤ tp) (hfp : 0 ≤ fp)
    (hfn : 0 ≤ fn) : explanationAccuracy tp fp fn ∈ Set.Icc 0 1 :=
  ⟨explanationAccuracy_nonneg htp hfp hfn, explanationAccuracy_le_one htp hfp hfn⟩

/-- Under positive total count, `explanationAccuracy` equals `1` iff both `fp` and `fn` vanish. -/
theorem explanationAccuracy_eq_one_iff {tp fp fn : ℝ} (hfp : 0 ≤ fp) (hfn : 0 ≤ fn)
    (hpos : 0 < tp + fp + fn) : explanationAccuracy tp fp fn = 1 ↔ fp = 0 ∧ fn = 0 := by
  rw [explanationAccuracy_def, div_eq_one_iff_eq hpos.ne']
  constructor
  · intro h
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    ring

/-- On finite matched node/edge sets `proto` and `gt`, `explanationAccuracy` equals the Jaccard
overlap ratio `|proto ∩ gt| / |proto ∪ gt|`. -/
theorem explanationAccuracy_finset_eq_jaccard {α : Type*} [DecidableEq α]
    (proto gt : Finset α) :
    explanationAccuracy ((proto ∩ gt).card : ℝ) ((proto \ gt).card : ℝ)
      ((gt \ proto).card : ℝ) = ((proto ∩ gt).card : ℝ) / ((proto ∪ gt).card : ℝ) := by
  rw [explanationAccuracy_def]
  have hcard : (proto ∩ gt).card + (proto \ gt).card + (gt \ proto).card = (proto ∪ gt).card := by
    rw [Finset.card_inter_add_card_sdiff, ← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
      Finset.union_sdiff_self_eq_union]
  have hcast : ((proto ∩ gt).card : ℝ) + ((proto \ gt).card : ℝ) + ((gt \ proto).card : ℝ) =
      ((proto ∪ gt).card : ℝ) := by exact_mod_cast hcard
  rw [hcast]

/-- Density of a finite simple prototype graph `G`, defined as the ratio of its edge count to the
square of its vertex count. -/
def explanationDensity {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  (G.edgeFinset.card : ℝ) / ((Fintype.card V : ℝ) ^ 2)

/-- Definitional unfolding of `explanationDensity`. -/
theorem explanationDensity_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    explanationDensity G = (G.edgeFinset.card : ℝ) / ((Fintype.card V : ℝ) ^ 2) := (rfl)

/-- Nonnegativity of `explanationDensity`. -/
theorem explanationDensity_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : 0 ≤ explanationDensity G := by
  rw [explanationDensity_def]
  exact div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

/-- Empty graphs have zero explanation density. -/
@[simp, grind =] theorem explanationDensity_bot {V : Type*} [Fintype V]
    [DecidableRel (⊥ : SimpleGraph V).Adj] :
    explanationDensity (⊥ : SimpleGraph V) = 0 := by
  simp [explanationDensity_def]

private lemma two_mul_card_edgeFinset_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    2 * G.edgeFinset.card ≤ Fintype.card V * (Fintype.card V - 1) := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  calc ∑ v : V, G.degree v
      ≤ ∑ _v : V, (Fintype.card V - 1) :=
        Finset.sum_le_sum fun v _ ↦ Nat.le_pred_of_lt (G.degree_lt_card_verts v)
    _ = Fintype.card V * (Fintype.card V - 1) := by simp

/-- Strict half-density bound `explanationDensity G < 1 / 2` for every finite simple graph,
derived from the handshaking identity. -/
theorem explanationDensity_lt_half {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : explanationDensity G < 1 / 2 := by
  rw [explanationDensity_def]
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · have he : G.edgeFinset.card = 0 := by
      have h := two_mul_card_edgeFinset_le G
      rw [h0, zero_mul] at h
      omega
    rw [he, h0]
    norm_num
  · have hnat : 2 * G.edgeFinset.card < Fintype.card V * Fintype.card V := by
      have h := two_mul_card_edgeFinset_le G
      have hlt : Fintype.card V * (Fintype.card V - 1) < Fintype.card V * Fintype.card V :=
        Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hpos Nat.one_pos) hpos
      exact lt_of_le_of_lt h hlt
    have hreal : (2 : ℝ) * (G.edgeFinset.card : ℝ) < (Fintype.card V : ℝ) ^ 2 := by
      rw [sq]
      exact_mod_cast hnat
    have hsq_pos : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := by positivity
    rw [div_lt_iff₀ hsq_pos]
    linarith

/-- Weak half-density bound `explanationDensity G ≤ 1 / 2`. -/
theorem explanationDensity_le_half {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : explanationDensity G ≤ 1 / 2 :=
  (explanationDensity_lt_half G).le

/-- Explanation consistency across `m` GNN hyperparameter settings, measured by the unbiased
sample standard deviation (`ProbabilityTheory.unbiasedSampleStdDev`) of output probabilities. -/
def explanationConsistency {m : ℕ} (probs : Fin m → ℝ) : ℝ :=
  ProbabilityTheory.unbiasedSampleStdDev probs

/-- Definitional unfolding of `explanationConsistency`. -/
theorem explanationConsistency_def {m : ℕ} (probs : Fin m → ℝ) :
    explanationConsistency probs = ProbabilityTheory.unbiasedSampleStdDev probs := by
  unfold explanationConsistency
  rfl

/-- Nonnegativity of `explanationConsistency`. -/
theorem explanationConsistency_nonneg {m : ℕ} (probs : Fin m → ℝ) :
    0 ≤ explanationConsistency probs :=
  ProbabilityTheory.unbiasedSampleStdDev_nonneg probs

private lemma sum_sub_mean_eq_zero {m : ℕ} (hm : 0 < m) (probs : Fin m → ℝ) :
    ∑ i : Fin m, (probs i - (∑ j : Fin m, probs j) / (m : ℝ)) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne'), sub_self]

/-- For `m ≥ 2` model settings, `explanationConsistency` vanishes if and only if all output
probabilities are identical. -/
theorem explanationConsistency_eq_zero_iff {m : ℕ} (hm : 2 ≤ m) (probs : Fin m → ℝ) :
    explanationConsistency probs = 0 ↔ ∀ i j : Fin m, probs i = probs j := by
  rw [explanationConsistency_def, ProbabilityTheory.unbiasedSampleStdDev_def,
    Real.sqrt_eq_zero (ProbabilityTheory.unbiasedSampleVariance_nonneg probs),
    ProbabilityTheory.unbiasedSampleVariance_eq_zero_iff (by simpa using hm) probs]

/-- For `m ≥ 2` probability outputs in `[0, 1]`, the sample standard deviation
`explanationConsistency` is at most `1 / √2`. -/
theorem explanationConsistency_le_inv_sqrt_two {m : ℕ} (hm : 2 ≤ m) {probs : Fin m → ℝ}
    (hprobs : ∀ i, probs i ∈ Set.Icc 0 1) :
    explanationConsistency probs ≤ Real.sqrt (1 / 2) := by
  let μ : ℝ := (∑ j : Fin m, probs j) / (m : ℝ)
  let d : ℝ := (m : ℝ) - 1
  have hm_pos : 0 < m := by omega
  have hd_pos : 0 < d := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hcenter : ∑ i : Fin m, (probs i - μ) = 0 := sum_sub_mean_eq_zero hm_pos probs
  have hexpand : ∑ i : Fin m, (probs i - 1 / 2) ^ 2 =
      ∑ i : Fin m, (probs i - μ) ^ 2 + (m : ℝ) * (μ - 1 / 2) ^ 2 := by
    have hpt (i : Fin m) : (probs i - 1 / 2) ^ 2 =
        (probs i - μ) ^ 2 + 2 * (μ - 1 / 2) * (probs i - μ) + (μ - 1 / 2) ^ 2 := by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hcenter, mul_zero, add_zero,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hterm (i : Fin m) : (probs i - 1 / 2) ^ 2 ≤ 1 / 4 := by
    have hi := hprobs i
    nlinarith [hi.1, hi.2]
  have hsum_le : ∑ i : Fin m, (probs i - μ) ^ 2 ≤ (m : ℝ) * (1 / 4) := by
    have hm_nn : 0 ≤ (m : ℝ) * (μ - 1 / 2) ^ 2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    have htot : ∑ i : Fin m, (probs i - 1 / 2) ^ 2 ≤ (m : ℝ) * (1 / 4) := by
      calc ∑ i : Fin m, (probs i - 1 / 2) ^ 2
          ≤ ∑ _i : Fin m, (1 / 4 : ℝ) := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (m : ℝ) * (1 / 4) := by simp
    linarith
  have hm_le_2d : (m : ℝ) ≤ 2 * d := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    dsimp [d]
    linarith
  have hbound : ∑ i : Fin m, (probs i - μ) ^ 2 ≤ (1 / 2 : ℝ) * d := by
    linarith
  have hvar : ProbabilityTheory.unbiasedSampleVariance probs ≤ 1 / 2 := by
    rw [ProbabilityTheory.unbiasedSampleVariance_def, Fintype.card_fin, div_le_iff₀ hd_pos]
    simpa [ProbabilityTheory.sampleMean_def, μ, d] using hbound
  rw [explanationConsistency_def, ProbabilityTheory.unbiasedSampleStdDev_def]
  exact Real.sqrt_le_sqrt hvar

/-- For `m ≥ 2` probability outputs in `[0, 1]`, `explanationConsistency` is at most `1`. -/
theorem explanationConsistency_le_one {m : ℕ} (hm : 2 ≤ m) {probs : Fin m → ℝ}
    (hprobs : ∀ i, probs i ∈ Set.Icc 0 1) :
    explanationConsistency probs ≤ 1 :=
  (explanationConsistency_le_inv_sqrt_two hm hprobs).trans (Real.sqrt_le_one.mpr (by norm_num))

/-- Faithfulness of a model-level explanation, defined as Kendall's U-statistic rank correlation
between `(p_GNN, test_acc)` observation pairs. -/
def explanationFaithfulness {m : ℕ} (pairs : Fin m → ℝ × ℝ) : ℝ :=
  ProbabilityTheory.kendallUStat pairs

/-- Definitional unfolding of `explanationFaithfulness`. -/
theorem explanationFaithfulness_def {m : ℕ} (pairs : Fin m → ℝ × ℝ) :
    explanationFaithfulness pairs = ProbabilityTheory.kendallUStat pairs := (rfl)

private lemma offDiag_card_cast {m : ℕ} :
    ((Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 ≠ p.2).card : ℝ) =
      (m : ℝ) * ((m : ℝ) - 1) := by
  have hdiag : (Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 = p.2).card = m := by
    have heq : (Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 = p.2) =
        Finset.univ.image (fun i : Fin m ↦ (i, i)) := by ext ⟨i, j⟩; simp [eq_comm]
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_fin]
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin m × Fin m))) (fun p : Fin m × Fin m ↦ p.1 ≠ p.2)
  simp only [not_ne_iff, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
  rw [hdiag] at htot
  have hcast :
      ((Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 ≠ p.2).card : ℝ) + (m : ℝ) =
        (m : ℝ) * (m : ℝ) := by exact_mod_cast htot
  linarith

/-- For `m ≥ 2` evaluation pairs, `|explanationFaithfulness pairs| ≤ 1`. -/
theorem abs_explanationFaithfulness_le_one {m : ℕ} (hm : 2 ≤ m)
    (pairs : Fin m → ℝ × ℝ) : |explanationFaithfulness pairs| ≤ 1 := by
  rw [explanationFaithfulness_def, ProbabilityTheory.kendallUStat_def]
  let D : Finset (Fin m × Fin m) := Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 ≠ p.2
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hden_pos : 0 < (m : ℝ) * ((m : ℝ) - 1) := by nlinarith
  have hsum :
      |∑ p ∈ D, ProbabilityTheory.concordanceKernel (pairs p.1) (pairs p.2)| ≤
        (m : ℝ) * ((m : ℝ) - 1) := by
    calc |∑ p ∈ D, ProbabilityTheory.concordanceKernel (pairs p.1) (pairs p.2)|
        ≤ ∑ p ∈ D, |ProbabilityTheory.concordanceKernel (pairs p.1) (pairs p.2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ D, (1 : ℝ) :=
          Finset.sum_le_sum fun p _ ↦
            ProbabilityTheory.abs_concordanceKernel_le_one (pairs p.1) (pairs p.2)
      _ = (D.card : ℝ) := by simp
      _ = (m : ℝ) * ((m : ℝ) - 1) := offDiag_card_cast
  rw [abs_mul, abs_of_pos (inv_pos.mpr hden_pos)]
  calc ((m : ℝ) * ((m : ℝ) - 1))⁻¹ *
        |∑ p ∈ D, ProbabilityTheory.concordanceKernel (pairs p.1) (pairs p.2)|
      ≤ ((m : ℝ) * ((m : ℝ) - 1))⁻¹ * ((m : ℝ) * ((m : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hden_pos.le)
    _ = 1 := inv_mul_cancel₀ hden_pos.ne'

/-- Unit-interval containment `explanationFaithfulness pairs ∈ [-1, 1]` for `m ≥ 2`. -/
theorem explanationFaithfulness_mem_Icc {m : ℕ} (hm : 2 ≤ m)
    (pairs : Fin m → ℝ × ℝ) : explanationFaithfulness pairs ∈ Set.Icc (-1) 1 :=
  abs_le.mp (abs_explanationFaithfulness_le_one hm pairs)

/-- Strictly comonotonic observation pairs (`m ≥ 2`) achieve faithfulness `1`. -/
theorem explanationFaithfulness_eq_one_of_strictMono {m : ℕ} (hm : 2 ≤ m)
    {pairs : Fin m → ℝ × ℝ} (h₁ : StrictMono fun i ↦ (pairs i).1)
    (h₂ : StrictMono fun i ↦ (pairs i).2) : explanationFaithfulness pairs = 1 := by
  rw [explanationFaithfulness_def, ProbabilityTheory.kendallUStat_def]
  let D : Finset (Fin m × Fin m) := Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 ≠ p.2
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hden_pos : 0 < (m : ℝ) * ((m : ℝ) - 1) := by nlinarith
  have hterm {p : Fin m × Fin m} (hp : p ∈ D) :
      ProbabilityTheory.concordanceKernel (pairs p.1) (pairs p.2) = 1 := by
    rw [ProbabilityTheory.concordanceKernel_def]
    rcases lt_or_gt_of_ne (Finset.mem_filter.mp hp).2 with hlt | hgt
    · exact Real.sign_of_pos <|
        mul_pos_of_neg_of_neg (sub_neg.mpr (h₁ hlt)) (sub_neg.mpr (h₂ hlt))
    · exact Real.sign_of_pos <|
        mul_pos (sub_pos.mpr (h₁ hgt)) (sub_pos.mpr (h₂ hgt))
  change ((m : ℝ) * ((m : ℝ) - 1))⁻¹ *
      ∑ p ∈ D, ProbabilityTheory.concordanceKernel (pairs p.1) (pairs p.2) = 1
  rw [Finset.sum_congr rfl fun p hp ↦ hterm hp, Finset.sum_const, nsmul_eq_mul, mul_one,
    offDiag_card_cast, inv_mul_cancel₀ hden_pos.ne']

/-! ### 2. Relation to Instance-Level Explanations (Section 5.4.4, RQ4) -/

/-- Concentration score measuring total instance-level attribution mass assigned to ground-truth
nodes `vGT` inside a prototype node set `vProto`. -/
def concentrationScore {V : Type*} [DecidableEq V] (vGT vProto : Finset V) (attr : V → ℝ) : ℝ :=
  ∑ v ∈ vGT ∩ vProto, attr v

/-- Definitional unfolding of `concentrationScore`. -/
theorem concentrationScore_def {V : Type*} [DecidableEq V] (vGT vProto : Finset V)
    (attr : V → ℝ) : concentrationScore vGT vProto attr = ∑ v ∈ vGT ∩ vProto, attr v := (rfl)

/-- Nonnegativity of `concentrationScore` when attribution scores on `vProto` are nonnegative. -/
theorem concentrationScore_nonneg {V : Type*} [DecidableEq V] {vGT vProto : Finset V}
    {attr : V → ℝ} (hattr : ∀ v ∈ vProto, 0 ≤ attr v) :
    0 ≤ concentrationScore vGT vProto attr := by
  rw [concentrationScore_def]
  exact Finset.sum_nonneg fun v hv ↦ hattr v (Finset.mem_inter.mp hv).2

/-- Upper bound `concentrationScore ≤ 1` for nonnegative attributions normalized to sum to `1`
over `vProto`. -/
theorem concentrationScore_le_one {V : Type*} [DecidableEq V] {vGT vProto : Finset V}
    {attr : V → ℝ} (hattr : ∀ v ∈ vProto, 0 ≤ attr v) (hsum : ∑ v ∈ vProto, attr v = 1) :
    concentrationScore vGT vProto attr ≤ 1 := by
  rw [concentrationScore_def, ← hsum]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun v hv _ ↦ hattr v hv

/-- Unit-interval containment `concentrationScore ∈ [0, 1]` for normalized attributions. -/
theorem concentrationScore_mem_Icc {V : Type*} [DecidableEq V] {vGT vProto : Finset V}
    {attr : V → ℝ} (hattr : ∀ v ∈ vProto, 0 ≤ attr v) (hsum : ∑ v ∈ vProto, attr v = 1) :
    concentrationScore vGT vProto attr ∈ Set.Icc 0 1 :=
  ⟨concentrationScore_nonneg hattr, concentrationScore_le_one hattr hsum⟩

/-- If no node in the prototype belongs to the ground-truth explanation, `concentrationScore`
equals `0`. -/
theorem concentrationScore_eq_zero_of_disjoint {V : Type*} [DecidableEq V]
    {vGT vProto : Finset V} (hdisj : Disjoint vGT vProto) (attr : V → ℝ) :
    concentrationScore vGT vProto attr = 0 := by
  rw [concentrationScore_def, Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.sum_empty]

/-- Concentration score vanishes when the ground-truth node set is empty. -/
@[simp, grind =] theorem concentrationScore_empty_left {V : Type*} [DecidableEq V]
    (vProto : Finset V) (attr : V → ℝ) : concentrationScore ∅ vProto attr = 0 := by
  simp [concentrationScore_def]

/-- Concentration score vanishes when the prototype node set is empty. -/
@[simp, grind =] theorem concentrationScore_empty_right {V : Type*} [DecidableEq V]
    (vGT : Finset V) (attr : V → ℝ) : concentrationScore vGT ∅ attr = 0 := by
  simp [concentrationScore_def]

/-- If every prototype node belongs to the ground-truth explanation, a normalized attribution
achieves `concentrationScore = 1`. -/
theorem concentrationScore_eq_one_of_subset {V : Type*} [DecidableEq V]
    {vGT vProto : Finset V} {attr : V → ℝ} (hsub : vProto ⊆ vGT)
    (hsum : ∑ v ∈ vProto, attr v = 1) : concentrationScore vGT vProto attr = 1 := by
  rw [concentrationScore_def, Finset.inter_eq_right.mpr hsub, hsum]

/-- Relative training gain `α / α₀ - 1` comparing post-training concentration `α` to
pre-training baseline `α₀`. -/
def relativeTrainingGain (alpha alpha0 : ℝ) : ℝ := alpha / alpha0 - 1

/-- Definitional unfolding of `relativeTrainingGain`. -/
theorem relativeTrainingGain_def (alpha alpha0 : ℝ) :
    relativeTrainingGain alpha alpha0 = alpha / alpha0 - 1 := (rfl)

/-- For `0 < alpha0`, relative training gain is strictly positive iff `alpha0 < alpha`. -/
theorem relativeTrainingGain_pos_iff {alpha alpha0 : ℝ} (h0 : 0 < alpha0) :
    0 < relativeTrainingGain alpha alpha0 ↔ alpha0 < alpha := by
  rw [relativeTrainingGain_def, sub_pos, one_lt_div h0]

/-- Lower bound `-1 ≤ relativeTrainingGain alpha alpha0` for `0 ≤ alpha` and `0 < alpha0`. -/
theorem neg_one_le_relativeTrainingGain {alpha alpha0 : ℝ} (ha : 0 ≤ alpha)
    (h0 : 0 < alpha0) : -1 ≤ relativeTrainingGain alpha alpha0 := by
  rw [relativeTrainingGain_def]
  linarith [div_nonneg ha h0.le]

/-- Equal post- and pre-training concentration (`alpha0 ≠ 0`) yields zero training gain. -/
theorem relativeTrainingGain_eq_zero_of_eq {alpha0 : ℝ} (h0 : alpha0 ≠ 0) :
    relativeTrainingGain alpha0 alpha0 = 0 := by
  rw [relativeTrainingGain_def, div_self h0, sub_self]

/-! ### 3. Alternative Prototype Scoring Functions and AM-GM (Section 5.4.6, RQ6) -/

/-- Arithmetic mean of the three pairwise inner products among three embedding vectors. -/
def arithMeanPairwiseScore {b : ℕ} (v₁ v₂ v₃ : Fin b → ℝ) : ℝ :=
  (dotProduct v₁ v₂ + dotProduct v₂ v₃ + dotProduct v₃ v₁) / 3

/-- Definitional unfolding of `arithMeanPairwiseScore`. -/
theorem arithMeanPairwiseScore_def {b : ℕ} (v₁ v₂ v₃ : Fin b → ℝ) :
    arithMeanPairwiseScore v₁ v₂ v₃ =
      (dotProduct v₁ v₂ + dotProduct v₂ v₃ + dotProduct v₃ v₁) / 3 := (rfl)

/-- Geometric mean of the three pairwise inner products among three embedding vectors. -/
def geomMeanPairwiseScore {b : ℕ} (v₁ v₂ v₃ : Fin b → ℝ) : ℝ :=
  (dotProduct v₁ v₂ * dotProduct v₂ v₃ * dotProduct v₃ v₁) ^ (1 / 3 : ℝ)

/-- Definitional unfolding of `geomMeanPairwiseScore`. -/
theorem geomMeanPairwiseScore_def {b : ℕ} (v₁ v₂ v₃ : Fin b → ℝ) :
    geomMeanPairwiseScore v₁ v₂ v₃ =
      (dotProduct v₁ v₂ * dotProduct v₂ v₃ * dotProduct v₃ v₁) ^ (1 / 3 : ℝ) := (rfl)

/-- Nonnegativity of `geomMeanPairwiseScore` for entrywise nonnegative vectors. -/
theorem geomMeanPairwiseScore_nonneg {b : ℕ} {v₁ v₂ v₃ : Fin b → ℝ}
    (hv₁ : ∀ j, 0 ≤ v₁ j) (hv₂ : ∀ j, 0 ≤ v₂ j) (hv₃ : ∀ j, 0 ≤ v₃ j) :
    0 ≤ geomMeanPairwiseScore v₁ v₂ v₃ := by
  rw [geomMeanPairwiseScore_def]
  exact Real.rpow_nonneg
    (mul_nonneg (mul_nonneg (dotProduct_nonneg_of_nonneg hv₁ hv₂)
      (dotProduct_nonneg_of_nonneg hv₂ hv₃)) (dotProduct_nonneg_of_nonneg hv₃ hv₁)) _

/-- Three-term AM-GM inequality `geomMeanPairwiseScore ≤ arithMeanPairwiseScore` on entrywise
nonnegative (e.g., ReLU-activated) embedding vectors. -/
theorem geomMeanPairwiseScore_le_arithMeanPairwiseScore {b : ℕ} {v₁ v₂ v₃ : Fin b → ℝ}
    (hv₁ : ∀ j, 0 ≤ v₁ j) (hv₂ : ∀ j, 0 ≤ v₂ j) (hv₃ : ∀ j, 0 ≤ v₃ j) :
    geomMeanPairwiseScore v₁ v₂ v₃ ≤ arithMeanPairwiseScore v₁ v₂ v₃ := by
  have hp₁ : 0 ≤ dotProduct v₁ v₂ := dotProduct_nonneg_of_nonneg hv₁ hv₂
  have hp₂ : 0 ≤ dotProduct v₂ v₃ := dotProduct_nonneg_of_nonneg hv₂ hv₃
  have hp₃ : 0 ≤ dotProduct v₃ v₁ := dotProduct_nonneg_of_nonneg hv₃ hv₁
  rw [geomMeanPairwiseScore_def, arithMeanPairwiseScore_def,
    Real.mul_rpow (mul_nonneg hp₁ hp₂) hp₃, Real.mul_rpow hp₁ hp₂]
  have hamgm := Real.geom_mean_le_arith_mean3_weighted (w₁ := 1 / 3) (w₂ := 1 / 3) (w₃ := 1 / 3)
    (by norm_num) (by norm_num) (by norm_num) hp₁ hp₂ hp₃ (by norm_num)
  linarith

/-- Concrete witness verifying exact numerical evaluation of concentration score, relative training
gain, arithmetic and geometric pairwise scores (on ReLU vectors), and strict AM-GM gap. -/
theorem rq4_rq6_metrics_witness :
    let vGT : Finset (Fin 5) := {0, 1, 2}
    let vProto : Finset (Fin 5) := {1, 2, 3, 4}
    let attr : Fin 5 → ℝ := ![0, 3 / 10, 2 / 5, 1 / 5, 1 / 10]
    let v₁ : Fin 3 → ℝ := fun j ↦ max 0 ((![2, 1, -1] : Fin 3 → ℝ) j)
    let v₂ : Fin 3 → ℝ := fun j ↦ max 0 ((![2, -1, 1] : Fin 3 → ℝ) j)
    let v₃ : Fin 3 → ℝ := fun j ↦ max 0 ((![-1, 1, 2] : Fin 3 → ℝ) j)
    concentrationScore vGT vProto attr = 7 / 10 ∧
      relativeTrainingGain (concentrationScore vGT vProto attr) (1 / 2) = 2 / 5 ∧
      arithMeanPairwiseScore v₁ v₂ v₃ = 7 / 3 ∧
      geomMeanPairwiseScore v₁ v₂ v₃ = 2 ∧
      geomMeanPairwiseScore v₁ v₂ v₃ < arithMeanPairwiseScore v₁ v₂ v₃ := by
  intro vGT vProto attr v₁ v₂ v₃
  have hconc : concentrationScore vGT vProto attr = 7 / 10 := by
    rw [concentrationScore_def]
    have hinter : vGT ∩ vProto = {1, 2} := by decide
    rw [hinter]
    norm_num [attr]
  have hgain : relativeTrainingGain (concentrationScore vGT vProto attr) (1 / 2) = 2 / 5 := by
    rw [hconc, relativeTrainingGain_def]
    norm_num
  have hd12 : dotProduct v₁ v₂ = 4 := by
    norm_num [dotProduct, Fin.sum_univ_three, v₁, v₂]
  have hd23 : dotProduct v₂ v₃ = 2 := by
    norm_num [dotProduct, Fin.sum_univ_three, v₂, v₃]
  have hd31 : dotProduct v₃ v₁ = 1 := by
    norm_num [dotProduct, Fin.sum_univ_three, v₃, v₁]
  have ham : arithMeanPairwiseScore v₁ v₂ v₃ = 7 / 3 := by
    rw [arithMeanPairwiseScore_def, hd12, hd23, hd31]
    norm_num
  have hgm : geomMeanPairwiseScore v₁ v₂ v₃ = 2 := by
    rw [geomMeanPairwiseScore_def, hd12, hd23, hd31]
    norm_num [show (4 : ℝ) * 2 * 1 = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact ⟨hconc, hgain, ham, hgm, by linarith⟩

/-! ### 4. Computational Complexity and Operation-Count Bounds (Section 5.4.7, RQ7) -/

/-- Finite support of nonzero entries in an order-`k` matching tensor `Y : ι → ℝ`. -/
def tensorNonzeros {ι : Type*} [Fintype ι] (Y : ι → ℝ) : Finset ι :=
  @Finset.filter ι (fun idx ↦ Y idx ≠ 0) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `tensorNonzeros`. -/
theorem tensorNonzeros_def {ι : Type*} [Fintype ι] (Y : ι → ℝ) :
    tensorNonzeros Y =
      @Finset.filter ι (fun idx ↦ Y idx ≠ 0) (Classical.decPred _) Finset.univ := (rfl)

/-- Membership characterization of `tensorNonzeros`. -/
@[simp] theorem mem_tensorNonzeros {ι : Type*} [Fintype ι] {Y : ι → ℝ} {idx : ι} :
    idx ∈ tensorNonzeros Y ↔ Y idx ≠ 0 := by
  rw [tensorNonzeros_def, @Finset.mem_filter ι _ (Classical.decPred _)]
  simp

/-- The nonzero count `N_nnz` is bounded by the total number of tensor entries. -/
theorem tensorNonzeros_card_le {ι : Type*} [Fintype ι] (Y : ι → ℝ) :
    (tensorNonzeros Y).card ≤ Fintype.card ι := by
  rw [tensorNonzeros_def]
  exact (@Finset.card_filter_le ι Finset.univ _ (Classical.decPred _)).trans_eq Finset.card_univ

/-- Zero-masking entries failing a feature-matching predicate never increases `N_nnz`. -/
theorem tensorNonzeros_mask_card_le {ι : Type*} [Fintype ι] (Y : ι → ℝ) (P : ι → Prop)
    [DecidablePred P] :
    (tensorNonzeros fun idx ↦ if P idx then Y idx else 0).card ≤ (tensorNonzeros Y).card := by
  refine Finset.card_le_card fun idx hidx ↦ ?_
  rw [mem_tensorNonzeros] at hidx ⊢
  by_cases hp : P idx
  · simpa [hp] using hidx
  · simp [hp] at hidx

/-- First-phase GMM operation envelope `n * k * b^3`. -/
def phase1GMMOps (n k b : ℕ) : ℕ := n * k * b ^ 3

/-- Definitional unfolding of `phase1GMMOps`. -/
theorem phase1GMMOps_def (n k b : ℕ) : phase1GMMOps n k b = n * k * b ^ 3 := (rfl)

/-- First-phase `k`NN sorting comparison-depth envelope `n * k * ⌊log₂ n⌋`. -/
def phase1SortOps (n k : ℕ) : ℕ := n * k * Nat.log 2 n

/-- Definitional unfolding of `phase1SortOps`. -/
theorem phase1SortOps_def (n k : ℕ) : phase1SortOps n k = n * k * Nat.log 2 n := (rfl)

/-- First-phase real-valued complexity envelope `n * k * (b^3 + log n)`. -/
def phase1Bound (n k b : ℕ) : ℝ := (n : ℝ) * (k : ℝ) * ((b : ℝ) ^ 3 + Real.log (n : ℝ))

/-- Definitional unfolding of `phase1Bound`. -/
theorem phase1Bound_def (n k b : ℕ) :
    phase1Bound n k b = (n : ℝ) * (k : ℝ) * ((b : ℝ) ^ 3 + Real.log (n : ℝ)) := (rfl)

/-- Second-phase real-valued complexity envelope `N_max * N_nnz * log N_nnz`. -/
def phase2Bound (nMax nNnz : ℕ) : ℝ := (nMax : ℝ) * (nNnz : ℝ) * Real.log (nNnz : ℝ)

/-- Definitional unfolding of `phase2Bound`. -/
theorem phase2Bound_def (nMax nNnz : ℕ) :
    phase2Bound nMax nNnz = (nMax : ℝ) * (nNnz : ℝ) * Real.log (nNnz : ℝ) := (rfl)

/-- Total PAGE computational complexity envelope
`n * k * (b^3 + log n) + N_max * N_nnz * log N_nnz`. -/
def totalComplexityBound (n k b nMax nNnz : ℕ) : ℝ :=
  phase1Bound n k b + phase2Bound nMax nNnz

/-- Definitional unfolding of `totalComplexityBound`. -/
theorem totalComplexityBound_def (n k b nMax nNnz : ℕ) :
    totalComplexityBound n k b nMax nNnz = phase1Bound n k b + phase2Bound nMax nNnz := (rfl)

private lemma nat_mul_log_two_le_mul_real_log (m : ℕ) :
    (m : ℝ) * (Nat.log 2 m : ℝ) ≤ (Real.log 2)⁻¹ * ((m : ℝ) * Real.log (m : ℝ)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hpow : (2 : ℝ) ^ (Nat.log 2 m : ℝ) ≤ (m : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast Nat.pow_log_le_self 2 hm.ne'
    have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hle : (Nat.log 2 m : ℝ) * Real.log 2 ≤ Real.log (m : ℝ) := by
      calc (Nat.log 2 m : ℝ) * Real.log 2
          = Real.log ((2 : ℝ) ^ (Nat.log 2 m : ℝ)) := (Real.log_rpow zero_lt_two _).symm
        _ ≤ Real.log (m : ℝ) := Real.log_le_log (Real.rpow_pos_of_pos zero_lt_two _) hpow
    have hdiv : (Nat.log 2 m : ℝ) ≤ (Real.log 2)⁻¹ * Real.log (m : ℝ) := by
      rw [inv_mul_eq_div, le_div_iff₀ hlog_pos]
      exact hle
    calc (m : ℝ) * (Nat.log 2 m : ℝ)
        ≤ (m : ℝ) * ((Real.log 2)⁻¹ * Real.log (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)
      _ = (Real.log 2)⁻¹ * ((m : ℝ) * Real.log (m : ℝ)) := by ring

private lemma mul_real_log_nonneg (m : ℕ) : 0 ≤ (m : ℝ) * Real.log (m : ℝ) := by
  have h : (0 : ℝ) ≤ (m : ℝ) * (Nat.log 2 m : ℝ) := by positivity
  have hle := h.trans (nat_mul_log_two_le_mul_real_log m)
  exact (mul_nonneg_iff_of_pos_left (inv_pos.mpr (Real.log_pos one_lt_two))).mp hle

/-- Nonnegativity of `phase1Bound`. -/
theorem phase1Bound_nonneg (n k b : ℕ) : 0 ≤ phase1Bound n k b := by
  rw [phase1Bound_def, mul_add]
  refine add_nonneg (by positivity) ?_
  rw [show (n : ℝ) * (k : ℝ) * Real.log (n : ℝ) = (k : ℝ) * ((n : ℝ) * Real.log (n : ℝ))
    by ring]
  exact mul_nonneg (Nat.cast_nonneg _) (mul_real_log_nonneg n)

/-- Nonnegativity of `phase2Bound`. -/
theorem phase2Bound_nonneg (nMax nNnz : ℕ) : 0 ≤ phase2Bound nMax nNnz := by
  rw [phase2Bound_def, mul_assoc]
  exact mul_nonneg (Nat.cast_nonneg _) (mul_real_log_nonneg nNnz)

/-- Nonnegativity of `totalComplexityBound`. -/
theorem totalComplexityBound_nonneg (n k b nMax nNnz : ℕ) :
    0 ≤ totalComplexityBound n k b nMax nNnz := by
  rw [totalComplexityBound_def]
  exact add_nonneg (phase1Bound_nonneg n k b) (phase2Bound_nonneg nMax nNnz)

/-- First-phase operation count bound combining GMM `O(n * k * b^3)` and `k`NN sorting
`O(n * k * log n)` into `O(n * k * (b^3 + log n))`. -/
theorem phase1_ops_le_bound {n k b c₁ c₂ gmmOps sortOps : ℕ}
    (hgmm : gmmOps ≤ c₁ * phase1GMMOps n k b)
    (hsort : sortOps ≤ c₂ * phase1SortOps n k) :
    (gmmOps + sortOps : ℝ) ≤ max (c₁ : ℝ) ((c₂ : ℝ) / Real.log 2) * phase1Bound n k b := by
  rw [phase1GMMOps_def] at hgmm
  rw [phase1SortOps_def] at hsort
  have hgmmR : (gmmOps : ℝ) ≤ (c₁ : ℝ) * ((n : ℝ) * (k : ℝ) * (b : ℝ) ^ 3) := by
    exact_mod_cast hgmm
  have hsortR : (sortOps : ℝ) ≤
      ((c₂ : ℝ) / Real.log 2) * ((n : ℝ) * (k : ℝ) * Real.log (n : ℝ)) := by
    have h1 : (sortOps : ℝ) ≤ (c₂ : ℝ) * ((k : ℝ) * ((n : ℝ) * (Nat.log 2 n : ℝ))) := by
      have hcast : (sortOps : ℝ) ≤ (c₂ : ℝ) * ((n : ℝ) * (k : ℝ) * (Nat.log 2 n : ℝ)) := by
        exact_mod_cast hsort
      linarith
    have h2 : (c₂ : ℝ) * ((k : ℝ) * ((n : ℝ) * (Nat.log 2 n : ℝ))) ≤
        (c₂ : ℝ) * ((k : ℝ) * ((Real.log 2)⁻¹ * ((n : ℝ) * Real.log (n : ℝ)))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (nat_mul_log_two_le_mul_real_log n) (Nat.cast_nonneg k))
        (Nat.cast_nonneg c₂)
    calc (sortOps : ℝ)
        ≤ (c₂ : ℝ) * ((k : ℝ) * ((Real.log 2)⁻¹ * ((n : ℝ) * Real.log (n : ℝ)))) := h1.trans h2
      _ = ((c₂ : ℝ) / Real.log 2) * ((n : ℝ) * (k : ℝ) * Real.log (n : ℝ)) := by ring
  let C : ℝ := max (c₁ : ℝ) ((c₂ : ℝ) / Real.log 2)
  have ht1_nn : 0 ≤ (n : ℝ) * (k : ℝ) * (b : ℝ) ^ 3 := by positivity
  have ht2_nn : 0 ≤ (n : ℝ) * (k : ℝ) * Real.log (n : ℝ) := by
    rw [show (n : ℝ) * (k : ℝ) * Real.log (n : ℝ) = (k : ℝ) * ((n : ℝ) * Real.log (n : ℝ))
      by ring]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_real_log_nonneg n)
  calc (gmmOps : ℝ) + (sortOps : ℝ)
      ≤ (c₁ : ℝ) * ((n : ℝ) * (k : ℝ) * (b : ℝ) ^ 3) +
          ((c₂ : ℝ) / Real.log 2) * ((n : ℝ) * (k : ℝ) * Real.log (n : ℝ)) :=
        add_le_add hgmmR hsortR
    _ ≤ C * ((n : ℝ) * (k : ℝ) * (b : ℝ) ^ 3) +
          C * ((n : ℝ) * (k : ℝ) * Real.log (n : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) ht1_nn)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) ht2_nn)
    _ = C * phase1Bound n k b := by rw [phase1Bound_def]; ring

/-- Second-phase candidate evaluation count over at most `nMax` search iterations scanning subsets
of `tensorNonzeros Y` is bounded by `nMax * N_nnz`. -/
theorem phase2_evalCount_le {ι : Type*} [Fintype ι] (Y : ι → ℝ) {nMax steps : ℕ}
    (hsteps : steps ≤ nMax) (cands : ℕ → Finset ι)
    (hcands : ∀ t < steps, cands t ⊆ tensorNonzeros Y) :
    ∑ t ∈ Finset.range steps, (cands t).card ≤ nMax * (tensorNonzeros Y).card := by
  calc ∑ t ∈ Finset.range steps, (cands t).card
      ≤ ∑ _t ∈ Finset.range steps, (tensorNonzeros Y).card :=
        Finset.sum_le_sum fun t ht ↦ Finset.card_le_card (hcands t (Finset.mem_range.mp ht))
    _ = steps * (tensorNonzeros Y).card := by simp
    _ ≤ nMax * (tensorNonzeros Y).card := Nat.mul_le_mul_right _ hsteps

/-- Second-phase comparison-sort cost over at most `nMax` search iterations on nonzero entries of
`Y` is bounded by `(log 2)⁻¹ * phase2Bound nMax N_nnz`. -/
theorem phase2_sortOps_le_bound {ι : Type*} [Fintype ι] (Y : ι → ℝ) {nMax steps : ℕ}
    (hsteps : steps ≤ nMax) (cands : ℕ → Finset ι)
    (hcands : ∀ t < steps, cands t ⊆ tensorNonzeros Y) :
    (∑ t ∈ Finset.range steps, (cands t).card * Nat.log 2 (cands t).card : ℝ) ≤
      (Real.log 2)⁻¹ * phase2Bound nMax (tensorNonzeros Y).card := by
  have hnat : ∑ t ∈ Finset.range steps, (cands t).card * Nat.log 2 (cands t).card ≤
      nMax * ((tensorNonzeros Y).card * Nat.log 2 (tensorNonzeros Y).card) := by
    calc ∑ t ∈ Finset.range steps, (cands t).card * Nat.log 2 (cands t).card
        ≤ ∑ _t ∈ Finset.range steps,
            (tensorNonzeros Y).card * Nat.log 2 (tensorNonzeros Y).card := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          have hcard := Finset.card_le_card (hcands t (Finset.mem_range.mp ht))
          exact Nat.mul_le_mul hcard (Nat.log_mono_right hcard)
      _ = steps * ((tensorNonzeros Y).card * Nat.log 2 (tensorNonzeros Y).card) := by simp
      _ ≤ nMax * ((tensorNonzeros Y).card * Nat.log 2 (tensorNonzeros Y).card) :=
          Nat.mul_le_mul_right _ hsteps
  have hreal :
      (∑ t ∈ Finset.range steps, (cands t).card * Nat.log 2 (cands t).card : ℝ) ≤
        (nMax : ℝ) * ((tensorNonzeros Y).card : ℝ) * (Nat.log 2 (tensorNonzeros Y).card : ℝ) := by
    have hcast :
        ((∑ t ∈ Finset.range steps, (cands t).card * Nat.log 2 (cands t).card : ℕ) : ℝ) ≤
          (nMax : ℝ) * ((tensorNonzeros Y).card * Nat.log 2 (tensorNonzeros Y).card : ℝ) := by
      exact_mod_cast hnat
    simpa [mul_assoc] using hcast
  calc (∑ t ∈ Finset.range steps, (cands t).card * Nat.log 2 (cands t).card : ℝ)
      ≤ (nMax : ℝ) * ((tensorNonzeros Y).card : ℝ) * (Nat.log 2 (tensorNonzeros Y).card : ℝ) :=
        hreal
    _ ≤ (nMax : ℝ) * ((Real.log 2)⁻¹ *
          (((tensorNonzeros Y).card : ℝ) * Real.log ((tensorNonzeros Y).card : ℝ))) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (nat_mul_log_two_le_mul_real_log (tensorNonzeros Y).card)
          (Nat.cast_nonneg _)
    _ = (Real.log 2)⁻¹ * phase2Bound nMax (tensorNonzeros Y).card := by
        rw [phase2Bound_def]; ring

/-- Combined total operation count bound across both phases relative to `totalComplexityBound`. -/
theorem total_ops_le_bound {ι : Type*} [Fintype ι] (Y : ι → ℝ)
    {n k b c₁ c₂ gmmOps sortOps nMax steps : ℕ}
    (hgmm : gmmOps ≤ c₁ * phase1GMMOps n k b)
    (hsort : sortOps ≤ c₂ * phase1SortOps n k)
    (hsteps : steps ≤ nMax) (cands : ℕ → Finset ι)
    (hcands : ∀ t < steps, cands t ⊆ tensorNonzeros Y) :
    (gmmOps + sortOps : ℝ) +
        (∑ t ∈ Finset.range steps, (cands t).card * Nat.log 2 (cands t).card : ℝ) ≤
      max (max (c₁ : ℝ) ((c₂ : ℝ) / Real.log 2)) (Real.log 2)⁻¹ *
        totalComplexityBound n k b nMax (tensorNonzeros Y).card := by
  have hp1 := (phase1_ops_le_bound hgmm hsort).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ (Real.log 2)⁻¹) (phase1Bound_nonneg n k b))
  have hp2 := (phase2_sortOps_le_bound Y hsteps cands hcands).trans
    (mul_le_mul_of_nonneg_right
      (le_max_right (max (c₁ : ℝ) ((c₂ : ℝ) / Real.log 2)) _)
      (phase2Bound_nonneg nMax (tensorNonzeros Y).card))
  rw [totalComplexityBound_def, mul_add]
  exact add_le_add hp1 hp2

end Papers.arxiv_2210_17159

end
