module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harshvardhan, Avishek Ghosh, and Arya
   Mazumdar, "An Improved Algorithm for Clustered Federated Learning", arXiv:2210.11538 (v1),
   https://arxiv.org/abs/2210.11538v1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_11538.ClusterConvergence

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Standing-Hypothesis Non-Vacuity Witnesses for `arXiv:2210.11538v1`

Constructs a non-degenerate 2D, 2-cluster (`m = 16000`, `c_min = 8000`, `t = 5000`, `n _ = 10^10`,
`α = β = 3/8`, `μ = 1`, `L = 2`, `η = 1/2`, `T = 20`, `𝒲 = closedBall 0 (5/2)`, `D = 5`,
`Lcoord = fun _ ↦ 5`) federated learning system with positive intra-cluster spread `ε₁ = 1/2048`,
positive heterogeneity `H_grad = 1/4096`, and nontrivial Bernoulli client data `𝒟 i`.
Verifies under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) that all
standing assumptions, `InitProb.lean` volumetric probability bounds, `Calculus.lean`
cluster-minimizer bounds, `Refine.lean` separation margins and `refineStep` recovery, and the
`Convergence.lean` / `ClusterConvergence.lean` multi-step single-batch, resampled, and YCKB
convergence guarantees hold jointly with failure tail `< 1 / 2` (`success probability > 1 / 2`).

## Main declarations

* `Papers.arxiv_2210_11538.exists_nondegenerate_standing_witness`,
  `Papers.arxiv_2210_11538.exists_nondegenerate_convergence_witness`.

## Source correspondence

* Intended-domain joint non-vacuity witnesses for `arXiv:2210.11538` standing
  assumptions (`Problem Setting`, `Assumptions 1–3`), `InitProb.lean`, `Calculus.lean`,
  `Refine.lean`, `Convergence.lean`, and `ClusterConvergence.lean`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_11538

open Filter Finset MeasureTheory Optimization ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal

section StandingWitness

private abbrev WitnessZ : Type :=
  ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2)

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨v, hv⟩
  match v, hv with | 0, _ => exact Or.inl rfl | 1, _ => exact Or.inr rfl

private lemma fin4_cases (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  rcases x with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => exact Or.inr (Or.inr (Or.inr rfl))

private def witnessBaseCenter (k : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  match k with
  | 0 => ofCoord ![-1, 1 / 4096]
  | 1 => ofCoord ![-1, -(1 / 4096)]
  | 2 => ofCoord ![1, 1 / 4096]
  | 3 => ofCoord ![1, -(1 / 4096)]

private def witnessShift : EuclideanSpace ℝ (Fin 2) :=
  ofCoord ![1 / 4, 0]

private lemma norm_witnessBaseCenter_add_le (k : Fin 4) (s : Bool) :
    ‖witnessBaseCenter k + if s then witnessShift else -witnessShift‖ ≤ 2 := by
  have hcoord : ∀ r : Fin 2,
      |coord (witnessBaseCenter k + if s then witnessShift else -witnessShift) r| ≤
        (5 / 4 : ℝ) := by
    intro r
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      rcases fin2_cases r with rfl | rfl <;> cases s <;>
      simp [witnessBaseCenter, witnessShift] <;> norm_num
  refine (norm_le_sqrt_sum_sq_coord _ (fun _ ↦ 5 / 4) hcoord).trans ?_
  rw [Real.sqrt_le_left (by norm_num), Fin.sum_univ_two]
  norm_num

private lemma witnessBaseCenter_mem_domain (k : Fin 4) :
    witnessBaseCenter k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (5 / 2) := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖witnessBaseCenter k‖ ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by
    rw [norm_sq_eq_sum_coord_sq, Fin.sum_univ_two]
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp [witnessBaseCenter] <;> norm_num
  have hle := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by norm_num)] at hle

private def witnessLoss (w : EuclideanSpace ℝ (Fin 2)) (z : WitnessZ) : ℝ :=
  (1 / 2 : ℝ) * ‖w - z.1‖ ^ 2

private def witnessGrad (w : EuclideanSpace ℝ (Fin 2)) (z : WitnessZ) :
    EuclideanSpace ℝ (Fin 2) :=
  w - z.1

private lemma witnessGrad_hasFDerivAt (w : EuclideanSpace ℝ (Fin 2)) (z : WitnessZ) :
    HasFDerivAt (fun u ↦ witnessLoss u z) (innerSL ℝ (witnessGrad w z)) w := by
  have h1 := TauCeti.hasLipschitzGrad_half_mul_norm_sq (H := EuclideanSpace ℝ (Fin 2))
    (L := 1) zero_le_one
  have hd := (h1.hasFDerivAt (w - z.1)).comp w ((hasFDerivAt_id w).sub_const z.1)
  dsimp only [Function.comp_def, id_eq] at hd
  change HasFDerivAt (fun u ↦ witnessLoss u z) _ w at hd
  refine hd.congr_fderiv ?_
  ext v; simp [witnessGrad]

private lemma isRegularSampleLoss_witness :
    IsRegularSampleLoss (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (5 / 2))
      1 2 (fun _ ↦ 5) witnessLoss witnessGrad := by
  refine ⟨zero_lt_one, zero_lt_two, fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have h0 := (TauCeti.strongConvexOn_half_mul_norm_sq (E := EuclideanSpace ℝ (Fin 2)) 1).2
      (mem_univ (x - z.1)) (mem_univ (y - z.1)) ha hb hab
    have hxy : (a • x + b • y) - z.1 = a • (x - z.1) + b • (y - z.1) := by
      calc (a • x + b • y) - z.1 = (a • x + b • y) - (a + b) • z.1 := by rw [hab, one_smul]
        _ = a • (x - z.1) + b • (y - z.1) := by rw [add_smul, smul_sub, smul_sub]; abel
    have hsub : (x - z.1) - (y - z.1) = x - y := by abel
    dsimp only [witnessLoss]; rw [hxy]; simpa [hsub, smul_eq_mul] using h0
  · have h1z : TauCeti.HasLipschitzGrad 1 (fun w ↦ witnessLoss w z) (fun w ↦ witnessGrad w z) :=
      ⟨zero_le_one, fun w ↦ witnessGrad_hasFDerivAt w z, fun x y ↦ by
        dsimp only [witnessGrad]; rw [show (x - z.1) - (y - z.1) = x - y by abel, one_mul]⟩
    exact h1z.mono (by norm_num)
  · refine ⟨fun _ ↦ by norm_num, fun w ↦ witnessGrad_hasFDerivAt w z, fun w hw r ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    have hz : ‖z.1‖ ≤ 2 := by
      have hm := z.2; rwa [Metric.mem_closedBall, dist_zero_right] at hm
    calc |coord (witnessGrad w z) r| ≤ ‖w - z.1‖ := abs_coord_le_norm _ r
      _ ≤ ‖w‖ + ‖z.1‖ := norm_sub_le w z.1
      _ ≤ 5 / 2 + 2 := add_le_add hw hz
      _ ≤ 5 := by norm_num

private def witnessCStar (i : Fin 16000) : Fin 2 :=
  if i.1 < 8000 then 0 else 1

private def witnessType (i : Fin 16000) : Fin 4 :=
  if i.1 < 4000 then 0 else if i.1 < 8000 then 1 else if i.1 < 12000 then 2 else 3

private lemma witnessCStar_eq_of_witnessType (i : Fin 16000) :
    witnessCStar i = if (witnessType i).1 < 2 then 0 else 1 := by
  dsimp only [witnessCStar, witnessType]
  by_cases h1 : i.1 < 4000
  · simp [h1, show i.1 < 8000 by omega]
  · by_cases h2 : i.1 < 8000
    · simp [h1, h2]
    · by_cases h3 : i.1 < 12000 <;> simp [h1, h2, h3]

private def witnessZPlus (k : Fin 4) : WitnessZ :=
  ⟨witnessBaseCenter k + witnessShift, by
    simpa [Metric.mem_closedBall, dist_zero_right] using norm_witnessBaseCenter_add_le k true⟩

private def witnessZMinus (k : Fin 4) : WitnessZ :=
  ⟨witnessBaseCenter k - witnessShift, by
    simpa [Metric.mem_closedBall, dist_zero_right, sub_eq_add_neg] using
      norm_witnessBaseCenter_add_le k false⟩

private def witnessDist (i : Fin 16000) : Measure WitnessZ :=
  ProbabilityTheory.bernoulliMeasure (witnessZPlus (witnessType i))
    (witnessZMinus (witnessType i)) ⟨1 / 2, by constructor <;> norm_num⟩

private lemma isProbabilityMeasure_witnessDist (i : Fin 16000) :
    IsProbabilityMeasure (witnessDist i) := by
  rw [witnessDist]; infer_instance

private lemma popLoss_witness (i : Fin 16000) (w : EuclideanSpace ℝ (Fin 2)) :
    popLoss witnessLoss witnessDist i w =
      (1 / 2 : ℝ) * ‖w - witnessBaseCenter (witnessType i)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖witnessShift‖ ^ 2 := by
  rw [popLoss_def, witnessDist, ProbabilityTheory.integral_bernoulliMeasure]
  simp only [smul_eq_mul, witnessLoss, witnessZPlus, witnessZMinus]
  have h1 : ‖w - (witnessBaseCenter (witnessType i) + witnessShift)‖ ^ 2 =
      ‖(w - witnessBaseCenter (witnessType i)) - witnessShift‖ ^ 2 := by congr 2; abel
  have h2 : ‖w - (witnessBaseCenter (witnessType i) - witnessShift)‖ ^ 2 =
      ‖(w - witnessBaseCenter (witnessType i)) + witnessShift‖ ^ 2 := by congr 2; abel
  rw [h1, h2, norm_sub_sq_real, norm_add_sq_real]; norm_num; ring

private lemma nodeMinimizer_witness (i : Fin 16000) :
    nodeMinimizer witnessLoss witnessDist
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (5 / 2)) i =
      witnessBaseCenter (witnessType i) := by
  let 𝒲 := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (5 / 2)
  let v := witnessBaseCenter (witnessType i)
  have hex : ∃ w ∈ 𝒲, IsMinOn (popLoss witnessLoss witnessDist i) 𝒲 w := by
    refine ⟨v, witnessBaseCenter_mem_domain _, fun w _ ↦ ?_⟩
    change popLoss witnessLoss witnessDist i v ≤ popLoss witnessLoss witnessDist i w
    rw [popLoss_witness, popLoss_witness, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero,
      zero_add, le_add_iff_nonneg_left]; positivity
  have hle : popLoss witnessLoss witnessDist i (argminOn (popLoss witnessLoss witnessDist i) 𝒲) ≤
      popLoss witnessLoss witnessDist i v :=
    (argminOn_spec hex).2 (witnessBaseCenter_mem_domain (witnessType i))
  rw [popLoss_witness, popLoss_witness, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero,
    zero_add] at hle
  have hsq : ‖argminOn (popLoss witnessLoss witnessDist i) 𝒲 - v‖ ^ 2 = 0 :=
    le_antisymm (by linarith) (sq_nonneg _)
  rw [nodeMinimizer_def]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

private lemma popGrad_witness (i : Fin 16000) (w : EuclideanSpace ℝ (Fin 2)) :
    popGrad witnessGrad witnessDist i w = w - witnessBaseCenter (witnessType i) := by
  rw [popGrad_def, witnessDist, ProbabilityTheory.integral_bernoulliMeasure]
  simp only [witnessGrad, witnessZPlus, witnessZMinus]
  ext r; simp [coord_add, coord_sub, coord_smul]; ring

private lemma witnessType_eq_iff (i : Fin 16000) (k : Fin 4) :
    witnessType i = k ↔ 4000 * k.1 ≤ i.1 ∧ i.1 < 4000 * k.1 + 4000 := by
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    dsimp only [witnessType] <;> split_ifs <;> constructor <;> intro h <;> omega

private lemma card_filter_witnessType (k : Fin 4) :
    (Finset.univ.filter (fun i : Fin 16000 ↦ witnessType i = k)).card = 4000 := by
  have hcard : (Finset.univ : Finset (Fin 4000)).card =
      (Finset.univ.filter (fun i : Fin 16000 ↦ witnessType i = k)).card :=
    Finset.card_bij (fun (j : Fin 4000) _ ↦ (⟨4000 * k.1 + j.1, by omega⟩ : Fin 16000))
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (witnessType_eq_iff ⟨4000 * k.1 + j.1, by omega⟩ k).mpr
          ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.2 _⟩⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
      (fun i hi ↦ by
        obtain ⟨hlo, hhi⟩ := (witnessType_eq_iff i k).mp (Finset.mem_filter.mp hi).2
        exact ⟨⟨i.1 - 4000 * k.1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
  exact hcard.symm.trans (Finset.card_fin 4000)

private lemma disjoint_filter_witnessType {a b : Fin 4} (hab : a ≠ b) :
    Disjoint (Finset.univ.filter (fun i : Fin 16000 ↦ witnessType i = a))
      (Finset.univ.filter (fun i : Fin 16000 ↦ witnessType i = b)) :=
  Finset.disjoint_left.mpr fun _ ha hb ↦
    hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)

private lemma clusterNodes_witnessCStar (c : Fin 2) :
    clusterNodes witnessCStar c =
      Finset.univ.filter (fun i : Fin 16000 ↦ witnessType i = if c = 0 then 0 else 2) ∪
        Finset.univ.filter (fun i : Fin 16000 ↦ witnessType i = if c = 0 then 1 else 3) := by
  ext i
  simp only [mem_clusterNodes_iff, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
    true_and, witnessCStar_eq_of_witnessType]
  rcases fin2_cases c with rfl | rfl <;>
    rcases fin4_cases (witnessType i) with h | h | h | h <;> rw [h] <;> decide

private lemma card_clusterNodes_witnessCStar (c : Fin 2) :
    (clusterNodes witnessCStar c).card = 8000 := by
  have hne : (if c = 0 then (0 : Fin 4) else 2) ≠ (if c = 0 then 1 else 3) := by
    rcases fin2_cases c with rfl | rfl <;> decide
  rw [clusterNodes_witnessCStar c, Finset.card_union_of_disjoint (disjoint_filter_witnessType hne),
    card_filter_witnessType, card_filter_witnessType]

private lemma minClusterSize_witnessCStar :
    minClusterSize witnessCStar = 8000 := by
  rw [minClusterSize_def]
  have himg : (Finset.univ.image (fun c : Fin 2 ↦ (clusterNodes witnessCStar c).card)) =
      {8000} := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨c, hc⟩ ↦ hc ▸ card_clusterNodes_witnessCStar c,
      fun hx ↦ ⟨0, hx ▸ card_clusterNodes_witnessCStar 0⟩⟩
  simp_rw [himg]; exact Finset.min'_singleton 8000

private lemma sum_popGrad_witnessType (k : Fin 4) (w : EuclideanSpace ℝ (Fin 2)) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin 16000 ↦ witnessType i = k),
        popGrad witnessGrad witnessDist i w =
      (4000 : ℝ) • (w - witnessBaseCenter k) := by
  have hc :
      ∑ i ∈ Finset.univ.filter (fun i : Fin 16000 ↦ witnessType i = k),
          popGrad witnessGrad witnessDist i w =
        ∑ _i ∈ Finset.univ.filter (fun i : Fin 16000 ↦ witnessType i = k),
          (w - witnessBaseCenter k) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [popGrad_witness, (Finset.mem_filter.mp hi).2]
  rw [hc, Finset.sum_const, card_filter_witnessType k, ← Nat.cast_smul_eq_nsmul ℝ]; norm_num

private lemma clusterPopGrad_witness (c : Fin 2) (w : EuclideanSpace ℝ (Fin 2)) :
    clusterPopGrad witnessGrad witnessDist witnessCStar c w =
      w - ofCoord ![if c = 0 then (-1 : ℝ) else 1, 0] := by
  rw [clusterPopGrad_def, subsetPopGrad_def, card_clusterNodes_witnessCStar c,
    clusterNodes_witnessCStar c]
  have hne : (if c = 0 then (0 : Fin 4) else 2) ≠ (if c = 0 then 1 else 3) := by
    rcases fin2_cases c with rfl | rfl <;> decide
  rw [Finset.sum_union (disjoint_filter_witnessType hne), sum_popGrad_witnessType,
    sum_popGrad_witnessType]
  rcases fin2_cases c with rfl | rfl <;>
    (ext r; rcases fin2_cases r with rfl | rfl <;> simp [witnessBaseCenter] <;> ring)

private lemma witnessBaseCenter_same_le {a b : Fin 4} (hab : (a.1 < 2) ↔ (b.1 < 2)) :
    ‖witnessBaseCenter a - witnessBaseCenter b‖ ≤ 1 / 2048 := by
  have hsq : ‖witnessBaseCenter a - witnessBaseCenter b‖ ^ 2 ≤ (1 / 2048 : ℝ) ^ 2 := by
    rw [norm_sq_eq_sum_coord_sq, Fin.sum_univ_two]
    rcases fin4_cases a with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases b with rfl | rfl | rfl | rfl
    all_goals first
      | (exfalso; revert hab; decide)
      | (simp [witnessBaseCenter]; done)
      | (simp [witnessBaseCenter]; norm_num)
  have hle := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by norm_num)] at hle

private lemma witnessBaseCenter_diff_ge {a b : Fin 4} (hab : ¬((a.1 < 2) ↔ (b.1 < 2))) :
    2 ≤ ‖witnessBaseCenter a - witnessBaseCenter b‖ := by
  have habs : (2 : ℝ) ≤ |coord (witnessBaseCenter a - witnessBaseCenter b) 0| := by
    rcases fin4_cases a with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases b with rfl | rfl | rfl | rfl
    all_goals first | (exfalso; apply hab; decide) | (simp [witnessBaseCenter]; norm_num)
  exact habs.trans (abs_coord_le_norm _ 0)

private lemma isClusteringStructure_witness :
    IsClusteringStructure
      (nodeMinimizer witnessLoss witnessDist
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (5 / 2)))
      witnessCStar (1 / 2048) 2 := by
  refine ⟨by norm_num, by norm_num, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [nodeMinimizer_witness, nodeMinimizer_witness]
    refine witnessBaseCenter_same_le ?_
    have h1 := witnessCStar_eq_of_witnessType i
    have h2 := witnessCStar_eq_of_witnessType j
    rw [hij, h2] at h1
    by_cases ha : (witnessType i).1 < 2 <;> by_cases hb : (witnessType j).1 < 2 <;>
      simp [ha, hb] at h1 <;> simp [ha, hb]
  · rw [nodeMinimizer_witness, nodeMinimizer_witness]
    refine witnessBaseCenter_diff_ge fun heq ↦ hij ?_
    rw [witnessCStar_eq_of_witnessType, witnessCStar_eq_of_witnessType]
    by_cases ha : (witnessType i).1 < 2 <;> simp [ha, heq.mp, mt heq.mpr]

private def witnessDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (5 / 2)

private def witnessLcoord : Fin 2 → ℝ := fun _ ↦ 5

private def witnessN : Fin 16000 → ℕ := fun _ ↦ 10 ^ 10

private def witnessW₀ : EuclideanSpace ℝ (Fin 2) := 0

private lemma witnessDomain_eq :
    witnessDomain = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (5 / 2) := rfl

private lemma witnessW₀_mem : witnessW₀ ∈ witnessDomain := by
  rw [witnessDomain_eq, witnessW₀, Metric.mem_closedBall, dist_zero_right, norm_zero]
  norm_num

private def witnessSamp (i : Fin 16000) (j : Fin (witnessN i)) : WitnessZ :=
  if j.1 < 5 * 10 ^ 9 then witnessZPlus (witnessType i) else witnessZMinus (witnessType i)

private lemma sum_fin_eq_two_mul_ite {E : Type*} [AddCommMonoid E] {n k : ℕ} (hn : n = 2 * k)
    (a b : E) :
    ∑ j : Fin n, (if j.1 < k then a else b) = k • a + k • b := by
  subst hn
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
  have h1 : (Finset.univ.filter (fun j : Fin (2 * k) ↦ j.1 < k)).card = k := by
    have hcard : (Finset.univ : Finset (Fin k)).card =
        (Finset.univ.filter (fun j : Fin (2 * k) ↦ j.1 < k)).card :=
      Finset.card_bij (fun (x : Fin k) _ ↦ (⟨x.1, by omega⟩ : Fin (2 * k)))
        (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun y hy ↦ ⟨⟨y.1, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
    exact hcard.symm.trans (Finset.card_fin k)
  have h2 : (Finset.univ.filter (fun j : Fin (2 * k) ↦ ¬ j.1 < k)).card = k := by
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * k))))
      (p := fun j : Fin (2 * k) ↦ j.1 < k)
    rw [h1, Finset.card_fin] at htot
    omega
  rw [h1, h2]

private lemma empGrad_witnessSamp (i : Fin 16000) (w : EuclideanSpace ℝ (Fin 2)) :
    empGrad witnessGrad witnessN witnessSamp i w = popGrad witnessGrad witnessDist i w := by
  have hfn : (fun j : Fin (witnessN i) ↦ witnessGrad w (witnessSamp i j)) =
      fun j : Fin (witnessN i) ↦
        if j.1 < 5 * 10 ^ 9 then w - (witnessZPlus (witnessType i)).1
        else w - (witnessZMinus (witnessType i)).1 := by
    funext j
    dsimp only [witnessGrad, witnessSamp]
    split_ifs <;> rfl
  have hN_eq : witnessN i = 2 * (5 * 10 ^ 9) := by rw [witnessN]; norm_num
  have hsum : ∑ j : Fin (witnessN i), witnessGrad w (witnessSamp i j) =
      ((5 * 10 ^ 9 : ℕ) : ℝ) • (w - (witnessZPlus (witnessType i)).1) +
        ((5 * 10 ^ 9 : ℕ) : ℝ) • (w - (witnessZMinus (witnessType i)).1) := by
    rw [hfn, sum_fin_eq_two_mul_ite hN_eq, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ]
  have hNi : (witnessN i : ℝ) = (10 ^ 10 : ℝ) := by rw [witnessN]; norm_num
  rw [empGrad_def, popGrad_witness, hsum, hNi]
  ext r
  simp only [coord_smul, coord_add, coord_sub, witnessZPlus, witnessZMinus]
  norm_num; ring

private lemma exp_neg_100_le : Real.exp (-100) ≤ (2 : ℝ) ^ (-100 : ℤ) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpow : (2 : ℝ) ^ (100 : ℕ) ≤ Real.exp 100 := by
    calc (2 : ℝ) ^ (100 : ℕ) ≤ (Real.exp 1) ^ (100 : ℕ) := pow_le_pow_left₀ zero_le_two h2 100
      _ = Real.exp ((100 : ℕ) * 1) := (Real.exp_nat_mul 1 100).symm
      _ = Real.exp 100 := by norm_num
  rw [Real.exp_neg, zpow_neg]
  exact inv_anti₀ (by positivity) (by simpa using hpow)

private lemma rpow20_mul_five : (1 - (1 : ℝ) * (1 / 2)) ^ ((20 : ℕ) / 2 : ℝ) * 5 = 5 / 1024 := by
  rw [show (1 - (1 : ℝ) * (1 / 2)) = 1 / 2 by norm_num,
    show (((20 : ℕ) : ℝ) / 2) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

private lemma isRegularSampleLoss_witness_domain :
    IsRegularSampleLoss witnessDomain 1 2 witnessLcoord witnessLoss witnessGrad := by
  rw [witnessDomain_eq, show witnessLcoord = fun _ ↦ 5 from rfl]
  exact isRegularSampleLoss_witness

private lemma isClusteringStructure_witness_domain :
    IsClusteringStructure (nodeMinimizer witnessLoss witnessDist witnessDomain)
      witnessCStar (1 / 2048) 2 := by
  rw [witnessDomain_eq]
  exact isClusteringStructure_witness

private lemma witness_isBoundedClosedConvex :
    IsBoundedClosedConvex witnessDomain 5 := by
  rw [witnessDomain_eq]
  refine ⟨⟨0, by simp; norm_num⟩, Metric.isClosed_closedBall,
    convex_closedBall 0 (5 / 2), by norm_num, fun x hx y hy ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hx hy
  exact (norm_sub_le x y).trans (by linarith)

private lemma witness_hf_meas (i : Fin 16000) (w : EuclideanSpace ℝ (Fin 2)) :
    AEStronglyMeasurable (witnessLoss w) (witnessDist i) :=
  (ProbabilityTheory.integrable_bernoulliMeasure _ _ _ _).aestronglyMeasurable

private lemma witness_hf_int (i : Fin 16000) :
    ∃ w ∈ witnessDomain, Integrable (witnessLoss w) (witnessDist i) :=
  ⟨0, by rw [witnessDomain_eq]; simp; norm_num,
    ProbabilityTheory.integrable_bernoulliMeasure _ _ _ _⟩

private lemma minSampleSize_witnessN : minSampleSize witnessN = 10 ^ 10 := by
  rw [minSampleSize_def]
  have himg : Finset.univ.image witnessN = {10 ^ 10} := by
    ext x; simp [witnessN, eq_comm]
  simp_rw [himg]; exact Finset.min'_singleton _

private lemma minSampleSize_witnessN_pos : 0 < minSampleSize witnessN := by
  rw [minSampleSize_witnessN]; positivity

private lemma minClusterSize_witnessCStar_ge : 5000 ≤ minClusterSize witnessCStar := by
  rw [minClusterSize_witnessCStar]; norm_num

private lemma witness_t_le_five_eighths :
    ((5000 : ℕ) : ℝ) ≤ (5 / 8 : ℝ) * (minClusterSize witnessCStar : ℝ) := by
  rw [minClusterSize_witnessCStar]; norm_num

private lemma euclidLipNorm_witnessLcoord : euclidLipNorm witnessLcoord = Real.sqrt 50 := by
  rw [euclidLipNorm_def, Fin.sum_univ_two]; norm_num [witnessLcoord]

private lemma euclidLipNorm_witnessLcoord_pos : 0 < euclidLipNorm witnessLcoord := by
  rw [euclidLipNorm_witnessLcoord]; positivity

private lemma euclidLipNorm_witnessLcoord_lt : euclidLipNorm witnessLcoord < 8 := by
  rw [euclidLipNorm_witnessLcoord, Real.sqrt_lt' (by norm_num)]; norm_num

private lemma sqrt2_mul_le {c : ℝ} (hc : 0 ≤ c) : Real.sqrt ((2 : ℕ) : ℝ) * c ≤ 2 * c :=
  mul_le_mul_of_nonneg_right
    (by rw [Nat.cast_ofNat, Real.sqrt_le_left (by norm_num)]; norm_num) hc

private lemma witness_het :
    ∀ w ∈ witnessDomain, ∀ (c : Fin 2) (i : Fin 16000), witnessCStar i = c → ∀ k : Fin 2,
      |coord (popGrad witnessGrad witnessDist i w -
        clusterPopGrad witnessGrad witnessDist witnessCStar c w) k| ≤ (1 / 4096 : ℝ) := by
  intro w _ c i hci k
  rw [popGrad_witness, clusterPopGrad_witness, ← hci, witnessCStar_eq_of_witnessType]
  rcases fin4_cases (witnessType i) with ht | ht | ht | ht <;>
    rcases fin2_cases k with rfl | rfl <;> rw [ht] <;> simp [witnessBaseCenter]

private lemma witness_nd_tail :
    2 * ((16000 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) * (1 + 2 * 5 / (1 / 1000)) ^ (2 : ℕ) *
      Real.exp (-(minSampleSize witnessN : ℝ) * (1 / 1000) ^ 2 /
        (2 * euclidLipNorm witnessLcoord ^ 2)) ≤
    1 / 1000 := by
  have hsq : euclidLipNorm witnessLcoord ^ 2 = 50 := by
    rw [euclidLipNorm_witnessLcoord, Real.sq_sqrt (by norm_num)]
  have hex : Real.exp (-(minSampleSize witnessN : ℝ) * (1 / 1000) ^ 2 /
      (2 * euclidLipNorm witnessLcoord ^ 2)) ≤ Real.exp (-100) := by
    refine Real.exp_le_exp.mpr ?_; rw [minSampleSize_witnessN, hsq]; norm_num
  have h1 : 2 * ((16000 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) * (1 + 2 * 5 / (1 / 1000)) ^ (2 : ℕ) *
      Real.exp (-100) ≤ 1 / 1000 :=
    (mul_le_mul_of_nonneg_left exp_neg_100_le (by norm_num)).trans (by norm_num)
  exact (mul_le_mul_of_nonneg_left hex (by norm_num)).trans h1

private lemma witness_q_base :
    2 * ((2 : ℕ) : ℝ) * (1 + 2 * 5 / (1 / 1000)) ^ (2 : ℕ) *
      Real.exp (-(minSampleSize witnessN : ℝ) * (1 / 1000) ^ 2 /
        (2 * euclidLipNorm witnessLcoord ^ 2)) ≤
    1 / 1000 :=
  (mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le).trans witness_nd_tail

private lemma witness_q_survive :
    2 * ((2 : ℕ) : ℝ) * (1 + 2 * 5 / (1 / 1000)) ^ (2 : ℕ) *
      Real.exp (-(minSampleSize witnessN : ℝ) * (1 / 1000) ^ 2 /
        (2 * euclidLipNorm witnessLcoord ^ 2)) ≤
    (minClusterSize witnessCStar : ℝ) / (16 * ((16000 : ℕ) : ℝ)) :=
  witness_q_base.trans (by rw [minClusterSize_witnessCStar]; norm_num)

private lemma witness_q_imp :
    2 * ((2 : ℕ) : ℝ) * (1 + 2 * 5 / (1 / 1000)) ^ (2 : ℕ) *
      Real.exp (-(minSampleSize witnessN : ℝ) * (1 / 1000) ^ 2 /
        (2 * euclidLipNorm witnessLcoord ^ 2)) ≤
    (3 / 8 : ℝ) * ((5000 : ℕ) : ℝ) / (8 * ((16000 : ℕ) : ℝ)) :=
  witness_q_base.trans (by norm_num)

private lemma witness_margin_init :
    Real.sqrt ((2 : ℕ) : ℝ) * (1 / 1000) + 2 * 2 * (1 / 1000) <
      ((1 : ℝ) / 2) * (min ((1 : ℝ) - 1 / 2048) (2 - 1) / 2 -
        (1 - 1 * (1 / 2)) ^ ((20 : ℕ) / 2 : ℝ) * 5) := by
  rw [rpow20_mul_five, show min ((1 : ℝ) - 1 / 2048) (2 - 1) = 2047 / 2048 by norm_num]
  linarith only [sqrt2_mul_le (by norm_num : (0 : ℝ) ≤ 1 / 1000)]

private lemma witness_gap_recluster :
    2 * (((1 - (1 : ℝ) * (1 / 2)) ^ ((20 : ℕ) / 2 : ℝ) * 5 +
        (2 / 1) * (Real.sqrt ((2 : ℕ) : ℝ) * (1 / 1000) + 2 * 2 * (1 / 1000))) +
        Real.sqrt (2 * euclidLipNorm witnessLcoord * (1 / 2048) / 1) +
        ((1 - (1 : ℝ) * (1 / 2)) ^ ((20 : ℕ) / 2 : ℝ) * 5 +
          (2 / 1) * (Real.sqrt ((2 : ℕ) : ℝ) *
            (((1 / 1000) + 3 * (3 / 8) * (1 / 1000)) / (1 - 2 * (3 / 8)) +
              ((1 + 3 * (3 / 8)) / (1 - 2 * (3 / 8))) *
                (2 * 2 * (1 / 1000) + 1 / 4096))))) < 2 := by
  have hB_lt : Real.sqrt (2 * euclidLipNorm witnessLcoord * (1 / 2048) / 1) < 1 / 8 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith [euclidLipNorm_witnessLcoord_lt]
  have hs2_init := sqrt2_mul_le (by norm_num : (0 : ℝ) ≤ 1 / 1000)
  have hs2_cl := sqrt2_mul_le (by norm_num :
    (0 : ℝ) ≤ ((1 / 1000 : ℝ) + 3 * (3 / 8) * (1 / 1000)) / (1 - 2 * (3 / 8)) +
      ((1 + 3 * (3 / 8)) / (1 - 2 * (3 / 8))) * (2 * 2 * (1 / 1000) + 1 / 4096))
  rw [rpow20_mul_five]; linarith only [hs2_init, hs2_cl, hB_lt]

private lemma witness_gap_merge :
    Real.sqrt (2 * euclidLipNorm witnessLcoord * (1 / 2048) / 1) +
      ((1 - (1 : ℝ) * (1 / 2)) ^ ((20 : ℕ) / 2 : ℝ) * 5 +
        (2 / 1) * (Real.sqrt ((2 : ℕ) : ℝ) *
          (((1 / 1000) + 3 * (3 / 8) * (1 / 1000)) / (1 - 2 * (3 / 8)) +
            ((1 + 3 * (3 / 8)) / (1 - 2 * (3 / 8))) * (2 * 2 * (1 / 1000) + 1 / 4096)))) <
      min ((1 : ℝ) - 1 / 2048) (2 - 1) / 2 := by
  have hB_lt : Real.sqrt (2 * euclidLipNorm witnessLcoord * (1 / 2048) / 1) < 1 / 8 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith [euclidLipNorm_witnessLcoord_lt]
  have hs2_cl := sqrt2_mul_le (by norm_num :
    (0 : ℝ) ≤ ((1 / 1000 : ℝ) + 3 * (3 / 8) * (1 / 1000)) / (1 - 2 * (3 / 8)) +
      ((1 + 3 * (3 / 8)) / (1 - 2 * (3 / 8))) * (2 * 2 * (1 / 1000) + 1 / 4096))
  rw [rpow20_mul_five, show min ((1 : ℝ) - 1 / 2048) (2 - 1) = 2047 / 2048 by norm_num]
  linarith only [hs2_cl, hB_lt]

private lemma witness_omegaStar_le (i : Fin 16000) :
    ‖clusterMinimizer witnessLoss witnessDist witnessDomain witnessCStar (witnessCStar i) -
        nodeMinimizer witnessLoss witnessDist witnessDomain i‖ ≤
      Real.sqrt (2 * euclidLipNorm witnessLcoord * (1 / 2048) / 1) := by
  have : ∀ j, IsProbabilityMeasure (witnessDist j) := isProbabilityMeasure_witnessDist
  exact norm_clusterMinimizer_sub_nodeMinimizer_le isRegularSampleLoss_witness_domain witnessDist
    witness_hf_meas witness_hf_int witness_isBoundedClosedConvex
    isClusteringStructure_witness_domain i

private lemma witness_prob_bad_lt :
    (globalMeasure witnessDist witnessN).real
      {samp : (i : Fin 16000) → Fin (witnessN i) → WitnessZ |
        ¬ EquivOptClustering
          (oneShotCluster 1 5000
            (localTrainGD witnessDomain witnessGrad witnessN samp (1 / 2) 20 witnessW₀))
          witnessCStar} < 1 / 4 := by
  have : ∀ i, IsProbabilityMeasure (witnessDist i) := isProbabilityMeasure_witnessDist
  have hle := measureReal_not_equivOptClustering_oneShot_le isRegularSampleLoss_witness_domain
    witnessDist witness_hf_meas witness_hf_int witness_isBoundedClosedConvex witnessN
    minSampleSize_witnessN_pos euclidLipNorm_witnessLcoord_pos isClusteringStructure_witness_domain
    minClusterSize_witnessCStar_ge (by norm_num) le_rfl witnessW₀_mem 20 (by norm_num) (by norm_num)
    witness_margin_init
  exact (hle.trans witness_nd_tail).trans_lt (by norm_num)

private lemma witness_prob_good_gt :
    (3 / 4 : ℝ) < (globalMeasure witnessDist witnessN).real
      {samp : (i : Fin 16000) → Fin (witnessN i) → WitnessZ |
        EquivOptClustering
          (oneShotCluster 1 5000
            (localTrainGD witnessDomain witnessGrad witnessN samp (1 / 2) 20 witnessW₀))
          witnessCStar} := by
  have : ∀ i, IsProbabilityMeasure (witnessDist i) := isProbabilityMeasure_witnessDist
  have hnm := nullMeasurableSet_oneShotCluster_preimage (η := (1 / 2 : ℝ))
    isRegularSampleLoss_witness_domain witnessDist witness_hf_meas witnessN 1 5000 witnessW₀ 20
    (fun 𝒞 ↦ EquivOptClustering 𝒞 witnessCStar)
  have hcompl := MeasureTheory.probReal_compl_eq_one_sub₀ hnm
  have heq :
      {samp : (i : Fin 16000) → Fin (witnessN i) → WitnessZ |
        EquivOptClustering
          (oneShotCluster 1 5000
            (localTrainGD witnessDomain witnessGrad witnessN samp (1 / 2) 20 witnessW₀))
          witnessCStar}ᶜ =
      {samp : (i : Fin 16000) → Fin (witnessN i) → WitnessZ |
        ¬ EquivOptClustering
          (oneShotCluster 1 5000
            (localTrainGD witnessDomain witnessGrad witnessN samp (1 / 2) 20 witnessW₀))
          witnessCStar} := rfl
  rw [heq] at hcompl
  linarith only [hcompl, witness_prob_bad_lt]

private lemma witness_prob_missing_lt :
    (globalMeasure witnessDist witnessN).real
      {samp : (i : Fin 16000) → Fin (witnessN i) → WitnessZ |
        ∃ c : Fin 2, ¬ ∃ a ∈ activeClusters
            (oneShotCluster 1 5000
              (localTrainGD witnessDomain witnessGrad witnessN samp (1 / 2) 20 witnessW₀)),
          IsClusterLabel
            (oneShotCluster 1 5000
              (localTrainGD witnessDomain witnessGrad witnessN samp (1 / 2) 20 witnessW₀))
            witnessCStar (some a) c} < 1 / 16 := by
  have : ∀ i, IsProbabilityMeasure (witnessDist i) := isProbabilityMeasure_witnessDist
  have he1 :
      Real.exp (-(minClusterSize witnessCStar : ℝ) ^ 2 / (128 * ((16000 : ℕ) : ℝ))) < 1 / 16 := by
    rw [minClusterSize_witnessCStar,
      show -((8000 : ℕ) : ℝ) ^ 2 / (128 * ((16000 : ℕ) : ℝ)) = -(31.25 : ℝ) by norm_num,
      Real.exp_neg]
    have hlexp : (32 : ℝ) ≤ Real.exp 31.25 := by linarith [Real.add_one_le_exp (31.25 : ℝ)]
    exact (inv_anti₀ (by norm_num) hlexp).trans_lt (by norm_num)
  exact (measureReal_missing_clusterLabel_oneShot_le isRegularSampleLoss_witness_domain witnessDist
    witness_hf_meas witness_hf_int witness_isBoundedClosedConvex witnessN
    minSampleSize_witnessN_pos euclidLipNorm_witnessLcoord_pos isClusteringStructure_witness_domain
    witness_t_le_five_eighths (by norm_num) le_rfl witnessW₀_mem 20 (by norm_num) (by norm_num)
    witness_margin_init witness_q_survive).trans_lt he1

private lemma witness_prob_impurity_lt :
    (globalMeasure witnessDist witnessN).real
      {samp : (i : Fin 16000) → Fin (witnessN i) → WitnessZ |
        ∃ a ∈ activeClusters
            (oneShotCluster 1 5000
              (localTrainGD witnessDomain witnessGrad witnessN samp (1 / 2) 20 witnessW₀)),
          ¬ ∃ cMax : Fin 2,
            IsClusterLabel
              (oneShotCluster 1 5000
                (localTrainGD witnessDomain witnessGrad witnessN samp (1 / 2) 20 witnessW₀))
              witnessCStar (some a) cMax ∧
            (((clusterNodes
                (oneShotCluster 1 5000
                  (localTrainGD witnessDomain witnessGrad witnessN samp (1 / 2) 20 witnessW₀))
                (some a)).filter (fun i ↦ witnessCStar i ≠ cMax)).card : ℝ) <
              (3 / 8 : ℝ) * ((clusterNodes
                (oneShotCluster 1 5000
                  (localTrainGD witnessDomain witnessGrad witnessN samp (1 / 2) 20 witnessW₀))
                (some a)).card : ℝ)} < 1 / 6 := by
  have : ∀ i, IsProbabilityMeasure (witnessDist i) := isProbabilityMeasure_witnessDist
  have he2 :
      Real.exp (-(3 / 8 : ℝ) ^ 2 * ((5000 : ℕ) : ℝ) ^ 2 / (32 * ((16000 : ℕ) : ℝ))) < 1 / 6 := by
    refine (Real.exp_le_exp.mpr
      (show -(3 / 8 : ℝ) ^ 2 * ((5000 : ℕ) : ℝ) ^ 2 / (32 * ((16000 : ℕ) : ℝ)) ≤ -6 by
        norm_num)).trans_lt ?_
    rw [Real.exp_neg]
    have hlexp : (7 : ℝ) ≤ Real.exp 6 := by linarith [Real.add_one_le_exp (6 : ℝ)]
    exact (inv_anti₀ (by norm_num) hlexp).trans_lt (by norm_num)
  exact (measureReal_impurity_ge_oneShot_le isRegularSampleLoss_witness_domain witnessDist
    witness_hf_meas witness_hf_int witness_isBoundedClosedConvex witnessN
    minSampleSize_witnessN_pos euclidLipNorm_witnessLcoord_pos isClusteringStructure_witness_domain
    (by norm_num) (by norm_num) 5000 (by norm_num) le_rfl witnessW₀_mem 20 (by norm_num)
    (by norm_num) witness_margin_init witness_q_imp).trans_lt he2

private lemma witness_refine_step_ok (instm : NeZero 16000) :
    let wLocal :=
      localTrainGD witnessDomain witnessGrad witnessN witnessSamp (1 / 2) 20 witnessW₀
    let 𝒞₀ := oneShotCluster 1 5000 wLocal
    EquivOptClustering 𝒞₀ witnessCStar ∧
      let res := @refineStep 2 16000 instm WitnessZ witnessDomain witnessGrad witnessN
        witnessSamp wLocal (3 / 8) (1 / 2) 1 5000 20 witnessW₀ 𝒞₀
      EquivOptClustering res.1 witnessCStar ∧
        ∀ i : Fin 16000, ∃ rep : Fin 16000, res.1 i = some rep ∧
          ‖res.2 rep - clusterMinimizer witnessLoss witnessDist witnessDomain witnessCStar
              (witnessCStar i)‖ ≤
            (1 - (1 : ℝ) * (1 / 2)) ^ (((20 : ℕ) : ℝ) / 2) * 5 +
              (2 / (1 : ℝ)) * (Real.sqrt ((2 : ℕ) : ℝ) *
                (((1 / 1000 : ℝ) + 3 * (3 / 8) * (1 / 1000)) / (1 - 2 * (3 / 8)) +
                  ((1 + 3 * (3 / 8)) / (1 - 2 * (3 / 8))) *
                    (2 * 2 * (1 / 1000) + 1 / 4096))) := by
  have : ∀ i, IsProbabilityMeasure (witnessDist i) := isProbabilityMeasure_witnessDist
  obtain ⟨N, _, _, hNcov, _⟩ :=
    exists_finset_isCover_of_isBoundedClosedConvex witness_isBoundedClosedConvex
      (by norm_num : (0 : ℝ) < 1 / 1000)
  have hnot_node : ∀ i : Fin 16000,
      witnessSamp i ∉ nodeNetBadEvent witnessGrad witnessDist witnessN i N (1 / 1000) := by
    intro i ⟨v, _, k, hge⟩
    have heq := empGrad_witnessSamp i v
    rw [empGrad_eq_localEmpGrad] at heq
    rw [heq, sub_self, coord_zero, abs_zero] at hge; linarith
  have hnode := fun i ↦ norm_localTrainGD_sub_le_of_notMem_nodeNetBadEvent
    isRegularSampleLoss_witness_domain witnessDist witness_hf_meas witness_hf_int
    witness_isBoundedClosedConvex (by norm_num) (by norm_num) (by norm_num) le_rfl witnessW₀_mem
    witnessN i hNcov (hnot_node i) 20
  have hs2_init := sqrt2_mul_le (by norm_num : (0 : ℝ) ≤ 1 / 1000)
  have hinit : ∀ i : Fin 16000,
      ‖localTrainGD witnessDomain witnessGrad witnessN witnessSamp (1 / 2) 20 witnessW₀ i -
          nodeMinimizer witnessLoss witnessDist witnessDomain i‖ <
        min ((1 : ℝ) - 1 / 2048) (2 - 1) / 2 := fun i ↦ by
    have h1 := hnode i
    rw [rpow20_mul_five] at h1
    rw [show min ((1 : ℝ) - 1 / 2048) (2 - 1) = 2047 / 2048 by norm_num]
    linarith only [h1, hs2_init]
  have h𝒞₀ := oneShotCluster_equivOptClustering isClusteringStructure_witness_domain (t := 5000)
    minClusterSize_witnessCStar_ge hinit
  have hω : ∀ c : Fin 2, (clusterNodes witnessCStar c).Nonempty →
      ‖trimmedMeanGD witnessDomain witnessGrad witnessN witnessSamp (3 / 8) (1 / 2) 20 witnessW₀
            (clusterNodes witnessCStar c) -
          clusterMinimizer witnessLoss witnessDist witnessDomain witnessCStar c‖ ≤
        (1 - (1 : ℝ) * (1 / 2)) ^ ((20 : ℕ) / 2 : ℝ) * 5 +
          (2 / 1) * (Real.sqrt ((2 : ℕ) : ℝ) *
            (((1 / 1000) + 3 * (3 / 8) * (1 / 1000)) / (1 - 2 * (3 / 8)) +
              ((1 + 3 * (3 / 8)) / (1 - 2 * (3 / 8))) * (2 * 2 * (1 / 1000) + 1 / 4096))) := by
    intro c hc_ne
    let S := clusterNodes witnessCStar c
    have hnot_cl : witnessSamp ∉
        clusterNetBadEvent witnessGrad witnessDist witnessN S N (1 / 1000) (1 / 1000) := by
      intro hbad
      rcases hbad with ⟨v, _, k, hge⟩ | ⟨i, _, hnode_bad⟩
      · have hz : ∑ i ∈ S, coord (empGrad witnessGrad witnessN witnessSamp i v -
            popGrad witnessGrad witnessDist i v) k = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by rw [empGrad_witnessSamp i v, sub_self, coord_zero]
        rw [hz, mul_zero, abs_zero] at hge; linarith
      · exact hnot_node i hnode_bad
    have hcard_self : ((S \ S).card : ℝ) ≤ (3 / 8 : ℝ) * (S.card : ℝ) := by
      rw [Finset.sdiff_self, Finset.card_empty, Nat.cast_zero]; positivity
    exact norm_trimmedMeanGD_sub_clusterMinimizer_le (δ := 1 / 1000) (H_grad := 1 / 4096)
      (r := 1 / 1000) (s := 1 / 1000) (β := 3 / 8) (η := 1 / 2)
      isRegularSampleLoss_witness_domain witnessDist witness_hf_meas witness_hf_int
      witness_isBoundedClosedConvex (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) le_rfl witnessW₀_mem witnessCStar c hc_ne S S
      hc_ne Finset.Subset.rfl hc_ne hcard_self
      (fun w hw i hi k ↦ witness_het w hw c i (mem_clusterNodes_iff.mp hi) k)
      witnessN hNcov hnot_cl 20
  have hω' : ∀ c : Fin 2, (clusterNodes witnessCStar c).Nonempty →
      ‖trimmedMeanGD witnessDomain witnessGrad witnessN witnessSamp (3 / 8) (1 / 2) 20 witnessW₀
            (clusterNodes witnessCStar c) -
          clusterMinimizer witnessLoss witnessDist witnessDomain witnessCStar c‖ ≤
        (1 - (1 : ℝ) * (1 / 2)) ^ (((20 : ℕ) : ℝ) / 2) * 5 +
          (2 / (1 : ℝ)) * (Real.sqrt ((2 : ℕ) : ℝ) *
            (((1 / 1000 : ℝ) + 3 * (3 / 8) * (1 / 1000)) / (1 - 2 * (3 / 8)) +
              ((1 + 3 * (3 / 8)) / (1 - 2 * (3 / 8))) *
                (2 * 2 * (1 / 1000) + 1 / 4096))) := by
    intro c hc_ne
    refine (hω c hc_ne).trans_eq ?_
    norm_num
  exact ⟨h𝒞₀, refineStep_preserves_equivOptClustering (thresh := 1) (t := 5000)
    isClusteringStructure_witness_domain (Real.sqrt_nonneg _) h𝒞₀ witness_omegaStar_le hω' hnode
    (fun c _ ↦ by rw [card_clusterNodes_witnessCStar c]; norm_num)
    witness_gap_recluster witness_gap_merge⟩

/-- Joint intended-domain non-vacuity witness for the standing assumptions of `arXiv:2210.11538v1`,
the volumetric `ONE_SHOT` guarantees in `InitProb.lean`, the cluster-minimizer bound in
`Calculus.lean`, and the separation margins and fixed-point `refineStep` recovery in `Refine.lean`,
realized on a 2D, 2-cluster (`m = 16000`, `c_min = 8000`, `t = 5000`, `n _ = 10^10`,
`α = β = 3/8`, `μ = 1`, `L = 2`, `η = 1/2`, `T = 20`) quadratic federated learning system with
`ε₁ = 1/2048 > 0`, `H_grad = 1/4096 > 0`, and nontrivial Bernoulli client distributions. -/
theorem exists_nondegenerate_standing_witness :
    ∃ (d m C : ℕ) (_ : NeZero d) (_ : NeZero m) (_ : NeZero C)
      (𝒵 : Type) (_ : MeasurableSpace 𝒵)
      (𝒲 : Set (EuclideanSpace ℝ (Fin d)))
      (μ L D ε₁ ε₂ thresh α β η H_grad δ_init r_init δ_cl r_cl s_cl δ_node r_node : ℝ)
      (Lcoord : Fin d → ℝ)
      (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
      (gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
      (𝒟 : Fin m → Measure 𝒵) (_ : ∀ i, IsProbabilityMeasure (𝒟 i))
      (n : Fin m → ℕ) (CStar : Fin m → Fin C) (t : ℕ)
      (w₀ : EuclideanSpace ℝ (Fin d)) (T : ℕ),
      1 < C ∧ 0 < T ∧ 0 < ε₁ ∧ 0 < H_grad ∧ μ < L ∧
      IsRegularSampleLoss 𝒲 μ L Lcoord f gradF ∧
      (∀ i w, AEStronglyMeasurable (f w) (𝒟 i)) ∧
      (∀ i, ∃ w ∈ 𝒲, Integrable (f w) (𝒟 i)) ∧
      IsBoundedClosedConvex 𝒲 D ∧
      0 < minSampleSize n ∧
      0 < euclidLipNorm Lcoord ∧
      IsClusteringStructure (nodeMinimizer f 𝒟 𝒲) CStar ε₁ ε₂ ∧
      (∀ w ∈ 𝒲, ∀ (c : Fin C) (i : Fin m), CStar i = c → ∀ k : Fin d,
        |coord (popGrad gradF 𝒟 i w - clusterPopGrad gradF 𝒟 CStar c w) k| ≤ H_grad) ∧
      0 < t ∧ (t : ℝ) ≤ (5 / 8 : ℝ) * (minClusterSize CStar : ℝ) ∧
      0 < α ∧ α ≤ β ∧ β < 1 / 2 ∧ 0 ≤ η ∧ η ≤ 1 / L ∧ w₀ ∈ 𝒲 ∧
      0 < δ_init ∧ 0 ≤ r_init ∧
      Real.sqrt d * r_init + 2 * L * δ_init <
        (μ / 2) * (min (thresh - ε₁) (ε₂ - thresh) / 2 - (1 - μ * η) ^ ((T : ℝ) / 2) * D) ∧
      2 * (d : ℝ) * (1 + 2 * D / δ_init) ^ d *
        Real.exp (-(minSampleSize n : ℝ) * r_init ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) ≤
        (minClusterSize CStar : ℝ) / (16 * (m : ℝ)) ∧
      2 * (d : ℝ) * (1 + 2 * D / δ_init) ^ d *
        Real.exp (-(minSampleSize n : ℝ) * r_init ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) ≤
        α * (t : ℝ) / (8 * (m : ℝ)) ∧
      (globalMeasure 𝒟 n).real
        {samp : (i : Fin m) → Fin (n i) → 𝒵 |
          ¬ EquivOptClustering
            (oneShotCluster thresh t (localTrainGD 𝒲 gradF n samp η T w₀)) CStar} < 1 / 4 ∧
      (3 / 4 : ℝ) < (globalMeasure 𝒟 n).real
        {samp : (i : Fin m) → Fin (n i) → 𝒵 |
          EquivOptClustering
            (oneShotCluster thresh t (localTrainGD 𝒲 gradF n samp η T w₀)) CStar} ∧
      (globalMeasure 𝒟 n).real
        {samp : (i : Fin m) → Fin (n i) → 𝒵 |
          ∃ c : Fin C, ¬ ∃ a ∈ activeClusters
              (oneShotCluster thresh t (localTrainGD 𝒲 gradF n samp η T w₀)),
            IsClusterLabel
              (oneShotCluster thresh t (localTrainGD 𝒲 gradF n samp η T w₀))
              CStar (some a) c} < 1 / 16 ∧
      (globalMeasure 𝒟 n).real
        {samp : (i : Fin m) → Fin (n i) → 𝒵 |
          ∃ a ∈ activeClusters
              (oneShotCluster thresh t (localTrainGD 𝒲 gradF n samp η T w₀)),
            ¬ ∃ cMax : Fin C,
              IsClusterLabel
                (oneShotCluster thresh t (localTrainGD 𝒲 gradF n samp η T w₀))
                CStar (some a) cMax ∧
              (((clusterNodes
                  (oneShotCluster thresh t (localTrainGD 𝒲 gradF n samp η T w₀))
                  (some a)).filter (fun i ↦ CStar i ≠ cMax)).card : ℝ) <
                α * ((clusterNodes
                  (oneShotCluster thresh t (localTrainGD 𝒲 gradF n samp η T w₀))
                  (some a)).card : ℝ)} < 1 / 6 ∧
      0 < δ_cl ∧ 0 < δ_node ∧ 0 ≤ r_cl ∧ 0 ≤ s_cl ∧ 0 ≤ r_node ∧
      2 *
        (((1 - μ * η) ^ ((T : ℝ) / 2) * D + (2 / μ) * (Real.sqrt d * r_node + 2 * L * δ_node)) +
          Real.sqrt (2 * euclidLipNorm Lcoord * ε₁ / μ) +
          ((1 - μ * η) ^ ((T : ℝ) / 2) * D +
            (2 / μ) * (Real.sqrt d * ((r_cl + 3 * β * s_cl) / (1 - 2 * β) +
              ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad))))) < ε₂ ∧
      Real.sqrt (2 * euclidLipNorm Lcoord * ε₁ / μ) +
        ((1 - μ * η) ^ ((T : ℝ) / 2) * D +
          (2 / μ) * (Real.sqrt d * ((r_cl + 3 * β * s_cl) / (1 - 2 * β) +
            ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad)))) <
        min (thresh - ε₁) (ε₂ - thresh) / 2 ∧
      (∀ i : Fin m,
        ‖clusterMinimizer f 𝒟 𝒲 CStar (CStar i) - nodeMinimizer f 𝒟 𝒲 i‖ ≤
          Real.sqrt (2 * euclidLipNorm Lcoord * ε₁ / μ)) ∧
      ∃ samp : (i : Fin m) → Fin (n i) → 𝒵,
        let wLocal := localTrainGD 𝒲 gradF n samp η T w₀
        let 𝒞₀ := oneShotCluster thresh t wLocal
        EquivOptClustering 𝒞₀ CStar ∧
          let res := refineStep 𝒲 gradF n samp wLocal β η thresh t T w₀ 𝒞₀
          EquivOptClustering res.1 CStar ∧
            ∀ i : Fin m, ∃ rep : Fin m, res.1 i = some rep ∧
              ‖res.2 rep - clusterMinimizer f 𝒟 𝒲 CStar (CStar i)‖ ≤
                (1 - μ * η) ^ ((T : ℝ) / 2) * D +
                  (2 / μ) * (Real.sqrt d * ((r_cl + 3 * β * s_cl) / (1 - 2 * β) +
                    ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad))) := by
  refine ⟨2, 16000, 2, inferInstance, inferInstance, inferInstance,
    WitnessZ, Subtype.instMeasurableSpace, witnessDomain, ?_⟩
  refine ⟨1, 2, 5, 1 / 2048, 2, 1, 3 / 8, 3 / 8, 1 / 2, 1 / 4096, ?_⟩
  refine ⟨1 / 1000, 1 / 1000, 1 / 1000, 1 / 1000, 1 / 1000, 1 / 1000, 1 / 1000, ?_⟩
  refine ⟨witnessLcoord, witnessLoss, witnessGrad, witnessDist, isProbabilityMeasure_witnessDist,
    witnessN, witnessCStar, 5000, witnessW₀, 20, ?_⟩
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    isRegularSampleLoss_witness_domain, witness_hf_meas, witness_hf_int,
    witness_isBoundedClosedConvex, minSampleSize_witnessN_pos, ?_⟩
  refine ⟨euclidLipNorm_witnessLcoord_pos, isClusteringStructure_witness_domain, witness_het,
    by norm_num, witness_t_le_five_eighths, by norm_num, le_rfl, by norm_num, by norm_num,
    le_rfl, ?_⟩
  refine ⟨witnessW₀_mem, by norm_num, by norm_num, witness_margin_init,
    witness_q_survive, witness_q_imp, witness_prob_bad_lt, witness_prob_good_gt,
    witness_prob_missing_lt, witness_prob_impurity_lt, ?_⟩
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    witness_gap_recluster, witness_gap_merge, witness_omegaStar_le, ?_⟩
  exact ⟨witnessSamp, witness_refine_step_ok inferInstance⟩

private lemma witness_gap_cl_opt_le {r s δ : ℝ}
    (hr : r ≤ 1 / 1000) (hs : s ≤ 1 / 500) (hδ : δ ≤ 1 / 1000)
    (hr0 : 0 ≤ r) (hs0 : 0 ≤ s) (hδ0 : 0 ≤ δ) :
    (1 - (1 : ℝ) * (1 / 2)) ^ ((20 : ℕ) / 2 : ℝ) * 5 +
      (2 / 1) * (Real.sqrt ((2 : ℕ) : ℝ) *
        ((r + 3 * (3 / 8) * s) / (1 - 2 * (3 / 8)) +
          ((1 + 3 * (3 / 8)) / (1 - 2 * (3 / 8))) * (2 * 2 * δ + 1 / 4096))) ≤ 1 / 4 := by
  have hden : (1 - 2 * (3 / 8 : ℝ)) = 1 / 4 := by norm_num
  have hfac : (1 + 3 * (3 / 8 : ℝ)) / (1 - 2 * (3 / 8)) = 17 / 2 := by norm_num
  have hinner : (r + 3 * (3 / 8) * s) / (1 - 2 * (3 / 8)) +
      ((1 + 3 * (3 / 8)) / (1 - 2 * (3 / 8))) * (2 * 2 * δ + 1 / 4096) ≤ 1 / 20 := by
    rw [hfac, hden]
    linarith only [hr, hs, hδ]
  have hinner_nn : 0 ≤ (r + 3 * (3 / 8) * s) / (1 - 2 * (3 / 8)) +
      ((1 + 3 * (3 / 8)) / (1 - 2 * (3 / 8))) * (2 * 2 * δ + 1 / 4096) := by
    rw [hfac, hden]
    linarith only [hr0, hs0, hδ0]
  have hs2 := sqrt2_mul_le hinner_nn
  rw [rpow20_mul_five]
  linarith only [hinner, hs2]

private noncomputable def witnessK : ℝ :=
  (minSampleSize witnessN : ℝ) * (minClusterSize witnessCStar : ℝ) * euclidLipNorm witnessLcoord * 5

private lemma witness_log_le : Real.log (1 + witnessK) ≤ 52 ∧ Real.log (16000 : ℝ) ≤ 14 := by
  have hL_le : euclidLipNorm witnessLcoord ≤ 8 := euclidLipNorm_witnessLcoord_lt.le
  have hK_eq : witnessK = (8000 * 10 ^ 10 * 5 : ℝ) * euclidLipNorm witnessLcoord := by
    dsimp only [witnessK]
    rw [minSampleSize_witnessN, minClusterSize_witnessCStar]
    push_cast
    ring
  have hL_ge : (7 : ℝ) ≤ euclidLipNorm witnessLcoord := by
    rw [euclidLipNorm_witnessLcoord, Real.le_sqrt' (by norm_num)]; norm_num
  have hK_ge : (28 * 10 ^ 14 : ℝ) ≤ witnessK := by rw [hK_eq]; linarith
  have hK_le : witnessK ≤ 32 * 10 ^ 14 := by rw [hK_eq]; linarith
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  constructor
  · have hpow52 : (2 : ℝ) ^ (52 : ℕ) ≤ Real.exp 52 := by
      calc (2 : ℝ) ^ (52 : ℕ) ≤ (Real.exp 1) ^ (52 : ℕ) := pow_le_pow_left₀ zero_le_two h2 52
        _ = Real.exp ((52 : ℕ) * 1) := (Real.exp_nat_mul 1 52).symm
        _ = Real.exp 52 := by norm_num
    have hK52 : 1 + witnessK ≤ Real.exp 52 := by
      have hnum : (1 : ℝ) + 32 * 10 ^ 14 ≤ (2 : ℝ) ^ (52 : ℕ) := by norm_num
      linarith
    exact (Real.log_le_log (by linarith) hK52).trans (by rw [Real.log_exp])
  · have hpow14 : (2 : ℝ) ^ (14 : ℕ) ≤ Real.exp 14 := by
      calc (2 : ℝ) ^ (14 : ℕ) ≤ (Real.exp 1) ^ (14 : ℕ) := pow_le_pow_left₀ zero_le_two h2 14
        _ = Real.exp ((14 : ℕ) * 1) := (Real.exp_nat_mul 1 14).symm
        _ = Real.exp 14 := by norm_num
    have hm14 : (16000 : ℝ) ≤ Real.exp 14 :=
      (by norm_num : (16000 : ℝ) ≤ (2 : ℝ) ^ (14 : ℕ)).trans hpow14
    exact (Real.log_le_log (by norm_num) hm14).trans (by rw [Real.log_exp])

private noncomputable def witnessδOpt : ℝ := 2 * 5 / witnessK

private noncomputable def witnessROpt : ℝ :=
  euclidLipNorm witnessLcoord * Real.sqrt
    (4 * ((2 : ℕ) : ℝ) * Real.log (1 + witnessK) /
      ((minClusterSize witnessCStar : ℝ) * (minSampleSize witnessN : ℝ)))

private noncomputable def witnessSOpt : ℝ :=
  euclidLipNorm witnessLcoord * Real.sqrt
    (2 * (2 * ((2 : ℕ) : ℝ) * Real.log (1 + witnessK) + Real.log ((16000 : ℕ) : ℝ)) /
      (minSampleSize witnessN : ℝ))

private lemma witness_opt_bounds :
    0 ≤ witnessδOpt ∧ witnessδOpt ≤ 1 / 1000 ∧
    0 ≤ witnessROpt ∧ witnessROpt ≤ 1 / 1000 ∧
    0 ≤ witnessSOpt ∧ witnessSOpt ≤ 1 / 500 := by
  dsimp only [witnessδOpt, witnessROpt, witnessSOpt]
  have hL_ge : (7 : ℝ) ≤ euclidLipNorm witnessLcoord := by
    rw [euclidLipNorm_witnessLcoord, Real.le_sqrt' (by norm_num)]; norm_num
  have hK_eq : witnessK = (8000 * 10 ^ 10 * 5 : ℝ) * euclidLipNorm witnessLcoord := by
    dsimp only [witnessK]
    rw [minSampleSize_witnessN, minClusterSize_witnessCStar]
    push_cast
    ring
  have hK_ge : (28 * 10 ^ 14 : ℝ) ≤ witnessK := by rw [hK_eq]; linarith
  have hK_pos : 0 < witnessK := by linarith
  obtain ⟨hlog_le, hlogm_le⟩ := witness_log_le
  have hδ0 : 0 ≤ 2 * 5 / witnessK := by positivity
  have hδ_le : 2 * 5 / witnessK ≤ 1 / 1000 := by rw [div_le_iff₀ hK_pos]; linarith
  have hs_arg_le :
      2 * (2 * ((2 : ℕ) : ℝ) * Real.log (1 + witnessK) + Real.log ((16000 : ℕ) : ℝ)) /
        (minSampleSize witnessN : ℝ) ≤ (1 / 4000 : ℝ) ^ 2 := by
    rw [minSampleSize_witnessN]; push_cast; rw [div_le_iff₀ (by norm_num)]
    linarith only [hlog_le, hlogm_le]
  have hs_le : euclidLipNorm witnessLcoord * Real.sqrt
      (2 * (2 * ((2 : ℕ) : ℝ) * Real.log (1 + witnessK) + Real.log ((16000 : ℕ) : ℝ)) /
        (minSampleSize witnessN : ℝ)) ≤ 1 / 500 := by
    have hsqrt : Real.sqrt
        (2 * (2 * ((2 : ℕ) : ℝ) * Real.log (1 + witnessK) + Real.log ((16000 : ℕ) : ℝ)) /
          (minSampleSize witnessN : ℝ)) ≤ 1 / 4000 := by
      rw [Real.sqrt_le_left (by norm_num)]; exact hs_arg_le
    nlinarith [euclidLipNorm_witnessLcoord_pos, euclidLipNorm_witnessLcoord_lt]
  have hr_arg_le :
      4 * ((2 : ℕ) : ℝ) * Real.log (1 + witnessK) /
        ((minClusterSize witnessCStar : ℝ) * (minSampleSize witnessN : ℝ)) ≤
        (1 / 8000 : ℝ) ^ 2 := by
    rw [minSampleSize_witnessN, minClusterSize_witnessCStar]; push_cast
    rw [div_le_iff₀ (by norm_num)]; linarith only [hlog_le]
  have hr_le : euclidLipNorm witnessLcoord * Real.sqrt
      (4 * ((2 : ℕ) : ℝ) * Real.log (1 + witnessK) /
        ((minClusterSize witnessCStar : ℝ) * (minSampleSize witnessN : ℝ))) ≤ 1 / 1000 := by
    have hsqrt : Real.sqrt
        (4 * ((2 : ℕ) : ℝ) * Real.log (1 + witnessK) /
          ((minClusterSize witnessCStar : ℝ) * (minSampleSize witnessN : ℝ))) ≤ 1 / 8000 := by
      rw [Real.sqrt_le_left (by norm_num)]; exact hr_arg_le
    nlinarith [euclidLipNorm_witnessLcoord_pos, euclidLipNorm_witnessLcoord_lt]
  have hr0 : 0 ≤ euclidLipNorm witnessLcoord * Real.sqrt
      (4 * ((2 : ℕ) : ℝ) * Real.log (1 + witnessK) /
        ((minClusterSize witnessCStar : ℝ) * (minSampleSize witnessN : ℝ))) :=
    mul_nonneg euclidLipNorm_witnessLcoord_pos.le (Real.sqrt_nonneg _)
  have hs0 : 0 ≤ euclidLipNorm witnessLcoord * Real.sqrt
      (2 * (2 * ((2 : ℕ) : ℝ) * Real.log (1 + witnessK) + Real.log ((16000 : ℕ) : ℝ)) /
        (minSampleSize witnessN : ℝ)) :=
    mul_nonneg euclidLipNorm_witnessLcoord_pos.le (Real.sqrt_nonneg _)
  exact ⟨hδ0, hδ_le, hr0, hr_le, hs0, hs_le⟩

private lemma witness_gap_recluster_opt :
    2 *
      (((1 - (1 : ℝ) * (1 / 2)) ^ ((20 : ℕ) / 2 : ℝ) * 5 +
          (2 / 1) * (Real.sqrt ((2 : ℕ) : ℝ) * witnessSOpt + 2 * 2 * witnessδOpt)) +
        Real.sqrt (2 * euclidLipNorm witnessLcoord * (1 / 2048) / 1) +
        ((1 - (1 : ℝ) * (1 / 2)) ^ ((20 : ℕ) / 2 : ℝ) * 5 +
          (2 / 1) * (Real.sqrt ((2 : ℕ) : ℝ) * ((witnessROpt + 3 * (3 / 8) * witnessSOpt) /
            (1 - 2 * (3 / 8)) +
            ((1 + 3 * (3 / 8)) / (1 - 2 * (3 / 8))) * (2 * 2 * witnessδOpt + 1 / 4096))))) < 2 := by
  obtain ⟨hδ0, hδ_le, hr0, hr_le, hs0, hs_le⟩ := witness_opt_bounds
  have hcl := witness_gap_cl_opt_le hr_le hs_le hδ_le hr0 hs0 hδ0
  have hs2 := sqrt2_mul_le hs0
  have hB_lt : Real.sqrt (2 * euclidLipNorm witnessLcoord * (1 / 2048) / 1) < 1 / 8 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith [euclidLipNorm_witnessLcoord_lt]
  have hcl' : (5 / 1024 : ℝ) + 2 * (Real.sqrt ((2 : ℕ) : ℝ) *
      ((witnessROpt + 3 * (3 / 8) * witnessSOpt) / (1 - 2 * (3 / 8)) +
        ((1 + 3 * (3 / 8)) / (1 - 2 * (3 / 8))) * (2 * 2 * witnessδOpt + 1 / 4096))) ≤ 1 / 4 := by
    have hrp1 : (1 - (1 : ℝ) * (1 / 2)) ^ ((20 : ℕ) / 2 : ℝ) * 5 = 5 / 1024 := rpow20_mul_five
    have htwo : (2 : ℝ) / 1 = 2 := by norm_num
    rw [hrp1, htwo] at hcl
    exact hcl
  have h2s : Real.sqrt ((2 : ℕ) : ℝ) * witnessSOpt ≤ 2 * (1 / 500 : ℝ) :=
    hs2.trans (mul_le_mul_of_nonneg_left hs_le zero_le_two)
  have h1 : (5 / 1024 : ℝ) + (2 / 1) * (Real.sqrt ((2 : ℕ) : ℝ) * witnessSOpt +
      2 * 2 * witnessδOpt) ≤ 1 / 4 := by
    rw [show (2 : ℝ) / 1 = 2 by norm_num]
    linarith only [h2s, hδ_le]
  have hrp2 : (1 - (1 : ℝ) * (1 / 2)) ^ ((20 : ℕ) / 2 : ℝ) * 5 = 5 / 1024 := rpow20_mul_five
  have htwo : (2 : ℝ) / 1 = 2 := by norm_num
  rw [hrp2, htwo]
  linarith only [hcl', h1, hB_lt]

private lemma witness_gap_merge_opt :
    Real.sqrt (2 * euclidLipNorm witnessLcoord * (1 / 2048) / 1) +
      ((1 - (1 : ℝ) * (1 / 2)) ^ ((20 : ℕ) / 2 : ℝ) * 5 +
        (2 / 1) * (Real.sqrt ((2 : ℕ) : ℝ) * ((witnessROpt + 3 * (3 / 8) * witnessSOpt) /
          (1 - 2 * (3 / 8)) +
          ((1 + 3 * (3 / 8)) / (1 - 2 * (3 / 8))) * (2 * 2 * witnessδOpt + 1 / 4096)))) <
      min ((1 : ℝ) - 1 / 2048) (2 - 1) / 2 := by
  obtain ⟨hδ0, hδ_le, hr0, hr_le, hs0, hs_le⟩ := witness_opt_bounds
  have hcl := witness_gap_cl_opt_le hr_le hs_le hδ_le hr0 hs0 hδ0
  have hB_lt : Real.sqrt (2 * euclidLipNorm witnessLcoord * (1 / 2048) / 1) < 1 / 8 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith [euclidLipNorm_witnessLcoord_lt]
  rw [show min ((1 : ℝ) - 1 / 2048) (2 - 1) = 2047 / 2048 by norm_num]
  linarith only [hcl, hB_lt]

/-- Joint intended-domain non-vacuity witness for the multi-step `Convergence.lean` and
`ClusterConvergence.lean` theorems (`measureReal_not_equivOptClustering_srFcaResampled_one_le`,
`measureReal_not_equivOptClustering_srFcaResampled_le`, `measureReal_srFca_convergence_le`,
`measureReal_srFcaResampled_convergence_le`, and
`measureReal_srFcaResampled_convergence_yckb_le`): on the same 2D, 2-cluster (`m = 16000`,
`c_min = 8000`, `t = 5000`, `n _ = 10^10`, `α = β = 3/8`, `μ = 1`, `L = 2`, `η = 1/2`, `T = 20`)
Bernoulli model, all single-batch, resampled, and logarithmic YCKB separation margins hold jointly
with total multi-step failure tail `B < 1 / 2` (and success probability `> 1 / 2`) for `R = 2`. -/
theorem exists_nondegenerate_convergence_witness :
    ∃ (d m C : ℕ) (_ : NeZero d) (_ : NeZero m) (_ : NeZero C)
      (𝒵 : Type) (_ : MeasurableSpace 𝒵)
      (𝒲 : Set (EuclideanSpace ℝ (Fin d)))
      (μ L D ε₁ ε₂ thresh α β η H_grad δ_init r_init δ_cl r_cl s_cl δ_node r_node : ℝ)
      (Lcoord : Fin d → ℝ)
      (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
      (gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
      (𝒟 : Fin m → Measure 𝒵) (_ : ∀ i, IsProbabilityMeasure (𝒟 i))
      (n : Fin m → ℕ) (CStar : Fin m → Fin C) (t : ℕ)
      (w₀ : EuclideanSpace ℝ (Fin d)) (T R : ℕ),
      1 < C ∧ 0 < T ∧ 1 ≤ R ∧ 0 < ε₁ ∧ 0 < H_grad ∧ μ < L ∧ 0 < D ∧
      IsRegularSampleLoss 𝒲 μ L Lcoord f gradF ∧
      (∀ i w, AEStronglyMeasurable (f w) (𝒟 i)) ∧
      (∀ i, ∃ w ∈ 𝒲, Integrable (f w) (𝒟 i)) ∧
      IsBoundedClosedConvex 𝒲 D ∧
      0 < minSampleSize n ∧
      0 < euclidLipNorm Lcoord ∧
      IsClusteringStructure (nodeMinimizer f 𝒟 𝒲) CStar ε₁ ε₂ ∧
      (∀ w ∈ 𝒲, ∀ i : Fin m, ∀ k : Fin d,
        |coord (popGrad gradF 𝒟 i w - clusterPopGrad gradF 𝒟 CStar (CStar i) w) k| ≤ H_grad) ∧
      0 < α ∧ α ≤ β ∧ β < 1 / 2 ∧
      (t : ℝ) ≤ (5 / 8 : ℝ) * (minClusterSize CStar : ℝ) ∧
      0 ≤ η ∧ η ≤ 1 / L ∧ w₀ ∈ 𝒲 ∧
      0 < δ_init ∧ 0 ≤ r_init ∧
      Real.sqrt d * r_init + 2 * L * δ_init <
        (μ / 2) * (min (thresh - ε₁) (ε₂ - thresh) / 2 - (1 - μ * η) ^ ((T : ℝ) / 2) * D) ∧
      2 * (d : ℝ) * (1 + 2 * D / δ_init) ^ d *
        Real.exp (-(minSampleSize n : ℝ) * r_init ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) ≤
        (minClusterSize CStar : ℝ) / (16 * (m : ℝ)) ∧
      2 * (d : ℝ) * (1 + 2 * D / δ_init) ^ d *
        Real.exp (-(minSampleSize n : ℝ) * r_init ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) ≤
        α * (t : ℝ) / (8 * (m : ℝ)) ∧
      0 < δ_cl ∧ 0 < δ_node ∧ 0 ≤ r_cl ∧ 0 ≤ s_cl ∧ 0 ≤ r_node ∧
      2 *
        (((1 - μ * η) ^ ((T : ℝ) / 2) * D +
            (2 / μ) * (Real.sqrt d * r_node + 2 * L * δ_node)) +
          Real.sqrt (2 * euclidLipNorm Lcoord * ε₁ / μ) +
          ((1 - μ * η) ^ ((T : ℝ) / 2) * D +
            (2 / μ) * (Real.sqrt d * ((r_cl + 3 * β * s_cl) / (1 - 2 * β) +
              ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad))))) < ε₂ ∧
      Real.sqrt (2 * euclidLipNorm Lcoord * ε₁ / μ) +
        ((1 - μ * η) ^ ((T : ℝ) / 2) * D +
          (2 / μ) * (Real.sqrt d * ((r_cl + 3 * β * s_cl) / (1 - 2 * β) +
            ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad)))) <
        min (thresh - ε₁) (ε₂ - thresh) / 2 ∧
      (let K := (minSampleSize n : ℝ) * (minClusterSize CStar : ℝ) * euclidLipNorm Lcoord * D
       let δ_opt := 2 * D / K
       let r_opt := euclidLipNorm Lcoord * Real.sqrt
         (4 * (d : ℝ) * Real.log (1 + K) / ((minClusterSize CStar : ℝ) * (minSampleSize n : ℝ)))
       let s_opt := euclidLipNorm Lcoord * Real.sqrt
         (2 * (2 * (d : ℝ) * Real.log (1 + K) + Real.log (m : ℝ)) / (minSampleSize n : ℝ))
       2 *
         (((1 - μ * η) ^ ((T : ℝ) / 2) * D +
             (2 / μ) * (Real.sqrt d * s_opt + 2 * L * δ_opt)) +
           Real.sqrt (2 * euclidLipNorm Lcoord * ε₁ / μ) +
           ((1 - μ * η) ^ ((T : ℝ) / 2) * D +
             (2 / μ) * (Real.sqrt d * ((r_opt + 3 * β * s_opt) / (1 - 2 * β) +
               ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_opt + H_grad))))) < ε₂ ∧
       Real.sqrt (2 * euclidLipNorm Lcoord * ε₁ / μ) +
         ((1 - μ * η) ^ ((T : ℝ) / 2) * D +
           (2 / μ) * (Real.sqrt d * ((r_opt + 3 * β * s_opt) / (1 - 2 * β) +
             ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_opt + H_grad)))) <
         min (thresh - ε₁) (ε₂ - thresh) / 2 ∧
       (1 / 2 : ℝ) < (resampledMeasure 𝒟 n (R + 1)).real
         {samps : Fin (R + 2) → (i : Fin m) → Fin (n i) → 𝒵 |
           let res := srFcaResampled 𝒲 gradF n β η thresh t T (R + 1) w₀ samps
           EquivOptClustering res.1 CStar ∧
             ∀ i : Fin m, ∃ rep : Fin m, res.1 i = some rep ∧
               ‖res.2 rep - clusterMinimizer f 𝒟 𝒲 CStar (CStar i)‖ ≤
                 (1 - μ * η) ^ ((T : ℝ) / 2) * D +
                   (2 / μ) * (Real.sqrt d * ((r_opt + 3 * β * s_opt) / (1 - 2 * β) +
                     ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_opt + H_grad)))}) ∧
      (1 / 2 : ℝ) < (globalMeasure 𝒟 n).real
        {samp : (i : Fin m) → Fin (n i) → 𝒵 |
          let res := srFca 𝒲 gradF n samp β η thresh t T R w₀
          EquivOptClustering res.1 CStar ∧
            ∀ i : Fin m, ∃ rep : Fin m, res.1 i = some rep ∧
              ‖res.2 rep - clusterMinimizer f 𝒟 𝒲 CStar (CStar i)‖ ≤
                (1 - μ * η) ^ ((T : ℝ) / 2) * D +
                  (2 / μ) * (Real.sqrt d * ((s_cl + 3 * β * s_cl) / (1 - 2 * β) +
                    ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad)))} := by
  have hinst : ∀ i, IsProbabilityMeasure (witnessDist i) := isProbabilityMeasure_witnessDist
  refine ⟨2, 16000, 2, inferInstance, inferInstance, inferInstance,
    WitnessZ, Subtype.instMeasurableSpace, witnessDomain, ?_⟩
  refine ⟨1, 2, 5, 1 / 2048, 2, 1, 3 / 8, 3 / 8, 1 / 2, 1 / 4096, ?_⟩
  refine ⟨1 / 1000, 1 / 1000, 1 / 1000, 1 / 1000, 1 / 1000, 1 / 1000, 1 / 1000, ?_⟩
  refine ⟨witnessLcoord, witnessLoss, witnessGrad, witnessDist, isProbabilityMeasure_witnessDist,
    witnessN, witnessCStar, 5000, witnessW₀, 20, 2, ?_⟩
  have hhet' : ∀ w ∈ witnessDomain, ∀ i : Fin 16000, ∀ k : Fin 2,
      |coord (popGrad witnessGrad witnessDist i w -
        clusterPopGrad witnessGrad witnessDist witnessCStar (witnessCStar i) w) k| ≤
        (1 / 4096 : ℝ) :=
    fun w hw i k ↦ witness_het w hw (witnessCStar i) i rfl k
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, isRegularSampleLoss_witness_domain, witness_hf_meas, witness_hf_int,
    witness_isBoundedClosedConvex, minSampleSize_witnessN_pos, euclidLipNorm_witnessLcoord_pos,
    isClusteringStructure_witness_domain, hhet', by norm_num, le_rfl, by norm_num,
    witness_t_le_five_eighths, by norm_num, le_rfl, witnessW₀_mem, by norm_num, by norm_num,
    witness_margin_init, witness_q_survive, witness_q_imp, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, witness_gap_recluster, witness_gap_merge, ?_, ?_⟩
  · refine ⟨witness_gap_recluster_opt, witness_gap_merge_opt, ?_⟩
    have hyckb := measureReal_srFcaResampled_convergence_yckb_le (d := 2) (m := 16000) (C := 2)
      isRegularSampleLoss_witness_domain witnessDist witness_hf_meas witness_hf_int
      witness_isBoundedClosedConvex witnessN minSampleSize_witnessN_pos
      euclidLipNorm_witnessLcoord_pos (by norm_num) isClusteringStructure_witness_domain hhet'
      (by norm_num) le_rfl (by norm_num) witness_t_le_five_eighths (by norm_num) le_rfl
      witnessW₀_mem 20 2 (by norm_num) (by norm_num) (by norm_num) witness_margin_init
      witness_q_survive witness_q_imp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) witness_gap_recluster witness_gap_merge
      witness_gap_recluster_opt witness_gap_merge_opt
    dsimp only at hyckb
    have he1 : Real.exp (-(minClusterSize witnessCStar : ℝ) ^ 2 / (128 * ((16000 : ℕ) : ℝ))) <
        1 / 16 := by
      rw [minClusterSize_witnessCStar,
        show -((8000 : ℕ) : ℝ) ^ 2 / (128 * ((16000 : ℕ) : ℝ)) = -(31.25 : ℝ) by norm_num,
        Real.exp_neg]
      have hlexp : (32 : ℝ) ≤ Real.exp 31.25 := by linarith [Real.add_one_le_exp (31.25 : ℝ)]
      exact (inv_anti₀ (by norm_num) hlexp).trans_lt (by norm_num)
    have he2 : Real.exp (-(3 / 8 : ℝ) ^ 2 * ((5000 : ℕ) : ℝ) ^ 2 /
        (32 * ((16000 : ℕ) : ℝ))) < 1 / 6 := by
      refine (Real.exp_le_exp.mpr
        (show -(3 / 8 : ℝ) ^ 2 * ((5000 : ℕ) : ℝ) ^ 2 / (32 * ((16000 : ℕ) : ℝ)) ≤ -6 by
          norm_num)).trans_lt ?_
      rw [Real.exp_neg]
      have hlexp : (7 : ℝ) ≤ Real.exp 6 := by linarith [Real.add_one_le_exp (6 : ℝ)]
      exact (inv_anti₀ (by norm_num) hlexp).trans_lt (by norm_num)
    have hsq : euclidLipNorm witnessLcoord ^ 2 = 50 := by
      rw [euclidLipNorm_witnessLcoord, Real.sq_sqrt (by norm_num)]
    have hexp_100 : Real.exp (-(minSampleSize witnessN : ℝ) * (1 / 1000) ^ 2 /
        (2 * euclidLipNorm witnessLcoord ^ 2)) ≤ (2 : ℝ) ^ (-100 : ℤ) :=
      (Real.exp_le_exp.mpr (by rw [minSampleSize_witnessN, hsq]; norm_num)).trans exp_neg_100_le
    have hexp_cl : Real.exp (-(1 - (3 / 8 : ℝ)) * ((5000 : ℕ) : ℝ) * (minSampleSize witnessN : ℝ) *
        (1 / 1000) ^ 2 / (2 * euclidLipNorm witnessLcoord ^ 2)) ≤ (2 : ℝ) ^ (-100 : ℤ) :=
      (Real.exp_le_exp.mpr (by rw [minSampleSize_witnessN, hsq]; norm_num)).trans exp_neg_100_le
    have hexp_cmin : Real.exp (-(minClusterSize witnessCStar : ℝ) * (minSampleSize witnessN : ℝ) *
        (1 / 1000) ^ 2 / (2 * euclidLipNorm witnessLcoord ^ 2)) ≤ (2 : ℝ) ^ (-100 : ℤ) :=
      (Real.exp_le_exp.mpr
        (by rw [minSampleSize_witnessN, minClusterSize_witnessCStar, hsq]; norm_num)).trans
        exp_neg_100_le
    have hq_proxy_lt :
        2 * ((2 : ℕ) : ℝ) * (1 + 2 * 5 / (1 / 1000)) ^ (2 : ℕ) *
            (((16000 : ℕ) : ℝ) / ((5000 : ℕ) : ℝ) *
              Real.exp (-(1 - (3 / 8 : ℝ)) * ((5000 : ℕ) : ℝ) * (minSampleSize witnessN : ℝ) *
                (1 / 1000) ^ 2 / (2 * euclidLipNorm witnessLcoord ^ 2)) +
              ((16000 : ℕ) : ℝ) * Real.exp (-(minSampleSize witnessN : ℝ) * (1 / 1000) ^ 2 /
                (2 * euclidLipNorm witnessLcoord ^ 2))) +
          2 * ((16000 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) * (1 + 2 * 5 / (1 / 1000)) ^ (2 : ℕ) *
            Real.exp (-(minSampleSize witnessN : ℝ) * (1 / 1000) ^ 2 /
              (2 * euclidLipNorm witnessLcoord ^ 2)) ≤ 1 / 100 := by
      have hterm :
          2 * ((2 : ℕ) : ℝ) * (1 + 2 * 5 / (1 / 1000)) ^ (2 : ℕ) *
              (((16000 : ℕ) : ℝ) / ((5000 : ℕ) : ℝ) * (2 : ℝ) ^ (-100 : ℤ) +
                ((16000 : ℕ) : ℝ) * (2 : ℝ) ^ (-100 : ℤ)) +
            2 * ((16000 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) * (1 + 2 * 5 / (1 / 1000)) ^ (2 : ℕ) *
              (2 : ℝ) ^ (-100 : ℤ) ≤ 1 / 100 := by norm_num
      have hmono :
          2 * ((2 : ℕ) : ℝ) * (1 + 2 * 5 / (1 / 1000)) ^ (2 : ℕ) *
              (((16000 : ℕ) : ℝ) / ((5000 : ℕ) : ℝ) *
                Real.exp (-(1 - (3 / 8 : ℝ)) * ((5000 : ℕ) : ℝ) * (minSampleSize witnessN : ℝ) *
                  (1 / 1000) ^ 2 / (2 * euclidLipNorm witnessLcoord ^ 2)) +
                ((16000 : ℕ) : ℝ) * Real.exp (-(minSampleSize witnessN : ℝ) * (1 / 1000) ^ 2 /
                  (2 * euclidLipNorm witnessLcoord ^ 2))) +
            2 * ((16000 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) * (1 + 2 * 5 / (1 / 1000)) ^ (2 : ℕ) *
              Real.exp (-(minSampleSize witnessN : ℝ) * (1 / 1000) ^ 2 /
                (2 * euclidLipNorm witnessLcoord ^ 2)) ≤
          2 * ((2 : ℕ) : ℝ) * (1 + 2 * 5 / (1 / 1000)) ^ (2 : ℕ) *
              (((16000 : ℕ) : ℝ) / ((5000 : ℕ) : ℝ) * (2 : ℝ) ^ (-100 : ℤ) +
                ((16000 : ℕ) : ℝ) * (2 : ℝ) ^ (-100 : ℤ)) +
            2 * ((16000 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) * (1 + 2 * 5 / (1 / 1000)) ^ (2 : ℕ) *
              (2 : ℝ) ^ (-100 : ℤ) :=
        add_le_add
          (mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left hexp_cl (by norm_num))
              (mul_le_mul_of_nonneg_left hexp_100 (by norm_num)))
            (by norm_num))
          (mul_le_mul_of_nonneg_left hexp_100 (by norm_num))
      exact hmono.trans hterm
    have hq_true_lt :
        2 * ((2 : ℕ) : ℝ) * (1 + 2 * 5 / (1 / 1000)) ^ (2 : ℕ) *
            (((2 : ℕ) : ℝ) *
              Real.exp (-(minClusterSize witnessCStar : ℝ) * (minSampleSize witnessN : ℝ) *
                (1 / 1000) ^ 2 / (2 * euclidLipNorm witnessLcoord ^ 2)) +
              ((16000 : ℕ) : ℝ) * Real.exp (-(minSampleSize witnessN : ℝ) * (1 / 1000) ^ 2 /
                (2 * euclidLipNorm witnessLcoord ^ 2))) +
          2 * ((16000 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) * (1 + 2 * 5 / (1 / 1000)) ^ (2 : ℕ) *
            Real.exp (-(minSampleSize witnessN : ℝ) * (1 / 1000) ^ 2 /
              (2 * euclidLipNorm witnessLcoord ^ 2)) ≤ 1 / 100 := by
      have hterm :
          2 * ((2 : ℕ) : ℝ) * (1 + 2 * 5 / (1 / 1000)) ^ (2 : ℕ) *
              (((2 : ℕ) : ℝ) * (2 : ℝ) ^ (-100 : ℤ) +
                ((16000 : ℕ) : ℝ) * (2 : ℝ) ^ (-100 : ℤ)) +
            2 * ((16000 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) * (1 + 2 * 5 / (1 / 1000)) ^ (2 : ℕ) *
              (2 : ℝ) ^ (-100 : ℤ) ≤ 1 / 100 := by norm_num
      have hmono :
          2 * ((2 : ℕ) : ℝ) * (1 + 2 * 5 / (1 / 1000)) ^ (2 : ℕ) *
              (((2 : ℕ) : ℝ) *
                Real.exp (-(minClusterSize witnessCStar : ℝ) * (minSampleSize witnessN : ℝ) *
                  (1 / 1000) ^ 2 / (2 * euclidLipNorm witnessLcoord ^ 2)) +
                ((16000 : ℕ) : ℝ) * Real.exp (-(minSampleSize witnessN : ℝ) * (1 / 1000) ^ 2 /
                  (2 * euclidLipNorm witnessLcoord ^ 2))) +
            2 * ((16000 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) * (1 + 2 * 5 / (1 / 1000)) ^ (2 : ℕ) *
              Real.exp (-(minSampleSize witnessN : ℝ) * (1 / 1000) ^ 2 /
                (2 * euclidLipNorm witnessLcoord ^ 2)) ≤
          2 * ((2 : ℕ) : ℝ) * (1 + 2 * 5 / (1 / 1000)) ^ (2 : ℕ) *
              (((2 : ℕ) : ℝ) * (2 : ℝ) ^ (-100 : ℤ) +
                ((16000 : ℕ) : ℝ) * (2 : ℝ) ^ (-100 : ℤ)) +
            2 * ((16000 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) * (1 + 2 * 5 / (1 / 1000)) ^ (2 : ℕ) *
              (2 : ℝ) ^ (-100 : ℤ) :=
        add_le_add
          (mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left hexp_cmin (by norm_num))
              (mul_le_mul_of_nonneg_left hexp_100 (by norm_num)))
            (by norm_num))
          (mul_le_mul_of_nonneg_left hexp_100 (by norm_num))
      exact hmono.trans hterm
    have hq_opt_lt :
        2 * ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) + 2) /
          (1 + (minSampleSize witnessN : ℝ) * (minClusterSize witnessCStar : ℝ) *
            euclidLipNorm witnessLcoord * 5) ^ (2 : ℕ) ≤ 1 / 100 := by
      have hL : (1 : ℝ) ≤ euclidLipNorm witnessLcoord := by
        rw [euclidLipNorm_witnessLcoord, Real.le_sqrt' (by norm_num)]; norm_num
      have h40 : (40 : ℝ) ≤ 1 + (minSampleSize witnessN : ℝ) *
          (minClusterSize witnessCStar : ℝ) * euclidLipNorm witnessLcoord * 5 := by
        rw [minSampleSize_witnessN, minClusterSize_witnessCStar]
        push_cast
        nlinarith [hL]
      have hden : (1600 : ℝ) ≤ (1 + (minSampleSize witnessN : ℝ) *
          (minClusterSize witnessCStar : ℝ) * euclidLipNorm witnessLcoord * 5) ^ (2 : ℕ) := by
        nlinarith [h40]
      rw [div_le_iff₀ (by positivity)]
      have hnum_eq : 2 * ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) + 2) = 16 := by norm_num
      linarith only [hnum_eq, hden]
    linarith [hyckb.2]
  · have hsb := measureReal_srFca_convergence_le (d := 2) (m := 16000) (C := 2)
      isRegularSampleLoss_witness_domain witnessDist witness_hf_meas witness_hf_int
      witness_isBoundedClosedConvex witnessN minSampleSize_witnessN_pos
      euclidLipNorm_witnessLcoord_pos isClusteringStructure_witness_domain hhet' (by norm_num)
      le_rfl (by norm_num) witness_t_le_five_eighths (by norm_num) le_rfl witnessW₀_mem 20 2
      (by norm_num) (by norm_num) (by norm_num) witness_margin_init witness_q_survive
      witness_q_imp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      witness_gap_recluster witness_gap_merge
    have he1 : Real.exp (-(minClusterSize witnessCStar : ℝ) ^ 2 / (128 * ((16000 : ℕ) : ℝ))) <
        1 / 16 := by
      rw [minClusterSize_witnessCStar,
        show -((8000 : ℕ) : ℝ) ^ 2 / (128 * ((16000 : ℕ) : ℝ)) = -(31.25 : ℝ) by norm_num,
        Real.exp_neg]
      have hlexp : (32 : ℝ) ≤ Real.exp 31.25 := by linarith [Real.add_one_le_exp (31.25 : ℝ)]
      exact (inv_anti₀ (by norm_num) hlexp).trans_lt (by norm_num)
    have he2 : Real.exp (-(3 / 8 : ℝ) ^ 2 * ((5000 : ℕ) : ℝ) ^ 2 /
        (32 * ((16000 : ℕ) : ℝ))) < 1 / 6 := by
      refine (Real.exp_le_exp.mpr
        (show -(3 / 8 : ℝ) ^ 2 * ((5000 : ℕ) : ℝ) ^ 2 / (32 * ((16000 : ℕ) : ℝ)) ≤ -6 by
          norm_num)).trans_lt ?_
      rw [Real.exp_neg]
      have hlexp : (7 : ℝ) ≤ Real.exp 6 := by linarith [Real.add_one_le_exp (6 : ℝ)]
      exact (inv_anti₀ (by norm_num) hlexp).trans_lt (by norm_num)
    have hnd := witness_nd_tail
    linarith [hsb, he1, he2, hnd]

end StandingWitness

end Papers.arxiv_2210_11538

end
