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

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-!
# Definitions and Algorithm Specification for `SR-FCA`

Core mathematical definitions, regularity assumptions, and algorithm subroutines for
"An Improved Algorithm for Clustered Federated Learning" (`arXiv:2210.11538v1`):

1. **Euclidean parameter space & coordinate accessors**: `coord`, `ofCoord`, and
   `IsBoundedClosedConvex` on `EuclideanSpace ℝ (Fin d)`.
2. **Losses, cluster partitions, and constrained minimizers**: `popLoss`, `empLoss`,
   `popGrad`, `empGrad`, `clusterNodes`, `clusterPopLoss`, `subsetPopLoss`, `argminOn`,
   `nodeMinimizer`, `clusterMinimizer`, `subsetMinimizer`, `minClusterSize`, and `minSampleSize`.
3. **Clustering structure, labels, and relabeling equivalence**: `IsClusteringStructure`,
   `IsClusterLabel`, `EquivClustering`, and `EquivOptClustering`.
4. **Loss regularity assumptions**: `IsCoordLipschitzOn`, `euclidLipNorm`, and
   `IsRegularSampleLoss`.
5. **Subroutines of `SR-FCA`**: `trimmedMean1D`, `trimmedMean`, `trimmedMeanFinset`,
   `projGDStep`, `localTrainGD`, `trimmedMeanGD`, `corrClusterCost`, `IsOptimalCorrClustering`,
   `optCorrCluster`, `thresholdAdj`, `oneShotCluster`, `nearestCluster`, `recluster`,
   `mergeClusters`, `refineStep`, `srFca`, and `srFcaResampled`.

## Main declarations

* `Papers.arxiv_2210_11538.IsClusteringStructure`,
  `Papers.arxiv_2210_11538.IsClusterLabel`,
  `Papers.arxiv_2210_11538.EquivClustering`,
  `Papers.arxiv_2210_11538.EquivOptClustering`.
* `Papers.arxiv_2210_11538.IsCoordLipschitzOn`,
  `Papers.arxiv_2210_11538.euclidLipNorm`,
  `Papers.arxiv_2210_11538.IsRegularSampleLoss`.
* `Papers.arxiv_2210_11538.trimmedMean`,
  `Papers.arxiv_2210_11538.localTrainGD`,
  `Papers.arxiv_2210_11538.trimmedMeanGD`,
  `Papers.arxiv_2210_11538.oneShotCluster`,
  `Papers.arxiv_2210_11538.recluster`,
  `Papers.arxiv_2210_11538.mergeClusters`,
  `Papers.arxiv_2210_11538.refineStep`,
  `Papers.arxiv_2210_11538.srFca`,
  `Papers.arxiv_2210_11538.srFcaResampled`.

## Source correspondence

* `problem_setting.tex`: Section `\label{sec:pblm_setting}`
  (Definitions `\label{assumption:clustering}` and `\label{def:cluster_label}`) and
  Section `\label{sec:algo}` (Algorithm `\label{alg:SR_FCA}`).
* `theoretical_results.tex`: Section `\label{sec:theory}`
  (Definitions `\label{def:strong_cvx}`;
  Assumptions `\label{assumption:str_cvx}`).
* `proof.tex`: Appendix `\label{sec:complete_algo}`
  (Algorithms `\label{alg:trmean}`;
  Definition `\label{def:trmean}`).

## Formalization Notes

None in definitions; see `Papers/arxiv_2210_11538/README.md` for statement discrepancies in
theoretical bounds.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Optimization
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2210_11538

/-! ### 1. Euclidean Parameter Space and Coordinate Accessors -/

section Coordinates

/-- The `k`-th Euclidean coordinate of `w : EuclideanSpace ℝ (Fin d)`. -/
def coord {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (k : Fin d) : ℝ := w.ofLp k

/-- Definitional unfolding of `coord`. -/
theorem coord_def {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    coord w k = w.ofLp k := rfl

/-- Embeds a coordinate tuple `v : Fin d → ℝ` into `EuclideanSpace ℝ (Fin d)`. -/
def ofCoord {d : ℕ} (v : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v

/-- Definitional unfolding of `ofCoord`. -/
theorem ofCoord_def {d : ℕ} (v : Fin d → ℝ) :
    ofCoord v = WithLp.toLp 2 v := rfl

@[simp, grind =]
theorem coord_ofCoord {d : ℕ} (v : Fin d → ℝ) (k : Fin d) :
    coord (ofCoord v) k = v k := rfl

@[simp, grind =]
theorem ofCoord_coord {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    ofCoord (coord w) = w := rfl

@[ext]
theorem euclidean_ext {d : ℕ} {u v : EuclideanSpace ℝ (Fin d)}
    (h : ∀ k : Fin d, coord u k = coord v k) : u = v := by
  rw [← ofCoord_coord u, ← ofCoord_coord v]
  congr 1
  exact funext h

@[simp, grind =]
theorem coord_zero {d : ℕ} (k : Fin d) : coord (0 : EuclideanSpace ℝ (Fin d)) k = 0 := rfl

@[simp, grind =]
theorem coord_add {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    coord (u + v) k = coord u k + coord v k := rfl

@[simp, grind =]
theorem coord_sub {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    coord (u - v) k = coord u k - coord v k := rfl

@[simp, grind =]
theorem coord_neg {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    coord (-u) k = -coord u k := rfl

@[simp, grind =]
theorem coord_smul {d : ℕ} (c : ℝ) (u : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    coord (c • u) k = c * coord u k := rfl

@[simp, grind =]
theorem coord_sum {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → EuclideanSpace ℝ (Fin d))
    (k : Fin d) :
    coord (∑ i ∈ s, f i) k = ∑ i ∈ s, coord (f i) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Squared Euclidean norm expressed as the sum of squared coordinates. -/
theorem norm_sq_eq_sum_coord_sq {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    ‖w‖ ^ 2 = ∑ k : Fin d, coord w k ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, coord_def]

/-- Euclidean inner product expressed as the sum of coordinatewise products. -/
theorem inner_eq_sum_coord {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, v⟫_ℝ = ∑ k : Fin d, coord u k * coord v k := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, coord_def, mul_comm]

/-- Each coordinate magnitude is bounded above by the Euclidean norm. -/
theorem abs_coord_le_norm {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    |coord w k| ≤ ‖w‖ := by
  rw [coord_def, ← Real.norm_eq_abs]
  exact PiLp.norm_apply_le w k

/-- Euclidean norm bounded by `√(∑ k, b k ^ 2)` when `|coord w k| ≤ b k`. -/
theorem norm_le_sqrt_sum_sq_coord {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (b : Fin d → ℝ)
    (h : ∀ k : Fin d, |coord w k| ≤ b k) :
    ‖w‖ ≤ Real.sqrt (∑ k : Fin d, b k ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg w), norm_sq_eq_sum_coord_sq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ ↦ ?_)
  have hk := h k
  have habs : coord w k ^ 2 = |coord w k| ^ 2 := (sq_abs _).symm
  rw [habs]
  exact pow_le_pow_left₀ (abs_nonneg _) hk 2

/-- Euclidean norm bounded by `√d * B` when every coordinate satisfies `|coord w k| ≤ B`. -/
theorem norm_le_sqrt_mul_bound {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ k : Fin d, |coord w k| ≤ B) :
    ‖w‖ ≤ Real.sqrt d * B := by
  calc
    ‖w‖ ≤ Real.sqrt (∑ _k : Fin d, B ^ 2) := norm_le_sqrt_sum_sq_coord w (fun _ ↦ B) h
    _ = Real.sqrt ((d : ℝ) * B ^ 2) := by simp
    _ = Real.sqrt d * Real.sqrt (B ^ 2) := Real.sqrt_mul (Nat.cast_nonneg d) (B ^ 2)
    _ = Real.sqrt d * B := by rw [Real.sqrt_sq hB]

/-- Parameter domain predicate: `𝒲 ⊆ ℝ^d` is nonempty, closed, convex, and bounded with
Euclidean diameter at most `D` (`0 ≤ D`). -/
def IsBoundedClosedConvex {d : ℕ} (𝒲 : Set (EuclideanSpace ℝ (Fin d))) (D : ℝ) : Prop :=
  𝒲.Nonempty ∧ IsClosed 𝒲 ∧ Convex ℝ 𝒲 ∧ 0 ≤ D ∧ ∀ x ∈ 𝒲, ∀ y ∈ 𝒲, ‖x - y‖ ≤ D

/-- Definitional unfolding of `IsBoundedClosedConvex`. -/
theorem isBoundedClosedConvex_def {d : ℕ} (𝒲 : Set (EuclideanSpace ℝ (Fin d))) (D : ℝ) :
    IsBoundedClosedConvex 𝒲 D =
      (𝒲.Nonempty ∧ IsClosed 𝒲 ∧ Convex ℝ 𝒲 ∧ 0 ≤ D ∧ ∀ x ∈ 𝒲, ∀ y ∈ 𝒲, ‖x - y‖ ≤ D) := rfl

@[simp, grind =]
theorem isBoundedClosedConvex_iff {d : ℕ} {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ} :
    IsBoundedClosedConvex 𝒲 D ↔
      𝒲.Nonempty ∧ IsClosed 𝒲 ∧ Convex ℝ 𝒲 ∧ 0 ≤ D ∧ ∀ x ∈ 𝒲, ∀ y ∈ 𝒲, ‖x - y‖ ≤ D :=
  Iff.rfl

end Coordinates

/-! ### 2. Losses, Cluster Partitions, and Constrained Minimizers -/

section LossesAndMinimizers

/-- Population risk `F_i(w) = 𝔼_{z ∼ 𝒟_i}[f(w, z)]` for client `i`. -/
def popLoss {d m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (𝒟 : Fin m → Measure 𝒵) (i : Fin m) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z, f w z ∂(𝒟 i)

/-- Definitional unfolding of `popLoss`. -/
theorem popLoss_def {d m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (𝒟 : Fin m → Measure 𝒵) (i : Fin m) (w : EuclideanSpace ℝ (Fin d)) :
    popLoss f 𝒟 i w = ∫ z, f w z ∂(𝒟 i) := rfl

/-- Population gradient `∇F_i(w) = 𝔼_{z ∼ 𝒟_i}[∇_w f(w, z)]` for client `i`. -/
def popGrad {d m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (𝒟 : Fin m → Measure 𝒵) (i : Fin m) (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ∫ z, gradF w z ∂(𝒟 i)

/-- Definitional unfolding of `popGrad`. -/
theorem popGrad_def {d m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (𝒟 : Fin m → Measure 𝒵) (i : Fin m) (w : EuclideanSpace ℝ (Fin d)) :
    popGrad gradF 𝒟 i w = ∫ z, gradF w z ∂(𝒟 i) := rfl

/-- Empirical risk `f_i(w) = (1 / n_i) ∑_{j=1}^{n_i} f(w, z_{i,j})` for client `i`. -/
def empLoss {d m : ℕ} {𝒵 : Type*} (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (n : Fin m → ℕ) (samp : (i : Fin m) → Fin (n i) → 𝒵) (i : Fin m)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (n i : ℝ)) * ∑ j : Fin (n i), f w (samp i j)

/-- Definitional unfolding of `empLoss`. -/
theorem empLoss_def {d m : ℕ} {𝒵 : Type*} (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (n : Fin m → ℕ) (samp : (i : Fin m) → Fin (n i) → 𝒵) (i : Fin m)
    (w : EuclideanSpace ℝ (Fin d)) :
    empLoss f n samp i w = (1 / (n i : ℝ)) * ∑ j : Fin (n i), f w (samp i j) := rfl

/-- Empirical gradient `∇f_i(w) = (1 / n_i) ∑_{j=1}^{n_i} ∇_w f(w, z_{i,j})` for client `i`. -/
def empGrad {d m : ℕ} {𝒵 : Type*}
    (gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (n : Fin m → ℕ) (samp : (i : Fin m) → Fin (n i) → 𝒵) (i : Fin m)
    (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (1 / (n i : ℝ)) • ∑ j : Fin (n i), gradF w (samp i j)

/-- Definitional unfolding of `empGrad`. -/
theorem empGrad_def {d m : ℕ} {𝒵 : Type*}
    (gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (n : Fin m → ℕ) (samp : (i : Fin m) → Fin (n i) → 𝒵) (i : Fin m)
    (w : EuclideanSpace ℝ (Fin d)) :
    empGrad gradF n samp i w = (1 / (n i : ℝ)) • ∑ j : Fin (n i), gradF w (samp i j) := rfl

/-- Set of machines `G_c = {i ∈ [m] | C i = c}` assigned to cluster `c`. -/
def clusterNodes {m : ℕ} {α : Type*} [DecidableEq α] (C : Fin m → α) (c : α) : Finset (Fin m) :=
  Finset.univ.filter (fun i ↦ C i = c)

/-- Definitional unfolding of `clusterNodes`. -/
theorem clusterNodes_def {m : ℕ} {α : Type*} [DecidableEq α] (C : Fin m → α) (c : α) :
    clusterNodes C c = Finset.univ.filter (fun i ↦ C i = c) := rfl

@[simp, grind =]
theorem mem_clusterNodes_iff {m : ℕ} {α : Type*} [DecidableEq α] {C : Fin m → α} {c : α}
    {i : Fin m} :
    i ∈ clusterNodes C c ↔ C i = c := by
  simp [clusterNodes_def]

/-- Average population loss `ℱ_S(w) = (1 / |S|) ∑_{i ∈ S} F_i(w)` over a subset `S` of clients. -/
def subsetPopLoss {d m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (𝒟 : Fin m → Measure 𝒵) (S : Finset (Fin m)) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (S.card : ℝ)) * ∑ i ∈ S, popLoss f 𝒟 i w

/-- Definitional unfolding of `subsetPopLoss`. -/
theorem subsetPopLoss_def {d m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (𝒟 : Fin m → Measure 𝒵) (S : Finset (Fin m)) (w : EuclideanSpace ℝ (Fin d)) :
    subsetPopLoss f 𝒟 S w = (1 / (S.card : ℝ)) * ∑ i ∈ S, popLoss f 𝒟 i w := rfl

/-- Average population gradient `(1 / |S|) ∑_{i ∈ S} ∇F_i(w)` over a subset `S` of clients. -/
def subsetPopGrad {d m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (𝒟 : Fin m → Measure 𝒵) (S : Finset (Fin m)) (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (1 / (S.card : ℝ)) • ∑ i ∈ S, popGrad gradF 𝒟 i w

/-- Definitional unfolding of `subsetPopGrad`. -/
theorem subsetPopGrad_def {d m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (𝒟 : Fin m → Measure 𝒵) (S : Finset (Fin m)) (w : EuclideanSpace ℝ (Fin d)) :
    subsetPopGrad gradF 𝒟 S w = (1 / (S.card : ℝ)) • ∑ i ∈ S, popGrad gradF 𝒟 i w := rfl

/-- Cluster population loss `ℱ_c(w) = (1 / |G_c|) ∑_{i ∈ G_c} F_i(w)` for cluster `c`. -/
def clusterPopLoss {d m C : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (𝒟 : Fin m → Measure 𝒵) (CStar : Fin m → Fin C) (c : Fin C)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  subsetPopLoss f 𝒟 (clusterNodes CStar c) w

/-- Definitional unfolding of `clusterPopLoss`. -/
theorem clusterPopLoss_def {d m C : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (𝒟 : Fin m → Measure 𝒵) (CStar : Fin m → Fin C) (c : Fin C)
    (w : EuclideanSpace ℝ (Fin d)) :
    clusterPopLoss f 𝒟 CStar c w = subsetPopLoss f 𝒟 (clusterNodes CStar c) w := rfl

/-- Constrained minimizer `argmin_{w ∈ 𝒲} F(w)` selected via `Classical.epsilon`. -/
def argminOn {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (𝒲 : Set (EuclideanSpace ℝ (Fin d))) : EuclideanSpace ℝ (Fin d) :=
  Classical.epsilon (fun w ↦ w ∈ 𝒲 ∧ IsMinOn F 𝒲 w)

/-- Definitional unfolding of `argminOn`. -/
theorem argminOn_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (𝒲 : Set (EuclideanSpace ℝ (Fin d))) :
    argminOn F 𝒲 = Classical.epsilon (fun w ↦ w ∈ 𝒲 ∧ IsMinOn F 𝒲 w) := rfl

/-- Specification of `argminOn`: whenever a constrained minimizer exists on `𝒲`, `argminOn F 𝒲`
lies in `𝒲` and minimizes `F` on `𝒲`. -/
theorem argminOn_spec {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} (h : ∃ w ∈ 𝒲, IsMinOn F 𝒲 w) :
    argminOn F 𝒲 ∈ 𝒲 ∧ IsMinOn F 𝒲 (argminOn F 𝒲) :=
  Classical.epsilon_spec h

/-- Client population minimizer `w_i^* = argmin_{w ∈ 𝒲} F_i(w)`. -/
def nodeMinimizer {d m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (𝒟 : Fin m → Measure 𝒵) (𝒲 : Set (EuclideanSpace ℝ (Fin d))) (i : Fin m) :
    EuclideanSpace ℝ (Fin d) :=
  argminOn (popLoss f 𝒟 i) 𝒲

/-- Definitional unfolding of `nodeMinimizer`. -/
theorem nodeMinimizer_def {d m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (𝒟 : Fin m → Measure 𝒵) (𝒲 : Set (EuclideanSpace ℝ (Fin d))) (i : Fin m) :
    nodeMinimizer f 𝒟 𝒲 i = argminOn (popLoss f 𝒟 i) 𝒲 := rfl

/-- Subset population minimizer `argmin_{w ∈ 𝒲} ℱ_S(w)`. -/
def subsetMinimizer {d m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (𝒟 : Fin m → Measure 𝒵) (𝒲 : Set (EuclideanSpace ℝ (Fin d))) (S : Finset (Fin m)) :
    EuclideanSpace ℝ (Fin d) :=
  argminOn (subsetPopLoss f 𝒟 S) 𝒲

/-- Definitional unfolding of `subsetMinimizer`. -/
theorem subsetMinimizer_def {d m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (𝒟 : Fin m → Measure 𝒵) (𝒲 : Set (EuclideanSpace ℝ (Fin d))) (S : Finset (Fin m)) :
    subsetMinimizer f 𝒟 𝒲 S = argminOn (subsetPopLoss f 𝒟 S) 𝒲 := rfl

/-- Cluster population minimizer `ω_c^* = argmin_{w ∈ 𝒲} ℱ_c(w)`. -/
def clusterMinimizer {d m C : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (𝒟 : Fin m → Measure 𝒵) (𝒲 : Set (EuclideanSpace ℝ (Fin d)))
    (CStar : Fin m → Fin C) (c : Fin C) : EuclideanSpace ℝ (Fin d) :=
  argminOn (clusterPopLoss f 𝒟 CStar c) 𝒲

/-- Definitional unfolding of `clusterMinimizer`. -/
theorem clusterMinimizer_def {d m C : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (𝒟 : Fin m → Measure 𝒵) (𝒲 : Set (EuclideanSpace ℝ (Fin d)))
    (CStar : Fin m → Fin C) (c : Fin C) :
    clusterMinimizer f 𝒟 𝒲 CStar c = argminOn (clusterPopLoss f 𝒟 CStar c) 𝒲 := rfl

/-- Minimum cluster size `c_min = min_{c ∈ [C]} |G_c|` for a ground-truth clustering `CStar`. -/
def minClusterSize {m C : ℕ} [NeZero C] (CStar : Fin m → Fin C) : ℕ :=
  (Finset.univ.image (fun c : Fin C ↦ (clusterNodes CStar c).card)).min'
    (Finset.univ_nonempty.image _)

/-- Definitional unfolding of `minClusterSize`. -/
theorem minClusterSize_def {m C : ℕ} [NeZero C] (CStar : Fin m → Fin C) :
    minClusterSize CStar =
      (Finset.univ.image (fun c : Fin C ↦ (clusterNodes CStar c).card)).min'
        (Finset.univ_nonempty.image _) := rfl

theorem minClusterSize_le {m C : ℕ} [NeZero C] (CStar : Fin m → Fin C) (c : Fin C) :
    minClusterSize CStar ≤ (clusterNodes CStar c).card :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ c))

theorem exists_card_eq_minClusterSize {m C : ℕ} [NeZero C] (CStar : Fin m → Fin C) :
    ∃ c : Fin C, (clusterNodes CStar c).card = minClusterSize CStar := by
  obtain ⟨c, _, hc⟩ := Finset.mem_image.mp
    (Finset.min'_mem (Finset.univ.image (fun c : Fin C ↦ (clusterNodes CStar c).card))
      (Finset.univ_nonempty.image _))
  exact ⟨c, hc⟩

/-- Minimum sample count `n = min_{i ∈ [m]} n_i` across all `m` clients. -/
def minSampleSize {m : ℕ} [NeZero m] (n : Fin m → ℕ) : ℕ :=
  (Finset.univ.image n).min' (Finset.univ_nonempty.image _)

/-- Definitional unfolding of `minSampleSize`. -/
theorem minSampleSize_def {m : ℕ} [NeZero m] (n : Fin m → ℕ) :
    minSampleSize n = (Finset.univ.image n).min' (Finset.univ_nonempty.image _) := rfl

theorem minSampleSize_le {m : ℕ} [NeZero m] (n : Fin m → ℕ) (i : Fin m) :
    minSampleSize n ≤ n i :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

end LossesAndMinimizers

/-! ### 3. Clustering Structure, Cluster Labels, and Relabeling Equivalence -/

section ClusteringDefs

/-- Definition 1 (`Clustering Structure`): intra-cluster distances between `w_i^*` and `w_j^*`
are at most `ε₁`, while inter-cluster distances are at least `ε₂`, with `0 ≤ ε₁ < ε₂`. -/
def IsClusteringStructure {d m C : ℕ} (wStar : Fin m → EuclideanSpace ℝ (Fin d))
    (CStar : Fin m → Fin C) (ε₁ ε₂ : ℝ) : Prop :=
  0 ≤ ε₁ ∧ ε₁ < ε₂ ∧
    (∀ i j : Fin m, CStar i = CStar j → ‖wStar i - wStar j‖ ≤ ε₁) ∧
    (∀ i j : Fin m, CStar i ≠ CStar j → ε₂ ≤ ‖wStar i - wStar j‖)

/-- Definitional unfolding of `IsClusteringStructure`. -/
theorem isClusteringStructure_def {d m C : ℕ} (wStar : Fin m → EuclideanSpace ℝ (Fin d))
    (CStar : Fin m → Fin C) (ε₁ ε₂ : ℝ) :
    IsClusteringStructure wStar CStar ε₁ ε₂ =
      (0 ≤ ε₁ ∧ ε₁ < ε₂ ∧
        (∀ i j : Fin m, CStar i = CStar j → ‖wStar i - wStar j‖ ≤ ε₁) ∧
        (∀ i j : Fin m, CStar i ≠ CStar j → ε₂ ≤ ‖wStar i - wStar j‖)) := rfl

@[simp, grind =]
theorem isClusteringStructure_iff {d m C : ℕ} {wStar : Fin m → EuclideanSpace ℝ (Fin d)}
    {CStar : Fin m → Fin C} {ε₁ ε₂ : ℝ} :
    IsClusteringStructure wStar CStar ε₁ ε₂ ↔
      0 ≤ ε₁ ∧ ε₁ < ε₂ ∧
        (∀ i j : Fin m, CStar i = CStar j → ‖wStar i - wStar j‖ ≤ ε₁) ∧
        (∀ i j : Fin m, CStar i ≠ CStar j → ε₂ ≤ ‖wStar i - wStar j‖) := Iff.rfl

/-- Definition 2 (`Cluster label`): `c' : Fin C` is the cluster label of `c` in `C'` if a strict
majority of nodes in `clusterNodes C' c` belong to `c'` under `CStar`. -/
def IsClusterLabel {m C : ℕ} {α : Type*} [DecidableEq α] (C' : Fin m → α)
    (CStar : Fin m → Fin C) (c : α) (c' : Fin C) : Prop :=
  (clusterNodes C' c).card < 2 * ((clusterNodes C' c).filter (fun i ↦ CStar i = c')).card

/-- Definitional unfolding of `IsClusterLabel`. -/
theorem isClusterLabel_def {m C : ℕ} {α : Type*} [DecidableEq α] (C' : Fin m → α)
    (CStar : Fin m → Fin C) (c : α) (c' : Fin C) :
    IsClusterLabel C' CStar c c' =
      ((clusterNodes C' c).card < 2 * ((clusterNodes C' c).filter (fun i ↦ CStar i = c')).card) :=
  rfl

@[simp, grind =]
theorem isClusterLabel_iff {m C : ℕ} {α : Type*} [DecidableEq α] {C' : Fin m → α}
    {CStar : Fin m → Fin C} {c : α} {c' : Fin C} :
    IsClusterLabel C' CStar c c' ↔
      (clusterNodes C' c).card < 2 * ((clusterNodes C' c).filter (fun i ↦ CStar i = c')).card :=
  Iff.rfl

/-- Any cluster `c` in `C'` has at most one strict-majority cluster label in `Fin C`. -/
theorem isClusterLabel_unique {m C : ℕ} {α : Type*} [DecidableEq α] {C' : Fin m → α}
    {CStar : Fin m → Fin C} {c : α} {c₁ c₂ : Fin C}
    (h₁ : IsClusterLabel C' CStar c c₁) (h₂ : IsClusterLabel C' CStar c c₂) :
    c₁ = c₂ := by
  by_contra hne
  let U := clusterNodes C' c
  let A := U.filter (fun i ↦ CStar i = c₁)
  let B := U.filter (fun i ↦ CStar i = c₂)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    simp only [A, B, Finset.mem_filter] at hiA hiB
    exact hne (hiA.2.symm.trans hiB.2)
  have hsub : A ∪ B ⊆ U := by
    intro i hi
    rcases Finset.mem_union.mp hi with hiA | hiB
    · exact (Finset.mem_filter.mp hiA).1
    · exact (Finset.mem_filter.mp hiB).1
  have hcard : A.card + B.card ≤ U.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  rw [isClusterLabel_iff] at h₁ h₂
  change U.card < 2 * A.card at h₁
  change U.card < 2 * B.card at h₂
  omega

/-- Two total clusterings `C₁ : Fin m → α` and `C₂ : Fin m → β` are equal after relabeling iff
they induce the same equivalence relation on `Fin m`. -/
def EquivClustering {m : ℕ} {α β : Type*} (C₁ : Fin m → α) (C₂ : Fin m → β) : Prop :=
  ∀ i j : Fin m, C₁ i = C₁ j ↔ C₂ i = C₂ j

/-- Definitional unfolding of `EquivClustering`. -/
theorem equivClustering_def {m : ℕ} {α β : Type*} (C₁ : Fin m → α) (C₂ : Fin m → β) :
    EquivClustering C₁ C₂ = (∀ i j : Fin m, C₁ i = C₁ j ↔ C₂ i = C₂ j) := rfl

@[simp, grind =]
theorem equivClustering_iff {m : ℕ} {α β : Type*} {C₁ : Fin m → α} {C₂ : Fin m → β} :
    EquivClustering C₁ C₂ ↔ ∀ i j : Fin m, C₁ i = C₁ j ↔ C₂ i = C₂ j := Iff.rfl

/-- An optional clustering `𝒞 : Fin m → Option α` (where `none` indicates a discarded small
cluster) recovers `CStar : Fin m → Fin C` after relabeling iff no client is discarded and `𝒞`
induces the same partition of `Fin m` as `CStar`. -/
def EquivOptClustering {m C : ℕ} {α : Type*} (𝒞 : Fin m → Option α)
    (CStar : Fin m → Fin C) : Prop :=
  (∀ i : Fin m, 𝒞 i ≠ none) ∧ ∀ i j : Fin m, 𝒞 i = 𝒞 j ↔ CStar i = CStar j

/-- Definitional unfolding of `EquivOptClustering`. -/
theorem equivOptClustering_def {m C : ℕ} {α : Type*} (𝒞 : Fin m → Option α)
    (CStar : Fin m → Fin C) :
    EquivOptClustering 𝒞 CStar =
      ((∀ i : Fin m, 𝒞 i ≠ none) ∧ ∀ i j : Fin m, 𝒞 i = 𝒞 j ↔ CStar i = CStar j) := rfl

@[simp, grind =]
theorem equivOptClustering_iff {m C : ℕ} {α : Type*} {𝒞 : Fin m → Option α}
    {CStar : Fin m → Fin C} :
    EquivOptClustering 𝒞 CStar ↔
      (∀ i : Fin m, 𝒞 i ≠ none) ∧ ∀ i j : Fin m, 𝒞 i = 𝒞 j ↔ CStar i = CStar j := Iff.rfl

end ClusteringDefs

/-! ### 4. Loss Regularity Definitions and Assumptions -/

section Regularity

/-- Definition 5 (`Coordinate-wise Lipschitz` on `𝒲`): `f` is differentiable with gradient `g` and
`|∂_k f(w)| ≤ L_k` (`0 ≤ L_k`) for every coordinate `k : Fin d` and `w ∈ 𝒲`. -/
def IsCoordLipschitzOn {d : ℕ} (𝒲 : Set (EuclideanSpace ℝ (Fin d))) (L : Fin d → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ k : Fin d, 0 ≤ L k) ∧
    (∀ w : EuclideanSpace ℝ (Fin d), HasFDerivAt f (innerSL ℝ (g w)) w) ∧
    ∀ w ∈ 𝒲, ∀ k : Fin d, |coord (g w) k| ≤ L k

/-- Definitional unfolding of `IsCoordLipschitzOn`. -/
theorem isCoordLipschitzOn_def {d : ℕ} (𝒲 : Set (EuclideanSpace ℝ (Fin d))) (L : Fin d → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsCoordLipschitzOn 𝒲 L f g =
      ((∀ k : Fin d, 0 ≤ L k) ∧
        (∀ w : EuclideanSpace ℝ (Fin d), HasFDerivAt f (innerSL ℝ (g w)) w) ∧
        ∀ w ∈ 𝒲, ∀ k : Fin d, |coord (g w) k| ≤ L k) := rfl

@[simp, grind =]
theorem isCoordLipschitzOn_iff {d : ℕ} {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {L : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsCoordLipschitzOn 𝒲 L f g ↔
      (∀ k : Fin d, 0 ≤ L k) ∧
        (∀ w : EuclideanSpace ℝ (Fin d), HasFDerivAt f (innerSL ℝ (g w)) w) ∧
        ∀ w ∈ 𝒲, ∀ k : Fin d, |coord (g w) k| ≤ L k := Iff.rfl

/-- Composite Euclidean Lipschitz constant `L̂ = √(∑_{k=1}^d L_k^2)` from Assumption 3. -/
def euclidLipNorm {d : ℕ} (L : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ k : Fin d, L k ^ 2)

/-- Definitional unfolding of `euclidLipNorm`. -/
theorem euclidLipNorm_def {d : ℕ} (L : Fin d → ℝ) :
    euclidLipNorm L = Real.sqrt (∑ k : Fin d, L k ^ 2) := rfl

theorem euclidLipNorm_nonneg {d : ℕ} (L : Fin d → ℝ) : 0 ≤ euclidLipNorm L :=
  Real.sqrt_nonneg _

theorem coord_le_euclidLipNorm {d : ℕ} {L : Fin d → ℝ} (hL : ∀ k, 0 ≤ L k) (k : Fin d) :
    L k ≤ euclidLipNorm L := by
  rw [euclidLipNorm_def, ← Real.sqrt_sq (hL k)]
  refine Real.sqrt_le_sqrt ?_
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (L j)) (Finset.mem_univ k)

/-- Combined Assumptions 1, 2, and 3 on the sample loss `f(·, z)` with gradient `gradF(·, z)`:
every sample loss is `μ`-strongly convex (`0 < μ`), `L`-smooth (`0 < L`), and `L_k`-coordinate
Lipschitz on `𝒲` for all `z : 𝒵`. -/
def IsRegularSampleLoss {d : ℕ} {𝒵 : Type*} (𝒲 : Set (EuclideanSpace ℝ (Fin d)))
    (μ L : ℝ) (Lcoord : Fin d → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 < μ ∧ 0 < L ∧
    (∀ z : 𝒵, StrongConvexOn Set.univ μ (fun w ↦ f w z)) ∧
    (∀ z : 𝒵, TauCeti.HasLipschitzGrad L (fun w ↦ f w z) (fun w ↦ gradF w z)) ∧
    (∀ z : 𝒵, IsCoordLipschitzOn 𝒲 Lcoord (fun w ↦ f w z) (fun w ↦ gradF w z))

/-- Definitional unfolding of `IsRegularSampleLoss`. -/
theorem isRegularSampleLoss_def {d : ℕ} {𝒵 : Type*} (𝒲 : Set (EuclideanSpace ℝ (Fin d)))
    (μ L : ℝ) (Lcoord : Fin d → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)) :
    IsRegularSampleLoss 𝒲 μ L Lcoord f gradF =
      (0 < μ ∧ 0 < L ∧
        (∀ z : 𝒵, StrongConvexOn Set.univ μ (fun w ↦ f w z)) ∧
        (∀ z : 𝒵, TauCeti.HasLipschitzGrad L (fun w ↦ f w z) (fun w ↦ gradF w z)) ∧
        (∀ z : 𝒵, IsCoordLipschitzOn 𝒲 Lcoord (fun w ↦ f w z) (fun w ↦ gradF w z))) := rfl

@[simp, grind =]
theorem isRegularSampleLoss_iff {d : ℕ} {𝒵 : Type*} {𝒲 : Set (EuclideanSpace ℝ (Fin d))}
    {μ L : ℝ} {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)} :
    IsRegularSampleLoss 𝒲 μ L Lcoord f gradF ↔
      0 < μ ∧ 0 < L ∧
        (∀ z : 𝒵, StrongConvexOn Set.univ μ (fun w ↦ f w z)) ∧
        (∀ z : 𝒵, TauCeti.HasLipschitzGrad L (fun w ↦ f w z) (fun w ↦ gradF w z)) ∧
        (∀ z : 𝒵, IsCoordLipschitzOn 𝒲 Lcoord (fun w ↦ f w z) (fun w ↦ gradF w z)) := Iff.rfl

end Regularity

/-! ### 5. Subroutines of `SR-FCA` -/

section Subroutines

/-- One-dimensional `β`-trimmed mean of `v : Fin J → ℝ`, removing the smallest `q = ⌊β J⌋` and
largest `q = ⌊β J⌋` sorted entries and averaging the remaining `J - 2q` entries. -/
def trimmedMean1D {J : ℕ} (β : ℝ) (v : Fin J → ℝ) : ℝ :=
  let q := Nat.floor (β * (J : ℝ))
  let σ := Tuple.sort v
  (1 / ((J - 2 * q : ℕ) : ℝ)) *
    ∑ r : Fin (J - 2 * q), v (σ ⟨q + r.1, by omega⟩)

/-- Definitional unfolding of `trimmedMean1D`. -/
theorem trimmedMean1D_def {J : ℕ} (β : ℝ) (v : Fin J → ℝ) :
    trimmedMean1D β v =
      let q := Nat.floor (β * (J : ℝ))
      let σ := Tuple.sort v
      (1 / ((J - 2 * q : ℕ) : ℝ)) *
        ∑ r : Fin (J - 2 * q), v (σ ⟨q + r.1, by omega⟩) := rfl

/-- Definition 6 (`TrMean_β`): coordinate-wise `β`-trimmed mean of `xs : Fin J → ℝ^d`. -/
def trimmedMean {d J : ℕ} (β : ℝ) (xs : Fin J → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ofCoord (fun k ↦ trimmedMean1D β (fun j ↦ coord (xs j) k))

/-- Definitional unfolding of `trimmedMean`. -/
theorem trimmedMean_def {d J : ℕ} (β : ℝ) (xs : Fin J → EuclideanSpace ℝ (Fin d)) :
    trimmedMean β xs = ofCoord (fun k ↦ trimmedMean1D β (fun j ↦ coord (xs j) k)) := rfl

@[simp, grind =]
theorem coord_trimmedMean {d J : ℕ} (β : ℝ) (xs : Fin J → EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    coord (trimmedMean β xs) k = trimmedMean1D β (fun j ↦ coord (xs j) k) := rfl

/-- Trimmed mean of a family indexed by a finite set `S : Finset α`. -/
def trimmedMeanFinset {d : ℕ} {α : Type*} (β : ℝ) (S : Finset α)
    (xs : α → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  trimmedMean β (fun j : Fin S.card ↦ xs ((S.equivFin.symm j).1))

/-- Definitional unfolding of `trimmedMeanFinset`. -/
theorem trimmedMeanFinset_def {d : ℕ} {α : Type*} (β : ℝ) (S : Finset α)
    (xs : α → EuclideanSpace ℝ (Fin d)) :
    trimmedMeanFinset β S xs =
      trimmedMean β (fun j : Fin S.card ↦ xs ((S.equivFin.symm j).1)) := rfl

/-- One projected gradient step `proj_𝒲(w - η • g(w))` onto `𝒲`. -/
def projGDStep {d : ℕ} (𝒲 : Set (EuclideanSpace ℝ (Fin d))) (η : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  Optimization.metricProj 𝒲 (w - η • g w)

/-- Definitional unfolding of `projGDStep`. -/
theorem projGDStep_def {d : ℕ} (𝒲 : Set (EuclideanSpace ℝ (Fin d))) (η : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    projGDStep 𝒲 η g w = Optimization.metricProj 𝒲 (w - η • g w) := rfl

/-- Local client training (`ONE_SHOT` inner loop): `T` steps of projected gradient descent on
client `i`'s empirical risk starting from `w₀`. -/
def localTrainGD {d m : ℕ} {𝒵 : Type*} (𝒲 : Set (EuclideanSpace ℝ (Fin d)))
    (gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (n : Fin m → ℕ) (samp : (i : Fin m) → Fin (n i) → 𝒵)
    (η : ℝ) (T : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    EuclideanSpace ℝ (Fin d) :=
  (projGDStep 𝒲 η (empGrad gradF n samp i))^[T] w₀

/-- Definitional unfolding of `localTrainGD`. -/
theorem localTrainGD_def {d m : ℕ} {𝒵 : Type*} (𝒲 : Set (EuclideanSpace ℝ (Fin d)))
    (gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (n : Fin m → ℕ) (samp : (i : Fin m) → Fin (n i) → 𝒵)
    (η : ℝ) (T : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    localTrainGD 𝒲 gradF n samp η T w₀ i =
      (projGDStep 𝒲 η (empGrad gradF n samp i))^[T] w₀ := rfl

/-- Algorithm 2 (`TrimmedMeanGD`): `T` steps of projected trimmed-mean gradient descent on the
client set `S : Finset (Fin m)` starting from `w₀`. -/
def trimmedMeanGD {d m : ℕ} {𝒵 : Type*} (𝒲 : Set (EuclideanSpace ℝ (Fin d)))
    (gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (n : Fin m → ℕ) (samp : (i : Fin m) → Fin (n i) → 𝒵)
    (β η : ℝ) (T : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) (S : Finset (Fin m)) :
    EuclideanSpace ℝ (Fin d) :=
  (projGDStep 𝒲 η (fun w ↦ trimmedMeanFinset β S (fun i ↦ empGrad gradF n samp i w)))^[T] w₀

/-- Definitional unfolding of `trimmedMeanGD`. -/
theorem trimmedMeanGD_def {d m : ℕ} {𝒵 : Type*} (𝒲 : Set (EuclideanSpace ℝ (Fin d)))
    (gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (n : Fin m → ℕ) (samp : (i : Fin m) → Fin (n i) → 𝒵)
    (β η : ℝ) (T : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) (S : Finset (Fin m)) :
    trimmedMeanGD 𝒲 gradF n samp β η T w₀ S =
      (projGDStep 𝒲 η
        (fun w ↦ trimmedMeanFinset β S (fun i ↦ empGrad gradF n samp i w)))^[T] w₀ := rfl

/-- Ordered disagreement count of a clustering `P : V → V` on a graph with adjacency `adj`. -/
def corrClusterCost {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (P : V → V) : ℕ :=
  (Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2 ∧ ((P p.1 = P p.2) ↔ ¬ adj p.1 p.2)).card

/-- Definitional unfolding of `corrClusterCost`. -/
theorem corrClusterCost_def {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (P : V → V) :
    corrClusterCost adj P =
      (Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2 ∧ ((P p.1 = P p.2) ↔ ¬ adj p.1 p.2)).card :=
  rfl

/-- `P : V → V` is an optimal correlation clustering for `adj` if it minimizes `corrClusterCost`. -/
def IsOptimalCorrClustering {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (P : V → V) : Prop :=
  ∀ Q : V → V, corrClusterCost adj P ≤ corrClusterCost adj Q

/-- Definitional unfolding of `IsOptimalCorrClustering`. -/
theorem isOptimalCorrClustering_def {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (P : V → V) :
    IsOptimalCorrClustering adj P = ∀ Q : V → V, corrClusterCost adj P ≤ corrClusterCost adj Q :=
  rfl

/-- Canonical minimum-disagreement correlation clustering on `V` selected via
`Classical.epsilon`. -/
def optCorrCluster {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] : V → V :=
  @Classical.epsilon (V → V) ⟨id⟩ (IsOptimalCorrClustering adj)

/-- Definitional unfolding of `optCorrCluster`. -/
theorem optCorrCluster_def {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] :
    optCorrCluster adj = @Classical.epsilon (V → V) ⟨id⟩ (IsOptimalCorrClustering adj) := rfl

/-- Threshold adjacency `i ≠ j ∧ ‖w i - w j‖ ≤ thresh` for `ONE_SHOT` and `MERGE`. -/
def thresholdAdj {d : ℕ} {V : Type*} (thresh : ℝ) (w : V → EuclideanSpace ℝ (Fin d))
    (u v : V) : Prop :=
  u ≠ v ∧ ‖w u - w v‖ ≤ thresh

/-- Definitional unfolding of `thresholdAdj`. -/
theorem thresholdAdj_def {d : ℕ} {V : Type*} (thresh : ℝ) (w : V → EuclideanSpace ℝ (Fin d))
    (u v : V) :
    thresholdAdj thresh w u v = (u ≠ v ∧ ‖w u - w v‖ ≤ thresh) := rfl

@[simp, grind =]
theorem thresholdAdj_iff {d : ℕ} {V : Type*} {thresh : ℝ}
    {w : V → EuclideanSpace ℝ (Fin d)} {u v : V} :
    thresholdAdj thresh w u v ↔ u ≠ v ∧ ‖w u - w v‖ ≤ thresh := Iff.rfl

/-- `ONE_SHOT` clustering from local models `wLocal`: builds the `thresh`-threshold graph,
applies correlation clustering, and retains clusters with at least `t` clients. -/
def oneShotCluster {d m : ℕ} (thresh : ℝ) (t : ℕ)
    (wLocal : Fin m → EuclideanSpace ℝ (Fin d)) : Fin m → Option (Fin m) :=
  let P := @optCorrCluster (Fin m) _ _ (thresholdAdj thresh wLocal) (Classical.decRel _)
  fun i ↦ if t ≤ (clusterNodes P (P i)).card then some (P i) else none

/-- Definitional unfolding of `oneShotCluster`. -/
theorem oneShotCluster_def {d m : ℕ} (thresh : ℝ) (t : ℕ)
    (wLocal : Fin m → EuclideanSpace ℝ (Fin d)) :
    oneShotCluster thresh t wLocal =
      (let P := @optCorrCluster (Fin m) _ _ (thresholdAdj thresh wLocal) (Classical.decRel _)
       fun i ↦ if t ≤ (clusterNodes P (P i)).card then some (P i) else none) := rfl

/-- Active cluster labels retained in an optional clustering `𝒞 : Fin m → Option (Fin m)`. -/
def activeClusters {m : ℕ} (𝒞 : Fin m → Option (Fin m)) : Finset (Fin m) :=
  Finset.univ.biUnion (fun i ↦ (𝒞 i).toFinset)

/-- Definitional unfolding of `activeClusters`. -/
theorem activeClusters_def {m : ℕ} (𝒞 : Fin m → Option (Fin m)) :
    activeClusters 𝒞 = Finset.univ.biUnion (fun i ↦ (𝒞 i).toFinset) := rfl

@[simp, grind =]
theorem mem_activeClusters_iff {m : ℕ} {𝒞 : Fin m → Option (Fin m)} {c : Fin m} :
    c ∈ activeClusters 𝒞 ↔ ∃ i : Fin m, 𝒞 i = some c := by
  simp [activeClusters_def]

/-- Nearest active cluster `argmin_{c ∈ active} ‖w_i - ω_c‖` for `RECLUSTER`. -/
def nearestCluster {d m : ℕ} [NeZero m] (active : Finset (Fin m))
    (ω : Fin m → EuclideanSpace ℝ (Fin d)) (w_i : EuclideanSpace ℝ (Fin d)) : Fin m :=
  Classical.epsilon (fun c ↦ c ∈ active ∧ ∀ c' ∈ active, ‖w_i - ω c‖ ≤ ‖w_i - ω c'‖)

/-- Definitional unfolding of `nearestCluster`. -/
theorem nearestCluster_def {d m : ℕ} [NeZero m] (active : Finset (Fin m))
    (ω : Fin m → EuclideanSpace ℝ (Fin d)) (w_i : EuclideanSpace ℝ (Fin d)) :
    nearestCluster active ω w_i =
      Classical.epsilon (fun c ↦ c ∈ active ∧ ∀ c' ∈ active, ‖w_i - ω c‖ ≤ ‖w_i - ω c'‖) := rfl

/-- Algorithm 3 (`RECLUSTER`): reassigns each client `i : Fin m` to its nearest active cluster
center `ω_c` in Euclidean norm (returning `none` only if `active` is empty). -/
def recluster {d m : ℕ} [NeZero m] (active : Finset (Fin m))
    (ω : Fin m → EuclideanSpace ℝ (Fin d))
    (wLocal : Fin m → EuclideanSpace ℝ (Fin d)) : Fin m → Option (Fin m) :=
  fun i ↦ if active.Nonempty then some (nearestCluster active ω (wLocal i)) else none

/-- Definitional unfolding of `recluster`. -/
theorem recluster_def {d m : ℕ} [NeZero m] (active : Finset (Fin m))
    (ω : Fin m → EuclideanSpace ℝ (Fin d))
    (wLocal : Fin m → EuclideanSpace ℝ (Fin d)) :
    recluster active ω wLocal =
      fun i ↦ if active.Nonempty then some (nearestCluster active ω (wLocal i)) else none := rfl

/-- Algorithm 4 (`MERGE`): forms the `thresh`-threshold graph on active clusters `active` of
`𝒞'`, partitions them by correlation clustering, merges client sets of grouped clusters, retains
merged groups with at least `t` clients, and averages their cluster models. -/
def mergeClusters {d m : ℕ} (𝒞' : Fin m → Option (Fin m))
    (ω : Fin m → EuclideanSpace ℝ (Fin d)) (thresh : ℝ) (t : ℕ) :
    (Fin m → Option (Fin m)) × (Fin m → EuclideanSpace ℝ (Fin d)) :=
  let active := activeClusters 𝒞'
  let adj : active → active → Prop := fun u v ↦ thresholdAdj thresh (fun x : active ↦ ω x.1) u v
  let P := @optCorrCluster active _ _ adj (Classical.decRel _)
  let groupOf : active → Finset (Fin m) :=
    fun u ↦ (Finset.univ.filter (fun v : active ↦ P v = P u)).image Subtype.val
  let mergedClients : active → Finset (Fin m) :=
    fun u ↦ (groupOf u).biUnion (fun c ↦ clusterNodes 𝒞' (some c))
  let repOf : active → Fin m :=
    fun u ↦ (groupOf u).min' ⟨u.1, Finset.mem_image.mpr ⟨u, by simp, rfl⟩⟩
  let 𝒞_out : Fin m → Option (Fin m) := fun i ↦
    match 𝒞' i with
    | none => none
    | some c =>
      if hc : c ∈ active then
        if t ≤ (mergedClients ⟨c, hc⟩).card then some (repOf ⟨c, hc⟩) else none
      else none
  let ω_out : Fin m → EuclideanSpace ℝ (Fin d) := fun c_rep ↦
    if h : ∃ u : active, repOf u = c_rep then
      let G := groupOf (Classical.choose h)
      (1 / (G.card : ℝ)) • ∑ c ∈ G, ω c
    else 0
  (𝒞_out, ω_out)

/-- Definitional unfolding of `mergeClusters`. -/
theorem mergeClusters_def {d m : ℕ} (𝒞' : Fin m → Option (Fin m))
    (ω : Fin m → EuclideanSpace ℝ (Fin d)) (thresh : ℝ) (t : ℕ) :
    mergeClusters 𝒞' ω thresh t =
      (let active := activeClusters 𝒞'
       let adj : active → active → Prop :=
         fun u v ↦ thresholdAdj thresh (fun x : active ↦ ω x.1) u v
       let P := @optCorrCluster active _ _ adj (Classical.decRel _)
       let groupOf : active → Finset (Fin m) :=
         fun u ↦ (Finset.univ.filter (fun v : active ↦ P v = P u)).image Subtype.val
       let mergedClients : active → Finset (Fin m) :=
         fun u ↦ (groupOf u).biUnion (fun c ↦ clusterNodes 𝒞' (some c))
       let repOf : active → Fin m :=
         fun u ↦ (groupOf u).min' ⟨u.1, Finset.mem_image.mpr ⟨u, by simp, rfl⟩⟩
       let 𝒞_out : Fin m → Option (Fin m) := fun i ↦
         match 𝒞' i with
         | none => none
         | some c =>
           if hc : c ∈ active then
             if t ≤ (mergedClients ⟨c, hc⟩).card then some (repOf ⟨c, hc⟩) else none
           else none
       let ω_out : Fin m → EuclideanSpace ℝ (Fin d) := fun c_rep ↦
         if h : ∃ u : active, repOf u = c_rep then
           let G := groupOf (Classical.choose h)
           (1 / (G.card : ℝ)) • ∑ c ∈ G, ω c
         else 0
       (𝒞_out, ω_out)) := rfl

/-- One full iteration of `REFINE`: `TrimmedMeanGD` on each active cluster of `𝒞`, followed by
`RECLUSTER` and `MERGE`. -/
def refineStep {d m : ℕ} [NeZero m] {𝒵 : Type*} (𝒲 : Set (EuclideanSpace ℝ (Fin d)))
    (gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (n : Fin m → ℕ) (samp : (i : Fin m) → Fin (n i) → 𝒵)
    (wLocal : Fin m → EuclideanSpace ℝ (Fin d))
    (β η thresh : ℝ) (t T : ℕ) (w₀ : EuclideanSpace ℝ (Fin d))
    (𝒞 : Fin m → Option (Fin m)) :
    (Fin m → Option (Fin m)) × (Fin m → EuclideanSpace ℝ (Fin d)) :=
  let active := activeClusters 𝒞
  let ω : Fin m → EuclideanSpace ℝ (Fin d) :=
    fun c ↦ trimmedMeanGD 𝒲 gradF n samp β η T w₀ (clusterNodes 𝒞 (some c))
  let 𝒞' := recluster active ω wLocal
  mergeClusters 𝒞' ω thresh t

/-- Definitional unfolding of `refineStep`. -/
theorem refineStep_def {d m : ℕ} [NeZero m] {𝒵 : Type*} (𝒲 : Set (EuclideanSpace ℝ (Fin d)))
    (gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (n : Fin m → ℕ) (samp : (i : Fin m) → Fin (n i) → 𝒵)
    (wLocal : Fin m → EuclideanSpace ℝ (Fin d))
    (β η thresh : ℝ) (t T : ℕ) (w₀ : EuclideanSpace ℝ (Fin d))
    (𝒞 : Fin m → Option (Fin m)) :
    refineStep 𝒲 gradF n samp wLocal β η thresh t T w₀ 𝒞 =
      (let active := activeClusters 𝒞
       let ω : Fin m → EuclideanSpace ℝ (Fin d) :=
         fun c ↦ trimmedMeanGD 𝒲 gradF n samp β η T w₀ (clusterNodes 𝒞 (some c))
       let 𝒞' := recluster active ω wLocal
       mergeClusters 𝒞' ω thresh t) := rfl

/-- Algorithm 1 (`SR-FCA`): initializes with `ONE_SHOT` and runs `R` steps of `REFINE` (returning
the final clustering `𝒞_R` and cluster models after `R` refinement steps). -/
def srFca {d m : ℕ} [NeZero m] {𝒵 : Type*} (𝒲 : Set (EuclideanSpace ℝ (Fin d)))
    (gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (n : Fin m → ℕ) (samp : (i : Fin m) → Fin (n i) → 𝒵)
    (β η thresh : ℝ) (t T R : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) :
    (Fin m → Option (Fin m)) × (Fin m → EuclideanSpace ℝ (Fin d)) :=
  let wLocal := localTrainGD 𝒲 gradF n samp η T w₀
  let 𝒞₀ := oneShotCluster thresh t wLocal
  let step : (Fin m → Option (Fin m)) × (Fin m → EuclideanSpace ℝ (Fin d)) →
      (Fin m → Option (Fin m)) × (Fin m → EuclideanSpace ℝ (Fin d)) :=
    fun st ↦ refineStep 𝒲 gradF n samp wLocal β η thresh t T w₀ st.1
  step^[R] (𝒞₀, fun _ ↦ w₀)

/-- Definitional unfolding of `srFca`. -/
theorem srFca_def {d m : ℕ} [NeZero m] {𝒵 : Type*} (𝒲 : Set (EuclideanSpace ℝ (Fin d)))
    (gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (n : Fin m → ℕ) (samp : (i : Fin m) → Fin (n i) → 𝒵)
    (β η thresh : ℝ) (t T R : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) :
    srFca 𝒲 gradF n samp β η thresh t T R w₀ =
      (let wLocal := localTrainGD 𝒲 gradF n samp η T w₀
       let 𝒞₀ := oneShotCluster thresh t wLocal
       let step : (Fin m → Option (Fin m)) × (Fin m → EuclideanSpace ℝ (Fin d)) →
           (Fin m → Option (Fin m)) × (Fin m → EuclideanSpace ℝ (Fin d)) :=
         fun st ↦ refineStep 𝒲 gradF n samp wLocal β η thresh t T w₀ st.1
       step^[R] (𝒞₀, fun _ ↦ w₀)) := rfl

/-- Specification of `nearestCluster`: when `active` is nonempty, `nearestCluster active ω w_i`
belongs to `active` and minimizes `‖w_i - ω c‖` over `c ∈ active`. -/
theorem nearestCluster_spec {d m : ℕ} [NeZero m] {active : Finset (Fin m)} (hact : active.Nonempty)
    (ω : Fin m → EuclideanSpace ℝ (Fin d)) (w_i : EuclideanSpace ℝ (Fin d)) :
    nearestCluster active ω w_i ∈ active ∧
      ∀ c' ∈ active, ‖w_i - ω (nearestCluster active ω w_i)‖ ≤ ‖w_i - ω c'‖ := by
  rw [nearestCluster_def]
  exact Classical.epsilon_spec (Finset.exists_min_image active (fun c ↦ ‖w_i - ω c‖) hact)

theorem nearestCluster_mem {d m : ℕ} [NeZero m] {active : Finset (Fin m)} (hact : active.Nonempty)
    (ω : Fin m → EuclideanSpace ℝ (Fin d)) (w_i : EuclideanSpace ℝ (Fin d)) :
    nearestCluster active ω w_i ∈ active :=
  (nearestCluster_spec hact ω w_i).1

theorem nearestCluster_le {d m : ℕ} [NeZero m] {active : Finset (Fin m)} (hact : active.Nonempty)
    (ω : Fin m → EuclideanSpace ℝ (Fin d)) (w_i : EuclideanSpace ℝ (Fin d))
    {c' : Fin m} (hc' : c' ∈ active) :
    ‖w_i - ω (nearestCluster active ω w_i)‖ ≤ ‖w_i - ω c'‖ :=
  (nearestCluster_spec hact ω w_i).2 c' hc'

/-- If `c₀ ∈ active` has strictly smaller distance `‖w_i - ω c₀‖ < ‖w_i - ω c'‖` for all
`c' ∈ active` with `c' ≠ c₀`, then `nearestCluster active ω w_i = c₀`. -/
theorem nearestCluster_eq_of_strict_min {d m : ℕ} [NeZero m] {active : Finset (Fin m)}
    (ω : Fin m → EuclideanSpace ℝ (Fin d)) (w_i : EuclideanSpace ℝ (Fin d))
    {c₀ : Fin m} (hc₀ : c₀ ∈ active)
    (hstrict : ∀ c' ∈ active, c' ≠ c₀ → ‖w_i - ω c₀‖ < ‖w_i - ω c'‖) :
    nearestCluster active ω w_i = c₀ := by
  have hact : active.Nonempty := ⟨c₀, hc₀⟩
  by_contra hne
  have h1 := nearestCluster_le hact ω w_i hc₀
  have h2 := hstrict (nearestCluster active ω w_i) (nearestCluster_mem hact ω w_i) hne
  linarith

@[simp, grind =]
theorem recluster_of_nonempty {d m : ℕ} [NeZero m] {active : Finset (Fin m)}
    (hact : active.Nonempty) (ω : Fin m → EuclideanSpace ℝ (Fin d))
    (wLocal : Fin m → EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    recluster active ω wLocal i = some (nearestCluster active ω (wLocal i)) := by
  simp [recluster_def, hact]

/-- Resampled multi-step `SR-FCA`: initializes with `oneShotCluster` on `samps 0` and folds `R`
steps of `refineStep`, resampling fresh client batches `samps r.succ` (`localTrainGD` and
`trimmedMeanGD`) at each round `r : Fin R`. -/
def srFcaResampled {d m : ℕ} [NeZero m] {𝒵 : Type*}
    (𝒲 : Set (EuclideanSpace ℝ (Fin d)))
    (gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (n : Fin m → ℕ) (β η thresh : ℝ) (t T R : ℕ)
    (w₀ : EuclideanSpace ℝ (Fin d))
    (samps : Fin (R + 1) → (i : Fin m) → Fin (n i) → 𝒵) :
    (Fin m → Option (Fin m)) × (Fin m → EuclideanSpace ℝ (Fin d)) :=
  let 𝒞₀ := oneShotCluster thresh t (localTrainGD 𝒲 gradF n (samps 0) η T w₀)
  Fin.foldl R
    (fun st r ↦
      let samp := samps r.succ
      refineStep 𝒲 gradF n samp (localTrainGD 𝒲 gradF n samp η T w₀)
        β η thresh t T w₀ st.1)
    (𝒞₀, fun _ ↦ w₀)

/-- Definitional unfolding of `srFcaResampled`. -/
theorem srFcaResampled_def {d m : ℕ} [NeZero m] {𝒵 : Type*}
    (𝒲 : Set (EuclideanSpace ℝ (Fin d)))
    (gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (n : Fin m → ℕ) (β η thresh : ℝ) (t T R : ℕ)
    (w₀ : EuclideanSpace ℝ (Fin d))
    (samps : Fin (R + 1) → (i : Fin m) → Fin (n i) → 𝒵) :
    srFcaResampled 𝒲 gradF n β η thresh t T R w₀ samps =
      (let 𝒞₀ := oneShotCluster thresh t (localTrainGD 𝒲 gradF n (samps 0) η T w₀)
       Fin.foldl R
         (fun st r ↦
           let samp := samps r.succ
           refineStep 𝒲 gradF n samp (localTrainGD 𝒲 gradF n samp η T w₀)
             β η thresh t T w₀ st.1)
         (𝒞₀, fun _ ↦ w₀)) := rfl

/-- Zero-round `srFcaResampled` returns the `oneShotCluster` initialization on `samps 0`. -/
theorem srFcaResampled_zero {d m : ℕ} [NeZero m] {𝒵 : Type*}
    (𝒲 : Set (EuclideanSpace ℝ (Fin d)))
    (gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (n : Fin m → ℕ) (β η thresh : ℝ) (t T : ℕ)
    (w₀ : EuclideanSpace ℝ (Fin d))
    (samps : Fin 1 → (i : Fin m) → Fin (n i) → 𝒵) :
    srFcaResampled 𝒲 gradF n β η thresh t T 0 w₀ samps =
      (oneShotCluster thresh t (localTrainGD 𝒲 gradF n (samps 0) η T w₀), fun _ ↦ w₀) := by
  rw [srFcaResampled_def, Fin.foldl_zero]

/-- Inductive step of `srFcaResampled`: round `R + 1` applies `refineStep` using batch
`samps (Fin.last (R + 1))` to the round-`R` clustering from `fun r ↦ samps r.castSucc`. -/
theorem srFcaResampled_succ {d m : ℕ} [NeZero m] {𝒵 : Type*}
    (𝒲 : Set (EuclideanSpace ℝ (Fin d)))
    (gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (n : Fin m → ℕ) (β η thresh : ℝ) (t T R : ℕ)
    (w₀ : EuclideanSpace ℝ (Fin d))
    (samps : Fin (R + 2) → (i : Fin m) → Fin (n i) → 𝒵) :
    srFcaResampled 𝒲 gradF n β η thresh t T (R + 1) w₀ samps =
      (let prev := srFcaResampled 𝒲 gradF n β η thresh t T R w₀ (fun r ↦ samps r.castSucc)
       let samp := samps (Fin.last (R + 1))
       refineStep 𝒲 gradF n samp (localTrainGD 𝒲 gradF n samp η T w₀)
         β η thresh t T w₀ prev.1) := by
  rw [srFcaResampled_def, srFcaResampled_def]
  dsimp only
  rw [Fin.foldl_succ_last]
  rfl

end Subroutines

/-! ### 6. Non-Vacuity Benchmarks on Non-Degenerate Parameters -/

section NonVacuity

private lemma norm_ofCoord_two_sub (a b : ℝ) :
    ‖ofCoord ![a, 0] - ofCoord ![b, 0]‖ = |a - b| := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_eq_sum_coord_sq]
  simp [Fin.sum_univ_two, Real.sqrt_sq_eq_abs]

/-- Non-degenerate 2D, 2-cluster, 4-machine witness inhabiting `IsClusteringStructure` and
`IsClusterLabel`. -/
theorem exists_nondegenerate_clustering_witness :
    ∃ (wStar : Fin 4 → EuclideanSpace ℝ (Fin 2)) (CStar : Fin 4 → Fin 2),
      IsClusteringStructure wStar CStar (1 / 2) 2 ∧
      minClusterSize CStar = 2 ∧
      IsClusterLabel (fun i : Fin 4 ↦ CStar i) CStar 0 0 ∧
      IsClusterLabel (fun i : Fin 4 ↦ CStar i) CStar 1 1 := by
  let w₀ : EuclideanSpace ℝ (Fin 2) := ofCoord ![0, 0]
  let w₁ : EuclideanSpace ℝ (Fin 2) := ofCoord ![1 / 4, 0]
  let w₂ : EuclideanSpace ℝ (Fin 2) := ofCoord ![3, 0]
  let w₃ : EuclideanSpace ℝ (Fin 2) := ofCoord ![13 / 4, 0]
  let wStar : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun i ↦
    match i with | 0 => w₀ | 1 => w₁ | 2 => w₂ | 3 => w₃
  let CStar : Fin 4 → Fin 2 := fun i ↦
    match i with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1
  refine ⟨wStar, CStar, ⟨by norm_num, by norm_num, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [wStar, CStar, w₀, w₁, w₂, w₃] at hij ⊢
    all_goals first | contradiction | (rw [norm_ofCoord_two_sub]; norm_num)
  · intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [wStar, CStar, w₀, w₁, w₂, w₃] at hij ⊢
    all_goals first | contradiction | (rw [norm_ofCoord_two_sub]; norm_num)
  · decide
  · simp only [isClusterLabel_iff]; decide
  · simp only [isClusterLabel_iff]; decide

end NonVacuity

end Papers.arxiv_2210_11538

end
