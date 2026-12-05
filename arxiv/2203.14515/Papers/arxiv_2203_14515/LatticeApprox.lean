module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqian Gong, Benedetto Piccoli, "A
   measure model for the spread of viral infections with mutations", arXiv:2203.14515,
   https://arxiv.org/abs/2203.14515. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2203_14515.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.OptimalTransport.Coupling
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Section 2: Lattice Approximations and LAS Support Bounds

Formalization of Lemmas 2.5 and 2.7 of Xiaoqian Gong and Benedetto Piccoli, *A measure model for
the spread of viral infections with mutations* (`arXiv:2203.14515`), using standard Lean axioms.

## Main declarations

- Lattice grid API: `measurableSet_spaceCell`, `measurableSet_velCell`, `disjoint_spaceCell`,
  `disjoint_velCell`, `spaceGridPoint_mem_spaceCell`, `velGridPoint_mem_velCell`,
  `norm_sub_spaceGridPoint_le`, `norm_sub_velGridPoint_le`, `ball_subset_biUnion_spaceCell`,
  `ball_subset_biUnion_velCell`, `spaceApprox_univ_eq_of_support_subset`,
  `spaceApprox_support_subset_ball`, `spaceApprox_eq_self_of_support_subset_grid`,
  `velApprox_fst_eq`.
- Lemma 2.5: `gWassDist_spaceApprox_le`, `lemma_2_5_spaceApprox`,
  `lemma_2_5_velApprox_counterexample`, `lemma_2_5_velApprox_repaired`.
- Lemma 2.7: `lemma_2_7_las_support_bound`.
-/

namespace Papers.arxiv_2203_14515

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

public section

noncomputable section

/-! ### 1. Lattice Grid Helpers and Quantizers -/

private theorem ae_mem_support {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] (μ : Measure X) : ∀ᵐ x ∂μ, x ∈ μ.support :=
  ae_iff.mpr μ.measure_compl_support

private theorem measure_finset_sum_apply {ι X : Type*} [MeasurableSpace X] (s : Finset ι)
    (μ : ι → Measure X) (A : Set X) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem measure_map_finset_sum {ι X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (s : Finset ι) (μ : ι → Measure X) {f : X → Y} (hf : Measurable f) :
    (∑ i ∈ s, μ i).map f = ∑ i ∈ s, (μ i).map f := by
  ext A hA; rw [Measure.map_apply hf hA, measure_finset_sum_apply, measure_finset_sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ (Measure.map_apply hf hA).symm

private theorem measurableSet_gridCell {n : ℕ} (d : ℝ) (i : Fin n → ℤ) :
    MeasurableSet {x : Euc n | ∀ r, (i r : ℝ) / d ≤ x r ∧ x r < ((i r : ℝ) + 1) / d} := by
  rw [show {x : Euc n | ∀ r, (i r : ℝ) / d ≤ x r ∧ x r < ((i r : ℝ) + 1) / d} =
      ⋂ r : Fin n, (fun x : Euc n ↦ x r) ⁻¹' Ico ((i r : ℝ) / d) (((i r : ℝ) + 1) / d) by
    ext x; simp]
  exact MeasurableSet.iInter fun r ↦
    measurableSet_Ico.preimage (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) r).measurable

private theorem disjoint_gridCell {n : ℕ} {d : ℝ} (hd : 0 ≤ d) {i i' : Fin n → ℤ} (h : i ≠ i')
    {x : Euc n} (h1 : ∀ r, (i r : ℝ) / d ≤ x r ∧ x r < ((i r : ℝ) + 1) / d)
    (h2 : ∀ r, (i' r : ℝ) / d ≤ x r ∧ x r < ((i' r : ℝ) + 1) / d) : False := by
  obtain ⟨r, hr⟩ := Function.ne_iff.mp h
  rcases hd.eq_or_lt with rfl | hdpos
  · have := h1 r; simp at this; linarith
  · have hi1 : i r < i' r + 1 := by
      exact_mod_cast (div_lt_div_iff_of_pos_right hdpos).mp (lt_of_le_of_lt (h1 r).1 (h2 r).2)
    have hi2 : i' r < i r + 1 := by
      exact_mod_cast (div_lt_div_iff_of_pos_right hdpos).mp (lt_of_le_of_lt (h2 r).1 (h1 r).2)
    omega

private theorem norm_sub_gridPoint_le {n : ℕ} {d : ℝ} (hd : 0 < d) {i : Fin n → ℤ} {x y : Euc n}
    (hy : ∀ r, y r = (i r : ℝ) / d)
    (hx : ∀ r, (i r : ℝ) / d ≤ x r ∧ x r < ((i r : ℝ) + 1) / d) :
    ‖x - y‖ ≤ Real.sqrt n * (1 / d) := by
  rw [EuclideanSpace.norm_eq]
  calc Real.sqrt (∑ r : Fin n, ‖(x - y) r‖ ^ 2)
      ≤ Real.sqrt (∑ _r : Fin n, (1 / d) ^ 2) := Real.sqrt_le_sqrt <| Finset.sum_le_sum fun r _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (by
          rw [PiLp.sub_apply, hy r, Real.norm_eq_abs, abs_of_nonneg (by linarith [(hx r).1])]
          linarith [(hx r).2, add_div (i r : ℝ) 1 d]) 2
    _ = Real.sqrt n * (1 / d) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / d)]

theorem measurableSet_spaceCell {n : ℕ} (N : ℕ) (i : Fin n → ℤ) :
    MeasurableSet (spaceCell N i) := by
  convert measurableSet_gridCell ((N : ℝ) ^ 2) i using 1; ext x; exact mem_spaceCell_iff
theorem measurableSet_velCell {n : ℕ} (N : ℕ) (j : Fin n → ℤ) :
    MeasurableSet (velCell N j) := by
  convert measurableSet_gridCell (N : ℝ) j using 1; ext v; exact mem_velCell_iff

theorem disjoint_spaceCell {n N : ℕ} {i i' : Fin n → ℤ} (h : i ≠ i') :
    Disjoint (spaceCell N i) (spaceCell N i') :=
  Set.disjoint_left.mpr fun _ hx hx' ↦ disjoint_gridCell (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ 2) h
    (mem_spaceCell_iff.mp hx) (mem_spaceCell_iff.mp hx')
theorem disjoint_velCell {n N : ℕ} {j j' : Fin n → ℤ} (h : j ≠ j') :
    Disjoint (velCell N j) (velCell N j') :=
  Set.disjoint_left.mpr fun _ hv hv' ↦
    disjoint_gridCell (Nat.cast_nonneg N) h (mem_velCell_iff.mp hv) (mem_velCell_iff.mp hv')

theorem spaceGridPoint_injective {n N : ℕ} (hN : 1 ≤ N) :
    Function.Injective (spaceGridPoint (n := n) N) := fun i i' h ↦ funext fun r ↦ by
  have hr : (i r : ℝ) / ((N : ℝ) ^ 2) = (i' r : ℝ) / ((N : ℝ) ^ 2) := by
    simpa [spaceGridPoint_apply] using congrFun (congrArg WithLp.ofLp h) r
  exact_mod_cast (div_left_inj₀ (by positivity : ((N : ℝ) ^ 2) ≠ 0)).mp hr

theorem spaceGridPoint_mem_spaceCell {n N : ℕ} (hN : 1 ≤ N) (i : Fin n → ℤ) :
    spaceGridPoint N i ∈ spaceCell N i :=
  mem_spaceCell_iff.mpr fun r ↦ by
    rw [spaceGridPoint_apply]
    exact ⟨le_rfl, (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < (N : ℝ) ^ 2)).mpr
      (by linarith)⟩
theorem velGridPoint_mem_velCell {n N : ℕ} (hN : 1 ≤ N) (j : Fin n → ℤ) :
    velGridPoint N j ∈ velCell N j :=
  mem_velCell_iff.mpr fun r ↦ by
    rw [velGridPoint_apply]
    exact ⟨le_rfl, (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < (N : ℝ))).mpr
      (by linarith)⟩

theorem norm_sub_spaceGridPoint_le {n N : ℕ} (hN : 1 ≤ N) {i : Fin n → ℤ} {x : Euc n}
    (hx : x ∈ spaceCell N i) : ‖x - spaceGridPoint N i‖ ≤ Real.sqrt n * spaceStep N := by
  rw [spaceStep_def]
  exact norm_sub_gridPoint_le (by positivity) (spaceGridPoint_apply i) (mem_spaceCell_iff.mp hx)
theorem norm_sub_velGridPoint_le {n N : ℕ} (hN : 1 ≤ N) {j : Fin n → ℤ} {v : Euc n}
    (hv : v ∈ velCell N j) : ‖v - velGridPoint N j‖ ≤ Real.sqrt n * velStep N := by
  rw [velStep_def]
  exact norm_sub_gridPoint_le (by positivity) (velGridPoint_apply j) (mem_velCell_iff.mp hv)

theorem closedBall_subset_biUnion_spaceCell {n N : ℕ} (hN : 1 ≤ N) :
    Metric.closedBall (0 : Euc n) (N : ℝ) ⊆ ⋃ i ∈ spaceGridIndices n N, spaceCell N i := by
  intro x hx; rw [Metric.mem_closedBall, dist_zero_right] at hx
  have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  refine mem_biUnion (x := fun r ↦ ⌊x r * (N : ℝ) ^ 2⌋) (mem_spaceGridIndices_iff.mpr fun r ↦ ?_)
    (mem_spaceCell_iff.mpr fun r ↦ ⟨(div_le_iff₀ hN2).mpr (Int.floor_le _),
      (lt_div_iff₀ hN2).mpr (Int.lt_floor_add_one _)⟩)
  have hxr : |x r| ≤ (N : ℝ) := le_trans (PiLp.norm_apply_le x r) hx
  refine ⟨Int.le_floor.mpr ?_, Int.floor_le_iff.mpr ?_⟩ <;> push_cast <;>
    nlinarith [neg_le_of_abs_le hxr, le_of_abs_le hxr]
theorem ball_subset_biUnion_spaceCell {n N : ℕ} (hN : 1 ≤ N) :
    Metric.ball (0 : Euc n) (N : ℝ) ⊆ ⋃ i ∈ spaceGridIndices n N, spaceCell N i :=
  Metric.ball_subset_closedBall.trans (closedBall_subset_biUnion_spaceCell hN)

theorem closedBall_subset_biUnion_velCell {n N : ℕ} (hN : 1 ≤ N) :
    Metric.closedBall (0 : Euc n) (N : ℝ) ⊆ ⋃ j ∈ velGridIndices n N, velCell N j := by
  intro v hv; rw [Metric.mem_closedBall, dist_zero_right] at hv
  have hNr : (0 : ℝ) < (N : ℝ) := by positivity
  refine mem_biUnion (x := fun r ↦ ⌊v r * (N : ℝ)⌋) (mem_velGridIndices_iff.mpr fun r ↦ ?_)
    (mem_velCell_iff.mpr fun r ↦ ⟨(div_le_iff₀ hNr).mpr (Int.floor_le _),
      (lt_div_iff₀ hNr).mpr (Int.lt_floor_add_one _)⟩)
  have hvr : |v r| ≤ (N : ℝ) := le_trans (PiLp.norm_apply_le v r) hv
  refine ⟨Int.le_floor.mpr ?_, Int.floor_le_iff.mpr ?_⟩ <;> push_cast <;>
    nlinarith [neg_le_of_abs_le hvr, le_of_abs_le hvr]
theorem ball_subset_biUnion_velCell {n N : ℕ} (hN : 1 ≤ N) :
    Metric.ball (0 : Euc n) (N : ℝ) ⊆ ⋃ j ∈ velGridIndices n N, velCell N j :=
  Metric.ball_subset_closedBall.trans (closedBall_subset_biUnion_velCell hN)

/-- Spatial lattice quantizer sending each `x ∈ spaceCell N i` to `spaceGridPoint N i`. -/
def spaceQuantizer {n : ℕ} (N : ℕ) (x : Euc n) : Euc n :=
  spaceGridPoint N fun r ↦ ⌊x r * (N : ℝ) ^ 2⌋
/-- Velocity lattice quantizer sending each `v ∈ velCell N j` to `velGridPoint N j`. -/
def velQuantizer {n : ℕ} (N : ℕ) (v : Euc n) : Euc n :=
  velGridPoint N fun r ↦ ⌊v r * (N : ℝ)⌋

theorem spaceQuantizer_def {n : ℕ} (N : ℕ) (x : Euc n) :
    spaceQuantizer N x = spaceGridPoint N fun r ↦ ⌊x r * (N : ℝ) ^ 2⌋ := by rfl
theorem velQuantizer_def {n : ℕ} (N : ℕ) (v : Euc n) :
    velQuantizer N v = velGridPoint N fun r ↦ ⌊v r * (N : ℝ)⌋ := by rfl

private theorem measurable_gridQuantizer {n : ℕ} (d : ℝ) :
    Measurable fun x : Euc n ↦ WithLp.toLp 2 fun r ↦ (⌊x r * d⌋ : ℝ) / d :=
  (WithLp.measurable_toLp 2 _).comp <| Measurable.of_eval fun r ↦
    (measurable_from_top.comp (Int.measurable_floor.comp
      ((PiLp.continuous_apply 2 _ r).measurable.mul_const _))).div_const _

theorem measurable_spaceQuantizer {n : ℕ} (N : ℕ) : Measurable (spaceQuantizer (n := n) N) := by
  convert measurable_gridQuantizer ((N : ℝ) ^ 2) using 1; ext x r; exact spaceGridPoint_apply _ r
theorem measurable_velQuantizer {n : ℕ} (N : ℕ) : Measurable (velQuantizer (n := n) N) := by
  convert measurable_gridQuantizer (N : ℝ) using 1; ext v r; exact velGridPoint_apply _ r

theorem spaceQuantizer_eq_of_mem {n N : ℕ} (hN : 1 ≤ N) {i : Fin n → ℤ} {x : Euc n}
    (hx : x ∈ spaceCell N i) : spaceQuantizer N x = spaceGridPoint N i := by
  rw [spaceQuantizer_def]; congr 1; funext r; have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  exact Int.floor_eq_iff.mpr ⟨(div_le_iff₀ hN2).mp ((mem_spaceCell_iff.mp hx) r).1,
    (lt_div_iff₀ hN2).mp ((mem_spaceCell_iff.mp hx) r).2⟩
theorem velQuantizer_eq_of_mem {n N : ℕ} (hN : 1 ≤ N) {j : Fin n → ℤ} {v : Euc n}
    (hv : v ∈ velCell N j) : velQuantizer N v = velGridPoint N j := by
  rw [velQuantizer_def]; congr 1; funext r; have hNr : (0 : ℝ) < (N : ℝ) := by positivity
  exact Int.floor_eq_iff.mpr ⟨(div_le_iff₀ hNr).mp ((mem_velCell_iff.mp hv) r).1,
    (lt_div_iff₀ hNr).mp ((mem_velCell_iff.mp hv) r).2⟩

theorem spaceApprox_eq_map_spaceQuantizer_of_subset {n N : ℕ} (hN : 1 ≤ N) {μ : Measure (Euc n)}
    (hsupp : μ.support ⊆ ⋃ i ∈ spaceGridIndices n N, spaceCell N i) :
    spaceApprox N μ = μ.map (spaceQuantizer N) := by
  ext s hs
  rw [Measure.map_apply (measurable_spaceQuantizer N) hs, spaceApprox_def, measure_finset_sum_apply]
  have hsplit : μ (spaceQuantizer N ⁻¹' s) =
      μ (spaceQuantizer N ⁻¹' s ∩ ⋃ i ∈ spaceGridIndices n N, spaceCell N i) := by
    have h := measure_inter_add_sdiff (spaceQuantizer N ⁻¹' s)
      (Finset.measurableSet_biUnion (spaceGridIndices n N) fun i _ ↦ measurableSet_spaceCell N i)
      (μ := μ)
    rw [measure_mono_null (Set.sdiff_subset_compl _ _)
      (measure_mono_null (Set.compl_subset_compl.mpr hsupp) μ.measure_compl_support),
      add_zero] at h; exact h.symm
  rw [hsplit, show spaceQuantizer N ⁻¹' s ∩ (⋃ i ∈ spaceGridIndices n N, spaceCell N i) =
      ⋃ i ∈ spaceGridIndices n N, (spaceQuantizer N ⁻¹' s ∩ spaceCell N i) by ext x; simp,
    measure_biUnion_finset (fun _ _ _ _ hne ↦
      (disjoint_spaceCell hne).mono inter_subset_right inter_subset_right)
      (fun _ _ ↦ (hs.preimage (measurable_spaceQuantizer N)).inter (measurableSet_spaceCell N _))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  by_cases hmem : spaceGridPoint N i ∈ s
  · rw [show spaceQuantizer N ⁻¹' s ∩ spaceCell N i = spaceCell N i by
      ext x; refine ⟨fun h ↦ h.2, fun hx ↦ ⟨?_, hx⟩⟩
      rw [mem_preimage, spaceQuantizer_eq_of_mem hN hx]; exact hmem]; simp [hmem]
  · rw [show spaceQuantizer N ⁻¹' s ∩ spaceCell N i = ∅ by
      ext x; simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
      intro hxs hx; rw [spaceQuantizer_eq_of_mem hN hx] at hxs; exact hmem hxs]; simp [hmem]

theorem spaceApprox_eq_map_spaceQuantizer {n N : ℕ} (hN : 1 ≤ N) {μ : Measure (Euc n)}
    (hsupp : μ.support ⊆ Metric.closedBall 0 (N : ℝ)) :
    spaceApprox N μ = μ.map (spaceQuantizer N) :=
  spaceApprox_eq_map_spaceQuantizer_of_subset hN
    (hsupp.trans (closedBall_subset_biUnion_spaceCell hN))

theorem isCompactFiniteMeasure_spaceApprox {n N : ℕ} {μ : Measure (Euc n)} [IsFiniteMeasure μ] :
    IsCompactFiniteMeasure (spaceApprox N μ) := by
  rw [spaceApprox_def]
  exact isCompactFiniteMeasure_finset_sum _ fun _ _ ↦
    isCompactFiniteMeasure_smul (isCompactFiniteMeasure_dirac _) (measure_ne_top μ _)

theorem spaceApprox_univ_eq_of_support_subset {n N : ℕ} (hN : 1 ≤ N) {μ : Measure (Euc n)}
    (hsupp : μ.support ⊆ Metric.ball 0 (N : ℝ)) : (spaceApprox N μ) univ = μ univ := by
  rw [spaceApprox_eq_map_spaceQuantizer hN (hsupp.trans Metric.ball_subset_closedBall),
    Measure.map_apply (measurable_spaceQuantizer N) MeasurableSet.univ, preimage_univ]

private theorem support_finset_sum_dirac_subset {ι X : Type*} [TopologicalSpace X] [T1Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (s : Finset ι) (w : ι → ℝ≥0∞) (p : ι → X)
    {A : Set X} (hA : ∀ i ∈ s, w i ≠ 0 → p i ∈ A) :
    (∑ i ∈ s, w i • Measure.dirac (p i)).support ⊆ A := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Measure.support_add]
    refine union_subset ?_ (ih fun i hi hw ↦ hA i (Finset.mem_insert_of_mem hi) hw)
    by_cases hw : w a = 0
    · simp [hw]
    · rw [Measure.support_smul_measure _ _ hw]; intro y hy
      have hy' : y = p a := by
        by_contra hne
        exact ((Measure.mem_support_iff_forall y).mp hy _
          (isClosed_singleton.isOpen_compl.mem_nhds hne)).ne'
          (by rw [Measure.dirac_apply' _ isClosed_singleton.isOpen_compl.measurableSet]; simp)
      exact hy' ▸ hA a (Finset.mem_insert_self a s) hw

theorem spaceApprox_support_subset_ball {n N : ℕ} (hN : 1 ≤ N) {μ : Measure (Euc n)} {R : ℝ}
    (hsupp : μ.support ⊆ Metric.ball 0 R) :
    (spaceApprox N μ).support ⊆ Metric.ball 0 (R + Real.sqrt n * spaceStep N) := by
  rw [spaceApprox_def]
  refine support_finset_sum_dirac_subset _ _ _ fun i _ hne ↦ ?_
  have ⟨x, hxcell, hxsupp⟩ : (spaceCell N i ∩ μ.support).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hne (measure_mono_null (Set.subset_compl_iff_disjoint_right.mpr
      (Set.disjoint_iff_inter_eq_empty.mpr hemp)) μ.measure_compl_support)
  have hxR : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hsupp hxsupp
  have hdist : ‖spaceGridPoint N i - x‖ ≤ Real.sqrt n * spaceStep N := by
    rw [norm_sub_rev]; exact norm_sub_spaceGridPoint_le hN hxcell
  rw [Metric.mem_ball, dist_zero_right]
  have htri : ‖spaceGridPoint N i‖ ≤ ‖spaceGridPoint N i - x‖ + ‖x‖ := by
    simpa [sub_add_cancel] using norm_add_le (spaceGridPoint N i - x) x
  linarith

theorem spaceApprox_eq_self_of_support_subset_grid {n N : ℕ} (hN : 1 ≤ N) {μ : Measure (Euc n)}
    (hsupp : μ.support ⊆ spaceGridPoint N '' (spaceGridIndices n N : Set (Fin n → ℤ))) :
    spaceApprox N μ = μ := by
  rw [spaceApprox_eq_map_spaceQuantizer_of_subset hN fun x hx ↦ by
    obtain ⟨i, hi, rfl⟩ := hsupp hx; exact mem_biUnion hi (spaceGridPoint_mem_spaceCell hN i)]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [ae_mem_support μ] with x hx
  obtain ⟨i, _, rfl⟩ := hsupp hx
  exact spaceQuantizer_eq_of_mem hN (spaceGridPoint_mem_spaceCell hN i)

theorem velApprox_eq_map_velQuantizer {n N : ℕ} (hN : 1 ≤ N) {Vμ : Measure (TangentEuc n)}
    (hfst : Vμ.fst.support ⊆ spaceGridPoint N '' (spaceGridIndices n N : Set (Fin n → ℤ)))
    (hvel : ∀ p ∈ Vμ.support, p.2 ∈ Metric.closedBall 0 (N : ℝ)) :
    velApprox N Vμ = Vμ.map (fun p ↦ (p.1, velQuantizer N p.2)) := by
  let q : TangentEuc n → TangentEuc n := fun p ↦ (p.1, velQuantizer N p.2)
  have hq : Measurable q := measurable_fst.prodMk ((measurable_velQuantizer N).comp measurable_snd)
  ext s hs
  rw [Measure.map_apply hq hs, velApprox_def, measure_finset_sum_apply]
  let Sx : Set (Euc n) := spaceGridPoint N '' (spaceGridIndices n N : Set (Fin n → ℤ))
  let Sv : Set (Euc n) := ⋃ j ∈ velGridIndices n N, velCell N j
  have hSx_m : MeasurableSet Sx := ((Finset.finite_toSet _).image (spaceGridPoint N)).measurableSet
  have hSv_m : MeasurableSet Sv :=
    Finset.measurableSet_biUnion _ fun j _ ↦ measurableSet_velCell N j
  have hsplit : Vμ (q ⁻¹' s) = Vμ (q ⁻¹' s ∩ (Sx ×ˢ Sv)) := by
    have hSx_z : Vμ {p : TangentEuc n | p.1 ∉ Sx} = 0 := by
      have h1 : Vμ.fst Sxᶜ = 0 :=
        measure_mono_null (Set.compl_subset_compl.mpr hfst) Vμ.fst.measure_compl_support
      rwa [Measure.fst, Measure.map_apply measurable_fst hSx_m.compl] at h1
    have hSv_z : Vμ {p : TangentEuc n | p.2 ∉ Sv} = 0 :=
      measure_mono_null (t := Vμ.supportᶜ) (fun p (hp : p.2 ∉ Sv) (hps : p ∈ Vμ.support) ↦
        hp (closedBall_subset_biUnion_velCell hN (hvel p hps))) Vμ.measure_compl_support
    have h := measure_inter_add_sdiff (q ⁻¹' s) (hSx_m.prod hSv_m) (μ := Vμ)
    have hsub : (Sx ×ˢ Sv)ᶜ ⊆ {p : TangentEuc n | p.1 ∉ Sx} ∪ {p : TangentEuc n | p.2 ∉ Sv} := by
      intro p hp; by_cases h1 : p.1 ∈ Sx
      · exact Or.inr fun h2 ↦ hp ⟨h1, h2⟩
      · exact Or.inl h1
    rw [measure_mono_null (Set.sdiff_subset_compl _ _)
      (measure_mono_null hsub (measure_union_null hSx_z hSv_z)), add_zero] at h
    exact h.symm
  rw [hsplit, show q ⁻¹' s ∩ (Sx ×ˢ Sv) = ⋃ i ∈ spaceGridIndices n N, ⋃ j ∈ velGridIndices n N,
      (q ⁻¹' s ∩ ({spaceGridPoint N i} ×ˢ velCell N j)) by ext ⟨x, v⟩; simp [Sx, Sv]; aesop,
    measure_biUnion_finset (fun i _ i' _ hne ↦ Set.disjoint_left.mpr fun p hp hp' ↦ by
      simp only [mem_iUnion, mem_inter_iff, mem_prod, mem_singleton_iff] at hp hp'
      rcases hp with ⟨_, _, _, hx, _⟩
      rcases hp' with ⟨_, _, _, hx', _⟩
      exact hne (spaceGridPoint_injective hN (hx.symm.trans hx')))
      (fun _ _ ↦ Finset.measurableSet_biUnion _ fun j _ ↦
        (hs.preimage hq).inter ((measurableSet_singleton _).prod (measurableSet_velCell N j)))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [measure_finset_sum_apply, measure_biUnion_finset
    (f := fun j ↦ q ⁻¹' s ∩ ({spaceGridPoint N i} ×ˢ velCell N j))
    (fun j _ j' _ hne ↦ Set.disjoint_left.mpr fun p h1 h2 ↦
      Set.disjoint_left.mp (disjoint_velCell hne) h1.2.2 h2.2.2)
    (fun _ _ ↦ (hs.preimage hq).inter
      ((measurableSet_singleton _).prod (measurableSet_velCell N _)))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  by_cases hmem : (spaceGridPoint N i, velGridPoint N j) ∈ s
  · rw [show q ⁻¹' s ∩ ({spaceGridPoint N i} ×ˢ velCell N j) =
        {spaceGridPoint N i} ×ˢ velCell N j by
      ext ⟨x, v⟩; refine ⟨fun h ↦ h.2, fun ⟨hx, hv⟩ ↦ ⟨?_, hx, hv⟩⟩
      rw [mem_singleton_iff] at hx; change x = spaceGridPoint N i at hx
      change (x, velQuantizer N v) ∈ s; rwa [hx, velQuantizer_eq_of_mem hN hv]]; simp [hmem]
  · rw [show q ⁻¹' s ∩ ({spaceGridPoint N i} ×ˢ velCell N j) = ∅ by
      ext ⟨x, v⟩; simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false]
      rintro ⟨hxs, hx, hv⟩; rw [mem_singleton_iff] at hx; change x = spaceGridPoint N i at hx
      exact hmem (by simpa [q, hx, velQuantizer_eq_of_mem hN hv] using hxs)]; simp [hmem]

theorem velApprox_fst_eq {n N : ℕ} (hN : 1 ≤ N) {Vμ : Measure (TangentEuc n)}
    (hfst : Vμ.fst.support ⊆ spaceGridPoint N '' (spaceGridIndices n N : Set (Fin n → ℤ)))
    (hvel : ∀ p ∈ Vμ.support, p.2 ∈ Metric.ball 0 (N : ℝ)) :
    (velApprox N Vμ).fst = Vμ.fst := by
  have hq : Measurable fun p : TangentEuc n ↦ (p.1, velQuantizer N p.2) :=
    measurable_fst.prodMk ((measurable_velQuantizer N).comp measurable_snd)
  rw [velApprox_eq_map_velQuantizer hN hfst fun p hp ↦ Metric.ball_subset_closedBall (hvel p hp),
    Measure.fst, Measure.fst, Measure.map_map measurable_fst hq]; rfl

theorem lasInterp_eq_map_velApprox {n N : ℕ} (V : Measure (Euc n) → Measure (TangentEuc n))
    (μ₀ : Measure (Euc n)) (ℓ : ℕ) (τ : ℝ) :
    lasInterp N V μ₀ ℓ τ = (velApprox N (V (lasStep N V μ₀ ℓ))).map (fun p ↦ p.1 + τ • p.2) := by
  have hf : Measurable fun p : TangentEuc n ↦ p.1 + τ • p.2 :=
    measurable_fst.add (measurable_snd.const_smul τ)
  rw [lasInterp_def, velApprox_def, measure_map_finset_sum _ _ hf]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [measure_map_finset_sum _ _ hf]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Measure.map_smul _ hf.aemeasurable, Measure.map_dirac' hf]

/-! ### 2. Lemma 2.5: Wasserstein Approximation Bounds and Counterexample -/

theorem wassersteinEDist_spaceApprox_le {n N : ℕ} (hN : 1 ≤ N) {μ : Measure (Euc n)}
    (hsupp : μ.support ⊆ Metric.ball 0 (N : ℝ)) :
    TauCeti.wassersteinEDist 1 (spaceApprox N μ) μ ≤
      ENNReal.ofReal (Real.sqrt n * spaceStep N) * μ univ := by
  have hd : Measurable fun z : Euc n × Euc n ↦ edist z.1 z.2 := continuous_edist.measurable
  rw [spaceApprox_eq_map_spaceQuantizer hN (hsupp.trans Metric.ball_subset_closedBall),
    TauCeti.wassersteinEDist_comm hd]
  refine (TauCeti.wassersteinEDist_map_le hd (measurable_spaceQuantizer N).aemeasurable 1).trans ?_
  rw [eLpNorm_one_eq_lintegral_eNorm]
  · refine (lintegral_mono_ae
      (g := fun _ ↦ ENNReal.ofReal (Real.sqrt n * spaceStep N)) ?_).trans
      (by rw [lintegral_const])
    filter_upwards [ae_mem_support μ] with x hx
    obtain ⟨i, _, hxi⟩ := mem_iUnion₂.mp (ball_subset_biUnion_spaceCell hN (hsupp hx))
    rw [spaceQuantizer_eq_of_mem hN hxi, eNorm_eq_self, edist_dist, dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal (norm_sub_spaceGridPoint_le hN hxi)
  · exact (hd.comp (measurable_id.prodMk (measurable_spaceQuantizer N))).aestronglyMeasurable

theorem gWassDist_spaceApprox_le {n N : ℕ} (hN : 1 ≤ N) {μ : Measure (Euc n)}
    (hμ : IsCompactFiniteMeasure μ) (hsupp : μ.support ⊆ Metric.ball 0 (N : ℝ)) :
    gWassDist (spaceApprox N μ) μ ≤ Real.sqrt n * spaceStep N * μ.real univ := by
  have := hμ.isFiniteMeasure
  have := (isCompactFiniteMeasure_spaceApprox (N := N) (μ := μ)).isFiniteMeasure
  have hnn : 0 ≤ Real.sqrt n * spaceStep N := by rw [spaceStep_def]; positivity
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hnn measureReal_nonneg), ofReal_gWassDist,
    ENNReal.ofReal_mul hnn, Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ univ)]
  exact (genWassersteinEDist_le_mul_wassersteinEDist 1 1 1
    (spaceApprox_univ_eq_of_support_subset hN hsupp)).trans
    (by simpa using wassersteinEDist_spaceApprox_le hN hsupp)

/-- Lemma 2.5 (`lem:As`), Part 1: spatial lattice approximation error in `W_1`. -/
theorem lemma_2_5_spaceApprox {n : ℕ} {μ : Measure (Euc n)} [IsProbabilityMeasure μ]
    (hcomp : IsCompact μ.support) :
    ∀ᶠ N : ℕ in atTop,
      TauCeti.wassersteinEDist 1 (spaceApprox N μ) μ ≤
        ENNReal.ofReal (Real.sqrt n * spaceStep N) := by
  obtain ⟨R, _, hR⟩ :=
    (isCompactFiniteMeasure_iff.mpr ⟨inferInstance, hcomp⟩).exists_support_subset_ball
  refine Filter.eventually_atTop.mpr ⟨Nat.ceil R + 1, fun N hN ↦ ?_⟩
  have hRN : R ≤ (N : ℝ) := (Nat.le_ceil R).trans (by exact_mod_cast Nat.le_of_succ_le hN)
  simpa using wassersteinEDist_spaceApprox_le (by omega) (hR.trans (Metric.ball_subset_ball hRN))

/-- Counterexample to literal Part 2 of Lemma 2.5 (`lem:As`): for `μ = δ_{√2}` on `ℝ^1` and
the zero PVF `V[μ] = μ ⊗ δ_0`, `𝒜_N^v(V[μ]) = 0` for every `N ≥ 1`. -/
theorem lemma_2_5_velApprox_counterexample :
    let x₀ : Euc 1 := WithLp.toLp 2 fun _ ↦ Real.sqrt 2
    let μ : Measure (Euc 1) := Measure.dirac x₀
    let V : Measure (Euc 1) → Measure (TangentEuc 1) := fun ν ↦ ν.map fun x ↦ (x, (0 : Euc 1))
    IsProbabilityMeasure μ ∧ IsCompact μ.support ∧ IsPVF V ∧
      (∀ N ≥ 1, velApprox N (V μ) = 0 ∧
        TauCeti.wassersteinEDist 1 (velApprox N (V μ)) (V μ) = ⊤ ∧
        gWassDist (velApprox N (V μ)) (V μ) = 1) ∧
      (∀ N ≥ 2, Real.sqrt 1 * velStep N < gWassDist (velApprox N (V μ)) (V μ)) := by
  intro x₀ μ V
  have hcont : Continuous fun x : Euc 1 ↦ (x, (0 : Euc 1)) := continuous_id.prodMk continuous_const
  have hVμ : V μ = Measure.dirac (x₀, (0 : Euc 1)) := Measure.map_dirac' hcont.measurable x₀
  have hzero : ∀ N ≥ 1, velApprox N (V μ) = 0 := fun N hN ↦ by
    rw [velApprox_def, hVμ]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : (x₀, (0 : Euc 1)) ∉ ({spaceGridPoint N i} ×ˢ velCell N j) := fun ⟨hx, _⟩ ↦
      irrational_sqrt_two.ne_rat ((i 0 : ℚ) / (N : ℚ) ^ 2) (by
        push_cast; simpa [x₀, spaceGridPoint_apply] using congrFun (congrArg WithLp.ofLp hx) 0)
    rw [Measure.dirac_apply' _ ((measurableSet_singleton _).prod (measurableSet_velCell N j)),
      Set.indicator_of_notMem hne, zero_smul]
  refine ⟨inferInstance, (isCompactFiniteMeasure_dirac x₀).isCompact_support,
    isPVF_iff.mpr fun ν hν ↦ ?_,
    fun N hN ↦ ⟨hzero N hN, ?_, by rw [hzero N hN, hVμ, gWassDist_zero_left]; simp⟩, fun N hN ↦ ?_⟩
  · have := hν.isFiniteMeasure
    refine ⟨isCompactFiniteMeasure_iff.mpr ⟨inferInstance, ?_⟩, ?_⟩
    · rw [Measure.support_map_eq_closure_image ν (ae_mem_support ν) hcont,
        (hν.isCompact_support.image hcont).isClosed.closure_eq]
      exact hν.isCompact_support.image hcont
    · simp only [V, Measure.fst]
      rw [Measure.map_map measurable_fst hcont.measurable]
      exact Measure.map_id
  · rw [hzero N hN, hVμ, TauCeti.wassersteinEDist_one_eq_transportCost continuous_edist.measurable,
      TauCeti.transportCost_def]
    refine iInf_eq_top.mpr fun π ↦ iInf_eq_top.mpr fun hπ ↦ ?_
    have h0 : (0 : Measure (TangentEuc 1)) univ = Measure.dirac (x₀, (0 : Euc 1)) univ := by
      rw [← hπ.fst_eq, ← hπ.snd_eq, Measure.fst, Measure.snd,
        Measure.map_apply measurable_fst MeasurableSet.univ,
        Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ, preimage_univ]
    simp at h0
  · rw [hzero N (by omega), hVμ, gWassDist_zero_left, velStep_def]
    simp only [Measure.real, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, ENNReal.toReal_one, Real.sqrt_one, one_mul]
    rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < N)

/-- Repaired Part 2 of Lemma 2.5 (`lem:As`): when `Vμ.fst` is supported on the spatial grid
`ℤ^n / N² ∩ [-N, N]^n` and velocities lie in `B(0, N)`, `𝒜_N^v` has `W_1` error at most
`√n Δ_N^v · Vμ(univ)`. -/
theorem lemma_2_5_velApprox_repaired {n N : ℕ} (hN : 1 ≤ N) {Vμ : Measure (TangentEuc n)}
    (hfst : Vμ.fst.support ⊆ spaceGridPoint N '' (spaceGridIndices n N : Set (Fin n → ℤ)))
    (hvel : ∀ p ∈ Vμ.support, p.2 ∈ Metric.ball 0 (N : ℝ)) :
    TauCeti.wassersteinEDist 1 (velApprox N Vμ) Vμ ≤
      ENNReal.ofReal (Real.sqrt n * velStep N) * Vμ univ := by
  have hd : Measurable fun z : TangentEuc n × TangentEuc n ↦ edist z.1 z.2 :=
    continuous_edist.measurable
  let q : TangentEuc n → TangentEuc n := fun p ↦ (p.1, velQuantizer N p.2)
  have hq : Measurable q := measurable_fst.prodMk ((measurable_velQuantizer N).comp measurable_snd)
  rw [velApprox_eq_map_velQuantizer hN hfst fun p hp ↦ Metric.ball_subset_closedBall (hvel p hp),
    TauCeti.wassersteinEDist_comm hd]
  refine (TauCeti.wassersteinEDist_map_le hd hq.aemeasurable 1).trans ?_
  rw [eLpNorm_one_eq_lintegral_eNorm]
  · refine (lintegral_mono_ae
      (g := fun _ ↦ ENNReal.ofReal (Real.sqrt n * velStep N)) ?_).trans
      (by rw [lintegral_const])
    filter_upwards [ae_mem_support Vμ] with p hp
    obtain ⟨j, _, hvj⟩ := mem_iUnion₂.mp (ball_subset_biUnion_velCell hN (hvel p hp))
    rw [show q p = (p.1, velGridPoint N j) by simp [q, velQuantizer_eq_of_mem hN hvj],
      eNorm_eq_self, Prod.edist_eq, edist_self, edist_dist, dist_eq_norm]
    exact max_le zero_le (ENNReal.ofReal_le_ofReal (norm_sub_velGridPoint_le hN hvj))
  · exact (hd.comp (measurable_id.prodMk hq)).aestronglyMeasurable

/-! ### 3. Lemma 2.7: Uniform Support Bound for LAS -/

/-- Lemma 2.7 (`lem:bound-supp`): uniform exponential support growth bound for LAS under
`(H:bound)`. -/
theorem lemma_2_7_las_support_bound {n N : ℕ}
    {V : Measure (Euc n) → Measure (TangentEuc n)} (hV : IsPVF V) {C : ℝ} (hCpos : 0 < C)
    (hC : ∀ μ, IsCompactFiniteMeasure μ → ∀ R ≥ (0 : ℝ),
      μ.support ⊆ Metric.closedBall 0 R → ∀ p ∈ (V μ).support, ‖p.2‖ ≤ C * (1 + R))
    {μ₀ : Measure (Euc n)} (hμ₀ : IsCompactFiniteMeasure μ₀) {R T : ℝ} (hR : 0 < R)
    (hsupp : μ₀.support ⊆ Metric.ball 0 R) (hN : 1 ≤ N) {ℓ : ℕ}
    (hℓ : (ℓ : ℝ) * timeStep N ≤ T) :
    (lasStep N V μ₀ ℓ).support ⊆
      Metric.ball 0 (Real.exp ((C + Real.sqrt n / (N : ℝ)) * T) *
        (R + Real.sqrt n / ((N : ℝ) ^ 2) + 1) - 1) := by
  let CN : ℝ := C + Real.sqrt n / (N : ℝ); let RN : ℝ := R + Real.sqrt n / ((N : ℝ) ^ 2)
  let ρ : ℕ → ℝ := fun k ↦ (1 + CN * timeStep N) ^ k * (RN + 1) - 1
  have hCN : 0 ≤ CN := by positivity
  have hRN : 0 < RN := by positivity
  have hstep : 0 ≤ timeStep N := by rw [timeStep_def]; positivity
  have hρ_pos : ∀ k, 0 < ρ k := fun k ↦ by
    have : (1 : ℝ) ≤ (1 + CN * timeStep N) ^ k := one_le_pow₀ (by nlinarith)
    dsimp [ρ]; nlinarith
  have hind : ∀ k : ℕ, IsCompactFiniteMeasure (lasStep N V μ₀ k) ∧
      (lasStep N V μ₀ k).support ⊆ Metric.ball 0 (ρ k) := fun k ↦ by
    induction k with
    | zero =>
      have := hμ₀.isFiniteMeasure; rw [lasStep_zero]
      exact ⟨isCompactFiniteMeasure_spaceApprox, by
        simpa [ρ, RN, spaceStep_def, div_eq_mul_inv] using spaceApprox_support_subset_ball hN hsupp⟩
    | succ k ih =>
      obtain ⟨hμk, hsuppk⟩ := ih; have hVk := (isPVF_iff.mp hV) (lasStep N V μ₀ k) hμk
      have := hVk.1.isFiniteMeasure; rw [lasStep_succ]
      refine ⟨isCompactFiniteMeasure_finset_sum _ fun _ _ ↦
        isCompactFiniteMeasure_finset_sum _ fun _ _ ↦
          isCompactFiniteMeasure_smul (isCompactFiniteMeasure_dirac _) (measure_ne_top _ _), ?_⟩
      rw [← Finset.sum_product']
      refine support_finset_sum_dirac_subset _ _ _ fun ij _ hne ↦ ?_
      have ⟨⟨x, v⟩, ⟨hx, hv⟩, hp⟩ : (({spaceGridPoint N ij.1} ×ˢ velCell N ij.2) ∩
          (V (lasStep N V μ₀ k)).support).Nonempty := by
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
        exact hne (measure_mono_null (Set.subset_compl_iff_disjoint_right.mpr
          (Set.disjoint_iff_inter_eq_empty.mpr hemp)) (V (lasStep N V μ₀ k)).measure_compl_support)
      rw [mem_singleton_iff] at hx
      have hx_norm : ‖x‖ < ρ k := by
        simpa [Metric.mem_ball, dist_zero_right] using hsuppk (hVk.2 ▸
          Measure.mem_support_map_of_continuousAt measurable_fst.aemeasurable
            continuous_fst.continuousAt hp)
      have hv_b : ‖v‖ ≤ C * (1 + ρ k) :=
        hC _ hμk (ρ k) (hρ_pos k).le (hsuppk.trans Metric.ball_subset_closedBall) (x, v) hp
      have hvj_d : ‖velGridPoint N ij.2 - v‖ ≤ Real.sqrt n / (N : ℝ) := by
        rw [norm_sub_rev]; simpa [velStep_def, div_eq_mul_inv] using norm_sub_velGridPoint_le hN hv
      have hvj_n : ‖velGridPoint N ij.2‖ ≤ CN * (1 + ρ k) := by
        have h1 : ‖velGridPoint N ij.2‖ ≤ ‖v‖ + ‖velGridPoint N ij.2 - v‖ := by
          simpa using norm_add_le v (velGridPoint N ij.2 - v)
        have h2 : Real.sqrt n / (N : ℝ) ≤ (Real.sqrt n / (N : ℝ)) * (1 + ρ k) := by
          nlinarith [hρ_pos k, div_nonneg (Real.sqrt_nonneg n) (Nat.cast_nonneg N)]
        dsimp [CN]; linarith
      rw [Metric.mem_ball, dist_zero_right, ← hx]
      calc ‖x + timeStep N • velGridPoint N ij.2‖
          ≤ ‖x‖ + timeStep N * ‖velGridPoint N ij.2‖ := by
            simpa [norm_smul, Real.norm_of_nonneg hstep] using
              norm_add_le x (timeStep N • velGridPoint N ij.2)
        _ < ρ k + timeStep N * (CN * (1 + ρ k)) := by nlinarith [hvj_n, hstep]
        _ = ρ (k + 1) := by dsimp [ρ]; ring
  refine (hind ℓ).2.trans (Metric.ball_subset_ball ?_)
  have hexp : (1 + CN * timeStep N) ^ ℓ ≤ Real.exp (CN * T) :=
    calc (1 + CN * timeStep N) ^ ℓ
        ≤ (Real.exp (CN * timeStep N)) ^ ℓ :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (CN * timeStep N)]) ℓ
      _ = Real.exp (CN * ((ℓ : ℝ) * timeStep N)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (CN * T) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hℓ hCN)
  dsimp [ρ]; nlinarith


end

end

end Papers.arxiv_2203_14515
