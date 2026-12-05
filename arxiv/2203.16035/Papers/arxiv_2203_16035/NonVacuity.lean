module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lina Zhao, Eric Chung, "Constraint energy
   minimizing generalized multiscale finite element method for convection diffusion equation",
   arXiv:2203.16035, https://arxiv.org/abs/2203.16035. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16035.Theorem41
public import Papers.arxiv_2203_16035.WitnessDomain

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Non-Vacuity Witness for the CEM-GMsFEM Convection-Diffusion System

This module assembles the concrete two-dimensional system `(P, G, S)` on `Ω = (0, 1)²` using the
domain, coarse grid, eigenfunction, and Poincaré infrastructure from `WitnessDomain`, jointly
inhabiting `ConvectionDiffusionPDE`, `CoarseMeshHierarchy`, `LocalSpectralSystem`,
`existsUnique_isLocalMultiscaleBasis`, `existsUnique_isGlobalMultiscaleBasis`, and
`exists_oversampling_optimal_convergence`.

## Main declarations

* `Papers.arxiv_2203_16035.nonvacuous_convectionDiffusion_system`: joint witness inhabiting
  `ConvectionDiffusionPDE`, `CoarseMeshHierarchy`, `LocalSpectralSystem`, local/global multiscale
  basis existence-uniqueness, and the optimal oversampling convergence bound of Theorem 4.1.

## Source correspondence

* `paper2.tex`:
  * Section 1, Section 2, Section 3,
    and Section 4 (Theorem 4.1): `nonvacuous_convectionDiffusion_system`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2203_16035

open MeasureTheory Set TopologicalSpace
open scoped Distributions Gradient InnerProductSpace

section WitnessAssembly

private def examplePDE : ConvectionDiffusionPDE where
  Omega := unitSquare
  kappa := fun _ ↦ 1
  beta := fun _ ↦ unitE0
  kappa0 := 1
  kappa1 := 1
  beta0 := 1
  beta1 := 1
  poincareConst := 1
  hkappa_meas := aestronglyMeasurable_const
  hkappa0 := le_rfl
  hkappa_bounds := fun _ _ ↦ ⟨le_rfl, le_rfl⟩
  hbeta_meas := aestronglyMeasurable_const
  hbeta0 := le_rfl
  hbeta_bounds := fun _ _ ↦ ⟨norm_unitE0.ge, norm_unitE0.le⟩
  hbeta_div_free := unitE0_div_free
  hpoincare_pos := zero_lt_one
  hpoincare := unitSquare_poincare

private def exampleOversample (i : Fin 4) : ℕ → Opens Domain2D
  | 0 => coarseCell i
  | _ + 1 => unitSquare

private def exampleOversampleCells (i : Fin 4) : ℕ → Finset (Fin 4)
  | 0 => {i}
  | _ + 1 => Finset.univ

private def exampleCoarseMesh : CoarseMeshHierarchy examplePDE where
  numCoarse := 4
  meshSize := 1 / 2
  hmeshSize := by norm_num
  cell := coarseCell
  hcell_le := coarseCell_le_unitSquare
  hcell_disjoint := coarseCell_disjoint
  hcell_cover := coarseCell_cover
  oversample := exampleOversample
  oversampleCells := exampleOversampleCells
  hoversample_zero := fun _ ↦ ⟨rfl, rfl⟩
  hoversample_mono := fun i {m M} hmm ↦ by
    cases m with
    | zero =>
      cases M with
      | zero => exact ⟨le_rfl, Finset.Subset.refl _⟩
      | succ M' => exact ⟨coarseCell_le_unitSquare i, Finset.subset_univ _⟩
    | succ m' =>
      cases M with
      | zero => exact absurd hmm (Nat.not_succ_le_zero m')
      | succ M' => exact ⟨le_rfl, Finset.Subset.refl _⟩
  hoversample_le := fun i k ↦ by
    cases k with
    | zero => exact coarseCell_le_unitSquare i
    | succ k' => exact le_rfl
  hoversample_union := fun i k ↦ by
    cases k with
    | zero =>
      refine ⟨?_, fun m hm ↦ ?_⟩
      · simp [exampleOversample, exampleOversampleCells]
      · simp only [exampleOversampleCells, Finset.mem_singleton] at hm
        rw [hm]
        exact le_rfl
    | succ k' =>
      refine ⟨?_, fun m _ ↦ coarseCell_le_unitSquare m⟩
      simpa [exampleOversample, exampleOversampleCells] using coarseCell_cover
  overlapConst := 4
  hoverlap_pos := by norm_num
  hoverlap_card := fun k m ↦ by
    have hcard : ((Finset.univ.filter fun i : Fin 4 ↦
        m ∈ exampleOversampleCells i (k + 1)).card : ℝ) ≤ 4 :=
      mod_cast (Finset.card_filter_le Finset.univ _).trans (by simp)
    have hsq : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    linarith
  cutoffGradConst := 1
  hcutoffGrad_pos := zero_lt_one
  cutoff := fun _ _ _ _ _ ↦ 1
  hcutoff_smooth := fun _ _ _ _ ↦ contDiff_const
  hcutoff_bounds := fun _ _ _ _ _ ↦ ⟨zero_le_one, le_rfl⟩
  hcutoff_one := fun _ _ _ _ _ _ ↦ rfl
  hcutoff_zero := fun i M m h x hxO hxM ↦ by
    obtain ⟨M', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt h)
    exact absurd hxO hxM
  hcutoff_grad := fun _ _ _ _ x _ ↦ by
    have hg : _root_.gradient (fun _ : Domain2D ↦ (1 : ℝ)) x = 0 := by simp [_root_.gradient]
    rw [hg, norm_zero]
    norm_num

private def cellCenter (i : Fin 4) : Domain2D :=
  pairEquiv2D (cellLeftX i + 1 / 4, cellLeftY i + 1 / 4)

private theorem cellCenter_coord0 (i : Fin 4) : cellCenter i 0 = cellLeftX i + 1 / 4 :=
  pairEquiv2D_apply_zero _

private theorem cellCenter_coord1 (i : Fin 4) : cellCenter i 1 = cellLeftY i + 1 / 4 :=
  pairEquiv2D_apply_one _

private theorem closedBall_cellCenter_subset (i : Fin 4) :
    Metric.closedBall (cellCenter i) (1 / 8) ⊆ (coarseCell i : Set Domain2D) := by
  intro x hx
  have h0 : |x 0 - cellCenter i 0| ≤ 1 / 8 :=
    (PiLp.dist_apply_le x (cellCenter i) 0).trans (Metric.mem_closedBall.mp hx)
  have h1 : |x 1 - cellCenter i 1| ≤ 1 / 8 :=
    (PiLp.dist_apply_le x (cellCenter i) 1).trans (Metric.mem_closedBall.mp hx)
  rw [abs_le] at h0 h1
  rw [cellCenter_coord0] at h0
  rw [cellCenter_coord1] at h1
  have hrx : cellRightX i = cellLeftX i + 1 / 2 := by linarith [cellWidthX i]
  have hry : cellRightY i = cellLeftY i + 1 / 2 := by linarith [cellWidthY i]
  rw [coarseCell_mem_iff, mem_cellXInterval_iff, mem_cellYInterval_iff]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem exampleBubble_exists (i : Fin 4) :
    ∃ B : Domain2D → ℝ, ∃ M : ℝ,
      ContDiff ℝ (↑(⊤ : ℕ∞)) B ∧
      range B ⊆ Icc 0 1 ∧
      Metric.closedBall (cellCenter i) (1 / 8) ⊆ interior (B ⁻¹' {1}) ∧
      HasCompactSupport B ∧
      tsupport B ⊆ (coarseCell i : Set Domain2D) ∧
      0 ≤ M ∧ (∀ x, |B x| ≤ M) ∧ ∀ x, ‖_root_.gradient B x‖ ≤ M :=
  (isCompact_closedBall (cellCenter i) (1 / 8)).exists_contDiff_cutoff_with_bounds
    (coarseCell i).isOpen (closedBall_cellCenter_subset i)

/-- Smooth element bubble function supported in `coarseCell i`. -/
def exampleBubble (i : Fin 4) : Domain2D → ℝ :=
  (exampleBubble_exists i).choose

/-- Uniform gradient and value bound constant for `exampleBubble i`. -/
def exampleBubbleBound (i : Fin 4) : ℝ :=
  (exampleBubble_exists i).choose_spec.choose

/-- Smoothness, range, support, and gradient bounds satisfied by `exampleBubble i`. -/
theorem exampleBubble_spec (i : Fin 4) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (exampleBubble i) ∧
    range (exampleBubble i) ⊆ Icc 0 1 ∧
    IsCompact (tsupport (exampleBubble i)) ∧
    tsupport (exampleBubble i) ⊆ (coarseCell i : Set Domain2D) ∧
    0 ≤ exampleBubbleBound i ∧
    ∀ x, ‖_root_.gradient (exampleBubble i) x‖ ≤ exampleBubbleBound i :=
  have h := (exampleBubble_exists i).choose_spec.choose_spec
  ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-- Nonnegativity of `exampleBubbleBound i`. -/
theorem exampleBubbleBound_nonneg (i : Fin 4) : 0 ≤ exampleBubbleBound i :=
  (exampleBubble_exists i).choose_spec.choose_spec.2.2.2.2.2.1

/-- Domination of each `exampleBubbleBound i` by the sum over all four coarse cells. -/
theorem exampleBubbleBound_le_sum (i : Fin 4) :
    exampleBubbleBound i ≤
      exampleBubbleBound 0 + exampleBubbleBound 1 +
        exampleBubbleBound 2 + exampleBubbleBound 3 := by
  match i with
  | ⟨0, _⟩ =>
    change exampleBubbleBound 0 ≤ _
    linarith [exampleBubbleBound_nonneg 1, exampleBubbleBound_nonneg 2,
      exampleBubbleBound_nonneg 3]
  | ⟨1, _⟩ =>
    change exampleBubbleBound 1 ≤ _
    linarith [exampleBubbleBound_nonneg 0, exampleBubbleBound_nonneg 2,
      exampleBubbleBound_nonneg 3]
  | ⟨2, _⟩ =>
    change exampleBubbleBound 2 ≤ _
    linarith [exampleBubbleBound_nonneg 0, exampleBubbleBound_nonneg 1,
      exampleBubbleBound_nonneg 3]
  | ⟨3, _⟩ =>
    change exampleBubbleBound 3 ≤ _
    linarith [exampleBubbleBound_nonneg 0, exampleBubbleBound_nonneg 1,
      exampleBubbleBound_nonneg 2]

private def subBox (i : Fin 4) : Set Domain2D :=
  {x : Domain2D |
    x 0 ∈ Icc (cellCenter i 0 - 1 / 16) (cellCenter i 0 + 1 / 16) ∧
    x 1 ∈ Icc (cellCenter i 1 - 1 / 16) (cellCenter i 1 + 1 / 16)}

private theorem subBox_subset_closedBall (i : Fin 4) :
    subBox i ⊆ Metric.closedBall (cellCenter i) (1 / 8) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hsq : ‖x - cellCenter i‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h0 : |x 0 - cellCenter i 0| ≤ 1 / 16 :=
      abs_le.mpr ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
    have h1 : |x 1 - cellCenter i 1| ≤ 1 / 16 :=
      abs_le.mpr ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
    have hs0 : (x - cellCenter i) 0 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
      have h0' : |(x - cellCenter i) 0| ≤ 1 / 16 := h0
      nlinarith [abs_nonneg ((x - cellCenter i) 0), sq_abs ((x - cellCenter i) 0)]
    have hs1 : (x - cellCenter i) 1 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
      have h1' : |(x - cellCenter i) 1| ≤ 1 / 16 := h1
      nlinarith [abs_nonneg ((x - cellCenter i) 1), sq_abs ((x - cellCenter i) 1)]
    simp only [Real.norm_eq_abs, sq_abs]
    linarith
  nlinarith [norm_nonneg (x - cellCenter i)]

private theorem sin_pi_ge_half {t : ℝ} (ht1 : 1 / 6 ≤ t) (ht2 : t ≤ 5 / 6) :
    1 / 2 ≤ Real.sin (Real.pi * t) := by
  rcases le_or_gt t (1 / 2) with hle | hgt
  · have hp : -(Real.pi / 2) ≤ Real.pi / 6 := by linarith [Real.pi_pos]
    have hsin : Real.sin (Real.pi / 6) ≤ Real.sin (Real.pi * t) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two hp
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    simpa only [Real.sin_pi_div_six] using hsin
  · have hp : -(Real.pi / 2) ≤ Real.pi / 6 := by linarith [Real.pi_pos]
    have hsin : Real.sin (Real.pi / 6) ≤ Real.sin (Real.pi * (1 - t)) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two hp
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    rw [Real.sin_pi_div_six] at hsin
    have heq : Real.sin (Real.pi * t) = Real.sin (Real.pi * (1 - t)) := by
      rw [show Real.pi * t = Real.pi - Real.pi * (1 - t) by ring, Real.sin_pi_sub]
    exact heq ▸ hsin

private theorem examplePhiFun_sq_ge_on_subBox (i : Fin 4) {x : Domain2D} (hx : x ∈ subBox i) :
    (1 / 16 : ℝ) ≤ examplePhiFun x ^ 2 := by
  have hx0_bounds : 1 / 6 ≤ x 0 ∧ x 0 ≤ 5 / 6 := by
    have hc : cellCenter i 0 = 1 / 4 ∨ cellCenter i 0 = 3 / 4 := by
      rcases cellLeftX_eq_zero_or_half i with h | h <;>
        [left; right] <;> rw [cellCenter_coord0, h] <;> norm_num
    rcases hc with hc | hc <;> constructor <;> linarith [hx.1.1, hx.1.2]
  have hx1_bounds : 1 / 6 ≤ x 1 ∧ x 1 ≤ 5 / 6 := by
    have hc : cellCenter i 1 = 1 / 4 ∨ cellCenter i 1 = 3 / 4 := by
      rcases cellLeftY_eq_zero_or_half i with h | h <;>
        [left; right] <;> rw [cellCenter_coord1, h] <;> norm_num
    rcases hc with hc | hc <;> constructor <;> linarith [hx.2.1, hx.2.2]
  have hs0 := sin_pi_ge_half hx0_bounds.1 hx0_bounds.2
  have hs1 := sin_pi_ge_half hx1_bounds.1 hx1_bounds.2
  have hprod : 1 / 4 ≤ examplePhiFun x := by
    rw [examplePhiFun_apply]
    nlinarith
  nlinarith

private theorem subBox_measure_real (i : Fin 4) :
    volume.real (subBox i) = 1 / 64 := by
  have hpre : pairEquiv2D ⁻¹' subBox i =
      Icc (cellCenter i 0 - 1 / 16) (cellCenter i 0 + 1 / 16) ×ˢ
      Icc (cellCenter i 1 - 1 / 16) (cellCenter i 1 + 1 / 16) := by
    ext p
    simp only [mem_preimage, subBox, mem_prod, mem_Icc, Set.mem_ofPred_eq,
      pairEquiv2D_apply_zero, pairEquiv2D_apply_one]
  have hmeas : NullMeasurableSet (subBox i) volume :=
    ((isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1))).measurableSet.nullMeasurableSet
  have hm : volume (subBox i) =
      (volume.prod volume)
        (Icc (cellCenter i 0 - 1 / 16) (cellCenter i 0 + 1 / 16) ×ˢ
         Icc (cellCenter i 1 - 1 / 16) (cellCenter i 1 + 1 / 16)) := by
    rw [← hpre, measurePreserving_pairEquiv2D.measure_preimage hmeas]
  rw [Measure.real_def, hm, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by norm_num)]
  norm_num

private theorem coarseCell_measure_real (i : Fin 4) :
    volume.real (coarseCell i : Set Domain2D) = 1 / 4 := by
  have hpre : pairEquiv2D ⁻¹' (coarseCell i : Set Domain2D) =
      cellXInterval i ×ˢ cellYInterval i := by
    ext p
    exact pairEquiv2D_mem_coarseCell i p
  have hmeas : NullMeasurableSet (coarseCell i : Set Domain2D) volume :=
    (coarseCell i).isOpen.measurableSet.nullMeasurableSet
  have hm : volume (coarseCell i : Set Domain2D) =
      (volume.prod volume) (cellXInterval i ×ˢ cellYInterval i) := by
    rw [← hpre, measurePreserving_pairEquiv2D.measure_preimage hmeas]
  rw [Measure.real_def, hm, Measure.prod_prod, cellXInterval_eq, cellYInterval_eq,
    Real.volume_Ioo, Real.volume_Ioo, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith [cellLeftX_lt_right i]),
    ENNReal.toReal_ofReal (by linarith [cellLeftY_lt_right i]),
    cellWidthX i, cellWidthY i]
  norm_num

private theorem subBox_measure_ne_top (i : Fin 4) : volume (subBox i) ≠ ⊤ :=
  ((measure_mono (subBox_subset_closedBall i)).trans_lt
    (isCompact_closedBall (cellCenter i) (1 / 8)).measure_lt_top).ne

/-- Positive `L²(K_i)` lower bound on `examplePhiFun`. -/
theorem integral_examplePhiFun_sq_ge_on_cell (i : Fin 4) :
    (1 / 1024 : ℝ) ≤ ∫ x in (coarseCell i : Set Domain2D), examplePhiFun x ^ 2 := by
  have hsub : subBox i ⊆ (coarseCell i : Set Domain2D) :=
    (subBox_subset_closedBall i).trans (closedBall_cellCenter_subset i)
  have hint_cell : IntegrableOn (fun x ↦ examplePhiFun x ^ 2)
      (coarseCell i : Set Domain2D) volume :=
    integrableOn_coarseCell_continuous i (contDiff_examplePhiFun.continuous.pow 2)
  have hint_sub : IntegrableOn (fun _ : Domain2D ↦ (1 / 16 : ℝ)) (subBox i) volume :=
    integrableOn_const (subBox_measure_ne_top i)
  have ha : (∫ _ in subBox i, (1 / 16 : ℝ)) ≤ ∫ x in subBox i, examplePhiFun x ^ 2 := by
    refine setIntegral_mono_on hint_sub (hint_cell.mono_set hsub) ?_ fun x hx ↦
      examplePhiFun_sq_ge_on_subBox i hx
    exact ((isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1))).measurableSet
  have hb : (∫ x in subBox i, examplePhiFun x ^ 2) ≤
      ∫ x in (coarseCell i : Set Domain2D), examplePhiFun x ^ 2 :=
    setIntegral_mono_set hint_cell (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Filter.Eventually.of_forall hsub)
  have hc : (∫ _ in subBox i, (1 / 16 : ℝ)) = 1 / 1024 := by
    rw [setIntegral_const, smul_eq_mul, subBox_measure_real]
    norm_num
  exact hc ▸ ha.trans hb

/-- Positive lower bound on `∫_{K_i} B_i φ²`. -/
theorem integral_exampleBubble_examplePhiFun_sq_ge (i : Fin 4) :
    (1 / 1024 : ℝ) ≤
      ∫ x in (coarseCell i : Set Domain2D), exampleBubble i x * examplePhiFun x ^ 2 := by
  let B := exampleBubble i
  have hspec := (exampleBubble_exists i).choose_spec.choose_spec
  have hB_cont : Continuous B := hspec.1.continuous
  have hB_nonneg : ∀ x, 0 ≤ B x := fun x ↦ (hspec.2.1 (mem_range_self x)).1
  have hB_one : ∀ x ∈ subBox i, B x = 1 := fun x hx ↦
    interior_subset (hspec.2.2.1 (subBox_subset_closedBall i hx))
  have hsub : subBox i ⊆ (coarseCell i : Set Domain2D) :=
    (subBox_subset_closedBall i).trans (closedBall_cellCenter_subset i)
  have hint_cell : IntegrableOn (fun x ↦ B x * examplePhiFun x ^ 2)
      (coarseCell i : Set Domain2D) volume :=
    integrableOn_coarseCell_continuous i (hB_cont.mul (contDiff_examplePhiFun.continuous.pow 2))
  have hint_sub : IntegrableOn (fun _ : Domain2D ↦ (1 / 16 : ℝ)) (subBox i) volume :=
    integrableOn_const (subBox_measure_ne_top i)
  have h1 : (∫ _ in subBox i, (1 / 16 : ℝ)) ≤
      ∫ x in subBox i, B x * examplePhiFun x ^ 2 := by
    refine setIntegral_mono_on hint_sub (hint_cell.mono_set hsub) ?_ fun x hx ↦ ?_
    · exact ((isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
        (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1))).measurableSet
    · rw [hB_one x hx, one_mul]
      exact examplePhiFun_sq_ge_on_subBox i hx
  have h2 : (∫ x in subBox i, B x * examplePhiFun x ^ 2) ≤
      ∫ x in (coarseCell i : Set Domain2D), B x * examplePhiFun x ^ 2 :=
    setIntegral_mono_set hint_cell
      (Filter.Eventually.of_forall fun x ↦ mul_nonneg (hB_nonneg x) (sq_nonneg _))
      (Filter.Eventually.of_forall hsub)
  have h3 : (∫ _ in subBox i, (1 / 16 : ℝ)) = 1 / 1024 := by
    rw [setIntegral_const, smul_eq_mul, subBox_measure_real]
    norm_num
  exact h3 ▸ h1.trans h2

/-- Upper `L²(K_i)` bound `∫_{K_i} φ² ≤ 1 / 4`. -/
theorem integral_examplePhiFun_sq_le (i : Fin 4) :
    (∫ x in (coarseCell i : Set Domain2D), examplePhiFun x ^ 2) ≤ 1 / 4 := by
  have hint : IntegrableOn (fun x ↦ examplePhiFun x ^ 2)
      (coarseCell i : Set Domain2D) volume :=
    integrableOn_coarseCell_continuous i (contDiff_examplePhiFun.continuous.pow 2)
  have hconst : IntegrableOn (fun _ : Domain2D ↦ (1 : ℝ))
      (coarseCell i : Set Domain2D) volume := by
    refine integrableOn_const ?_
    exact ((measure_mono ((Set.Subset.trans (coarseCell_le_unitSquare i)
      unitSquare_subset_unitSquareClosure).trans
      unitSquareClosure_subset_closedBall)).trans_lt
      (isCompact_closedBall (0 : Domain2D) 2).measure_lt_top).ne
  have hmono : (∫ x in (coarseCell i : Set Domain2D), examplePhiFun x ^ 2) ≤
      ∫ _ in (coarseCell i : Set Domain2D), (1 : ℝ) := by
    refine setIntegral_mono_on hint hconst (coarseCell i).isOpen.measurableSet fun x _ ↦ ?_
    have h0 : |Real.sin (Real.pi * x 0)| ≤ 1 := Real.abs_sin_le_one _
    have h1 : |Real.sin (Real.pi * x 1)| ≤ 1 := Real.abs_sin_le_one _
    have hp : |examplePhiFun x| ≤ 1 := by
      rw [examplePhiFun_apply, abs_mul]
      nlinarith [abs_nonneg (Real.sin (Real.pi * x 0)), abs_nonneg (Real.sin (Real.pi * x 1))]
    nlinarith [sq_abs (examplePhiFun x), abs_nonneg (examplePhiFun x)]
  have hval : (∫ _ in (coarseCell i : Set Domain2D), (1 : ℝ)) = 1 / 4 := by
    rw [setIntegral_const, smul_eq_mul, coarseCell_measure_real, mul_one]
  exact hmono.trans_eq hval

private theorem cell_eigen_eq (i : Fin 4) (w : H10 unitSquare) :
    (∫ x in (coarseCell i : Set Domain2D), 1 *
      (TauCeti.W1p.gradient (TauCeti.W1p.restrictL (coarseCell_le_unitSquare i)
        (examplePhi : TauCeti.W1p volume unitSquare 2)) x ⬝ᵥ
        TauCeti.W1p.gradient (TauCeti.W1p.restrictL (coarseCell_le_unitSquare i)
          (w : TauCeti.W1p volume unitSquare 2)) x)) =
    (Real.pi ^ 2 / 2) *
      (∫ x in (coarseCell i : Set Domain2D),
        (1 / 2 : ℝ) ^ (-2 : ℝ) * 1 * ‖unitE0‖ ^ 2 *
          TauCeti.W1p.value (TauCeti.W1p.restrictL (coarseCell_le_unitSquare i)
            (examplePhi : TauCeti.W1p volume unitSquare 2)) x *
          TauCeti.W1p.value (TauCeti.W1p.restrictL (coarseCell_le_unitSquare i)
            (w : TauCeti.W1p volume unitSquare 2)) x) := by
  have h := h10_eigen_eq i w
  simp only [one_mul, norm_unitE0, one_pow, mul_one,
    show (1 / 2 : ℝ) ^ (-2 : ℝ) = 4 by norm_num] at h ⊢
  exact h

private theorem cell_eigenfun_norm_pos (i : Fin 4) :
    0 < ∫ x in (coarseCell i : Set Domain2D),
      (1 / 2 : ℝ) ^ (-2 : ℝ) * 1 * ‖unitE0‖ ^ 2 *
        TauCeti.W1p.value (TauCeti.W1p.restrictL (coarseCell_le_unitSquare i)
          (examplePhi : TauCeti.W1p volume unitSquare 2)) x ^ 2 := by
  have hφ_val := value_examplePhi_restrict_ae i
  have h_eq : (∫ x in (coarseCell i : Set Domain2D),
      (1 / 2 : ℝ) ^ (-2 : ℝ) * 1 * ‖unitE0‖ ^ 2 *
        TauCeti.W1p.value (TauCeti.W1p.restrictL (coarseCell_le_unitSquare i)
          (examplePhi : TauCeti.W1p volume unitSquare 2)) x ^ 2) =
      4 * ∫ x in (coarseCell i : Set Domain2D), examplePhiFun x ^ 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hφ_val] with x hx
    rw [hx, norm_unitE0]
    norm_num
  rw [h_eq]
  linarith [integral_examplePhiFun_sq_ge_on_cell i]

private theorem cell_spectral_bound (i : Fin 4) (u : H10 unitSquare) :
    1 * (∫ x in (coarseCell i : Set Domain2D),
      (1 / 2 : ℝ) ^ (-2 : ℝ) * 1 * ‖unitE0‖ ^ 2 *
        TauCeti.W1p.value (TauCeti.W1p.restrictL (coarseCell_le_unitSquare i)
          (u : TauCeti.W1p volume unitSquare 2)) x ^ 2) ≤
    ∫ x in (coarseCell i : Set Domain2D), 1 *
      ‖TauCeti.W1p.gradient (TauCeti.W1p.restrictL (coarseCell_le_unitSquare i)
        (u : TauCeti.W1p volume unitSquare 2)) x‖ ^ 2 := by
  have h := h10_cell_poincare i u
  rw [← integral_const_mul] at h
  simpa only [show (1 / 2 : ℝ) ^ (-2 : ℝ) = 4 by norm_num, mul_one, norm_unitE0, one_pow,
    one_mul] using h

private theorem cell_bubble_coercive (i : Fin 4) (c : Fin 1 → ℝ) :
    (∫ x in (coarseCell i : Set Domain2D), ‖unitE0‖ ^ 2 *
      (∑ j : Fin 1, c j *
        TauCeti.W1p.value (TauCeti.W1p.restrictL (coarseCell_le_unitSquare i)
          (examplePhi : TauCeti.W1p volume unitSquare 2)) x) ^ 2) ≤
    256 * ∫ x in (coarseCell i : Set Domain2D), ‖unitE0‖ ^ 2 * exampleBubble i x *
      (∑ j : Fin 1, c j *
        TauCeti.W1p.value (TauCeti.W1p.restrictL (coarseCell_le_unitSquare i)
          (examplePhi : TauCeti.W1p volume unitSquare 2)) x) ^ 2 := by
  have hφ_val := value_examplePhi_restrict_ae i
  have h_lhs :
      (∫ x in (coarseCell i : Set Domain2D), ‖unitE0‖ ^ 2 *
        (∑ j : Fin 1, c j *
          TauCeti.W1p.value (TauCeti.W1p.restrictL (coarseCell_le_unitSquare i)
            (examplePhi : TauCeti.W1p volume unitSquare 2)) x) ^ 2) =
      c 0 ^ 2 * ∫ x in (coarseCell i : Set Domain2D), examplePhiFun x ^ 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hφ_val] with x hx
    rw [hx, norm_unitE0]
    simp only [one_pow, one_mul, Fin.sum_univ_one, Fin.isValue]
    ring
  have h_rhs :
      (∫ x in (coarseCell i : Set Domain2D), ‖unitE0‖ ^ 2 * exampleBubble i x *
        (∑ j : Fin 1, c j *
          TauCeti.W1p.value (TauCeti.W1p.restrictL (coarseCell_le_unitSquare i)
            (examplePhi : TauCeti.W1p volume unitSquare 2)) x) ^ 2) =
      c 0 ^ 2 * ∫ x in (coarseCell i : Set Domain2D),
        exampleBubble i x * examplePhiFun x ^ 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hφ_val] with x hx
    rw [hx, norm_unitE0]
    simp only [one_pow, one_mul, Fin.sum_univ_one, Fin.isValue]
    ring
  rw [h_lhs, h_rhs]
  have hbound : (∫ x in (coarseCell i : Set Domain2D), examplePhiFun x ^ 2) ≤
      256 * ∫ x in (coarseCell i : Set Domain2D), exampleBubble i x * examplePhiFun x ^ 2 :=
    (integral_examplePhiFun_sq_le i).trans
      (by linarith [integral_exampleBubble_examplePhiFun_sq_ge i])
  calc
    c 0 ^ 2 * ∫ x in (coarseCell i : Set Domain2D), examplePhiFun x ^ 2 ≤
        c 0 ^ 2 * (256 * ∫ x in (coarseCell i : Set Domain2D),
          exampleBubble i x * examplePhiFun x ^ 2) :=
      mul_le_mul_of_nonneg_left hbound (sq_nonneg _)
    _ = 256 * (c 0 ^ 2 * ∫ x in (coarseCell i : Set Domain2D),
        exampleBubble i x * examplePhiFun x ^ 2) := by
      ring

private theorem examplePDE_kappa (x : Domain2D) : examplePDE.kappa x = 1 := rfl

private theorem examplePDE_beta (x : Domain2D) : examplePDE.beta x = unitE0 := rfl

private theorem examplePDE_kappa0 : examplePDE.kappa0 = 1 := rfl

private theorem exampleCoarseMesh_numCoarse : exampleCoarseMesh.numCoarse = 4 := rfl

private theorem exampleCoarseMesh_cell (i : Fin exampleCoarseMesh.numCoarse) :
    exampleCoarseMesh.cell i = coarseCell i := rfl

private theorem exampleCoarseMesh_meshSize : exampleCoarseMesh.meshSize = 1 / 2 := rfl

private theorem exampleCoarseMesh_hcell_le (i : Fin exampleCoarseMesh.numCoarse)
    (u : TauCeti.W1p volume examplePDE.Omega 2) :
    TauCeti.W1p.restrictL (exampleCoarseMesh.hcell_le i) u =
      TauCeti.W1p.restrictL (coarseCell_le_unitSquare i) u := rfl

private def exampleSpectralSystem : LocalSpectralSystem examplePDE exampleCoarseMesh where
  numModes := fun _ ↦ 1
  hnumModes_pos := fun _ ↦ zero_lt_one
  eigenval := fun _ _ ↦ Real.pi ^ 2 / 2
  heigenval_nonneg := fun _ _ ↦ by positivity
  eigenfun := fun i _ ↦
    TauCeti.W1p.restrictL (mu := volume) (p := 2) (coarseCell_le_unitSquare i)
      (examplePhi : TauCeti.W1p volume unitSquare 2)
  heigenfun_mem := fun i _ ↦
    exampleCoarseMesh.restrictL_mem_localSpace i (show H10 examplePDE.Omega from examplePhi)
  heigen_eq := fun i _ v hv ↦ by
    rcases (exampleCoarseMesh.mem_localSpace_iff i v).mp hv with ⟨w, hw⟩
    rw [← hw, exampleCoarseMesh_hcell_le]
    let w0 : H10 unitSquare := ⟨w.1, w.2⟩
    simpa only [exampleCoarseMesh_cell, exampleCoarseMesh_meshSize, examplePDE_kappa,
      examplePDE_beta] using cell_eigen_eq i w0
  heigenfun_orth := fun _ {j j'} hne ↦ absurd (Subsingleton.elim j j') hne
  heigenfun_norm_pos := fun i _ ↦ by
    simpa only [exampleCoarseMesh_cell, exampleCoarseMesh_meshSize, examplePDE_kappa,
      examplePDE_beta] using cell_eigenfun_norm_pos i
  spectralGap := 1
  hspectralGap_pos := zero_lt_one
  hspectral_bound := fun i w hw _ ↦ by
    rcases (exampleCoarseMesh.mem_localSpace_iff i w).mp hw with ⟨u, hu⟩
    rw [← hu, exampleCoarseMesh_hcell_le]
    let u0 : H10 unitSquare := ⟨u.1, u.2⟩
    simpa only [exampleCoarseMesh_cell, exampleCoarseMesh_meshSize, examplePDE_kappa,
      examplePDE_beta] using cell_spectral_bound i u0
  bubble := exampleBubble
  bubbleGradConst :=
    max 1 (exampleBubbleBound 0 + exampleBubbleBound 1 +
      exampleBubbleBound 2 + exampleBubbleBound 3)
  hbubbleGrad_pos := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  bubbleInfSupConst := 256
  hbubbleInfSup_ge_one := by norm_num
  hbubble_smooth := fun i ↦ (exampleBubble_exists i).choose_spec.choose_spec.1
  hbubble_bounds := fun i x ↦
    (exampleBubble_exists i).choose_spec.choose_spec.2.1 (mem_range_self x)
  hbubble_zero := fun i x hx ↦
    image_eq_zero_of_notMem_tsupport
      (fun hxt ↦ hx ((exampleBubble_exists i).choose_spec.choose_spec.2.2.2.2.1 hxt))
  hbubble_tsupport := fun i ↦
    ⟨(exampleBubble_exists i).choose_spec.choose_spec.2.2.2.1,
      (exampleBubble_exists i).choose_spec.choose_spec.2.2.2.2.1⟩
  hbubble_grad := fun i x _ ↦ by
    have hsp := (exampleBubble_exists i).choose_spec.choose_spec.2.2.2.2.2
    have hM : exampleBubbleBound i ≤
        max 1 (exampleBubbleBound 0 + exampleBubbleBound 1 +
          exampleBubbleBound 2 + exampleBubbleBound 3) :=
      (exampleBubbleBound_le_sum i).trans (le_max_right _ _)
    rw [exampleCoarseMesh_meshSize]
    norm_num
    have hnonneg : 0 ≤ max 1 (exampleBubbleBound 0 + exampleBubbleBound 1 +
        exampleBubbleBound 2 + exampleBubbleBound 3) := le_trans zero_le_one (le_max_left _ _)
    have hbd : ‖_root_.gradient (exampleBubble i) x‖ ≤ exampleBubbleBound i := hsp.2.2 x
    linarith
  hbubble_coercive := fun i c ↦ by
    simpa only [exampleCoarseMesh_cell, examplePDE_beta] using cell_bubble_coercive i c

private theorem exampleSpectralSystem_spectralGap : exampleSpectralSystem.spectralGap = 1 := rfl

private theorem exampleSpectralSystem_eigenval (i : Fin exampleCoarseMesh.numCoarse)
    (j : Fin (exampleSpectralSystem.numModes i)) :
    exampleSpectralSystem.eigenval i j = Real.pi ^ 2 / 2 := rfl

/-- **Joint Non-Vacuity Theorem** for Sections 1–4 (`paper2.tex`): inhabits
`ConvectionDiffusionPDE`, `CoarseMeshHierarchy`, and `LocalSpectralSystem` simultaneously on a
non-degenerate 2D square domain `Ω = (0, 1)²` with `2 × 2` coarse grid (`H = 1/2`), positive
local eigenvalue `π² / 2 > 1`, spectral gap `Λ = 1`, unique local and global multiscale basis
functions, and the optimal oversampling error estimate of Theorem 4.1. -/
theorem nonvacuous_convectionDiffusion_system :
    ∃ (P : ConvectionDiffusionPDE) (G : CoarseMeshHierarchy P) (S : LocalSpectralSystem P G)
      (C_coarse : ℝ),
      0 ≤ C_coarse ∧
      G.meshSize * P.kappa0⁻¹ * S.spectralGap ^ (-(1 / 2 : ℝ)) ≤ C_coarse ∧
      G.numCoarse = 4 ∧
      G.meshSize = 1 / 2 ∧
      (∀ i : Fin G.numCoarse, ∀ j : Fin (S.numModes i), 1 < S.eigenval i j) ∧
      (∀ (i : Fin G.numCoarse) (j : Fin (S.numModes i)) (m : ℕ),
        ∃! ψ : H10 P.Omega, S.IsLocalMultiscaleBasis i j m ψ) ∧
      (∀ (i : Fin G.numCoarse) (j : Fin (S.numModes i)),
        ∃! ψ : H10 P.Omega, S.IsGlobalMultiscaleBasis i j ψ) ∧
      ∃ k : ℕ, 2 ≤ k ∧
        ∀ f : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D)),
          let u := P.weakSolution f
          let u_ms : H10 P.Omega :=
            S.multiscaleSolution (fun i j ↦ S.localMultiscaleBasis i j k) f
          P.energyNorm (u - u_ms) ≤
            (1 + C_coarse) *
              max 1 (Real.sqrt (4 * S.rightInverseConst * (1 + S.spectralGap⁻¹) *
                G.overlapConst * S.eigenNormFactor)) *
              2 * G.meshSize * S.spectralGap ^ (-(1 / 2 : ℝ)) *
              (P.weightedSourceNorm f + P.weightedGradNorm u) := by
  have hcoarse : exampleCoarseMesh.meshSize * examplePDE.kappa0⁻¹ *
      exampleSpectralSystem.spectralGap ^ (-(1 / 2 : ℝ)) ≤ (1 / 2 : ℝ) := by
    rw [exampleCoarseMesh_meshSize, examplePDE_kappa0, exampleSpectralSystem_spectralGap]
    norm_num
  have hconv_ex :=
    exampleSpectralSystem.exists_oversampling_optimal_convergence (by norm_num) hcoarse
  rcases hconv_ex with ⟨k, hk2, _, hconv⟩
  refine ⟨examplePDE, exampleCoarseMesh, exampleSpectralSystem, 1 / 2, by norm_num, hcoarse,
    exampleCoarseMesh_numCoarse, exampleCoarseMesh_meshSize, fun i j ↦ ?_, fun i j m ↦ ?_,
    fun i j ↦ ?_, k, hk2, hconv⟩
  · rw [exampleSpectralSystem_eigenval]
    nlinarith [Real.two_le_pi]
  · exact exampleSpectralSystem.existsUnique_isLocalMultiscaleBasis
      (exampleSpectralSystem.exists_isPhiOrthogonal_zeroTrace i j m)
  · exact exampleSpectralSystem.existsUnique_isGlobalMultiscaleBasis
      (exampleSpectralSystem.exists_isPhiOrthogonal i j)

end WitnessAssembly

end Papers.arxiv_2203_16035
