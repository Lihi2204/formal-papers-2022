module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wolfhard Hansen, "Compactness of integral
operators and uniform integrability on measure spaces", arXiv:2201.09080 (v1),
https://arxiv.org/abs/2201.09080. Original paper copyright (c) 2022 Wolfhard Hansen, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2201_09080.MainTheorems

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Radially Dominated Kernels on Borel Subsets of Euclidean Space

Section 3.1 of Wolfhard Hansen, *Compactness of integral operators and uniform integrability on
measure spaces* (`arXiv:2201.09080v1`): for `d ≥ 1` and any Borel set
`E : Set (EuclideanSpace ℝ (Fin d))` equipped with the subtype restriction of Lebesgue measure
`Measure.comap Subtype.val volume`, if `G : E → E → ℝ≥0∞` is jointly measurable and dominated by a
measurable radial profile `φ : ℝ≥0 → ℝ≥0∞` satisfying `φ ≤ a` on `(r, ∞)` and
`∫⁻ t in Set.Ioo 0 r, φ (Real.toNNReal t) * ENNReal.ofReal (t ^ (d - 1)) < ⊤`, then:
1. the class `vanishingBoundedIntegrableClass E` (`ℱ`) of measurable integrable weights `q ≤ 1`
   vanishing at infinity on `E` is contained in `uniformIntegrableClass G μ_E`, and
2. `compactOperatorClass G μ_E ⊆ uniformIntegrableClass G μ_E` (obtained via the strictly positive
   Gaussian witness `euclideanGaussianWeight E ∈ vanishingBoundedIntegrableClass E`).

We also instantiate this theory on the motivating fractional-Laplacian / Riesz potential kernel
`rieszKernel d α` (`|x - y|^{α - d}` off the diagonal and `⊤` on the diagonal) and any measurable
Green kernel dominated by a constant multiple of `rieszKernel d α` for every `d ≥ 1` and
`0 < α < d` (Section 1, lines 330–335).

## Main declarations
- `Papers.arxiv_2201_09080.euclideanRestrictedMeasure`,
  `Papers.arxiv_2201_09080.lintegral_euclideanRestrictedMeasure`: subtype restriction of Lebesgue
  measure to `E ⊆ ℝ^d` and its set-lintegral bridge.
- `Papers.arxiv_2201_09080.vanishingBoundedIntegrableClass`,
  `Papers.arxiv_2201_09080.tendsto_cobounded_subtype_nhds_zero_iff`,
  `Papers.arxiv_2201_09080.mem_vanishingBoundedIntegrableClass_iff_norm`: class `ℱ` of bounded
  integrable measurable weights vanishing at infinity and its explicit Euclidean norm-decay
  characterization.
- `Papers.arxiv_2201_09080.euclideanGaussianWeight`,
  `Papers.arxiv_2201_09080.euclideanGaussianWeight_pos`,
  `Papers.arxiv_2201_09080.euclideanGaussianWeight_mem_vanishingBoundedIntegrableClass`: strictly
  positive Gaussian witness `q₀(x) = exp(-‖x‖²)` in `vanishingBoundedIntegrableClass E`.
- `Papers.arxiv_2201_09080.radialLIntegral_Ioc_eq_Ioo`,
  `Papers.arxiv_2201_09080.radialLIntegral_Icc_eq_Ioo`,
  `Papers.arxiv_2201_09080.vanishingBoundedIntegrableClass_subset_uniformIntegrableClass`,
  `Papers.arxiv_2201_09080.compactOperatorClass_subset_uniformIntegrableClass_of_radialBound`:
  radial interval equivalences and both inclusions `ℱ ⊆ ℱ_ui(G)` and `ℱ_co(G) ⊆ ℱ_ui(G)`.
- `Papers.arxiv_2201_09080.rieszRadialProfile`, `Papers.arxiv_2201_09080.rieszKernel`,
  `Papers.arxiv_2201_09080.rieszRadialProfile_lintegral_lt_top`,
  `Papers.arxiv_2201_09080.vanishingBoundedIntegrableClass_and_compact_subset_rieszKernel`,
  `Papers.arxiv_2201_09080.vanishingBoundedIntegrableClass_and_compact_subset_of_le_rieszKernel`:
  Riesz / fractional-Laplacian Green kernel specialization for `1 ≤ d` and `0 < α < d`.

## Source correspondence
Corresponds to `arXiv:2201.09080v1`, Section 3.1 (lines 489–538) and Section 1 (lines 330–335):
- Standing setup and radial integrability hypothesis (lines 490–500):
  `Papers.arxiv_2201_09080.euclideanRestrictedMeasure`,
  `Papers.arxiv_2201_09080.radialLIntegral_Ioc_eq_Ioo`,
  `Papers.arxiv_2201_09080.radialLIntegral_Icc_eq_Ioo`.
- Proposition 3.1 (, lines 501–538):
  `Papers.arxiv_2201_09080.vanishingBoundedIntegrableClass`,
  `Papers.arxiv_2201_09080.vanishingBoundedIntegrableClass_subset_uniformIntegrableClass`,
  `Papers.arxiv_2201_09080.compactOperatorClass_subset_uniformIntegrableClass_of_radialBound`.
- Motivating fractional-Laplacian / Riesz Kato class example (Section 1, lines 330–335):
  `Papers.arxiv_2201_09080.rieszRadialProfile`, `Papers.arxiv_2201_09080.rieszKernel`,
  `Papers.arxiv_2201_09080.vanishingBoundedIntegrableClass_and_compact_subset_rieszKernel`,
  `Papers.arxiv_2201_09080.vanishingBoundedIntegrableClass_and_compact_subset_of_le_rieszKernel`.

## Formalization Notes
None.
-/

public section
noncomputable section
open Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2201_09080
section SubtypeMeasureAndVanishingClass

/-- Restriction of Lebesgue `volume` on `EuclideanSpace ℝ (Fin d)` to the Borel subtype `↥E` via
`Measure.comap Subtype.val volume`. -/
def euclideanRestrictedMeasure {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d))) : Measure E :=
  Measure.comap Subtype.val volume
theorem euclideanRestrictedMeasure_def {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d))) :
    euclideanRestrictedMeasure E = Measure.comap Subtype.val volume := by rfl

/-- For any Borel set `E` in `EuclideanSpace ℝ (Fin d)`, `euclideanRestrictedMeasure E` integrates
ambient functions as the set `lintegral` over `E`. -/
theorem lintegral_euclideanRestrictedMeasure {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : MeasurableSet E) (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    ∫⁻ x : E, f x ∂euclideanRestrictedMeasure E = ∫⁻ x in E, f x ∂volume :=
  lintegral_subtype_comap hE f

/-- Equivalence between `Tendsto q (Bornology.cobounded E) (𝓝 0)` on a Euclidean subset `E` and
pointwise decay `q x < ε` outside balls `{x ∈ E | ‖x‖ < R}` of positive radius `R`. -/
theorem tendsto_cobounded_subtype_nhds_zero_iff {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))}
    {q : E → ℝ≥0∞} :
    Tendsto q (Bornology.cobounded E) (𝓝 0) ↔
      ∀ ε : ℝ≥0, 0 < ε → ∃ R : ℝ, 0 < R ∧
        ∀ x : E, R ≤ ‖(x : EuclideanSpace ℝ (Fin d))‖ → q x < ε := by
  refine ⟨fun h ε hε ↦ ?_, fun h ↦ ?_⟩
  · have hmem : {x : E | q x < (ε : ℝ≥0∞)} ∈ Bornology.cobounded E :=
      h (Iio_mem_nhds (ENNReal.coe_pos.mpr hε))
    have hbdd_sub : Bornology.IsBounded {x : E | q x < (ε : ℝ≥0∞)}ᶜ :=
      Bornology.isBounded_compl_iff.mpr (Bornology.isCobounded_def.mpr hmem)
    have hbdd_img : Bornology.IsBounded (Subtype.val '' {x : E | q x < (ε : ℝ≥0∞)}ᶜ) := by
      rw [Metric.isBounded_iff] at hbdd_sub ⊢
      obtain ⟨C, hC⟩ := hbdd_sub
      refine ⟨C, ?_⟩
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact hC hx hy
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd_img
    refine ⟨max C 0 + 1, by positivity, fun x hx ↦ ?_⟩
    by_contra hnot
    have hle : ‖(x : EuclideanSpace ℝ (Fin d))‖ ≤ C := hC _ ⟨x, hnot, rfl⟩
    linarith [le_max_left C 0]
  · rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ_le⟩ : ∃ δ : ℝ≥0, 0 < δ ∧ (δ : ℝ≥0∞) ≤ ε := by
      by_cases htop : ε = ⊤
      · exact ⟨1, zero_lt_one, htop ▸ le_top⟩
      · exact ⟨ε.toNNReal, ENNReal.toNNReal_pos hε.ne' htop, (ENNReal.coe_toNNReal htop).le⟩
    obtain ⟨R, _, hR⟩ := h δ hδ_pos
    rw [eventually_iff, ← Bornology.isCobounded_def, ← Bornology.isBounded_compl_iff]
    refine Metric.isBounded_iff.mpr ⟨2 * R, fun x hx y hy ↦ ?_⟩
    have hxlt : ‖(x : EuclideanSpace ℝ (Fin d))‖ < R := by
      by_contra hxge
      exact hx (((hR x (not_lt.mp hxge)).le).trans hδ_le)
    have hylt : ‖(y : EuclideanSpace ℝ (Fin d))‖ < R := by
      by_contra hyge
      exact hy (((hR y (not_lt.mp hyge)).le).trans hδ_le)
    calc dist x y
        = ‖(x : EuclideanSpace ℝ (Fin d)) - (y : EuclideanSpace ℝ (Fin d))‖ := Subtype.dist_eq x y
      _ ≤ ‖(x : EuclideanSpace ℝ (Fin d))‖ + ‖(y : EuclideanSpace ℝ (Fin d))‖ := norm_sub_le _ _
      _ ≤ 2 * R := by linarith

/-- The class `ℱ` of measurable, integrable weights `q : E → ℝ≥0∞` bounded by `1` and vanishing at
infinity on a Euclidean subset `E`. -/
def vanishingBoundedIntegrableClass {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d))) :
    Set (E → ℝ≥0∞) :=
  {q | Measurable q ∧ (∫⁻ x, q x ∂Measure.comap Subtype.val volume) < ⊤ ∧
    (∀ x, q x ≤ 1) ∧ Tendsto q (Bornology.cobounded E) (𝓝 0)}
theorem vanishingBoundedIntegrableClass_def {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d))) :
    vanishingBoundedIntegrableClass E =
      {q | Measurable q ∧ (∫⁻ x, q x ∂Measure.comap Subtype.val volume) < ⊤ ∧
        (∀ x, q x ≤ 1) ∧ Tendsto q (Bornology.cobounded E) (𝓝 0)} := by rfl
@[simp, grind =] theorem mem_vanishingBoundedIntegrableClass {d : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin d))) (q : E → ℝ≥0∞) :
    q ∈ vanishingBoundedIntegrableClass E ↔
      Measurable q ∧ (∫⁻ x, q x ∂Measure.comap Subtype.val volume) < ⊤ ∧
        (∀ x, q x ≤ 1) ∧ Tendsto q (Bornology.cobounded E) (𝓝 0) := by rfl

/-- Explicit Euclidean norm-decay characterization of membership in
`vanishingBoundedIntegrableClass E`. -/
theorem mem_vanishingBoundedIntegrableClass_iff_norm {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} {q : E → ℝ≥0∞} :
    q ∈ vanishingBoundedIntegrableClass E ↔
      Measurable q ∧ (∫⁻ x, q x ∂Measure.comap Subtype.val volume) < ⊤ ∧ (∀ x, q x ≤ 1) ∧
        ∀ ε : ℝ≥0, 0 < ε → ∃ R : ℝ, 0 < R ∧
          ∀ x : E, R ≤ ‖(x : EuclideanSpace ℝ (Fin d))‖ → q x < ε := by
  rw [mem_vanishingBoundedIntegrableClass, tendsto_cobounded_subtype_nhds_zero_iff]

/-- Strictly positive Gaussian weight `q₀(x) = exp(-‖x‖²)` on `E ⊆ EuclideanSpace ℝ (Fin d)`. -/
def euclideanGaussianWeight {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d))) (x : E) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2))
theorem euclideanGaussianWeight_def {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d))) :
    euclideanGaussianWeight E =
      fun x : E ↦ ENNReal.ofReal (Real.exp (-‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2)) := by rfl
@[simp, grind =] theorem euclideanGaussianWeight_apply {d : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin d))) (x : E) :
    euclideanGaussianWeight E x =
      ENNReal.ofReal (Real.exp (-‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2)) := by rfl

/-- `euclideanGaussianWeight E` is strictly positive at every point of `E`. -/
theorem euclideanGaussianWeight_pos {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d))) (x : E) :
    0 < euclideanGaussianWeight E x :=
  ENNReal.ofReal_pos.mpr (Real.exp_pos _)

private lemma integrable_euclidean_gaussian (d : ℕ) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖v‖ ^ 2)) volume := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  have hprod : Integrable (fun v : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (-(1 : ℝ) * (v i) ^ 2))
      volume :=
    Integrable.fintype_prod (f := fun (_ : Fin d) (t : ℝ) ↦ Real.exp (-(1 : ℝ) * t ^ 2))
      fun _ ↦ integrable_exp_neg_mul_sq zero_lt_one
  refine hprod.congr (.of_forall fun v ↦ ?_)
  simp only [Function.comp_apply, neg_mul, one_mul, ← Real.exp_sum]
  congr 2
  rw [Finset.sum_neg_distrib]
  congr 1
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ by positivity)]
  simp [Real.norm_eq_abs, sq_abs]

/-- For every Borel set `E` in `EuclideanSpace ℝ (Fin d)`, `euclideanGaussianWeight E` belongs to
`vanishingBoundedIntegrableClass E`. -/
theorem euclideanGaussianWeight_mem_vanishingBoundedIntegrableClass {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E) :
    euclideanGaussianWeight E ∈ vanishingBoundedIntegrableClass E := by
  rw [mem_vanishingBoundedIntegrableClass_iff_norm]
  refine ⟨?_, ?_, fun x ↦ ?_, fun ε hε ↦ ?_⟩
  · exact (Real.continuous_exp.comp
      (continuous_subtype_val.norm.pow 2).neg).measurable.ennreal_ofReal
  · simp_rw [euclideanGaussianWeight_apply]
    rw [lintegral_subtype_comap hE (fun v ↦ ENNReal.ofReal (Real.exp (-‖v‖ ^ 2)))]
    refine (setLIntegral_le_lintegral E _).trans_lt ?_
    exact (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (Real.exp_pos _).le)).mp
      (integrable_euclidean_gaussian d).hasFiniteIntegral
  · rw [euclideanGaussianWeight_apply, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
      (by nlinarith [sq_nonneg ‖(x : EuclideanSpace ℝ (Fin d))‖]))
  · obtain ⟨N, hN⟩ := exists_nat_one_div_lt (NNReal.coe_pos.mpr hε)
    refine ⟨(N : ℝ) + 1, by positivity, fun x hx ↦ ?_⟩
    rw [euclideanGaussianWeight_apply]
    have hsq : (N : ℝ) + 1 ≤ ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2 := by
      have hge1 : (1 : ℝ) ≤ ‖(x : EuclideanSpace ℝ (Fin d))‖ := by linarith
      nlinarith
    have hexp_ge : (N : ℝ) + 1 ≤ Real.exp (‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) := by
      linarith [Real.add_one_le_exp (‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2)]
    have hexp_le : Real.exp (-‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) ≤ 1 / ((N : ℝ) + 1) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) hexp_ge
    calc ENNReal.ofReal (Real.exp (-‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2))
        ≤ ENNReal.ofReal (1 / ((N : ℝ) + 1)) := ENNReal.ofReal_le_ofReal hexp_le
      _ < ENNReal.ofReal (ε : ℝ) :=
          (ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.mpr hε)).mpr hN
      _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
end SubtypeMeasureAndVanishingClass

section RadialDominatedExample

/-- Equivalence of the radial `lintegral` over `Set.Ioc 0 r` and `Set.Ioo 0 r` by atomlessness of
Lebesgue measure on `ℝ`. -/
theorem radialLIntegral_Ioc_eq_Ioo (d : ℕ) (φ : ℝ≥0 → ℝ≥0∞) (r : ℝ) :
    ∫⁻ t in Set.Ioc (0 : ℝ) r, φ (Real.toNNReal t) * ENNReal.ofReal (t ^ (d - 1)) =
      ∫⁻ t in Set.Ioo (0 : ℝ) r, φ (Real.toNNReal t) * ENNReal.ofReal (t ^ (d - 1)) :=
  setLIntegral_congr Ioo_ae_eq_Ioc.symm

/-- Equivalence of the radial `lintegral` over `Set.Icc 0 r` and `Set.Ioo 0 r` by atomlessness of
Lebesgue measure on `ℝ`. -/
theorem radialLIntegral_Icc_eq_Ioo (d : ℕ) (φ : ℝ≥0 → ℝ≥0∞) (r : ℝ) :
    ∫⁻ t in Set.Icc (0 : ℝ) r, φ (Real.toNNReal t) * ENNReal.ofReal (t ^ (d - 1)) =
      ∫⁻ t in Set.Ioo (0 : ℝ) r, φ (Real.toNNReal t) * ENNReal.ofReal (t ^ (d - 1)) :=
  setLIntegral_congr Ioo_ae_eq_Icc.symm

private lemma lintegral_closedBall_radial_lt_top {d : ℕ} (hd : 1 ≤ d) {φ : ℝ≥0 → ℝ≥0∞}
    (hφ : Measurable φ) (r : ℝ≥0)
    (hφ_rad : ∫⁻ t in Set.Ioo (0 : ℝ) r,
      φ (Real.toNNReal t) * ENNReal.ofReal (t ^ (d - 1)) < ⊤) :
    (∫⁻ z : EuclideanSpace ℝ (Fin d),
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r).indicator (fun z ↦ φ ‖z‖₊) z ∂volume) <
      ⊤ := by
  let V := EuclideanSpace ℝ (Fin d)
  have hfin_ne : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let _ : Nontrivial V := inferInstance
  let f₀ : V → ℝ≥0∞ := (Metric.closedBall (0 : V) r).indicator (fun z ↦ φ ‖z‖₊)
  have hf₀_meas : Measurable f₀ :=
    (hφ.comp continuous_nnNorm.measurable).indicator Metric.isClosed_closedBall.measurableSet
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (μ := volume) hf₀_meas]
  have hdim : Module.finrank ℝ V = d := finrank_euclideanSpace_fin
  have hray : ∀ u : Metric.sphere (0 : V) 1,
      (∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (Module.finrank ℝ V - 1)) * f₀ (t • (u : V))) =
        ∫⁻ t in Set.Ioo (0 : ℝ) r, φ (Real.toNNReal t) * ENNReal.ofReal (t ^ (d - 1)) := fun u ↦ by
    rw [hdim, ← radialLIntegral_Ioc_eq_Ioo, ← Set.Ioi_inter_Iic, Set.inter_comm,
      ← setLIntegral_indicator measurableSet_Iic]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hu : ‖(u : V)‖ = 1 := norm_eq_of_mem_sphere u
    have hnorm : ‖t • (u : V)‖ = t := by
      rw [norm_smul, hu, mul_one, Real.norm_of_nonneg ht.le]
    have hnnnorm : ‖t • (u : V)‖₊ = Real.toNNReal t := by
      ext; change ‖t • (u : V)‖ = _; rw [hnorm, Real.coe_toNNReal t ht.le]
    have hmem : t • (u : V) ∈ Metric.closedBall (0 : V) r ↔ t ∈ Set.Iic (r : ℝ) := by
      rw [Metric.mem_closedBall, dist_zero_right, hnorm, Set.mem_Iic]
    by_cases htr : t ∈ Set.Iic (r : ℝ)
    · rw [Set.indicator_of_mem htr]
      simp only [f₀, Set.indicator_of_mem (hmem.mpr htr), hnnnorm, mul_comm]
    · rw [Set.indicator_of_notMem htr]
      simp [f₀, Set.indicator_of_notMem (mt hmem.mp htr)]
  simp_rw [hray]
  rw [lintegral_const]
  exact ENNReal.mul_lt_top hφ_rad (measure_lt_top _ _)

private lemma exists_nat_setLIntegral_ge_lt {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {h : α → ℝ≥0∞} (hh : Measurable h) (hint : (∫⁻ x, h x ∂ν) < ⊤) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ M : ℕ, 1 ≤ M ∧ ∫⁻ x in {x | (M : ℝ≥0∞) ≤ h x}, h x ∂ν < ε := by
  let ψ : ℕ → α → ℝ≥0∞ := fun M ↦ {x | (M : ℝ≥0∞) ≤ h x}.indicator h
  have hψ_meas : ∀ M : ℕ, Measurable (ψ M) := fun M ↦
    hh.indicator (measurableSet_le measurable_const hh)
  have hψ_anti : Antitone ψ := fun m n hmn x ↦
    Set.indicator_le_indicator_of_subset
      (show {y | (n : ℝ≥0∞) ≤ h y} ⊆ {y | (m : ℝ≥0∞) ≤ h y} from
        fun y (hy : (n : ℝ≥0∞) ≤ h y) ↦ (Nat.cast_le.mpr hmn).trans hy) (fun _ ↦ zero_le) x
  have hψ_fin : (∫⁻ x, ψ 0 x ∂ν) ≠ ⊤ :=
    ((lintegral_mono (Set.indicator_le_self _ h)).trans_lt hint).ne
  have hae_zero : ∀ᵐ x ∂ν, (⨅ M : ℕ, ψ M x) = 0 := by
    filter_upwards [ae_lt_top hh hint.ne] with x hx
    obtain ⟨k, hk⟩ := exists_nat_gt (h x).toReal
    let M : ℕ := k + 1
    have hM_lt : (h x).toReal < (M : ℝ) := hk.trans (by exact_mod_cast Nat.lt_succ_self k)
    have hlt : h x < (M : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_toReal hx.ne, ← ENNReal.ofReal_natCast]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hM_lt
    exact le_antisymm
      ((iInf_le (fun n ↦ ψ n x) M).trans_eq (Set.indicator_of_notMem (not_le.mpr hlt) h))
      zero_le
  have hinf_int : (⨅ M : ℕ, ∫⁻ x, ψ M x ∂ν) = 0 := by
    rw [← lintegral_iInf hψ_meas hψ_anti hψ_fin, lintegral_congr_ae hae_zero, lintegral_zero]
  obtain ⟨M₀, hM₀⟩ := iInf_lt_iff.mp (hinf_int.trans_lt hε)
  refine ⟨max M₀ 1, Nat.le_max_right M₀ 1, ?_⟩
  rw [← lintegral_indicator (measurableSet_le measurable_const hh)]
  exact (lintegral_mono (hψ_anti (Nat.le_max_left M₀ 1))).trans_lt hM₀

private lemma const_kernel_mem_uniformIntegrableClass {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {a : ℝ≥0} (ha : 0 < a) {q : α → ℝ≥0∞} (hq_meas : Measurable q)
    (hq_int : (∫⁻ y, q y ∂ν) < ⊤) :
    q ∈ uniformIntegrableClass (fun _ _ : α ↦ (a : ℝ≥0∞)) ν := by
  have hmul : ∀ x : α, Measurable (fun y ↦ (a : ℝ≥0∞) * q y) := fun _ ↦ hq_meas.const_mul _
  refine (mem_uniformIntegrableClass _ ν q).mpr
    ⟨hq_meas, hmul, (isUniformlyIntegrableSet_iff ν _).mpr ⟨?_, fun ε hε ↦ ?_⟩⟩
  · rintro _ ⟨x, rfl⟩; exact hmul x
  · have ha_ne_top : (a : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
    obtain ⟨M, _, hM⟩ := exists_nat_setLIntegral_ge_lt hq_meas hq_int
      (ENNReal.coe_pos.mpr (div_pos hε ha))
    let S : Set α := {y | q y < (M : ℝ≥0∞)}
    have hS : MeasurableSet S := measurableSet_lt hq_meas measurable_const
    let g : α → ℝ≥0∞ := S.indicator fun y ↦ 2 * ((a : ℝ≥0∞) * q y)
    have hg_meas : Measurable g := ((hq_meas.const_mul _).const_mul 2).indicator hS
    refine ⟨g, hg_meas, ?_, ?_⟩
    · have hle : ∀ y, g y ≤ (2 * (a : ℝ≥0∞)) * q y := fun y ↦ by
        by_cases hy : y ∈ S <;> simp [g, hy, mul_assoc]
      refine (lintegral_mono hle).trans_lt ?_
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by norm_num) ha_ne_top)]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) ENNReal.coe_lt_top) hq_int
    · rintro _ ⟨_, rfl⟩
      let B : Set α := {y | g y ≤ (a : ℝ≥0∞) * q y}
      have hB : MeasurableSet B := measurableSet_le hg_meas (hq_meas.const_mul _)
      have hT : MeasurableSet {y | (M : ℝ≥0∞) ≤ q y} := measurableSet_le measurable_const hq_meas
      have hpt : ∀ y : α, B.indicator (fun y ↦ (a : ℝ≥0∞) * q y) y ≤
          (a : ℝ≥0∞) * Set.indicator {y | (M : ℝ≥0∞) ≤ q y} q y := fun y ↦ by
        by_cases hyB : y ∈ B
        · rw [Set.indicator_of_mem hyB]
          by_cases hyS : y ∈ S
          · have hlt_top : (a : ℝ≥0∞) * q y < ⊤ :=
              ENNReal.mul_lt_top ENNReal.coe_lt_top (hyS.trans (ENNReal.natCast_lt_top M))
            by_cases h0 : (a : ℝ≥0∞) * q y = 0
            · rw [h0]; exact zero_le
            · have hlt : (a : ℝ≥0∞) * q y < g y := by
                rw [show g y = 2 * ((a : ℝ≥0∞) * q y) from Set.indicator_of_mem hyS _,
                  mul_comm (2 : ℝ≥0∞) _]
                conv_lhs => rw [← mul_one ((a : ℝ≥0∞) * q y)]
                exact ENNReal.mul_lt_mul_right h0 hlt_top.ne ENNReal.one_lt_two
              exact absurd hyB (not_le.mpr hlt)
          · have hge : (M : ℝ≥0∞) ≤ q y := not_lt.mp hyS
            rw [Set.indicator_of_mem hge]
        · simp [hyB]
      calc ∫⁻ y in B, (a : ℝ≥0∞) * q y ∂ν
          = ∫⁻ y, B.indicator (fun y ↦ (a : ℝ≥0∞) * q y) y ∂ν := (lintegral_indicator hB _).symm
        _ ≤ ∫⁻ y, (a : ℝ≥0∞) * Set.indicator {y | (M : ℝ≥0∞) ≤ q y} q y ∂ν := lintegral_mono hpt
        _ = (a : ℝ≥0∞) * ∫⁻ y in {y | (M : ℝ≥0∞) ≤ q y}, q y ∂ν := by
            rw [lintegral_const_mul' _ _ ha_ne_top, lintegral_indicator hT]
        _ ≤ (a : ℝ≥0∞) * ((ε / a : ℝ≥0) : ℝ≥0∞) := mul_le_mul' le_rfl hM.le
        _ = (ε : ℝ≥0∞) := by rw [← ENNReal.coe_mul, mul_div_cancel₀ _ ha.ne']

/-- Under radial domination `G x y ≤ φ (nndist x y)` with `φ ≤ a` on `(r, ∞)` and finite radial
integral on `(0, r)`, every weight in `vanishingBoundedIntegrableClass E` belongs to
`uniformIntegrableClass G (Measure.comap Subtype.val volume)`. -/
theorem vanishingBoundedIntegrableClass_subset_uniformIntegrableClass {d : ℕ} (hd : 1 ≤ d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E) {G : E → E → ℝ≥0∞}
    (hG : Measurable (Function.uncurry G)) {φ : ℝ≥0 → ℝ≥0∞} (hφ : Measurable φ)
    (hGφ : ∀ x y : E,
      G x y ≤ φ (nndist (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d))))
    {a r : ℝ≥0} (ha : 0 < a) (hr : 0 < r) (hφ_tail : ∀ t : ℝ≥0, r < t → φ t ≤ a)
    (hφ_rad : ∫⁻ t in Set.Ioo (0 : ℝ) r,
      φ (Real.toNNReal t) * ENNReal.ofReal (t ^ (d - 1)) < ⊤) :
    vanishingBoundedIntegrableClass E ⊆
      uniformIntegrableClass G (Measure.comap Subtype.val volume) := by
  let V := EuclideanSpace ℝ (Fin d)
  let μE : Measure E := Measure.comap Subtype.val volume
  let f₀ : V → ℝ≥0∞ := (Metric.closedBall (0 : V) r).indicator (fun z ↦ φ ‖z‖₊)
  have hf₀_meas : Measurable f₀ :=
    (hφ.comp continuous_nnNorm.measurable).indicator Metric.isClosed_closedBall.measurableSet
  have hf₀_int : (∫⁻ z : V, f₀ z ∂volume) < ⊤ :=
    lintegral_closedBall_radial_lt_top hd hφ r hφ_rad
  let K₁ : E → E → ℝ≥0∞ := fun _ _ ↦ (a : ℝ≥0∞)
  let K₂ : E → E → ℝ≥0∞ := fun x y ↦ f₀ ((y : V) - (x : V))
  have hG_le : G ≤ K₁ + K₂ := fun x y ↦ by
    have hdist : nndist (x : V) (y : V) = ‖(y : V) - (x : V)‖₊ := by
      rw [nndist_comm, nnDist_eq_nnNorm]
    refine (hGφ x y).trans ?_
    rw [hdist]
    by_cases hmem : (y : V) - (x : V) ∈ Metric.closedBall (0 : V) r
    · simp only [Pi.add_apply, K₁, K₂, f₀, Set.indicator_of_mem hmem]
      exact le_add_self
    · have hgt : r < ‖(y : V) - (x : V)‖₊ := by
        rw [Metric.mem_closedBall, dist_zero_right, ← coe_nnNorm, NNReal.coe_le_coe] at hmem
        exact not_le.mp hmem
      simp only [Pi.add_apply, K₁, K₂]
      exact (hφ_tail _ hgt).trans le_self_add
  intro q hq
  obtain ⟨hq_meas, hq_int, hq_le_one, hq_vanish⟩ :=
    mem_vanishingBoundedIntegrableClass_iff_norm.mp hq
  refine uniformIntegrableClass_mono_kernel hG hG_le
    (add_kernel_mem_uniformIntegrableClass
      (const_kernel_mem_uniformIntegrableClass ha hq_meas hq_int) ?_)
  have hK₂_meas : Measurable (Function.uncurry K₂) :=
    hf₀_meas.comp ((continuous_subtype_val.comp continuous_snd).sub
      (continuous_subtype_val.comp continuous_fst)).measurable
  rw [mem_uniformIntegrableClass_iff hK₂_meas]
  refine ⟨hq_meas, (isUniformlyIntegrableSet_iff μE _).mpr ⟨?_, fun ε hε ↦ ?_⟩⟩
  · rintro _ ⟨x, rfl⟩
    exact (hK₂_meas.comp (measurable_prodMk_left (x := x))).mul hq_meas
  · let I₀ : ℝ≥0 := (∫⁻ z : V, f₀ z ∂volume).toNNReal
    let b : ℝ≥0 := 1 + I₀
    have hb_pos : 0 < b := by positivity
    obtain ⟨R, _, hR_decay⟩ := hq_vanish (ε / b) (div_pos hε hb_pos)
    obtain ⟨M, _, hM_tail⟩ :=
      exists_nat_setLIntegral_ge_lt hf₀_meas hf₀_int (ENNReal.coe_pos.mpr hε)
    let U : Set V := Metric.ball (0 : V) (R + 3 * (r : ℝ))
    let gV : V → ℝ≥0∞ := U.indicator fun _ ↦ (M : ℝ≥0∞)
    let g : E → ℝ≥0∞ := fun y ↦ gV (y : V)
    have hg_meas : Measurable g :=
      (measurable_const.indicator Metric.isOpen_ball.measurableSet).comp measurable_subtype_coe
    refine ⟨g, hg_meas, ?_, ?_⟩
    · rw [show (∫⁻ y : E, g y ∂μE) = ∫⁻ z in E, gV z ∂volume from
        lintegral_subtype_comap hE gV]
      refine (setLIntegral_le_lintegral E gV).trans_lt ?_
      rw [lintegral_indicator Metric.isOpen_ball.measurableSet, setLIntegral_const]
      exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top M) measure_ball_lt_top
    · rintro _ ⟨x, rfl⟩
      rcases lt_or_ge (R + (r : ℝ)) ‖(x : V)‖ with hfar | hnear
      · have hpt_far : ∀ y : E, K₂ x y * q y ≤
            ((ε / b : ℝ≥0) : ℝ≥0∞) * f₀ ((y : V) - (x : V)) := fun y ↦ by
          by_cases hmem : (y : V) - (x : V) ∈ Metric.closedBall (0 : V) r
          · have hnorm_sub : ‖(y : V) - (x : V)‖ ≤ (r : ℝ) := by
              simpa [Metric.mem_closedBall, dist_zero_right] using hmem
            have hy_ge : R ≤ ‖(y : V)‖ := by
              have htri : ‖(x : V)‖ ≤ ‖(y : V)‖ + ‖(y : V) - (x : V)‖ := by
                simpa [sub_sub_cancel] using norm_sub_le (y : V) ((y : V) - (x : V))
              linarith
            rw [mul_comm]
            exact mul_le_mul' (hR_decay y hy_ge).le le_rfl
          · simp [K₂, f₀, Set.indicator_of_notMem hmem]
        calc ∫⁻ y in {y : E | g y ≤ K₂ x y * q y}, K₂ x y * q y ∂μE
            ≤ ∫⁻ y : E, K₂ x y * q y ∂μE := setLIntegral_le_lintegral _ _
          _ ≤ ∫⁻ y : E, ((ε / b : ℝ≥0) : ℝ≥0∞) * f₀ ((y : V) - (x : V)) ∂μE :=
              lintegral_mono hpt_far
          _ = ∫⁻ z in E, ((ε / b : ℝ≥0) : ℝ≥0∞) * f₀ (z - (x : V)) ∂volume :=
              lintegral_subtype_comap hE (fun z : V ↦ ((ε / b : ℝ≥0) : ℝ≥0∞) * f₀ (z - (x : V)))
          _ ≤ ∫⁻ z : V, ((ε / b : ℝ≥0) : ℝ≥0∞) * f₀ (z - (x : V)) ∂volume :=
              setLIntegral_le_lintegral _ _
          _ = ((ε / b : ℝ≥0) : ℝ≥0∞) * ∫⁻ z : V, f₀ z ∂volume := by
              rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
                lintegral_sub_right_eq_self f₀ (x : V)]
          _ = ((ε / b : ℝ≥0) : ℝ≥0∞) * (I₀ : ℝ≥0∞) := by
              rw [ENNReal.coe_toNNReal hf₀_int.ne]
          _ ≤ ((ε / b : ℝ≥0) : ℝ≥0∞) * (b : ℝ≥0∞) :=
              mul_le_mul' le_rfl (by exact_mod_cast le_add_self)
          _ = (ε : ℝ≥0∞) := by
              rw [← ENNReal.coe_mul, div_mul_cancel₀ _ hb_pos.ne']
      · let Bx : Set E := {y : E | g y ≤ K₂ x y * q y}
        have hBx : MeasurableSet Bx := measurableSet_le hg_meas
          ((hK₂_meas.comp (measurable_prodMk_left (x := x))).mul hq_meas)
        let TV : Set V := {z : V | (M : ℝ≥0∞) ≤ f₀ z}
        have hTV : MeasurableSet TV := measurableSet_le measurable_const hf₀_meas
        have hr_real : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr hr
        have hpt_near : ∀ y : E, Bx.indicator (fun y ↦ K₂ x y * q y) y ≤
            TV.indicator f₀ ((y : V) - (x : V)) := fun y ↦ by
          by_cases hyB : y ∈ Bx
          · rw [Set.indicator_of_mem hyB]
            by_cases hmem : (y : V) - (x : V) ∈ Metric.closedBall (0 : V) r
            · have hnorm_sub : ‖(y : V) - (x : V)‖ ≤ (r : ℝ) := by
                simpa [Metric.mem_closedBall, dist_zero_right] using hmem
              have hyU : (y : V) ∈ U := by
                rw [Metric.mem_ball, dist_zero_right]
                have htri : ‖(y : V)‖ ≤ ‖(y : V) - (x : V)‖ + ‖(x : V)‖ := by
                  simpa using norm_add_le ((y : V) - (x : V)) (x : V)
                linarith
              have hg_eq : g y = (M : ℝ≥0∞) := Set.indicator_of_mem hyU _
              have hq1 : K₂ x y * q y ≤ f₀ ((y : V) - (x : V)) :=
                (mul_le_mul' le_rfl (hq_le_one y)).trans_eq (mul_one _)
              have hz_TV : (y : V) - (x : V) ∈ TV := by
                have hyB' : g y ≤ K₂ x y * q y := hyB
                rw [hg_eq] at hyB'
                exact hyB'.trans hq1
              rw [Set.indicator_of_mem hz_TV]
              exact hq1
            · simp [K₂, f₀, Set.indicator_of_notMem hmem]
          · simp [hyB]
        calc ∫⁻ y in Bx, K₂ x y * q y ∂μE
            = ∫⁻ y : E, Bx.indicator (fun y ↦ K₂ x y * q y) y ∂μE :=
              (lintegral_indicator hBx _).symm
          _ ≤ ∫⁻ y : E, TV.indicator f₀ ((y : V) - (x : V)) ∂μE :=
              lintegral_mono hpt_near
          _ = ∫⁻ z in E, TV.indicator f₀ (z - (x : V)) ∂volume :=
              lintegral_subtype_comap hE (fun z : V ↦ TV.indicator f₀ (z - (x : V)))
          _ ≤ ∫⁻ z : V, TV.indicator f₀ (z - (x : V)) ∂volume :=
              setLIntegral_le_lintegral _ _
          _ = ∫⁻ z : V, TV.indicator f₀ z ∂volume :=
              lintegral_sub_right_eq_self (TV.indicator f₀) (x : V)
          _ = ∫⁻ z in TV, f₀ z ∂volume := lintegral_indicator hTV f₀
          _ ≤ (ε : ℝ≥0∞) := hM_tail.le

/-- Under radial domination `G x y ≤ φ (nndist x y)` with `φ ≤ a` on `(r, ∞)` and finite radial
integral on `(0, r)`, `compactOperatorClass G (Measure.comap Subtype.val volume)` is contained in
`uniformIntegrableClass G (Measure.comap Subtype.val volume)`. -/
theorem compactOperatorClass_subset_uniformIntegrableClass_of_radialBound {d : ℕ} (hd : 1 ≤ d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E) {G : E → E → ℝ≥0∞}
    (hG : Measurable (Function.uncurry G)) {φ : ℝ≥0 → ℝ≥0∞} (hφ : Measurable φ)
    (hGφ : ∀ x y : E,
      G x y ≤ φ (nndist (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d))))
    {a r : ℝ≥0} (ha : 0 < a) (hr : 0 < r) (hφ_tail : ∀ t : ℝ≥0, r < t → φ t ≤ a)
    (hφ_rad : ∫⁻ t in Set.Ioo (0 : ℝ) r,
      φ (Real.toNNReal t) * ENNReal.ofReal (t ^ (d - 1)) < ⊤) :
    compactOperatorClass G (Measure.comap Subtype.val volume) ⊆
      uniformIntegrableClass G (Measure.comap Subtype.val volume) :=
  compactOperatorClass_subset_uniformIntegrableClass hG
    ⟨euclideanGaussianWeight E,
      vanishingBoundedIntegrableClass_subset_uniformIntegrableClass hd hE hG hφ hGφ ha hr
        hφ_tail hφ_rad (euclideanGaussianWeight_mem_vanishingBoundedIntegrableClass hE),
      euclideanGaussianWeight_pos E⟩

/-- Combined inclusions `ℱ ⊆ ℱ_ui(G)` and `ℱ_co(G) ⊆ ℱ_ui(G)` for radially dominated measurable
kernels on Borel subsets `E ⊆ EuclideanSpace ℝ (Fin d)` (`d ≥ 1`). -/
theorem vanishingBoundedIntegrableClass_subset_and_compact_subset_uniformIntegrableClass
    {d : ℕ} (hd : 1 ≤ d) {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E)
    {G : E → E → ℝ≥0∞} (hG : Measurable (Function.uncurry G)) {φ : ℝ≥0 → ℝ≥0∞}
    (hφ : Measurable φ)
    (hGφ : ∀ x y : E,
      G x y ≤ φ (nndist (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d))))
    {a r : ℝ≥0} (ha : 0 < a) (hr : 0 < r) (hφ_tail : ∀ t : ℝ≥0, r < t → φ t ≤ a)
    (hφ_rad : ∫⁻ t in Set.Ioo (0 : ℝ) r,
      φ (Real.toNNReal t) * ENNReal.ofReal (t ^ (d - 1)) < ⊤) :
    vanishingBoundedIntegrableClass E ⊆
        uniformIntegrableClass G (Measure.comap Subtype.val volume) ∧
      compactOperatorClass G (Measure.comap Subtype.val volume) ⊆
        uniformIntegrableClass G (Measure.comap Subtype.val volume) :=
  ⟨vanishingBoundedIntegrableClass_subset_uniformIntegrableClass hd hE hG hφ hGφ ha hr
      hφ_tail hφ_rad,
    compactOperatorClass_subset_uniformIntegrableClass_of_radialBound hd hE hG hφ hGφ ha hr
      hφ_tail hφ_rad⟩
end RadialDominatedExample

section RieszKernelSpecialization

/-- Radial Riesz profile `φ_{d, α}(t) = t^{α - d}` for `t > 0` and `⊤` at `t = 0`. -/
def rieszRadialProfile (d : ℕ) (α : ℝ) (t : ℝ≥0) : ℝ≥0∞ :=
  if t = 0 then ⊤ else ENNReal.ofReal ((t : ℝ) ^ (α - (d : ℝ)))
theorem rieszRadialProfile_def (d : ℕ) (α : ℝ) :
    rieszRadialProfile d α =
      fun t : ℝ≥0 ↦ if t = 0 then ⊤ else ENNReal.ofReal ((t : ℝ) ^ (α - (d : ℝ))) := by rfl
@[simp, grind =] theorem rieszRadialProfile_apply (d : ℕ) (α : ℝ) (t : ℝ≥0) :
    rieszRadialProfile d α t =
      if t = 0 then ⊤ else ENNReal.ofReal ((t : ℝ) ^ (α - (d : ℝ))) := by rfl

/-- Measurability of `rieszRadialProfile d α` on `ℝ≥0`. -/
theorem measurable_rieszRadialProfile (d : ℕ) (α : ℝ) : Measurable (rieszRadialProfile d α) := by
  have heq : rieszRadialProfile d α =
      Set.piecewise ({0} : Set ℝ≥0) (fun _ ↦ ⊤)
        (fun t : ℝ≥0 ↦ ENNReal.ofReal ((t : ℝ) ^ (α - (d : ℝ)))) := by
    ext t; by_cases ht : t = 0 <;> simp [rieszRadialProfile_apply, ht]
  rw [heq]
  exact Measurable.piecewise (measurableSet_singleton 0) measurable_const
    ((NNReal.continuous_coe.measurable.pow_const (α - (d : ℝ))).ennreal_ofReal)

/-- Euclidean Riesz / fractional-Laplacian potential kernel `‖x - y‖^{α - d}` off the diagonal
and `⊤` on the diagonal `x = y`. -/
def rieszKernel (d : ℕ) (α : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  if x = y then ⊤ else ENNReal.ofReal (‖x - y‖ ^ (α - (d : ℝ)))
theorem rieszKernel_def (d : ℕ) (α : ℝ) :
    rieszKernel d α = fun x y : EuclideanSpace ℝ (Fin d) ↦
      if x = y then ⊤ else ENNReal.ofReal (‖x - y‖ ^ (α - (d : ℝ))) := by rfl
@[simp, grind =] theorem rieszKernel_apply (d : ℕ) (α : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    rieszKernel d α x y = if x = y then ⊤ else ENNReal.ofReal (‖x - y‖ ^ (α - (d : ℝ))) := by rfl

/-- Exact radial representation `rieszKernel d α x y = rieszRadialProfile d α (nndist x y)`. -/
theorem rieszKernel_eq_rieszRadialProfile (d : ℕ) (α : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    rieszKernel d α x y = rieszRadialProfile d α (nndist x y) := by
  by_cases hxy : x = y
  · subst hxy; simp
  · have hnn : nndist x y ≠ 0 := mt nndist_eq_zero.mp hxy
    simp [hxy, hnn, dist_eq_norm]

/-- Joint measurability of `rieszKernel d α` on the product space of `EuclideanSpace ℝ (Fin d)`. -/
theorem measurable_uncurry_rieszKernel (d : ℕ) (α : ℝ) :
    Measurable (Function.uncurry (rieszKernel d α)) := by
  have heq : Function.uncurry (rieszKernel d α) =
      fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        rieszRadialProfile d α (nndist p.1 p.2) := by
    ext ⟨x, y⟩; exact rieszKernel_eq_rieszRadialProfile d α x y
  rw [heq]
  exact (measurable_rieszRadialProfile d α).comp continuous_nndist.measurable

/-- Tail bound `rieszRadialProfile d α t ≤ 1` for `t > 1` whenever `α ≤ d`. -/
theorem rieszRadialProfile_le_one_of_one_lt {d : ℕ} {α : ℝ} (hαd : α ≤ (d : ℝ)) {t : ℝ≥0}
    (ht : 1 < t) : rieszRadialProfile d α t ≤ 1 := by
  have ht0 : t ≠ 0 := (zero_lt_one.trans ht).ne'
  simp only [rieszRadialProfile_apply, ht0, ↓reduceIte]
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast ht.le) (by linarith)

/-- Local radial integrability `∫_0^1 t^{α - d} t^{d - 1} dt < ∞` of `rieszRadialProfile d α`
whenever `1 ≤ d` and `0 < α`. -/
theorem rieszRadialProfile_lintegral_lt_top {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) :
    ∫⁻ t in Set.Ioo (0 : ℝ) 1,
      rieszRadialProfile d α (Real.toNNReal t) * ENNReal.ofReal (t ^ (d - 1)) < ⊤ := by
  have hcongr : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      rieszRadialProfile d α (Real.toNNReal t) * ENNReal.ofReal (t ^ (d - 1)) =
        ENNReal.ofReal (t ^ (α - 1)) := fun t ht ↦ by
    have ht_pos : 0 < t := ht.1
    have htnn0 : Real.toNNReal t ≠ 0 := (Real.toNNReal_pos.mpr ht_pos).ne'
    simp only [rieszRadialProfile_apply, htnn0, ↓reduceIte]
    rw [Real.coe_toNNReal t ht_pos.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg ht_pos.le _),
      ← Real.rpow_natCast t (d - 1), ← Real.rpow_add ht_pos, Nat.cast_sub hd, Nat.cast_one]
    congr 2; ring
  rw [setLIntegral_congr_fun measurableSet_Ioo hcongr]
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (α - 1)) (Set.Ioo (0 : ℝ) 1) := by
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
    linarith
  have hnn : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1), 0 ≤ t ^ (α - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact Real.rpow_nonneg ht.1.le _
  exact (hasFiniteIntegral_iff_ofReal hnn).mp hint.hasFiniteIntegral

/-- Intended-domain specialization to any measurable kernel `G` on a Borel set
`E ⊆ EuclideanSpace ℝ (Fin d)` dominated by a nonnegative multiple `C • rieszKernel d α` for
`1 ≤ d` and `0 < α < d` (covering Dirichlet Green functions of fractional Laplacians
`-(-\Delta)^{α / 2}` on open domains `D ⊆ ℝ^d`). -/
theorem vanishingBoundedIntegrableClass_and_compact_subset_of_le_rieszKernel {d : ℕ} (hd : 1 ≤ d)
    {α : ℝ} (hα : 0 < α) (hαd : α < (d : ℝ)) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : MeasurableSet E) {G : E → E → ℝ≥0∞} (hG : Measurable (Function.uncurry G))
    (C : ℝ≥0) (hGC : ∀ x y : E, G x y ≤ (C : ℝ≥0∞) * rieszKernel d α x y) :
    vanishingBoundedIntegrableClass E ⊆
        uniformIntegrableClass G (Measure.comap Subtype.val volume) ∧
      compactOperatorClass G (Measure.comap Subtype.val volume) ⊆
        uniformIntegrableClass G (Measure.comap Subtype.val volume) := by
  let c : ℝ≥0 := max C 1
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  let φ : ℝ≥0 → ℝ≥0∞ := fun t ↦ (c : ℝ≥0∞) * rieszRadialProfile d α t
  have hφ_meas : Measurable φ := (measurable_rieszRadialProfile d α).const_mul _
  refine vanishingBoundedIntegrableClass_subset_and_compact_subset_uniformIntegrableClass
    hd hE hG hφ_meas (fun x y ↦ ?_) hc_pos zero_lt_one (fun t ht ↦ ?_) ?_
  · calc G x y ≤ (C : ℝ≥0∞) * rieszKernel d α x y := hGC x y
      _ ≤ (c : ℝ≥0∞) * rieszKernel d α x y :=
          mul_le_mul' (ENNReal.coe_le_coe.mpr (le_max_left C 1)) le_rfl
      _ = φ (nndist (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d))) := by
          rw [rieszKernel_eq_rieszRadialProfile]
  · calc φ t = (c : ℝ≥0∞) * rieszRadialProfile d α t := rfl
      _ ≤ (c : ℝ≥0∞) * 1 := mul_le_mul' le_rfl (rieszRadialProfile_le_one_of_one_lt hαd.le ht)
      _ = (c : ℝ≥0∞) := mul_one _
  · have hmul : ∀ t : ℝ, φ (Real.toNNReal t) * ENNReal.ofReal (t ^ (d - 1)) =
        (c : ℝ≥0∞) * (rieszRadialProfile d α (Real.toNNReal t) *
          ENNReal.ofReal (t ^ (d - 1))) := fun _ ↦ mul_assoc _ _ _
    simp_rw [hmul]
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (rieszRadialProfile_lintegral_lt_top hd hα)

/-- Direct specialization to the Riesz potential kernel `rieszKernel d α` restricted to any Borel
set `E ⊆ EuclideanSpace ℝ (Fin d)` with `1 ≤ d` and `0 < α < d`. -/
theorem vanishingBoundedIntegrableClass_and_compact_subset_rieszKernel {d : ℕ} (hd : 1 ≤ d)
    {α : ℝ} (hα : 0 < α) (hαd : α < (d : ℝ)) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : MeasurableSet E) :
    vanishingBoundedIntegrableClass E ⊆
        uniformIntegrableClass (fun x y : E ↦ rieszKernel d α x y)
          (Measure.comap Subtype.val volume) ∧
      compactOperatorClass (fun x y : E ↦ rieszKernel d α x y)
          (Measure.comap Subtype.val volume) ⊆
        uniformIntegrableClass (fun x y : E ↦ rieszKernel d α x y)
          (Measure.comap Subtype.val volume) := by
  have hG : Measurable (Function.uncurry fun x y : E ↦ rieszKernel d α x y) :=
    (measurable_uncurry_rieszKernel d α).comp
      (measurable_subtype_coe.prodMap measurable_subtype_coe)
  exact vanishingBoundedIntegrableClass_and_compact_subset_of_le_rieszKernel
    (G := fun x y : E ↦ rieszKernel d α x y) hd hα hαd hE hG 1 fun x y ↦ by
      rw [ENNReal.coe_one, one_mul]
end RieszKernelSpecialization
end Papers.arxiv_2201_09080
