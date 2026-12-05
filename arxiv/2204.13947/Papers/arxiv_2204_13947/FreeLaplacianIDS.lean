module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kaito Kawaai, Yugo Maruyama, and Fumihiko Nakano, "Limiting distribution of extremal eigenvalues of
d-dimensional random Schrödinger operator", arXiv:2204.13947, https://arxiv.org/abs/2204.13947
(published in Rev. Math. Phys. 35(2), 2023, 2250041, DOI: 10.1142/S0129055X22500416). Original
paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Matrix.HoffmanWielandt
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf

/-!
# Free Discrete Laplacian Integrated Density of States and Perturbation Stability

This module constructs the limiting integrated density of states (IDS) probability measure of the
`d`-dimensional free discrete Laplacian, diagonalizes the 1D path adjacency matrix and the
`d`-dimensional finite-box grid adjacency matrix explicitly via discrete sine Fourier modes, proves
weak convergence of the finite-volume free Laplacian empirical spectral measures to the limiting
IDS, and establishes Frobenius (Hoffman–Wielandt) perturbation stability of weak spectral
convergence together with asymptotic vanishing of the normalized mean square of decaying
potentials.

## Main declarations

* `unitCubeMeasure`: uniform Lebesgue probability measure on `[0, 1]^d`.
* `freeDispersion`: dispersion relation `θ ↦ ∑ i, 2 cos(π θ_i)` on `ℝ^d`.
* `freeLaplacianIDS`: pushforward probability measure of `unitCubeMeasure d`
  along `freeDispersion d`.
* `freeLaplacianIDS_ae_mem_Icc`,
  `support_freeLaplacianIDS_subset`,
  `support_freeLaplacianIDS_eq`: concentration and topological support
  `[-2d, 2d]` of `freeLaplacianIDS d`.
* `pathAdj`, `pathEigvec`,
  `pathAdj_mulVec_pathEigvec`, `sum_pathEigvec_mul_pathEigvec`:
  1D path adjacency matrix and its orthonormal sine eigenbasis.
* `gridAdj`, `gridEigvec`,
  `charpoly_gridAdj`, `spectralMeasure_gridAdj`,
  `tendsto_spectralMeasure_gridAdj`: `d`-dimensional grid adjacency matrix, its
  characteristic polynomial and empirical spectral measure, and weak convergence to
  `freeLaplacianIDS d`.
* `tendsto_spectralMeasure_iff_of_frobenius_div_card_tendsto_zero`: weak spectral
  convergence invariance under perturbations with asymptotically vanishing normalized squared
  Frobenius norm.
* `tendsto_avg_sq_decaying_potential`: Cesàro mean-square vanishing of decaying
  bounds `(K / (1 + ‖n‖)^α)^2` over `[-L, L]^d`.

## Source correspondence

* Free Laplacian IDS `μ^0`, support `[-2d, 2d]`, and weak limit `μ_L^0 →^w μ^0`: Section 1,
  `main.tex` lines 287–305.
* Bounded-potential truncation and decaying-potential perturbation input to Theorem 1: Section 1,
  `main.tex` lines 306–341, and Section 2, `main.tex` lines 913–1092.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2204_13947

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix Matrix.Norms.Frobenius NNReal Real Topology

/-! ### 1. Free Laplacian limiting IDS measure -/

/-- The uniform Lebesgue measure restricted to the unit cube `[0, 1]^d` in `Fin d → ℝ`, defined as
the product of `volume.restrict (Icc 0 1)`. -/
def unitCubeMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d ↦ volume.restrict (Icc (0 : ℝ) 1)

theorem unitCubeMeasure_def (d : ℕ) :
    unitCubeMeasure d = Measure.pi fun _ : Fin d ↦ volume.restrict (Icc (0 : ℝ) 1) :=
  rfl

/-- `unitCubeMeasure d` coincides with standard Lebesgue `volume` on `Fin d → ℝ` restricted to the
unit cube `[0, 1]^d`. -/
theorem unitCubeMeasure_eq_restrict (d : ℕ) :
    unitCubeMeasure d =
      (volume : Measure (Fin d → ℝ)).restrict (univ.pi fun _ : Fin d ↦ Icc (0 : ℝ) 1) := by
  rw [unitCubeMeasure_def, MeasureTheory.volume_pi, Measure.restrict_pi_pi]

/-- The restricted Lebesgue measure `unitCubeMeasure d` on `[0, 1]^d` is a probability measure. -/
instance instIsProbabilityMeasureUnitCubeMeasure (d : ℕ) :
    IsProbabilityMeasure (unitCubeMeasure d) := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    simp
  rw [unitCubeMeasure_def]
  infer_instance

/-- The free discrete Laplacian dispersion relation `θ ↦ ∑ i, 2 * cos (π * θ i)` on `Fin d → ℝ`. -/
def freeDispersion (d : ℕ) (θ : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, 2 * Real.cos (π * θ i)

@[simp]
theorem freeDispersion_apply (d : ℕ) (θ : Fin d → ℝ) :
    freeDispersion d θ = ∑ i : Fin d, 2 * Real.cos (π * θ i) :=
  rfl

/-- `freeDispersion d` is continuous on `Fin d → ℝ`. -/
@[fun_prop]
theorem continuous_freeDispersion (d : ℕ) : Continuous (freeDispersion d) := by
  unfold freeDispersion
  fun_prop

/-- `freeDispersion d` is Borel measurable on `Fin d → ℝ`. -/
@[fun_prop]
theorem measurable_freeDispersion (d : ℕ) : Measurable (freeDispersion d) :=
  (continuous_freeDispersion d).measurable

/-- The limiting integrated density of states (IDS) probability measure of the `d`-dimensional free
discrete Laplacian, defined as the pushforward of `unitCubeMeasure d` under `freeDispersion d`. -/
def freeLaplacianIDS (d : ℕ) : ProbabilityMeasure ℝ :=
  ProbabilityMeasure.map ⟨unitCubeMeasure d, inferInstance⟩ (freeDispersion d)

theorem freeLaplacianIDS_def (d : ℕ) :
    freeLaplacianIDS d =
      ProbabilityMeasure.map ⟨unitCubeMeasure d, inferInstance⟩ (freeDispersion d) :=
  rfl

@[simp]
theorem freeLaplacianIDS_toMeasure (d : ℕ) :
    (freeLaplacianIDS d : Measure ℝ) = (unitCubeMeasure d).map (freeDispersion d) :=
  rfl

/-- Every value of `freeDispersion d` lies in the spectral band `[-2d, 2d]`. -/
theorem freeDispersion_mem_Icc (d : ℕ) (θ : Fin d → ℝ) :
    freeDispersion d θ ∈ Icc (-(2 * (d : ℝ))) (2 * (d : ℝ)) := by
  rw [mem_Icc, freeDispersion_apply]
  constructor
  · calc
      -(2 * (d : ℝ)) = ∑ _i : Fin d, (-2 : ℝ) := by simp [mul_comm]
      _ ≤ ∑ i : Fin d, 2 * Real.cos (π * θ i) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        linarith [Real.neg_one_le_cos (π * θ i)]
  · calc
      ∑ i : Fin d, 2 * Real.cos (π * θ i) ≤ ∑ _i : Fin d, (2 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        linarith [Real.cos_le_one (π * θ i)]
      _ = 2 * (d : ℝ) := by simp [mul_comm]

/-- Almost every point with respect to `freeLaplacianIDS d` lies in `[-2d, 2d]`. -/
theorem freeLaplacianIDS_ae_mem_Icc (d : ℕ) :
    ∀ᵐ x ∂(freeLaplacianIDS d : Measure ℝ), x ∈ Icc (-(2 * (d : ℝ))) (2 * (d : ℝ)) := by
  rw [freeLaplacianIDS_toMeasure]
  exact (ae_map_iff (measurable_freeDispersion d).aemeasurable measurableSet_Icc).2
    (Eventually.of_forall (freeDispersion_mem_Icc d))

/-- The topological support of `freeLaplacianIDS d` is contained in `[-2d, 2d]`. -/
theorem support_freeLaplacianIDS_subset (d : ℕ) :
    (freeLaplacianIDS d : Measure ℝ).support ⊆ Icc (-(2 * (d : ℝ))) (2 * (d : ℝ)) :=
  Measure.support_subset_of_isClosed isClosed_Icc (freeLaplacianIDS_ae_mem_Icc d)

private lemma exists_mem_Ioo_freeDispersion_eq {d : ℕ} {y : ℝ}
    (hy : y ∈ Ioo (-(2 * (d : ℝ))) (2 * (d : ℝ))) :
    ∃ θ : Fin d → ℝ, (∀ i, θ i ∈ Ioo (0 : ℝ) 1) ∧ freeDispersion d θ = y := by
  let g : ℝ → ℝ := fun t ↦ freeDispersion d (fun _ ↦ t)
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    (continuous_freeDispersion d).comp_continuousOn
      ((continuous_pi fun _ ↦ continuous_id).continuousOn)
  have hg0 : g 0 = 2 * (d : ℝ) := by simp [g, freeDispersion, mul_comm]
  have hg1 : g 1 = -(2 * (d : ℝ)) := by simp [g, freeDispersion, mul_comm]
  have hy' : y ∈ Ioo (g 1) (g 0) := by rwa [hg1, hg0]
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Ioo' (zero_le_one' ℝ) hg_cont hy'
  exact ⟨fun _ ↦ t, fun _ ↦ ht, hgt⟩

/-- For `d ≥ 1`, the topological support of `freeLaplacianIDS d` is the entire band `[-2d, 2d]`. -/
theorem support_freeLaplacianIDS_eq {d : ℕ} (hd : 1 ≤ d) :
    (freeLaplacianIDS d : Measure ℝ).support = Icc (-(2 * (d : ℝ))) (2 * (d : ℝ)) := by
  refine Subset.antisymm (support_freeLaplacianIDS_subset d) ?_
  have hne : (-(2 * (d : ℝ))) ≠ 2 * (d : ℝ) := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    linarith
  rw [← closure_Ioo hne]
  refine Measure.isClosed_support.closure_subset_iff.mpr fun y hy ↦ ?_
  rw [(nhds_basis_opens y).mem_measureSupport]
  rintro U ⟨hyU, hUopen⟩
  obtain ⟨θ, hθ, rfl⟩ := exists_mem_Ioo_freeDispersion_eq hy
  have hpre_open : IsOpen (freeDispersion d ⁻¹' U ∩ univ.pi fun _ : Fin d ↦ Ioo (0 : ℝ) 1) :=
    (hUopen.preimage (continuous_freeDispersion d)).inter
      (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo)
  have hθ_mem : θ ∈ freeDispersion d ⁻¹' U ∩ univ.pi fun _ : Fin d ↦ Ioo (0 : ℝ) 1 :=
    ⟨hyU, fun i _ ↦ hθ i⟩
  rw [Metric.isOpen_iff] at hpre_open
  obtain ⟨r, hr, hball⟩ := hpre_open θ hθ_mem
  rw [freeLaplacianIDS_toMeasure, Measure.map_apply (measurable_freeDispersion d)
    hUopen.measurableSet]
  have hsub : (univ.pi fun i : Fin d ↦ Ioo (θ i - r / 2) (θ i + r / 2)) ⊆
      freeDispersion d ⁻¹' U ∩ univ.pi fun _ : Fin d ↦ Icc (0 : ℝ) 1 := by
    intro φ hφ
    have hdist : dist φ θ < r := by
      refine lt_of_le_of_lt ((dist_pi_le_iff (by positivity : 0 ≤ r / 2)).2 fun i ↦ ?_)
        (half_lt_self hr)
      have hi := hφ i (mem_univ i)
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
    have hmem := hball (Metric.mem_ball.mpr hdist)
    exact ⟨hmem.1, fun i hi ↦ Ioo_subset_Icc_self (hmem.2 i hi)⟩
  calc
    0 < ∏ i : Fin d, volume (Ioo (θ i - r / 2) (θ i + r / 2)) := by
      rw [pos_iff_ne_zero, Finset.prod_ne_zero_iff]
      intro i _
      rw [Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    _ = (volume : Measure (Fin d → ℝ))
          (univ.pi fun i : Fin d ↦ Ioo (θ i - r / 2) (θ i + r / 2)) := by
      rw [MeasureTheory.volume_pi_pi]
    _ ≤ (volume : Measure (Fin d → ℝ))
          (freeDispersion d ⁻¹' U ∩ univ.pi fun _ : Fin d ↦ Icc (0 : ℝ) 1) :=
      measure_mono hsub
    _ = unitCubeMeasure d (freeDispersion d ⁻¹' U) := by
      rw [unitCubeMeasure_eq_restrict,
        Measure.restrict_apply (hUopen.measurableSet.preimage (measurable_freeDispersion d))]

/-! ### 2. Exact diagonalization of the 1D path adjacency matrix -/

/-- The `N × N` adjacency matrix of the 1D discrete path graph on `Fin N`, with entry `1` for
nearest neighbors `|i - j| = 1` and `0` otherwise. -/
def pathAdj (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 else 0

@[simp]
theorem pathAdj_apply (N : ℕ) (i j : Fin N) :
    pathAdj N i j = if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 else 0 :=
  rfl

/-- `pathAdj N` is symmetric (hence Hermitian over `ℝ`). -/
theorem isHermitian_pathAdj (N : ℕ) : (pathAdj N).IsHermitian := by
  ext i j
  simp [pathAdj_apply, or_comm]

/-- The `k`-th normalized discrete sine eigenvector of `pathAdj N`,
`j ↦ √(2 / (N + 1)) * sin (π (k + 1) (j + 1) / (N + 1))`. -/
def pathEigvec (N : ℕ) (k : Fin N) (j : Fin N) : ℝ :=
  √(2 / ((N : ℝ) + 1)) * Real.sin (π * ((k.1 : ℝ) + 1) * ((j.1 : ℝ) + 1) / ((N : ℝ) + 1))

@[simp]
theorem pathEigvec_apply (N : ℕ) (k j : Fin N) :
    pathEigvec N k j =
      √(2 / ((N : ℝ) + 1)) * Real.sin (π * ((k.1 : ℝ) + 1) * ((j.1 : ℝ) + 1) / ((N : ℝ) + 1)) :=
  rfl

/-- `pathEigvec N k` is an eigenvector of `pathAdj N` with eigenvalue
`2 * cos (π (k + 1) / (N + 1))`. -/
theorem pathAdj_mulVec_pathEigvec (N : ℕ) (k : Fin N) :
    pathAdj N *ᵥ pathEigvec N k =
      (2 * Real.cos (π * ((k.1 : ℝ) + 1) / ((N : ℝ) + 1))) • pathEigvec N k := by
  ext i
  rw [Matrix.mulVec_apply_eq_sum, Pi.smul_apply, smul_eq_mul]
  set θ : ℝ := π * ((k.1 : ℝ) + 1) / ((N : ℝ) + 1)
  set c : ℝ := √(2 / ((N : ℝ) + 1))
  have hvec (j : Fin N) : pathEigvec N k j = c * Real.sin (((j.1 : ℝ) + 1) * θ) := by
    simp only [pathEigvec_apply, c, θ]
    congr 2
    ring
  have htrig : Real.sin ((i.1 : ℝ) * θ) + Real.sin (((i.1 : ℝ) + 2) * θ) =
      2 * Real.cos θ * Real.sin (((i.1 : ℝ) + 1) * θ) := by
    have h1 : (i.1 : ℝ) * θ = ((i.1 : ℝ) + 1) * θ - θ := by ring
    have h2 : ((i.1 : ℝ) + 2) * θ = ((i.1 : ℝ) + 1) * θ + θ := by ring
    rw [h1, h2, Real.sin_sub, Real.sin_add]
    ring
  have hsin0 : Real.sin ((0 : ℝ) * θ) = 0 := by simp
  have hsinN : Real.sin (((N : ℝ) + 1) * θ) = 0 := by
    have hN0 : ((N : ℝ) + 1) ≠ 0 := by positivity
    have hθN : ((N : ℝ) + 1) * θ = ((k.1 + 1 : ℕ) : ℝ) * π := by
      simp only [θ, Nat.cast_add, Nat.cast_one]
      field_simp [hN0]
    rw [hθN, Real.sin_nat_mul_pi]
  have hsplit : ∑ j : Fin N, pathAdj N i j * pathEigvec N k j =
      (∑ j : Fin N, if j.1 + 1 = i.1 then pathEigvec N k j else 0) +
      (∑ j : Fin N, if i.1 + 1 = j.1 then pathEigvec N k j else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pathAdj_apply]
    by_cases h1 : j.1 + 1 = i.1
    · have h2 : ¬(i.1 + 1 = j.1) := by omega
      simp [h1, h2]
    · by_cases h2 : i.1 + 1 = j.1 <;> simp [h1, h2]
  have hleft : (∑ j : Fin N, if j.1 + 1 = i.1 then pathEigvec N k j else 0) =
      c * Real.sin ((i.1 : ℝ) * θ) := by
    rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
    · rw [Finset.sum_eq_zero, hi0, Nat.cast_zero, hsin0, mul_zero]
      intro j _
      have : j.1 + 1 ≠ i.1 := by omega
      simp [this]
    · let j₀ : Fin N := ⟨i.1 - 1, by omega⟩
      rw [Finset.sum_eq_single j₀]
      · have hj₀ : j₀.1 + 1 = i.1 := by simp [j₀]; omega
        simp only [hj₀, ↓reduceIte, hvec j₀]
        have hcast : (j₀.1 : ℝ) + 1 = (i.1 : ℝ) := by exact_mod_cast hj₀
        rw [hcast]
      · intro j _ hj
        have : j.1 + 1 ≠ i.1 := fun h ↦ hj (Fin.ext (by simp [j₀]; omega))
        simp [this]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ j₀))
  have hright : (∑ j : Fin N, if i.1 + 1 = j.1 then pathEigvec N k j else 0) =
      c * Real.sin (((i.1 : ℝ) + 2) * θ) := by
    by_cases hiN : i.1 + 1 < N
    · let j₁ : Fin N := ⟨i.1 + 1, hiN⟩
      rw [Finset.sum_eq_single j₁]
      · have hj₁ : i.1 + 1 = j₁.1 := rfl
        simp only [hj₁, ↓reduceIte, hvec j₁]
        have hcast : (j₁.1 : ℝ) + 1 = (i.1 : ℝ) + 2 := by
          simp [j₁]
          ring
        rw [hcast]
      · intro j _ hj
        have : i.1 + 1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
        simp [this]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ j₁))
    · have hi_eq : i.1 + 1 = N := by omega
      rw [Finset.sum_eq_zero]
      · have hcast : (i.1 : ℝ) + 2 = (N : ℝ) + 1 := by
          have : (i.1 : ℝ) + 1 = N := by exact_mod_cast hi_eq
          linarith
        rw [hcast, hsinN, mul_zero]
      · intro j _
        have : i.1 + 1 ≠ j.1 := by omega
        simp [this]
  rw [hsplit, hleft, hright, hvec i]
  calc
    c * Real.sin ((i.1 : ℝ) * θ) + c * Real.sin (((i.1 : ℝ) + 2) * θ)
      = c * (Real.sin ((i.1 : ℝ) * θ) + Real.sin (((i.1 : ℝ) + 2) * θ)) := by ring
    _ = c * (2 * Real.cos θ * Real.sin (((i.1 : ℝ) + 1) * θ)) := by rw [htrig]
    _ = 2 * Real.cos θ * (c * Real.sin (((i.1 : ℝ) + 1) * θ)) := by ring

private lemma sum_cos_int_mul_pi_div_eq {N : ℕ} {m : ℤ} (hm0 : m ≠ 0)
    (hm_bound : |m| < 2 * ((N : ℤ) + 1)) :
    ∑ j : Fin N, Real.cos (((j.1 : ℝ) + 1) * ((m : ℝ) * π / ((N : ℝ) + 1))) =
      if Even m then -1 else 0 := by
  set α : ℝ := (m : ℝ) * π / ((N : ℝ) + 1)
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hsin_ne : Real.sin (α / 2) ≠ 0 := by
    have hα_half : |α / 2| < π := by
      have hm_real : |(m : ℝ)| < 2 * ((N : ℝ) + 1) := by exact_mod_cast hm_bound
      have hden_pos : 0 < 2 * ((N : ℝ) + 1) := by positivity
      have hα2 : α / 2 = (m : ℝ) * π / (2 * ((N : ℝ) + 1)) := by
        simp only [α, div_div, mul_comm ((N : ℝ) + 1) 2]
      have h1 : |α / 2| = |(m : ℝ)| * π / (2 * ((N : ℝ) + 1)) := by
        rw [hα2, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hden_pos]
      rw [h1, div_lt_iff₀ hden_pos]
      nlinarith [Real.pi_pos]
    have hα_ne : α / 2 ≠ 0 := by
      have hm_cast : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm0
      exact div_ne_zero (div_ne_zero (mul_ne_zero hm_cast Real.pi_ne_zero) hNpos.ne') two_ne_zero
    rcases lt_or_gt_of_ne hα_ne with hlt | hgt
    · have hpos : 0 < -(α / 2) := neg_pos.mpr hlt
      have hlt_pi : -(α / 2) < π := neg_lt.mp (abs_lt.mp hα_half).1
      have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hpos hlt_pi
      rw [Real.sin_neg] at hsin_pos
      linarith
    · exact (Real.sin_pos_of_pos_of_lt_pi hgt (abs_lt.mp hα_half).2).ne'
  have hsum_range :
      ∑ j : Fin N, Real.cos (((j.1 : ℝ) + 1) * α) =
        (∑ r ∈ Finset.range (N + 1), Real.cos (α * (r : ℝ) + 0)) - 1 := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, add_zero, Real.cos_zero, add_sub_cancel_right]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    ring_nf
  have hdirichlet := Real.sin_mul_sum_cos (N + 1) α 0
  have hprod : ((N + 1 : ℕ) : ℝ) * α = (m : ℝ) * π := by
    simp only [α, Nat.cast_add, Nat.cast_one]
    field_simp [hNpos.ne']
  have htrig_id :
      Real.sin (((N + 1 : ℕ) : ℝ) * α / 2) *
          Real.cos ((((N + 1 : ℕ) : ℝ) - 1) * α / 2 + 0) =
        (Real.sin ((m : ℝ) * π - α / 2) + Real.sin (α / 2)) / 2 := by
    have h1 : (((N + 1 : ℕ) : ℝ) - 1) * α / 2 + 0 = ((m : ℝ) * π - α) / 2 := by
      linarith [hprod]
    have h2 : ((N + 1 : ℕ) : ℝ) * α / 2 = (m : ℝ) * π / 2 := by
      linarith [hprod]
    rw [h1, h2]
    have hs := Real.sin_add ((m : ℝ) * π / 2) (((m : ℝ) * π - α) / 2)
    have hd := Real.sin_sub ((m : ℝ) * π / 2) (((m : ℝ) * π - α) / 2)
    have ha1 : (m : ℝ) * π / 2 + ((m : ℝ) * π - α) / 2 = (m : ℝ) * π - α / 2 := by ring
    have ha2 : (m : ℝ) * π / 2 - ((m : ℝ) * π - α) / 2 = α / 2 := by ring
    rw [ha1] at hs
    rw [ha2] at hd
    linarith
  rw [htrig_id, Real.sin_int_mul_pi_sub] at hdirichlet
  rw [hsum_range]
  by_cases heven : Even m
  · simp only [heven, ↓reduceIte]
    obtain ⟨q, rfl⟩ := heven
    have hpow : (-1 : ℝ) ^ (q + q) = 1 := by
      rw [← two_mul, zpow_mul]
      norm_num
    rw [hpow, one_mul, neg_add_cancel, zero_div] at hdirichlet
    have h0 : ∑ i ∈ Finset.range (N + 1), Real.cos (α * (i : ℝ) + 0) = 0 :=
      (mul_eq_zero.mp hdirichlet).resolve_left hsin_ne
    linarith
  · simp only [heven, ↓reduceIte]
    obtain ⟨q, rfl⟩ := Int.not_even_iff_odd.mp heven
    have hpow : (-1 : ℝ) ^ (2 * q + 1) = -1 := by
      rw [zpow_add₀ (by norm_num), zpow_mul]
      norm_num
    rw [hpow, neg_one_mul, neg_neg] at hdirichlet
    have hrhs : (Real.sin (α / 2) + Real.sin (α / 2)) / 2 = Real.sin (α / 2) * 1 := by ring
    rw [hrhs] at hdirichlet
    have h1 : ∑ i ∈ Finset.range (N + 1), Real.cos (α * (i : ℝ) + 0) = 1 :=
      mul_left_cancel₀ hsin_ne hdirichlet
    linarith

/-- The discrete sine modes `pathEigvec N k` form an orthonormal family in `ℝ^N`. -/
theorem sum_pathEigvec_mul_pathEigvec (N : ℕ) (k l : Fin N) :
    ∑ j : Fin N, pathEigvec N k j * pathEigvec N l j = if k = l then 1 else 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hc_sq : √(2 / ((N : ℝ) + 1)) * √(2 / ((N : ℝ) + 1)) = 2 / ((N : ℝ) + 1) :=
    Real.mul_self_sqrt (by positivity)
  let m_minus : ℤ := (k.1 : ℤ) - (l.1 : ℤ)
  let m_plus : ℤ := (k.1 : ℤ) + (l.1 : ℤ) + 2
  have hterm (j : Fin N) :
      pathEigvec N k j * pathEigvec N l j =
        (1 / ((N : ℝ) + 1)) *
          (Real.cos (((j.1 : ℝ) + 1) * ((m_minus : ℝ) * π / ((N : ℝ) + 1))) -
            Real.cos (((j.1 : ℝ) + 1) * ((m_plus : ℝ) * π / ((N : ℝ) + 1)))) := by
    simp only [pathEigvec_apply]
    set a : ℝ := π * ((k.1 : ℝ) + 1) * ((j.1 : ℝ) + 1) / ((N : ℝ) + 1)
    set b : ℝ := π * ((l.1 : ℝ) + 1) * ((j.1 : ℝ) + 1) / ((N : ℝ) + 1)
    have hprod_sin : 2 * (Real.sin a * Real.sin b) = Real.cos (a - b) - Real.cos (a + b) := by
      rw [Real.cos_sub, Real.cos_add]
      ring
    have hab_sub : a - b = ((j.1 : ℝ) + 1) * ((m_minus : ℝ) * π / ((N : ℝ) + 1)) := by
      simp only [a, b, m_minus, Int.cast_sub, Int.cast_natCast]
      ring
    have hab_add : a + b = ((j.1 : ℝ) + 1) * ((m_plus : ℝ) * π / ((N : ℝ) + 1)) := by
      simp only [a, b, m_plus, Int.cast_add, Int.cast_natCast, Int.cast_ofNat]
      ring
    calc
      (√(2 / ((N : ℝ) + 1)) * Real.sin a) * (√(2 / ((N : ℝ) + 1)) * Real.sin b)
        = (√(2 / ((N : ℝ) + 1)) * √(2 / ((N : ℝ) + 1))) * (Real.sin a * Real.sin b) := by ring
      _ = (2 / ((N : ℝ) + 1)) * (Real.sin a * Real.sin b) := by rw [hc_sq]
      _ = (1 / ((N : ℝ) + 1)) * (2 * (Real.sin a * Real.sin b)) := by ring
      _ = (1 / ((N : ℝ) + 1)) * (Real.cos (a - b) - Real.cos (a + b)) := by rw [hprod_sin]
      _ = _ := by rw [hab_sub, hab_add]
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hm_plus_ne : m_plus ≠ 0 := by omega
  have hm_plus_bound : |m_plus| < 2 * ((N : ℤ) + 1) := by
    rw [abs_of_pos (by omega : 0 < m_plus)]
    have hk : k.1 < N := k.2
    have hl : l.1 < N := l.2
    omega
  rw [sum_cos_int_mul_pi_div_eq hm_plus_ne hm_plus_bound]
  by_cases hkl : k = l
  · subst hkl
    have hm0 : m_minus = 0 := by simp [m_minus]
    have heven_plus : Even m_plus := ⟨(k.1 : ℤ) + 1, by simp [m_plus]; ring⟩
    simp only [↓reduceIte, hm0, heven_plus, Int.cast_zero, zero_mul, zero_div, mul_zero,
      Real.cos_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      sub_neg_eq_add]
    field_simp [hNpos.ne']
  · have hm_minus_ne : m_minus ≠ 0 := by
      intro h0
      apply hkl
      ext
      omega
    have hm_minus_bound : |m_minus| < 2 * ((N : ℤ) + 1) := by
      rw [abs_lt]
      have hk : k.1 < N := k.2
      have hl : l.1 < N := l.2
      omega
    rw [sum_cos_int_mul_pi_div_eq hm_minus_ne hm_minus_bound]
    have hparity : Even m_minus ↔ Even m_plus := by
      have hdiff : m_plus - m_minus = 2 * ((l.1 : ℤ) + 1) := by
        simp only [m_plus, m_minus]
        ring
      have heven_diff : Even (m_plus - m_minus) := ⟨(l.1 : ℤ) + 1, by linarith⟩
      exact ⟨fun h ↦ by simpa using heven_diff.add h,
        fun h ↦ by simpa [sub_sub_cancel] using h.sub heven_diff⟩
    by_cases he : Even m_minus
    · have hep : Even m_plus := hparity.mp he
      simp [hkl, he, hep]
    · have hep : ¬Even m_plus := mt hparity.mpr he
      simp [hkl, he, hep]

/-! ### 3. Exact diagonalization of the `d`-dimensional grid adjacency matrix -/

/-- The adjacency matrix of the `d`-dimensional grid `(Fin N)^d`, with entry `1` when the `ℓ¹`
lattice distance `∑ i, |(x i : ℤ) - (y i : ℤ)|` equals `1`, and `0` otherwise. -/
def gridAdj (d N : ℕ) : Matrix (Fin d → Fin N) (Fin d → Fin N) ℝ :=
  Matrix.of fun x y ↦ if (∑ i : Fin d, Int.natAbs ((x i : ℤ) - (y i : ℤ))) = 1 then 1 else 0

@[simp]
theorem gridAdj_apply (d N : ℕ) (x y : Fin d → Fin N) :
    gridAdj d N x y = if (∑ i : Fin d, Int.natAbs ((x i : ℤ) - (y i : ℤ))) = 1 then 1 else 0 :=
  rfl

/-- `gridAdj d N` is symmetric (hence Hermitian over `ℝ`). -/
theorem isHermitian_gridAdj (d N : ℕ) : (gridAdj d N).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, star_trivial, gridAdj_apply]
  have hcomm : (∑ i : Fin d, Int.natAbs ((y i : ℤ) - (x i : ℤ))) =
      ∑ i : Fin d, Int.natAbs ((x i : ℤ) - (y i : ℤ)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Int.natAbs_neg, neg_sub]
  rw [hcomm]

/-- Product discrete sine eigenvector `x ↦ ∏ i, pathEigvec N (k i) (x i)` on `(Fin N)^d`. -/
def gridEigvec (d N : ℕ) (k x : Fin d → Fin N) : ℝ :=
  ∏ i : Fin d, pathEigvec N (k i) (x i)

@[simp]
theorem gridEigvec_apply (d N : ℕ) (k x : Fin d → Fin N) :
    gridEigvec d N k x = ∏ i : Fin d, pathEigvec N (k i) (x i) :=
  rfl

/-- Orthogonal eigenmatrix of `gridAdj d N` whose `k`-th column is `gridEigvec d N k`. -/
def gridEigMatrix (d N : ℕ) : Matrix (Fin d → Fin N) (Fin d → Fin N) ℝ :=
  Matrix.of fun x k ↦ gridEigvec d N k x

@[simp]
theorem gridEigMatrix_apply (d N : ℕ) (x k : Fin d → Fin N) :
    gridEigMatrix d N x k = gridEigvec d N k x :=
  rfl

/-- Eigenvalue `∑ i, 2 * cos (π (k_i + 1) / (N + 1))` of `gridAdj d N` at mode `k`. -/
def gridEigenvalue (d N : ℕ) (k : Fin d → Fin N) : ℝ :=
  ∑ i : Fin d, 2 * Real.cos (π * (((k i).1 : ℝ) + 1) / ((N : ℝ) + 1))

@[simp]
theorem gridEigenvalue_apply (d N : ℕ) (k : Fin d → Fin N) :
    gridEigenvalue d N k = ∑ i : Fin d, 2 * Real.cos (π * (((k i).1 : ℝ) + 1) / ((N : ℝ) + 1)) :=
  rfl

private lemma sum_nat_eq_one_iff {ι : Type*} [Fintype ι] (f : ι → ℕ) :
    ∑ i : ι, f i = 1 ↔ ∃ j : ι, f j = 1 ∧ ∀ i : ι, i ≠ j → f i = 0 := by
  classical
  constructor
  · intro hsum
    have hex : ∃ j : ι, f j ≠ 0 := by
      by_contra! hall
      simp [hall] at hsum
    obtain ⟨j, hj⟩ := hex
    refine ⟨j, ?_, ?_⟩
    · have hle : f j ≤ ∑ i : ι, f i :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      omega
    · intro i hij
      have hpair : f i + f j ≤ ∑ r : ι, f r := by
        simpa [Finset.sum_pair hij] using
          Finset.sum_le_sum_of_subset_of_nonneg (s := {i, j}) (Finset.subset_univ _)
            (fun _ _ _ ↦ Nat.zero_le _)
      omega
  · rintro ⟨j, hj1, hj0⟩
    rw [Finset.sum_eq_single j (fun i _ hij ↦ hj0 i hij)
      (fun h ↦ False.elim (h (Finset.mem_univ j)))]
    exact hj1

private lemma gridAdj_apply_eq_sum_pathAdj (d N : ℕ) (x y : Fin d → Fin N) :
    gridAdj d N x y =
      ∑ j : Fin d, pathAdj N (x j) (y j) * ∏ i ∈ Finset.univ.erase j,
        if x i = y i then (1 : ℝ) else 0 := by
  rw [gridAdj_apply]
  have h1 (i : Fin d) :
      Int.natAbs ((x i : ℤ) - (y i : ℤ)) = 1 ↔ (x i).1 + 1 = (y i).1 ∨ (y i).1 + 1 = (x i).1 := by
    omega
  have h0 (i : Fin d) : Int.natAbs ((x i : ℤ) - (y i : ℤ)) = 0 ↔ x i = y i := by
    rw [Int.natAbs_eq_zero, sub_eq_zero, Nat.cast_inj, Fin.ext_iff]
  by_cases hsum : (∑ i : Fin d, Int.natAbs ((x i : ℤ) - (y i : ℤ))) = 1
  · simp only [hsum, ↓reduceIte]
    obtain ⟨j₀, hj1, hj0⟩ := (sum_nat_eq_one_iff _).mp hsum
    symm
    rw [Finset.sum_eq_single j₀]
    · have hp : pathAdj N (x j₀) (y j₀) = 1 := by
        rw [pathAdj_apply]
        simp [(h1 j₀).mp hj1]
      have hprod : (∏ i ∈ Finset.univ.erase j₀, if x i = y i then (1 : ℝ) else 0) = 1 := by
        refine Finset.prod_eq_one fun i hi ↦ ?_
        have hij : i ≠ j₀ := Finset.ne_of_mem_erase hi
        simp [(h0 i).mp (hj0 i hij)]
      rw [hp, hprod, mul_one]
    · intro j _ hj_ne
      have hxj : x j = y j := (h0 j).mp (hj0 j hj_ne)
      have hp0 : pathAdj N (x j) (y j) = 0 := by
        rw [pathAdj_apply, hxj]
        simp
      rw [hp0, zero_mul]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ j₀))
  · simp only [hsum, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hp : (x j).1 + 1 = (y j).1 ∨ (y j).1 + 1 = (x j).1
    · have hex : ∃ i ∈ Finset.univ.erase j, x i ≠ y i := by
        by_contra! hall
        apply hsum
        refine (sum_nat_eq_one_iff _).mpr ⟨j, (h1 j).mpr hp, fun i hij ↦ ?_⟩
        exact (h0 i).mpr (hall i (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩))
      obtain ⟨i₀, hi₀_mem, hi₀_ne⟩ := hex
      have hprod0 : (∏ i ∈ Finset.univ.erase j, if x i = y i then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero hi₀_mem (by simp [hi₀_ne])
      rw [hprod0, mul_zero]
    · have hp0 : pathAdj N (x j) (y j) = 0 := by
        rw [pathAdj_apply]
        simp [hp]
      rw [hp0, zero_mul]

/-- `gridEigvec d N k` is an eigenvector of `gridAdj d N` with eigenvalue `gridEigenvalue d N k`. -/
theorem gridAdj_mulVec_gridEigvec (d N : ℕ) (k : Fin d → Fin N) :
    gridAdj d N *ᵥ gridEigvec d N k = gridEigenvalue d N k • gridEigvec d N k := by
  ext x
  rw [Matrix.mulVec_apply_eq_sum, Pi.smul_apply, smul_eq_mul, gridEigvec_apply,
    gridEigenvalue_apply]
  have hrow (y : Fin d → Fin N) :
      gridAdj d N x y * (∏ i : Fin d, pathEigvec N (k i) (y i)) =
        ∑ j : Fin d,
          (pathAdj N (x j) (y j) * ∏ i ∈ Finset.univ.erase j, if x i = y i then (1 : ℝ) else 0) *
            ∏ i : Fin d, pathEigvec N (k i) (y i) := by
    rw [gridAdj_apply_eq_sum_pathAdj, Finset.sum_mul]
  have hsum_row :
      ∑ y : Fin d → Fin N, gridAdj d N x y * gridEigvec d N k y =
        ∑ y : Fin d → Fin N, ∑ j : Fin d,
          (pathAdj N (x j) (y j) * ∏ i ∈ Finset.univ.erase j, if x i = y i then (1 : ℝ) else 0) *
            ∏ i : Fin d, pathEigvec N (k i) (y i) :=
    Finset.sum_congr rfl fun y _ ↦ by
      rw [gridEigvec_apply]
      exact hrow y
  rw [hsum_row, Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let g : Fin d → Fin N → ℝ := fun i yi ↦
    if i = j then pathAdj N (x i) yi * pathEigvec N (k i) yi
    else (if x i = yi then 1 else 0) * pathEigvec N (k i) yi
  have hterm (y : Fin d → Fin N) :
      (pathAdj N (x j) (y j) * ∏ i ∈ Finset.univ.erase j, if x i = y i then (1 : ℝ) else 0) *
          (∏ i : Fin d, pathEigvec N (k i) (y i)) =
        ∏ i : Fin d, g i (y i) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ g i (y i)) (Finset.mem_univ j)]
    have hgj : g j (y j) = pathAdj N (x j) (y j) * pathEigvec N (k j) (y j) := by
      simp [g]
    rw [hgj]
    have hprod_eq :
        (∏ i ∈ Finset.univ.erase j, if x i = y i then (1 : ℝ) else 0) *
            (∏ i ∈ Finset.univ.erase j, pathEigvec N (k i) (y i)) =
          ∏ i ∈ Finset.univ.erase j, g i (y i) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hij : i ≠ j := Finset.ne_of_mem_erase hi
      simp [g, hij]
    calc
      (pathAdj N (x j) (y j) * ∏ i ∈ Finset.univ.erase j, if x i = y i then (1 : ℝ) else 0) *
          (pathEigvec N (k j) (y j) * ∏ i ∈ Finset.univ.erase j, pathEigvec N (k i) (y i))
        = (pathAdj N (x j) (y j) * pathEigvec N (k j) (y j)) *
            ((∏ i ∈ Finset.univ.erase j, if x i = y i then (1 : ℝ) else 0) *
              ∏ i ∈ Finset.univ.erase j, pathEigvec N (k i) (y i)) := by ring
      _ = _ := by rw [hprod_eq]
  have hsum_term :
      ∑ y : Fin d → Fin N,
          (pathAdj N (x j) (y j) * ∏ i ∈ Finset.univ.erase j, if x i = y i then (1 : ℝ) else 0) *
            ∏ i : Fin d, pathEigvec N (k i) (y i) =
        ∏ i : Fin d, ∑ yi : Fin N, g i yi := by
    rw [Fintype.prod_sum g]
    exact Finset.sum_congr rfl fun y _ ↦ hterm y
  rw [hsum_term, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have h1d :
      ∑ yj : Fin N, g j yj =
        2 * Real.cos (π * (((k j).1 : ℝ) + 1) / ((N : ℝ) + 1)) * pathEigvec N (k j) (x j) := by
    simp only [g, ↓reduceIte]
    have hm := congr_fun (pathAdj_mulVec_pathEigvec N (k j)) (x j)
    rwa [Matrix.mulVec_apply_eq_sum, Pi.smul_apply, smul_eq_mul] at hm
  have hrest :
      ∏ i ∈ Finset.univ.erase j, ∑ yi : Fin N, g i yi =
        ∏ i ∈ Finset.univ.erase j, pathEigvec N (k i) (x i) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    simp [g, hij]
  rw [h1d, hrest, mul_assoc]

/-- The columns of `gridEigMatrix d N` are orthonormal:
`(gridEigMatrix d N)ᴴ * gridEigMatrix d N = 1`. -/
theorem conjTranspose_gridEigMatrix_mul_self (d N : ℕ) :
    (gridEigMatrix d N)ᴴ * gridEigMatrix d N = 1 := by
  ext k l
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, star_trivial, gridEigMatrix_apply, gridEigvec_apply]
  have hsum_prod :
      ∑ x : Fin d → Fin N,
          (∏ i : Fin d, pathEigvec N (k i) (x i)) * ∏ i : Fin d, pathEigvec N (l i) (x i) =
        ∏ i : Fin d, ∑ y : Fin N, pathEigvec N (k i) y * pathEigvec N (l i) y := by
    rw [Fintype.prod_sum (fun i y ↦ pathEigvec N (k i) y * pathEigvec N (l i) y)]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.prod_mul_distrib.symm
  rw [hsum_prod]
  simp_rw [sum_pathEigvec_mul_pathEigvec]
  by_cases hkl : k = l
  · subst hkl
    simp
  · simp only [hkl, ↓reduceIte]
    have hex : ∃ i : Fin d, k i ≠ l i := by
      by_contra! hall
      exact hkl (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-- `gridEigMatrix d N` is an orthogonal (unitary) matrix. -/
theorem gridEigMatrix_mul_conjTranspose_self (d N : ℕ) :
    gridEigMatrix d N * (gridEigMatrix d N)ᴴ = 1 :=
  mul_eq_one_comm.mp (conjTranspose_gridEigMatrix_mul_self d N)

/-- Matrix diagonalization identity `gridAdj d N * U = U * diagonal (gridEigenvalue d N)`. -/
theorem gridAdj_mul_gridEigMatrix (d N : ℕ) :
    gridAdj d N * gridEigMatrix d N =
      gridEigMatrix d N * Matrix.diagonal (gridEigenvalue d N) := by
  ext x k
  rw [Matrix.mul_diagonal, gridEigMatrix_apply]
  have hm := congr_fun (gridAdj_mulVec_gridEigvec d N k) x
  rw [Matrix.mulVec_apply_eq_sum, Pi.smul_apply, smul_eq_mul] at hm
  rw [Matrix.mul_apply]
  simpa [mul_comm] using hm

/-- Exact characteristic polynomial of `gridAdj d N`. -/
theorem charpoly_gridAdj (d N : ℕ) :
    (gridAdj d N).charpoly = (Matrix.diagonal (gridEigenvalue d N)).charpoly := by
  have hconj :
      gridEigMatrix d N * (Matrix.diagonal (gridEigenvalue d N) * (gridEigMatrix d N)ᴴ) =
        gridAdj d N := by
    rw [← Matrix.mul_assoc, ← gridAdj_mul_gridEigMatrix, Matrix.mul_assoc,
      gridEigMatrix_mul_conjTranspose_self, Matrix.mul_one]
  rw [← hconj, Matrix.charpoly_mul_comm, Matrix.mul_assoc, conjTranspose_gridEigMatrix_mul_self,
    Matrix.mul_one]

private lemma spectralMeasure_diagonal_real {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (v : κ → ℝ) :
    (Matrix.diagonal v).spectralMeasure (Matrix.isHermitian_diagonal v) =
      TauCeti.Probability.empiricalMeasureOfFintype v := by
  rw [Matrix.spectralMeasure_def]
  apply TauCeti.Probability.empiricalMeasureOfFintype_eq_of_map_univ_val_eq
  have hroots := (Matrix.isHermitian_diagonal v).roots_charpoly_eq_eigenvalues
  rw [RCLike.ofReal_real_eq_id, Function.id_comp] at hroots
  rw [← hroots, Matrix.charpoly_diagonal, Polynomial.roots_prod]
  · simp
  · rw [Finset.prod_ne_zero_iff]
    intro i _
    exact Polynomial.X_sub_C_ne_zero (v i)

/-- The empirical spectral measure of `gridAdj d (N + 1)` is the uniform empirical measure over the
explicit eigenvalue family `gridEigenvalue d (N + 1)`. -/
theorem spectralMeasure_gridAdj (d N : ℕ) :
    (gridAdj d (N + 1)).spectralMeasure (isHermitian_gridAdj d (N + 1)) =
      TauCeti.Probability.empiricalMeasureOfFintype
        (fun k : Fin d → Fin (N + 1) ↦
          ∑ i : Fin d, 2 * Real.cos (π * (((k i).1 : ℝ) + 1) / (((N + 1 : ℕ) : ℝ) + 1))) := by
  rw [Matrix.spectralMeasure_eq_of_charpoly_eq (isHermitian_gridAdj d (N + 1))
    (Matrix.isHermitian_diagonal (gridEigenvalue d (N + 1))) (charpoly_gridAdj d (N + 1)),
    spectralMeasure_diagonal_real]
  rfl

private def gridSubcube (d N : ℕ) (k : Fin d → Fin (N + 1)) : Set (Fin d → ℝ) :=
  univ.pi fun i : Fin d ↦
    if (k i).1 + 1 = N + 1 then Icc (((k i).1 : ℝ) / (N + 1 : ℝ)) 1
    else Ico (((k i).1 : ℝ) / (N + 1 : ℝ)) ((((k i).1 : ℝ) + 1) / (N + 1 : ℝ))

private lemma measurableSet_gridSubcube (d N : ℕ) (k : Fin d → Fin (N + 1)) :
    MeasurableSet (gridSubcube d N k) := by
  refine MeasurableSet.univ_pi fun i ↦ ?_
  by_cases h : (k i).1 + 1 = N + 1
  · simp only [h, ↓reduceIte]
    exact measurableSet_Icc
  · simp only [h, ↓reduceIte]
    exact measurableSet_Ico

private lemma pairwiseDisjoint_gridSubcube (d N : ℕ) :
    Pairwise (Disjoint on gridSubcube d N) := by
  intro k l hkl
  rw [Function.onFun_apply, Set.disjoint_left]
  intro θ hθk hθl
  apply hkl
  ext i
  have hki := hθk i (mem_univ i)
  have hli := hθl i (mem_univ i)
  have hNpos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  have hbounds (m : Fin (N + 1))
      (hm : θ i ∈ if m.1 + 1 = N + 1 then Icc ((m.1 : ℝ) / (N + 1 : ℝ)) 1
        else Ico ((m.1 : ℝ) / (N + 1 : ℝ)) (((m.1 : ℝ) + 1) / (N + 1 : ℝ))) :
      (m.1 : ℝ) ≤ θ i * (N + 1 : ℝ) ∧
        (m.1 + 1 < N + 1 → θ i * (N + 1 : ℝ) < (m.1 : ℝ) + 1) ∧
        θ i * (N + 1 : ℝ) ≤ (N + 1 : ℝ) := by
    by_cases htop : m.1 + 1 = N + 1
    · simp only [htop, ↓reduceIte, mem_Icc] at hm
      refine ⟨(div_le_iff₀ hNpos).mp hm.1, fun hlt ↦ by omega, ?_⟩
      nlinarith [hm.2]
    · simp only [htop, ↓reduceIte, mem_Ico] at hm
      have hlt : θ i * (N + 1 : ℝ) < (m.1 : ℝ) + 1 := (lt_div_iff₀ hNpos).mp hm.2
      have hm_le : (m.1 : ℝ) + 1 ≤ (N + 1 : ℝ) := by
        have : m.1 + 1 ≤ N + 1 := m.2
        exact_mod_cast this
      exact ⟨(div_le_iff₀ hNpos).mp hm.1, fun _ ↦ hlt, le_of_lt (hlt.trans_le hm_le)⟩
  obtain ⟨hk_lo, hk_hi, hk_top⟩ := hbounds (k i) hki
  obtain ⟨hl_lo, hl_hi, hl_top⟩ := hbounds (l i) hli
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hk_lt : (k i).1 + 1 < N + 1 := by
      have : (l i).1 < N + 1 := (l i).2
      omega
    have hk_le_l : ((k i).1 : ℝ) + 1 ≤ ((l i).1 : ℝ) := by
      have : (k i).1 + 1 ≤ (l i).1 := hlt
      exact_mod_cast this
    linarith [hk_hi hk_lt]
  · have hl_lt : (l i).1 + 1 < N + 1 := by
      have : (k i).1 < N + 1 := (k i).2
      omega
    have hl_le_k : ((l i).1 : ℝ) + 1 ≤ ((k i).1 : ℝ) := by
      have : (l i).1 + 1 ≤ (k i).1 := hgt
      exact_mod_cast this
    linarith [hl_hi hl_lt]

private lemma iUnion_gridSubcube (d N : ℕ) :
    (⋃ k : Fin d → Fin (N + 1), gridSubcube d N k) = univ.pi fun _ : Fin d ↦ Icc (0 : ℝ) 1 := by
  ext θ
  simp only [mem_iUnion, mem_univ_pi]
  constructor
  · rintro ⟨k, hk⟩ i
    have hi := hk i (mem_univ i)
    have hNpos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
    by_cases htop : (k i).1 + 1 = N + 1
    · simp only [htop, ↓reduceIte, mem_Icc] at hi
      exact ⟨le_trans (by positivity) hi.1, hi.2⟩
    · simp only [htop, ↓reduceIte, mem_Ico] at hi
      have hle1 : (((k i).1 : ℝ) + 1) / (N + 1 : ℝ) ≤ 1 := by
        rw [div_le_one hNpos]
        have : (k i).1 + 1 ≤ N + 1 := (k i).2
        exact_mod_cast this
      exact ⟨le_trans (by positivity) hi.1, le_of_lt (hi.2.trans_le hle1)⟩
  · intro hθ
    have hex (i : Fin d) : ∃ m : Fin (N + 1),
        θ i ∈ if m.1 + 1 = N + 1 then Icc ((m.1 : ℝ) / (N + 1 : ℝ)) 1
          else Ico ((m.1 : ℝ) / (N + 1 : ℝ)) (((m.1 : ℝ) + 1) / (N + 1 : ℝ)) := by
      have hθi := hθ i
      have hNpos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
      by_cases h1 : θ i = 1
      · refine ⟨⟨N, Nat.lt_succ_self N⟩, ?_⟩
        simp only [↓reduceIte, mem_Icc, h1, le_refl, and_true]
        rw [div_le_one hNpos]
        linarith
      · have hlt1 : θ i < 1 := lt_of_le_of_ne hθi.2 h1
        let m_nat : ℕ := ⌊θ i * (N + 1 : ℝ)⌋₊
        have hm_lt : m_nat < N + 1 := by
          rw [Nat.floor_lt (mul_nonneg hθi.1 hNpos.le)]
          push_cast
          nlinarith
        refine ⟨⟨m_nat, hm_lt⟩, ?_⟩
        have hlo : (m_nat : ℝ) / (N + 1 : ℝ) ≤ θ i := by
          rw [div_le_iff₀ hNpos]
          exact Nat.floor_le (mul_nonneg hθi.1 hNpos.le)
        have hhi : θ i < ((m_nat : ℝ) + 1) / (N + 1 : ℝ) := by
          rw [lt_div_iff₀ hNpos]
          exact Nat.lt_floor_add_one _
        change θ i ∈ if m_nat + 1 = N + 1 then _ else _
        by_cases htop : m_nat + 1 = N + 1
        · simp only [htop, ↓reduceIte, mem_Icc]
          exact ⟨hlo, hθi.2⟩
        · simp only [htop, ↓reduceIte, mem_Ico]
          exact ⟨hlo, hhi⟩
    choose k hk using hex
    exact ⟨k, fun i _ ↦ hk i⟩

private lemma unitCubeMeasure_gridSubcube (d N : ℕ) (k : Fin d → Fin (N + 1)) :
    (unitCubeMeasure d).real (gridSubcube d N k) = (((N + 1) ^ d : ℕ) : ℝ)⁻¹ := by
  have hsub : gridSubcube d N k ⊆ univ.pi fun _ : Fin d ↦ Icc (0 : ℝ) 1 := by
    rw [← iUnion_gridSubcube d N]
    exact subset_iUnion (gridSubcube d N) k
  have hNpos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  have hmeas : unitCubeMeasure d (gridSubcube d N k) =
      ENNReal.ofReal ((((N + 1) ^ d : ℕ) : ℝ)⁻¹) := by
    rw [unitCubeMeasure_eq_restrict, Measure.restrict_apply (measurableSet_gridSubcube d N k),
      inter_eq_self_of_subset_left hsub]
    unfold gridSubcube
    rw [MeasureTheory.volume_pi_pi]
    have hcoord (i : Fin d) :
        volume (if (k i).1 + 1 = N + 1 then Icc (((k i).1 : ℝ) / (N + 1 : ℝ)) 1
          else Ico (((k i).1 : ℝ) / (N + 1 : ℝ)) ((((k i).1 : ℝ) + 1) / (N + 1 : ℝ))) =
          ENNReal.ofReal ((N + 1 : ℝ)⁻¹) := by
      by_cases htop : (k i).1 + 1 = N + 1
      · simp only [htop, ↓reduceIte, Real.volume_Icc]
        congr 1
        have hkN : ((k i).1 : ℝ) + 1 = (N + 1 : ℝ) := by exact_mod_cast htop
        field_simp [hNpos.ne']
        linarith
      · simp only [htop, ↓reduceIte, Real.volume_Ico]
        congr 1
        field_simp [hNpos.ne']
        ring
    simp_rw [hcoord, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by positivity), inv_pow]
    congr 1
    push_cast
    rfl
  rw [Measure.real, hmeas, ENNReal.toReal_ofReal (by positivity)]

private def gridSamplePoint (d N : ℕ) (k : Fin d → Fin (N + 1)) : Fin d → ℝ :=
  fun i ↦ (((k i).1 : ℝ) + 1) / (((N + 1 : ℕ) : ℝ) + 1)

private lemma gridSamplePoint_mem_Icc (d N : ℕ) (k : Fin d → Fin (N + 1)) :
    gridSamplePoint d N k ∈ univ.pi fun _ : Fin d ↦ Icc (0 : ℝ) 1 := by
  intro i _
  simp only [gridSamplePoint, mem_Icc]
  have hden : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) + 1 := by positivity
  refine ⟨by positivity, (div_le_one hden).mpr ?_⟩
  have hk : (k i).1 < N + 1 := (k i).2
  have hk' : ((k i).1 : ℝ) + 1 ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast hk
  linarith

private lemma dist_gridSamplePoint_le {d N : ℕ} {k : Fin d → Fin (N + 1)} {θ : Fin d → ℝ}
    (hθ : θ ∈ gridSubcube d N k) :
    dist (gridSamplePoint d N k) θ ≤ 1 / (N + 1 : ℝ) := by
  have hNpos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  have hN2pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) + 1 := by positivity
  refine (dist_pi_le_iff (by positivity)).2 fun i ↦ ?_
  have hi := hθ i (mem_univ i)
  have hθ_bounds : ((k i).1 : ℝ) / (N + 1 : ℝ) ≤ θ i ∧
      θ i ≤ (((k i).1 : ℝ) + 1) / (N + 1 : ℝ) := by
    by_cases htop : (k i).1 + 1 = N + 1
    · simp only [htop, ↓reduceIte, mem_Icc] at hi
      have h1 : (((k i).1 : ℝ) + 1) / (N + 1 : ℝ) = 1 := by
        have hkN : ((k i).1 : ℝ) + 1 = (N + 1 : ℝ) := by exact_mod_cast htop
        rw [hkN, div_self hNpos.ne']
      exact ⟨hi.1, hi.2.trans_eq h1.symm⟩
    · simp only [htop, ↓reduceIte, mem_Ico] at hi
      exact ⟨hi.1, hi.2.le⟩
  have hs_lo : ((k i).1 : ℝ) / (N + 1 : ℝ) ≤ gridSamplePoint d N k i := by
    simp only [gridSamplePoint]
    rw [div_le_div_iff₀ hNpos hN2pos]
    have hk : (k i).1 ≤ N := Nat.lt_succ_iff.mp (k i).2
    have hk' : ((k i).1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
    push_cast
    nlinarith
  have hs_hi : gridSamplePoint d N k i ≤ (((k i).1 : ℝ) + 1) / (N + 1 : ℝ) := by
    simp only [gridSamplePoint]
    refine div_le_div_of_nonneg_left (by positivity) hNpos ?_
    push_cast
    linarith
  have hspan : (((k i).1 : ℝ) + 1) / (N + 1 : ℝ) - ((k i).1 : ℝ) / (N + 1 : ℝ) =
      1 / (N + 1 : ℝ) := by
    rw [← sub_div, add_sub_cancel_left]
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith [hθ_bounds.2, hs_lo, hspan], by linarith [hθ_bounds.1, hs_hi, hspan]⟩

/-- Weak convergence of the finite-volume free discrete Laplacian empirical spectral measures on
`(Fin (N + 1))^d` to the limiting integrated density of states `freeLaplacianIDS d`. -/
theorem tendsto_spectralMeasure_gridAdj (d : ℕ) :
    Tendsto
      (fun N : ℕ ↦ (gridAdj d (N + 1)).spectralMeasure (isHermitian_gridAdj d (N + 1)))
      atTop (𝓝 (freeLaplacianIDS d)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  set K : Set (Fin d → ℝ) := univ.pi fun _ : Fin d ↦ Icc (0 : ℝ) 1
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK_meas : MeasurableSet K := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  set F : (Fin d → ℝ) → ℝ := fun θ ↦ f (freeDispersion d θ)
  have hF_cont : Continuous F := f.continuous.comp (continuous_freeDispersion d)
  have hF_ucont : UniformContinuousOn F K :=
    hK_compact.uniformContinuousOn_of_continuous hF_cont.continuousOn
  have hint_limit : ∫ x, f x ∂(freeLaplacianIDS d : Measure ℝ) =
      ∫ θ, F θ ∂(unitCubeMeasure d) := by
    rw [freeLaplacianIDS_toMeasure, integral_map (measurable_freeDispersion d).aemeasurable
      f.continuous.aestronglyMeasurable]
  rw [hint_limit]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hF_ucont (ε / 2) (half_pos hε)
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
  refine ⟨M, fun N hMN ↦ ?_⟩
  have hF_int : Integrable F (unitCubeMeasure d) :=
    (f.compContinuous ⟨freeDispersion d, continuous_freeDispersion d⟩).integrable
      (unitCubeMeasure d)
  have hemp : ∫ x, f x ∂((gridAdj d (N + 1)).spectralMeasure
        (isHermitian_gridAdj d (N + 1)) : Measure ℝ) =
      ∑ k : Fin d → Fin (N + 1),
        ∫ _θ in gridSubcube d N k, F (gridSamplePoint d N k) ∂(unitCubeMeasure d) := by
    rw [spectralMeasure_gridAdj,
      TauCeti.Probability.integral_empiricalMeasureOfFintype f.continuous.stronglyMeasurable]
    simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [setIntegral_const, unitCubeMeasure_gridSubcube, smul_eq_mul]
    congr 1
    change f _ = f (freeDispersion d (gridSamplePoint d N k))
    congr 1
    simp only [freeDispersion_apply, gridSamplePoint]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 2
    ring
  have hpart : ∫ θ, F θ ∂(unitCubeMeasure d) =
      ∑ k : Fin d → Fin (N + 1), ∫ θ in gridSubcube d N k, F θ ∂(unitCubeMeasure d) := by
    have hK_ae : ∀ᵐ θ ∂(unitCubeMeasure d), θ ∈ K := by
      rw [unitCubeMeasure_eq_restrict, ae_restrict_iff' hK_meas]
      exact Eventually.of_forall fun _ h ↦ h
    have hiUnion : (⋃ k : Fin d → Fin (N + 1), gridSubcube d N k) = K := iUnion_gridSubcube d N
    rw [integral_eq_setIntegral hK_ae F, ← hiUnion,
      integral_iUnion_fintype (measurableSet_gridSubcube d N) (pairwiseDisjoint_gridSubcube d N)
        (fun k ↦ hF_int.integrableOn)]
  rw [hemp, hpart, Real.dist_eq, ← Finset.sum_sub_distrib]
  have hmesh : 1 / (N + 1 : ℝ) < δ := by
    have hM_lt : 1 / δ < (N + 1 : ℝ) := by
      have hMN' : (M : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hMN
      linarith
    rw [div_lt_iff₀ (by positivity)]
    have hmul := (div_lt_iff₀ hδ_pos).mp hM_lt
    linarith
  have hterm_bound (k : Fin d → Fin (N + 1)) :
      |∫ _θ in gridSubcube d N k, F (gridSamplePoint d N k) ∂(unitCubeMeasure d) -
          ∫ θ in gridSubcube d N k, F θ ∂(unitCubeMeasure d)| ≤
        (ε / 2) * (((N + 1) ^ d : ℕ) : ℝ)⁻¹ := by
    rw [← integral_sub (integrableOn_const (by simp)) hF_int.integrableOn, ← Real.norm_eq_abs]
    have hsub_K : gridSubcube d N k ⊆ K := by
      have hiUnion : (⋃ k' : Fin d → Fin (N + 1), gridSubcube d N k') = K :=
        iUnion_gridSubcube d N
      rw [← hiUnion]
      exact subset_iUnion (gridSubcube d N) k
    have hbound : ∀ᵐ θ ∂(unitCubeMeasure d), θ ∈ gridSubcube d N k →
        ‖F (gridSamplePoint d N k) - F θ‖ ≤ ε / 2 := by
      refine Eventually.of_forall fun θ hθ ↦ ?_
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      exact le_of_lt (hδ (gridSamplePoint d N k) (gridSamplePoint_mem_Icc d N k)
        θ (hsub_K hθ) ((dist_gridSamplePoint_le hθ).trans_lt hmesh))
    refine (norm_setIntegral_le_of_norm_le_const_ae' (measure_lt_top _ _) hbound).trans_eq ?_
    rw [unitCubeMeasure_gridSubcube]
  calc
    |∑ k : Fin d → Fin (N + 1),
        (∫ _θ in gridSubcube d N k, F (gridSamplePoint d N k) ∂(unitCubeMeasure d) -
          ∫ θ in gridSubcube d N k, F θ ∂(unitCubeMeasure d))|
      ≤ ∑ k : Fin d → Fin (N + 1),
          |∫ _θ in gridSubcube d N k, F (gridSamplePoint d N k) ∂(unitCubeMeasure d) -
            ∫ θ in gridSubcube d N k, F θ ∂(unitCubeMeasure d)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin d → Fin (N + 1), (ε / 2) * (((N + 1) ^ d : ℕ) : ℝ)⁻¹ :=
        Finset.sum_le_sum fun k _ ↦ hterm_bound k
    _ = ε / 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
          Finset.prod_const, nsmul_eq_mul]
        have hpos : (((N + 1) ^ d : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hpos]
    _ < ε := half_lt_self hε

/-! ### 4. Frobenius / Hoffman–Wielandt weak-convergence stability & decaying potential average -/

private lemma cdf_spectralMeasure_le_add_frobenius {κ : Type*} [Fintype κ] [DecidableEq κ]
    [Nonempty κ] {A B : Matrix κ κ ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    cdf (A.spectralMeasure hA : Measure ℝ) t ≤
      cdf (B.spectralMeasure hB : Measure ℝ) (t + δ) +
        (1 / δ ^ 2) * ((∑ i, ∑ j, (A i j - B i j) ^ 2) / Fintype.card κ) := by
  classical
  have hcard_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  let S_A : Finset (Fin (Fintype.card κ)) := {i | hA.eigenvalues₀ i ≤ t}
  let S_B : Finset (Fin (Fintype.card κ)) := {i | hB.eigenvalues₀ i ≤ t + δ}
  let S_err : Finset (Fin (Fintype.card κ)) := {i | δ < |hA.eigenvalues₀ i - hB.eigenvalues₀ i|}
  have hsub : S_A ⊆ S_B ∪ S_err := by
    intro i hi
    simp only [S_A, S_B, S_err, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union] at hi ⊢
    by_cases herr : δ < |hA.eigenvalues₀ i - hB.eigenvalues₀ i|
    · exact Or.inr herr
    · push Not at herr
      have hle := (abs_le.mp herr).1
      exact Or.inl (by linarith)
  have hcard_le : (S_A.card : ℝ) ≤ (S_B.card : ℝ) + (S_err.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le S_B S_err)
  have hcheb : (S_err.card : ℝ) * δ ^ 2 ≤
      ∑ i : Fin (Fintype.card κ), (hA.eigenvalues₀ i - hB.eigenvalues₀ i) ^ 2 := by
    calc
      (S_err.card : ℝ) * δ ^ 2 = ∑ _i ∈ S_err, δ ^ 2 := by simp
      _ ≤ ∑ i ∈ S_err, (hA.eigenvalues₀ i - hB.eigenvalues₀ i) ^ 2 := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        simp only [S_err, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [← sq_abs (hA.eigenvalues₀ i - hB.eigenvalues₀ i)]
        exact sq_le_sq' (by linarith) hi.le
      _ ≤ ∑ i : Fin (Fintype.card κ), (hA.eigenvalues₀ i - hB.eigenvalues₀ i) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hfrob_eq : ‖A - B‖ ^ 2 = ∑ i, ∑ j, (A i j - B i j) ^ 2 := by
    rw [Matrix.frobenius_norm_def]
    have hnonneg : 0 ≤ ∑ i, ∑ j, ‖(A - B) i j‖ ^ (2 : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnonneg]
    have hexp : (1 / 2 : ℝ) * (2 : ℕ) = 1 := by norm_num
    rw [hexp, Real.rpow_one]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.sub_apply, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  have hhw := (hA.sum_sq_eigenvalues₀_sub_le_frobenius_norm_sub_sq hB).trans_eq hfrob_eq
  have herr_bound :
      (S_err.card : ℝ) / Fintype.card κ ≤
        (1 / δ ^ 2) * ((∑ i, ∑ j, (A i j - B i j) ^ 2) / Fintype.card κ) := by
    have h1 : (S_err.card : ℝ) ≤ (1 / δ ^ 2) * ∑ i, ∑ j, (A i j - B i j) ^ 2 := by
      rw [one_div_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hδ)]
      exact hcheb.trans hhw
    calc
      (S_err.card : ℝ) / Fintype.card κ
        ≤ ((1 / δ ^ 2) * ∑ i, ∑ j, (A i j - B i j) ^ 2) / Fintype.card κ :=
          div_le_div_of_nonneg_right h1 hcard_pos.le
      _ = (1 / δ ^ 2) * ((∑ i, ∑ j, (A i j - B i j) ^ 2) / Fintype.card κ) :=
          mul_div_assoc _ _ _
  rw [cdf_eq_real, cdf_eq_real, hA.spectralMeasure_real_Iic, hB.spectralMeasure_real_Iic]
  calc
    (S_A.card : ℝ) / Fintype.card κ
      ≤ ((S_B.card : ℝ) + (S_err.card : ℝ)) / Fintype.card κ :=
        div_le_div_of_nonneg_right hcard_le hcard_pos.le
    _ = (S_B.card : ℝ) / Fintype.card κ + (S_err.card : ℝ) / Fintype.card κ :=
        add_div _ _ _
    _ ≤ (S_B.card : ℝ) / Fintype.card κ +
          (1 / δ ^ 2) * ((∑ i, ∑ j, (A i j - B i j) ^ 2) / Fintype.card κ) := by
        linarith [herr_bound]

private lemma tendsto_spectralMeasure_of_frobenius_div_card_tendsto_zero
    {n : ℕ → Type*} [∀ L, Fintype (n L)] [∀ L, DecidableEq (n L)] [∀ L, Nonempty (n L)]
    {A B : ∀ L, Matrix (n L) (n L) ℝ}
    (hA : ∀ L, (A L).IsHermitian) (hB : ∀ L, (B L).IsHermitian)
    {μ : ProbabilityMeasure ℝ}
    (hfrob : Tendsto
      (fun L ↦ (∑ i, ∑ j, (A L i j - B L i j) ^ 2) / Fintype.card (n L)) atTop (𝓝 0))
    (hB_lim : Tendsto (fun L ↦ (B L).spectralMeasure (hB L)) atTop (𝓝 μ)) :
    Tendsto (fun L ↦ (A L).spectralMeasure (hA L)) atTop (𝓝 μ) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_continuousAt_tendsto_cdf]
  intro t ht
  have hD_dense : Dense {x : ℝ | ¬¬ContinuousAt (cdf (μ : Measure ℝ)) x} :=
    ((cdf (μ : Measure ℝ)).mono.countable_not_continuousAt).dense_compl ℝ
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hε : 0 < (cdf (μ : Measure ℝ) t - a) / 3 := by linarith
    set ε : ℝ := (cdf (μ : Measure ℝ) t - a) / 3 with hε_def
    obtain ⟨s, hs_lt, hs_gt⟩ := (ht.eventually (lt_mem_nhds (by linarith :
      cdf (μ : Measure ℝ) t - ε < cdf (μ : Measure ℝ) t))).exists_lt
    obtain ⟨r, ⟨hsr, hrt⟩, hrD⟩ := hD_dense.inter_open_nonempty _ isOpen_Ioo
      (nonempty_Ioo.2 hs_lt)
    have hδ : 0 < t - r := sub_pos.mpr hrt
    have hmu_r : cdf (μ : Measure ℝ) t - ε ≤ cdf (μ : Measure ℝ) r :=
      hs_gt.le.trans ((cdf (μ : Measure ℝ)).mono hsr.le)
    have hB_r := ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hB_lim (not_not.mp hrD)
    have herr_lim : Tendsto
        (fun L ↦ (1 / (t - r) ^ 2) *
          ((∑ i, ∑ j, (B L i j - A L i j) ^ 2) / Fintype.card (n L)))
        atTop (𝓝 0) := by
      have h0 := hfrob.const_mul (1 / (t - r) ^ 2)
      rw [mul_zero] at h0
      refine h0.congr fun L ↦ ?_
      congr 2
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    filter_upwards [(tendsto_order.1 hB_r).1 (cdf (μ : Measure ℝ) r - ε) (by linarith),
      (tendsto_order.1 herr_lim).2 ε hε] with L hBL herrL
    have hstep := cdf_spectralMeasure_le_add_frobenius (hB L) (hA L) r hδ
    have hr_add : r + (t - r) = t := by ring
    rw [hr_add] at hstep
    have h3ε : cdf (μ : Measure ℝ) t - 3 * ε = a := by rw [hε_def]; ring
    linarith
  · have hε : 0 < (b - cdf (μ : Measure ℝ) t) / 3 := by linarith
    set ε : ℝ := (b - cdf (μ : Measure ℝ) t) / 3 with hε_def
    obtain ⟨s, hts, hs_lt⟩ := (ht.eventually (gt_mem_nhds (by linarith :
      cdf (μ : Measure ℝ) t < cdf (μ : Measure ℝ) t + ε))).exists_gt
    obtain ⟨r, ⟨htr, hrs⟩, hrD⟩ := hD_dense.inter_open_nonempty _ isOpen_Ioo
      (nonempty_Ioo.2 hts)
    have hδ : 0 < r - t := sub_pos.mpr htr
    have hmu_r : cdf (μ : Measure ℝ) r ≤ cdf (μ : Measure ℝ) t + ε :=
      ((cdf (μ : Measure ℝ)).mono hrs.le).trans hs_lt.le
    have hB_r := ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hB_lim (not_not.mp hrD)
    have herr_lim : Tendsto
        (fun L ↦ (1 / (r - t) ^ 2) *
          ((∑ i, ∑ j, (A L i j - B L i j) ^ 2) / Fintype.card (n L)))
        atTop (𝓝 0) := by
      have h0 := hfrob.const_mul (1 / (r - t) ^ 2)
      rwa [mul_zero] at h0
    filter_upwards [(tendsto_order.1 hB_r).2 (cdf (μ : Measure ℝ) r + ε) (by linarith),
      (tendsto_order.1 herr_lim).2 ε hε] with L hBL herrL
    have hstep := cdf_spectralMeasure_le_add_frobenius (hA L) (hB L) t hδ
    have ht_add : t + (r - t) = r := by ring
    rw [ht_add] at hstep
    have h3ε : cdf (μ : Measure ℝ) t + 3 * ε = b := by rw [hε_def]; ring
    linarith

/-- **Frobenius / Hoffman–Wielandt weak spectral convergence stability.**
If two sequences of real Hermitian matrices `A L, B L` satisfy
`(∑ i, ∑ j, (A L i j - B L i j)^2) / |n L| → 0`, then `(A L).spectralMeasure` converges weakly to
`μ` if and only if `(B L).spectralMeasure` converges weakly to `μ`. -/
theorem tendsto_spectralMeasure_iff_of_frobenius_div_card_tendsto_zero
    {n : ℕ → Type*} [∀ L, Fintype (n L)] [∀ L, DecidableEq (n L)] [∀ L, Nonempty (n L)]
    {A B : ∀ L, Matrix (n L) (n L) ℝ}
    (hA : ∀ L, (A L).IsHermitian) (hB : ∀ L, (B L).IsHermitian)
    {μ : ProbabilityMeasure ℝ}
    (hfrob : Tendsto
      (fun L ↦ (∑ i, ∑ j, (A L i j - B L i j) ^ 2) / Fintype.card (n L)) atTop (𝓝 0)) :
    Tendsto (fun L ↦ (A L).spectralMeasure (hA L)) atTop (𝓝 μ) ↔
      Tendsto (fun L ↦ (B L).spectralMeasure (hB L)) atTop (𝓝 μ) := by
  refine ⟨fun hA_lim ↦ tendsto_spectralMeasure_of_frobenius_div_card_tendsto_zero hB hA ?_ hA_lim,
    fun hB_lim ↦ tendsto_spectralMeasure_of_frobenius_div_card_tendsto_zero hA hB hfrob hB_lim⟩
  refine hfrob.congr fun L ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Asymptotic vanishing of the Cesàro average over the discrete box `[-L, L]^d` of the squared
decaying envelope `(K / (1 + √(∑ i, n_i^2))^α)^2` for any `d ≥ 1`, `α > 0`, and `K ≥ 0`. -/
theorem tendsto_avg_sq_decaying_potential {d : ℕ} (hd : 1 ≤ d) {α K : ℝ} (hα : 0 < α)
    (hK : 0 ≤ K) :
    Tendsto
      (fun L : ℕ ↦
        ((2 * (L : ℝ) + 1) ^ d)⁻¹ *
          ∑ n ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(L : ℤ)) (L : ℤ)),
            (K / (1 + √(∑ i : Fin d, ((n i : ℝ) ^ 2))) ^ α) ^ 2)
      atTop (𝓝 0) := by
  have hcard_Icc (M : ℕ) : (Finset.Icc (-(M : ℤ)) (M : ℤ)).card = 2 * M + 1 := by
    rw [Int.card_Icc]
    omega
  have hcard_box (M : ℕ) :
      ((Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)).card : ℝ) =
        (2 * (M : ℝ) + 1) ^ d := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hcard_Icc]
    push_cast
    ring
  have hterm_le_K (n : Fin d → ℤ) :
      (K / (1 + √(∑ i : Fin d, ((n i : ℝ) ^ 2))) ^ α) ^ 2 ≤ K ^ 2 := by
    have hbase : 1 ≤ 1 + √(∑ i : Fin d, ((n i : ℝ) ^ 2)) := by
      linarith [Real.sqrt_nonneg (∑ i : Fin d, ((n i : ℝ) ^ 2))]
    have hrpow : 1 ≤ (1 + √(∑ i : Fin d, ((n i : ℝ) ^ 2))) ^ α :=
      Real.one_le_rpow hbase hα.le
    have hdiv : K / (1 + √(∑ i : Fin d, ((n i : ℝ) ^ 2))) ^ α ≤ K :=
      div_le_self hK hrpow
    exact pow_le_pow_left₀ (by positivity) hdiv 2
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  have htail_lim : Tendsto (fun R : ℕ ↦ K ^ 2 * ((1 + (R : ℝ)) ^ (-2 * α))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ (-(2 * α))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by positivity)
    have h2 : Tendsto (fun R : ℕ ↦ 1 + (R : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 tendsto_natCast_atTop_atTop
    have h3 : Tendsto (fun R : ℕ ↦ (1 + (R : ℝ)) ^ (-2 * α)) atTop (𝓝 0) :=
      (h1.comp h2).congr fun R ↦ by
        change (1 + (R : ℝ)) ^ (-(2 * α)) = (1 + (R : ℝ)) ^ (-2 * α)
        rw [neg_mul]
    have h4 := h3.const_mul (K ^ 2)
    rwa [mul_zero] at h4
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp htail_lim (ε / 2) (half_pos hε)
  have hinner_lim :
      Tendsto (fun L : ℕ ↦ ((2 * (L : ℝ) + 1) ^ d)⁻¹ * (K ^ 2 * (2 * (R : ℝ) + 1) ^ d))
        atTop (𝓝 0) := by
    have hd_ne : d ≠ 0 := by omega
    have hpow_top : Tendsto (fun L : ℕ ↦ (2 * (L : ℝ) + 1) ^ d) atTop atTop :=
      (tendsto_pow_atTop hd_ne).comp
        (tendsto_atTop_add_const_right atTop 1
          (Tendsto.const_mul_atTop (zero_lt_two' ℝ) tendsto_natCast_atTop_atTop))
    have hinv_zero :
        Tendsto (fun L : ℕ ↦ (K ^ 2 * (2 * (R : ℝ) + 1) ^ d) * ((2 * (L : ℝ) + 1) ^ d)⁻¹)
          atTop (𝓝 0) := by
      have h0 := (hpow_top.inv_tendsto_atTop).const_mul (K ^ 2 * (2 * (R : ℝ) + 1) ^ d)
      rwa [mul_zero] at h0
    exact hinv_zero.congr fun L ↦ mul_comm _ _
  obtain ⟨L₀, hL₀⟩ := Metric.tendsto_atTop.mp hinner_lim (ε / 2) (half_pos hε)
  refine ⟨max R L₀, fun L hL ↦ ?_⟩
  have hRL : R ≤ L := le_of_max_le_left hL
  have hL₀L : L₀ ≤ L := le_of_max_le_right hL
  let B_L : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(L : ℤ)) (L : ℤ)
  let B_R : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(R : ℤ)) (R : ℤ)
  have hsub_box : B_R ⊆ B_L := by
    intro n hn
    simp only [B_R, B_L, Fintype.mem_piFinset, Finset.mem_Icc] at hn ⊢
    intro i
    have hi := hn i
    exact ⟨by omega, by omega⟩
  have hnonneg : 0 ≤ ((2 * (L : ℝ) + 1) ^ d)⁻¹ *
      ∑ n ∈ B_L, (K / (1 + √(∑ i : Fin d, ((n i : ℝ) ^ 2))) ^ α) ^ 2 := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  have hsplit :
      ∑ n ∈ B_L, (K / (1 + √(∑ i : Fin d, ((n i : ℝ) ^ 2))) ^ α) ^ 2 =
        (∑ n ∈ B_R, (K / (1 + √(∑ i : Fin d, ((n i : ℝ) ^ 2))) ^ α) ^ 2) +
          ∑ n ∈ B_L \ B_R, (K / (1 + √(∑ i : Fin d, ((n i : ℝ) ^ 2))) ^ α) ^ 2 := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub_box]
  have houter_term (n : Fin d → ℤ) (hn : n ∈ B_L \ B_R) :
      (K / (1 + √(∑ i : Fin d, ((n i : ℝ) ^ 2))) ^ α) ^ 2 ≤ K ^ 2 * (1 + (R : ℝ)) ^ (-2 * α) := by
    have hn_not : n ∉ B_R := (Finset.mem_sdiff.mp hn).2
    simp only [B_R, Fintype.mem_piFinset, Finset.mem_Icc, not_forall] at hn_not
    obtain ⟨j, hj⟩ := hn_not
    have hRj : (R : ℝ) ≤ |(n j : ℝ)| := by
      have : (R : ℤ) < |n j| := by
        rw [lt_abs]
        by_cases hlo : -(R : ℤ) ≤ n j
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      have hle_int : (R : ℤ) ≤ |n j| := le_of_lt this
      exact_mod_cast hle_int
    have hnorm_ge : (R : ℝ) ≤ √(∑ i : Fin d, ((n i : ℝ) ^ 2)) := by
      refine hRj.trans ?_
      rw [← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (n i : ℝ)) (Finset.mem_univ j)
    have hbase_ge : 1 + (R : ℝ) ≤ 1 + √(∑ i : Fin d, ((n i : ℝ) ^ 2)) := by linarith
    have hrpow_ge : (1 + (R : ℝ)) ^ α ≤ (1 + √(∑ i : Fin d, ((n i : ℝ) ^ 2))) ^ α :=
      Real.rpow_le_rpow (by positivity) hbase_ge hα.le
    have hdiv_le : K / (1 + √(∑ i : Fin d, ((n i : ℝ) ^ 2))) ^ α ≤ K / (1 + (R : ℝ)) ^ α :=
      div_le_div_of_nonneg_left hK (by positivity) hrpow_ge
    calc
      (K / (1 + √(∑ i : Fin d, ((n i : ℝ) ^ 2))) ^ α) ^ 2
        ≤ (K / (1 + (R : ℝ)) ^ α) ^ 2 := pow_le_pow_left₀ (by positivity) hdiv_le 2
      _ = K ^ 2 / ((1 + (R : ℝ)) ^ α) ^ 2 := div_pow _ _ 2
      _ = K ^ 2 * (1 + (R : ℝ)) ^ (-2 * α) := by
          rw [div_eq_mul_inv, ← Real.rpow_natCast ((1 + (R : ℝ)) ^ α) 2,
            ← Real.rpow_mul (by positivity), ← Real.rpow_neg (by positivity)]
          congr 2
          ring
  have hsum_R : ∑ n ∈ B_R, (K / (1 + √(∑ i : Fin d, ((n i : ℝ) ^ 2))) ^ α) ^ 2 ≤
      K ^ 2 * (2 * (R : ℝ) + 1) ^ d := by
    calc
      ∑ n ∈ B_R, (K / (1 + √(∑ i : Fin d, ((n i : ℝ) ^ 2))) ^ α) ^ 2
        ≤ ∑ _n ∈ B_R, K ^ 2 := Finset.sum_le_sum fun n _ ↦ hterm_le_K n
      _ = (B_R.card : ℝ) * K ^ 2 := by simp
      _ = K ^ 2 * (2 * (R : ℝ) + 1) ^ d := by
          rw [hcard_box R, mul_comm]
  have hsum_diff :
      ∑ n ∈ B_L \ B_R, (K / (1 + √(∑ i : Fin d, ((n i : ℝ) ^ 2))) ^ α) ^ 2 ≤
        (2 * (L : ℝ) + 1) ^ d * (K ^ 2 * (1 + (R : ℝ)) ^ (-2 * α)) := by
    calc
      ∑ n ∈ B_L \ B_R, (K / (1 + √(∑ i : Fin d, ((n i : ℝ) ^ 2))) ^ α) ^ 2
        ≤ ∑ _n ∈ B_L \ B_R, K ^ 2 * (1 + (R : ℝ)) ^ (-2 * α) :=
          Finset.sum_le_sum fun n hn ↦ houter_term n hn
      _ = ((B_L \ B_R).card : ℝ) * (K ^ 2 * (1 + (R : ℝ)) ^ (-2 * α)) := by simp
      _ ≤ (B_L.card : ℝ) * (K ^ 2 * (1 + (R : ℝ)) ^ (-2 * α)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Finset.card_le_card Finset.sdiff_subset
      _ = (2 * (L : ℝ) + 1) ^ d * (K ^ 2 * (1 + (R : ℝ)) ^ (-2 * α)) := by
          rw [hcard_box L]
  have h1_lt : ((2 * (L : ℝ) + 1) ^ d)⁻¹ * (K ^ 2 * (2 * (R : ℝ) + 1) ^ d) < ε / 2 := by
    have := hL₀ L hL₀L
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    exact this
  have h2_lt : K ^ 2 * (1 + (R : ℝ)) ^ (-2 * α) < ε / 2 := by
    have := hR R le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    exact this
  have hbox_pos : ((2 * (L : ℝ) + 1) ^ d) ≠ 0 := by positivity
  calc
    ((2 * (L : ℝ) + 1) ^ d)⁻¹ *
        ∑ n ∈ B_L, (K / (1 + √(∑ i : Fin d, ((n i : ℝ) ^ 2))) ^ α) ^ 2
      = ((2 * (L : ℝ) + 1) ^ d)⁻¹ *
          ∑ n ∈ B_R, (K / (1 + √(∑ i : Fin d, ((n i : ℝ) ^ 2))) ^ α) ^ 2 +
        ((2 * (L : ℝ) + 1) ^ d)⁻¹ *
          ∑ n ∈ B_L \ B_R, (K / (1 + √(∑ i : Fin d, ((n i : ℝ) ^ 2))) ^ α) ^ 2 := by
        rw [hsplit, mul_add]
    _ ≤ ((2 * (L : ℝ) + 1) ^ d)⁻¹ * (K ^ 2 * (2 * (R : ℝ) + 1) ^ d) +
          ((2 * (L : ℝ) + 1) ^ d)⁻¹ *
            ((2 * (L : ℝ) + 1) ^ d * (K ^ 2 * (1 + (R : ℝ)) ^ (-2 * α))) := by
        gcongr
    _ = ((2 * (L : ℝ) + 1) ^ d)⁻¹ * (K ^ 2 * (2 * (R : ℝ) + 1) ^ d) +
          K ^ 2 * (1 + (R : ℝ)) ^ (-2 * α) := by
        rw [inv_mul_cancel_left₀ hbox_pos]
    _ < ε / 2 + ε / 2 := add_lt_add h1_lt h2_lt
    _ = ε := add_halves ε

end Papers.arxiv_2204_13947
