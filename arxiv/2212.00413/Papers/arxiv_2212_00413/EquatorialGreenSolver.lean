/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toru Kan, Rolando Magnanini, Michiaki
   Onodera, "The interior Backus problem: Local resolution in Hölder spaces", arXiv:2212.00413,
   https://arxiv.org/abs/2212.00413, DOI: https://doi.org/10.1016/j.jde.2023.10.050. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00413.HolderSpaces
public import TauCeti.Analysis.PDE.GreenFunction.Ball
public import TauCeti.Analysis.PDE.GreenFunction.Planar
public import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Potential
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Potential
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Equatorial Green Kernel, Singular Barrier Estimate, and Poisson Solvability

Defines `equatorialFundamentalSol` ($\Gamma_{N-1}$) and `equatorialGreenKernel` ($G_D$) on
$D = B_1(0) \subset \mathbb{R}^{N-1}$ ($N \ge 3$), proves the supersolution barrier bound
$\int_D G_D(x'; y')(1 - \|y'\|)^{-1}\,dy' \le 4\sqrt{1 - \|x'\|^2}$, and establishes classical
solvability and Green–Poisson representation for the equatorial Poisson problem.

## Main declarations
* `Papers.arxiv_2212_00413.equatorialFundamentalSol`, `equatorialGreenKernel`,
  `equatorialGreenPotential`, `integrableOn_equatorialGreenKernel_inv_one_sub_norm`,
  `integral_equatorialGreenKernel_inv_one_sub_norm_le`.
* `Papers.arxiv_2212_00413.isEquatorialPoissonSolution_equatorialGreenPotential`,
  `eqOn_of_isEquatorialPoissonSolution`, `existsUnique_equatorialPoissonSolution`,
  `eq_greenPotential_add_poissonIntegral_of_isEquatorialPoissonSolution`.

## Source correspondence
`main.tex` (`arXiv:2212.00413`) Section 2.3 .

## Formalization Notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2212_00413

open Complex Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal NNReal RealInnerProductSpace

variable {N : ℕ}
private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private lemma nontriv_euc (h2 : 2 ≤ N) : Nontrivial (Euc (N - 1)) :=
  ⟨0, EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), fun h ↦ (zero_ne_one' ℝ) <| by
    simpa using congrArg (fun v : Euc (N - 1) ↦ v ⟨0, by omega⟩) h⟩
private lemma ae_ne_on_ball (h2 : 2 ≤ N) (x' : Euc (N - 1)) : ∀ᵐ y' ∂volume.restrict (ball (0 : Euc
    (N - 1)) 1), x' ≠ y' := by
  have : Nonempty (Fin (N - 1)) := ⟨⟨0, by omega⟩⟩
  have h0 : volume ({x'} : Set (Euc (N - 1))) = 0 := by
    rw [← closedBall_zero, EuclideanSpace.volume_closedBall, ENNReal.ofReal_zero, Fintype.card_fin,
      zero_pow (by omega), zero_mul]
  filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr h0)] with y' hy' hxy; exact hy' hxy.symm

/-! ### Equatorial Fundamental Solution $\Gamma_{N-1}$ and Green Kernel $G_D$ -/

/-- Sends $z' \in \mathbb{R}^{N-1}$ ($N \ge 3$) to $z'_0 + i z'_1 \in \mathbb{C}$. -/
def equatorialPlanarCoord (hN : 3 ≤ N) (z' : EuclideanSpace ℝ (Fin (N - 1))) : ℂ :=
  (z' ⟨0, by omega⟩ : ℂ) + (z' ⟨1, by omega⟩ : ℂ) * I
theorem equatorialPlanarCoord_def (hN : 3 ≤ N) (z' : EuclideanSpace ℝ (Fin (N - 1))) :
    equatorialPlanarCoord hN z' = (z' ⟨0, by omega⟩ : ℂ) + (z' ⟨1, by omega⟩ : ℂ) * I := by rfl
theorem equatorialPlanarCoord_three (z' : EuclideanSpace ℝ (Fin (3 - 1))) : equatorialPlanarCoord
    (by omega) z' = orthonormalBasisOneI.repr.symm z' := by
  rw [orthonormalBasisOneI_repr_symm_apply]; rfl

/-- Fundamental solution $\Gamma_{N-1}$ of $-\Delta$ on $\mathbb{R}^{N-1}$ ($N \ge 3$). -/
def equatorialFundamentalSol (hN : 3 ≤ N) (z' : EuclideanSpace ℝ (Fin (N - 1))) : ℝ := if N = 3
    then TauCeti.planarNewtonianKernel (equatorialPlanarCoord hN z') else TauCeti.newtonianKernel
    (N - 1) z'
theorem equatorialFundamentalSol_def (hN : 3 ≤ N) (z' : EuclideanSpace ℝ (Fin (N - 1))) :
    equatorialFundamentalSol hN z' = if N = 3 then TauCeti.planarNewtonianKernel
    (equatorialPlanarCoord hN z')
      else TauCeti.newtonianKernel (N - 1) z' := by rfl
theorem equatorialFundamentalSol_three (z' : EuclideanSpace ℝ (Fin (3 - 1))) :
    equatorialFundamentalSol (N := 3) (by omega) z' = (2 * Real.pi)⁻¹ * Real.log (‖z'‖⁻¹) := by
  simp only [equatorialFundamentalSol_def, ↓reduceIte, equatorialPlanarCoord_three,
    TauCeti.planarNewtonianKernel_def, LinearIsometryEquiv.norm_map, Real.log_inv]; ring
theorem equatorialFundamentalSol_of_four_le {hN : 3 ≤ N} (h4 : 4 ≤ N) (z' : EuclideanSpace ℝ (Fin
    (N - 1))) : equatorialFundamentalSol hN z' = TauCeti.newtonianKernel (N - 1) z' := by
  simp [equatorialFundamentalSol_def, show N ≠ 3 by omega]

/-- Dirichlet Green kernel $G_D(x'; y')$ on $D \subset \mathbb{R}^{N-1}$ ($N \ge 3$). -/
def equatorialGreenKernel (hN : 3 ≤ N) (x' y' : EuclideanSpace ℝ (Fin (N - 1))) : ℝ := if N = 3
    then TauCeti.planarGreenKernel (equatorialPlanarCoord hN x') (equatorialPlanarCoord hN y') else
    TauCeti.ballGreenKernel (N - 1) x' y'
theorem equatorialGreenKernel_def (hN : 3 ≤ N) (x' y' : EuclideanSpace ℝ (Fin (N - 1))) :
    equatorialGreenKernel hN x' y' = if N = 3 then TauCeti.planarGreenKernel (equatorialPlanarCoord
    hN x') (equatorialPlanarCoord hN y')
      else TauCeti.ballGreenKernel (N - 1) x' y' := by rfl
theorem equatorialGreenKernel_three (x' y' : EuclideanSpace ℝ (Fin (3 - 1))) :
    equatorialGreenKernel (N := 3) (by omega) x' y' = TauCeti.planarGreenKernel
    (orthonormalBasisOneI.repr.symm x') (orthonormalBasisOneI.repr.symm y') := by
  simp [equatorialGreenKernel_def, equatorialPlanarCoord_three]
theorem equatorialGreenKernel_of_four_le {hN : 3 ≤ N} (h4 : 4 ≤ N) (x' y' : EuclideanSpace ℝ (Fin
    (N - 1))) : equatorialGreenKernel hN x' y' = TauCeti.ballGreenKernel (N - 1) x' y' := by
  simp [equatorialGreenKernel_def, show N ≠ 3 by omega]

/-- Symmetry $G_D(x'; y') = G_D(y'; x')$ of the equatorial Green kernel. -/
theorem equatorialGreenKernel_comm (hN : 3 ≤ N) (x' y' : EuclideanSpace ℝ (Fin (N - 1))) :
    equatorialGreenKernel hN x' y' = equatorialGreenKernel hN y' x' := by
  rcases eq_or_lt_of_le hN with rfl | h4
  · rw [equatorialGreenKernel_three, equatorialGreenKernel_three, TauCeti.planarGreenKernel_def,
      TauCeti.planarGreenKernel_def, TauCeti.planarNewtonianKernel_sub_comm]
    exact congrArg₂ Sub.sub rfl (TauCeti.planarNewtonianKernel_eq_of_norm_eq
      (norm_one_sub_conj_mul_comm _ _))
  · rw [equatorialGreenKernel_of_four_le h4, equatorialGreenKernel_of_four_le h4]
    exact TauCeti.ballGreenKernel_comm x' y'

/-- Strict positivity $G_D(x'; y') > 0$ for distinct points $x', y' \in D$. -/
theorem equatorialGreenKernel_pos (hN : 3 ≤ N) {x' y' : EuclideanSpace ℝ (Fin (N - 1))} (hx' : x' ∈
    ball 0 1) (hy' : y' ∈ ball 0 1) (hxy : x' ≠ y') : 0 < equatorialGreenKernel hN x' y' := by
  rw [mem_ball_zero_iff] at hx' hy'; rcases eq_or_lt_of_le hN with rfl | h4
  · rw [equatorialGreenKernel_three]; exact TauCeti.planarGreenKernel_pos
      (by rwa [LinearIsometryEquiv.norm_map]) (by rwa [LinearIsometryEquiv.norm_map]) fun h ↦ hxy
      (orthonormalBasisOneI.repr.symm.injective h.symm)
  · rw [equatorialGreenKernel_of_four_le h4]; exact TauCeti.ballGreenKernel_pos (by omega) hx' hy'
      hxy.symm

/-- Nonnegativity $G_D(x'; y') \ge 0$ for distinct points $x', y' \in D$. -/
theorem equatorialGreenKernel_nonneg (hN : 3 ≤ N) {x' y' : EuclideanSpace ℝ (Fin (N - 1))} (hx' :
    x' ∈ ball 0 1) (hy' : y' ∈ ball 0 1) (hxy : x' ≠ y') : 0 ≤ equatorialGreenKernel hN x' y' :=
    (equatorialGreenKernel_pos hN hx' hy' hxy).le

theorem equatorialGreenKernel_eq_zero_of_mem_sphere_right (hN : 3 ≤ N) (x' : EuclideanSpace
    ℝ (Fin (N - 1))) {y' : EuclideanSpace ℝ (Fin (N - 1))} (hy' : y' ∈ sphere 0 1) :
    equatorialGreenKernel hN x' y' = 0 := by
  rw [mem_sphere_zero_iff_norm] at hy'; rcases eq_or_lt_of_le hN with rfl | h4
  · rw [equatorialGreenKernel_three]
    exact TauCeti.planarGreenKernel_eq_zero_of_norm_eq_one (by rwa [LinearIsometryEquiv.norm_map])
  · rw [equatorialGreenKernel_of_four_le h4]
    exact TauCeti.ballGreenKernel_eq_zero_of_norm_eq_one_right x' hy'

theorem equatorialGreenKernel_eq_zero_of_mem_sphere_left (hN : 3 ≤ N) {x' : EuclideanSpace
    ℝ (Fin (N - 1))} (hx' : x' ∈ sphere 0 1) (y' : EuclideanSpace ℝ (Fin (N - 1))) :
    equatorialGreenKernel hN x' y' = 0 := by
  rw [equatorialGreenKernel_comm, equatorialGreenKernel_eq_zero_of_mem_sphere_right hN y' hx']

/-- Joint Borel measurability of $(x', y') \mapsto G_D(x'; y')$. -/
theorem measurable_equatorialGreenKernel (hN : 3 ≤ N) : Measurable (Function.uncurry
    (equatorialGreenKernel hN)) := by
  rcases eq_or_lt_of_le hN with rfl | h4
  · set e := orthonormalBasisOneI.repr.symm
    rw [show Function.uncurry (equatorialGreenKernel (N := 3) (by omega)) = fun p : Euc 2 × Euc 2 ↦
      -(2 * Real.pi)⁻¹ * Real.log ‖e p.2 - e p.1‖ - -(2 * Real.pi)⁻¹ * Real.log ‖1 - starRingEnd ℂ
      (e p.1) * e p.2‖ from funext fun ⟨_, _⟩ ↦ by
        simp [e, equatorialGreenKernel_three, TauCeti.planarGreenKernel_def,
          TauCeti.planarNewtonianKernel_def]]; fun_prop
  · set d := N - 1; rw [show Function.uncurry (equatorialGreenKernel hN) = fun p : Euc d × Euc d ↦
      ((d : ℝ) * ((d : ℝ) - 2) * volume.real (ball (0 : Euc d) 1))⁻¹ * (‖p.2 - p.1‖ ^ (2 - (d : ℝ))
      - (‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 - 2 * ⟪p.1, p.2⟫_ℝ + 1) ^ ((2 - (d : ℝ)) / 2)) from funext fun ⟨_,
      _⟩ ↦ by
        simp only [d, Function.uncurry_apply_pair, equatorialGreenKernel_of_four_le h4,
          TauCeti.ballGreenKernel_def, TauCeti.newtonianKernel_def, TauCeti.ballGreenCorrector_def]
        ring]; fun_prop

private theorem harmonicOnNhd_green_left (hN : 3 ≤ N) {y' : Euc (N - 1)} (hy' : y' ∈ ball 0 1) :
    HarmonicOnNhd (fun x' ↦ equatorialGreenKernel hN x' y') (ball 0 1 \ {y'}) := by
  intro x' hx'; rw [show (fun z' ↦ equatorialGreenKernel hN z' y') = equatorialGreenKernel hN y'
    from funext fun z' ↦ equatorialGreenKernel_comm hN z' y']
  rcases eq_or_lt_of_le hN with rfl | h4
  · set e := orthonormalBasisOneI.repr.symm
    rw [show equatorialGreenKernel (N := 3) (by omega) y' = TauCeti.planarGreenKernel (e y') ∘ e
      from funext (equatorialGreenKernel_three y'),
      TauCeti.harmonicAt_comp_linearIsometryEquiv_right_iff]
    exact TauCeti.harmonicAt_planarGreenKernel
      (by rw [LinearIsometryEquiv.norm_map]; exact mem_ball_zero_iff.mp hy')
      (by rw [LinearIsometryEquiv.norm_map]; exact mem_ball_zero_iff.mp hx'.1) fun h ↦ hx'.2
      (e.injective h)
  · rw [show equatorialGreenKernel hN y' = TauCeti.ballGreenKernel (N - 1) y' from funext
      (equatorialGreenKernel_of_four_le h4 y')]
    exact TauCeti.harmonicOnNhd_ballGreenKernel (mem_ball_zero_iff.mp hy').le x' hx'

/-! ### Parametric Harmonicity via Weyl's Lemma and Compactly Supported Potentials -/
private lemma harmonicOnNhd_mul_const {d : ℕ} {f : Euc d → ℝ} {s : Set (Euc d)}
    (hf : HarmonicOnNhd f s) (c : ℝ) : HarmonicOnNhd (fun x ↦ f x * c) s := fun x hx ↦ by
  rw [show (fun y ↦ f y * c) = ⇑(ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c) ∘ f from
    funext fun y ↦ by simp]; exact (hf x hx).comp_CLM _

private lemma harmonicOnNhd_setIntegral {d : ℕ} {s : Set (Euc d)} (hs : MeasurableSet s) (hfin :
    volume s ≠ ⊤) {U : Opens (Euc d)} {K : Euc d → Euc d → ℝ} (hK_prod : AEStronglyMeasurable
    (Function.uncurry K) ((volume.restrict (U : Set (Euc d))).prod (volume.restrict s))) (hK_meas :
    ∀ x' ∈ (U : Set (Euc d)), AEStronglyMeasurable (K x') (volume.restrict s)) {B : ℝ} (hB : ∀ x' ∈
    (U : Set (Euc d)), ∀ y' ∈ s, ‖K x' y'‖ ≤ B) (hK_harm : ∀ y' ∈ s, HarmonicOnNhd (fun x' ↦ K x'
    y') U) : HarmonicOnNhd (fun x' ↦ ∫ y' in s, K x' y') U := by
  let μU := volume.restrict (U : Set (Euc d)); let μs := volume.restrict s
  have hu_cont : ContinuousOn (fun x' ↦ ∫ y', K x' y' ∂μs) U := continuousOn_of_dominated (bound :=
    fun _ ↦ B) hK_meas
      (fun x' hx' ↦ by filter_upwards [ae_restrict_mem hs] with y' hy'; exact hB x' hx' y' hy')
      (integrableOn_const (hs := hfin)) (by
        filter_upwards [ae_restrict_mem hs] with y' hy'
        exact (hK_harm y' hy').contDiffOn.continuousOn)
  rw [TauCeti.harmonicOnNhd_iff_weaklyHarmonicOn (μ := volume) hu_cont,
    TauCeti.weaklyHarmonicOn_iff]
  refine ⟨hu_cont.locallyIntegrableOn U.isOpen.measurableSet, fun φ ↦ ?_⟩
  let ψ : Euc d → ℝ := φ
  have hφ_supp : Function.support (Δ ψ) ⊆ U := (subset_tsupport _).trans
    ((TauCeti.tsupport_laplacian_subset _).trans φ.tsupport_subset)
  have hset_eq : ∀ g : Euc d → ℝ, (∫ x', Δ ψ x' • g x') = ∫ x', Δ ψ x' * g x' ∂μU := fun g ↦ by
    simp only [smul_eq_mul]; exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x' hx' ↦ by
      rw [Function.notMem_support.mp (fun h ↦ hx' (hφ_supp h)), zero_mul]).symm
  have hΔφ_cont : Continuous (Δ ψ) := (φ.contDiff.of_le (by simp)).continuous_laplacian
  have hΔφ_int : Integrable (Δ ψ) μU := (hΔφ_cont.integrable_of_hasCompactSupport
    φ.hasCompactSupport.laplacian).integrableOn
  have hprod_int : Integrable (fun p : _ × _ ↦ Δ ψ p.1 * K p.1 p.2) (μU.prod μs) := by
    refine (hΔφ_int.norm.mul_prod (integrableOn_const (C := max B 0) (hs := hfin))).mono'
      ((hΔφ_cont.measurable.comp measurable_fst).aestronglyMeasurable.mul hK_prod) ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (U.isOpen.measurableSet.prod hs)] with ⟨x', y'⟩ ⟨hx', hy'⟩
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left ((hB x' hx' y' hy').trans (le_max_left B 0))
      (norm_nonneg _)
  rw [hset_eq, setIntegral_congr_fun U.isOpen.measurableSet (fun _ _ ↦ (integral_const_mul _
    _).symm), integral_integral_swap hprod_int]
  refine setIntegral_eq_zero_of_forall_eq_zero fun y' hy' ↦ ?_; rw [← hset_eq (fun x' ↦ K x' y')]
  exact (hK_harm y' hy').weaklyHarmonicOn (μ := volume).integral_laplacian_smul_eq_zero φ

private def greenCorr (hN : 3 ≤ N) (x' y' : Euc (N - 1)) : ℝ := equatorialFundamentalSol hN (x' -
    y') - equatorialGreenKernel hN x' y'
private lemma exists_newtonianPotential (hN : 3 ≤ N) {g : Euc (N - 1) → ℝ} (hg : ContDiff ℝ (2 :
    ℕ∞) g) (hgc : HasCompactSupport g) : ∃ Np : Euc (N - 1) → ℝ, ContDiff ℝ 2 Np ∧ (∀ x', Δ Np x' =
    -g x') ∧ ∀ x', Integrable (fun y' ↦ equatorialFundamentalSol hN (x' - y') * g y') ∧ Np x' = ∫
    y', equatorialFundamentalSol hN (x' - y') * g y' := by
  rcases eq_or_lt_of_le hN with rfl | h4
  · set e := orthonormalBasisOneI.repr; let gℂ : ℂ → ℝ := g ∘ e
    have hgℂ : ContDiff ℝ (2 : ℕ∞) gℂ := hg.comp e.toContinuousLinearEquiv.contDiff
    have hgℂc : HasCompactSupport gℂ := hgc.comp_homeomorph e.toHomeomorph
    refine ⟨(TauCeti.planarNewtonianKernel ⋆ gℂ) ∘ e.symm,
      (TauCeti.contDiff_planarNewtonianKernel_convolution hgℂ hgℂc).comp
        e.symm.toContinuousLinearEquiv.contDiff, fun x' ↦ by
        rw [TauCeti.laplacian_comp_linearIsometryEquiv_right, Function.comp_apply,
          TauCeti.laplacian_planarNewtonianKernel_convolution hgℂ hgℂc]; simp [gℂ],
      fun x' ↦ ⟨((e.symm.measurePreserving.integrable_comp_emb
        e.symm.toHomeomorph.measurableEmbedding).mpr ((hgℂc.convolutionExists_right
        (ContinuousLinearMap.lsmul ℝ ℝ) TauCeti.locallyIntegrable_planarNewtonianKernel
        hgℂ.continuous
            (e.symm x')).integrable_swap)).congr (ae_of_all _ fun y' ↦ by
              simp only [gℂ, Function.comp_apply, LinearIsometryEquiv.apply_symm_apply,
                equatorialFundamentalSol_def, ↓reduceIte, equatorialPlanarCoord_three, map_sub]
              rfl), ?_⟩⟩
    change (TauCeti.planarNewtonianKernel ⋆ gℂ) (e.symm x') = _; rw [convolution_lsmul_swap, ←
      e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding]
    exact integral_congr_ae (ae_of_all _ fun y' ↦ by
      simp only [gℂ, Function.comp_apply, smul_eq_mul, equatorialFundamentalSol_def, ↓reduceIte,
        equatorialPlanarCoord_three, map_sub]
      rw [LinearIsometryEquiv.symm_apply_apply, TauCeti.planarNewtonianKernel_sub_comm])
  · refine ⟨TauCeti.newtonianKernel (N - 1) ⋆ g,
      TauCeti.contDiff_newtonianKernel_convolution hg hgc, fun x' ↦ by
        rw [TauCeti.laplacian_newtonianKernel_convolution (by omega) (by omega) hg hgc,
          Pi.neg_apply],
      fun x' ↦ ⟨((hgc.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ)
        (TauCeti.locallyIntegrable_newtonianKernel (N - 1)) hg.continuous
        x').integrable_swap).congr (ae_of_all _ fun y' ↦ by
          simp [equatorialFundamentalSol_of_four_le h4]), ?_⟩⟩
    rw [convolution_lsmul_swap]; exact integral_congr_ae (ae_of_all _ fun y' ↦ by
      simp only [smul_eq_mul, equatorialFundamentalSol_of_four_le h4])

private lemma corrector_cont_harm (hN : 3 ≤ N) {R₁ : ℝ} (hR₁ : R₁ < 1) : ContinuousOn
    (Function.uncurry (greenCorr hN)) (closedBall 0 1 ×ˢ closedBall 0 R₁) ∧ ∀ y' ∈ closedBall (0 :
    Euc (N - 1)) R₁, HarmonicOnNhd (fun x' ↦ greenCorr hN x' y') (ball 0 1) := by
  rcases eq_or_lt_of_le hN with rfl | h4
  · set e := orthonormalBasisOneI.repr.symm
    have hfun : ∀ x' y' : Euc 2, greenCorr (N := 3) (by omega) x' y' =
        TauCeti.planarNewtonianKernel (1 - starRingEnd ℂ (e x') * e y') := fun x' y' ↦ by
      simp only [greenCorr, equatorialFundamentalSol_def, ↓reduceIte, equatorialPlanarCoord_three,
        equatorialGreenKernel_three, TauCeti.planarGreenKernel_def, map_sub,
        TauCeti.planarNewtonianKernel_sub_comm]; ring
    refine ⟨fun p hp ↦ ?_, fun y' hy' x' hx' ↦ ?_⟩
    · rw [show Function.uncurry (greenCorr (N := 3) (by omega)) = fun q : _ × _ ↦
        TauCeti.planarNewtonianKernel (1 - starRingEnd ℂ (e q.1) * e q.2) from funext fun ⟨x', y'⟩
        ↦ hfun x' y']
      have hn := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (w := e p.2) (z :=
        e p.1) (by rw [e.norm_map]; exact mem_closedBall_zero_iff.mp hp.1)
        (by rw [e.norm_map]
            exact (mem_closedBall_zero_iff.mp hp.2 : ‖p.2‖ ≤ R₁).trans_lt hR₁)
      exact ContinuousAt.comp_continuousWithinAt (f := fun q : _ × _ ↦ 1 - starRingEnd ℂ (e q.1) *
        e q.2) (TauCeti.contDiffAt_planarNewtonianKernel (n := 0) fun h0 ↦
          hn (by simpa [mul_comm] using congrArg (starRingEnd ℂ) h0)).continuousAt
        (by fun_prop : Continuous _).continuousWithinAt
    · rw [show (fun z' ↦ greenCorr (N := 3) (by omega) z' y') = (fun w ↦
        -(TauCeti.planarGreenKernel (e y') w -
          TauCeti.planarNewtonianKernel (w - e y'))) ∘ e from funext fun z' ↦ by
            simp only [Function.comp_apply, hfun z' y', TauCeti.planarGreenKernel_def]
            exact (TauCeti.planarNewtonianKernel_eq_of_norm_eq (norm_one_sub_conj_mul_comm _
              _)).trans (by ring),
        TauCeti.harmonicAt_comp_linearIsometryEquiv_right_iff]
      exact (TauCeti.harmonicAt_planarGreenKernel_sub_newtonianKernel
        (by rw [LinearIsometryEquiv.norm_map]
            exact (mem_closedBall_zero_iff.mp hy' : ‖y'‖ ≤ R₁).trans_lt hR₁)
        (by rw [LinearIsometryEquiv.norm_map]; exact mem_ball_zero_iff.mp hx')).neg
  · set d := N - 1
    have hfun : ∀ x' y' : Euc d, greenCorr hN x' y' = TauCeti.ballGreenCorrector d x' y' :=
      fun x' y' ↦ by simp [greenCorr, equatorialFundamentalSol_of_four_le h4,
        equatorialGreenKernel_of_four_le h4, TauCeti.ballGreenKernel_def,
        TauCeti.newtonianKernel_sub_comm, d]
    refine ⟨fun p hp ↦ ?_, fun y' hy' x' hx' ↦ ?_⟩
    · rw [show Function.uncurry (greenCorr hN) = fun q : Euc d × Euc d ↦ ((d : ℝ) * ((d : ℝ) - 2) *
        volume.real (ball (0 : Euc d) 1))⁻¹ * (‖q.1‖ ^ 2 * ‖q.2‖ ^ 2 - 2 * ⟪q.1, q.2⟫_ℝ + 1) ^ ((2
        - (d : ℝ)) / 2) from funext fun ⟨x', y'⟩ ↦ (hfun x' y').trans
        (TauCeti.ballGreenCorrector_def x' y')]
      have hpos := TauCeti.norm_sq_mul_norm_sq_sub_two_mul_inner_add_one_pos (x := p.1) (y := p.2)
        (by nlinarith [mem_closedBall_zero_iff.mp hp.1,
          (mem_closedBall_zero_iff.mp hp.2 : ‖p.2‖ ≤ R₁).trans_lt hR₁,
          norm_nonneg p.1, norm_nonneg p.2])
      exact (continuousAt_const.mul ((by fun_prop : Continuous fun q : Euc d × Euc d ↦
        ‖q.1‖ ^ 2 * ‖q.2‖ ^ 2 - 2 * ⟪q.1, q.2⟫_ℝ + 1).continuousAt.rpow_const (Or.inl
          hpos.ne'))).continuousWithinAt
    · rw [show (fun z' ↦ greenCorr hN z' y') = TauCeti.ballGreenCorrector d y' from funext fun z' ↦
        (hfun z' y').trans (TauCeti.ballGreenCorrector_comm z' y')]
      exact TauCeti.harmonicOnNhd_ballGreenCorrector ((mem_closedBall_zero_iff.mp hy').trans
        hR₁.le) x' hx'

private theorem poissonSol_compactSupport (hN : 3 ≤ N) {g : Euc (N - 1) → ℝ} {R₁ : ℝ} (hR₁ : R₁ <
    1) (hg : ContDiff ℝ (2 : ℕ∞) g) (hsupp : Function.support g ⊆ closedBall 0 R₁) :
    IsEquatorialPoissonSolution g (fun _ ↦ 0) (fun x' ↦ ∫ y' in ball 0 1, equatorialGreenKernel hN
    x' y' * g y') ∧ ∀ x' ∈ closedBall 0 1, IntegrableOn (fun y' ↦ equatorialGreenKernel hN x' y' *
    g y') (ball 0 1) := by
  have hsub_ball := closedBall_subset_ball (x := (0 : Euc (N - 1))) hR₁
  obtain ⟨Np, hNp_cd, hNp_lap, hNp_int⟩ := exists_newtonianPotential hN hg
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R₁) hsupp)
  obtain ⟨hF_cont, hF_harm⟩ := corrector_cont_harm hN hR₁; let K x' y' := greenCorr hN x' y' * g y'
  have hK_cont : ContinuousOn (Function.uncurry K) (closedBall 0 1 ×ˢ closedBall 0 R₁) :=
    hF_cont.mul (hg.continuous.comp continuous_snd).continuousOn
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : Euc (N - 1)) 1).prod (isCompact_closedBall 0
    R₁)).exists_bound_of_continuousOn hK_cont
  let Hp x' := ∫ y' in closedBall 0 R₁, K x' y'
  have hK_slice : ∀ {x'}, x' ∈ closedBall 0 1 → ContinuousOn (K x') (closedBall 0 R₁) := fun hx' ↦
    (hK_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy' ↦ ⟨hx', hy'⟩).congr fun _ _
    ↦ rfl
  have hHp_cont : ContinuousOn Hp (closedBall 0 1) := continuousOn_of_dominated (bound := fun _ ↦
    B) (fun _ hx' ↦ (hK_slice hx').aestronglyMeasurable measurableSet_closedBall)
    (fun x' hx' ↦ by filter_upwards [ae_restrict_mem measurableSet_closedBall] with y' hy'
                     exact hB (x', y') ⟨hx', hy'⟩)
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)) (by
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with y' hy'
      exact (hK_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x' hx' ↦ ⟨hx',
        hy'⟩).congr fun _ _ ↦ rfl)
  have hHp_harm : HarmonicOnNhd Hp (⟨ball 0 1, isOpen_ball⟩ : Opens (Euc (N - 1))) :=
    harmonicOnNhd_setIntegral measurableSet_closedBall measure_closedBall_lt_top.ne
      (by have hm := (hK_cont.mono (prod_mono ball_subset_closedBall
            Subset.rfl)).aestronglyMeasurable (μ := (volume : Measure _).prod volume)
              (isOpen_ball.measurableSet.prod measurableSet_closedBall)
          rwa [← Measure.prod_restrict] at hm)
      (fun _ hx' ↦ (hK_slice (ball_subset_closedBall hx')).aestronglyMeasurable
        measurableSet_closedBall)
      (fun x' hx' y' hy' ↦ hB (x', y') ⟨ball_subset_closedBall hx', hy'⟩)
      (fun y' hy' ↦ harmonicOnNhd_mul_const (hF_harm y' hy') (g y'))
  have hsplit : ∀ x' ∈ closedBall (0 : Euc (N - 1)) 1, IntegrableOn (fun y' ↦ equatorialGreenKernel
    hN x' y' * g y') (ball 0 1) ∧
        (∫ y' in ball 0 1, equatorialGreenKernel hN x' y' * g y') = Np x' - Hp x' := by
    intro x' hx'; obtain ⟨hint_all, hNp_eq⟩ := hNp_int x'
    have hsupp_in := (Function.support_mul_subset_right (fun y' ↦ equatorialFundamentalSol hN (x' -
      y')) g).trans (hsupp.trans hsub_ball)
    have hN_ball : Np x' = ∫ y' in ball 0 1, equatorialFundamentalSol hN (x' - y') * g y' :=
      hNp_eq.trans (setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hy' ↦
      Function.notMem_support.mp fun h ↦ hy' (hsupp_in h)).symm
    have hH_ball : Hp x' = ∫ y' in ball 0 1, K x' y' :=
      (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_ball.nullMeasurableSet hsub_ball
        (ae_of_all _ fun y' hy' ↦ by
          dsimp [K]; rw [Function.notMem_support.mp (fun h ↦ hy'.2 (hsupp h)), mul_zero])).symm
    have hs_int := (integrableOn_iff_integrable_of_support_subset (μ := volume)
      ((Function.support_mul_subset_right _ _).trans hsupp)).mp ((hK_slice
      hx').integrableOn_compact (μ := volume) (isCompact_closedBall 0 R₁))
    have hcongr : EqOn (fun y' ↦ equatorialGreenKernel hN x' y' * g y') (fun y' ↦
      equatorialFundamentalSol hN (x' - y') * g y' - K x' y') (ball 0 1) :=
      fun y' _ ↦ by dsimp only [K, greenCorr]; ring
    refine ⟨(hint_all.integrableOn.sub hs_int.integrableOn).congr_fun hcongr.symm
      measurableSet_ball, ?_⟩
    rw [hN_ball, hH_ball, ← integral_sub hint_all.integrableOn hs_int.integrableOn]
    exact setIntegral_congr_fun measurableSet_ball hcongr
  refine ⟨?_, fun x' hx' ↦ (hsplit x' hx').1⟩; rw [isEquatorialPoissonSolution_def]
  refine ⟨(hNp_cd.continuous.continuousOn.sub hHp_cont).congr (fun x' hx' ↦ (hsplit x' hx').2),
    (hNp_cd.contDiffOn.sub hHp_harm.contDiffOn).congr (fun x' hx' ↦ (hsplit x'
    (ball_subset_closedBall hx')).2), fun x' hx' ↦ ?_,
    fun x' hx' ↦ setIntegral_eq_zero_of_forall_eq_zero fun y' _ ↦ by
      rw [equatorialGreenKernel_eq_zero_of_mem_sphere_left hN hx' y', zero_mul]⟩
  have hev : (fun z' ↦ ∫ y' in ball 0 1, equatorialGreenKernel hN z' y' * g y') =ᶠ[𝓝 x'] (Np - Hp)
    := eventually_of_mem (isOpen_ball.mem_nhds hx') fun z' hz' ↦ (hsplit z' (ball_subset_closedBall
    hz')).2
  rw [(laplacian_congr_nhds hev).eq_of_nhds, hNp_cd.contDiffAt.laplacian_sub (hHp_harm x' hx').1,
    hNp_lap x', (hHp_harm x' hx').2.self_of_nhds, Pi.zero_apply, sub_zero, neg_neg]

/-! ### Singular Weight Barrier Estimate -/
private lemma barrier_laplacian_le (hN : 3 ≤ N) {y' : Euc (N - 1)} (hy' : y' ∈ ball 0 1) :
    ContDiffAt ℝ 2 (fun z' : Euc (N - 1) ↦ 4 * Real.sqrt (1 - ‖z'‖ ^ 2)) y' ∧ Δ (fun z' : Euc (N -
    1) ↦ 4 * Real.sqrt (1 - ‖z'‖ ^ 2)) y' ≤ -2 * (1 - ‖y'‖ ^ 2)⁻¹ := by
  have hq_pos : 0 < 1 - ‖y'‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hy', norm_nonneg y']
  let q (z' : Euc (N - 1)) : ℝ := 1 - ‖z'‖ ^ 2; let F (s : ℝ) : ℝ := 4 * s ^ (1 / 2 : ℝ)
  have hcomp_eq : (fun z' : Euc (N - 1) ↦ 4 * Real.sqrt (1 - ‖z'‖ ^ 2)) = F ∘ q :=
    funext fun _ ↦ by simp [F, q, Real.sqrt_eq_rpow]
  have hq_cd : ContDiff ℝ 2 q := contDiff_const.sub (contDiff_norm_sq ℝ)
  have hF_cd : ContDiffAt ℝ 2 F (q y') := contDiffAt_const.mul (contDiffAt_id.rpow_const_of_ne
    hq_pos.ne')
  refine ⟨hcomp_eq ▸ (hF_cd.comp y' hq_cd.contDiffAt), ?_⟩
  rw [hcomp_eq, hF_cd.laplacian_comp hq_cd.contDiffAt]
  have hd1 : ∀ {s : ℝ}, 0 < s → deriv F s = 2 * s ^ (-1 / 2 : ℝ) := fun hs ↦ (((hasDerivAt_id
    _).rpow_const (p := (1 / 2 : ℝ)) (Or.inl hs.ne')).const_mul 4).deriv.trans (by norm_num; ring)
  have hevF : deriv F =ᶠ[𝓝 (q y')] fun s ↦ 2 * s ^ (-1 / 2 : ℝ) := eventually_of_mem (Ioi_mem_nhds
    hq_pos) fun _ hs ↦ hd1 hs
  have hd2 : deriv (deriv F) (q y') = -(q y') ^ (-3 / 2 : ℝ) := by
    rw [hevF.deriv_eq]; exact (((hasDerivAt_id (q y')).rpow_const (p := (-1 / 2 : ℝ)) (Or.inl
      hq_pos.ne')).const_mul 2).deriv.trans (by norm_num; ring)
  have hgrad_q : ‖gradient q y'‖ ^ 2 = 4 * ‖y'‖ ^ 2 := by
    have hfq : HasFDerivAt q (-(2 • innerSL ℝ y')) y' := by
      simpa using (hasStrictFDerivAt_norm_sq y').hasFDerivAt.const_sub 1
    have hg : gradient q y' = -(2 : ℝ) • y' := ext_inner_right ℝ fun v ↦ by
      rw [inner_gradient_left, hfq.fderiv]; simp [real_inner_smul_left]
    rw [hg, norm_smul, Real.norm_eq_abs]; ring
  have hlap_q : Δ q y' = -2 * ((N - 1 : ℕ) : ℝ) := by
    rw [show q = (fun _ ↦ (1 : ℝ)) - fun z' : Euc (N - 1) ↦ ‖z'‖ ^ 2 from rfl,
      contDiffAt_const.laplacian_sub (contDiff_norm_sq ℝ).contDiffAt, laplacian_const,
      TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]; simp
  rw [hd2, hd1 hq_pos, hgrad_q, hlap_q, show (-1 / 2 : ℝ) = 1 + (-3 / 2 : ℝ) by norm_num,
    Real.rpow_add hq_pos, Real.rpow_one]
  have hd_ge : (2 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ N - 1)
  have hq_le1 : q y' ≤ 1 := by dsimp only [q]; nlinarith [sq_nonneg ‖y'‖]
  have hrpow_ge : (q y')⁻¹ ≤ (q y') ^ (-3 / 2 : ℝ) := by
    rw [← Real.rpow_neg_one (q y')]
    exact Real.rpow_le_rpow_of_exponent_ge hq_pos hq_le1 (by norm_num)
  have hprod := mul_le_mul (by dsimp only [q]; nlinarith :
      4 ≤ 4 * ‖y'‖ ^ 2 + 4 * ((N - 1 : ℕ) : ℝ) * q y') hrpow_ge
    (inv_nonneg.mpr hq_pos.le) (by dsimp only [q]; nlinarith [sq_nonneg ‖y'‖])
  rw [show -(q y') ^ (-3 / 2 : ℝ) * (4 * ‖y'‖ ^ 2) + 2 * (q y' * (q y') ^ (-3 / 2 : ℝ)) * (-2 * ((N
    - 1 : ℕ) : ℝ)) =
      -((4 * ‖y'‖ ^ 2 + 4 * ((N - 1 : ℕ) : ℝ) * q y') * (q y') ^ (-3 / 2 : ℝ)) by ring]
  dsimp only [q] at hprod ⊢; linarith [inv_nonneg.mpr hq_pos.le]

/-- Integrability of $y' \mapsto G_D(x'; y')(1 - \|y'\|)^{-1}$ on $D$ and the explicit barrier
bound $\int_D G_D(x'; y')(1 - \|y'\|)^{-1}\,dy' \le 4\sqrt{1 - \|x'\|^2}$ for every $x' \in D$. -/
theorem integrableOn_equatorialGreenKernel_inv_one_sub_norm (hN : 3 ≤ N) {x' : EuclideanSpace ℝ
    (Fin (N - 1))} (hx' : x' ∈ ball 0 1) : IntegrableOn (fun y' ↦ equatorialGreenKernel hN x' y' *
    (1 - ‖y'‖)⁻¹) (ball 0 1) ∧ (∫ y' in ball 0 1, equatorialGreenKernel hN x' y' * (1 - ‖y'‖)⁻¹) ≤
    4 * Real.sqrt (1 - ‖x'‖ ^ 2) := by
  let B (z' : Euc (N - 1)) : ℝ := 4 * Real.sqrt (1 - ‖z'‖ ^ 2)
  have hB_cont : ContinuousOn B (closedBall 0 1) := by dsimp only [B]; fun_prop
  let r₁ (m : ℕ) : ℝ := 1 - 1 / ((m : ℝ) + 2); let r₂ (m : ℕ) : ℝ := 1 - 1 / (2 * ((m : ℝ) + 2))
  have hr₂_lt : ∀ m, r₂ m < 1 := fun m ↦ by
    dsimp only [r₂]; linarith [div_pos one_pos (by positivity : (0 : ℝ) < 2 * (m + 2))]
  let χ (m : ℕ) : ContDiffBump (0 : Euc (N - 1)) :=
    ⟨r₁ m, r₂ m, by dsimp [r₁]; rw [sub_pos, div_lt_one (by positivity)]; linarith,
      by dsimp [r₁, r₂]; gcongr; linarith⟩
  let gm (m : ℕ) (y' : Euc (N - 1)) : ℝ := χ m y' • (2 * (1 - ‖y'‖ ^ 2)⁻¹)
  have hgm_cd : ∀ m, ContDiff ℝ (2 : ℕ∞) (gm m) := fun m ↦
    ContDiffOn.contDiff_smul_of_tsupport_subset (s := ball 0 1) (fun y' hy' ↦ (contDiffAt_const.mul
    ((contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).inv
    (by nlinarith [mem_ball_zero_iff.mp hy', norm_nonneg y']))).contDiffWithinAt) isOpen_ball (χ
    m).contDiff.contDiffOn ((χ m).tsupport_eq ▸ closedBall_subset_ball (hr₂_lt m))
  let G := equatorialGreenKernel hN x'
  have hgm_bound : ∀ m, IntegrableOn (fun y' ↦ G y' * gm m y') (ball 0 1) ∧
      (∫ y' in ball 0 1, G y' * gm m y') ≤ B x' := fun m ↦ by
    obtain ⟨hsol, hint_m⟩ := poissonSol_compactSupport hN (hr₂_lt m) (hgm_cd m)
      ((Function.support_smul_subset_left _ _).trans ((χ m).tsupport_eq ▸ subset_tsupport _))
    rw [isEquatorialPoissonSolution_def] at hsol; obtain ⟨hu_cont, hu_cd, hu_lap, hu_bdry⟩ := hsol
    refine ⟨hint_m x' (ball_subset_closedBall hx'), @TauCeti.le_of_laplacian_le_of_le_frontier _ _
      _ _ (nontriv_euc (by omega)) (closedBall 0 1) _ B (isCompact_closedBall 0 1) hu_cont hB_cont
      (fun z' hz' ↦ hu_cd.contDiffAt (isOpen_ball.mem_nhds
      (by rwa [interior_closedBall _ one_ne_zero] at hz'))) (fun z' hz' ↦ (barrier_laplacian_le hN
      (by rwa [interior_closedBall _ one_ne_zero] at hz')).1)
        (fun z' hz' ↦ by
          rw [interior_closedBall _ one_ne_zero] at hz'
          have : 0 < 1 - ‖z'‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz', norm_nonneg z']
          have hle_gm : gm m z' ≤ 2 * (1 - ‖z'‖ ^ 2)⁻¹ := mul_le_of_le_one_left (by positivity) (χ
            m).le_one
          linarith [hle_gm, (barrier_laplacian_le hN hz').2, hu_lap z' hz'])
        (fun z' hz' ↦ by
          rw [frontier_closedBall _ one_ne_zero] at hz'; rw [hu_bdry z' hz']
          simp [B, mem_sphere_zero_iff_norm.mp hz']) x' (ball_subset_closedBall hx')⟩
  let μB := volume.restrict (ball (0 : Euc (N - 1)) 1)
  have hae_ne : ∀ᵐ y' ∂μB, x' ≠ y' := ae_ne_on_ball (by omega) x'
  have hae_ball : ∀ᵐ y' ∂μB, y' ∈ ball 0 1 := ae_restrict_mem measurableSet_ball
  have hmeas_G : Measurable G := (measurable_equatorialGreenKernel hN).comp
    (measurable_const.prodMk measurable_id)
  have hae_liminf : ∀ᵐ y' ∂μB, ENNReal.ofReal (G y' * (1 - ‖y'‖)⁻¹) ≤
      liminf (fun m ↦ ENNReal.ofReal (G y' * gm m y')) atTop := by
    filter_upwards [hae_ne, hae_ball] with y' hne hy'
    have hG0 := equatorialGreenKernel_nonneg hN hx' hy' hne
    have hy1 : ‖y'‖ < 1 := mem_ball_zero_iff.mp hy'
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / (1 - ‖y'‖))
    refine le_liminf_of_le (by isBoundedDefault) (eventually_map.mpr ?_)
    filter_upwards [eventually_ge_atTop M] with m hm
    have hmem : y' ∈ closedBall 0 (r₁ m) := by
      rw [mem_closedBall_zero_iff]; dsimp only [r₁]
      have hm1 := (div_lt_iff₀ (sub_pos.mpr hy1)).mp
        (by linarith [show (M : ℝ) ≤ m from mod_cast hm] : 1 / (1 - ‖y'‖) < (m : ℝ) + 2)
      have hm2 : 1 / ((m : ℝ) + 2) < 1 - ‖y'‖ :=
        (div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 2)).mpr (by linarith)
      linarith
    have hpos1 : 0 < 1 - ‖y'‖ := sub_pos.mpr hy1
    have hpos2 : 0 < 1 - ‖y'‖ ^ 2 := by nlinarith [norm_nonneg y']
    have hle_inv : (1 - ‖y'‖)⁻¹ ≤ gm m y' := by
      dsimp only [gm]; rw [(χ m).one_of_mem_closedBall hmem, one_smul, inv_le_iff_one_le_mul₀ hpos1]
      exact (mul_inv_cancel₀ hpos2.ne').symm.trans_le ((mul_le_mul_of_nonneg_right
        (by nlinarith [norm_nonneg y'] : 1 - ‖y'‖ ^ 2 ≤ 2 * (1 - ‖y'‖))
        (inv_nonneg.mpr hpos2.le)).trans_eq (by ring))
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hle_inv hG0)
  have hlint_le : (∫⁻ y', ENNReal.ofReal (G y' * (1 - ‖y'‖)⁻¹) ∂μB) ≤ ENNReal.ofReal (B x') := by
    calc ∫⁻ y', ENNReal.ofReal (G y' * (1 - ‖y'‖)⁻¹) ∂μB
        ≤ ∫⁻ y', liminf (fun m ↦ ENNReal.ofReal (G y' * gm m y')) atTop ∂μB := lintegral_mono_ae
          hae_liminf
      _ ≤ liminf (fun m ↦ ∫⁻ y', ENNReal.ofReal (G y' * gm m y') ∂μB) atTop :=
          lintegral_liminf_le fun m ↦ (hmeas_G.mul (hgm_cd m).continuous.measurable).ennreal_ofReal
      _ ≤ ENNReal.ofReal (B x') := liminf_le_of_frequently_le' <| Frequently.of_forall fun m ↦ by
          obtain ⟨hint_m, hle_m⟩ := hgm_bound m
          rw [← ofReal_integral_eq_lintegral_ofReal hint_m (by
            filter_upwards [hae_ne, hae_ball] with y' hne hy'
            have : 0 < 1 - ‖y'‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hy', norm_nonneg y']
            exact mul_nonneg (equatorialGreenKernel_nonneg hN hx' hy' hne) (mul_nonneg (χ m).nonneg
              (by positivity)))]
          exact ENNReal.ofReal_le_ofReal hle_m
  have hf_meas : AEStronglyMeasurable (fun y' ↦ G y' * (1 - ‖y'‖)⁻¹) μB := (hmeas_G.mul
    ((measurable_const.sub measurable_norm).inv)).aestronglyMeasurable
  have hf_nn : 0 ≤ᵐ[μB] fun y' ↦ G y' * (1 - ‖y'‖)⁻¹ := by
    filter_upwards [hae_ne, hae_ball] with y' hne hy'
    exact mul_nonneg (equatorialGreenKernel_nonneg hN hx' hy' hne) (inv_nonneg.mpr (sub_nonneg.mpr
      (mem_ball_zero_iff.mp hy').le))
  refine ⟨⟨hf_meas, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_norm, lintegral_congr_ae
      (hf_nn.mono fun y' hy' ↦ by rw [Real.norm_eq_abs, abs_of_nonneg hy'])]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hf_nn hf_meas]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le).trans_eq (ENNReal.toReal_ofReal
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))

/-- Explicit barrier estimate $\int_D G_D(x'; y')(1 - \|y'\|)^{-1}\,dy' \le 4\sqrt{1 - \|x'\|^2}$
for every $x' \in D$. -/
theorem integral_equatorialGreenKernel_inv_one_sub_norm_le (hN : 3 ≤ N) {x' : EuclideanSpace ℝ (Fin
    (N - 1))} (hx' : x' ∈ ball 0 1) : (∫ y' in ball 0 1, equatorialGreenKernel hN x' y' * (1 -
    ‖y'‖)⁻¹) ≤ 4 * Real.sqrt (1 - ‖x'‖ ^ 2) := (integrableOn_equatorialGreenKernel_inv_one_sub_norm
    hN hx').2

/-! ### Off-Diagonal Boundary Decay and Classical Solvability -/
private theorem exists_green_le_one_sub (hN : 3 ≤ N) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hr₂ : r₂ < 1) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x' ∈ ball (0 : Euc (N - 1)) r₁, ∀ y' ∈ ball (0 : Euc (N -
    1)) 1, r₂ ≤ ‖y'‖ → equatorialGreenKernel hN x' y' ≤ C * (1 - ‖y'‖) := by
  set δ : ℝ := r₂ - r₁; have hδ : 0 < δ := sub_pos.mpr hr₁₂; rcases eq_or_lt_of_le hN with rfl | h4
  · refine ⟨(2 * Real.pi * δ ^ 2)⁻¹, by positivity, fun x' hx' y' hy' hy_lo ↦ ?_⟩
    rw [equatorialGreenKernel_three, TauCeti.planarGreenKernel_def,
      TauCeti.planarNewtonianKernel_def, TauCeti.planarNewtonianKernel_def]
    set a : ℂ := orthonormalBasisOneI.repr.symm x'; set z : ℂ := orthonormalBasisOneI.repr.symm y'
    have ha_lt : ‖a‖ < r₁ := by rw [LinearIsometryEquiv.norm_map]; exact mem_ball_zero_iff.mp hx'
    have hz_eq : ‖z‖ = ‖y'‖ := LinearIsometryEquiv.norm_map _ y'
    have hza_lo : δ ≤ ‖z - a‖ := by linarith [norm_sub_norm_le z a, hz_eq]
    have hA_pos : 0 < ‖z - a‖ ^ 2 := sq_pos_of_pos (hδ.trans_le hza_lo)
    have hdiff := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub z a
    have hB_pos : 0 < ‖1 - starRingEnd ℂ a * z‖ ^ 2 := by
      linarith [mul_nonneg (by nlinarith [mem_ball_zero_iff.mp hy', norm_nonneg y', hz_eq] :
        0 ≤ 1 - ‖z‖ ^ 2) (by nlinarith [norm_nonneg a] : 0 ≤ 1 - ‖a‖ ^ 2)]
    have hlog : Real.log ‖1 - starRingEnd ℂ a * z‖ - Real.log ‖z - a‖ ≤ (1 - ‖y'‖) / δ ^ 2 := by
      have h2 : 2 * (Real.log ‖1 - starRingEnd ℂ a * z‖ - Real.log ‖z - a‖) =
          Real.log (‖1 - starRingEnd ℂ a * z‖ ^ 2 / ‖z - a‖ ^ 2) := by
        rw [Real.log_div hB_pos.ne' hA_pos.ne', Real.log_pow, Real.log_pow]; ring
      have hle1 := Real.log_le_sub_one_of_pos (div_pos hB_pos hA_pos)
      rw [div_sub_one hA_pos.ne', hdiff, hz_eq] at hle1
      have hnum : (1 - ‖y'‖ ^ 2) * (1 - ‖a‖ ^ 2) ≤ 2 * (1 - ‖y'‖) := (mul_le_of_le_one_right
        (by nlinarith [mem_ball_zero_iff.mp hy', norm_nonneg y'])
        (by nlinarith [sq_nonneg ‖a‖])).trans
        (by nlinarith [mem_ball_zero_iff.mp hy', norm_nonneg y'])
      have hquot := (div_le_div_of_nonneg_right hnum hA_pos.le).trans (div_le_div_of_nonneg_left
        (by linarith [mem_ball_zero_iff.mp hy']) (sq_pos_of_pos hδ) (pow_le_pow_left₀ hδ.le hza_lo
        2))
      linarith [show (2 * (1 - ‖y'‖)) / δ ^ 2 = 2 * ((1 - ‖y'‖) / δ ^ 2) by ring]
    calc -(2 * Real.pi)⁻¹ * Real.log ‖z - a‖ - -(2 * Real.pi)⁻¹ * Real.log ‖1 - starRingEnd ℂ a * z‖
        = (2 * Real.pi)⁻¹ * (Real.log ‖1 - starRingEnd ℂ a * z‖ - Real.log ‖z - a‖) := by ring
      _ ≤ (2 * Real.pi)⁻¹ * ((1 - ‖y'‖) / δ ^ 2) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = (2 * Real.pi * δ ^ 2)⁻¹ * (1 - ‖y'‖) := by field_simp
  · set d := N - 1; have hd_r : (3 : ℝ) ≤ d := by exact_mod_cast (by omega : 3 ≤ d)
    set cd : ℝ := ((d : ℝ) * ((d : ℝ) - 2) * volume.real (ball (0 : Euc d) 1))⁻¹
    have hcd_nn : 0 ≤ cd := inv_nonneg.mpr (mul_nonneg (by nlinarith)
      (TauCeti.volume_real_unitBall_pos d).le)
    set p : ℝ := (2 - (d : ℝ)) / 2
    have hC_nn : 0 ≤ cd * ((d : ℝ) - 2) * (δ ^ 2) ^ (p - 1) := mul_nonneg (mul_nonneg hcd_nn
      (by linarith)) (Real.rpow_nonneg (sq_nonneg δ) _)
    refine ⟨cd * ((d : ℝ) - 2) * (δ ^ 2) ^ (p - 1), hC_nn, fun x' hx' y' hy' hy_lo ↦ ?_⟩
    rw [equatorialGreenKernel_of_four_le h4, TauCeti.ballGreenKernel_def,
      TauCeti.newtonianKernel_def, TauCeti.ballGreenCorrector_def, ← Real.sq_rpow_div_two
      (norm_nonneg (y' - x'))]
    set a : ℝ := ‖y' - x'‖ ^ 2; set b : ℝ := ‖x'‖ ^ 2 * ‖y'‖ ^ 2 - 2 * ⟪x', y'⟫_ℝ + 1
    have ha_lo : δ ^ 2 ≤ a := pow_le_pow_left₀ hδ.le
      (by linarith [mem_ball_zero_iff.mp hx', norm_sub_norm_le y' x']) 2
    have ha_pos : 0 < a := (sq_pos_of_pos hδ).trans_le ha_lo
    have hdiff : b - a = (1 - ‖x'‖ ^ 2) * (1 - ‖y'‖ ^ 2) := by
      dsimp only [a, b]; rw [norm_sub_sq_real, real_inner_comm x' y']; ring
    have hx_lt1 : ‖x'‖ < 1 := (mem_ball_zero_iff.mp hx').trans (hr₁₂.trans hr₂)
    have hy_lt1 : ‖y'‖ < 1 := mem_ball_zero_iff.mp hy'
    have hab_le : a ≤ b := by
      linarith [show 0 ≤ b - a by
        rw [hdiff]
        exact mul_nonneg (by nlinarith [norm_nonneg x']) (by nlinarith [norm_nonneg y'])]
    have hdiff_le : b - a ≤ 2 * (1 - ‖y'‖) := by
      rw [hdiff]; exact (mul_le_of_le_one_left (by nlinarith [norm_nonneg y'])
        (by nlinarith [sq_nonneg ‖x'‖])).trans (by nlinarith [norm_nonneg y'])
    change cd * a ^ p - cd * b ^ p ≤ _; rcases eq_or_lt_of_le hab_le with hab | hab
    · rw [hab, sub_self]; exact mul_nonneg hC_nn (by linarith)
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p) (fun t : ℝ ↦ p * t ^
        (p - 1)) hab (fun t ht ↦ (continuousAt_id.rpow_const (Or.inl (ha_pos.trans_le
        ht.1).ne')).continuousWithinAt)
        (fun t ht ↦ by
          simpa using (hasDerivAt_id t).rpow_const (p := p) (Or.inl (ha_pos.trans ht.1).ne'))
      have hba_pos : 0 < b - a := sub_pos.mpr hab
      have hsub_p : a ^ p - b ^ p = (-p) * c ^ (p - 1) * (b - a) := by
        rw [eq_div_iff hba_pos.ne'] at hslope; linarith
      have hc_pow : c ^ (p - 1) ≤ (δ ^ 2) ^ (p - 1) := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos
        hδ) (ha_lo.trans hc.1.le) (by dsimp [p]; linarith)
      rw [← mul_sub, hsub_p, show -p = ((d : ℝ) - 2) / 2 by dsimp [p]; ring]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hc_pow (by linarith))
        hdiff_le hba_pos.le (mul_nonneg (by linarith) (Real.rpow_nonneg (sq_nonneg δ) _)))
        hcd_nn).trans_eq (by ring)

/-- Dirichlet Green potential $\int_D G_D(x'; y') f(y')\,dy'$ on $D$ ($0$ outside $D$). -/
def equatorialGreenPotential (hN : 3 ≤ N) (f : EuclideanSpace ℝ (Fin (N - 1)) → ℝ) (x' :
    EuclideanSpace ℝ (Fin (N - 1))) : ℝ := if ‖x'‖ < 1 then ∫ y' in ball 0 1, equatorialGreenKernel
    hN x' y' * f y' else 0
theorem equatorialGreenPotential_def (hN : 3 ≤ N) (f : EuclideanSpace ℝ (Fin (N - 1)) → ℝ) (x' :
    EuclideanSpace ℝ (Fin (N - 1))) : equatorialGreenPotential hN f x' =
      if ‖x'‖ < 1 then ∫ y' in ball 0 1, equatorialGreenKernel hN x' y' * f y' else 0 := by rfl
theorem equatorialGreenPotential_of_mem_ball (hN : 3 ≤ N) (f : EuclideanSpace ℝ (Fin (N - 1)) → ℝ)
    {x' : EuclideanSpace ℝ (Fin (N - 1))} (hx' : x' ∈ ball 0 1) : equatorialGreenPotential hN f x'
    = ∫ y' in ball 0 1, equatorialGreenKernel hN x' y' * f y' := by
  simp [equatorialGreenPotential_def, mem_ball_zero_iff.mp hx']
theorem equatorialGreenPotential_of_mem_sphere (hN : 3 ≤ N) (f : EuclideanSpace ℝ (Fin (N -
    1)) → ℝ) {x' : EuclideanSpace ℝ (Fin (N - 1))} (hx' : x' ∈ sphere 0 1) :
    equatorialGreenPotential hN f x' = 0 := by
  simp [equatorialGreenPotential_def, mem_sphere_zero_iff_norm.mp hx']

/-- Integrability of $G_D(x'; \cdot) f$ on $D$ under $|f(y')| \le M (1 - \|y'\|)^{-1}$. -/
theorem integrableOn_equatorialGreenKernel_mul_of_le_inv_one_sub (hN : 3 ≤ N) {f : EuclideanSpace ℝ
    (Fin (N - 1)) → ℝ} (hf_meas : AEStronglyMeasurable f (volume.restrict (ball 0 1))) {M : ℝ}
    (hf_bd : ∀ y' ∈ ball 0 1, |f y'| ≤ M * (1 - ‖y'‖)⁻¹) {x' : EuclideanSpace ℝ (Fin (N - 1))} (hx'
    : x' ∈ ball 0 1) : IntegrableOn (fun y' ↦ equatorialGreenKernel hN x' y' * f y') (ball 0 1) :=
    by
  have hG_meas : Measurable (equatorialGreenKernel hN x') := (measurable_equatorialGreenKernel
    hN).comp (measurable_const.prodMk measurable_id)
  refine (((integrableOn_equatorialGreenKernel_inv_one_sub_norm hN hx').1).const_mul |M|).mono'
    (hG_meas.aestronglyMeasurable.mul hf_meas) ?_
  filter_upwards [ae_ne_on_ball (by omega) x', ae_restrict_mem measurableSet_ball] with y' hne hy'
  have hG0 := equatorialGreenKernel_nonneg hN hx' hy' hne
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hG0]
  exact (mul_le_mul_of_nonneg_left ((hf_bd y' hy').trans (mul_le_mul_of_nonneg_right (le_abs_self
    M) (inv_nonneg.mpr (sub_nonneg.mpr (mem_ball_zero_iff.mp hy').le)))) hG0).trans_eq (by ring)

/-- Boundary decay $|Z_2(x')| \le 4 M \sqrt{1 - \|x'\|^2}$ on $\overline{D}$. -/
theorem abs_equatorialGreenPotential_le (hN : 3 ≤ N) {f : EuclideanSpace ℝ (Fin (N - 1)) → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (ball 0 1))) {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀
    y' ∈ ball 0 1, |f y'| ≤ M * (1 - ‖y'‖)⁻¹) {x' : EuclideanSpace ℝ (Fin (N - 1))} (hx' : x' ∈
    closedBall 0 1) : |equatorialGreenPotential hN f x'| ≤ 4 * M * Real.sqrt (1 - ‖x'‖ ^ 2) := by
  rw [← ball_union_sphere] at hx'; rcases hx' with hx_ball | hx_sph
  · rw [equatorialGreenPotential_of_mem_ball hN f hx_ball]
    let μB := volume.restrict (ball (0 : Euc (N - 1)) 1)
    have hint_f := integrableOn_equatorialGreenKernel_mul_of_le_inv_one_sub hN hf_meas hf_bd hx_ball
    have hint_w := (integrableOn_equatorialGreenKernel_inv_one_sub_norm hN hx_ball).1
    have hae_le : (fun y' ↦ |equatorialGreenKernel hN x' y' * f y'|) ≤ᵐ[μB]
        fun y' ↦ M * (equatorialGreenKernel hN x' y' * (1 - ‖y'‖)⁻¹) := by
      filter_upwards [ae_ne_on_ball (by omega) x', ae_restrict_mem measurableSet_ball] with y' hne
        hy'
      have hG0 := equatorialGreenKernel_nonneg hN hx_ball hy' hne; rw [abs_mul, abs_of_nonneg hG0]
      exact (mul_le_mul_of_nonneg_left (hf_bd y' hy') hG0).trans_eq (by ring)
    calc |∫ y', equatorialGreenKernel hN x' y' * f y' ∂μB|
        ≤ ∫ y', M * (equatorialGreenKernel hN x' y' * (1 - ‖y'‖)⁻¹) ∂μB :=
          abs_integral_le_integral_abs.trans (integral_mono_ae hint_f.abs (hint_w.const_mul M)
          hae_le)
      _ ≤ M * (4 * Real.sqrt (1 - ‖x'‖ ^ 2)) := by
          rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left
            (integral_equatorialGreenKernel_inv_one_sub_norm_le hN hx_ball) hM
      _ = 4 * M * Real.sqrt (1 - ‖x'‖ ^ 2) := by ring
  · rw [equatorialGreenPotential_of_mem_sphere hN f hx_sph, abs_zero]; positivity

/-- `equatorialGreenPotential hN f` solves $-\Delta Z_2 = f$ in $D$, $Z_2 = 0$ on $\partial D$,
when $f \in C^2(D)$ satisfies $|f(y')| \le M (1 - \|y'\|)^{-1}$. -/
theorem isEquatorialPoissonSolution_equatorialGreenPotential (hN : 3 ≤ N) {f : EuclideanSpace ℝ
    (Fin (N - 1)) → ℝ} (hf : ContDiffOn ℝ 2 f (ball 0 1)) {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ y' ∈ ball
    0 1, |f y'| ≤ M * (1 - ‖y'‖)⁻¹) : IsEquatorialPoissonSolution f (fun _ ↦ 0)
    (equatorialGreenPotential hN f) := by
  have hf_meas : AEStronglyMeasurable f (volume.restrict (ball 0 1)) :=
    hf.continuousOn.aestronglyMeasurable measurableSet_ball
  have hint_interior : ∀ x₀ ∈ ball (0 : Euc (N - 1)) 1, ContDiffAt ℝ 2 (equatorialGreenPotential hN
    f) x₀ ∧
        -Δ (equatorialGreenPotential hN f) x₀ = f x₀ := by
    intro x₀ hx₀; have hx₀_lt : ‖x₀‖ < 1 := mem_ball_zero_iff.mp hx₀
    set r₁ : ℝ := (‖x₀‖ + 1) / 2; set r₂ : ℝ := (r₁ + 1) / 2; set r₃ : ℝ := (r₂ + 1) / 2
    have hr₁ : 0 < r₁ := by dsimp [r₁]; linarith [norm_nonneg x₀]
    have hr₁₂ : r₁ < r₂ := by dsimp [r₂, r₁]; linarith
    have hr₂₃ : r₂ < r₃ := by dsimp [r₃, r₂, r₁]; linarith
    have hr₃ : r₃ < 1 := by dsimp [r₃, r₂, r₁]; linarith
    have hx₀_r₁ : x₀ ∈ ball 0 r₁ := by rw [mem_ball_zero_iff]; dsimp [r₁]; linarith
    have hsub1 : ball (0 : Euc (N - 1)) r₁ ⊆ ball 0 1 := ball_subset_ball (by linarith)
    let χ : ContDiffBump (0 : Euc (N - 1)) := ⟨r₂, r₃, hr₁.trans hr₁₂, hr₂₃⟩
    let g₁ (y' : Euc (N - 1)) := χ y' • f y'; let g₂ (y' : Euc (N - 1)) := f y' - g₁ y'
    have hg₁_cd : ContDiff ℝ (2 : ℕ∞) g₁ := hf.contDiff_smul_of_tsupport_subset isOpen_ball
      χ.contDiff.contDiffOn (χ.tsupport_eq ▸ closedBall_subset_ball hr₃)
    obtain ⟨hsol₁, hint₁⟩ := poissonSol_compactSupport hN hr₃ hg₁_cd
      ((Function.support_smul_subset_left _ _).trans (χ.tsupport_eq ▸ subset_tsupport _))
    rw [isEquatorialPoissonSolution_def] at hsol₁; obtain ⟨_, hu₁_cd, hu₁_lap, _⟩ := hsol₁
    have hg₂_meas : AEStronglyMeasurable g₂ (volume.restrict (ball 0 1)) := hf_meas.sub
      hg₁_cd.continuous.aestronglyMeasurable
    have hg₂_zero : ∀ y' ∈ closedBall 0 r₂, g₂ y' = 0 := fun y' hy' ↦ by
      simp [g₂, g₁, χ.one_of_mem_closedBall hy']
    have hg₂_bd : ∀ y' ∈ ball 0 1, |g₂ y'| ≤ M * (1 - ‖y'‖)⁻¹ := fun y' hy' ↦ by
      rw [show g₂ y' = (1 - χ y') * f y' by dsimp [g₂, g₁]; ring, abs_mul,
        abs_of_nonneg (sub_nonneg.mpr χ.le_one)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [χ.nonneg' y'])).trans (hf_bd y' hy')
    obtain ⟨C, hC0, hC_bd⟩ := exists_green_le_one_sub hN hr₁ hr₁₂ (hr₂₃.trans hr₃)
    let U : Opens (Euc (N - 1)) := ⟨ball 0 r₁, isOpen_ball⟩
    have hu₂_harm : HarmonicOnNhd (fun x' ↦ ∫ y' in ball 0 1, equatorialGreenKernel hN x' y' * g₂
      y') U := harmonicOnNhd_setIntegral measurableSet_ball measure_ball_lt_top.ne
      ((measurable_equatorialGreenKernel hN).aestronglyMeasurable.mul hg₂_meas.comp_snd) (fun _ _ ↦
      ((measurable_equatorialGreenKernel hN).comp (measurable_const.prodMk
      measurable_id)).aestronglyMeasurable.mul hg₂_meas) (B := C * M)
        (fun x' hx' y' hy' ↦ by
          by_cases hy_r₂ : y' ∈ closedBall 0 r₂
          · rw [hg₂_zero y' hy_r₂, mul_zero, norm_zero]; exact mul_nonneg hC0 hM
          · have hy_lo : r₂ ≤ ‖y'‖ := le_of_lt (not_le.mp (mt mem_closedBall_zero_iff.mpr hy_r₂))
            have hG0 := equatorialGreenKernel_nonneg hN (hsub1 hx') hy' fun h ↦ by
              have := mem_ball_zero_iff.mp hx'; rw [h] at this; linarith
            have hy1 : 0 < 1 - ‖y'‖ := sub_pos.mpr (mem_ball_zero_iff.mp hy')
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hG0]
            exact (mul_le_mul (hC_bd x' hx' y' hy' hy_lo) (hg₂_bd y' hy') (abs_nonneg _)
              (mul_nonneg hC0 hy1.le)).trans_eq (by field_simp))
        (fun y' hy' ↦ by
          by_cases hy_r₂ : y' ∈ closedBall 0 r₂
          · simp only [hg₂_zero y' hy_r₂, mul_zero]; exact fun _ _ ↦ harmonicAt_const _
          · refine harmonicOnNhd_mul_const ((harmonicOnNhd_green_left hN hy').mono fun x' hx' ↦
              ⟨hsub1 hx', fun h ↦ hy_r₂ ?_⟩) (g₂ y')
            rw [← h, mem_closedBall_zero_iff]; exact (mem_ball_zero_iff.mp hx').le.trans hr₁₂.le)
    let u₁ := fun z' ↦ ∫ y' in ball 0 1, equatorialGreenKernel hN z' y' * g₁ y'
    let u₂ := fun z' ↦ ∫ y' in ball 0 1, equatorialGreenKernel hN z' y' * g₂ y'
    have hev : equatorialGreenPotential hN f =ᶠ[𝓝 x₀] u₁ + u₂ := by
      filter_upwards [isOpen_ball.mem_nhds hx₀_r₁] with z' hz'
      rw [equatorialGreenPotential_of_mem_ball hN f (hsub1 hz'), Pi.add_apply, ← integral_add
        (hint₁ z' (ball_subset_closedBall (hsub1 hz')))
        (integrableOn_equatorialGreenKernel_mul_of_le_inv_one_sub hN hg₂_meas hg₂_bd (hsub1 hz'))]
      exact setIntegral_congr_fun measurableSet_ball fun y' _ ↦ by dsimp only [g₂]; ring
    have hu₁_at : ContDiffAt ℝ 2 u₁ x₀ := hu₁_cd.contDiffAt (isOpen_ball.mem_nhds hx₀)
    have hu₂_at : ContDiffAt ℝ 2 u₂ x₀ := (hu₂_harm x₀ hx₀_r₁).1
    refine ⟨(hu₁_at.add hu₂_at).congr_of_eventuallyEq hev, ?_⟩
    rw [(laplacian_congr_nhds hev).eq_of_nhds, hu₁_at.laplacian_add hu₂_at, (hu₂_harm x₀
      hx₀_r₁).2.self_of_nhds, Pi.zero_apply, add_zero, hu₁_lap x₀ hx₀]
    simp [g₁, χ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp
      hx₀_r₁).le.trans hr₁₂.le))]
  rw [isEquatorialPoissonSolution_def]
  refine ⟨?_, fun x' hx' ↦ (hint_interior x' hx').1.contDiffWithinAt, fun x' hx' ↦ (hint_interior
    x' hx').2, fun x' hx' ↦ equatorialGreenPotential_of_mem_sphere hN f hx'⟩
  intro x' hx'; rw [← ball_union_sphere] at hx'; rcases hx' with hx_ball | hx_sph
  · exact (hint_interior x' hx_ball).1.continuousAt.continuousWithinAt
  · rw [ContinuousWithinAt, equatorialGreenPotential_of_mem_sphere hN f hx_sph]
    let maj (z' : Euc (N - 1)) : ℝ := 4 * M * Real.sqrt (1 - ‖z'‖ ^ 2)
    have hmaj_tend : Tendsto maj (𝓝[closedBall 0 1] x') (𝓝 0) := by
      simpa [maj, mem_sphere_zero_iff_norm.mp hx_sph] using
        (by dsimp [maj]; fun_prop : ContinuousAt maj x').tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hmaj_tend.neg) hmaj_tend
      (eventually_of_mem self_mem_nhdsWithin fun z' hz' ↦ (abs_le.mp
      (abs_equatorialGreenPotential_le hN hf_meas hM hf_bd hz')).1) (eventually_of_mem
      self_mem_nhdsWithin fun z' hz' ↦ (abs_le.mp (abs_equatorialGreenPotential_le hN hf_meas hM
      hf_bd hz')).2)

/-- Uniqueness on $\overline{D}$ for classical solutions of the equatorial Poisson problem. -/
theorem eqOn_of_isEquatorialPoissonSolution (hN : 2 ≤ N) {f ψ Z₁ Z₂ : EuclideanSpace ℝ (Fin (N -
    1)) → ℝ} (h₁ : IsEquatorialPoissonSolution f ψ Z₁) (h₂ : IsEquatorialPoissonSolution f ψ Z₂) :
    EqOn Z₁ Z₂ (closedBall 0 1) := by
  rw [isEquatorialPoissonSolution_def] at h₁ h₂
  obtain ⟨hc₁, hd₁, hl₁, hb₁⟩ := h₁; obtain ⟨hc₂, hd₂, hl₂, hb₂⟩ := h₂
  exact @TauCeti.eqOn_of_laplacian_eqOn_of_eqOn_frontier _ _ _ _ (nontriv_euc hN) (closedBall 0 1)
    Z₁ Z₂ (isCompact_closedBall 0 1) hc₁ hc₂ (fun x' hx' ↦ hd₁.contDiffAt (isOpen_ball.mem_nhds
    (by rwa [interior_closedBall _ one_ne_zero] at hx'))) (fun x' hx' ↦ hd₂.contDiffAt
    (isOpen_ball.mem_nhds (by rwa [interior_closedBall _ one_ne_zero] at hx')))
    (fun x' hx' ↦ by
      rw [interior_closedBall _ one_ne_zero] at hx'; linarith [hl₁ x' hx', hl₂ x' hx'])
    (fun x' hx' ↦ by rw [frontier_closedBall _ one_ne_zero] at hx'; rw [hb₁ x' hx', hb₂ x' hx'])

/-- Classical existence and uniqueness on $\overline{D}$ for $-\Delta_{x'} Z = f$ in $D$,
$Z = \psi$ on $\partial D$, when $f \in C^2(D)$ obeys $|f(y')| \le M (1 - \|y'\|)^{-1}$. -/
theorem existsUnique_equatorialPoissonSolution (hN : 3 ≤ N) {f ψ : EuclideanSpace ℝ (Fin (N - 1)) →
    ℝ} (hf : ContDiffOn ℝ 2 f (ball 0 1)) {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ y' ∈ ball 0 1, |f y'| ≤ M
    * (1 - ‖y'‖)⁻¹) (hψ : ContinuousOn ψ (sphere 0 1)) : ∃ Z : EuclideanSpace ℝ (Fin (N - 1)) → ℝ,
    IsEquatorialPoissonSolution f ψ Z ∧ (∀ x' ∈ ball 0 1, Z x' = equatorialGreenPotential hN f x' +
    TauCeti.ballPoissonIntegral (fun y : sphere (0 : EuclideanSpace ℝ (Fin (N - 1))) 1 ↦ ψ y) x') ∧
    ∀ Z', IsEquatorialPoissonSolution f ψ Z' → EqOn Z' Z (closedBall 0 1) := by
  obtain ⟨Z₁, hZ₁_harm, hZ₁_cont, hZ₁_sph, hZ₁_eq⟩ :=
    TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eq (g := fun y : sphere (0 : Euc (N -
    1)) 1 ↦ ψ y) (hψ.comp_continuous continuous_subtype_val fun y ↦ y.2)
  have hZ₂ := isEquatorialPoissonSolution_equatorialGreenPotential hN hf hM hf_bd
  rw [isEquatorialPoissonSolution_def] at hZ₂; obtain ⟨hZ₂_cont, hZ₂_cd, hZ₂_lap, hZ₂_sph⟩ := hZ₂
  let Z := fun x' ↦ equatorialGreenPotential hN f x' + Z₁ x'
  have hZ_sol : IsEquatorialPoissonSolution f ψ Z := by
    rw [isEquatorialPoissonSolution_def]
    refine ⟨hZ₂_cont.add hZ₁_cont, hZ₂_cd.add hZ₁_harm.contDiffOn, fun x' hx' ↦ ?_,
      fun x' hx' ↦ by dsimp [Z]; rw [hZ₂_sph x' hx', zero_add]; exact hZ₁_sph ⟨x', hx'⟩⟩
    change -Δ (equatorialGreenPotential hN f + Z₁) x' = f x'
    rw [(hZ₂_cd.contDiffAt (isOpen_ball.mem_nhds hx')).laplacian_add (hZ₁_harm x' hx').1, (hZ₁_harm
      x' hx').2.self_of_nhds, Pi.zero_apply, add_zero]
    exact hZ₂_lap x' hx'
  refine ⟨Z, hZ_sol, fun x' hx' ↦ by dsimp [Z]; rw [hZ₁_eq hx'],
    fun Z' hZ' ↦ eqOn_of_isEquatorialPoissonSolution (by omega) hZ' hZ_sol⟩

/-- Green–Poisson representation formula on $D$ for any classical solution $Z$ of the equatorial
Poisson problem with $(1 - \|y'\|)^{-1}$-bounded right-hand side. -/
theorem eq_greenPotential_add_poissonIntegral_of_isEquatorialPoissonSolution (hN : 3 ≤ N) {f ψ Z :
    EuclideanSpace ℝ (Fin (N - 1)) → ℝ} (hf : ContDiffOn ℝ 2 f (ball 0 1)) {M : ℝ} (hM : 0 ≤ M)
    (hf_bd : ∀ y' ∈ ball 0 1, |f y'| ≤ M * (1 - ‖y'‖)⁻¹) (hψ : ContinuousOn ψ (sphere 0 1)) (hZ :
    IsEquatorialPoissonSolution f ψ Z) {x' : EuclideanSpace ℝ (Fin (N - 1))} (hx' : x' ∈ ball 0 1)
    : Z x' = (∫ y' in ball 0 1, equatorialGreenKernel hN x' y' * f y') +
    TauCeti.ballPoissonIntegral (fun y : sphere (0 : EuclideanSpace ℝ (Fin (N - 1))) 1 ↦ ψ y) x' :=
    by
  obtain ⟨Z₀, _, hZ₀_ball, huniq⟩ := existsUnique_equatorialPoissonSolution hN hf hM hf_bd hψ
  rw [huniq Z hZ (ball_subset_closedBall hx'), hZ₀_ball x' hx',
    equatorialGreenPotential_of_mem_ball hN f hx']

end Papers.arxiv_2212_00413
