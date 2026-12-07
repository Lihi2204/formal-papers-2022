/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikashkali Midya, "Topological directed
   amplification", arXiv:2206.11879 (v2), https://arxiv.org/abs/2206.11879, DOI:
   https://doi.org/10.1103/PhysRevA.106.053513. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.TransientGrowth.KreissTheorem
public import PaperLib.Analysis.Matrix.TransientGrowth.SpijkerBound
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Papers.arxiv_2206_11879.Defs
public import Papers.arxiv_2206_11879.HatanoNelsonLattice
public import TauCeti.Analysis.Contour.Winding.Number.Basic

import PaperLib.Analysis.Matrix.NumericalRange
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Pseudospectra, Topological Protection, Kreiss Bounds, and SVD Optimal State

Formalization of Sections III (pseudospectrum and Kreiss matrix bounds, lines 174–199) and IV
(SVD optimal initial condition and left-edge non-amplification, lines 203–207, Figs. 1(c)–(d),
2, and 3) of Bikashkali Midya, *Topological directed amplification* (`arXiv:2206.11879v2`,
Physical Review A 106, 053513, 2022), proved under standard Lean axioms:

1. **Open vs. closed pseudospectrum, convergence, and boundary erratum**: perturbation
   characterization `mem_pseudospectrum_hatanoNelson_iff_pert`, spectral inclusion
   `spectrum_subset_pseudospectrum_hatanoNelson`, intersection limit
   `iInter_pseudospectrum_hatanoNelson`, Hausdorff shrinking as `ε → 0⁺`, and the boundary
   witness `erratum_closed_vs_open_pseudospectrum`.
2. **Normal vs. nonnormal pseudospectrum, filled-ellipse quasimodes, and PBC-limit erratum**:
   exact `ε`-ball union for `g = 0` (`mem_pseudospectrum_hatanoNelson_zero_iff`), gain-plane
   exclusion `pseudospectrum_hatanoNelson_zero_im_lt_zero` for `ε ≤ γ`, large-`N` filled-ellipse
   quasimode theorem `exists_mem_pseudospectrum_of_mem_pbcEllipseInterior`, gain-region
   protrusion `exists_im_pos_mem_pseudospectrum_hatanoNelson` for `0 ≤ γ < 2 sinh g`, and the
   limit witness `erratum_pseudospectrum_limit_ne_pbc`.
3. **Topological protection and Kreiss amplification bracket**: positive winding `W = +1` on
   `σ_ε(H_g)` for small `ε` (`exists_pos_forall_mem_pseudospectrum_windingNumber_eq_one`),
   gauge propagator conjugation `propagator_eq_gaugeMatrix_mul`, `kreissConstHN_zero_eq_one`, the
   two-sided Kreiss bracket `kreissConstHN ≤ sSup P_max ≤ e N kreissConstHN`, and strict
   amplification for `kreissConstHN > 1`.
4. **SVD optimal initial profile and left-edge non-amplification**: attainment of
   `maxPower N g γ t` by the principal right-singular vector (`exists_svd_optimal_initial`),
   uniform decay `power_leftEdge_le_exp` and non-amplification `power_leftEdge_le_one` of the
   left-edge site excitation for `g ≥ 0`, and sufficiency failure of nonnormality alone
   (`not_isStarNormal_and_leftEdge_le_one`).

## Source correspondence

- `manuscript.tex` (`arXiv:2206.11879v2`):
  - Section III, lines 174–181 & Fig. 1(c)–(d): `mem_pseudospectrum_hatanoNelson_iff_pert`,
    `spectrum_subset_pseudospectrum_hatanoNelson`, `iInter_pseudospectrum_hatanoNelson`,
    `exists_pos_forall_mem_pseudospectrum_exists_norm_sub_lt`,
    `erratum_closed_vs_open_pseudospectrum`, `mem_pseudospectrum_hatanoNelson_zero_iff`,
    `pseudospectrum_hatanoNelson_zero_im_lt_zero`,
    `exists_mem_pseudospectrum_of_mem_pbcEllipseInterior`,
    `exists_im_pos_mem_pseudospectrum_hatanoNelson`, `erratum_pseudospectrum_limit_ne_pbc`,
    `exists_pos_forall_mem_pseudospectrum_windingNumber_eq_one`.
  - Section III, lines 182–187 & Fig. 2: `kreissConstHN_zero_eq_one`,
    `kreissConstHN_le_sSup_maxPower`, `sSup_maxPower_le_exp_one_mul_card_mul_kreissConstHN`,
    `exists_one_lt_maxPower_of_one_lt_kreissConstHN`.
  - Section IV, lines 203–207 & Fig. 3: `exists_svd_optimal_initial`, `power_leftEdge_le_exp`,
    `power_leftEdge_le_one`, `not_isStarNormal_and_leftEdge_le_one`.

## Formalization Notes

- Line 176 of `manuscript.tex` defines `σ_ε^{OBC}(H_g)` via `‖(z - H_g)⁻¹‖ > ε⁻¹` and states
  equivalence with `{z ∈ σ(H_g + H') : ‖H'‖ ≤ ε}`. Under the strict resolvent inequality,
  equivalence holds for strict perturbations `‖H'‖ < ε`, whereas `‖H'‖ ≤ ε` includes boundary
  points at distance `ε` from `σ(H_0)` (`erratum_closed_vs_open_pseudospectrum`).
- Line 178 asserts `lim_{ε → 0, N → ∞} σ_ε^{OBC} = σ^{PBC}`. In fact `σ_ε^{OBC}` fills the
  interior of the PBC spectral ellipse (`exists_mem_pseudospectrum_of_mem_pbcEllipseInterior`),
  and `-iγ ∈ σ(H_g)` for every odd lattice size `N = 2m + 1` at distance `≥ 2 |sinh g|` from
  `σ^{PBC}` (`erratum_pseudospectrum_limit_ne_pbc`).
-/

public section

noncomputable section

open Filter Matrix NormedSpace
open scoped InnerProductSpace Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2206_11879

/-! ### 1. Open vs. Closed Pseudospectrum, Convergence, and Boundary Erratum -/

section PseudospectrumBasics

private lemma isStarNormal_hatanoNelson_zero' (N : ℕ) (γ : ℝ) :
    IsStarNormal (hatanoNelson N 0 γ) := by
  rcases le_or_gt N 1 with hN | hN
  · exact isStarNormal_hatanoNelson_of_le_one hN 0 γ
  · exact (isStarNormal_hatanoNelson_iff hN 0 γ).mpr rfl

private lemma obcEigenvalue_re (N : ℕ) (γ : ℝ) (k : Fin N) :
    (obcEigenvalue N γ k).re =
      2 * Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi / ((N : ℝ) + 1)) := by
  rw [obcEigenvalue_def, show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl, ← Complex.ofReal_mul,
    Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma obcEigenvalue_im (N : ℕ) (γ : ℝ) (k : Fin N) :
    (obcEigenvalue N γ k).im = -γ := by
  rw [obcEigenvalue_def, show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl, ← Complex.ofReal_mul,
    Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma continuousOn_l2_opNorm_resolvent {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    ContinuousOn (fun z : ℂ ↦ ‖(z • (1 : Matrix (Fin N) (Fin N) ℂ) - A)⁻¹‖)
      (spectrum ℂ A)ᶜ := by
  let T : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
    Matrix.toEuclideanCLM (𝕜 := ℂ) A
  let g : ℂ → ℝ := fun z ↦
    ‖Ring.inverse (z • (1 : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) - T)‖
  have heq : Set.EqOn (fun z : ℂ ↦ ‖(z • (1 : Matrix (Fin N) (Fin N) ℂ) - A)⁻¹‖) g
      (spectrum ℂ A)ᶜ := by
    intro z hz
    have hunit : IsUnit (z • (1 : Matrix (Fin N) (Fin N) ℂ) - A) := by
      simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hz
    have hdet : IsUnit (z • (1 : Matrix (Fin N) (Fin N) ℂ) - A).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hunit
    have hL : Matrix.toEuclideanCLM (𝕜 := ℂ) (z • (1 : Matrix (Fin N) (Fin N) ℂ) - A)⁻¹ *
        (z • (1 : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) - T) = 1 := by
      have hmap := congrArg (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ))
        (Matrix.nonsing_inv_mul _ hdet)
      simpa [map_mul, map_sub, map_smul, map_one, T] using hmap
    have hR : (z • (1 : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) - T) *
        Matrix.toEuclideanCLM (𝕜 := ℂ) (z • (1 : Matrix (Fin N) (Fin N) ℂ) - A)⁻¹ = 1 := by
      have hmap := congrArg (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ))
        (Matrix.mul_nonsing_inv _ hdet)
      simpa [map_mul, map_sub, map_smul, map_one, T] using hmap
    let u : (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))ˣ :=
      ⟨z • 1 - T, Matrix.toEuclideanCLM (𝕜 := ℂ) (z • (1 : Matrix (Fin N) (Fin N) ℂ) - A)⁻¹,
        hR, hL⟩
    dsimp only [g]
    rw [show
        Ring.inverse (z • (1 : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) - T) =
          Matrix.toEuclideanCLM (𝕜 := ℂ) (z • (1 : Matrix (Fin N) (Fin N) ℂ) - A)⁻¹ from by
      simpa [u] using Ring.inverse_unit u, Matrix.l2_opNorm_toEuclideanCLM]
  have hcont : ContinuousOn g (spectrum ℂ A)ᶜ := by
    intro z₀ hz₀
    have hunit : IsUnit (z₀ • (1 : Matrix (Fin N) (Fin N) ℂ) - A) := by
      simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hz₀
    have hunitT :
        IsUnit (z₀ • (1 : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) - T) := by
      have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) (z₀ • (1 : Matrix (Fin N) (Fin N) ℂ) - A) =
          z₀ • (1 : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) - T := by
        simp [T, map_sub, map_smul, map_one]
      rw [← h1]
      exact hunit.map (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ))
    obtain ⟨u, hu⟩ := hunitT
    have hlin : Continuous (fun z : ℂ ↦
        z • (1 : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) - T) :=
      (continuous_id.smul continuous_const).sub continuous_const
    exact ((NormedRing.inverse_continuousAt u).comp_of_eq hlin.continuousAt
      hu.symm).norm.continuousWithinAt
  exact hcont.congr heq

private lemma exists_pseudospectrum_subset_of_isOpen {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    {U : Set ℂ} (hU : IsOpen U) (hspec : spectrum ℂ A ⊆ U) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, A.pseudospectrum ε ⊆ U := by
  let K : Set ℂ := Metric.closedBall (0 : ℂ) (‖A‖ + 1) \ U
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) (‖A‖ + 1)).diff hU
  rcases K.eq_empty_or_nonempty with hK_empty | _
  · refine ⟨1, zero_lt_one, fun ε hε z hz ↦ ?_⟩
    have hnorm : ‖z‖ ≤ ‖A‖ + 1 :=
      (Matrix.norm_le_of_mem_pseudospectrum hz).trans (by linarith [hε.2])
    by_contra hzU
    have hzK : z ∈ K := ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hnorm, hzU⟩
    rw [hK_empty] at hzK
    exact hzK
  · have hK_sub : K ⊆ (spectrum ℂ A)ᶜ := fun z hz hmem ↦ hz.2 (hspec hmem)
    have hcont : ContinuousOn (fun z : ℂ ↦ ‖(z • (1 : Matrix (Fin N) (Fin N) ℂ) - A)⁻¹‖) K :=
      (continuousOn_l2_opNorm_resolvent A).mono hK_sub
    have hbdd : BddAbove ((fun z : ℂ ↦ ‖(z • (1 : Matrix (Fin N) (Fin N) ℂ) - A)⁻¹‖) '' K) :=
      (hK.image_of_continuousOn hcont).bddAbove
    let M : ℝ := max (sSup ((fun z : ℂ ↦ ‖(z • (1 : Matrix (Fin N) (Fin N) ℂ) - A)⁻¹‖) '' K)) 0
    have hM0 : 0 ≤ M := le_max_right _ _
    refine ⟨min 1 (M + 1)⁻¹, lt_min zero_lt_one (inv_pos.mpr (by linarith)), fun ε hε z hz ↦ ?_⟩
    have hε1 : ε < 1 := hε.2.trans_le (min_le_left _ _)
    have hεM : ε < (M + 1)⁻¹ := hε.2.trans_le (min_le_right _ _)
    have hnorm : ‖z‖ ≤ ‖A‖ + 1 := (Matrix.norm_le_of_mem_pseudospectrum hz).trans (by linarith)
    by_contra hzU
    have hzK : z ∈ K := ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hnorm, hzU⟩
    have hleM : ‖(z • (1 : Matrix (Fin N) (Fin N) ℂ) - A)⁻¹‖ ≤ M :=
      (le_csSup hbdd ⟨z, hzK, rfl⟩).trans (le_max_left _ _)
    rw [Matrix.mem_pseudospectrum_iff] at hz
    rcases hz.2 with hspec_z | hlt_z
    · exact hK_sub hzK hspec_z
    · have hmul : (M + 1) * ε < 1 := by
        have hm := mul_lt_mul_of_pos_left hεM (by linarith : 0 < M + 1)
        rwa [mul_inv_cancel₀ (by linarith)] at hm
      have hinv_lt : M + 1 < ε⁻¹ := by rw [← one_div]; exact (lt_div_iff₀ hε.1).mpr hmul
      linarith

/-- Perturbation characterization of the open `ε`-pseudospectrum of `hatanoNelson N g γ`. -/
theorem mem_pseudospectrum_hatanoNelson_iff_pert {N : ℕ} (g γ ε : ℝ) (z : ℂ) :
    z ∈ (hatanoNelson N g γ).pseudospectrum ε ↔
      ∃ H' : Matrix (Fin N) (Fin N) ℂ, ‖H'‖ < ε ∧ z ∈ spectrum ℂ (hatanoNelson N g γ + H') :=
  Matrix.mem_pseudospectrum_iff_exists_add_spectrum

/-- Every OBC eigenvalue lies in `(hatanoNelson N g γ).pseudospectrum ε` for `0 < ε`. -/
theorem spectrum_subset_pseudospectrum_hatanoNelson {N : ℕ} (g γ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    spectrum ℂ (hatanoNelson N g γ) ⊆ (hatanoNelson N g γ).pseudospectrum ε :=
  Matrix.spectrum_subset_pseudospectrum (hatanoNelson N g γ) hε

/-- Decreasing intersection of open `ε`-pseudospectra equals
`spectrum ℂ (hatanoNelson N g γ)`. -/
theorem iInter_pseudospectrum_hatanoNelson (N : ℕ) (g γ : ℝ) :
    (⋂ ε ∈ Set.Ioi (0 : ℝ), (hatanoNelson N g γ).pseudospectrum ε) =
      spectrum ℂ (hatanoNelson N g γ) := by
  ext z
  simp only [Set.mem_iInter, Set.mem_Ioi]
  constructor
  · intro hz
    by_contra hz_not
    let ε : ℝ := (‖(z • (1 : Matrix (Fin N) (Fin N) ℂ) - hatanoNelson N g γ)⁻¹‖ + 1)⁻¹
    have hmem := hz ε (inv_pos.mpr (by positivity))
    rw [Matrix.mem_pseudospectrum_iff] at hmem
    rcases hmem.2 with hspec | hlt
    · exact hz_not hspec
    · have hinv : ε⁻¹ = ‖(z • (1 : Matrix (Fin N) (Fin N) ℂ) - hatanoNelson N g γ)⁻¹‖ + 1 :=
        inv_inv _
      linarith
  · intro hz ε hε
    exact Matrix.spectrum_subset_pseudospectrum (hatanoNelson N g γ) hε hz

/-- Hausdorff shrinking of `(hatanoNelson N g γ).pseudospectrum ε` into any `δ`-neighborhood of
`spectrum ℂ (hatanoNelson N g γ)` as `ε → 0⁺`. -/
theorem exists_pos_forall_mem_pseudospectrum_exists_norm_sub_lt (N : ℕ) (g γ : ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      ∀ z ∈ (hatanoNelson N g γ).pseudospectrum ε,
        ∃ lam ∈ spectrum ℂ (hatanoNelson N g γ), ‖z - lam‖ < δ := by
  let U : Set ℂ := ⋃ lam ∈ spectrum ℂ (hatanoNelson N g γ), Metric.ball lam δ
  have hU_open : IsOpen U := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hU_sub : spectrum ℂ (hatanoNelson N g γ) ⊆ U := fun lam hlam ↦
    Set.mem_biUnion hlam (Metric.mem_ball_self hδ)
  obtain ⟨ε₀, hε₀, hsub⟩ :=
    exists_pseudospectrum_subset_of_isOpen (hatanoNelson N g γ) hU_open hU_sub
  refine ⟨ε₀, hε₀, fun ε hε z hz ↦ ?_⟩
  obtain ⟨lam, hlam, hball⟩ := Set.mem_iUnion₂.mp (hsub ε hε hz)
  exact ⟨lam, hlam, by simpa [Metric.mem_ball, dist_eq_norm] using hball⟩

/-- **Erratum witness (closed vs. open pseudospectrum, line 176)**: for `1 ≤ N` and `ε > 0`,
`z = obcEigenvalue N γ ⟨0, hN⟩ + ε` lies in `spectrum ℂ (hatanoNelson N 0 γ + H')` for the
boundary perturbation `H' = (ε : ℂ) • 1` with `‖H'‖ ≤ ε`, yet `z` does not belong to the open
pseudospectrum `(hatanoNelson N 0 γ).pseudospectrum ε`. -/
theorem erratum_closed_vs_open_pseudospectrum {N : ℕ} (hN : 1 ≤ N) (γ : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    let z : ℂ := obcEigenvalue N γ ⟨0, hN⟩ + (ε : ℂ)
    (∃ H' : Matrix (Fin N) (Fin N) ℂ,
        ‖H'‖ ≤ ε ∧ z ∈ spectrum ℂ (hatanoNelson N 0 γ + H')) ∧
      z ∉ (hatanoNelson N 0 γ).pseudospectrum ε := by
  intro z
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have : IsStarNormal (hatanoNelson N 0 γ) := isStarNormal_hatanoNelson_zero' N γ
  constructor
  · refine ⟨(ε : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ), ?_, ?_⟩
    · rw [← Matrix.l2_opNorm_toEuclideanCLM, map_smul, map_one, norm_smul,
        Complex.norm_real, Real.norm_of_nonneg hε.le]
      change ε * ‖ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin N))‖ ≤ ε
      exact mul_le_of_le_one_right hε.le ContinuousLinearMap.norm_id_le
    · have hspec0 : obcEigenvalue N γ ⟨0, hN⟩ ∈ spectrum ℂ (hatanoNelson N 0 γ) := by
        rw [spectrum_hatanoNelson]
        exact ⟨⟨0, hN⟩, rfl⟩
      have hmat : z • (1 : Matrix (Fin N) (Fin N) ℂ) -
          (hatanoNelson N 0 γ + (ε : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) =
          obcEigenvalue N γ ⟨0, hN⟩ • (1 : Matrix (Fin N) (Fin N) ℂ) - hatanoNelson N 0 γ := by
        dsimp only [z]
        rw [add_smul]
        abel
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, hmat,
        ← Algebra.algebraMap_eq_smul_one, ← spectrum.mem_iff]
      exact hspec0
  · intro hz
    obtain ⟨_, lam, hlam, hlt⟩ :=
      (Matrix.mem_pseudospectrum_iff_exists_norm_sub_lt_of_isStarNormal
        (hatanoNelson N 0 γ)).mp hz
    rw [spectrum_hatanoNelson] at hlam
    obtain ⟨j, rfl⟩ := hlam
    let θ₀ : ℝ := Real.pi / ((N : ℝ) + 1)
    let θj : ℝ := (((j.1 + 1 : ℕ) : ℝ)) * Real.pi / ((N : ℝ) + 1)
    have hθ₀_nonneg : 0 ≤ θ₀ := by dsimp [θ₀]; positivity
    have hθj_le_pi : θj ≤ Real.pi := by
      dsimp [θj]
      rw [div_le_iff₀ (by positivity)]
      have hj : (((j.1 + 1 : ℕ) : ℝ)) ≤ (N : ℝ) + 1 := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_succ_of_lt j.isLt)
      nlinarith [Real.pi_pos]
    have hθ₀_le_θj : θ₀ ≤ θj := by
      dsimp [θ₀, θj]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have h1 : (1 : ℝ) ≤ (((j.1 + 1 : ℕ) : ℝ)) := by exact_mod_cast Nat.succ_pos j.1
      nlinarith [Real.pi_pos]
    have hcos_le : Real.cos θj ≤ Real.cos θ₀ :=
      Real.strictAntiOn_cos.antitoneOn ⟨hθ₀_nonneg, hθ₀_le_θj.trans hθj_le_pi⟩
        ⟨hθ₀_nonneg.trans hθ₀_le_θj, hθj_le_pi⟩ hθ₀_le_θj
    have hre_diff : (z - obcEigenvalue N γ j).re = 2 * (Real.cos θ₀ - Real.cos θj) + ε := by
      dsimp only [z]
      rw [Complex.sub_re, Complex.add_re, Complex.ofReal_re, obcEigenvalue_re, obcEigenvalue_re]
      dsimp [θ₀, θj]
      simp [one_mul]
      ring
    have hle_norm : (z - obcEigenvalue N γ j).re ≤ ‖z - obcEigenvalue N γ j‖ :=
      RCLike.re_le_norm (z - obcEigenvalue N γ j)
    linarith

end PseudospectrumBasics

/-! ### 2. Normal vs. Nonnormal Pseudospectra, Filled-Ellipse Limit, and PBC Erratum -/

section FilledEllipse

/-- Exact `ε`-ball description of the open pseudospectrum of the normal lattice `H_0`. -/
theorem mem_pseudospectrum_hatanoNelson_zero_iff (N : ℕ) (γ ε : ℝ) (z : ℂ) :
    z ∈ (hatanoNelson N 0 γ).pseudospectrum ε ↔
      0 < ε ∧ ∃ j : Fin N, ‖z - obcEigenvalue N γ j‖ < ε := by
  have : IsStarNormal (hatanoNelson N 0 γ) := isStarNormal_hatanoNelson_zero' N γ
  rw [Matrix.mem_pseudospectrum_iff_exists_norm_sub_lt_of_isStarNormal, spectrum_hatanoNelson]
  constructor
  · rintro ⟨hε, lam, ⟨j, rfl⟩, hlt⟩
    exact ⟨hε, j, hlt⟩
  · rintro ⟨hε, j, hlt⟩
    exact ⟨hε, obcEigenvalue N γ j, ⟨j, rfl⟩, hlt⟩

/-- For the normal lattice `H_0`, every point in the `ε`-pseudospectrum with `ε ≤ γ` lies
strictly in the lossy lower half-plane `z.im < 0` (Fig. 1(d)). -/
theorem pseudospectrum_hatanoNelson_zero_im_lt_zero {N : ℕ} {γ ε : ℝ}
    (hεγ : ε ≤ γ) {z : ℂ} (hz : z ∈ (hatanoNelson N 0 γ).pseudospectrum ε) :
    z.im < 0 := by
  rw [mem_pseudospectrum_hatanoNelson_zero_iff] at hz
  obtain ⟨_, j, hlt⟩ := hz
  have him_diff : (z - obcEigenvalue N γ j).im = z.im + γ := by
    rw [Complex.sub_im, obcEigenvalue_im]
    ring
  have him_le : z.im + γ ≤ ‖z - obcEigenvalue N γ j‖ := by
    rw [← him_diff]
    exact Complex.im_le_norm (z - obcEigenvalue N γ j)
  linarith

private lemma pseudospectrum_transpose {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (ε : ℝ) :
    Aᵀ.pseudospectrum ε = A.pseudospectrum ε := by
  let conjVec : EuclideanSpace ℂ (Fin N) → EuclideanSpace ℂ (Fin N) :=
    fun x ↦ WithLp.toLp 2 (fun i ↦ star (x.ofLp i))
  have hconj_norm : ∀ x : EuclideanSpace ℂ (Fin N), ‖conjVec x‖ = ‖x‖ := fun x ↦ by
    have hsq : ‖conjVec x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [conjVec]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hmap_opNorm_le : ∀ B : Matrix (Fin N) (Fin N) ℂ, ‖B.map star‖ ≤ ‖B‖ := fun B ↦ by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun x ↦ ?_
    have hact : (B.map star).toEuclideanLin x = conjVec (B.toEuclideanLin (conjVec x)) := by
      apply WithLp.ofLp_injective 2
      ext i
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.map_apply, conjVec, WithLp.ofLp_toLp, star_sum, star_mul', star_star]
    rw [Matrix.toEuclideanCLM_apply, hact, hconj_norm]
    calc ‖B.toEuclideanLin (conjVec x)‖
      _ ≤ ‖B‖ * ‖conjVec x‖ := by
          simpa [Matrix.toEuclideanCLM_apply, Matrix.l2_opNorm_toEuclideanCLM] using
            (Matrix.toEuclideanCLM (𝕜 := ℂ) B).le_opNorm (conjVec x)
      _ = ‖B‖ * ‖x‖ := by rw [hconj_norm]
  have hnorm_trans_le : ∀ B : Matrix (Fin N) (Fin N) ℂ, ‖Bᵀ‖ ≤ ‖B‖ := fun B ↦ by
    have hstar : Bᵀ = (B.map star)ᴴ := by ext i j; simp
    rw [hstar, Matrix.l2_opNorm_conjTranspose]
    exact hmap_opNorm_le B
  have hnorm_trans : ∀ B : Matrix (Fin N) (Fin N) ℂ, ‖Bᵀ‖ = ‖B‖ := fun B ↦
    le_antisymm (hnorm_trans_le B)
      (by simpa [Matrix.transpose_transpose] using hnorm_trans_le Bᵀ)
  have hspec_trans : ∀ B : Matrix (Fin N) (Fin N) ℂ, spectrum ℂ Bᵀ = spectrum ℂ B := fun B ↦ by
    ext z
    simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det]
    have hdet : (z • (1 : Matrix (Fin N) (Fin N) ℂ) - Bᵀ).det =
        (z • (1 : Matrix (Fin N) (Fin N) ℂ) - B).det := by
      rw [← Matrix.det_transpose (z • (1 : Matrix (Fin N) (Fin N) ℂ) - B)]
      simp [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one]
    rw [hdet]
  ext z
  rw [Matrix.mem_pseudospectrum_iff_exists_add_spectrum,
    Matrix.mem_pseudospectrum_iff_exists_add_spectrum]
  constructor
  · rintro ⟨E, hElt, hz⟩
    refine ⟨Eᵀ, (hnorm_trans E).symm ▸ hElt, ?_⟩
    have hadd : (A + Eᵀ)ᵀ = Aᵀ + E := by rw [Matrix.transpose_add, Matrix.transpose_transpose]
    rwa [← hspec_trans (A + Eᵀ), hadd]
  · rintro ⟨E, hElt, hz⟩
    refine ⟨Eᵀ, (hnorm_trans E).symm ▸ hElt, ?_⟩
    rw [← Matrix.transpose_add, hspec_trans]
    exact hz

private lemma norm_lt_one_of_quad_root {g : ℝ} (hg : 0 < g) {w β : ℂ}
    (hw : (w.re / (2 * Real.cosh g)) ^ 2 + (w.im / (2 * Real.sinh g)) ^ 2 < 1)
    (hβ : (Real.exp g : ℂ) * β ^ 2 - w * β + (Real.exp (-g) : ℂ) = 0) :
    ‖β‖ < 1 := by
  by_contra! hr_ge
  let r : ℝ := ‖β‖
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr_ge
  have hβ_ne : β ≠ 0 := norm_ne_zero_iff.mp hr_pos.ne'
  let u : ℂ := β / (r : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, div_self hr_pos.ne']
  have hu_sq : u.re ^ 2 + u.im ^ 2 = 1 := by
    have hns : Complex.normSq u = 1 := by rw [Complex.normSq_eq_norm_sq, hu_norm, one_pow]
    simpa only [Complex.normSq_apply, ← sq] using hns
  have hu_inv : u⁻¹ = star u := by
    refine inv_eq_of_mul_eq_one_right ?_
    apply Complex.ext
    · simp [Complex.mul_re, RCLike.star_def]; linarith
    · simp [Complex.mul_im, RCLike.star_def]; ring
  have hβ_eq : β = (r : ℂ) * u := by dsimp [u]; field_simp [hr_pos.ne']
  have hβ_inv : β⁻¹ = ((r⁻¹ : ℝ) : ℂ) * star u := by
    rw [hβ_eq, mul_inv, hu_inv, Complex.ofReal_inv, mul_comm]
  have hw_eq : w = (Real.exp g : ℂ) * β + (Real.exp (-g) : ℂ) * β⁻¹ := by
    have hdiv := congrArg (· / β) hβ
    simp only [zero_div] at hdiv
    have hsimpl : ((Real.exp g : ℂ) * β ^ 2 - w * β + (Real.exp (-g) : ℂ)) / β =
        (Real.exp g : ℂ) * β - w + (Real.exp (-g) : ℂ) * β⁻¹ := by field_simp [hβ_ne]
    rw [hsimpl] at hdiv
    linear_combination -hdiv
  rw [hβ_inv, hβ_eq] at hw_eq
  have hre_eq : w.re = (r * Real.exp g + r⁻¹ * Real.exp (-g)) * u.re := by
    have h := congrArg Complex.re hw_eq
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, RCLike.star_def, Complex.conj_re] at h
    linarith
  have him_eq : w.im = (r * Real.exp g - r⁻¹ * Real.exp (-g)) * u.im := by
    have h := congrArg Complex.im hw_eq
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, RCLike.star_def, Complex.conj_im, mul_neg] at h
    linarith
  have hch_pos : 0 < 2 * Real.cosh g := by positivity
  have hsh_pos : 0 < 2 * Real.sinh g := mul_pos two_pos (Real.sinh_pos_iff.mpr hg)
  have hrinv_le : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr_ge
  have hexp_lt : Real.exp (-g) < Real.exp g := Real.exp_lt_exp.mpr (by linarith)
  have hch_le : 2 * Real.cosh g ≤ r * Real.exp g + r⁻¹ * Real.exp (-g) := by
    rw [Real.cosh_eq]
    have hdiff : r * Real.exp g + r⁻¹ * Real.exp (-g) - (Real.exp g + Real.exp (-g)) =
        (r - 1) * (Real.exp g - r⁻¹ * Real.exp (-g)) := by
      have hrr : (r - 1) * (r⁻¹ * Real.exp (-g)) = Real.exp (-g) - r⁻¹ * Real.exp (-g) := by
        field_simp [hr_pos.ne']
      linarith
    have hfac2 : 0 ≤ Real.exp g - r⁻¹ * Real.exp (-g) := by
      linarith [mul_le_of_le_one_left (Real.exp_pos (-g)).le hrinv_le]
    linarith [mul_nonneg (by linarith : 0 ≤ r - 1) hfac2]
  have hsh_le : 2 * Real.sinh g ≤ r * Real.exp g - r⁻¹ * Real.exp (-g) := by
    rw [Real.sinh_eq]
    have hdiff : r * Real.exp g - r⁻¹ * Real.exp (-g) - (Real.exp g - Real.exp (-g)) =
        (r - 1) * (Real.exp g + r⁻¹ * Real.exp (-g)) := by
      have hrr : (r - 1) * (r⁻¹ * Real.exp (-g)) = Real.exp (-g) - r⁻¹ * Real.exp (-g) := by
        field_simp [hr_pos.ne']
      linarith
    have hfac : 0 ≤ Real.exp g + r⁻¹ * Real.exp (-g) := by positivity
    linarith [mul_nonneg (by linarith : 0 ≤ r - 1) hfac]
  have hre_sq : u.re ^ 2 ≤ (w.re / (2 * Real.cosh g)) ^ 2 := by
    rw [hre_eq, mul_div_right_comm, mul_pow]
    have h1 : 1 ≤ (r * Real.exp g + r⁻¹ * Real.exp (-g)) / (2 * Real.cosh g) :=
      (one_le_div hch_pos).mpr hch_le
    exact le_mul_of_one_le_left (sq_nonneg u.re) (by nlinarith)
  have him_sq : u.im ^ 2 ≤ (w.im / (2 * Real.sinh g)) ^ 2 := by
    rw [him_eq, mul_div_right_comm, mul_pow]
    have h1 : 1 ≤ (r * Real.exp g - r⁻¹ * Real.exp (-g)) / (2 * Real.sinh g) :=
      (one_le_div hsh_pos).mpr hsh_le
    exact le_mul_of_one_le_left (sq_nonneg u.im) (by nlinarith)
  linarith

private lemma hatanoNelson_sub_smul_mulVec_apply {N : ℕ} (g γ : ℝ) (z : ℂ) (v : Fin N → ℂ)
    (i : Fin N) :
    ((z • (1 : Matrix (Fin N) (Fin N) ℂ) - hatanoNelson N g γ) *ᵥ v) i =
      (z + Complex.I * (γ : ℂ)) * v i -
        (if h0 : 0 < i.1 then (Real.exp (-g) : ℂ) * v ⟨i.1 - 1, by omega⟩ else 0) -
        (if h1 : i.1 + 1 < N then (Real.exp g : ℂ) * v ⟨i.1 + 1, h1⟩ else 0) := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct]
  have hterm : ∀ k : Fin N, hatanoNelson N g γ i k * v k =
      (if i = k then (-Complex.I * (γ : ℂ)) * v k else 0) +
        (if k.1 + 1 = i.1 then (Real.exp (-g) : ℂ) * v k else 0) +
        (if i.1 + 1 = k.1 then (Real.exp g : ℂ) * v k else 0) := by
    intro k
    rcases lt_trichotomy i.1 k.1 with hlt | heq | hgt
    · have hne : i ≠ k := Fin.ne_of_lt hlt
      have hlo : ¬ k.1 + 1 = i.1 := by omega
      by_cases hup : i.1 + 1 = k.1
      · rw [hatanoNelson_apply_upper g γ hup]; simp [hne, hlo, hup]
      · rw [hatanoNelson_apply_of_dist_gt g γ (Or.inl (by omega))]; simp [hne, hlo, hup]
    · have hik : i = k := Fin.ext heq
      subst hik
      rw [hatanoNelson_apply_self]; simp
    · have hne : i ≠ k := Fin.ne_of_gt hgt
      have hup : ¬ i.1 + 1 = k.1 := by omega
      by_cases hlo : k.1 + 1 = i.1
      · rw [hatanoNelson_apply_lower g γ hlo]; simp [hne, hlo, hup]
      · rw [hatanoNelson_apply_of_dist_gt g γ (Or.inr (by omega))]; simp [hne, hlo, hup]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hs1 : (∑ k : Fin N, if i = k then (-Complex.I * (γ : ℂ)) * v k else 0) =
      (-Complex.I * (γ : ℂ)) * v i := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp
    · intro k _ hk; simp [hk.symm]
  have hs2 : (∑ k : Fin N, if k.1 + 1 = i.1 then (Real.exp (-g) : ℂ) * v k else 0) =
      if h0 : 0 < i.1 then (Real.exp (-g) : ℂ) * v ⟨i.1 - 1, by omega⟩ else 0 := by
    by_cases h0 : 0 < i.1
    · simp only [h0, ↓reduceDIte]
      rw [Finset.sum_eq_single_of_mem (⟨i.1 - 1, by omega⟩ : Fin N) (Finset.mem_univ _)]
      · split_ifs with hc
        · rfl
        · exfalso; dsimp only at hc; omega
      · intro k _ hk
        split_ifs with hc
        · exfalso; apply hk; apply Fin.ext; dsimp only; omega
        · rfl
    · simp only [h0, ↓reduceDIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs with hc
      · exfalso; omega
      · rfl
  have hs3 : (∑ k : Fin N, if i.1 + 1 = k.1 then (Real.exp g : ℂ) * v k else 0) =
      if h1 : i.1 + 1 < N then (Real.exp g : ℂ) * v ⟨i.1 + 1, h1⟩ else 0 := by
    by_cases h1 : i.1 + 1 < N
    · simp only [h1, ↓reduceDIte]
      rw [Finset.sum_eq_single_of_mem (⟨i.1 + 1, h1⟩ : Fin N) (Finset.mem_univ _)]
      · split_ifs with hc
        · rfl
        · exfalso; dsimp only at hc; omega
      · intro k _ hk
        split_ifs with hc
        · exfalso; apply hk; apply Fin.ext; dsimp only; omega
        · rfl
    · simp only [h1, ↓reduceDIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk := k.isLt
      split_ifs with hc
      · exfalso; omega
      · rfl
  rw [hs1, hs2, hs3]
  ring

private lemma mem_pseudospectrum_of_last_entry {N : ℕ} (hN : 1 ≤ N)
    (A : Matrix (Fin N) (Fin N) ℂ) {ε : ℝ} (hε : 0 < ε) {z : ℂ} (v : Fin N → ℂ)
    {c : ℝ} (hc : 0 < c) (hv0 : c ≤ ‖v ⟨0, hN⟩‖) (E : ℂ)
    (hres : ∀ i : Fin N, ((z • (1 : Matrix (Fin N) (Fin N) ℂ) - A) *ᵥ v) i =
      if i.1 + 1 = N then E else 0)
    (hlt : ‖E‖ / c < ε) :
    z ∈ A.pseudospectrum ε := by
  let v₂ : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 v
  have hv₂_ge : c ≤ ‖v₂‖ := hv0.trans (PiLp.norm_apply_le v₂ ⟨0, hN⟩)
  have hv₂_pos : 0 < ‖v₂‖ := lt_of_lt_of_le hc hv₂_ge
  let x : EuclideanSpace ℂ (Fin N) := (‖v₂‖ : ℂ)⁻¹ • v₂
  have hx1 : ‖x‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hv₂_pos.le,
      inv_mul_cancel₀ hv₂_pos.ne']
  have hres_norm : ‖(z • (1 : Matrix (Fin N) (Fin N) ℂ) - A).toEuclideanLin v₂‖ = ‖E‖ := by
    have hsq : ‖(z • (1 : Matrix (Fin N) (Fin N) ℂ) - A).toEuclideanLin v₂‖ ^ 2 = ‖E‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hentry : ∀ i : Fin N,
          ‖((z • (1 : Matrix (Fin N) (Fin N) ℂ) - A).toEuclideanLin v₂).ofLp i‖ ^ 2 =
            if i.1 + 1 = N then ‖E‖ ^ 2 else 0 := fun i ↦ by
        change ‖((z • (1 : Matrix (Fin N) (Fin N) ℂ) - A) *ᵥ v) i‖ ^ 2 = _
        rw [hres i]
        split_ifs <;> simp
      simp_rw [hentry]
      rw [Finset.sum_eq_single (⟨N - 1, by omega⟩ : Fin N)]
      · have hlast : (N - 1) + 1 = N := by omega
        simp [hlast]
      · intro i _ hi
        have hne : i.1 + 1 ≠ N := fun h ↦ hi (Fin.ext (by dsimp only; omega))
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hx_bound : ‖(z • (1 : Matrix (Fin N) (Fin N) ℂ) - A).toEuclideanLin x‖ < ε := by
    dsimp [x]
    rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hv₂_pos.le,
      hres_norm, inv_mul_eq_div]
    exact (div_le_div_of_nonneg_left (norm_nonneg E) hc hv₂_ge).trans_lt hlt
  exact Matrix.mem_pseudospectrum_iff_exists_norm_one.mpr ⟨hε, x, hx1, hx_bound⟩

private lemma exists_mem_pseudospectrum_of_mem_pbcEllipseInterior_pos {g γ : ℝ} (hg : 0 < g)
    {z : ℂ} (hz : z ∈ pbcEllipseInterior g γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → z ∈ (hatanoNelson N g γ).pseudospectrum ε := by
  rw [mem_pbcEllipseInterior_iff] at hz
  let w : ℂ := z + Complex.I * (γ : ℂ)
  have hw_ell : (w.re / (2 * Real.cosh g)) ^ 2 + (w.im / (2 * Real.sinh g)) ^ 2 < 1 := by
    simpa [w, Complex.mul_re, Complex.mul_im] using hz.2
  let p : Polynomial ℂ :=
    Polynomial.C (Real.exp g : ℂ) * Polynomial.X ^ 2 - Polynomial.C w * Polynomial.X +
      Polynomial.C (Real.exp (-g) : ℂ)
  have hdeg : p.degree ≠ 0 := by
    have ha : (Real.exp g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero g)
    have hp_deg : p.degree = 2 := by
      have hlead :
          (Polynomial.C (Real.exp g : ℂ) * Polynomial.X ^ 2 -
            Polynomial.C w * Polynomial.X).degree = 2 := by
        rw [Polynomial.degree_sub_eq_left_of_degree_lt]
        · rw [Polynomial.degree_C_mul_X_pow 2 ha]; rfl
        · rw [Polynomial.degree_C_mul_X_pow 2 ha]
          exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le (a := w)) (by decide)
      rw [show p = (Polynomial.C (Real.exp g : ℂ) * Polynomial.X ^ 2 -
          Polynomial.C w * Polynomial.X) + Polynomial.C (Real.exp (-g) : ℂ) from rfl,
        Polynomial.degree_add_eq_left_of_degree_lt]
      · exact hlead
      · rw [hlead]; exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    rw [hp_deg]; decide
  obtain ⟨β₁, hβ₁_root⟩ := IsAlgClosed.exists_root p hdeg
  have hβ₁_eq : (Real.exp g : ℂ) * β₁ ^ 2 - w * β₁ + (Real.exp (-g) : ℂ) = 0 := by
    simpa [p, Polynomial.IsRoot] using hβ₁_root
  have hβ₁_ne : β₁ ≠ 0 := fun h0 ↦ by
    rw [h0] at hβ₁_eq
    have : (Real.exp (-g) : ℂ) = 0 := by simp at hβ₁_eq
    exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _) this
  let β₂ : ℂ := (Real.exp (-2 * g) : ℂ) / β₁
  have hexp_2g : (Real.exp (-2 * g) : ℂ) * (Real.exp g : ℂ) = (Real.exp (-g) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  have hβ₂_eq : (Real.exp g : ℂ) * β₂ ^ 2 - w * β₂ + (Real.exp (-g) : ℂ) = 0 := by
    dsimp [β₂]
    have he1 : (Real.exp g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero g)
    have hexp_neg2 : (Real.exp (-2 * g) : ℂ) = (Real.exp (-g) : ℂ) / (Real.exp g : ℂ) :=
      eq_div_of_mul_eq he1 hexp_2g
    have hmul : (Real.exp g : ℂ) * ((Real.exp (-2 * g) : ℂ) / β₁) ^ 2 -
        w * ((Real.exp (-2 * g) : ℂ) / β₁) + (Real.exp (-g) : ℂ) =
        ((Real.exp (-g) : ℂ) / ((Real.exp g : ℂ) * β₁ ^ 2)) *
          ((Real.exp g : ℂ) * β₁ ^ 2 - w * β₁ + (Real.exp (-g) : ℂ)) := by
      rw [hexp_neg2]; field_simp [he1, hβ₁_ne]; ring
    rw [hmul, hβ₁_eq, mul_zero]
  have hβ₁_norm : ‖β₁‖ < 1 := norm_lt_one_of_quad_root hg hw_ell hβ₁_eq
  have hβ₂_norm : ‖β₂‖ < 1 := norm_lt_one_of_quad_root hg hw_ell hβ₂_eq
  by_cases hdiff : β₁ ≠ β₂
  · have hd_pos : 0 < ‖β₁ - β₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hdiff)
    have htend : Tendsto
        (fun N : ℕ ↦ ‖(Real.exp g : ℂ) * (β₁ ^ (N + 1) - β₂ ^ (N + 1))‖ / ‖β₁ - β₂‖)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ ‖β₁‖ ^ (N + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hβ₁_norm).comp
          (tendsto_add_atTop_nat 1)
      have h2 : Tendsto (fun N : ℕ ↦ ‖β₂‖ ^ (N + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hβ₂_norm).comp
          (tendsto_add_atTop_nat 1)
      have hup : Tendsto
          (fun N : ℕ ↦ Real.exp g * (‖β₁‖ ^ (N + 1) + ‖β₂‖ ^ (N + 1)) / ‖β₁ - β₂‖)
          atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds.mul (h1.add h2)).div_const ‖β₁ - β₂‖)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
        (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall fun N ↦ ?_)
      refine div_le_div_of_nonneg_right ?_ hd_pos.le
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by rw [norm_pow, norm_pow]))
        (Real.exp_pos _).le
    obtain ⟨N₁, hN₁⟩ := (htend.eventually (Iio_mem_nhds hε)).exists_forall_of_atTop
    refine ⟨max 2 N₁, fun N hN ↦ ?_⟩
    have hN2 : 2 ≤ N := (le_max_left 2 N₁).trans hN
    let v : Fin N → ℂ := fun i ↦ β₁ ^ (i.1 + 1) - β₂ ^ (i.1 + 1)
    refine mem_pseudospectrum_of_last_entry (by omega) (hatanoNelson N g γ) hε v hd_pos
      (by simp [v]) ((Real.exp g : ℂ) * (β₁ ^ (N + 1) - β₂ ^ (N + 1))) (fun i ↦ ?_)
      (hN₁ N ((le_max_right 2 N₁).trans hN))
    rw [hatanoNelson_sub_smul_mulVec_apply, show z + Complex.I * (γ : ℂ) = w from rfl]
    by_cases h0 : 0 < i.1 <;> by_cases h1 : i.1 + 1 < N
    · have hne : i.1 + 1 ≠ N := by omega
      simp only [h0, h1, hne, ↓reduceDIte, ↓reduceIte]
      have hk : ∀ β : ℂ, (Real.exp g : ℂ) * β ^ 2 - w * β + (Real.exp (-g) : ℂ) = 0 →
          w * β ^ (i.1 + 1) - (Real.exp (-g) : ℂ) * β ^ i.1 -
            (Real.exp g : ℂ) * β ^ (i.1 + 2) = 0 := fun β hβ ↦ by
        calc w * β ^ (i.1 + 1) - (Real.exp (-g) : ℂ) * β ^ i.1 -
              (Real.exp g : ℂ) * β ^ (i.1 + 2)
          _ = -β ^ i.1 * ((Real.exp g : ℂ) * β ^ 2 - w * β + (Real.exp (-g) : ℂ)) := by ring
          _ = 0 := by rw [hβ, mul_zero]
      dsimp [v]
      rw [show i.1 - 1 + 1 = i.1 by omega]
      have h1' := hk β₁ hβ₁_eq
      have h2' := hk β₂ hβ₂_eq
      calc w * (β₁ ^ (i.1 + 1) - β₂ ^ (i.1 + 1)) -
            (Real.exp (-g) : ℂ) * (β₁ ^ i.1 - β₂ ^ i.1) -
            (Real.exp g : ℂ) * (β₁ ^ (i.1 + 1 + 1) - β₂ ^ (i.1 + 1 + 1))
        _ = (w * β₁ ^ (i.1 + 1) - (Real.exp (-g) : ℂ) * β₁ ^ i.1 -
              (Real.exp g : ℂ) * β₁ ^ (i.1 + 2)) -
            (w * β₂ ^ (i.1 + 1) - (Real.exp (-g) : ℂ) * β₂ ^ i.1 -
              (Real.exp g : ℂ) * β₂ ^ (i.1 + 2)) := by ring
        _ = 0 := by rw [h1', h2', sub_self]
    · have hiN : i.1 + 1 = N := by omega
      simp only [h0, h1, ↓reduceDIte, sub_zero, ite_eq_left_iff.mpr (fun h ↦ absurd hiN h)]
      dsimp [v]
      rw [show i.1 - 1 + 1 = i.1 by omega]
      have hk : ∀ β : ℂ, (Real.exp g : ℂ) * β ^ 2 - w * β + (Real.exp (-g) : ℂ) = 0 →
          w * β ^ (i.1 + 1) - (Real.exp (-g) : ℂ) * β ^ i.1 =
            (Real.exp g : ℂ) * β ^ (i.1 + 2) := fun β hβ ↦ by
        calc w * β ^ (i.1 + 1) - (Real.exp (-g) : ℂ) * β ^ i.1
          _ = -β ^ i.1 * ((Real.exp g : ℂ) * β ^ 2 - w * β + (Real.exp (-g) : ℂ)) +
                (Real.exp g : ℂ) * β ^ (i.1 + 2) := by ring
          _ = (Real.exp g : ℂ) * β ^ (i.1 + 2) := by rw [hβ, mul_zero, zero_add]
      rw [show w * (β₁ ^ (i.1 + 1) - β₂ ^ (i.1 + 1)) -
            (Real.exp (-g) : ℂ) * (β₁ ^ i.1 - β₂ ^ i.1) =
          (w * β₁ ^ (i.1 + 1) - (Real.exp (-g) : ℂ) * β₁ ^ i.1) -
            (w * β₂ ^ (i.1 + 1) - (Real.exp (-g) : ℂ) * β₂ ^ i.1) from by ring,
        hk β₁ hβ₁_eq, hk β₂ hβ₂_eq, show i.1 + 2 = N + 1 by omega]
      ring
    · have hi0 : i.1 = 0 := by omega
      have hne : i.1 + 1 ≠ N := by omega
      simp only [h0, h1, hne, ↓reduceDIte, ↓reduceIte, sub_zero]
      dsimp [v]
      rw [hi0]
      have hk : ∀ β : ℂ, (Real.exp g : ℂ) * β ^ 2 - w * β + (Real.exp (-g) : ℂ) = 0 →
          w * β - (Real.exp g : ℂ) * β ^ 2 = (Real.exp (-g) : ℂ) := fun β hβ ↦ by
        calc w * β - (Real.exp g : ℂ) * β ^ 2
          _ = -((Real.exp g : ℂ) * β ^ 2 - w * β + (Real.exp (-g) : ℂ)) +
                (Real.exp (-g) : ℂ) := by ring
          _ = (Real.exp (-g) : ℂ) := by rw [hβ, neg_zero, zero_add]
      calc w * (β₁ ^ (0 + 1) - β₂ ^ (0 + 1)) -
            (Real.exp g : ℂ) * (β₁ ^ (0 + 1 + 1) - β₂ ^ (0 + 1 + 1))
        _ = (w * β₁ - (Real.exp g : ℂ) * β₁ ^ 2) -
              (w * β₂ - (Real.exp g : ℂ) * β₂ ^ 2) := by ring
        _ = 0 := by rw [hk β₁ hβ₁_eq, hk β₂ hβ₂_eq, sub_self]
    · exfalso; omega
  · push Not at hdiff
    have hβ₁_sq : β₁ ^ 2 = (Real.exp (-2 * g) : ℂ) := by
      have : β₁ = (Real.exp (-2 * g) : ℂ) / β₁ := hdiff
      rw [eq_div_iff hβ₁_ne, ← sq] at this; exact this
    have hexp_mul_sq : (Real.exp g : ℂ) * β₁ ^ 2 = (Real.exp (-g) : ℂ) := by
      rw [hβ₁_sq, mul_comm, hexp_2g]
    have hw_eq : w = 2 * (Real.exp g : ℂ) * β₁ := by
      have h1 := hβ₁_eq
      rw [hexp_mul_sq] at h1
      have h2 : w * β₁ = 2 * (Real.exp (-g) : ℂ) := by linear_combination -h1
      rw [← hexp_mul_sq] at h2
      have h3 : (w - 2 * (Real.exp g : ℂ) * β₁) * β₁ = 0 := by linear_combination h2
      exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right hβ₁_ne)
    have htend1 : Tendsto (fun N : ℕ ↦ (N : ℝ) * ‖β₁‖ ^ N) atTop (𝓝 0) := by
      have hnorm_lt : ‖‖β₁‖‖ < 1 := by
        simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg β₁)] using hβ₁_norm
      have hs := (summable_norm_pow_mul_geometric_of_norm_lt_one (R := ℝ) (r := ‖β₁‖) 1
        hnorm_lt).tendsto_atTop_zero
      refine hs.congr fun N ↦ ?_
      rw [pow_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow,
        abs_of_nonneg (norm_nonneg _)]
    have htend2 : Tendsto (fun N : ℕ ↦ ‖β₁‖ ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hβ₁_norm
    have htend : Tendsto
        (fun N : ℕ ↦ ‖((N + 1 : ℕ) : ℂ) * (Real.exp g : ℂ) * β₁ ^ N‖ / 1) atTop (𝓝 0) := by
      have hsum : Tendsto (fun N : ℕ ↦ ((N : ℝ) * ‖β₁‖ ^ N + ‖β₁‖ ^ N) * Real.exp g)
          atTop (𝓝 0) := by simpa using (htend1.add htend2).mul_const (Real.exp g)
      refine hsum.congr fun N ↦ ?_
      rw [div_one, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, norm_pow]
      push_cast; ring
    obtain ⟨N₁, hN₁⟩ := (htend.eventually (Iio_mem_nhds hε)).exists_forall_of_atTop
    refine ⟨max 2 N₁, fun N hN ↦ ?_⟩
    have hN2 : 2 ≤ N := (le_max_left 2 N₁).trans hN
    let v : Fin N → ℂ := fun i ↦ (((i.1 + 1 : ℕ) : ℂ)) * β₁ ^ i.1
    refine mem_pseudospectrum_of_last_entry (by omega) (hatanoNelson N g γ) hε v zero_lt_one
      (by simp [v]) (((N + 1 : ℕ) : ℂ) * (Real.exp g : ℂ) * β₁ ^ N) (fun i ↦ ?_)
      (hN₁ N ((le_max_right 2 N₁).trans hN))
    rw [hatanoNelson_sub_smul_mulVec_apply, show z + Complex.I * (γ : ℂ) = w from rfl]
    by_cases h0 : 0 < i.1 <;> by_cases h1 : i.1 + 1 < N
    · have hne : i.1 + 1 ≠ N := by omega
      simp only [h0, h1, hne, ↓reduceDIte, ↓reduceIte]
      let k := i.1 - 1
      have hik : i.1 = k + 1 := by omega
      dsimp [v]
      rw [show i.1 - 1 = k from rfl, hw_eq, hik]
      calc (2 * (Real.exp g : ℂ) * β₁) * (((k + 1 + 1 : ℕ) : ℂ) * β₁ ^ (k + 1)) -
            (Real.exp (-g) : ℂ) * (((k + 1 : ℕ) : ℂ) * β₁ ^ k) -
            (Real.exp g : ℂ) * (((k + 1 + 1 + 1 : ℕ) : ℂ) * β₁ ^ (k + 1 + 1))
        _ = β₁ ^ k * (2 * ((k : ℂ) + 2) * ((Real.exp g : ℂ) * β₁ ^ 2) -
              ((k : ℂ) + 1) * (Real.exp (-g) : ℂ) -
              ((k : ℂ) + 3) * ((Real.exp g : ℂ) * β₁ ^ 2)) := by
            rw [pow_succ, pow_succ]; push_cast; ring
        _ = β₁ ^ k * (2 * ((k : ℂ) + 2) * (Real.exp (-g) : ℂ) -
              ((k : ℂ) + 1) * (Real.exp (-g) : ℂ) -
              ((k : ℂ) + 3) * (Real.exp (-g) : ℂ)) := by rw [hexp_mul_sq]
        _ = 0 := by ring
    · have hiN : i.1 + 1 = N := by omega
      simp only [h0, h1, ↓reduceDIte, sub_zero, ite_eq_left_iff.mpr (fun h ↦ absurd hiN h)]
      let k := i.1 - 1
      have hik : i.1 = k + 1 := by omega
      have hNk : N = k + 2 := by omega
      dsimp [v]
      rw [show i.1 - 1 = k from rfl, hw_eq, hik, hNk]
      calc (2 * (Real.exp g : ℂ) * β₁) * (((k + 1 + 1 : ℕ) : ℂ) * β₁ ^ (k + 1)) -
            (Real.exp (-g) : ℂ) * (((k + 1 : ℕ) : ℂ) * β₁ ^ k)
        _ = β₁ ^ k * (2 * ((k : ℂ) + 2) * ((Real.exp g : ℂ) * β₁ ^ 2) -
              ((k : ℂ) + 1) * (Real.exp (-g) : ℂ)) := by rw [pow_succ]; push_cast; ring
        _ = β₁ ^ k * (2 * ((k : ℂ) + 2) * (Real.exp (-g) : ℂ) -
              ((k : ℂ) + 1) * (Real.exp (-g) : ℂ)) := by rw [hexp_mul_sq]
        _ = ((k : ℂ) + 3) * (Real.exp (-g) : ℂ) * β₁ ^ k := by ring
        _ = ((k : ℂ) + 3) * ((Real.exp g : ℂ) * β₁ ^ 2) * β₁ ^ k := by rw [hexp_mul_sq]
        _ = ((k + 2 + 1 : ℕ) : ℂ) * (Real.exp g : ℂ) * β₁ ^ (k + 2) := by
            rw [pow_add]; push_cast; ring
    · have hi0 : i.1 = 0 := by omega
      have hne : i.1 + 1 ≠ N := by omega
      simp only [h0, h1, hne, ↓reduceDIte, ↓reduceIte, sub_zero]
      dsimp [v]; rw [hi0, hw_eq]; push_cast; ring
    · exfalso; omega

/-- **Filled-ellipse quasimode theorem**: for every `z ∈ pbcEllipseInterior g γ` (`g ≠ 0`) and
every `ε > 0`, `z` enters `(hatanoNelson N g γ).pseudospectrum ε` for all sufficiently large
lattice sizes `N`. -/
theorem exists_mem_pseudospectrum_of_mem_pbcEllipseInterior {g γ : ℝ} {z : ℂ}
    (hz : z ∈ pbcEllipseInterior g γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → z ∈ (hatanoNelson N g γ).pseudospectrum ε := by
  have hg : g ≠ 0 := (mem_pbcEllipseInterior_iff.mp hz).1
  rcases lt_or_gt_of_ne hg with hg_neg | hg_pos
  · have hz_neg : z ∈ pbcEllipseInterior (-g) γ := by
      rw [mem_pbcEllipseInterior_iff] at hz ⊢
      refine ⟨neg_ne_zero.mpr hz.1, ?_⟩
      simpa [Real.cosh_neg, Real.sinh_neg, div_neg, neg_sq] using hz.2
    obtain ⟨N₀, hN₀⟩ :=
      exists_mem_pseudospectrum_of_mem_pbcEllipseInterior_pos (neg_pos.mpr hg_neg) hz_neg hε
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have ht : (hatanoNelson N (-g) γ)ᵀ = hatanoNelson N g γ := by
      rw [hatanoNelson_transpose, neg_neg]
    rw [← ht, pseudospectrum_transpose]
    exact hN₀ N hN
  · exact exists_mem_pseudospectrum_of_mem_pbcEllipseInterior_pos hg_pos hz hε

/-- **Upper half-plane protrusion**: when `0 < g` and `0 ≤ γ < 2 sinh g`, for every `ε > 0`
there exist pseudomodes with strictly positive imaginary part `0 < z.im` in
`(hatanoNelson N g γ).pseudospectrum ε` for all sufficiently large `N` (Fig. 1(c)). -/
theorem exists_im_pos_mem_pseudospectrum_hatanoNelson {g γ ε : ℝ} (hg : 0 < g) (hγ0 : 0 ≤ γ)
    (hγ : γ < 2 * Real.sinh g) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ z ∈ (hatanoNelson N g γ).pseudospectrum ε, 0 < z.im := by
  let y : ℝ := (2 * Real.sinh g - γ) / 2
  let z : ℂ := Complex.I * (y : ℂ)
  have hy_pos : 0 < y := by dsimp [y]; linarith
  have hz_im : z.im = y := by simp [z, Complex.mul_im]
  have hz_mem : z ∈ pbcEllipseInterior g γ := by
    rw [mem_pbcEllipseInterior_iff]
    refine ⟨hg.ne', ?_⟩
    have hz_re : z.re = 0 := by simp [z, Complex.mul_re]
    have hsh_pos : 0 < 2 * Real.sinh g := mul_pos two_pos (Real.sinh_pos_iff.mpr hg)
    rw [hz_re, hz_im, zero_div, zero_pow two_ne_zero, zero_add]
    have hsum_pos : 0 < y + γ := by dsimp [y]; linarith
    have hsum_lt : y + γ < 2 * Real.sinh g := by dsimp [y]; linarith
    rw [sq_lt_one_iff_abs_lt_one, abs_div, abs_of_pos hsum_pos, abs_of_pos hsh_pos]
    exact (div_lt_one hsh_pos).mpr hsum_lt
  obtain ⟨N₀, hN₀⟩ := exists_mem_pseudospectrum_of_mem_pbcEllipseInterior hz_mem hε
  exact ⟨N₀, fun N hN ↦ ⟨z, hN₀ N hN, hz_im ▸ hy_pos⟩⟩

/-- **Erratum witness (`lim_{ε → 0, N → ∞} σ_ε^{OBC} = σ^{PBC}`, line 178)**: for `g ≠ 0`,
`z = -iγ` lies in `spectrum ℂ (hatanoNelson (2 * m + 1) g γ)` (hence in every `ε`-pseudospectrum
for `0 < ε`) for all `m : ℕ`, yet remains bounded away from `pbcCurve g γ k` by distance
`≥ 2 |sinh g| > 0`. -/
theorem erratum_pseudospectrum_limit_ne_pbc {g : ℝ} (hg : g ≠ 0) (γ : ℝ) :
    let z : ℂ := -Complex.I * (γ : ℂ)
    (∀ m : ℕ, z ∈ spectrum ℂ (hatanoNelson (2 * m + 1) g γ)) ∧
      (∀ (m : ℕ) {ε : ℝ}, 0 < ε → z ∈ (hatanoNelson (2 * m + 1) g γ).pseudospectrum ε) ∧
      0 < 2 * |Real.sinh g| ∧
      ∀ k : ℝ, 2 * |Real.sinh g| ≤ ‖z - pbcCurve g γ k‖ := by
  intro z
  have hspec : ∀ m : ℕ, z ∈ spectrum ℂ (hatanoNelson (2 * m + 1) g γ) := by
    intro m
    rw [spectrum_hatanoNelson]
    refine ⟨⟨m, by omega⟩, ?_⟩
    have harg : (((m + 1 : ℕ) : ℝ) * Real.pi / (((2 * m + 1 : ℕ) : ℝ) + 1)) = Real.pi / 2 := by
      push_cast
      have hm : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hm]; ring
    rw [obcEigenvalue_def, harg, Real.cos_pi_div_two]
    simp [z]
  have hpseudo : ∀ (m : ℕ) {ε : ℝ}, 0 < ε →
      z ∈ (hatanoNelson (2 * m + 1) g γ).pseudospectrum ε :=
    fun m _ hε ↦ spectrum_subset_pseudospectrum_hatanoNelson g γ hε (hspec m)
  have hsh_pos : 0 < 2 * |Real.sinh g| :=
    mul_pos two_pos (abs_pos.mpr (mt Real.sinh_eq_zero.mp hg))
  refine ⟨hspec, hpseudo, hsh_pos, fun k ↦ ?_⟩
  have hre : (z - pbcCurve g γ k).re = -(2 * Real.cosh g * Real.cos k) := by
    rw [Complex.sub_re, pbcCurve_re]; simp [z, Complex.mul_re]
  have him : (z - pbcCurve g γ k).im = -(2 * Real.sinh g * Real.sin k) := by
    rw [Complex.sub_im, pbcCurve_im]
    simp only [z, Complex.neg_im, Complex.mul_im, Complex.ofReal_im, mul_zero, Complex.I_im,
      Complex.ofReal_re]
    ring
  have hsq : (2 * |Real.sinh g|) ^ 2 ≤ ‖z - pbcCurve g γ k‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    have hre_ge : (2 * |Real.sinh g| * Real.cos k) ^ 2 ≤
        (-(2 * Real.cosh g * Real.cos k)) * (-(2 * Real.cosh g * Real.cos k)) := by
      rw [neg_mul_neg, ← sq]
      have hdiff : (2 * Real.cosh g * Real.cos k) ^ 2 - (2 * |Real.sinh g| * Real.cos k) ^ 2 =
          4 * (Real.cos k) ^ 2 * ((Real.cosh g) ^ 2 - |Real.sinh g| ^ 2) := by ring
      have h1 : 0 ≤ (Real.cosh g) ^ 2 - |Real.sinh g| ^ 2 := by
        rw [sq_abs]; linarith [Real.cosh_sq_sub_sinh_sq g]
      nlinarith [sq_nonneg (Real.cos k)]
    have him_ge : (2 * |Real.sinh g| * Real.sin k) ^ 2 =
        (-(2 * Real.sinh g * Real.sin k)) * (-(2 * Real.sinh g * Real.sin k)) := by
      rw [neg_mul_neg, ← sq, mul_pow, mul_pow, sq_abs]; ring
    have htrig : (2 * |Real.sinh g| * Real.cos k) ^ 2 + (2 * |Real.sinh g| * Real.sin k) ^ 2 =
        (2 * |Real.sinh g|) ^ 2 := by
      calc (2 * |Real.sinh g| * Real.cos k) ^ 2 + (2 * |Real.sinh g| * Real.sin k) ^ 2
        _ = (2 * |Real.sinh g|) ^ 2 * (Real.cos k ^ 2 + Real.sin k ^ 2) := by ring
        _ = (2 * |Real.sinh g|) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    linarith
  exact (sq_le_sq₀ hsh_pos.le (norm_nonneg _)).mp hsq

end FilledEllipse

/-! ### 3. Topological Protection and Kreiss Amplification Bounds -/

section TopologicalKreiss

/-- **Topological protection (Eq. 2)**: for `g > 0`, there exists `ε₀ > 0` such that
every `z ∈ (hatanoNelson N g γ).pseudospectrum ε` (`0 < ε < ε₀`) lies strictly inside the PBC
spectral ellipse and has winding number `W(z) = +1`. -/
theorem exists_pos_forall_mem_pseudospectrum_windingNumber_eq_one {N : ℕ} {g : ℝ}
    (hg : 0 < g) (γ : ℝ) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      ∀ z ∈ (hatanoNelson N g γ).pseudospectrum ε,
        TauCeti.Contour.windingNumber (pbcCurve g γ) 0 (2 * Real.pi) z = 1 := by
  have hopen : IsOpen (pbcEllipseInterior g γ) := by
    have heq : pbcEllipseInterior g γ =
        (fun z : ℂ ↦ (z.re / (2 * Real.cosh g)) ^ 2 + ((z.im + γ) / (2 * Real.sinh g)) ^ 2) ⁻¹'
          Set.Iio 1 := by ext z; simp [mem_pbcEllipseInterior_iff, hg.ne']
    rw [heq]
    have hcont : Continuous (fun z : ℂ ↦
        (z.re / (2 * Real.cosh g)) ^ 2 + ((z.im + γ) / (2 * Real.sinh g)) ^ 2) :=
      ((Complex.continuous_re.div_const _).pow 2).add
        (((Complex.continuous_im.add continuous_const).div_const _).pow 2)
    exact isOpen_Iio.preimage hcont
  have hspec : spectrum ℂ (hatanoNelson N g γ) ⊆ pbcEllipseInterior g γ := by
    intro z hz
    rw [spectrum_hatanoNelson] at hz
    obtain ⟨j, rfl⟩ := hz
    exact obcEigenvalue_mem_pbcEllipseInterior hg.ne' γ j
  obtain ⟨ε₀, hε₀, hsub⟩ :=
    exists_pseudospectrum_subset_of_isOpen (hatanoNelson N g γ) hopen hspec
  exact ⟨ε₀, hε₀, fun ε hε z hz ↦ windingNumber_pbcCurve_of_mem_interior hg (hsub ε hε hz)⟩

private lemma l2_opNorm_exp_eq_maxPower (N : ℕ) (g γ t : ℝ) :
    ‖exp ((t : ℂ) • (-Complex.I • hatanoNelson N g γ))‖ = maxPower N g γ t := by
  rw [← propagator_eq_exp_smul_neg_I, maxPower_eq_l2_opNorm]

private lemma isStarNormal_neg_I_smul_zero (N : ℕ) (γ : ℝ) :
    IsStarNormal (-Complex.I • hatanoNelson N 0 γ) := by
  have hN0 : IsStarNormal (hatanoNelson N 0 γ) := isStarNormal_hatanoNelson_zero' N γ
  have hcomm : (hatanoNelson N 0 γ)ᴴ * hatanoNelson N 0 γ =
      hatanoNelson N 0 γ * (hatanoNelson N 0 γ)ᴴ := hN0.star_comm_self
  refine ⟨?_⟩
  change (-Complex.I • hatanoNelson N 0 γ)ᴴ * (-Complex.I • hatanoNelson N 0 γ) =
    (-Complex.I • hatanoNelson N 0 γ) * (-Complex.I • hatanoNelson N 0 γ)ᴴ
  rw [Matrix.conjTranspose_smul, RCLike.star_def, map_neg, Complex.conj_I, neg_neg,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
    mul_neg, neg_mul, Complex.I_mul_I, neg_neg, one_smul, one_smul, hcomm]

private lemma spectralAbscissa_neg_I_smul_zero {N : ℕ} (hN : 1 ≤ N) (γ : ℝ) :
    (-Complex.I • hatanoNelson N 0 γ).spectralAbscissa = -γ := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hspec : spectrum ℂ (-Complex.I • hatanoNelson N 0 γ) =
      (fun lam : ℂ ↦ -Complex.I * lam) '' spectrum ℂ (hatanoNelson N 0 γ) := by
    ext μ
    simp only [Set.mem_image, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
      Matrix.isUnit_iff_isUnit_det]
    constructor
    · intro hμ
      refine ⟨Complex.I * μ, ?_, by rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]⟩
      have hmat : (Complex.I * μ) • (1 : Matrix (Fin N) (Fin N) ℂ) - hatanoNelson N 0 γ =
          Complex.I •
            (μ • (1 : Matrix (Fin N) (Fin N) ℂ) - (-Complex.I • hatanoNelson N 0 γ)) := by
        rw [smul_sub, smul_smul, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
      rw [hmat, Matrix.det_smul]
      intro hu
      exact hμ (IsUnit.mul_iff.mp hu).2
    · rintro ⟨lam, hlam, rfl⟩
      have hmat : (-Complex.I * lam) • (1 : Matrix (Fin N) (Fin N) ℂ) -
          (-Complex.I • hatanoNelson N 0 γ) =
          (-Complex.I) • (lam • (1 : Matrix (Fin N) (Fin N) ℂ) - hatanoNelson N 0 γ) := by
        rw [smul_sub, smul_smul]
      rw [hmat, Matrix.det_smul]
      intro hu
      exact hlam (IsUnit.mul_iff.mp hu).2
  have him : Complex.re '' spectrum ℂ (-Complex.I • hatanoNelson N 0 γ) = {-γ} := by
    rw [hspec, spectrum_hatanoNelson]
    ext x
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, rfl⟩
      rw [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
        obcEigenvalue_re, obcEigenvalue_im]
      ring
    · rintro rfl
      refine ⟨⟨0, hN⟩, ?_⟩
      rw [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
        obcEigenvalue_re, obcEigenvalue_im]
      ring
  rw [Matrix.spectralAbscissa_complex_eq, him, csSup_singleton]

private lemma maxPower_zero_le_exp (N : ℕ) (γ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    maxPower N 0 γ t ≤ Real.exp (-γ * t) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [maxPower_def, Matrix.l2_opNorm_toEuclideanCLM, Subsingleton.elim (propagator 0 0 γ t) 0,
      norm_zero]
    exact (Real.exp_pos _).le
  · have hA : ∀ x : EuclideanSpace ℂ (Fin N),
        RCLike.re ⟪x, (-Complex.I • hatanoNelson N 0 γ).toEuclideanLin x⟫_ℂ = -γ * ‖x‖ ^ 2 := by
      intro x
      have hH : ((1 / 2 : ℂ) • ((-Complex.I • hatanoNelson N 0 γ) +
          (-Complex.I • hatanoNelson N 0 γ)ᴴ)) =
          ((-γ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
        ext i j
        rw [Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply,
          Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          Matrix.smul_apply, smul_eq_mul]
        rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
        · by_cases h1 : i.1 + 1 = j.1
          · rw [hatanoNelson_apply_upper 0 γ h1, hatanoNelson_apply_lower 0 γ h1,
              Matrix.one_apply_ne (Fin.ne_of_lt hlt)]
            simp
          · have hd1 : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1 := Or.inl (by omega)
            have hd2 : j.1 + 1 < i.1 ∨ i.1 + 1 < j.1 := Or.inr (by omega)
            rw [hatanoNelson_apply_of_dist_gt 0 γ hd1, hatanoNelson_apply_of_dist_gt 0 γ hd2,
              Matrix.one_apply_ne (Fin.ne_of_lt hlt)]
            simp
        · have hij : i = j := Fin.ext heq
          subst hij
          rw [hatanoNelson_apply_self, Matrix.one_apply_eq]
          apply Complex.ext <;> simp; ring
        · by_cases h1 : j.1 + 1 = i.1
          · rw [hatanoNelson_apply_lower 0 γ h1, hatanoNelson_apply_upper 0 γ h1,
              Matrix.one_apply_ne (Fin.ne_of_gt hgt)]
            simp
          · have hd1 : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1 := Or.inr (by omega)
            have hd2 : j.1 + 1 < i.1 ∨ i.1 + 1 < j.1 := Or.inl (by omega)
            rw [hatanoNelson_apply_of_dist_gt 0 γ hd1, hatanoNelson_apply_of_dist_gt 0 γ hd2,
              Matrix.one_apply_ne (Fin.ne_of_gt hgt)]
            simp
      rw [Matrix.re_inner_hermitianPart, hH, map_smul, LinearMap.smul_apply,
        show (1 : Matrix (Fin N) (Fin N) ℂ).toEuclideanLin x = x by
          rw [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply],
        inner_smul_right, inner_self_eq_norm_sq_to_K]
      change ((((-γ : ℝ) : ℂ) * ((‖x‖ : ℂ) ^ 2)).re) = -γ * ‖x‖ ^ 2
      simp [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
    have hreact : (-Complex.I • hatanoNelson N 0 γ).reactivity = -γ := by
      rw [Matrix.reactivity_def]
      have him : RCLike.re '' (-Complex.I • hatanoNelson N 0 γ).numericalRange = {-γ} := by
        ext r
        simp only [Set.mem_image, Matrix.mem_numericalRange_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          rw [hA x, hx, one_pow, mul_one]
        · rintro rfl
          refine ⟨_, ⟨EuclideanSpace.single ⟨0, hN⟩ 1, by simp, rfl⟩, ?_⟩
          rw [hA, PiLp.norm_single, norm_one, one_pow, mul_one]
      rw [him, csSup_singleton]
    have hle := Matrix.l2_opNorm_exp_le_exp_smul_reactivity (-Complex.I • hatanoNelson N 0 γ) ht
    change ‖exp ((t : ℂ) • (-Complex.I • hatanoNelson N 0 γ))‖ ≤ _ at hle
    rw [l2_opNorm_exp_eq_maxPower, hreact, mul_comm] at hle
    exact hle

/-- Gauge similarity conjugation for the Hatano--Nelson propagator:
`G_g(t) = S(g) G_0(t) S(-g)`. -/
theorem propagator_eq_gaugeMatrix_mul (N : ℕ) (g γ t : ℝ) :
    propagator N g γ t = gaugeMatrix N g * propagator N 0 γ t * gaugeMatrix N (-g) := by
  let U : (Matrix (Fin N) (Fin N) ℂ)ˣ :=
    ⟨gaugeMatrix N g, gaugeMatrix N (-g), gaugeMatrix_mul_inv N g, gaugeMatrix_inv_mul N g⟩
  have hconj : (-Complex.I * (t : ℂ)) • hatanoNelson N g γ =
      (U : Matrix (Fin N) (Fin N) ℂ) * ((-Complex.I * (t : ℂ)) • hatanoNelson N 0 γ) *
        (↑U⁻¹ : Matrix (Fin N) (Fin N) ℂ) := by
    have hmat : hatanoNelson N g γ =
        gaugeMatrix N g * hatanoNelson N 0 γ * gaugeMatrix N (-g) := by
      rw [← hatanoNelson_mul_gaugeMatrix N g γ, Matrix.mul_assoc, gaugeMatrix_mul_inv N g,
        Matrix.mul_one]
    change (-Complex.I * (t : ℂ)) • hatanoNelson N g γ =
      gaugeMatrix N g * ((-Complex.I * (t : ℂ)) • hatanoNelson N 0 γ) * gaugeMatrix N (-g)
    rw [Matrix.mul_smul, Matrix.smul_mul, ← hmat]
  rw [propagator_def, propagator_def, hconj]
  exact Matrix.exp_units_conj U ((-Complex.I * (t : ℂ)) • hatanoNelson N 0 γ)

private lemma maxPower_le_gauge_norm_mul_exp (N : ℕ) (g γ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    maxPower N g γ t ≤ ‖gaugeMatrix N g‖ * ‖gaugeMatrix N (-g)‖ * Real.exp (-γ * t) := by
  rw [maxPower_eq_l2_opNorm, propagator_eq_gaugeMatrix_mul]
  calc ‖gaugeMatrix N g * propagator N 0 γ t * gaugeMatrix N (-g)‖
    _ ≤ ‖gaugeMatrix N g * propagator N 0 γ t‖ * ‖gaugeMatrix N (-g)‖ := norm_mul_le _ _
    _ ≤ (‖gaugeMatrix N g‖ * ‖propagator N 0 γ t‖) * ‖gaugeMatrix N (-g)‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ = ‖gaugeMatrix N g‖ * ‖gaugeMatrix N (-g)‖ * maxPower N 0 γ t := by
        rw [maxPower_eq_l2_opNorm]; ring
    _ ≤ ‖gaugeMatrix N g‖ * ‖gaugeMatrix N (-g)‖ * Real.exp (-γ * t) :=
        mul_le_mul_of_nonneg_left (maxPower_zero_le_exp N γ ht) (by positivity)

private lemma bddAbove_maxPower_Ici (N : ℕ) (g : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    BddAbove ((fun t : ℝ ↦ maxPower N g γ t) '' Set.Ici 0) := by
  refine ⟨‖gaugeMatrix N g‖ * ‖gaugeMatrix N (-g)‖, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have ht0 : 0 ≤ t := ht
  have hexp : Real.exp (-γ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  calc maxPower N g γ t
    _ ≤ ‖gaugeMatrix N g‖ * ‖gaugeMatrix N (-g)‖ * Real.exp (-γ * t) :=
        maxPower_le_gauge_norm_mul_exp N g γ ht0
    _ ≤ ‖gaugeMatrix N g‖ * ‖gaugeMatrix N (-g)‖ * 1 :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = ‖gaugeMatrix N g‖ * ‖gaugeMatrix N (-g)‖ := mul_one _

/-- For the normal lattice `H_0` with `0 ≤ γ` and `1 ≤ N`, the Kreiss constant equals `1`. -/
theorem kreissConstHN_zero_eq_one {N : ℕ} (hN : 1 ≤ N) {γ : ℝ} (hγ : 0 ≤ γ) :
    kreissConstHN (hatanoNelson N 0 γ) = 1 := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have : IsStarNormal (-Complex.I • hatanoNelson N 0 γ) := isStarNormal_neg_I_smul_zero N γ
  have hsa : (-Complex.I • hatanoNelson N 0 γ).spectralAbscissa ≤ 0 := by
    rw [spectralAbscissa_neg_I_smul_zero hN γ]; linarith
  rw [kreissConstHN_def]
  exact Matrix.kreissConst_eq_one_of_isStarNormal_of_spectralAbscissa_nonpos
    (-Complex.I • hatanoNelson N 0 γ) hsa

/-- Lower Kreiss bracket (Section III, line 182):
`K(H_g) ≤ sup_{t ≥ 0} P_{max}(t)` for all `N : ℕ` and `0 ≤ γ`. -/
theorem kreissConstHN_le_sSup_maxPower (N : ℕ) (g γ : ℝ) (hγ : 0 ≤ γ) :
    kreissConstHN (hatanoNelson N g γ) ≤
      sSup ((fun t : ℝ ↦ maxPower N g γ t) '' Set.Ici 0) := by
  have hbdd := bddAbove_maxPower_Ici N g hγ
  rw [kreissConstHN_def]
  refine Matrix.kreissConst_le_of_forall_norm_exp_le (-Complex.I • hatanoNelson N g γ) ?_
  intro t ht
  rw [l2_opNorm_exp_eq_maxPower]
  exact le_csSup hbdd ⟨t, ht, rfl⟩

/-- Upper Kreiss bracket (Section III, line 182):
`sup_{t ≥ 0} P_{max}(t) ≤ e N K(H_g)` for all `N : ℕ` and `0 ≤ γ`. -/
theorem sSup_maxPower_le_exp_one_mul_card_mul_kreissConstHN (N : ℕ) (g γ : ℝ)
    (hγ : 0 ≤ γ) :
    sSup ((fun t : ℝ ↦ maxPower N g γ t) '' Set.Ici 0) ≤
      Real.exp 1 * (N : ℝ) * kreissConstHN (hatanoNelson N g γ) := by
  let M₀ : ℝ := ‖gaugeMatrix N g‖ * ‖gaugeMatrix N (-g)‖
  have hM₀ : 0 ≤ M₀ := by positivity
  have hbound : ∀ t : ℝ, 0 ≤ t →
      ‖exp ((t : ℂ) • (-Complex.I • hatanoNelson N g γ))‖ ≤ M₀ := fun t ht ↦ by
    rw [l2_opNorm_exp_eq_maxPower]
    have hexp : Real.exp (-γ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc maxPower N g γ t
      _ ≤ M₀ * Real.exp (-γ * t) := maxPower_le_gauge_norm_mul_exp N g γ ht
      _ ≤ M₀ * 1 := mul_le_mul_of_nonneg_left hexp hM₀
      _ = M₀ := mul_one _
  have hres := Matrix.l2_opNorm_inv_sub_le_of_forall_norm_exp_le
    (-Complex.I • hatanoNelson N g γ) hbound
  have hbdd : BddAbove
      ((fun ε : ℝ ↦ (-Complex.I • hatanoNelson N g γ).pseudospectralAbscissa ε / ε) ''
        Set.Ioi 0) :=
    (Matrix.bddAbove_pseudospectralAbscissa_div_iff _).mpr ⟨M₀, hM₀, hres.1, hres.2⟩
  have hkt := Matrix.sSup_l2_opNorm_exp_le_exp_one_mul_card_mul_kreissConst
    (-Complex.I • hatanoNelson N g γ) hbdd
  have him : (fun t : ℝ ↦ maxPower N g γ t) '' Set.Ici 0 =
      (fun t : ℝ ↦ ‖exp ((t : ℂ) • (-Complex.I • hatanoNelson N g γ))‖) '' Set.Ici 0 := by
    ext x
    simp only [Set.mem_image, l2_opNorm_exp_eq_maxPower]
  rw [him, kreissConstHN_def]
  simpa using hkt

/-- **Kreiss strict amplification criterion** (Section III, line 186): if `1 < K(H_g)`, then
there exists `t > 0` with `1 < maxPower N g γ t`. -/
theorem exists_one_lt_maxPower_of_one_lt_kreissConstHN {N : ℕ} {g γ : ℝ}
    (hK : 1 < kreissConstHN (hatanoNelson N g γ)) :
    ∃ t : ℝ, 0 < t ∧ 1 < maxPower N g γ t := by
  rw [kreissConstHN_def] at hK
  obtain ⟨t, ht, hgt⟩ := Matrix.exists_one_lt_l2_opNorm_exp_of_one_lt_kreissConst
    (-Complex.I • hatanoNelson N g γ) hK
  refine ⟨t, ht, ?_⟩
  change 1 < ‖exp ((t : ℂ) • (-Complex.I • hatanoNelson N g γ))‖ at hgt
  rwa [l2_opNorm_exp_eq_maxPower] at hgt

end TopologicalKreiss

/-! ### 4. SVD Optimal Initial Condition and Left-Edge Non-Amplification -/

section OptimalAndLeftEdge

/-- **SVD optimal initial condition (Section IV, Eq. 4)**: for any `1 ≤ N` and `t : ℝ`, the
propagator `G(t) = exp(-i t H_g)` admits a singular value decomposition `G(t) = U Σ Vᴴ` whose
largest singular value equals `maxPower N g γ t` and whose principal right- and left-singular
vectors `v₀, u₀` (the `0`-th columns of `V` and `U`) satisfy `‖v₀‖ = 1`, `‖u₀‖ = 1`,
`G(t) v₀ = maxPower N g γ t • u₀`, and `power N g γ v₀ t = maxPower N g γ t`. -/
theorem exists_svd_optimal_initial {N : ℕ} (hN : 1 ≤ N) (g γ t : ℝ) :
    ∃ (U V : Matrix.unitaryGroup (Fin N) ℂ) (v₀ u₀ : EuclideanSpace ℂ (Fin N)),
      propagator N g γ t =
        (U : Matrix (Fin N) (Fin N) ℂ) *
          Matrix.diagonal (fun i : Fin N ↦
            ((Matrix.toEuclideanLin (propagator N g γ t)).singularValues i : ℂ)) *
          (V : Matrix (Fin N) (Fin N) ℂ)ᴴ ∧
        (Matrix.toEuclideanLin (propagator N g γ t)).singularValues 0 = maxPower N g γ t ∧
        v₀ = (V : Matrix (Fin N) (Fin N) ℂ).toEuclideanLin (EuclideanSpace.single ⟨0, hN⟩ 1) ∧
        u₀ = (U : Matrix (Fin N) (Fin N) ℂ).toEuclideanLin (EuclideanSpace.single ⟨0, hN⟩ 1) ∧
        (∀ j : Fin N, v₀.ofLp j = (V : Matrix (Fin N) (Fin N) ℂ) j ⟨0, hN⟩) ∧
        (∀ j : Fin N, u₀.ofLp j = (U : Matrix (Fin N) (Fin N) ℂ) j ⟨0, hN⟩) ∧
        ‖v₀‖ = 1 ∧ ‖u₀‖ = 1 ∧
        (propagator N g γ t).toEuclideanLin v₀ = (maxPower N g γ t : ℂ) • u₀ ∧
        power N g γ v₀ t = maxPower N g γ t := by
  let G : Matrix (Fin N) (Fin N) ℂ := propagator N g γ t
  obtain ⟨U, V0, hSVD⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary G
  let V : Matrix.unitaryGroup (Fin N) ℂ := star V0
  let s : Fin N → ℝ := fun i ↦ (Matrix.toEuclideanLin G).singularValues i
  let D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun i ↦ (s i : ℂ))
  have hVh : (V : Matrix (Fin N) (Fin N) ℂ)ᴴ = (V0 : Matrix (Fin N) (Fin N) ℂ) := by
    change ((V0 : Matrix (Fin N) (Fin N) ℂ)ᴴ)ᴴ = _
    exact Matrix.conjTranspose_conjTranspose _
  let e₀ : EuclideanSpace ℂ (Fin N) := EuclideanSpace.single ⟨0, hN⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let v₀ : EuclideanSpace ℂ (Fin N) := (V : Matrix (Fin N) (Fin N) ℂ).toEuclideanLin e₀
  let u₀ : EuclideanSpace ℂ (Fin N) := (U : Matrix (Fin N) (Fin N) ℂ).toEuclideanLin e₀
  have hunit_norm : ∀ (W : Matrix.unitaryGroup (Fin N) ℂ) (x : EuclideanSpace ℂ (Fin N)),
      ‖(W : Matrix (Fin N) (Fin N) ℂ).toEuclideanLin x‖ = ‖x‖ := fun W x ↦ by
    simpa [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply] using (Matrix.UnitaryGroup.toLinearIsometryEquiv W).norm_map x
  have hs_nonneg : ∀ i : Fin N, 0 ≤ s i := fun i ↦
    LinearMap.singularValues_nonneg (Matrix.toEuclideanLin G) i
  have hs_anti : Antitone s := fun i j hij ↦
    LinearMap.singularValues_antitone (Matrix.toEuclideanLin G) (Fin.le_def.mp hij)
  have hDe₀ : D.toEuclideanLin e₀ = (s ⟨0, hN⟩ : ℂ) • e₀ := by
    apply WithLp.ofLp_injective 2
    ext i
    simp only [D, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, e₀,
      EuclideanSpace.single, PiLp.ofLp_single, PiLp.smul_apply, smul_eq_mul]
    by_cases hi : i = ⟨0, hN⟩
    · subst hi; simp
    · simp [hi]
  have hD_norm : ‖D‖ = s ⟨0, hN⟩ := by
    refine le_antisymm ?_ ?_
    · rw [← Matrix.l2_opNorm_toEuclideanCLM]
      refine ContinuousLinearMap.opNorm_le_bound _ (hs_nonneg ⟨0, hN⟩) fun x ↦ ?_
      have hsq : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) D) x‖ ^ 2 ≤ (s ⟨0, hN⟩ * ‖x‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hsi : s i ≤ s ⟨0, hN⟩ := hs_anti (Fin.le_def.mpr (Nat.zero_le i.1))
        have hsq_le : s i ^ 2 ≤ s ⟨0, hN⟩ ^ 2 := by nlinarith [hs_nonneg i, hs_nonneg ⟨0, hN⟩]
        have hcoord : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) D x).ofLp i‖ ^ 2 =
            s i ^ 2 * ‖x.ofLp i‖ ^ 2 := by
          simp only [Matrix.toEuclideanCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
            Matrix.mulVec_diagonal, D, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (hs_nonneg i), mul_pow]
        rw [hcoord]
        exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hs_nonneg ⟨0, hN⟩) (norm_nonneg x))).mp hsq
    · have h1 : ‖D.toEuclideanLin e₀‖ = s ⟨0, hN⟩ := by
        rw [hDe₀, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hs_nonneg ⟨0, hN⟩), he₀,
          mul_one]
      have h2 := (Matrix.toEuclideanCLM (𝕜 := ℂ) D).le_opNorm e₀
      rw [Matrix.toEuclideanCLM_apply, Matrix.l2_opNorm_toEuclideanCLM, h1, he₀, mul_one] at h2
      exact h2
  have hG_norm : ‖G‖ = ‖D‖ := by
    have hD_eq : D = (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * G * (V0 : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
      rw [hSVD, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        show (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * (U : Matrix (Fin N) (Fin N) ℂ) = 1 from U.prop.1,
        Matrix.one_mul, Matrix.mul_assoc,
        show (V0 : Matrix (Fin N) (Fin N) ℂ) * (V0 : Matrix (Fin N) (Fin N) ℂ)ᴴ = 1 from
          V0.prop.2, Matrix.mul_one]
      rfl
    have h1 : ‖G‖ ≤ ‖D‖ := by
      rw [hSVD, ← Matrix.l2_opNorm_toEuclideanCLM]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg D) fun x ↦ ?_
      rw [Matrix.toEuclideanCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
        Matrix.toLpLin_mul_same]
      change ‖(U : Matrix (Fin N) (Fin N) ℂ).toEuclideanLin
          (D.toEuclideanLin ((V0 : Matrix (Fin N) (Fin N) ℂ).toEuclideanLin x))‖ ≤ ‖D‖ * ‖x‖
      rw [hunit_norm U]
      have hle := (Matrix.toEuclideanCLM (𝕜 := ℂ) D).le_opNorm
        ((V0 : Matrix (Fin N) (Fin N) ℂ).toEuclideanLin x)
      rw [Matrix.toEuclideanCLM_apply, Matrix.l2_opNorm_toEuclideanCLM, hunit_norm V0] at hle
      exact hle
    have h2 : ‖D‖ ≤ ‖G‖ := by
      rw [hD_eq, ← Matrix.l2_opNorm_toEuclideanCLM]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg G) fun x ↦ ?_
      rw [Matrix.toEuclideanCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
        Matrix.toLpLin_mul_same]
      change ‖((star U : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ).toEuclideanLin
          (G.toEuclideanLin
            (((star V0 : Matrix.unitaryGroup (Fin N) ℂ) :
              Matrix (Fin N) (Fin N) ℂ).toEuclideanLin x))‖ ≤ ‖G‖ * ‖x‖
      rw [hunit_norm (star U)]
      have hle := (Matrix.toEuclideanCLM (𝕜 := ℂ) G).le_opNorm
        (((star V0 : Matrix.unitaryGroup (Fin N) ℂ) :
          Matrix (Fin N) (Fin N) ℂ).toEuclideanLin x)
      rw [Matrix.toEuclideanCLM_apply, Matrix.l2_opNorm_toEuclideanCLM,
        hunit_norm (star V0)] at hle
      exact hle
    exact le_antisymm h1 h2
  have hs0_eq : s ⟨0, hN⟩ = maxPower N g γ t := by
    rw [← hD_norm, ← hG_norm, ← maxPower_eq_l2_opNorm]
  have hGv₀ : G.toEuclideanLin v₀ = (maxPower N g γ t : ℂ) • u₀ := by
    have hG_eq : G = (U : Matrix (Fin N) (Fin N) ℂ) * D * (V : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
      rwa [hVh]
    dsimp [v₀]
    rw [hG_eq, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]
    change (U : Matrix (Fin N) (Fin N) ℂ).toEuclideanLin
        (D.toEuclideanLin (((V : Matrix (Fin N) (Fin N) ℂ)ᴴ).toEuclideanLin
          ((V : Matrix (Fin N) (Fin N) ℂ).toEuclideanLin e₀))) = _
    have hVV : ((V : Matrix (Fin N) (Fin N) ℂ)ᴴ).toEuclideanLin
        ((V : Matrix (Fin N) (Fin N) ℂ).toEuclideanLin e₀) = e₀ := by
      have h1 : (V : Matrix (Fin N) (Fin N) ℂ)ᴴ * (V : Matrix (Fin N) (Fin N) ℂ) = 1 := V.prop.1
      have h2 := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M.toEuclideanLin e₀) h1
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.toLpLin_one] using h2
    rw [hVV, hDe₀, map_smul, hs0_eq]
    rfl
  have hcol : ∀ (W : Matrix (Fin N) (Fin N) ℂ) (j : Fin N),
      (W.toEuclideanLin e₀).ofLp j = W j ⟨0, hN⟩ := fun W j ↦ by
    change (W *ᵥ e₀.ofLp) j = W j ⟨0, hN⟩
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨0, hN⟩]
    · simp [e₀, EuclideanSpace.single]
    · intro k _ hk
      have h0 : e₀.ofLp k = 0 := by simp [e₀, EuclideanSpace.single, hk]
      rw [h0, mul_zero]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  refine ⟨U, V, v₀, u₀, ?_, by simpa [s] using hs0_eq, rfl, rfl, fun j ↦ hcol _ j,
    fun j ↦ hcol _ j, ?_, ?_, hGv₀, ?_⟩
  · rwa [hVh]
  · simpa [v₀] using (hunit_norm V e₀).trans he₀
  · simpa [u₀] using (hunit_norm U e₀).trans he₀
  · rw [power_def, hGv₀, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by rw [maxPower_def]; exact norm_nonneg _),
      show ‖u₀‖ = 1 by simpa [u₀] using (hunit_norm U e₀).trans he₀, mul_one]

/-- **Left-edge exponential decay (Fig. 3, initial condition `i`)**: for `1 ≤ N`, `0 ≤ g`, and
`0 ≤ t`, exciting the left-edge skin site `e₀` yields `power N g γ e₀ t ≤ exp (-γ t)`. -/
theorem power_leftEdge_le_exp {N : ℕ} (hN : 1 ≤ N) {g γ : ℝ} (hg : 0 ≤ g) {t : ℝ}
    (ht : 0 ≤ t) :
    power N g γ (EuclideanSpace.single ⟨0, hN⟩ 1) t ≤ Real.exp (-γ * t) := by
  let e₀ : EuclideanSpace ℂ (Fin N) := EuclideanSpace.single ⟨0, hN⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hS_inv : (gaugeMatrix N (-g)).toEuclideanLin e₀ = (Real.exp g : ℂ) • e₀ := by
    apply WithLp.ofLp_injective 2
    ext i
    rw [gaugeMatrix_def]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, neg_neg,
      e₀, EuclideanSpace.single, PiLp.ofLp_single, PiLp.smul_apply, smul_eq_mul]
    by_cases hi : i = ⟨0, hN⟩
    · subst hi; simp
    · simp [hi]
  have hS_bound : ∀ y : EuclideanSpace ℂ (Fin N),
      ‖(gaugeMatrix N g).toEuclideanLin y‖ ≤ Real.exp (-g) * ‖y‖ := by
    intro y
    have hsq : ‖(gaugeMatrix N g).toEuclideanLin y‖ ^ 2 ≤ (Real.exp (-g) * ‖y‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hcoord : ‖((gaugeMatrix N g).toEuclideanLin y).ofLp i‖ ^ 2 =
          (Real.exp (-g * ((i.1 : ℝ) + 1))) ^ 2 * ‖y.ofLp i‖ ^ 2 := by
        rw [gaugeMatrix_def]
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
      have hexp_le : Real.exp (-g * ((i.1 : ℝ) + 1)) ≤ Real.exp (-g) := by
        refine Real.exp_le_exp.mpr ?_
        have hi0 : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg _
        nlinarith
      rw [hcoord]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le hexp_le 2)
        (sq_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (norm_nonneg y))).mp hsq
  have hact : (propagator N g γ t).toEuclideanLin e₀ =
      (gaugeMatrix N g).toEuclideanLin
        ((propagator N 0 γ t).toEuclideanLin ((Real.exp g : ℂ) • e₀)) := by
    rw [propagator_eq_gaugeMatrix_mul, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
      Matrix.toLpLin_mul_same]
    change (gaugeMatrix N g).toEuclideanLin
        ((propagator N 0 γ t).toEuclideanLin ((gaugeMatrix N (-g)).toEuclideanLin e₀)) = _
    rw [hS_inv]
  have hG0 : ‖(propagator N 0 γ t).toEuclideanLin ((Real.exp g : ℂ) • e₀)‖ ≤
      Real.exp (-γ * t) * Real.exp g := by
    have hle := (Matrix.toEuclideanCLM (𝕜 := ℂ) (propagator N 0 γ t)).le_opNorm
      ((Real.exp g : ℂ) • e₀)
    rw [Matrix.toEuclideanCLM_apply, Matrix.l2_opNorm_toEuclideanCLM, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, he₀, mul_one,
      ← maxPower_eq_l2_opNorm] at hle
    exact hle.trans
      (mul_le_mul_of_nonneg_right (maxPower_zero_le_exp N γ ht) (Real.exp_pos _).le)
  rw [power_def, hact]
  have h1 : Real.exp (-g) * Real.exp g = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc ‖(gaugeMatrix N g).toEuclideanLin
        ((propagator N 0 γ t).toEuclideanLin ((Real.exp g : ℂ) • e₀))‖
    _ ≤ Real.exp (-g) *
          ‖(propagator N 0 γ t).toEuclideanLin ((Real.exp g : ℂ) • e₀)‖ := hS_bound _
    _ ≤ Real.exp (-g) * (Real.exp (-γ * t) * Real.exp g) :=
        mul_le_mul_of_nonneg_left hG0 (Real.exp_pos _).le
    _ = (Real.exp (-g) * Real.exp g) * Real.exp (-γ * t) := by ring
    _ = Real.exp (-γ * t) := by rw [h1, one_mul]

/-- **Left-edge non-amplification (Section IV, Fig. 3)**: for `1 ≤ N`, `0 ≤ g`, `0 ≤ γ`, and
`0 ≤ t`, `power N g γ e₀ t ≤ 1`. -/
theorem power_leftEdge_le_one {N : ℕ} (hN : 1 ≤ N) {g γ : ℝ} (hg : 0 ≤ g) (hγ : 0 ≤ γ)
    {t : ℝ} (ht : 0 ≤ t) :
    power N g γ (EuclideanSpace.single ⟨0, hN⟩ 1) t ≤ 1 :=
  (power_leftEdge_le_exp hN hg ht).trans (Real.exp_le_one_iff.mpr (by nlinarith))

/-- **Nonnormality is not sufficient for amplification (Section IV, line 206)**: for every
`2 ≤ N`, `0 < g`, and `0 ≤ γ`, `H_g` is nonnormal (`¬ IsStarNormal (hatanoNelson N g γ)`), yet
the left-edge unit excitation `e₀` never amplifies (`power N g γ e₀ t ≤ 1` for all `t ≥ 0`). -/
theorem not_isStarNormal_and_leftEdge_le_one {N : ℕ} (hN : 2 ≤ N) {g γ : ℝ} (hg : 0 < g)
    (hγ : 0 ≤ γ) :
    ¬ IsStarNormal (hatanoNelson N g γ) ∧
      ∀ t : ℝ, 0 ≤ t → power N g γ (EuclideanSpace.single ⟨0, by omega⟩ 1) t ≤ 1 := by
  refine ⟨?_, fun t ht ↦ power_leftEdge_le_one (by omega) hg.le hγ ht⟩
  rw [isStarNormal_hatanoNelson_iff hN]
  exact hg.ne'

end OptimalAndLeftEdge

end Papers.arxiv_2206_11879
