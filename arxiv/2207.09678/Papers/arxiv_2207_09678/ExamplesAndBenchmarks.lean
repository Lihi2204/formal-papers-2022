module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Akerson, "Optimal Structures for
   Failure Resistance Under Impact", arXiv:2207.09678 (arXiv:2207.09678v1),
   https://arxiv.org/abs/2207.09678, DOI: https://doi.org/10.1016/j.jmps.2022.105172. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2207_09678.Constitutive
public import Papers.arxiv_2207_09678.Defs
public import Papers.arxiv_2207_09678.ForwardVariational
public import Papers.arxiv_2207_09678.MaterialInterpolation
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Benchmark Problems, Density Filtering, Objectives, and Joint Non-Vacuity

Bochner space–time displacement norms, cone-weight density filtering and transpose sensitivity
chain rules, solid–void blast objectives, Gaussian/triangular blast pulses, Bézier slope
continuation, asymmetric contact elements, Fig. 11 strength–toughness amplification, and 3D joint
non-vacuity checks for Andrew Akerson, *Optimal Structures for Failure Resistance Under Impact*
(`arXiv:2207.09678v1`), formalized under standard Lean axioms.

## Main declarations

- **Bochner displacement norm (Sec. 3.1.3 & Eq. (61))**: `bochnerSobolevNorm`, `_nonneg`,
  `_smul`, `_add_le`, `_const`, `_two_eq_sqrt_integral`, `_four_eq_integral`.
- **Density filter & transpose sensitivities (Sec. 3.3)**: `coneFilterWeight`,
  `coneFilterRowSum`, `_pos`, `densityFilterMatrix`, `_nonneg`,
  `sum_densityFilterMatrix_row_eq_one`, `filteredDesign`, `_const`, `_mem_Icc`,
  `filteredDesign_transpose_sensitivity`, `dotProductCLM`, `filteredDesignL`,
  `hasFDerivAt_comp_filteredDesign`.
- **Blast objective, loading & continuation (Sec. 5.1, Eqs. (61)–(64), Table 1)**:
  `concaveObjPenalty`, `strictMonoOn_`, `strictConcaveOn_`, `_ge_id`, `hasDerivAt_`,
  `plasticDissipationMeasure`, `damageDissipationMeasure`, `blastObjective`, `_nonneg`,
  `isotropicYoung3D`, `table1RefDuration`, `table1FinalTime`, `table1RefImpulse`,
  `blastSpatialProfile`, `triangularBlastPulse`, `_integral`, `solidVoidContinuation`,
  `_isAdmissible`.
- **Two-material impact & asymmetric contact (Sec. 5.2, Eqs. (65)–(66), Table 2, Fig. 11)**:
  `asymmetricContactEnergy`, `asymmetricContactStress`, `_eq_elasticEnergy`, `hasFDerivAt_`,
  `flyerKineticEnergy`, `amplifiedStrongToughComposite`, `_isAdmissible`,
  `amplifiedComposite_strictConvexOn`, `benchmarks_joint_nonvacuity`.

## Source correspondence & errata

- `main.tex` (`arXiv:2207.09678v1`): Sec. 3.1.3, Sec. 3.3,
  Sec. 5.1 (Eqs. (61)–(64), Table 1, Fig. 5), and Sec. 5.2 (Eqs. (65)–(66), Table 2, Figs. 7–11).
  Source discrepancies: None.
-/

public section
namespace Papers.arxiv_2207_09678
open Filter MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix Topology

/-! ### 1. Bochner Space–Time Displacement Norm (Sec. 3.1.3 & Sec. 5.1 Eq. (61)) -/
section BochnerDisplacementNorm
/-- Bochner $L^s(0, T; H^1(\Omega; \mathbb{R}^d))$ norm
$\| (\| u \|_{H^1(\Omega)}) \|_{L^s(0, T)}$. -/
noncomputable def bochnerSobolevNorm {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (T s : ℝ) (u : ℝ → SobolevH1Vec Ω) : ℝ :=
  MeasureTheory.lpNorm u (ENNReal.ofReal s) (volume.restrict (Set.Ioo (0 : ℝ) T))
theorem bochnerSobolevNorm_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (T s : ℝ) (u : ℝ → SobolevH1Vec Ω) : bochnerSobolevNorm T s u =
      MeasureTheory.lpNorm u (ENNReal.ofReal s) (volume.restrict (Set.Ioo (0 : ℝ) T)) := by rfl
theorem bochnerSobolevNorm_nonneg {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (T s : ℝ) (u : ℝ → SobolevH1Vec Ω) : 0 ≤ bochnerSobolevNorm T s u := by
  rw [bochnerSobolevNorm_def]; exact lpNorm_nonneg
theorem bochnerSobolevNorm_smul {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (T s c : ℝ) (u : ℝ → SobolevH1Vec Ω) :
    bochnerSobolevNorm T s (c • u) = |c| * bochnerSobolevNorm T s u := by
  rw [bochnerSobolevNorm_def, bochnerSobolevNorm_def, lpNorm_const_smul]; simp [Real.norm_eq_abs]
theorem bochnerSobolevNorm_add_le {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {T s : ℝ} {u v : ℝ → SobolevH1Vec Ω} (hs : 1 ≤ s)
    (hu : MemLp u (ENNReal.ofReal s) (volume.restrict (Set.Ioo (0 : ℝ) T))) :
    bochnerSobolevNorm T s (u + v) ≤ bochnerSobolevNorm T s u + bochnerSobolevNorm T s v := by
  rw [bochnerSobolevNorm_def, bochnerSobolevNorm_def, bochnerSobolevNorm_def]
  exact lpNorm_add_le hu (ENNReal.one_le_ofReal.mpr hs)
theorem bochnerSobolevNorm_const {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {T s : ℝ} (hs : 0 < s) (hT : 0 ≤ T) (u0 : SobolevH1Vec Ω) :
    bochnerSobolevNorm T s (fun _ ↦ u0) = ‖u0‖ * T ^ (1 / s) := by
  have hp0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
  rw [bochnerSobolevNorm_def, lpNorm_const' hp0 ENNReal.ofReal_ne_top u0,
    ENNReal.toReal_ofReal hs.le, inv_eq_one_div, Measure.real_def, Measure.restrict_apply_univ,
    Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hT]
theorem bochnerSobolevNorm_eq_integral_rpow {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {T s : ℝ} (hs : 0 < s) {u : ℝ → SobolevH1Vec Ω}
    (hu : AEStronglyMeasurable u (volume.restrict (Set.Ioo (0 : ℝ) T))) :
    bochnerSobolevNorm T s u = (∫ t in Set.Ioo (0 : ℝ) T, ‖u t‖ ^ s) ^ (1 / s) := by
  have hp0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
  rw [bochnerSobolevNorm_def, lpNorm_eq_integral_norm_rpow_toReal hp0 ENNReal.ofReal_ne_top hu,
    ENNReal.toReal_ofReal hs.le, inv_eq_one_div]
/-- Sec. 3.1.3 specialization: $\| \| u \| \| = \| (\| u \|_{H^1(\Omega)}) \|_{L^2(0, T)}$. -/
theorem bochnerSobolevNorm_two_eq_sqrt_integral {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {T : ℝ} {u : ℝ → SobolevH1Vec Ω}
    (hu : AEStronglyMeasurable u (volume.restrict (Set.Ioo (0 : ℝ) T))) :
    bochnerSobolevNorm T 2 u = Real.sqrt (∫ t in Set.Ioo (0 : ℝ) T, ‖u t‖ ^ 2) := by
  rw [bochnerSobolevNorm_eq_integral_rpow two_pos hu, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]
theorem bochnerSobolevNorm_two_const {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {T : ℝ} (hT : 0 ≤ T) (u0 : SobolevH1Vec Ω) :
    bochnerSobolevNorm T 2 (fun _ ↦ u0) = ‖u0‖ * Real.sqrt T := by
  rw [bochnerSobolevNorm_const two_pos hT u0, Real.sqrt_eq_rpow]
/-- Sec. 5.1 Eq. (61) specialization: $L^4(0, T; H^1(\Omega))$ displacement norm. -/
theorem bochnerSobolevNorm_four_eq_integral {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {T : ℝ} {u : ℝ → SobolevH1Vec Ω}
    (hu : AEStronglyMeasurable u (volume.restrict (Set.Ioo (0 : ℝ) T))) :
    bochnerSobolevNorm T 4 u = (∫ t in Set.Ioo (0 : ℝ) T, ‖u t‖ ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
  rw [bochnerSobolevNorm_eq_integral_rpow (by norm_num) hu]; norm_cast
theorem bochnerSobolevNorm_four_const {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {T : ℝ} (hT : 0 ≤ T) (u0 : SobolevH1Vec Ω) :
    bochnerSobolevNorm T 4 (fun _ ↦ u0) = ‖u0‖ * T ^ (1 / 4 : ℝ) :=
  bochnerSobolevNorm_const (by norm_num) hT u0
end BochnerDisplacementNorm

/-! ### 2. Cone-Weight Density Filter and Transpose Sensitivity Chain Rule (Sec. 3.3) -/
section DensityFilter
/-- Linear cone filter weight $w_R(x, y) = \max(0, R - \| x - y \|)$. -/
noncomputable def coneFilterWeight {d : ℕ} (R : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ := max 0 (R - dist x y)
theorem coneFilterWeight_def {d : ℕ} (R : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    coneFilterWeight R x y = max 0 (R - dist x y) := by rfl
theorem coneFilterWeight_nonneg {d : ℕ} (R : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ coneFilterWeight R x y := le_max_left 0 _
theorem coneFilterWeight_self {d : ℕ} {R : ℝ} (hR : 0 ≤ R) (x : EuclideanSpace ℝ (Fin d)) :
    coneFilterWeight R x x = R := by
  rw [coneFilterWeight_def, dist_self, sub_zero, max_eq_right hR]
/-- Row sum $\sum_{j} w_R(x_i, x_j)$ normalizing the discrete density filter at element $i$. -/
noncomputable def coneFilterRowSum {ne d : ℕ} (R : ℝ)
    (x : Fin ne → EuclideanSpace ℝ (Fin d)) (i : Fin ne) : ℝ :=
  ∑ j : Fin ne, coneFilterWeight R (x i) (x j)
theorem coneFilterRowSum_def {ne d : ℕ} (R : ℝ)
    (x : Fin ne → EuclideanSpace ℝ (Fin d)) (i : Fin ne) :
    coneFilterRowSum R x i = ∑ j : Fin ne, coneFilterWeight R (x i) (x j) := by rfl
theorem coneFilterRowSum_pos {ne d : ℕ} {R : ℝ} (hR : 0 < R)
    (x : Fin ne → EuclideanSpace ℝ (Fin d)) (i : Fin ne) : 0 < coneFilterRowSum R x i := by
  have hle : coneFilterWeight R (x i) (x i) ≤ coneFilterRowSum R x i := by
    rw [coneFilterRowSum_def]
    exact Finset.single_le_sum (fun j _ ↦ coneFilterWeight_nonneg R (x i) (x j))
      (Finset.mem_univ i)
  rw [coneFilterWeight_self hR.le] at hle; exact hR.trans_le hle
/-- Re-normalized cone-weight density filter matrix
$W_{ij} = w_R(x_i, x_j) / \sum_k w_R(x_i, x_k)$. -/
noncomputable def densityFilterMatrix {ne d : ℕ} (R : ℝ)
    (x : Fin ne → EuclideanSpace ℝ (Fin d)) : Matrix (Fin ne) (Fin ne) ℝ :=
  Matrix.of fun i j ↦ coneFilterWeight R (x i) (x j) / coneFilterRowSum R x i
theorem densityFilterMatrix_def {ne d : ℕ} (R : ℝ)
    (x : Fin ne → EuclideanSpace ℝ (Fin d)) : densityFilterMatrix R x =
      Matrix.of fun i j ↦ coneFilterWeight R (x i) (x j) / coneFilterRowSum R x i := by rfl
@[simp, grind =] theorem densityFilterMatrix_apply {ne d : ℕ} (R : ℝ)
    (x : Fin ne → EuclideanSpace ℝ (Fin d)) (i j : Fin ne) : densityFilterMatrix R x i j =
      coneFilterWeight R (x i) (x j) / coneFilterRowSum R x i := by rfl
theorem densityFilterMatrix_nonneg {ne d : ℕ} (R : ℝ)
    (x : Fin ne → EuclideanSpace ℝ (Fin d)) (i j : Fin ne) :
    0 ≤ densityFilterMatrix R x i j := by
  rw [densityFilterMatrix_apply]
  exact div_nonneg (coneFilterWeight_nonneg R (x i) (x j))
    (Finset.sum_nonneg fun k _ ↦ coneFilterWeight_nonneg R (x i) (x k))
theorem sum_densityFilterMatrix_row_eq_one {ne d : ℕ} {R : ℝ} (hR : 0 < R)
    (x : Fin ne → EuclideanSpace ℝ (Fin d)) (i : Fin ne) :
    ∑ j : Fin ne, densityFilterMatrix R x i j = 1 := by
  simp only [densityFilterMatrix_apply]
  rw [← Finset.sum_div, ← coneFilterRowSum_def, div_self (coneFilterRowSum_pos hR x i).ne']
/-- Filtered elementwise design densities $\eta = W \rho$. -/
noncomputable def filteredDesign {ne d : ℕ} (R : ℝ)
    (x : Fin ne → EuclideanSpace ℝ (Fin d)) (rho : Fin ne → ℝ) : Fin ne → ℝ :=
  densityFilterMatrix R x *ᵥ rho
theorem filteredDesign_def {ne d : ℕ} (R : ℝ)
    (x : Fin ne → EuclideanSpace ℝ (Fin d)) (rho : Fin ne → ℝ) :
    filteredDesign R x rho = densityFilterMatrix R x *ᵥ rho := by rfl
@[simp, grind =] theorem filteredDesign_apply {ne d : ℕ} (R : ℝ)
    (x : Fin ne → EuclideanSpace ℝ (Fin d)) (rho : Fin ne → ℝ) (i : Fin ne) :
    filteredDesign R x rho i = ∑ j : Fin ne, densityFilterMatrix R x i j * rho j := by rfl
theorem filteredDesign_const {ne d : ℕ} {R : ℝ} (hR : 0 < R)
    (x : Fin ne → EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    filteredDesign R x (fun _ ↦ c) = fun _ ↦ c := by
  ext i; rw [filteredDesign_apply, ← Finset.sum_mul, sum_densityFilterMatrix_row_eq_one hR x i,
    one_mul]
theorem filteredDesign_mem_Icc {ne d : ℕ} {R a b : ℝ} (hR : 0 < R)
    (x : Fin ne → EuclideanSpace ℝ (Fin d)) {rho : Fin ne → ℝ}
    (hrho : ∀ j : Fin ne, rho j ∈ Set.Icc a b) (i : Fin ne) :
    filteredDesign R x rho i ∈ Set.Icc a b := by
  rw [Set.mem_Icc, filteredDesign_apply]; have hrow := sum_densityFilterMatrix_row_eq_one hR x i
  refine ⟨?_, ?_⟩
  · simpa only [← Finset.sum_mul, hrow, one_mul] using Finset.sum_le_sum (s := Finset.univ)
      fun j _ ↦ mul_le_mul_of_nonneg_left (hrho j).1 (densityFilterMatrix_nonneg R x i j)
  · simpa only [← Finset.sum_mul, hrow, one_mul] using Finset.sum_le_sum (s := Finset.univ)
      fun j _ ↦ mul_le_mul_of_nonneg_left (hrho j).2 (densityFilterMatrix_nonneg R x i j)
/-- Adjoint sensitivity identity
$g \cdot (W \delta\rho) = (W^{\mathsf{T}} g) \cdot \delta\rho$. -/
theorem filteredDesign_transpose_sensitivity {ne d : ℕ} (R : ℝ)
    (x : Fin ne → EuclideanSpace ℝ (Fin d)) (g δρ : Fin ne → ℝ) :
    g ⬝ᵥ filteredDesign R x δρ = ((densityFilterMatrix R x)ᵀ *ᵥ g) ⬝ᵥ δρ := by
  rw [filteredDesign_def, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
/-- Continuous linear dot-product functional $v \mapsto g \cdot v$ on $\mathbb{R}^{n_e}$. -/
noncomputable def dotProductCLM {ne : ℕ} (g : Fin ne → ℝ) : (Fin ne → ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ g ⬝ᵥ v, map_add' := fun u v ↦ dotProduct_add g u v
      map_smul' := fun c u ↦ by simp only [RingHom.id_apply, smul_eq_mul, dotProduct_smul] }
    (∑ j : Fin ne, |g j|) fun v ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Real.norm_eq_abs, dotProduct, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left
        ((Real.norm_eq_abs (v j)).symm.le.trans (norm_le_pi_norm v j)) (abs_nonneg (g j))
@[simp, grind =] theorem dotProductCLM_apply {ne : ℕ} (g v : Fin ne → ℝ) :
    dotProductCLM g v = g ⬝ᵥ v := by rfl
/-- Continuous linear cone-weight density filter operator $\rho \mapsto W \rho$. -/
noncomputable def filteredDesignL {ne d : ℕ} (R : ℝ)
    (x : Fin ne → EuclideanSpace ℝ (Fin d)) : (Fin ne → ℝ) →L[ℝ] (Fin ne → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun rho ↦ filteredDesign R x rho
      map_add' := fun u v ↦ by rw [filteredDesign_def, Matrix.mulVec_add]; rfl
      map_smul' := fun c u ↦ by rw [filteredDesign_def, Matrix.mulVec_smul]; rfl }
    (∑ i : Fin ne, ∑ j : Fin ne, |densityFilterMatrix R x i j|) fun rho ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (norm_nonneg rho))).mpr fun i ↦ ?_
      rw [filteredDesign_apply, Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h1 : (∑ j : Fin ne, |densityFilterMatrix R x i j * rho j|) ≤
          (∑ j : Fin ne, |densityFilterMatrix R x i j|) * ‖rho‖ := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left
          ((Real.norm_eq_abs (rho j)).symm.le.trans (norm_le_pi_norm rho j)) (abs_nonneg _)
      have hrow : (∑ j : Fin ne, |densityFilterMatrix R x i j|) ≤
          ∑ i' : Fin ne, ∑ j' : Fin ne, |densityFilterMatrix R x i' j'| :=
        Finset.single_le_sum (f := fun i' ↦ ∑ j' : Fin ne, |densityFilterMatrix R x i' j'|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
      exact h1.trans (mul_le_mul_of_nonneg_right hrow (norm_nonneg rho))
@[simp, grind =] theorem filteredDesignL_apply {ne d : ℕ} (R : ℝ)
    (x : Fin ne → EuclideanSpace ℝ (Fin d)) (rho : Fin ne → ℝ) :
    filteredDesignL R x rho = filteredDesign R x rho := by rfl
theorem hasFDerivAt_filteredDesign {ne d : ℕ} (R : ℝ)
    (x : Fin ne → EuclideanSpace ℝ (Fin d)) (rho : Fin ne → ℝ) :
    HasFDerivAt (filteredDesign R x) (filteredDesignL R x) rho := by
  simpa using (filteredDesignL R x).hasFDerivAt (x := rho)
private lemma clm_eq_dotProductCLM {ne : ℕ} (L : (Fin ne → ℝ) →L[ℝ] ℝ) :
    L = dotProductCLM (fun j ↦ L (Pi.single j 1)) := by
  ext v; have hv : v = ∑ j : Fin ne, v j • Pi.single j (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, smul_eq_mul, dotProductCLM_apply, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
/-- Chain rule for filtered design sensitivities:
$D_\rho (J \circ W)(\rho)[\delta\rho] = (W^{\mathsf{T}} \nabla_\eta J) \cdot \delta\rho$. -/
theorem hasFDerivAt_comp_filteredDesign {ne d : ℕ} (R : ℝ)
    (x : Fin ne → EuclideanSpace ℝ (Fin d)) {J : (Fin ne → ℝ) → ℝ}
    {dJ : (Fin ne → ℝ) →L[ℝ] ℝ} {rho : Fin ne → ℝ}
    (hJ : HasFDerivAt J dJ (filteredDesign R x rho)) :
    HasFDerivAt (fun r ↦ J (filteredDesign R x r))
      (dotProductCLM ((densityFilterMatrix R x)ᵀ *ᵥ (fun j ↦ dJ (Pi.single j 1)))) rho := by
  have hcomp : HasFDerivAt (fun r ↦ J (filteredDesign R x r))
      (dJ.comp (filteredDesignL R x)) rho := hJ.comp rho (hasFDerivAt_filteredDesign R x rho)
  refine hcomp.congr_fderiv ?_; ext δρ
  rw [ContinuousLinearMap.comp_apply, filteredDesignL_apply, dotProductCLM_apply,
    ← filteredDesign_transpose_sensitivity]
  exact congrArg (· (filteredDesign R x δρ)) (clm_eq_dotProductCLM dJ)
end DensityFilter

/-! ### 3. Solid–Void Blast Loading, Objective, and Continuation (Sec. 5.1) -/
section BlastObjectiveAndContinuation
/-- Concave objective penalization $P(\eta) = 1 - (1 - \eta)^{p_O}$ (Eq. (64)). -/
noncomputable def concaveObjPenalty (pO eta : ℝ) : ℝ := 1 - (1 - eta) ^ pO
theorem concaveObjPenalty_def (pO eta : ℝ) :
    concaveObjPenalty pO eta = 1 - (1 - eta) ^ pO := by rfl
@[simp, grind =] theorem concaveObjPenalty_zero (pO : ℝ) : concaveObjPenalty pO 0 = 0 := by
  rw [concaveObjPenalty_def, sub_zero, Real.one_rpow, sub_self]
theorem concaveObjPenalty_one {pO : ℝ} (hp : pO ≠ 0) : concaveObjPenalty pO 1 = 1 := by
  rw [concaveObjPenalty_def, sub_self, Real.zero_rpow hp, sub_zero]
theorem concaveObjPenalty_nonneg {pO eta : ℝ} (hp : 0 ≤ pO) (heta : eta ∈ Set.Icc 0 1) :
    0 ≤ concaveObjPenalty pO eta := by
  rw [concaveObjPenalty_def, sub_nonneg]
  exact Real.rpow_le_one (sub_nonneg.mpr heta.2) (by linarith [heta.1]) hp
theorem hasDerivAt_concaveObjPenalty {pO eta : ℝ} (heta : eta < 1) :
    HasDerivAt (concaveObjPenalty pO) (pO * (1 - eta) ^ (pO - 1)) eta := by
  have h1 : 1 - eta ≠ 0 := sub_ne_zero.mpr heta.ne'
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) eta := by
    simpa using (hasDerivAt_id' eta).const_sub (1 : ℝ)
  have hpow : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ pO) (pO * (1 - eta) ^ (pO - 1) * (-1)) eta :=
    (Real.hasDerivAt_rpow_const (Or.inl h1)).comp eta hsub
  rw [show concaveObjPenalty pO = fun x ↦ 1 - (1 - x) ^ pO from funext (concaveObjPenalty_def pO)]
  exact (hpow.const_sub (1 : ℝ)).congr_deriv (by ring)
theorem strictMonoOn_concaveObjPenalty {pO : ℝ} (hp : 0 < pO) :
    StrictMonoOn (concaveObjPenalty pO) (Set.Iic 1) := by
  intro x _ y hy hxy; rw [concaveObjPenalty_def, concaveObjPenalty_def]
  have hpow : (1 - y) ^ pO < (1 - x) ^ pO :=
    Real.rpow_lt_rpow (sub_nonneg.mpr hy) (by linarith) hp
  linarith
theorem strictConcaveOn_concaveObjPenalty {pO : ℝ} (hp : 1 < pO) :
    StrictConcaveOn ℝ (Set.Icc 0 1) (concaveObjPenalty pO) := by
  have hconv : StrictConvexOn ℝ (Set.Icc 0 1) (fun eta : ℝ ↦ (1 - eta) ^ pO) := by
    refine ⟨convex_Icc 0 1, fun x hx y hy hxy u v hu hv huv ↦ ?_⟩
    have h1 : 1 - (u • x + v • y) = u • (1 - x) + v • (1 - y) := by
      simp only [smul_eq_mul]; linear_combination -huv
    dsimp only; rw [h1]; exact (strictConvexOn_rpow hp).2 (sub_nonneg.mpr hx.2)
      (sub_nonneg.mpr hy.2) (fun h ↦ hxy (by linarith)) hu hv huv
  refine ⟨convex_Icc 0 1, fun x hx y hy hxy u v hu hv huv ↦ ?_⟩
  have hfx := hconv.2 hx hy hxy hu hv huv
  calc u • concaveObjPenalty pO x + v • concaveObjPenalty pO y
      = 1 - (u • (1 - x) ^ pO + v • (1 - y) ^ pO) := by
        simp only [concaveObjPenalty_def, smul_eq_mul]; linear_combination huv
    _ < 1 - (1 - (u • x + v • y)) ^ pO := by linarith
    _ = concaveObjPenalty pO (u • x + v • y) := by rw [concaveObjPenalty_def]
theorem concaveObjPenalty_ge_id {pO eta : ℝ} (hp : 1 ≤ pO) (heta : eta ∈ Set.Icc 0 1) :
    eta ≤ concaveObjPenalty pO eta := by
  rw [concaveObjPenalty_def]
  have hpow : (1 - eta) ^ pO ≤ (1 - eta) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge'
    (sub_nonneg.mpr heta.2) (by linarith [heta.1]) zero_le_one hp
  rw [Real.rpow_one] at hpow; linarith
/-- Accumulated plastic dissipation measure $\mathcal{D}^p$ in Eq. (62). -/
noncomputable def plasticDissipationMeasure {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (p : ElastoplasticMaterial) (pO : ℝ)
    (eta : EuclideanSpace ℝ (Fin d) → ℝ) (aT : W1p volume Ω 2)
    (qT : EuclideanSpace ℝ (Fin d) → ℝ) (qDot : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (T : ℝ) : ℝ :=
  ∫ x in ↑Ω, degradation p.residualStiffness (W1p.value aT x) *
    (concaveObjPenalty pO (eta x) * plasticPotential p (qT x) +
      ∫ t in (0 : ℝ)..T, concaveObjPenalty pO (eta x) * plasticRatePotReal p (qDot t x))
theorem plasticDissipationMeasure_def {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (p : ElastoplasticMaterial) (pO : ℝ)
    (eta : EuclideanSpace ℝ (Fin d) → ℝ) (aT : W1p volume Ω 2)
    (qT : EuclideanSpace ℝ (Fin d) → ℝ) (qDot : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ) :
    plasticDissipationMeasure Ω p pO eta aT qT qDot T =
      ∫ x in ↑Ω, degradation p.residualStiffness (W1p.value aT x) *
        (concaveObjPenalty pO (eta x) * plasticPotential p (qT x) +
          ∫ t in (0 : ℝ)..T, concaveObjPenalty pO (eta x) * plasticRatePotReal p (qDot t x)) :=
  by rfl
/-- Damage dissipation measure $\mathcal{D}^a$ in Eq. (62). -/
noncomputable def damageDissipationMeasure {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (p : ElastoplasticMaterial) (pO : ℝ)
    (eta : EuclideanSpace ℝ (Fin d) → ℝ) (aT : W1p volume Ω 2)
    (psi0 : ℝ → ℝ) (aDot : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ) : ℝ :=
  ∫ x in ↑Ω, (concaveObjPenalty pO (eta x) * p.toughness *
      damageHardening p.damageLinearWeight (W1p.value aT x) / (4 * p.cw * p.lengthScale) +
    ∫ t in (0 : ℝ)..T, concaveObjPenalty pO (eta x) * psi0 (aDot t x))
theorem damageDissipationMeasure_def {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (p : ElastoplasticMaterial) (pO : ℝ)
    (eta : EuclideanSpace ℝ (Fin d) → ℝ) (aT : W1p volume Ω 2)
    (psi0 : ℝ → ℝ) (aDot : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ) :
    damageDissipationMeasure Ω p pO eta aT psi0 aDot T =
      ∫ x in ↑Ω, (concaveObjPenalty pO (eta x) * p.toughness *
          damageHardening p.damageLinearWeight (W1p.value aT x) / (4 * p.cw * p.lengthScale) +
        ∫ t in (0 : ℝ)..T, concaveObjPenalty pO (eta x) * psi0 (aDot t x)) := by rfl
/-- Trajectory objective $\mathcal{O}$ for dynamic blast/impact optimization (Eq. (61)). -/
noncomputable def blastObjective {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (p : ElastoplasticMaterial) (o : ImpactObjectiveWeights) (u : ℝ → SobolevH1Vec Ω)
    (eta : EuclideanSpace ℝ (Fin d) → ℝ) (aT : W1p volume Ω 2)
    (qT : EuclideanSpace ℝ (Fin d) → ℝ) (qDot : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (psi0 : ℝ → ℝ) (aDot : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (o.sigmaY0 * o.domainLength / o.finalTime ^ (1 / o.timeExp)) *
      bochnerSobolevNorm o.finalTime o.timeExp u +
    o.plasticWeight *
      plasticDissipationMeasure Ω p o.concavityPower eta aT qT qDot o.finalTime +
    o.damageWeight *
      damageDissipationMeasure Ω p o.concavityPower eta aT psi0 aDot o.finalTime
theorem blastObjective_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (p : ElastoplasticMaterial) (o : ImpactObjectiveWeights) (u : ℝ → SobolevH1Vec Ω)
    (eta : EuclideanSpace ℝ (Fin d) → ℝ) (aT : W1p volume Ω 2)
    (qT : EuclideanSpace ℝ (Fin d) → ℝ) (qDot : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (psi0 : ℝ → ℝ) (aDot : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    blastObjective Ω p o u eta aT qT qDot psi0 aDot =
      (o.sigmaY0 * o.domainLength / o.finalTime ^ (1 / o.timeExp)) *
          bochnerSobolevNorm o.finalTime o.timeExp u +
        o.plasticWeight *
          plasticDissipationMeasure Ω p o.concavityPower eta aT qT qDot o.finalTime +
        o.damageWeight *
          damageDissipationMeasure Ω p o.concavityPower eta aT psi0 aDot o.finalTime := by rfl
theorem plasticDissipationMeasure_nonneg {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {p : ElastoplasticMaterial} (hp : p.IsPhysical)
    {pO : ℝ} (hpO : 0 ≤ pO) {eta : EuclideanSpace ℝ (Fin d) → ℝ}
    (heta : ∀ x, eta x ∈ Set.Icc 0 1) (aT : W1p volume Ω 2)
    {qT : EuclideanSpace ℝ (Fin d) → ℝ} (hqT : ∀ x, 0 ≤ qT x)
    {qDot : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hqDot : ∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ qDot t x) :
    0 ≤ plasticDissipationMeasure Ω p pO eta aT qT qDot T := by
  rw [ElastoplasticMaterial.isPhysical_iff] at hp
  rcases hp with ⟨_, _, _, hy, hep0, hn, hr, hm, _, _, _, hd1, _⟩
  rw [plasticDissipationMeasure_def]
  refine integral_nonneg fun x ↦ mul_nonneg (degradation_nonneg hd1.le _) ?_
  have hP := concaveObjPenalty_nonneg hpO (heta x)
  have hWp : 0 ≤ plasticPotential p (qT x) := by
    rw [plasticPotential_def]
    have hpow := Real.rpow_nonneg (div_nonneg (hqT x) hep0.le)
      ((p.hardeningPower + 1) / p.hardeningPower)
    exact mul_nonneg hy.le (add_nonneg (hqT x)
      (mul_nonneg (div_nonneg (mul_nonneg hn.le hep0.le) (by linarith)) hpow))
  have hg : 0 ≤ ∫ t in (0 : ℝ)..T,
      concaveObjPenalty pO (eta x) * plasticRatePotReal p (qDot t x) :=
    intervalIntegral.integral_nonneg hT fun t ht ↦
      mul_nonneg hP (plasticRatePotReal_nonneg hy.le hr hm (hqDot t ht x))
  exact add_nonneg (mul_nonneg hP hWp) hg
theorem damageDissipationMeasure_nonneg {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {p : ElastoplasticMaterial} (hp : p.IsPhysical)
    {pO : ℝ} (hpO : 0 ≤ pO) {eta : EuclideanSpace ℝ (Fin d) → ℝ}
    (heta : ∀ x, eta x ∈ Set.Icc 0 1) {aT : W1p volume Ω 2}
    (haT : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ W1p.value aT x)
    {psi0 : ℝ → ℝ} (hpsi0 : ∀ r, 0 ≤ r → 0 ≤ psi0 r)
    {aDot : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (haDot : ∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ aDot t x) :
    0 ≤ damageDissipationMeasure Ω p pO eta aT psi0 aDot T := by
  rw [ElastoplasticMaterial.isPhysical_iff] at hp
  rcases hp with ⟨_, _, _, _, _, _, _, _, hgc, hell, hcw, _, _, hw10, hw11⟩
  rw [damageDissipationMeasure_def]
  refine integral_nonneg_of_ae (haT.mono fun x hx ↦ add_nonneg ?_ ?_)
  · have hP := concaveObjPenalty_nonneg hpO (heta x)
    have hdam := damageHardening_nonneg hw10 hw11 hx; positivity
  · exact intervalIntegral.integral_nonneg hT fun t ht ↦
      mul_nonneg (concaveObjPenalty_nonneg hpO (heta x)) (hpsi0 _ (haDot t ht x))
theorem blastObjective_nonneg {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {p : ElastoplasticMaterial} (hp : p.IsPhysical) {o : ImpactObjectiveWeights}
    (ho : o.IsAdmissible) (u : ℝ → SobolevH1Vec Ω) {eta : EuclideanSpace ℝ (Fin d) → ℝ}
    (heta : ∀ x, eta x ∈ Set.Icc 0 1) {aT : W1p volume Ω 2}
    (haT : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ W1p.value aT x)
    {qT : EuclideanSpace ℝ (Fin d) → ℝ} (hqT : ∀ x, 0 ≤ qT x)
    {qDot : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hqDot : ∀ t ∈ Set.Icc 0 o.finalTime, ∀ x, 0 ≤ qDot t x)
    {psi0 : ℝ → ℝ} (hpsi0 : ∀ r, 0 ≤ r → 0 ≤ psi0 r)
    {aDot : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (haDot : ∀ t ∈ Set.Icc 0 o.finalTime, ∀ x, 0 ≤ aDot t x) :
    0 ≤ blastObjective Ω p o u eta aT qT qDot psi0 aDot := by
  rw [ImpactObjectiveWeights.isAdmissible_iff] at ho
  rcases ho with ⟨hsy, hL, hT, _, hcp, hca, hpO⟩
  have hpO0 : 0 ≤ o.concavityPower := by linarith
  have hdisp : 0 ≤ (o.sigmaY0 * o.domainLength / o.finalTime ^ (1 / o.timeExp)) *
      bochnerSobolevNorm o.finalTime o.timeExp u := by
    have hpow : 0 ≤ o.finalTime ^ (1 / o.timeExp) := Real.rpow_nonneg hT.le _
    have hnorm := bochnerSobolevNorm_nonneg o.finalTime o.timeExp u; positivity
  have hdp := plasticDissipationMeasure_nonneg hp hpO0 heta aT hqT hT.le hqDot
  have hda := damageDissipationMeasure_nonneg hp hpO0 heta haT hpsi0 hT.le haDot
  rw [blastObjective_def]; positivity
/-- 3D isotropic Young's modulus $E = 9 K \mu / (3 K + \mu)$ from bulk and shear moduli. -/
noncomputable def isotropicYoung3D (p : ElastoplasticMaterial) : ℝ :=
  9 * p.bulkModulus * p.shearModulus / (3 * p.bulkModulus + p.shearModulus)
theorem isotropicYoung3D_def (p : ElastoplasticMaterial) : isotropicYoung3D p =
    9 * p.bulkModulus * p.shearModulus / (3 * p.bulkModulus + p.shearModulus) := by rfl
theorem isotropicYoung3D_ofIsotropic3D {rho E nu sy ep0 n epd0 m gc ell cw d1 w1 : ℝ}
    (h1 : 1 + nu ≠ 0) (h2 : 1 - 2 * nu ≠ 0) : isotropicYoung3D
    (ElastoplasticMaterial.ofIsotropic3D rho E nu sy ep0 n epd0 m gc ell cw d1 w1) = E := by
  rw [isotropicYoung3D_def, ElastoplasticMaterial.ofIsotropic3D_bulkModulus,
    ElastoplasticMaterial.ofIsotropic3D_shearModulus, isotropicBulk3D_def, isotropicShear_def]
  by_cases hE : E = 0
  · simp [hE]
  · field_simp [h1, h2, hE]; ring
/-- Reference blast duration $t_0 = 1.47\, L / c_L$ for `table1Material` ($L = 1$). -/
noncomputable def table1RefDuration : ℝ :=
  (147 / 100 : ℝ) * 1 / table1Material.longitudinalWaveSpeed 3
theorem table1RefDuration_def :
    table1RefDuration = (147 / 100 : ℝ) * 1 / table1Material.longitudinalWaveSpeed 3 := by rfl
/-- Total blast simulation time $T = 19 t_0$ for Table 1. -/
noncomputable def table1FinalTime : ℝ := 19 * table1RefDuration
theorem table1FinalTime_def : table1FinalTime = 19 * table1RefDuration := by rfl
/-- Reference impulse $I_0 = 6.3 \times 10^{-4}\, L^2 \sqrt{E \rho}$ for Table 1 ($L = 1$). -/
noncomputable def table1RefImpulse : ℝ :=
  (63 / 100000 : ℝ) * 1 ^ 2 * Real.sqrt (isotropicYoung3D table1Material * table1Material.rho)
theorem table1RefImpulse_def : table1RefImpulse = (63 / 100000 : ℝ) * 1 ^ 2 *
    Real.sqrt (isotropicYoung3D table1Material * table1Material.rho) := by rfl
theorem table1RefDuration_pos : 0 < table1RefDuration := by
  rw [table1RefDuration_def]
  exact div_pos (by norm_num) (table1Material.longitudinalWaveSpeed_pos table1Material_isPhysical
    (by norm_num))
theorem table1FinalTime_pos : 0 < table1FinalTime := by
  rw [table1FinalTime_def]; exact mul_pos (by norm_num) table1RefDuration_pos
theorem table1RefImpulse_pos : 0 < table1RefImpulse := by
  have hE : isotropicYoung3D table1Material = 1 / 2 := by
    rw [table1Material_def]; exact isotropicYoung3D_ofIsotropic3D (by norm_num) (by norm_num)
  rw [table1RefImpulse_def, hE, table1Material_rho]; positivity
/-- Truncated Gaussian spatial blast load centered at $L / 2$ with standard deviation $L / 20$
and total support width $L / 5$. -/
noncomputable def blastSpatialProfile (L x : ℝ) : ℝ :=
  if |x - L / 2| ≤ L / 10 then Real.exp (-((x - L / 2) ^ 2) / (2 * (L / 20) ^ 2)) else 0
theorem blastSpatialProfile_def (L x : ℝ) : blastSpatialProfile L x =
    if |x - L / 2| ≤ L / 10 then Real.exp (-((x - L / 2) ^ 2) / (2 * (L / 20) ^ 2)) else 0 :=
  by rfl
theorem blastSpatialProfile_nonneg (L x : ℝ) : 0 ≤ blastSpatialProfile L x := by
  rw [blastSpatialProfile_def]; split_ifs; exacts [(Real.exp_pos _).le, le_rfl]
theorem blastSpatialProfile_symm (L x : ℝ) :
    blastSpatialProfile L (L - x) = blastSpatialProfile L x := by
  rw [blastSpatialProfile_def, blastSpatialProfile_def]
  have hsub : L - x - L / 2 = -(x - L / 2) := by ring
  rw [hsub, abs_neg, neg_sq]
theorem blastSpatialProfile_center {L : ℝ} (hL : 0 ≤ L) : blastSpatialProfile L (L / 2) = 1 := by
  rw [blastSpatialProfile_def, sub_self, abs_zero,
    ite_eq_left_iff.mpr fun h ↦ absurd (by linarith) h]; simp
/-- Symmetric triangular blast pulse $\bar{f}(t)$ on $[0, \bar{t}]$ with peak amplitude
$f_{0d}$ at $t = \bar{t} / 2$ (Fig. 5). -/
noncomputable def triangularBlastPulse (f0d tBar t : ℝ) : ℝ :=
  if 0 < tBar then f0d * max 0 (1 - |2 * t / tBar - 1|) else 0
theorem triangularBlastPulse_def (f0d tBar t : ℝ) : triangularBlastPulse f0d tBar t =
    if 0 < tBar then f0d * max 0 (1 - |2 * t / tBar - 1|) else 0 := by rfl
theorem continuous_triangularBlastPulse (f0d tBar : ℝ) :
    Continuous (triangularBlastPulse f0d tBar) := by
  by_cases ht : 0 < tBar
  · rw [show triangularBlastPulse f0d tBar = fun t ↦ f0d * max 0 (1 - |2 * t / tBar - 1|) from
      funext fun t ↦ by simp [triangularBlastPulse_def, ht]]; fun_prop
  · rw [show triangularBlastPulse f0d tBar = fun _ ↦ 0 from
      funext fun t ↦ by simp [triangularBlastPulse_def, ht]]; exact continuous_const
theorem triangularBlastPulse_symm (f0d tBar t : ℝ) :
    triangularBlastPulse f0d tBar (tBar - t) = triangularBlastPulse f0d tBar t := by
  by_cases ht : 0 < tBar
  · simp only [triangularBlastPulse_def, ht, ↓reduceIte]
    have harg : 2 * (tBar - t) / tBar - 1 = -(2 * t / tBar - 1) := by field_simp [ht.ne']; ring
    rw [harg, abs_neg]
  · simp [triangularBlastPulse_def, ht]
theorem triangularBlastPulse_integral {f0d tBar T : ℝ} (ht : 0 < tBar) (hT : tBar ≤ T) :
    ∫ t in (0 : ℝ)..T, triangularBlastPulse f0d tBar t = f0d * tBar / 2 := by
  have hc := continuous_triangularBlastPulse f0d tBar
  have hhalf : ∫ t in (0 : ℝ)..(tBar / 2), triangularBlastPulse f0d tBar t = f0d * tBar / 4 := by
    have hcongr : ∫ t in (0 : ℝ)..(tBar / 2), triangularBlastPulse f0d tBar t =
        ∫ t in (0 : ℝ)..(tBar / 2), (2 * f0d / tBar) * t := by
      refine intervalIntegral.integral_congr fun t htmem ↦ ?_
      rw [Set.uIcc_of_le (by linarith)] at htmem
      have hnonpos : 2 * t / tBar - 1 ≤ 0 := by rw [sub_nonpos, div_le_one ht]; linarith [htmem.2]
      have hnonneg : 0 ≤ 2 * t / tBar := div_nonneg (by linarith [htmem.1]) ht.le
      simp only [triangularBlastPulse_def, ht, ↓reduceIte, abs_of_nonpos hnonpos]
      rw [show 1 - -(2 * t / tBar - 1) = 2 * t / tBar by ring, max_eq_right hnonneg]; ring
    have hftc : ∫ t in (0 : ℝ)..(tBar / 2), (2 * f0d / tBar) * t =
        (2 * f0d / tBar) * ((tBar / 2) ^ 2 / 2) - (2 * f0d / tBar) * ((0 : ℝ) ^ 2 / 2) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ (((hasDerivAt_pow 2 x).div_const 2).const_mul (2 * f0d / tBar)).congr_deriv
          (by ring))
        ((continuous_const.mul continuous_id).intervalIntegrable (μ := volume) 0 (tBar / 2))
    rw [hcongr, hftc]; field_simp [ht.ne']; ring
  have hsecond : ∫ t in (tBar / 2)..tBar, triangularBlastPulse f0d tBar t = f0d * tBar / 4 := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (triangularBlastPulse f0d tBar) (a := 0) (b := tBar / 2) tBar
    have hcongr : ∫ t in (tBar - tBar / 2)..(tBar - 0), triangularBlastPulse f0d tBar t =
        ∫ t in (tBar / 2)..tBar, triangularBlastPulse f0d tBar t := by
      rw [show tBar - tBar / 2 = tBar / 2 by ring, sub_zero]
    rw [← hcongr, ← hsub]; simpa [triangularBlastPulse_symm] using hhalf
  have htail : ∫ t in tBar..T, triangularBlastPulse f0d tBar t = 0 := by
    have hcongr : ∫ t in tBar..T, triangularBlastPulse f0d tBar t = ∫ _ in tBar..T, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun t htmem ↦ ?_
      rw [Set.uIcc_of_le hT] at htmem
      have hge1 : 1 ≤ 2 * t / tBar - 1 := by
        have h2 : 2 ≤ 2 * t / tBar := (le_div_iff₀ ht).mpr (by linarith [htmem.1]); linarith
      simp only [triangularBlastPulse_def, ht, ↓reduceIte,
        abs_of_nonneg (by linarith : 0 ≤ 2 * t / tBar - 1)]
      rw [max_eq_left (by linarith)]; ring
    rw [hcongr, intervalIntegral.integral_zero]
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 (tBar / 2))
    (hc.intervalIntegrable (μ := volume) (tBar / 2) tBar)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 tBar) (hc.intervalIntegrable (μ := volume) tBar T)
  linarith
/-- Linear Bézier slope continuation path from $(k_1, k_2) = (0.5, 2.0)$ to $(0.125, 8.0)$
with $\delta_p = k_1 \eta_{\min}$ and $\delta_a = 9 k_1 \eta_{\min}$ (Sec. 5.1). -/
noncomputable def solidVoidContinuation (s : ℝ) : SolidVoidInterpolation where
  k1 := (1 - s) * (1 / 2) + s * (1 / 8); k2 := (1 - s) * 2 + s * 8; etaMin := 1 / 100
  deltaP := ((1 - s) * (1 / 2) + s * (1 / 8)) * (1 / 100)
  deltaA := 9 * ((1 - s) * (1 / 2) + s * (1 / 8)) * (1 / 100)
  tauP := 2; tauA := 10; eta1 := 1 / 5; eta2 := 4 / 5
@[simp] theorem solidVoidContinuation_k1 (s : ℝ) :
    (solidVoidContinuation s).k1 = (1 - s) * (1 / 2) + s * (1 / 8) := by rfl
@[simp] theorem solidVoidContinuation_k2 (s : ℝ) :
    (solidVoidContinuation s).k2 = (1 - s) * 2 + s * 8 := by rfl
@[simp] theorem solidVoidContinuation_etaMin (s : ℝ) :
    (solidVoidContinuation s).etaMin = 1 / 100 := by rfl
@[simp] theorem solidVoidContinuation_deltaP (s : ℝ) :
    (solidVoidContinuation s).deltaP = ((1 - s) * (1 / 2) + s * (1 / 8)) * (1 / 100) := by rfl
@[simp] theorem solidVoidContinuation_deltaA (s : ℝ) : (solidVoidContinuation s).deltaA =
    9 * ((1 - s) * (1 / 2) + s * (1 / 8)) * (1 / 100) := by rfl
theorem solidVoidContinuation_endpoints :
    ((solidVoidContinuation 0).k1 = earlySolidVoidInterpolation.k1 ∧
        (solidVoidContinuation 0).k2 = earlySolidVoidInterpolation.k2 ∧
        (solidVoidContinuation 0).etaMin = earlySolidVoidInterpolation.etaMin ∧
        (solidVoidContinuation 0).deltaP = earlySolidVoidInterpolation.deltaP ∧
        (solidVoidContinuation 0).deltaA = earlySolidVoidInterpolation.deltaA) ∧
      ((solidVoidContinuation 1).k1 = lateSolidVoidInterpolation.k1 ∧
        (solidVoidContinuation 1).k2 = lateSolidVoidInterpolation.k2 ∧
        (solidVoidContinuation 1).etaMin = lateSolidVoidInterpolation.etaMin ∧
        (solidVoidContinuation 1).deltaP = lateSolidVoidInterpolation.deltaP ∧
        (solidVoidContinuation 1).deltaA = lateSolidVoidInterpolation.deltaA) := by
  simp; norm_num
theorem solidVoidContinuation_isAdmissible {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    (solidVoidContinuation s).IsAdmissible := by
  rw [SolidVoidInterpolation.isAdmissible_iff]; dsimp [solidVoidContinuation]
  refine ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2], by linarith [hs.1, hs.2],
    by norm_num, by norm_num, by norm_num, by norm_num, by linarith [hs.1, hs.2],
    by linarith [hs.1, hs.2], by linarith [hs.1, hs.2], by norm_num, by norm_num⟩
end BlastObjectiveAndContinuation

/-! ### 4. Two-Material Impact, Asymmetric Contact, Fig. 11, and Non-Vacuity (Sec. 5.2) -/
section TwoMaterialAndContact
/-- Asymmetric elastic contact layer stored energy $\frac{1}{2} K_c \mathrm{tr}^-(\varepsilon)^2$
supporting compression with zero resistance to shear or hydrostatic tension (Sec. 5.2). -/
noncomputable def asymmetricContactEnergy {d : ℕ} (K_c : ℝ)
    (ε : Matrix (Fin d) (Fin d) ℝ) : ℝ := (K_c / 2) * traceNeg ε ^ 2
theorem asymmetricContactEnergy_def {d : ℕ} (K_c : ℝ) (ε : Matrix (Fin d) (Fin d) ℝ) :
    asymmetricContactEnergy K_c ε = (K_c / 2) * traceNeg ε ^ 2 := by rfl
/-- Asymmetric contact Cauchy stress $K_c \mathrm{tr}^-(\varepsilon) I$. -/
noncomputable def asymmetricContactStress {d : ℕ} (K_c : ℝ)
    (ε : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (K_c * traceNeg ε) • (1 : Matrix (Fin d) (Fin d) ℝ)
theorem asymmetricContactStress_def {d : ℕ} (K_c : ℝ) (ε : Matrix (Fin d) (Fin d) ℝ) :
    asymmetricContactStress K_c ε = (K_c * traceNeg ε) • (1 : Matrix (Fin d) (Fin d) ℝ) := by rfl
@[simp, grind =] theorem asymmetricContactStress_apply {d : ℕ} (K_c : ℝ)
    (ε : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) : asymmetricContactStress K_c ε i j =
      (K_c * traceNeg ε) * (1 : Matrix (Fin d) (Fin d) ℝ) i j := by rfl
theorem asymmetricContactEnergy_eq_elasticEnergy {d : ℕ} {p : ElastoplasticMaterial}
    {K_c : ℝ} (hpK : p.bulkModulus = K_c) (hpμ : p.shearModulus = 0)
    (hpd1 : p.residualStiffness = 0) (ε : Matrix (Fin d) (Fin d) ℝ) :
    asymmetricContactEnergy K_c ε = elasticEnergy p ε 0 1 := by
  rw [asymmetricContactEnergy_def, elasticEnergy_def, sub_zero, hpK, hpμ, hpd1,
    degradation_one, zero_mul, add_zero]
theorem asymmetricContactStress_eq_cauchyStress {d : ℕ} {p : ElastoplasticMaterial}
    {K_c : ℝ} (hpK : p.bulkModulus = K_c) (hpμ : p.shearModulus = 0)
    (hpd1 : p.residualStiffness = 0) (ε : Matrix (Fin d) (Fin d) ℝ) :
    asymmetricContactStress K_c ε = cauchyStress p ε 0 1 := by
  rw [asymmetricContactStress_def, cauchyStress_def, sub_zero, hpK, hpμ, hpd1,
    degradation_one, zero_smul, add_zero]
theorem asymmetricContact_zero_of_trace_nonneg {d : ℕ} (K_c : ℝ)
    {ε : Matrix (Fin d) (Fin d) ℝ} (htr : 0 ≤ ε.trace) :
    asymmetricContactEnergy K_c ε = 0 ∧ asymmetricContactStress K_c ε = 0 := by
  rw [asymmetricContactEnergy_def, asymmetricContactStress_def, traceNeg_of_nonneg htr]; simp
theorem asymmetricContact_pureShear_zero {d : ℕ} (K_c : ℝ)
    {ε : Matrix (Fin d) (Fin d) ℝ} (htr : ε.trace = 0) :
    asymmetricContactEnergy K_c ε = 0 ∧ asymmetricContactStress K_c ε = 0 :=
  asymmetricContact_zero_of_trace_nonneg K_c htr.ge
theorem asymmetricContact_compression {d : ℕ} (hd : 0 < d) {K_c : ℝ} (hK : 0 < K_c)
    {ε : Matrix (Fin d) (Fin d) ℝ} (htr : ε.trace < 0) :
    0 < asymmetricContactEnergy K_c ε ∧ (asymmetricContactStress K_c ε).trace < 0 := by
  have htn : traceNeg ε = ε.trace := traceNeg_of_nonpos htr.le; refine ⟨?_, ?_⟩
  · rw [asymmetricContactEnergy_def, htn]; exact mul_pos (div_pos hK two_pos) (sq_pos_of_neg htr)
  · rw [asymmetricContactStress_def, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one,
      Fintype.card_fin, htn]
    have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd; nlinarith [mul_neg_of_pos_of_neg hK htr]
theorem hasFDerivAt_asymmetricContactEnergy {d : ℕ} (K_c : ℝ)
    (ε : Matrix (Fin d) (Fin d) ℝ) : HasFDerivAt (asymmetricContactEnergy K_c)
      (matrixInnerCLM (asymmetricContactStress K_c ε)) ε := by
  let p : ElastoplasticMaterial :=
    { table1Material with bulkModulus := K_c, shearModulus := 0, residualStiffness := 0 }
  have hfun : asymmetricContactEnergy K_c = fun ε' : Matrix (Fin d) (Fin d) ℝ ↦
      elasticEnergy p ε' 0 1 :=
    funext fun ε' ↦ asymmetricContactEnergy_eq_elasticEnergy (p := p) rfl rfl rfl ε'
  have hstr : asymmetricContactStress K_c ε = cauchyStress p ε 0 1 :=
    asymmetricContactStress_eq_cauchyStress (p := p) rfl rfl rfl ε
  rw [hfun, hstr]; exact hasFDerivAt_elasticEnergy_strain p ε 0 1
/-- Initial 2D cross-sectional kinetic energy $\frac{1}{2} \rho_0 (L_0 H_0) v_0^2$ of the
elastic flyer in Sec. 5.2. -/
noncomputable def flyerKineticEnergy (m : TwoMaterialComposite) (v0 : ℝ) : ℝ :=
  (1 / 2 : ℝ) * m.flyerDensity * (m.flyerLength * m.flyerHeight) * v0 ^ 2
theorem flyerKineticEnergy_def (m : TwoMaterialComposite) (v0 : ℝ) : flyerKineticEnergy m v0 =
    (1 / 2 : ℝ) * m.flyerDensity * (m.flyerLength * m.flyerHeight) * v0 ^ 2 := by rfl
theorem flyerKineticEnergy_pos {m : TwoMaterialComposite} (hm : m.IsAdmissible)
    {v0 : ℝ} (hv0 : v0 ≠ 0) : 0 < flyerKineticEnergy m v0 := by
  rw [TwoMaterialComposite.isAdmissible_iff] at hm
  rcases hm with ⟨_, _, _, _, _, hL0, hH0, hrho0, _⟩
  rw [flyerKineticEnergy_def]; have hvsq : 0 < v0 ^ 2 := sq_pos_of_ne_zero hv0; positivity
/-- Fig. 11 two-material composite amplifying strong-phase yield strength by $c_S \ge 1$ and
tough-phase fracture toughness by $c_T \ge 1$ (e.g. $c_S = c_T = 1.5$). -/
noncomputable def amplifiedStrongToughComposite (cS cT : ℝ) : TwoMaterialComposite :=
  { table2Composite with
    tough := { table2ToughMaterial with toughness := cT * table2ToughMaterial.toughness }
    strong := { table2StrongMaterial with yieldStress := cS * table2StrongMaterial.yieldStress } }
theorem amplifiedStrongToughComposite_isAdmissible {cS cT : ℝ}
    (hcS : 1 ≤ cS) (hcT : 1 ≤ cT) : (amplifiedStrongToughComposite cS cT).IsAdmissible := by
  have hcomp := table2Composite_isAdmissible
  rw [TwoMaterialComposite.isAdmissible_iff] at hcomp ⊢
  rcases hcomp with ⟨ht, hs, hp, hL, hH, hL0, hH0, hrho0, hE0, hnu1, hnu2, hK, hmu, hsy, hgc⟩
  rw [table2Composite_tough] at ht hK hmu
  rw [table2Composite_strong] at hs hK hmu
  rw [ElastoplasticMaterial.isPhysical_iff] at ht hs
  rcases ht with ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15⟩
  rcases hs with ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15⟩
  refine ⟨?_, ?_, hp, hL, hH, hL0, hH0, hrho0, hE0, hnu1, hnu2, hK, hmu, ?_, ?_⟩
  · rw [ElastoplasticMaterial.isPhysical_iff]
    exact ⟨t1, t2, t3, t4, t5, t6, t7, t8, mul_pos (by linarith) t9, t10, t11, t12, t13, t14, t15⟩
  · rw [ElastoplasticMaterial.isPhysical_iff]
    exact ⟨s1, s2, s3, mul_pos (by linarith) s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15⟩
  · dsimp [amplifiedStrongToughComposite]
    rw [table2ToughMaterial_yieldStress, table2StrongMaterial_yieldStress]; nlinarith
  · dsimp [amplifiedStrongToughComposite]
    rw [table2StrongMaterial_toughness, table2ToughMaterial_toughness]; nlinarith
/-- Strict convexity on $[0, 1]$ of all three Eq. (66) power-law fields $E(\eta)$,
$\sigma_{y0}(\eta)$, and $G_c(\eta)$ for `amplifiedStrongToughComposite cS cT`. -/
theorem amplifiedComposite_strictConvexOn {cS cT : ℝ} (hcS : 1 ≤ cS) (hcT : 1 ≤ cT) :
    StrictConvexOn ℝ (Set.Icc 0 1)
        (powerInterpUp (isotropicYoung3D (amplifiedStrongToughComposite cS cT).tough)
          (isotropicYoung3D (amplifiedStrongToughComposite cS cT).strong)
          (amplifiedStrongToughComposite cS cT).powerExp) ∧
      StrictConvexOn ℝ (Set.Icc 0 1)
        (powerInterpUp (amplifiedStrongToughComposite cS cT).tough.yieldStress
          (amplifiedStrongToughComposite cS cT).strong.yieldStress
          (amplifiedStrongToughComposite cS cT).powerExp) ∧
      StrictConvexOn ℝ (Set.Icc 0 1)
        (powerInterpDown (amplifiedStrongToughComposite cS cT).strong.toughness
          (amplifiedStrongToughComposite cS cT).tough.toughness
          (amplifiedStrongToughComposite cS cT).powerExp) := by
  have hadm := amplifiedStrongToughComposite_isAdmissible hcS hcT
  have h12 := twoMaterial_interp_strictConvexOn hadm
    (by dsimp [amplifiedStrongToughComposite]; simp)
  have hE1 : isotropicYoung3D (amplifiedStrongToughComposite cS cT).tough = 1 / 2 := by
    dsimp [amplifiedStrongToughComposite]; rw [isotropicYoung3D_def, table2ToughMaterial_def]
    exact isotropicYoung3D_ofIsotropic3D (by norm_num) (by norm_num)
  have hE2 : isotropicYoung3D (amplifiedStrongToughComposite cS cT).strong = 1 := by
    dsimp [amplifiedStrongToughComposite]; rw [isotropicYoung3D_def, table2StrongMaterial_def]
    exact isotropicYoung3D_ofIsotropic3D (by norm_num) (by norm_num)
  refine ⟨?_, h12.2.2.1, h12.2.2.2⟩
  rw [hE1, hE2]
  exact strictConvexOn_powerInterpUp_Icc (by norm_num)
    (by dsimp [amplifiedStrongToughComposite]; simp)
/-- Concrete joint non-vacuity witness across `unitBall3D`, `table1Material`,
`blastObjectiveWeights`, `table2Composite`, `amplifiedStrongToughComposite`,
`blastSpatialProfile`, `triangularBlastPulse`, `asymmetricContactEnergy`, and `filteredDesign`. -/
theorem benchmarks_joint_nonvacuity :
    0 < volume (unitBall3D : Set (EuclideanSpace ℝ (Fin 3))) ∧
      volume (unitBall3D : Set (EuclideanSpace ℝ (Fin 3))) < ⊤ ∧
      table1Material.IsPhysical ∧ blastObjectiveWeights.IsAdmissible ∧
      table2Composite.IsAdmissible ∧
      (amplifiedStrongToughComposite (3 / 2) (3 / 2)).IsAdmissible ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, (solidVoidContinuation s).IsAdmissible) ∧
      0 < table1RefDuration ∧ 0 < table1FinalTime ∧ 0 < table1RefImpulse ∧
      blastSpatialProfile 1 (1 / 2) = 1 ∧
      (∫ t in (0 : ℝ)..table1FinalTime,
        triangularBlastPulse 1 table1RefDuration t) = table1RefDuration / 2 ∧
      0 < asymmetricContactEnergy 10 ((-1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∧
      asymmetricContactEnergy 10 (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 ∧
      0 < flyerKineticEnergy table2Composite
        ((11 / 100 : ℝ) * table2Composite.strong.longitudinalWaveSpeed 3) ∧
      (∀ i : Fin 2, filteredDesign (21 / 1000 : ℝ)
          ![(0 : EuclideanSpace ℝ (Fin 3)), WithLp.toLp 2 ![1 / 100, 0, 0]]
          ![(1 / 4 : ℝ), 3 / 4] i ∈ Set.Icc 0 1) ∧
      ∃ (u0 : SobolevH1Vec unitBall3D) (a : W1p volume unitBall3D 2),
        0 < bochnerSobolevNorm blastObjectiveWeights.finalTime blastObjectiveWeights.timeExp
          (fun _ ↦ u0) ∧
        0 < blastObjective unitBall3D table1Material blastObjectiveWeights (fun _ ↦ u0)
          (fun _ ↦ 1 / 2) a 0 0 (fun _ ↦ 0) 0 := by
  rcases table1_unitBall3D_forward_variational_nonvacuity with
    ⟨hpos, hfin, hphys, _, u0, a, hstrain_pos, _, _, ha_bounds, _⟩
  have hgrad_pos : 0 < ‖sobolevGradL u0‖ :=
    hstrain_pos.trans_le (norm_sobolevSymmStrainL_le_norm_sobolevGradL u0)
  have hu0_pos : 0 < ‖u0‖ := by
    have hsq : ‖sobolevGradL u0‖ ^ 2 ≤ ‖u0‖ ^ 2 := by
      rw [norm_sobolevH1Vec_sq_eq]; linarith [sq_nonneg ‖sobolevH1VecValueL u0‖]
    exact hgrad_pos.trans_le (le_of_sq_le_sq hsq (norm_nonneg u0))
  have hnorm_pos : 0 < bochnerSobolevNorm blastObjectiveWeights.finalTime
      blastObjectiveWeights.timeExp (fun _ ↦ u0) := by
    rw [bochnerSobolevNorm_const (by simp) (by simp) u0, blastObjectiveWeights_finalTime,
      blastObjectiveWeights_timeExp, Real.one_rpow, mul_one]; exact hu0_pos
  have hobj_pos : 0 < blastObjective unitBall3D table1Material blastObjectiveWeights
      (fun _ ↦ u0) (fun _ ↦ 1 / 2) a 0 0 (fun _ ↦ 0) 0 := by
    have hdp := plasticDissipationMeasure_nonneg hphys
      (pO := blastObjectiveWeights.concavityPower) (by simp)
      (eta := fun _ ↦ 1 / 2) (fun _ ↦ by constructor <;> norm_num) a
      (qT := 0) (fun _ ↦ le_rfl) (T := blastObjectiveWeights.finalTime) (by simp)
      (qDot := 0) (fun _ _ _ ↦ le_rfl)
    have hda := damageDissipationMeasure_nonneg hphys
      (pO := blastObjectiveWeights.concavityPower) (by simp)
      (eta := fun _ ↦ 1 / 2) (fun _ ↦ by constructor <;> norm_num)
      (ha_bounds.mono fun _ h ↦ h.1.le) (psi0 := fun _ ↦ 0) (fun _ _ ↦ le_rfl)
      (T := blastObjectiveWeights.finalTime) (by simp) (aDot := 0) (fun _ _ _ ↦ le_rfl)
    rw [blastObjective_def, blastObjectiveWeights_sigmaY0, blastObjectiveWeights_domainLength,
      blastObjectiveWeights_plasticWeight, blastObjectiveWeights_damageWeight]
    have hfirst : 0 < ((1 / 200 : ℝ) * 1 / blastObjectiveWeights.finalTime ^
        (1 / blastObjectiveWeights.timeExp)) * bochnerSobolevNorm
        blastObjectiveWeights.finalTime blastObjectiveWeights.timeExp (fun _ ↦ u0) := by
      have hpow : 0 < blastObjectiveWeights.finalTime ^ (1 / blastObjectiveWeights.timeExp) :=
        Real.rpow_pos_of_pos (by simp) _
      positivity
    linarith
  have hcL : 0 < table2Composite.strong.longitudinalWaveSpeed 3 := by
    rw [table2Composite_strong]
    exact table2StrongMaterial.longitudinalWaveSpeed_pos table2StrongMaterial_isPhysical
      (by norm_num)
  refine ⟨hpos, hfin, hphys, blastObjectiveWeights_isAdmissible, table2Composite_isAdmissible,
    amplifiedStrongToughComposite_isAdmissible (by norm_num) (by norm_num),
    fun _ hs ↦ solidVoidContinuation_isAdmissible hs, table1RefDuration_pos, table1FinalTime_pos,
    table1RefImpulse_pos, blastSpatialProfile_center zero_le_one,
    (triangularBlastPulse_integral (f0d := 1) (T := table1FinalTime) table1RefDuration_pos
      (by rw [table1FinalTime_def]; linarith [table1RefDuration_pos])).trans (by ring),
    (asymmetricContact_compression (by norm_num) (by norm_num)
      (show ((-1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).trace < 0 by simp)).1,
    (asymmetricContact_zero_of_trace_nonneg 10 (by simp)).1,
    flyerKineticEnergy_pos table2Composite_isAdmissible (by positivity),
    fun i ↦ filteredDesign_mem_Icc (by norm_num) _ (fun j ↦ by
      fin_cases j <;> constructor <;> norm_num) i, u0, a, hnorm_pos, hobj_pos⟩
end TwoMaterialAndContact
end Papers.arxiv_2207_09678
