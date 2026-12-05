module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Antônio do Couto Fernandes,
   "Möbius inversion of surfaces in the Minkowski 3-space", arXiv:2211.10323,
   https://arxiv.org/abs/2211.10323. Original paper copyright (c) 2022 the author,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2211_10323.Ovaloids
public import TauCeti.Analysis.Calculus.SecondDerivative

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Inward Unit Normal Field on Ovaloids

This module formalizes the inward unit normal `N_E : S → S²` of an ovaloid used in Section 4
(prior to and in Lemma `\ref{prop:R}`) of Marco Antônio do Couto Fernandes, "Möbius inversion of
surfaces in the Minkowski 3-space" (`arXiv:2211.10323`):

1. **Positive-definite Hessian test (`exists_quad_lower_bound_of_posDef_hessian`)**: quantitative
   local quadratic lower bound around a nondegenerate local minimum.
2. **Inward unit normal (`IsInwardUnitNormal`, `inwardNormal`)**: local parametrization
   invariance (`isInwardUnitNormal_iff_of_submanifold`), uniqueness and existence on every
   ovaloid, local slice-chart formula `s • unitNormal φ u` (`exists_sliceChart_inwardNormal`),
   `C¹` regularity of `unitNormal φ` (`contDiffAt_unitNormal`), and continuity
   `continuous_inwardNormal`.

## Main declarations

- `Papers.arxiv_2211_10323.exists_quad_lower_bound_of_posDef_hessian`
- `Papers.arxiv_2211_10323.IsInwardUnitNormal`,
  `Papers.arxiv_2211_10323.isInwardUnitNormal_iff_of_submanifold`,
  `Papers.arxiv_2211_10323.isInwardUnitNormal_unique`,
  `Papers.arxiv_2211_10323.existsUnique_isInwardUnitNormal_of_isOvaloid`
- `Papers.arxiv_2211_10323.inwardNormal`, `Papers.arxiv_2211_10323.inwardNormal_spec`,
  `Papers.arxiv_2211_10323.inwardNormal_eq_of_isInwardUnitNormal`,
  `Papers.arxiv_2211_10323.contDiffAt_unitNormal`,
  `Papers.arxiv_2211_10323.exists_sliceChart_inwardNormal`,
  `Papers.arxiv_2211_10323.continuous_inwardNormal`

## Source correspondence

- `arXiv:2211.10323`, Section 4 (inward Gauss map `N_E : S → S²` before `\label{prop:R}`):
  `IsInwardUnitNormal`, `inwardNormal`, `continuous_inwardNormal`.
-/

public section

open ParametricSurface
open scoped BigOperators ContDiff InnerProductSpace Manifold Matrix Topology

namespace Papers.arxiv_2211_10323

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Positive Definite Second Derivative Tests and Inward Unit Normal -/

section InwardNormal

private lemma isHermitian_of_isSymm' {n : Type*} {M : Matrix n n ℝ} (hM : M.IsSymm) :
    M.IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, hM.apply j i]

private lemma posDef_of_det_pos_of_zero_zero_pos {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsSymm) (hdet : 0 < M.det) (h00 : 0 < M 0 0) : M.PosDef := by
  have h10 : M 1 0 = M 0 1 := hM.apply 0 1
  rw [Matrix.det_fin_two, h10] at hdet
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_of_isSymm' hM) fun x hx ↦ ?_
  have hquad : M 0 0 * (x ⬝ᵥ (M *ᵥ x)) =
      (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 + (M 0 0 * M 1 1 - M 0 1 * M 0 1) * x 1 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h10]
    ring
  have hmul : 0 < M 0 0 * (x ⬝ᵥ (M *ᵥ x)) := by
    rw [hquad]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> simp [h0, hx1])
      have hsq : 0 < (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 :=
        sq_pos_of_ne_zero (by simp [hx1, h00.ne', hx0])
      linarith [mul_nonneg hdet.le (sq_nonneg (x 1))]
    · have hsq2 : 0 < (M 0 0 * M 1 1 - M 0 1 * M 0 1) * x 1 ^ 2 :=
        mul_pos hdet (sq_pos_of_ne_zero hx1)
      linarith [sq_nonneg (M 0 0 * x 0 + M 0 1 * x 1)]
  simpa using pos_of_mul_pos_right hmul h00.le

private lemma posDef_hessian_lower_bound {h : ℝ² → ℝ}
    (hpd : (TauCeti.hessianQuadraticForm h 0).PosDef) :
    ∃ m > 0, ∀ v : ℝ², m * ‖v‖ ^ 2 ≤ TauCeti.hessianQuadraticForm h 0 v := by
  let Q := TauCeti.hessianQuadraticForm h 0
  let c₀₁ := QuadraticMap.polar (⇑Q) (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
  have hQ_cont : Continuous Q := by
    have hform : ∀ v : ℝ²,
        Q v = Q (EuclideanSpace.single 0 1) * v 0 ^ 2 + c₀₁ * v 0 * v 1 +
          Q (EuclideanSpace.single 1 1) * v 1 ^ 2 := fun v ↦ by
      have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
        have hr := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v
        rw [Fin.sum_univ_two] at hr
        simpa [EuclideanSpace.basisFun_apply] using hr.symm
      conv_lhs => rw [hv]
      rw [QuadraticMap.map_add (⇑Q), Q.map_smul, Q.map_smul,
        QuadraticMap.polar_smul_left Q, QuadraticMap.polar_smul_right Q]
      simp only [smul_eq_mul, c₀₁]
      ring
    have heq : (⇑Q : ℝ² → ℝ) = fun v ↦
        Q (EuclideanSpace.single 0 1) * v 0 ^ 2 + c₀₁ * v 0 * v 1 +
          Q (EuclideanSpace.single 1 1) * v 1 ^ 2 := funext hform
    change Continuous (⇑Q)
    rw [heq]
    have hc0 : Continuous fun v : ℝ² ↦ v 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
    have hc1 : Continuous fun v : ℝ² ↦ v 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
    exact (((continuous_const.mul (hc0.pow 2)).add
      ((continuous_const.mul hc0).mul hc1)).add (continuous_const.mul (hc1.pow 2)))
  have hne : (Metric.sphere (0 : ℝ²) 1).Nonempty := by
    refine ⟨!₂[1, 0], ?_⟩
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖(!₂[1, 0] : ℝ²)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; norm_num
    nlinarith [norm_nonneg (!₂[1, 0] : ℝ²)]
  obtain ⟨w₀, hw₀_mem, hw₀_min⟩ :=
    (isCompact_sphere (0 : ℝ²) 1).exists_isMinOn hne hQ_cont.continuousOn
  have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ by
    rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hw₀_mem
    norm_num at hw₀_mem
  have hm_pos : 0 < Q w₀ :=
    lt_of_le_of_ne (hpd.nonneg w₀) (Ne.symm fun h0 ↦ hw₀_ne (hpd.anisotropic w₀ h0))
  refine ⟨Q w₀, hm_pos, fun v ↦ ?_⟩
  by_cases hv : v = 0
  · simp [hv, Q]
  · have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    let u : ℝ² := (‖v‖⁻¹) • v
    have hu_mem : u ∈ Metric.sphere (0 : ℝ²) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr
        (norm_nonneg v)), inv_mul_cancel₀ hnv]
    have hv_eq : v = ‖v‖ • u := by
      rw [smul_smul, mul_inv_cancel₀ hnv, one_smul]
    calc Q w₀ * ‖v‖ ^ 2 ≤ Q u * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hw₀_min hu_mem) (sq_nonneg ‖v‖)
      _ = (‖v‖ * ‖v‖) • Q u := by rw [sq]; ring
      _ = Q (‖v‖ • u) := (Q.map_smul ‖v‖ u).symm
      _ = Q v := by rw [← hv_eq]

/-- If a `C²` function `h : ℝ² → ℝ` has `h 0 = 0`, `fderiv ℝ h 0 = 0`, and positive definite
Hessian at `0`, then `h u ≥ c * ‖u‖²` on a neighborhood of `0`, so `0` is a strict local
minimum. -/
theorem exists_quad_lower_bound_of_posDef_hessian {h : ℝ² → ℝ} (hh : ContDiffAt ℝ 2 h 0)
    (hh0 : h 0 = 0) (hh_crit : fderiv ℝ h 0 = 0)
    (hh_pd : (TauCeti.hessianQuadraticForm h 0).PosDef) :
    ∃ η > 0, ∃ c > 0, ∀ u ∈ Metric.ball (0 : ℝ²) η, c * ‖u‖ ^ 2 ≤ h u := by
  obtain ⟨m, hm_pos, hm_le⟩ := posDef_hessian_lower_bound hh_pd
  have hh_nhds : ∀ᶠ z in 𝓝 (0 : ℝ²), ContDiffAt ℝ 2 h z := hh.eventually (by norm_num)
  have hdd_cont : ContinuousAt (fderiv ℝ (fderiv ℝ h)) 0 :=
    ((hh.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  have hball_cont : ∀ᶠ z in 𝓝 (0 : ℝ²),
      ‖fderiv ℝ (fderiv ℝ h) z - fderiv ℝ (fderiv ℝ h) 0‖ < m / 2 := by
    have hsub : ContinuousAt (fun z ↦ ‖fderiv ℝ (fderiv ℝ h) z - fderiv ℝ (fderiv ℝ h) 0‖) 0 :=
      (hdd_cont.sub continuousAt_const).norm
    exact hsub.eventually
      (isOpen_Iio.mem_nhds (by simpa [sub_self, norm_zero] using half_pos hm_pos))
  obtain ⟨η, hη_pos, hη⟩ := Metric.eventually_nhds_iff.mp (hh_nhds.and hball_cont)
  refine ⟨η, hη_pos, m / 4, by positivity, fun u hu ↦ ?_⟩
  by_cases hu0 : u = 0
  · simp [hu0, hh0]
  have hu_lt : ‖u‖ < η := by simpa [dist_zero_right] using hu
  let g : ℝ → ℝ := fun t ↦ h (t • u)
  let g' : ℝ → ℝ := fun t ↦ fderiv ℝ h (t • u) u
  have hg_cd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 h (t • u) := fun t ht ↦ by
    refine (hη ?_).1
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg u) ht.2).trans_lt hu_lt
  have hg_d1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ s • u) u t := by
      simpa using (hasDerivAt_id t).smul_const u
    have hc := ((hg_cd t ht).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hline
    exact hc
  have hg_d2 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt g' (fderiv ℝ (fderiv ℝ h) (t • u) u u) t := fun t ht ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ s • u) u t := by
      simpa using (hasDerivAt_id t).smul_const u
    have hfd : HasFDerivAt (fun z ↦ fderiv ℝ h z u) ((fderiv ℝ (fderiv ℝ h) (t • u)).flip u)
        (t • u) := (hg_cd t ht).hasFDerivAt_fderiv_apply (by norm_num) u
    exact hfd.comp_hasDerivAt t hline
  have hg0 : g 0 = 0 := by simp [g, hh0]
  have hg'0 : g' 0 = 0 := by simp [g', hh_crit]
  let k : ℝ → ℝ := fun t ↦ g t - g 1 * t ^ 2
  let k' : ℝ → ℝ := fun t ↦ g' t - g 1 * (2 * t)
  have hk_cont : ContinuousOn k (Set.Icc 0 1) := fun t ht ↦
    ((hg_d1 t ht).continuousAt.sub
      (continuousAt_const.mul (continuousAt_id.pow 2))).continuousWithinAt
  have hk_eq : k 0 = k 1 := by simp [k, hg0]
  have hk_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt k (k' t) t := fun t ht ↦
    (hg_d1 t ⟨ht.1.le, ht.2.le⟩).sub (((hasDerivAt_pow 2 t).const_mul (g 1)).congr_deriv (by
      simp))
  obtain ⟨ξ, hξ, hk'ξ⟩ := exists_hasDerivAt_eq_zero zero_lt_one hk_cont hk_eq hk_deriv
  have hg'ξ : g' ξ = 2 * g 1 * ξ := by
    dsimp only [k'] at hk'ξ
    linarith
  have hg'_cont : ContinuousOn g' (Set.Icc 0 ξ) := fun t ht ↦
    (hg_d2 t ⟨ht.1, ht.2.trans hξ.2.le⟩).continuousAt.continuousWithinAt
  have hg'_d : ∀ t ∈ Set.Ioo 0 ξ, HasDerivAt g' (fderiv ℝ (fderiv ℝ h) (t • u) u u) t :=
    fun t ht ↦ hg_d2 t ⟨ht.1.le, ht.2.le.trans hξ.2.le⟩
  obtain ⟨θ, hθ, hslope⟩ := exists_hasDerivAt_eq_slope g' _ hξ.1 hg'_cont hg'_d
  have hθ1 : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ.1.le, hθ.2.le.trans hξ.2.le⟩
  have h2g1 : fderiv ℝ (fderiv ℝ h) (θ • u) u u = 2 * g 1 := by
    rw [hslope, hg'ξ, hg'0, sub_zero, sub_zero, mul_div_cancel_right₀ _ hξ.1.ne']
  have hθ_ball : dist (θ • u) 0 < η := by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hθ1.1]
    exact (mul_le_of_le_one_left (norm_nonneg u) hθ1.2).trans_lt hu_lt
  have hnorm_lt : ‖fderiv ℝ (fderiv ℝ h) (θ • u) - fderiv ℝ (fderiv ℝ h) 0‖ < m / 2 :=
    (hη hθ_ball).2
  have hdiff_le :
      |fderiv ℝ (fderiv ℝ h) (θ • u) u u - fderiv ℝ (fderiv ℝ h) 0 u u| ≤
        ‖fderiv ℝ (fderiv ℝ h) (θ • u) - fderiv ℝ (fderiv ℝ h) 0‖ * ‖u‖ ^ 2 := by
    let D := fderiv ℝ (fderiv ℝ h) (θ • u) - fderiv ℝ (fderiv ℝ h) 0
    have heq : fderiv ℝ (fderiv ℝ h) (θ • u) u u - fderiv ℝ (fderiv ℝ h) 0 u u = D u u := by
      simp [D]
    rw [heq, ← Real.norm_eq_abs]
    calc ‖D u u‖ ≤ ‖D u‖ * ‖u‖ := ContinuousLinearMap.le_opNorm (D u) u
      _ ≤ (‖D‖ * ‖u‖) * ‖u‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm D u) (norm_nonneg u)
      _ = ‖D‖ * ‖u‖ ^ 2 := by ring
  have hdiff_strict :
      |fderiv ℝ (fderiv ℝ h) (θ • u) u u - fderiv ℝ (fderiv ℝ h) 0 u u| ≤ (m / 2) * ‖u‖ ^ 2 :=
    hdiff_le.trans (mul_le_mul_of_nonneg_right hnorm_lt.le (sq_nonneg ‖u‖))
  have hQ0 : m * ‖u‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ h) 0 u u := by
    rw [← TauCeti.hessianQuadraticForm_apply]
    exact hm_le u
  have hlb := (abs_le.mp hdiff_strict).1
  have hg1 : g 1 = h u := by simp [g]
  rw [← hg1]
  linarith

/-- A unit vector `ν ∈ ℝ³` is an **inward unit normal** of `S` at `p ∈ S` if `ν` is orthogonal to
the tangent plane and in some regular `C²` local parametrization `φ` (`φ 0 = p`) the height
function `u ↦ ⟪φ u - p, ν⟫_ℝ` has positive definite Hessian at `0`. -/
@[expose] def IsInwardUnitNormal (S : Set ℝ³) (p ν : ℝ³) : Prop :=
  p ∈ S ∧ ‖ν‖ = 1 ∧ ∃ φ : ℝ² → ℝ³,
    ContDiffAt ℝ 2 φ 0 ∧ φ 0 = p ∧ normalCross φ 0 ≠ 0 ∧ (∀ᶠ u in 𝓝 0, φ u ∈ S) ∧
    ν ∈ (fderiv ℝ φ 0).rangeᗮ ∧
    (TauCeti.hessianQuadraticForm (fun u ↦ ⟪φ u - p, ν⟫_ℝ) 0).PosDef

/-- Definitional unfolding of `IsInwardUnitNormal`. -/
theorem isInwardUnitNormal_def (S : Set ℝ³) (p ν : ℝ³) :
    IsInwardUnitNormal S p ν =
      (p ∈ S ∧ ‖ν‖ = 1 ∧ ∃ φ : ℝ² → ℝ³,
        ContDiffAt ℝ 2 φ 0 ∧ φ 0 = p ∧ normalCross φ 0 ≠ 0 ∧ (∀ᶠ u in 𝓝 0, φ u ∈ S) ∧
        ν ∈ (fderiv ℝ φ 0).rangeᗮ ∧
        (TauCeti.hessianQuadraticForm (fun u ↦ ⟪φ u - p, ν⟫_ℝ) 0).PosDef) := rfl

private lemma fderiv_heightFun_zero {φ : ℝ² → ℝ³} {p ν : ℝ³}
    (hφ : DifferentiableAt ℝ φ 0) (hν : ν ∈ (fderiv ℝ φ 0).rangeᗮ) :
    fderiv ℝ (fun u ↦ ⟪φ u - p, ν⟫_ℝ) 0 = 0 := by
  let ℓ : ℝ³ →L[ℝ] ℝ := innerSL ℝ ν
  have hfun : (fun u ↦ ⟪φ u - p, ν⟫_ℝ) = fun u ↦ ℓ (φ u) - ⟪p, ν⟫_ℝ := by
    ext u; simp [ℓ, inner_sub_left, real_inner_comm]
  rw [hfun]
  have hd : HasFDerivAt (fun u ↦ ℓ (φ u) - ⟪p, ν⟫_ℝ) (ℓ.comp (fderiv ℝ φ 0)) 0 :=
    (ℓ.hasFDerivAt.comp 0 hφ.hasFDerivAt).sub_const ⟪p, ν⟫_ℝ
  rw [hd.fderiv]
  ext v
  simp only [ContinuousLinearMap.comp_apply, zero_apply, ℓ, innerSL_apply_apply]
  rw [Submodule.mem_orthogonal] at hν
  rw [real_inner_comm]
  exact hν (fderiv ℝ φ 0 v) ⟨v, rfl⟩

private lemma posDef_height_iff_smul_secondFundForm {φ : ℝ² → ℝ³} {ν : ℝ³}
    (hφ : ContDiffAt ℝ 2 φ 0) (hnc : normalCross φ 0 ≠ 0) (hν : ν ∈ (fderiv ℝ φ 0).rangeᗮ) :
    (TauCeti.hessianQuadraticForm (fun u ↦ ⟪φ u - φ 0, ν⟫_ℝ) 0).PosDef ↔
      (⟪unitNormal φ 0, ν⟫_ℝ • secondFundFormMat φ 0).PosDef := by
  set s := ⟪unitNormal φ 0, ν⟫_ℝ
  have hsym : (s • secondFundFormMat φ 0).IsSymm := (secondFundFormMat_isSymm hφ).smul s
  constructor
  · intro hpd
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_of_isSymm' hsym) fun x hx ↦ ?_
    let v : ℝ² := WithLp.toLp 2 x
    have hv : v ≠ 0 := fun h0 ↦ hx (congrArg WithLp.ofLp h0)
    have hpos : 0 < TauCeti.hessianQuadraticForm (fun u ↦ ⟪φ u - φ 0, ν⟫_ℝ) 0 v :=
      lt_of_le_of_ne (hpd.nonneg v) (Ne.symm fun h0 ↦ hv (hpd.anisotropic v h0))
    rw [hessianQuadraticForm_height_eq hφ hnc hν v] at hpos
    simpa [v, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using hpos
  · intro hMpd
    rw [QuadraticMap.posDef_iff_nonneg]
    refine ⟨fun v ↦ ?_, fun v hv ↦ ?_⟩
    · rw [hessianQuadraticForm_height_eq hφ hnc hν v]
      by_cases hv0 : v = 0
      · simp [hv0]
      · have hx : WithLp.ofLp v ≠ 0 := fun h0 ↦ hv0 (by ext i; exact congrFun h0 i)
        simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using
          (hMpd.dotProduct_mulVec_pos hx).le
    · by_contra hv0
      have hx : WithLp.ofLp v ≠ 0 := fun h0 ↦ hv0 (by ext i; exact congrFun h0 i)
      have hpos : 0 < s * (WithLp.ofLp v ⬝ᵥ (secondFundFormMat φ 0 *ᵥ WithLp.ofLp v)) := by
        simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using
          hMpd.dotProduct_mulVec_pos hx
      rw [hessianQuadraticForm_height_eq hφ hnc hν v] at hv
      linarith

/-- On any `C^r` (`2 ≤ r`) `2`-dimensional embedded submanifold `S ⊆ ℝ³`, `IsInwardUnitNormal S p ν`
is independent of the regular `C²` chart `φ` at `p`. -/
theorem isInwardUnitNormal_iff_of_submanifold {r : ℕ∞ω} (hr : 2 ≤ r) {S : Set ℝ³}
    (hS : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ³) r 2 S) {p ν : ℝ³} {ψ : ℝ² → ℝ³}
    (hψ : ContDiffAt ℝ 2 ψ 0) (hψ0 : ψ 0 = p) (hψnc : normalCross ψ 0 ≠ 0)
    (hψS : ∀ᶠ u in 𝓝 0, ψ u ∈ S) :
    IsInwardUnitNormal S p ν ↔
      ‖ν‖ = 1 ∧ ν ∈ (fderiv ℝ ψ 0).rangeᗮ ∧
        (TauCeti.hessianQuadraticForm (fun u ↦ ⟪ψ u - p, ν⟫_ℝ) 0).PosDef := by
  have hpS : p ∈ S := hψ0 ▸ hψS.self_of_nhds
  obtain ⟨_, he_charts⟩ := (Manifold.isEmbeddedSubmanifold_iff 𝓘(ℝ, ℝ³) r 2 S).mp hS
  obtain ⟨e, hpsrc, hslice, he, hesymm⟩ := he_charts p hpS
  let toE : ℝ² ≃L[ℝ] (Fin 2 → ℝ) := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv
  let q₁ : Fin 2 → ℝ := (e p).1
  let F1 := Fin (Module.finrank ℝ ℝ³ - 2) → ℝ
  let g_add : ℝ² → (Fin 2 → ℝ) × F1 := fun u ↦ (toE u + q₁, 0)
  let φ_e : ℝ² → ℝ³ := fun u ↦ e.symm (g_add u)
  have hq2 : (e p).2 = 0 := (hslice p hpsrc).mp hpS
  have heq : (q₁, (0 : F1)) = e p := Prod.ext rfl hq2.symm
  have hqtgt : (q₁, (0 : F1)) ∈ e.target := heq ▸ e.map_source hpsrc
  have hg0 : g_add 0 = (q₁, (0 : F1)) := by simp [g_add]
  have hφ_e0 : φ_e 0 = p := by dsimp [φ_e]; rw [hg0, heq, e.left_inv hpsrc]
  have hφ_e_cd : ContDiffAt ℝ 2 φ_e 0 := by
    have hes_cd : ContDiffAt ℝ 2 e.symm (g_add 0) := by
      rw [hg0]
      exact contMDiffAt_iff_contDiffAt.mp
        ((hesymm.contMDiffAt (e.open_target.mem_nhds hqtgt)).of_le hr)
    exact hes_cd.comp 0 (((toE.contDiff.add contDiff_const).prodMk contDiff_const).contDiffAt)
  have chart_factor : ∀ {χ : ℝ² → ℝ³},
      ContDiffAt ℝ 2 χ 0 → χ 0 = p → normalCross χ 0 ≠ 0 → (∀ᶠ u in 𝓝 0, χ u ∈ S) →
      ∃ τ : ℝ² → ℝ²,
        ContDiffAt ℝ 2 τ 0 ∧ τ 0 = 0 ∧ Function.Injective (fderiv ℝ τ 0) ∧
          χ =ᶠ[𝓝 0] φ_e ∘ τ ∧ (fderiv ℝ χ 0).range = (fderiv ℝ φ_e 0).range := by
    intro χ hχ hχ0 hχnc hχS
    let τ : ℝ² → ℝ² := fun u ↦ toE.symm ((e (χ u)).1 - q₁)
    have hτ0 : τ 0 = 0 := by simp [τ, hχ0, q₁]
    have hτ_cd : ContDiffAt ℝ 2 τ 0 := by
      have he_cd : ContDiffAt ℝ 2 e p :=
        contMDiffAt_iff_contDiffAt.mp ((he.contMDiffAt (e.open_source.mem_nhds hpsrc)).of_le hr)
      have he_χ0 : ContDiffAt ℝ 2 e (χ 0) := hχ0 ▸ he_cd
      exact toE.symm.contDiff.contDiffAt.comp 0
        (((contDiffAt_fst.comp (χ 0) he_χ0).comp 0 hχ).sub contDiffAt_const)
    have hχ_ev : χ =ᶠ[𝓝 0] φ_e ∘ τ := by
      have hsrc : ∀ᶠ u in 𝓝 0, χ u ∈ e.source :=
        hχ.continuousAt.preimage_mem_nhds (hχ0 ▸ e.open_source.mem_nhds hpsrc)
      filter_upwards [hsrc, hχS] with u husrc huS
      dsimp [φ_e, g_add, τ, Function.comp_apply]
      have h2 : (e (χ u)).2 = 0 := (hslice (χ u) husrc).mp huS
      have hprod : ((e (χ u)).1, (0 : F1)) = e (χ u) := Prod.ext rfl h2.symm
      rw [toE.apply_symm_apply, sub_add_cancel, hprod, e.left_inv husrc]
    have hfd_comp : HasFDerivAt (φ_e ∘ τ) ((fderiv ℝ φ_e 0).comp (fderiv ℝ τ 0)) 0 := by
      have h1 : HasFDerivAt φ_e (fderiv ℝ φ_e 0) (τ 0) := by
        rw [hτ0]; exact (hφ_e_cd.differentiableAt (by norm_num)).hasFDerivAt
      exact h1.comp 0 (hτ_cd.differentiableAt (by norm_num)).hasFDerivAt
    have hd_χ := (hχ.differentiableAt (by norm_num)).hasFDerivAt.congr_of_eventuallyEq hχ_ev.symm
    have hfeq := hd_χ.unique hfd_comp
    have hχ_inj : Function.Injective (fderiv ℝ χ 0) :=
      (injective_fderiv_iff_normalCross_ne_zero χ 0).mpr hχnc
    have hτ_inj : Function.Injective (fderiv ℝ τ 0) := fun v₁ v₂ hv ↦ by
      apply hχ_inj; rw [hfeq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hv]
    have hτ_surj : Function.Surjective (fderiv ℝ τ 0) :=
      LinearMap.injective_iff_surjective.mp hτ_inj
    have hrange : (fderiv ℝ χ 0).range = (fderiv ℝ φ_e 0).range := by
      rw [hfeq]
      change ((fderiv ℝ φ_e 0).toLinearMap.comp (fderiv ℝ τ 0).toLinearMap).range =
        (fderiv ℝ φ_e 0).toLinearMap.range
      rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr hτ_surj, Submodule.map_top]
    exact ⟨τ, hτ_cd, hτ0, hτ_inj, hχ_ev, hrange⟩
  constructor
  · rintro ⟨_, hν1, φ, hφ, hφ0, hφnc, hφS, hν_orth, hφ_pd⟩
    obtain ⟨τ_φ, hτ_φ, hτ_φ0, hτ_φ_inj, hφ_ev, hrange_φ⟩ := chart_factor hφ hφ0 hφnc hφS
    obtain ⟨τ_ψ, hτ_ψ, hτ_ψ0, _, hψ_ev, hrange_ψ⟩ := chart_factor hψ hψ0 hψnc hψS
    have hν_orth_ψ : ν ∈ (fderiv ℝ ψ 0).rangeᗮ := by
      rwa [hrange_ψ, ← hrange_φ]
    refine ⟨hν1, hν_orth_ψ, ?_⟩
    have hmin_φ : IsLocalMin (fun u ↦ ⟪φ u - p, ν⟫_ℝ) 0 := by
      have hcrit : fderiv ℝ (fun u ↦ ⟪φ u - p, ν⟫_ℝ) 0 = 0 :=
        fderiv_heightFun_zero (hφ.differentiableAt (by norm_num)) hν_orth
      have hh0 : ⟪φ 0 - p, ν⟫_ℝ = 0 := by rw [hφ0, sub_self, inner_zero_left]
      obtain ⟨η, hη, c, hc, hbound⟩ := exists_quad_lower_bound_of_posDef_hessian
        ((hφ.sub contDiffAt_const).inner ℝ contDiffAt_const) hh0 hcrit hφ_pd
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hη) fun u hu ↦ ?_
      change ⟪φ 0 - p, ν⟫_ℝ ≤ ⟪φ u - p, ν⟫_ℝ
      rw [hφ0, sub_self, inner_zero_left]
      exact (mul_nonneg hc.le (sq_nonneg ‖u‖)).trans (hbound u hu)
    let f' : ℝ² ≃L[ℝ] ℝ² :=
      (LinearEquiv.ofInjectiveEndo (fderiv ℝ τ_φ 0).toLinearMap hτ_φ_inj).toContinuousLinearEquiv
    have hstrict := hτ_φ.hasStrictFDerivAt (hτ_φ.differentiableAt (by norm_num)).hasFDerivAt
      (by norm_num)
    have hstrict' : HasStrictFDerivAt τ_φ (f' : ℝ² →L[ℝ] ℝ²) 0 := hstrict
    let τ_inv := hstrict'.localInverse τ_φ f' 0
    have hinv0 : τ_inv 0 = 0 := by
      simpa [hτ_φ0] using hstrict'.localInverse_apply_image
    have hinv_tend : Filter.Tendsto τ_inv (𝓝 0) (𝓝 0) := by
      have hc : ContinuousAt τ_inv 0 := by
        simpa [hτ_φ0] using hstrict'.to_localInverse.continuousAt
      simpa [hinv0] using hc.tendsto
    have hmin_e : IsLocalMin (fun v ↦ ⟪φ_e v - p, ν⟫_ℝ) 0 := by
      change ∀ᶠ v in 𝓝 (0 : ℝ²), ⟪φ_e 0 - p, ν⟫_ℝ ≤ ⟪φ_e v - p, ν⟫_ℝ
      have hrt : ∀ᶠ v in 𝓝 (0 : ℝ²), τ_φ (τ_inv v) = v := by
        simpa [hτ_φ0] using hstrict'.eventually_right_inverse
      filter_upwards [hinv_tend.eventually hmin_φ, hinv_tend.eventually hφ_ev, hrt] with
        v hvmin hvφ hrv
      change ⟪φ 0 - p, ν⟫_ℝ ≤ ⟪φ (τ_inv v) - p, ν⟫_ℝ at hvmin
      have hpe : φ (τ_inv v) = φ_e v := by
        change φ (τ_inv v) = (φ_e ∘ τ_φ) (τ_inv v) at hvφ
        rwa [Function.comp_apply, hrv] at hvφ
      simpa [hφ0, hφ_e0, ← hpe] using hvmin
    have hmin_ψ : IsLocalMin (fun w ↦ ⟪ψ w - p, ν⟫_ℝ) 0 := by
      change ∀ᶠ w in 𝓝 (0 : ℝ²), ⟪ψ 0 - p, ν⟫_ℝ ≤ ⟪ψ w - p, ν⟫_ℝ
      have hψ_tend : Filter.Tendsto τ_ψ (𝓝 0) (𝓝 0) := by
        simpa [hτ_ψ0] using hτ_ψ.continuousAt.tendsto
      filter_upwards [hψ_tend.eventually hmin_e, hψ_ev] with w hwmin hwψ
      change ⟪φ_e 0 - p, ν⟫_ℝ ≤ ⟪φ_e (τ_ψ w) - p, ν⟫_ℝ at hwmin
      have hw_eq : ψ w = φ_e (τ_ψ w) := hwψ
      simpa [hψ0, hφ_e0, hw_eq] using hwmin
    rw [← hφ0] at hφ_pd
    have hφ_pd_mat : (⟪unitNormal φ 0, ν⟫_ℝ • secondFundFormMat φ 0).PosDef :=
      (posDef_height_iff_smul_secondFundForm hφ hφnc hν_orth).mp hφ_pd
    have hsφ_ne : ⟪unitNormal φ 0, ν⟫_ℝ ≠ 0 := fun h0 ↦ by
      have hdet := hφ_pd_mat.det_pos
      simp [h0] at hdet
    have hdetφ_pos : 0 < (secondFundFormMat φ 0).det := by
      have hdet := hφ_pd_mat.det_pos
      rw [Matrix.det_smul, Fintype.card_fin] at hdet
      exact pos_of_mul_pos_right hdet (sq_pos_of_ne_zero hsφ_ne).le
    have hKφ_pos : 0 < gaussCurvature φ 0 := by
      rw [gaussCurvature_eq_det_div hφnc]
      exact div_pos hdetφ_pos ((firstFundForm_det_pos_iff φ 0).mpr hφnc)
    have hKψ_pos : 0 < gaussCurvature ψ 0 := by
      rwa [gaussCurvature_eq_of_submanifold hr hS hψ hψ0 hψnc hψS hφ hφ0 hφnc hφS]
    have hdetψ_pos : 0 < (secondFundFormMat ψ 0).det := by
      rw [gaussCurvature_eq_det_div hψnc] at hKψ_pos
      have hI := (firstFundForm_det_pos_iff ψ 0).mpr hψnc
      have hm := mul_pos hKψ_pos hI
      rwa [div_mul_cancel₀ _ hI.ne'] at hm
    set sψ : ℝ := ⟪unitNormal ψ 0, ν⟫_ℝ
    have hν_eq_ψ : ν = sψ • unitNormal ψ 0 := eq_smul_unitNormal_of_mem_orthogonal hψnc hν_orth_ψ
    have hsψ_sq : sψ ^ 2 = 1 := by
      have h1 : ‖ν‖ ^ 2 = 1 := by rw [hν1, one_pow]
      rw [← real_inner_self_eq_norm_sq, hν_eq_ψ, real_inner_smul_left, real_inner_smul_right,
        inner_self_unitNormal_of_ne_zero hψnc] at h1
      linarith
    have hdet_sψ : 0 < (sψ • secondFundFormMat ψ 0).det := by
      rw [Matrix.det_smul, Fintype.card_fin, hsψ_sq, one_mul]
      exact hdetψ_pos
    have hnonneg : ∀ x : Fin 2 → ℝ, 0 ≤ x ⬝ᵥ ((sψ • secondFundFormMat ψ 0) *ᵥ x) := fun x ↦ by
      have hle := hessianQuadraticForm_nonneg_of_isLocalMin
        ((hψ.sub contDiffAt_const).inner ℝ contDiffAt_const) hmin_ψ (WithLp.toLp 2 x)
      have hht := hessianQuadraticForm_height_eq hψ hψnc hν_orth_ψ (WithLp.toLp 2 x)
      rw [hψ0] at hht
      rw [hht] at hle
      simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using hle
    have hsψ_symm : (sψ • secondFundFormMat ψ 0).IsSymm := (secondFundFormMat_isSymm hψ).smul sψ
    have h00_ne : (sψ • secondFundFormMat ψ 0) 0 0 ≠ 0 := fun h0 ↦ by
      have hdet := hdet_sψ
      rw [Matrix.det_fin_two, hsψ_symm.apply 0 1, h0, zero_mul, zero_sub] at hdet
      linarith [sq_nonneg ((sψ • secondFundFormMat ψ 0) 0 1)]
    have h00_nonneg : 0 ≤ (sψ • secondFundFormMat ψ 0) 0 0 := by
      have h := hnonneg ![1, 0]
      simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using h
    have h00_pos : 0 < (sψ • secondFundFormMat ψ 0) 0 0 :=
      lt_of_le_of_ne h00_nonneg h00_ne.symm
    have hMψ_pd : (sψ • secondFundFormMat ψ 0).PosDef :=
      posDef_of_det_pos_of_zero_zero_pos hsψ_symm hdet_sψ h00_pos
    have hres := (posDef_height_iff_smul_secondFundForm hψ hψnc hν_orth_ψ).mpr hMψ_pd
    rwa [hψ0] at hres
  · rintro ⟨hν1, hν_orth, hψ_pd⟩
    exact ⟨hpS, hν1, ψ, hψ, hψ0, hψnc, hψS, hν_orth, hψ_pd⟩

/-- Uniqueness of the inward unit normal at any point `p ∈ S` of a `C^r` (`2 ≤ r`) embedded
`2`-dimensional submanifold `S ⊆ ℝ³`. -/
theorem isInwardUnitNormal_unique {r : ℕ∞ω} (hr : 2 ≤ r) {S : Set ℝ³}
    (hS : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ³) r 2 S) {p ν₁ ν₂ : ℝ³}
    (h₁ : IsInwardUnitNormal S p ν₁) (h₂ : IsInwardUnitNormal S p ν₂) : ν₁ = ν₂ := by
  have hpS : p ∈ S := h₁.1
  obtain ⟨φ, δ, _, hδ_pos, _, _, hφ0, hφ_cd, hφ_nc, hφ_bij, _⟩ :=
    exists_sliceChart_param hr hS hpS
  have hφ_cd0 := hφ_cd 0 (Metric.mem_ball_self hδ_pos)
  have hφ_nc0 := hφ_nc 0 (Metric.mem_ball_self hδ_pos)
  have hφS : ∀ᶠ u in 𝓝 0, φ u ∈ S :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ_pos) fun u hu ↦ (hφ_bij.mapsTo hu).1
  obtain ⟨hν₁_norm, hν₁_orth, hν₁_pd⟩ :=
    (isInwardUnitNormal_iff_of_submanifold hr hS hφ_cd0 hφ0 hφ_nc0 hφS).mp h₁
  obtain ⟨hν₂_norm, hν₂_orth, hν₂_pd⟩ :=
    (isInwardUnitNormal_iff_of_submanifold hr hS hφ_cd0 hφ0 hφ_nc0 hφS).mp h₂
  rw [← hφ0] at hν₁_pd hν₂_pd
  have hpd₁ := (posDef_height_iff_smul_secondFundForm hφ_cd0 hφ_nc0 hν₁_orth).mp hν₁_pd
  have hpd₂ := (posDef_height_iff_smul_secondFundForm hφ_cd0 hφ_nc0 hν₂_orth).mp hν₂_pd
  set s₁ := ⟪unitNormal φ 0, ν₁⟫_ℝ
  set s₂ := ⟪unitNormal φ 0, ν₂⟫_ℝ
  have h1_eq : ν₁ = s₁ • unitNormal φ 0 := eq_smul_unitNormal_of_mem_orthogonal hφ_nc0 hν₁_orth
  have h2_eq : ν₂ = s₂ • unitNormal φ 0 := eq_smul_unitNormal_of_mem_orthogonal hφ_nc0 hν₂_orth
  have hs₁_sq : s₁ ^ 2 = 1 := by
    have h := congrArg (fun v : ℝ³ ↦ ‖v‖ ^ 2) h1_eq
    rw [hν₁_norm, one_pow, ← real_inner_self_eq_norm_sq, real_inner_smul_left,
      real_inner_smul_right, inner_self_unitNormal_of_ne_zero hφ_nc0] at h
    linarith
  have hs₂_sq : s₂ ^ 2 = 1 := by
    have h := congrArg (fun v : ℝ³ ↦ ‖v‖ ^ 2) h2_eq
    rw [hν₂_norm, one_pow, ← real_inner_self_eq_norm_sq, real_inner_smul_left,
      real_inner_smul_right, inner_self_unitNormal_of_ne_zero hφ_nc0] at h
    linarith
  have hm₁ : 0 < (s₁ • secondFundFormMat φ 0) 0 0 := by
    have h := hpd₁.dotProduct_mulVec_pos (show (![1, 0] : Fin 2 → ℝ) ≠ 0 by
      intro h0; have hc := congrFun h0 0; norm_num at hc)
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using h
  have hm₂ : 0 < (s₂ • secondFundFormMat φ 0) 0 0 := by
    have h := hpd₂.dotProduct_mulVec_pos (show (![1, 0] : Fin 2 → ℝ) ≠ 0 by
      intro h0; have hc := congrFun h0 0; norm_num at hc)
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using h
  have hs_eq : s₁ = s₂ := by
    rcases sq_eq_one_iff.mp hs₁_sq with h | h <;>
      rcases sq_eq_one_iff.mp hs₂_sq with h' | h'
    · rw [h, h']
    · simp only [Matrix.smul_apply, smul_eq_mul, h, h', one_mul, neg_mul, one_mul] at hm₁ hm₂
      linarith
    · simp only [Matrix.smul_apply, smul_eq_mul, h, h', one_mul, neg_mul, one_mul] at hm₁ hm₂
      linarith
    · rw [h, h']
  rw [h1_eq, h2_eq, hs_eq]

/-- Every point `p` of an ovaloid `S ⊆ ℝ³` admits a unique inward unit normal `ν`. -/
theorem existsUnique_isInwardUnitNormal_of_isOvaloid {S : Set ℝ³} (hS : IsOvaloid S)
    {p : ℝ³} (hp : p ∈ S) : ∃! ν : ℝ³, IsInwardUnitNormal S p ν := by
  have hS2 : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ³) 2 2 S :=
    Manifold.isEmbeddedSubmanifold_mono_regularity (by simp) hS.isEmbeddedSubmanifold
  obtain ⟨φ, δ, _, hδ_pos, _, _, hφ0, hφ_cd, hφ_nc, hφ_bij, _⟩ :=
    exists_sliceChart_param le_rfl hS2 hp
  have hφ_cd0 := hφ_cd 0 (Metric.mem_ball_self hδ_pos)
  have hφ_nc0 := hφ_nc 0 (Metric.mem_ball_self hδ_pos)
  have hφS : ∀ᶠ u in 𝓝 0, φ u ∈ S :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ_pos) fun u hu ↦ (hφ_bij.mapsTo hu).1
  have hK : 0 < gaussCurvature φ 0 :=
    (hasA1PlusContactAt_iff_gaussCurvature_pos le_rfl hS2 hφ_cd0 hφ0 hφ_nc0 hφS).mp
      (hS.hasA1PlusContactAt hp)
  have hdet : 0 < (secondFundFormMat φ 0).det := by
    rw [gaussCurvature_eq_det_div hφ_nc0] at hK
    have hI := (firstFundForm_det_pos_iff φ 0).mpr hφ_nc0
    have hm := mul_pos hK hI
    rwa [div_mul_cancel₀ _ hI.ne'] at hm
  set s : ℝ := if 0 < secondFundFormMat φ 0 0 0 then 1 else -1
  have hs_cases : s = 1 ∨ s = -1 := by
    dsimp only [s]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hs_sq : s ^ 2 = 1 := by rcases hs_cases with h | h <;> norm_num [h]
  have hsymm := (secondFundFormMat_isSymm hφ_cd0).smul s
  have h00_ne : secondFundFormMat φ 0 0 0 ≠ 0 := fun h0 ↦ by
    have hd := hdet
    rw [Matrix.det_fin_two, (secondFundFormMat_isSymm hφ_cd0).apply 0 1, h0, zero_mul,
      zero_sub] at hd
    linarith [sq_nonneg (secondFundFormMat φ 0 0 1)]
  have h00_pos : 0 < (s • secondFundFormMat φ 0) 0 0 := by
    dsimp only [s]
    rw [Matrix.smul_apply, smul_eq_mul]
    split_ifs with hlt
    · simpa using hlt
    · have hneg : secondFundFormMat φ 0 0 0 < 0 := lt_of_le_of_ne (not_lt.mp hlt) h00_ne
      linarith
  have hs_det : 0 < (s • secondFundFormMat φ 0).det := by
    rw [Matrix.det_smul, Fintype.card_fin, hs_sq, one_mul]; exact hdet
  have hMpd : (s • secondFundFormMat φ 0).PosDef :=
    posDef_of_det_pos_of_zero_zero_pos hsymm hs_det h00_pos
  have hν_norm : ‖s • unitNormal φ 0‖ = 1 := by
    rw [norm_smul, norm_unitNormal_of_ne_zero hφ_nc0, mul_one]
    rcases hs_cases with h | h <;> norm_num [h]
  have hν_orth : s • unitNormal φ 0 ∈ (fderiv ℝ φ 0).rangeᗮ :=
    (fderiv ℝ φ 0).rangeᗮ.smul_mem s (unitNormal_mem_orthogonal_range_fderiv φ 0)
  have hinner : ⟪unitNormal φ 0, s • unitNormal φ 0⟫_ℝ = s := by
    rw [real_inner_smul_right, inner_self_unitNormal_of_ne_zero hφ_nc0, mul_one]
  have hMpd' : (⟪unitNormal φ 0, s • unitNormal φ 0⟫_ℝ • secondFundFormMat φ 0).PosDef := by
    rw [hinner]
    exact hMpd
  have hpd := (posDef_height_iff_smul_secondFundForm hφ_cd0 hφ_nc0 hν_orth).mpr hMpd'
  rw [hφ0] at hpd
  have h_inw : IsInwardUnitNormal S p (s • unitNormal φ 0) :=
    (isInwardUnitNormal_iff_of_submanifold le_rfl hS2 hφ_cd0 hφ0 hφ_nc0 hφS).mpr
      ⟨hν_norm, hν_orth, hpd⟩
  exact ⟨s • unitNormal φ 0, h_inw, fun ν' hν' ↦ isInwardUnitNormal_unique le_rfl hS2 hν' h_inw⟩

/-- The **inward Gauss map** `N_E : S → S²` sending each point `p ∈ S` of an ovaloid to its
unique inward unit normal vector in `Metric.sphere (0 : ℝ³) 1`. -/
noncomputable def inwardNormal (S : Set ℝ³) (hS : IsOvaloid S) (x : ↥S) :
    Metric.sphere (0 : ℝ³) 1 :=
  ⟨Classical.choose (existsUnique_isInwardUnitNormal_of_isOvaloid hS x.2).exists,
    mem_sphere_zero_iff_norm.mpr
      (Classical.choose_spec (existsUnique_isInwardUnitNormal_of_isOvaloid hS x.2).exists).2.1⟩

/-- `inwardNormal S hS x` satisfies `IsInwardUnitNormal S x.1`. -/
theorem inwardNormal_spec {S : Set ℝ³} (hS : IsOvaloid S) (x : ↥S) :
    IsInwardUnitNormal S x.1 (inwardNormal S hS x : ℝ³) :=
  Classical.choose_spec (existsUnique_isInwardUnitNormal_of_isOvaloid hS x.2).exists

/-- Any vector satisfying `IsInwardUnitNormal S x.1 ν` equals `inwardNormal S hS x`. -/
theorem inwardNormal_eq_of_isInwardUnitNormal {S : Set ℝ³} (hS : IsOvaloid S) {x : ↥S}
    {ν : ℝ³} (hν : IsInwardUnitNormal S x.1 ν) : (inwardNormal S hS x : ℝ³) = ν :=
  isInwardUnitNormal_unique le_rfl
    (Manifold.isEmbeddedSubmanifold_mono_regularity (by simp) hS.isEmbeddedSubmanifold)
    (inwardNormal_spec hS x) hν

/-- Unit Euclidean norm of `inwardNormal S hS x`. -/
theorem norm_inwardNormal {S : Set ℝ³} (hS : IsOvaloid S) (x : ↥S) :
    ‖(inwardNormal S hS x : ℝ³)‖ = 1 :=
  (inwardNormal_spec hS x).2.1

/-- `inwardNormal S hS x` is orthogonal to the tangent space of any regular `C²` parametrization
at `x`. -/
theorem inwardNormal_mem_orthogonal {S : Set ℝ³} (hS : IsOvaloid S) {x : ↥S} {ψ : ℝ² → ℝ³}
    (hψ : ContDiffAt ℝ 2 ψ 0) (hψ0 : ψ 0 = x.1) (hψnc : normalCross ψ 0 ≠ 0)
    (hψS : ∀ᶠ u in 𝓝 0, ψ u ∈ S) :
    (inwardNormal S hS x : ℝ³) ∈ (fderiv ℝ ψ 0).rangeᗮ := by
  have hS2 : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ³) 2 2 S :=
    Manifold.isEmbeddedSubmanifold_mono_regularity (by simp) hS.isEmbeddedSubmanifold
  exact ((isInwardUnitNormal_iff_of_submanifold le_rfl hS2 hψ hψ0 hψnc hψS).mp
    (inwardNormal_spec hS x)).2.1

/-- In any regular `C²` local parametrization `φ` (`φ 0 = x.1`) of an ovaloid `S`, the height
function along `inwardNormal S hS x` has positive definite Hessian at `0`. -/
theorem inwardNormal_posDef_hessian {S : Set ℝ³} (hS : IsOvaloid S) {x : ↥S} {ψ : ℝ² → ℝ³}
    (hψ : ContDiffAt ℝ 2 ψ 0) (hψ0 : ψ 0 = x.1) (hψnc : normalCross ψ 0 ≠ 0)
    (hψS : ∀ᶠ u in 𝓝 0, ψ u ∈ S) :
    (TauCeti.hessianQuadraticForm
      (fun u ↦ ⟪ψ u - x.1, (inwardNormal S hS x : ℝ³)⟫_ℝ) 0).PosDef := by
  have hS2 : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ³) 2 2 S :=
    Manifold.isEmbeddedSubmanifold_mono_regularity (by simp) hS.isEmbeddedSubmanifold
  exact ((isInwardUnitNormal_iff_of_submanifold le_rfl hS2 hψ hψ0 hψnc hψS).mp
    (inwardNormal_spec hS x)).2.2

private lemma fderiv_comp_add {φ : ℝ² → ℝ³} {u : ℝ²} (hφ : ContDiffAt ℝ 2 φ u) :
    fderiv ℝ (fun v ↦ φ (u + v)) 0 = fderiv ℝ φ u := by
  have hu0 : u + (0 : ℝ²) = u := add_zero u
  have hd : HasFDerivAt (fun v ↦ φ (u + v))
      ((fderiv ℝ φ (u + 0)).comp (ContinuousLinearMap.id ℝ ℝ²)) 0 :=
    ((hu0 ▸ hφ).differentiableAt (by norm_num)).hasFDerivAt.comp (0 : ℝ²)
      ((hasFDerivAt_id (0 : ℝ²)).const_add u)
  simpa [hu0] using hd.fderiv

private lemma paramTangent_comp_add {φ : ℝ² → ℝ³} {u : ℝ²} (hφ : ContDiffAt ℝ 2 φ u)
    (i : Fin 2) :
    paramTangent (fun v ↦ φ (u + v)) 0 i = paramTangent φ u i := by
  simp [paramTangent_def, fderiv_comp_add hφ]

private lemma normalCross_comp_add {φ : ℝ² → ℝ³} {u : ℝ²} (hφ : ContDiffAt ℝ 2 φ u) :
    normalCross (fun v ↦ φ (u + v)) 0 = normalCross φ u := by
  simp [normalCross_def, paramTangent_comp_add hφ 0, paramTangent_comp_add hφ 1]

private lemma unitNormal_comp_add {φ : ℝ² → ℝ³} {u : ℝ²} (hφ : ContDiffAt ℝ 2 φ u) :
    unitNormal (fun v ↦ φ (u + v)) 0 = unitNormal φ u := by
  simp [unitNormal_def, normalCross_comp_add hφ]

private lemma secondFundFormMat_comp_add {φ : ℝ² → ℝ³} {u : ℝ²} (hφ : ContDiffAt ℝ 2 φ u) :
    secondFundFormMat (fun v ↦ φ (u + v)) 0 = secondFundFormMat φ u := by
  have hu0 : u + (0 : ℝ²) = u := add_zero u
  have hfd : ∀ w : ℝ², ContDiffAt ℝ 2 φ (u + w) →
      fderiv ℝ (fun v ↦ φ (u + v)) w = fderiv ℝ φ (u + w) := fun w hw ↦ by
    have hd : HasFDerivAt (fun v ↦ φ (u + v))
        ((fderiv ℝ φ (u + w)).comp (ContinuousLinearMap.id ℝ ℝ²)) w :=
      (hw.differentiableAt (by norm_num)).hasFDerivAt.comp w ((hasFDerivAt_id w).const_add u)
    simpa using hd.fderiv
  have hsec : ∀ i j : Fin 2, paramSecondDeriv (fun v ↦ φ (u + v)) 0 i j =
      paramSecondDeriv φ u i j := fun i j ↦ by
    have hev : (fun w ↦ paramTangent (fun v ↦ φ (u + v)) w j) =ᶠ[𝓝 0]
        fun w ↦ paramTangent φ (u + w) j := by
      have hnh : ∀ᶠ z in 𝓝 u, ContDiffAt ℝ 2 φ z := hφ.eventually (by norm_num)
      have hca : ContinuousAt (fun w : ℝ² ↦ u + w) 0 := continuousAt_const.add continuousAt_id
      have ht : Filter.Tendsto (fun w : ℝ² ↦ u + w) (𝓝 0) (𝓝 u) := by
        simpa [hu0] using hca.tendsto
      filter_upwards [ht.eventually hnh] with w hw
      simp [paramTangent_def, hfd w hw]
    rw [paramSecondDeriv_def, hev.fderiv_eq]
    have htan_d : DifferentiableAt ℝ (fun z ↦ paramTangent φ z j) u := by
      have hf1 : ContDiffAt ℝ 1 (fderiv ℝ φ) u := by
        obtain ⟨f', ⟨s, hs, hsf'⟩, hf'_cd⟩ := (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mp hφ
        exact hf'_cd.congr_of_eventuallyEq
          (Filter.eventually_of_mem hs fun z hz ↦ (hsf' z hz).fderiv)
      exact ((ContinuousLinearMap.apply ℝ ℝ³ (EuclideanSpace.single j 1)).contDiff.contDiffAt.comp
        u hf1).differentiableAt (by norm_num)
    have hcd : HasFDerivAt (fun w ↦ paramTangent φ (u + w) j)
        ((fderiv ℝ (fun z ↦ paramTangent φ z j) (u + 0)).comp (ContinuousLinearMap.id ℝ ℝ²)) 0 :=
      (hu0 ▸ htan_d).hasFDerivAt.comp (0 : ℝ²) ((hasFDerivAt_id (0 : ℝ²)).const_add u)
    simpa [paramSecondDeriv_def, hu0] using
      congrArg (fun L : ℝ² →L[ℝ] ℝ³ ↦ L (EuclideanSpace.single i 1)) hcd.fderiv
  ext i j
  simp [secondFundFormMat_apply, hsec, unitNormal_comp_add hφ]

private lemma gaussCurvature_comp_add' {φ : ℝ² → ℝ³} {u : ℝ²} (hφ : ContDiffAt ℝ 2 φ u) :
    gaussCurvature (fun v ↦ φ (u + v)) 0 = gaussCurvature φ u := by
  have hI : firstFundForm (fun v ↦ φ (u + v)) 0 = firstFundForm φ u := by
    ext i j; simp [firstFundForm_apply, paramTangent_comp_add hφ]
  simp [gaussCurvature_def, weingartenMatrix_def, hI, secondFundFormMat_comp_add hφ]

/-- For a regular `C²` parametrization `φ : ℝ² → ℝ³`, the Euclidean unit normal `unitNormal φ`
is `C¹` at `u` whenever `normalCross φ u ≠ 0`. -/
theorem contDiffAt_unitNormal {φ : ℝ² → ℝ³} {u : ℝ²} (hφ : ContDiffAt ℝ 2 φ u)
    (hnc : normalCross φ u ≠ 0) : ContDiffAt ℝ 1 (unitNormal φ) u := by
  have hf1 : ContDiffAt ℝ 1 (fderiv ℝ φ) u := by
    obtain ⟨f', ⟨s, hs, hsf'⟩, hf'_cd⟩ := (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mp hφ
    exact hf'_cd.congr_of_eventuallyEq
      (Filter.eventually_of_mem hs fun z hz ↦ (hsf' z hz).fderiv)
  have htan : ∀ i : Fin 2, ContDiffAt ℝ 1 (fun z ↦ paramTangent φ z i) u := fun i ↦ by
    have heq : (fun z ↦ paramTangent φ z i) =
        (ContinuousLinearMap.apply ℝ ℝ³ (EuclideanSpace.single i 1)) ∘ (fderiv ℝ φ) := by
      ext z k; simp [paramTangent_def]
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ³
      (EuclideanSpace.single i 1)).contDiff.contDiffAt.comp u hf1
  have hcoord : ∀ i : Fin 2, ∀ k : Fin 3, ContDiffAt ℝ 1 (fun z ↦ paramTangent φ z i k) u :=
    fun i k ↦ (EuclideanSpace.proj k : ℝ³ →L[ℝ] ℝ).contDiff.contDiffAt.comp u (htan i)
  have hnc_pi : ContDiffAt ℝ 1 (fun z (k : Fin 3) ↦ normalCross φ z k) u := by
    refine contDiffAt_pi.mpr fun k ↦ ?_
    fin_cases k
    · dsimp
      have heq : (fun z ↦ normalCross φ z 0) = fun z ↦
          paramTangent φ z 0 1 * paramTangent φ z 1 2 -
            paramTangent φ z 0 2 * paramTangent φ z 1 1 := by
        ext z; simp [normalCross_def, crossProduct]
      rw [heq]
      exact ((hcoord 0 1).mul (hcoord 1 2)).sub ((hcoord 0 2).mul (hcoord 1 1))
    · dsimp
      have heq : (fun z ↦ normalCross φ z 1) = fun z ↦
          paramTangent φ z 0 2 * paramTangent φ z 1 0 -
            paramTangent φ z 0 0 * paramTangent φ z 1 2 := by
        ext z; simp [normalCross_def, crossProduct]
      rw [heq]
      exact ((hcoord 0 2).mul (hcoord 1 0)).sub ((hcoord 0 0).mul (hcoord 1 2))
    · dsimp
      have heq : (fun z ↦ normalCross φ z 2) = fun z ↦
          paramTangent φ z 0 0 * paramTangent φ z 1 1 -
            paramTangent φ z 0 1 * paramTangent φ z 1 0 := by
        ext z; simp [normalCross_def, crossProduct]
      rw [heq]
      exact ((hcoord 0 0).mul (hcoord 1 1)).sub ((hcoord 0 1).mul (hcoord 1 0))
  let toVec : (Fin 3 → ℝ) ≃L[ℝ] ℝ³ :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv
  have hnc_cd : ContDiffAt ℝ 1 (normalCross φ) u := by
    have heq : normalCross φ = toVec ∘ fun z (k : Fin 3) ↦ normalCross φ z k := by
      ext z k; rfl
    rw [heq]
    exact toVec.contDiff.contDiffAt.comp u hnc_pi
  have hnorm_cd : ContDiffAt ℝ 1 (fun z ↦ (‖normalCross φ z‖)⁻¹) u :=
    (hnc_cd.norm ℝ hnc).inv (norm_ne_zero_iff.mpr hnc)
  have heq : unitNormal φ = fun z ↦ (‖normalCross φ z‖)⁻¹ • normalCross φ z :=
    funext (unitNormal_def φ)
  rw [heq]
  exact hnorm_cd.smul hnc_cd

private lemma continuousAt_secondFundFormMat_zero_zero {φ : ℝ² → ℝ³} (hφ : ContDiffAt ℝ 2 φ 0)
    (hnc : normalCross φ 0 ≠ 0) :
    ContinuousAt (fun z ↦ secondFundFormMat φ z 0 0) 0 := by
  have hf1 : ContDiffAt ℝ 1 (fderiv ℝ φ) 0 := by
    obtain ⟨f', ⟨s, hs, hsf'⟩, hf'_cd⟩ := (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mp hφ
    exact hf'_cd.congr_of_eventuallyEq
      (Filter.eventually_of_mem hs fun z hz ↦ (hsf' z hz).fderiv)
  have htan0 : ContDiffAt ℝ 1 (fun z ↦ paramTangent φ z 0) 0 := by
    have heq : (fun z ↦ paramTangent φ z 0) =
        (ContinuousLinearMap.apply ℝ ℝ³ (EuclideanSpace.single 0 1)) ∘ (fderiv ℝ φ) := by
      ext z k; simp [paramTangent_def]
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ³
      (EuclideanSpace.single 0 1)).contDiff.contDiffAt.comp 0 hf1
  have hsec_cont : ContinuousAt (fun z ↦ paramSecondDeriv φ z 0 0) 0 := by
    have hfd_cont : ContinuousAt (fderiv ℝ (fun z ↦ paramTangent φ z 0)) 0 :=
      (htan0.fderiv_right (m := 0) (by norm_num)).continuousAt
    have heq : (fun z ↦ paramSecondDeriv φ z 0 0) =
        (ContinuousLinearMap.apply ℝ ℝ³ (EuclideanSpace.single 0 1)) ∘
          (fderiv ℝ (fun z ↦ paramTangent φ z 0)) := by
      ext z k; simp [paramSecondDeriv_def]
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ³
      (EuclideanSpace.single 0 1)).continuous.continuousAt.comp hfd_cont
  have hun_cont : ContinuousAt (unitNormal φ) 0 := (contDiffAt_unitNormal hφ hnc).continuousAt
  simpa [secondFundFormMat_apply] using hsec_cont.inner hun_cont

/-- Local slice-chart description of `inwardNormal`: around any `p ∈ S` of an ovaloid `S`,
there exists a regular `C²` slice chart `φ : Metric.ball 0 δ → S ∩ W` (with continuous local
inverse `τ : W → ℝ²`), a smaller ball `Metric.ball 0 η` (`0 < η ≤ δ`), and a constant sign
`s ∈ {1, -1}` such that `inwardNormal S hS ⟨φ u, _⟩ = s • unitNormal φ u` on `Metric.ball 0 η`.
-/
theorem exists_sliceChart_inwardNormal {S : Set ℝ³} (hS : IsOvaloid S) {p : ℝ³} (hp : p ∈ S) :
    ∃ (φ : ℝ² → ℝ³) (δ η : ℝ) (W : Set ℝ³) (s : ℝ),
      0 < η ∧ η ≤ δ ∧ IsOpen W ∧ p ∈ W ∧ φ 0 = p ∧ (s = 1 ∨ s = -1) ∧
      (∀ u ∈ Metric.ball (0 : ℝ²) δ, ContDiffAt ℝ 2 φ u) ∧
      (∀ u ∈ Metric.ball (0 : ℝ²) δ, normalCross φ u ≠ 0) ∧
      Set.BijOn φ (Metric.ball (0 : ℝ²) δ) (S ∩ W) ∧
      (∀ u ∈ Metric.ball (0 : ℝ²) η, ∀ huS : φ u ∈ S,
        (inwardNormal S hS ⟨φ u, huS⟩ : ℝ³) = s • unitNormal φ u) ∧
      (TauCeti.hessianQuadraticForm
        (fun u ↦ ⟪φ u - p, s • unitNormal φ 0⟫_ℝ) 0).PosDef ∧
      ∃ τ : ℝ³ → ℝ², ContinuousOn τ W ∧
        (∀ u ∈ Metric.ball (0 : ℝ²) δ, τ (φ u) = u) ∧
        (∀ z ∈ S ∩ W, φ (τ z) = z) := by
  have hS2 : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ³) 2 2 S :=
    Manifold.isEmbeddedSubmanifold_mono_regularity (by simp) hS.isEmbeddedSubmanifold
  obtain ⟨φ, δ, W, hδ_pos, hW_open, hpW, hφ0, hφ_cd, hφ_nc, hφ_bij, τ, hτ_cont, hτ_φ, hφ_τ⟩ :=
    exists_sliceChart_param le_rfl hS2 hp
  have hφ_cd0 := hφ_cd 0 (Metric.mem_ball_self hδ_pos)
  have hφ_nc0 := hφ_nc 0 (Metric.mem_ball_self hδ_pos)
  have hφS0 : ∀ᶠ u in 𝓝 0, φ u ∈ S :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ_pos) fun u hu ↦ (hφ_bij.mapsTo hu).1
  set ν₀ : ℝ³ := (inwardNormal S hS ⟨p, hp⟩ : ℝ³)
  have hν₀_orth : ν₀ ∈ (fderiv ℝ φ 0).rangeᗮ :=
    inwardNormal_mem_orthogonal hS hφ_cd0 hφ0 hφ_nc0 hφS0
  set s : ℝ := ⟪unitNormal φ 0, ν₀⟫_ℝ
  have hν₀_eq : ν₀ = s • unitNormal φ 0 := eq_smul_unitNormal_of_mem_orthogonal hφ_nc0 hν₀_orth
  have hs_sq : s ^ 2 = 1 := by
    have h := norm_inwardNormal hS ⟨p, hp⟩
    have h1 : ‖ν₀‖ ^ 2 = 1 := by rw [h, one_pow]
    rw [← real_inner_self_eq_norm_sq, hν₀_eq, real_inner_smul_left, real_inner_smul_right,
      inner_self_unitNormal_of_ne_zero hφ_nc0] at h1
    linarith
  have hs_cases : s = 1 ∨ s = -1 := sq_eq_one_iff.mp hs_sq
  have hpd₀ : (TauCeti.hessianQuadraticForm
      (fun u ↦ ⟪φ u - p, s • unitNormal φ 0⟫_ℝ) 0).PosDef := by
    rw [← hν₀_eq]
    exact inwardNormal_posDef_hessian hS hφ_cd0 hφ0 hφ_nc0 hφS0
  have hMpd₀ : (s • secondFundFormMat φ 0).PosDef := by
    have hpd' : (TauCeti.hessianQuadraticForm
        (fun u ↦ ⟪φ u - φ 0, ν₀⟫_ℝ) 0).PosDef := by
      simpa [hφ0, hν₀_eq] using hpd₀
    have h := (posDef_height_iff_smul_secondFundForm hφ_cd0 hφ_nc0 hν₀_orth).mp hpd'
    exact h
  have h00_pos₀ : 0 < s * secondFundFormMat φ 0 0 0 := by
    have h := hMpd₀.dotProduct_mulVec_pos (show (![1, 0] : Fin 2 → ℝ) ≠ 0 by
      intro h0; have hc := congrFun h0 0; norm_num at hc)
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using h
  have hcont_s00 : ContinuousAt (fun u ↦ s * secondFundFormMat φ u 0 0) 0 :=
    continuousAt_const.mul (continuousAt_secondFundFormMat_zero_zero hφ_cd0 hφ_nc0)
  have hev_pos : ∀ᶠ u in 𝓝 (0 : ℝ²), 0 < s * secondFundFormMat φ u 0 0 :=
    hcont_s00.eventually (isOpen_Ioi.mem_nhds h00_pos₀)
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hev_pos
  refine ⟨φ, δ, min δ r, W, s, lt_min hδ_pos hr_pos, min_le_left δ r, hW_open, hpW, hφ0,
    hs_cases, hφ_cd, hφ_nc, hφ_bij, ?_, hpd₀, τ, hτ_cont, hτ_φ, hφ_τ⟩
  intro u hu huS
  have hu_ball : u ∈ Metric.ball 0 δ := Metric.ball_subset_ball (min_le_left δ r) hu
  have hu_r : dist u 0 < r := (Metric.mem_ball.mp hu).trans_le (min_le_right δ r)
  have h00_u : 0 < (s • secondFundFormMat φ u) 0 0 := by
    simpa [Matrix.smul_apply, smul_eq_mul] using hr hu_r
  have hφ_cdu := hφ_cd u hu_ball
  have hφ_ncu := hφ_nc u hu_ball
  let ψ : ℝ² → ℝ³ := fun v ↦ φ (u + v)
  have hψ0 : ψ 0 = φ u := by simp [ψ]
  have hψ_cd : ContDiffAt ℝ 2 ψ 0 :=
    (show ContDiffAt ℝ 2 φ (u + 0) by simpa using hφ_cdu).comp 0
      ((contDiff_const.add contDiff_id).contDiffAt)
  have hψ_nc : normalCross ψ 0 ≠ 0 := by
    simpa [ψ, normalCross_comp_add hφ_cdu] using hφ_ncu
  have hψ_S : ∀ᶠ v in 𝓝 0, ψ v ∈ S := by
    have hca : ContinuousAt (fun v : ℝ² ↦ u + v) 0 := continuousAt_const.add continuousAt_id
    have ht : Filter.Tendsto (fun v : ℝ² ↦ u + v) (𝓝 0) (𝓝 u) := by
      simpa [add_zero] using hca.tendsto
    filter_upwards [ht.eventually (Metric.isOpen_ball.mem_nhds hu_ball)] with v hv
    exact (hφ_bij.mapsTo hv).1
  have hK_u : 0 < gaussCurvature ψ 0 :=
    (hasA1PlusContactAt_iff_gaussCurvature_pos le_rfl hS2 hψ_cd hψ0 hψ_nc hψ_S).mp
      (hS.hasA1PlusContactAt (hψ0 ▸ huS))
  rw [gaussCurvature_comp_add' hφ_cdu, gaussCurvature_eq_det_div hφ_ncu] at hK_u
  have hI_u := (firstFundForm_det_pos_iff φ u).mpr hφ_ncu
  have hdet_u : 0 < (secondFundFormMat φ u).det := by
    have hm := mul_pos hK_u hI_u
    rwa [div_mul_cancel₀ _ hI_u.ne'] at hm
  have hsdet_u : 0 < (s • secondFundFormMat φ u).det := by
    rw [Matrix.det_smul, Fintype.card_fin, hs_sq, one_mul]; exact hdet_u
  have hMpd_u : (s • secondFundFormMat φ u).PosDef :=
    posDef_of_det_pos_of_zero_zero_pos ((secondFundFormMat_isSymm hφ_cdu).smul s) hsdet_u h00_u
  have hMpd_ψ : (⟪unitNormal ψ 0, s • unitNormal φ u⟫_ℝ • secondFundFormMat ψ 0).PosDef := by
    have hinner : ⟪unitNormal ψ 0, s • unitNormal φ u⟫_ℝ = s := by
      rw [unitNormal_comp_add hφ_cdu, real_inner_smul_right,
        inner_self_unitNormal_of_ne_zero hφ_ncu, mul_one]
    rw [hinner, secondFundFormMat_comp_add hφ_cdu]
    exact hMpd_u
  have hν_orth_ψ : s • unitNormal φ u ∈ (fderiv ℝ ψ 0).rangeᗮ := by
    rw [← unitNormal_comp_add hφ_cdu]
    exact (fderiv ℝ ψ 0).rangeᗮ.smul_mem s (unitNormal_mem_orthogonal_range_fderiv ψ 0)
  have hν_norm : ‖s • unitNormal φ u‖ = 1 := by
    rw [norm_smul, norm_unitNormal_of_ne_zero hφ_ncu, mul_one]
    rcases hs_cases with h | h <;> norm_num [h]
  have hpd_ψ := (posDef_height_iff_smul_secondFundForm hψ_cd hψ_nc hν_orth_ψ).mpr hMpd_ψ
  rw [hψ0] at hpd_ψ
  have hinw_u : IsInwardUnitNormal S (φ u) (s • unitNormal φ u) :=
    (isInwardUnitNormal_iff_of_submanifold le_rfl hS2 hψ_cd hψ0 hψ_nc hψ_S).mpr
      ⟨hν_norm, hν_orth_ψ, hpd_ψ⟩
  exact inwardNormal_eq_of_isInwardUnitNormal hS hinw_u

/-- The inward Gauss map `inwardNormal S hS : ↥S → Metric.sphere (0 : ℝ³) 1` is continuous. -/
theorem continuous_inwardNormal {S : Set ℝ³} (hS : IsOvaloid S) :
    Continuous (inwardNormal S hS) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨φ, δ, η, W, s, hη_pos, hη_le, hW_open, hpW, hφ0, _, hφ_cd, hφ_nc, hφ_bij,
    hinw_eq, _, τ, hτ_cont, hτ_φ, hφ_τ⟩ := exists_sliceChart_inwardNormal hS x.2
  have hval_cont : ContinuousAt (fun q : ↥S ↦ (inwardNormal S hS q : ℝ³)) x := by
    let g : ℝ³ → ℝ³ := fun z ↦ s • unitNormal φ (τ z)
    have hWη_open : IsOpen (W ∩ τ ⁻¹' Metric.ball 0 η) :=
      hτ_cont.isOpen_inter_preimage hW_open Metric.isOpen_ball
    have hτ0 : τ x.1 = 0 := by
      rw [← hφ0]
      exact hτ_φ 0 (Metric.mem_ball_self (hη_pos.trans_le hη_le))
    have hx_mem : x.1 ∈ W ∩ τ ⁻¹' Metric.ball 0 η := by
      refine ⟨hpW, ?_⟩
      simp [hτ0, hη_pos]
    have hev : (fun q : ↥S ↦ (inwardNormal S hS q : ℝ³)) =ᶠ[𝓝 x] fun q : ↥S ↦ g q.1 := by
      have hnh : ∀ᶠ q : ↥S in 𝓝 x, q.1 ∈ W ∩ τ ⁻¹' Metric.ball 0 η :=
        continuous_subtype_val.continuousAt.preimage_mem_nhds (hWη_open.mem_nhds hx_mem)
      filter_upwards [hnh] with q ⟨hqW, hqη⟩
      have hτq : τ q.1 ∈ Metric.ball 0 η := hqη
      have hφτ : φ (τ q.1) = q.1 := hφ_τ q.1 ⟨q.2, hqW⟩
      have huS : φ (τ q.1) ∈ S := hφτ.symm ▸ q.2
      have h := hinw_eq (τ q.1) hτq huS
      simpa [g, hφτ] using h
    have hg_cont : ContinuousAt g x.1 := by
      have hun_cont : ContinuousAt (unitNormal φ) (τ x.1) := by
        rw [hτ0]
        exact (contDiffAt_unitNormal (hφ_cd 0 (Metric.mem_ball_self (hη_pos.trans_le hη_le)))
          (hφ_nc 0 (Metric.mem_ball_self (hη_pos.trans_le hη_le)))).continuousAt
      exact (hun_cont.comp (hτ_cont.continuousAt (hW_open.mem_nhds hpW))).const_smul s
    exact (hg_cont.comp continuous_subtype_val.continuousAt).congr hev.symm
  exact Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hval_cont

end InwardNormal

end Papers.arxiv_2211_10323
