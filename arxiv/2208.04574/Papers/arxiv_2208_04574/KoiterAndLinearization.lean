module

/- Source paper provenance: adapted from Ionel-Dumitrel Ghiba, Mircea Birsan, and Patrizio Neff,
"A linear isotropic Cosserat shell model including terms up to O(h^5). Existence and uniqueness",
arXiv:2208.04574 (https://arxiv.org/abs/2208.04574), dedicated to the public domain under
CC0 1.0 (http://creativecommons.org/publicdomain/zero/1.0/). -/

public import Papers.arxiv_2208_04574.EnergyCoercivity
public import Papers.arxiv_2208_04574.LinearizationCalculus

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Classical Linear Koiter Model, Covariant Forms, and Compiled-Source Discrepancies

Classical linearized Koiter bending strain, Koiter membrane-bending energy density, normal
variation and exact linearization of the nonlinear Koiter bending strain, covariant
differential-geometric representations, and compiled-source discrepancy counterexamples
(`linear-models.tex`, Appendix A and `\eqref{eq5}`).

## Main declarations

- **Appendix A Koiter model**: `linKoiterBendingStrain`, `linKoiterBendingStrain_isSymm`,
  `linKoiterBendingStrain_add`, `linKoiterBendingStrain_smul`, `koiterShellEnergy`,
  `koiterShellEnergy_eq_shellEnergy`, `koiterShellEnergy_nonneg`, `koiterShellEnergy_bounds`.
- **Normal variation & Koiter bending linearization**: `hasDerivAt_unitNormal_zero`,
  `hasDerivAt_nonlinKoiterBendingStrain_zero`.
- **Covariant tensor representations**: `linKoiterMetricChange_eq_covariant`,
  `linKoiterBendingStrain_eq_covariant`.
- **Compiled-source discrepancy counterexamples**: `erratum_eq5_bottom_left_sign`,
  `ellipticParaboloidParam`, `paperFormRBendingStrain`,
  `paperFormRBendingStrain_sub_linKoiterBendingStrain`, `erratum_formR_index_swap`.

## Source correspondence

- `linear-models.tex` (`arXiv:2208.04574v1`, CC0 1.0):
  `\eqref{eq5}` (line 505) and Appendix A (lines 1543–1598,
  `\eqref{Ap7matrix1}`–`\eqref{formR}`).

## Formalization Notes

- `\eqref{eq5}` (line 505): bottom-left block writes `+\mathcal{T}\,\mathrm{L}_{y_0}^2` inside
  `-[\nabla\Theta]^{-T}(\cdots)[\nabla\Theta]^{-1}` instead of `-\mathcal{T}\,\mathrm{L}_{y_0}^2`
  (`erratum_eq5_bottom_left_sign`).
- `\eqref{equ12}` (line 1562) prints `a^\alpha` inside the matrix entry; omitting the stray
  3-vector gives the scalar entry matching `hasDerivAt_nonlinKoiterBendingStrain_zero`.
- `\eqref{formR}` (line 1595) writes `-\sum_{\tau=1,2}\Gamma_{\alpha\tau}^\gamma v_\gamma` in
  place of `-\sum_{\tau=1,2}\Gamma_{\alpha\gamma}^\tau v_\tau` (`erratum_formR_index_swap`).
-/

public section

noncomputable section

namespace Papers.arxiv_2208_04574

open Matrix PaperLib
open scoped ContDiff Matrix Matrix.Norms.Frobenius InnerProductSpace Topology

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Local Calculus Helpers -/

section Helpers

private def transposeCLM (m n : ℕ) :
    Matrix (Fin m) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin m) ℝ :=
  LinearMap.mkContinuous
    { toFun := Matrix.transpose
      map_add' := fun A B ↦ Matrix.transpose_add A B
      map_smul' := fun c A ↦ Matrix.transpose_smul c A }
    1
    fun A ↦ by
      change ‖Aᵀ‖ ≤ 1 * ‖A‖
      rw [one_mul, Matrix.frobenius_norm_transpose]

private def matMulBL (l m n : ℕ) :
    Matrix (Fin l) (Fin m) ℝ →L[ℝ] Matrix (Fin m) (Fin n) ℝ →L[ℝ] Matrix (Fin l) (Fin n) ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun A ↦
        { toFun := fun B ↦ A * B
          map_add' := fun B₁ B₂ ↦ Matrix.mul_add A B₁ B₂
          map_smul' := fun c B ↦ Matrix.mul_smul A c B }
      map_add' := fun A₁ A₂ ↦ by ext B i j; simp [Matrix.add_mul]
      map_smul' := fun c A ↦ by ext B i j; simp [Matrix.smul_mul] }
    1
    fun A B ↦ by
      change ‖A * B‖ ≤ 1 * ‖A‖ * ‖B‖
      rw [one_mul]
      exact Matrix.frobenius_norm_mul A B

private def crossBL : ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ³ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)
          map_add' := fun v w ↦ by ext k; fin_cases k <;> simp [cross_apply] <;> ring
          map_smul' := fun c v ↦ by ext k; fin_cases k <;> simp [cross_apply] }
      map_add' := fun u₁ u₂ ↦ by ext v k; fin_cases k <;> simp [cross_apply]
      map_smul' := fun c u ↦ by ext v k; fin_cases k <;> simp [cross_apply] }
    1
    fun u v ↦ by
      have hsq : ‖WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
          cross_dot_cross]
        have hu : WithLp.ofLp u ⬝ᵥ WithLp.ofLp u = ‖u‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        have hv : WithLp.ofLp v ⬝ᵥ WithLp.ofLp v = ‖v‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        have hvu : WithLp.ofLp v ⬝ᵥ WithLp.ofLp u = WithLp.ofLp u ⬝ᵥ WithLp.ofLp v :=
          dotProduct_comm _ _
        rw [hu, hv, hvu]
        nlinarith [sq_nonneg (WithLp.ofLp u ⬝ᵥ WithLp.ofLp v)]
      have hle : ‖WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)‖ ≤ ‖u‖ * ‖v‖ := by
        nlinarith [norm_nonneg (WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)),
          mul_nonneg (norm_nonneg u) (norm_nonneg v)]
      change ‖WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)‖ ≤ 1 * ‖u‖ * ‖v‖
      rwa [one_mul]

private lemma differentiableAt_paramTangent_pt {f : ℝ² → ℝ³} {x : ℝ²}
    (hf : ContDiffAt ℝ 2 f x) (α : Fin 2) :
    DifferentiableAt ℝ (fun q ↦ ParametricSurface.paramTangent f q α) x := by
  have hfn : (fun q ↦ ParametricSurface.paramTangent f q α) =
      fun q ↦ fderiv ℝ f q (EuclideanSpace.single α 1) :=
    funext fun q ↦ ParametricSurface.paramTangent_def f q α
  rw [hfn]
  exact ((hf.fderiv_right (m := 1) le_rfl).differentiableAt (by norm_num)).clm_apply
    (differentiableAt_const _)

private lemma hasDerivAt_paramTangent_add_smul {y₀ v : ℝ² → ℝ³} {x : ℝ²}
    (hy0 : DifferentiableAt ℝ y₀ x) (hv : DifferentiableAt ℝ v x) (α : Fin 2) :
    HasDerivAt (fun t : ℝ ↦ ParametricSurface.paramTangent (fun q ↦ y₀ q + t • v q) x α)
      (ParametricSurface.paramTangent v x α) 0 := by
  have hfun : (fun t : ℝ ↦ ParametricSurface.paramTangent (fun q ↦ y₀ q + t • v q) x α) =
      fun t ↦ ParametricSurface.paramTangent y₀ x α +
        t • ParametricSurface.paramTangent v x α := by
    funext t
    have hfd : HasFDerivAt (fun q ↦ y₀ q + t • v q) (fderiv ℝ y₀ x + t • fderiv ℝ v x) x :=
      hy0.hasFDerivAt.fun_add (hv.hasFDerivAt.const_smul t)
    rw [ParametricSurface.paramTangent_def, hfd.fderiv]
    rfl
  rw [hfun]
  exact (((hasDerivAt_id (0 : ℝ)).smul_const (ParametricSurface.paramTangent v x α)).const_add
    (ParametricSurface.paramTangent y₀ x α)).congr_deriv (one_smul ℝ _)

end Helpers

/-! ### 2. Appendix A: Linearized Koiter Model and Normal Variation -/

section AppendixAKoiter

/-- Classical linearized Koiter bending strain tensor `\mathcal{R}_{\mathrm{Koiter}}^{\mathrm{lin}}`
(`\eqref{equ12}`, with the stray 3-vector factor omitted). -/
def linKoiterBendingStrain (y₀ v : ℝ² → ℝ³) (x : ℝ²) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun α β ↦
    inner ℝ (ParametricSurface.unitNormal y₀ x)
      (ParametricSurface.paramSecondDeriv v x α β -
        ∑ γ : Fin 2, ParametricSurface.christoffelSecond y₀ x γ α β •
          ParametricSurface.paramTangent v x γ)

theorem linKoiterBendingStrain_def (y₀ v : ℝ² → ℝ³) (x : ℝ²) :
    linKoiterBendingStrain y₀ v x = Matrix.of fun α β ↦
      inner ℝ (ParametricSurface.unitNormal y₀ x)
        (ParametricSurface.paramSecondDeriv v x α β -
          ∑ γ : Fin 2, ParametricSurface.christoffelSecond y₀ x γ α β •
            ParametricSurface.paramTangent v x γ) := by rfl

@[simp, grind =]
theorem linKoiterBendingStrain_apply (y₀ v : ℝ² → ℝ³) (x : ℝ²) (α β : Fin 2) :
    linKoiterBendingStrain y₀ v x α β =
      inner ℝ (ParametricSurface.unitNormal y₀ x)
        (ParametricSurface.paramSecondDeriv v x α β -
          ∑ γ : Fin 2, ParametricSurface.christoffelSecond y₀ x γ α β •
            ParametricSurface.paramTangent v x γ) := by rfl

/-- At `C²` points of `y₀` and `v`, `linKoiterBendingStrain y₀ v x` is symmetric. -/
theorem linKoiterBendingStrain_isSymm {y₀ v : ℝ² → ℝ³} {x : ℝ²}
    (hy0 : ContDiffAt ℝ 2 y₀ x) (hv : ContDiffAt ℝ 2 v x) :
    (linKoiterBendingStrain y₀ v x).IsSymm := by
  ext α β
  simp only [Matrix.transpose_apply, linKoiterBendingStrain_apply,
    ParametricSurface.paramSecondDeriv_comm hv β α,
    ParametricSurface.christoffelSecond_comm hy0 _ β α]

private lemma paramSecondDeriv_add_smul {v₁ v₂ : ℝ² → ℝ³} {x : ℝ²}
    (hv₁ : ContDiffAt ℝ 2 v₁ x) (hv₂ : ContDiffAt ℝ 2 v₂ x) (c : ℝ) (α β : Fin 2) :
    ParametricSurface.paramSecondDeriv (fun q ↦ v₁ q + c • v₂ q) x α β =
      ParametricSurface.paramSecondDeriv v₁ x α β +
        c • ParametricSurface.paramSecondDeriv v₂ x α β := by
  have hv₁_ev : ∀ᶠ q in 𝓝 x, DifferentiableAt ℝ v₁ q :=
    (hv₁.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num)
  have hv₂_ev : ∀ᶠ q in 𝓝 x, DifferentiableAt ℝ v₂ q :=
    (hv₂.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num)
  have hev : (fun q ↦ ParametricSurface.paramTangent (fun r ↦ v₁ r + c • v₂ r) q β) =ᶠ[𝓝 x]
      fun q ↦ ParametricSurface.paramTangent v₁ q β +
        c • ParametricSurface.paramTangent v₂ q β := by
    filter_upwards [hv₁_ev, hv₂_ev] with q h1 h2
    have hfd : HasFDerivAt (fun r ↦ v₁ r + c • v₂ r) (fderiv ℝ v₁ q + c • fderiv ℝ v₂ q) q :=
      h1.hasFDerivAt.fun_add (h2.hasFDerivAt.const_smul c)
    rw [ParametricSurface.paramTangent_def, hfd.fderiv]
    rfl
  have hd1 := differentiableAt_paramTangent_pt hv₁ β
  have hd2 := differentiableAt_paramTangent_pt hv₂ β
  have hfd_sum : HasFDerivAt (fun q ↦ ParametricSurface.paramTangent v₁ q β +
      c • ParametricSurface.paramTangent v₂ q β)
      (fderiv ℝ (fun q ↦ ParametricSurface.paramTangent v₁ q β) x +
        c • fderiv ℝ (fun q ↦ ParametricSurface.paramTangent v₂ q β) x) x :=
    hd1.hasFDerivAt.fun_add (hd2.hasFDerivAt.const_smul c)
  rw [ParametricSurface.paramSecondDeriv_def, hev.fderiv_eq, hfd_sum.fderiv]
  rfl

/-- Additivity of `linKoiterBendingStrain` in `v` for `C²` fields. -/
theorem linKoiterBendingStrain_add {y₀ v₁ v₂ : ℝ² → ℝ³} {x : ℝ²}
    (hv₁ : ContDiffAt ℝ 2 v₁ x) (hv₂ : ContDiffAt ℝ 2 v₂ x) :
    linKoiterBendingStrain y₀ (fun q ↦ v₁ q + v₂ q) x =
      linKoiterBendingStrain y₀ v₁ x + linKoiterBendingStrain y₀ v₂ x := by
  have hd₁ : DifferentiableAt ℝ v₁ x := hv₁.differentiableAt (by norm_num)
  have hd₂ : DifferentiableAt ℝ v₂ x := hv₂.differentiableAt (by norm_num)
  ext α β
  simp only [Matrix.add_apply, linKoiterBendingStrain_apply]
  have h2 := paramSecondDeriv_add_smul hv₁ hv₂ 1 α β
  simp only [one_smul] at h2
  have h1 : ∀ γ : Fin 2, ParametricSurface.paramTangent (fun q ↦ v₁ q + v₂ q) x γ =
      ParametricSurface.paramTangent v₁ x γ + ParametricSurface.paramTangent v₂ x γ := by
    intro γ
    have hfd := (hd₁.hasFDerivAt.fun_add hd₂.hasFDerivAt).fderiv
    simp [ParametricSurface.paramTangent_def, hfd]
  rw [h2]
  simp only [h1, smul_add, Finset.sum_add_distrib, inner_sub_right, inner_add_right]
  ring

/-- Scalar homogeneity of `linKoiterBendingStrain` in `v` for `C²` fields. -/
theorem linKoiterBendingStrain_smul {y₀ v : ℝ² → ℝ³} {x : ℝ²}
    (hv : ContDiffAt ℝ 2 v x) (c : ℝ) :
    linKoiterBendingStrain y₀ (fun q ↦ c • v q) x = c • linKoiterBendingStrain y₀ v x := by
  have hd : DifferentiableAt ℝ v x := hv.differentiableAt (by norm_num)
  ext α β
  simp only [Matrix.smul_apply, smul_eq_mul, linKoiterBendingStrain_apply]
  have h2 := paramSecondDeriv_add_smul (v₁ := fun _ ↦ 0) contDiffAt_const hv c α β
  have h0_2 : ParametricSurface.paramSecondDeriv (fun _ : ℝ² ↦ (0 : ℝ³)) x α β = 0 := by
    simp [ParametricSurface.paramSecondDeriv_def, ParametricSurface.paramTangent_def]
  simp only [zero_add, h0_2] at h2
  have h1 : ∀ γ : Fin 2, ParametricSurface.paramTangent (fun q ↦ c • v q) x γ =
      c • ParametricSurface.paramTangent v x γ := by
    intro γ
    have hfd : HasFDerivAt (fun q ↦ c • v q) (c • fderiv ℝ v x) x :=
      hd.hasFDerivAt.const_smul c
    rw [ParametricSurface.paramTangent_def, hfd.fderiv]
    rfl
  rw [h2]
  simp only [h1, smul_comm _ c, ← Finset.smul_sum, ← smul_sub, real_inner_smul_right]

/-- Classical linear (first) Koiter shell membrane-bending energy density (`\eqref{Ap7matrix1}`). -/
def koiterShellEnergy (y₀ : ℝ² → ℝ³) (μ lam h : ℝ) (v : ℝ² → ℝ³) (x : ℝ²) : ℝ :=
  let invT := (gradTheta0 y₀ x)⁻¹
  let gLift := invTᵀ *
    liftFlat (linKoiterMetricChange (gradSurfaceMat y₀ x) (gradSurfaceMat v x)) * invT
  let rLift := invTᵀ * liftFlat (linKoiterBendingStrain y₀ v x) * invT
  h * shellInftyEnergy μ lam gLift + (h ^ 3 / 12) * shellInftyEnergy μ lam rLift

theorem koiterShellEnergy_def (y₀ : ℝ² → ℝ³) (μ lam h : ℝ) (v : ℝ² → ℝ³) (x : ℝ²) :
    koiterShellEnergy y₀ μ lam h v x =
      let invT := (gradTheta0 y₀ x)⁻¹
      let gLift := invTᵀ *
        liftFlat (linKoiterMetricChange (gradSurfaceMat y₀ x) (gradSurfaceMat v x)) * invT
      let rLift := invTᵀ * liftFlat (linKoiterBendingStrain y₀ v x) * invT
      h * shellInftyEnergy μ lam gLift + (h ^ 3 / 12) * shellInftyEnergy μ lam rLift := by rfl

private lemma conj_liftFlat_isSymm {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsSymm)
    (T : Matrix (Fin 3) (Fin 3) ℝ) :
    (Tᵀ * liftFlat M * T).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    transpose_liftFlat, hM.eq, Matrix.mul_assoc]

private lemma shellInftyEnergy_eq_shellEnergy_of_isSymm {μ lam μc : ℝ}
    {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.IsSymm) :
    shellInftyEnergy μ lam S = shellEnergy μ lam μc S := by
  rw [shellEnergy_eq_infty_add_skew, Matrix.infinitesimalStrain_eq_self_of_isSymm hS,
    Matrix.infinitesimalRotation_eq_zero_of_isSymm hS, norm_zero, sq, mul_zero, mul_zero, add_zero]

/-- At `C²` points of `y₀` and `v`, `koiterShellEnergy` agrees with the `shellEnergy` expression
for any Cosserat couple modulus `μc` because both lifted strain tensors are symmetric. -/
theorem koiterShellEnergy_eq_shellEnergy {y₀ v : ℝ² → ℝ³} {x : ℝ²}
    (hy0 : ContDiffAt ℝ 2 y₀ x) (hv : ContDiffAt ℝ 2 v x) (μ lam μc h : ℝ) :
    koiterShellEnergy y₀ μ lam h v x =
      let invT := (gradTheta0 y₀ x)⁻¹
      let gLift := invTᵀ *
        liftFlat (linKoiterMetricChange (gradSurfaceMat y₀ x) (gradSurfaceMat v x)) * invT
      let rLift := invTᵀ * liftFlat (linKoiterBendingStrain y₀ v x) * invT
      h * shellEnergy μ lam μc gLift + (h ^ 3 / 12) * shellEnergy μ lam μc rLift := by
  dsimp only
  rw [koiterShellEnergy_def]
  dsimp only
  have hg : (linKoiterMetricChange (gradSurfaceMat y₀ x) (gradSurfaceMat v x)).IsSymm := by
    rw [linKoiterMetricChange_def]
    exact Matrix.isSymm_infinitesimalStrain _
  have hr : (linKoiterBendingStrain y₀ v x).IsSymm := linKoiterBendingStrain_isSymm hy0 hv
  rw [shellInftyEnergy_eq_shellEnergy_of_isSymm (conj_liftFlat_isSymm hg _),
    shellInftyEnergy_eq_shellEnergy_of_isSymm (conj_liftFlat_isSymm hr _)]

private lemma shellInftyEnergy_nonneg {μ lam : ℝ} (hμ : 0 ≤ μ) (hlm : 0 ≤ 2 * lam + μ)
    (S : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ shellInftyEnergy μ lam S := by
  have hden : 0 ≤ lam + 2 * μ := by linarith
  rcases eq_or_lt_of_le hden with h0 | hpos
  · rw [shellInftyEnergy_def, ← h0, div_zero, zero_mul, add_zero]; positivity
  · have heig : 0 ≤ shellInftyMinEig μ lam := by
      rw [shellInftyMinEig_def]
      exact le_min hμ (div_nonneg (mul_nonneg (mul_nonneg two_pos.le hμ) hlm) hpos.le)
    exact (mul_nonneg heig (sq_nonneg ‖S‖)).trans (shellInftyEnergy_bounds hpos.ne' S).1

/-- Nonnegativity of `koiterShellEnergy` under `0 ≤ h`, `0 ≤ μ`, and `0 ≤ 2 * lam + μ`. -/
theorem koiterShellEnergy_nonneg {μ lam h : ℝ} (hμ : 0 ≤ μ) (hlm : 0 ≤ 2 * lam + μ)
    (hh : 0 ≤ h) (y₀ v : ℝ² → ℝ³) (x : ℝ²) : 0 ≤ koiterShellEnergy y₀ μ lam h v x := by
  rw [koiterShellEnergy_def]
  exact add_nonneg (mul_nonneg hh (shellInftyEnergy_nonneg hμ hlm _))
    (mul_nonneg (by positivity) (shellInftyEnergy_nonneg hμ hlm _))

/-- Two-sided spectral bounds for `koiterShellEnergy` in terms of the lifted Koiter tensors. -/
theorem koiterShellEnergy_bounds {μ lam h : ℝ} (hden : lam + 2 * μ ≠ 0) (hh : 0 ≤ h)
    (y₀ v : ℝ² → ℝ³) (x : ℝ²) :
    let invT := (gradTheta0 y₀ x)⁻¹
    let gLift := invTᵀ *
      liftFlat (linKoiterMetricChange (gradSurfaceMat y₀ x) (gradSurfaceMat v x)) * invT
    let rLift := invTᵀ * liftFlat (linKoiterBendingStrain y₀ v x) * invT
    h * shellInftyMinEig μ lam * ‖gLift‖ ^ 2 +
        (h ^ 3 / 12) * shellInftyMinEig μ lam * ‖rLift‖ ^ 2 ≤
      koiterShellEnergy y₀ μ lam h v x ∧
    koiterShellEnergy y₀ μ lam h v x ≤
      h * shellInftyMaxEig μ lam * ‖gLift‖ ^ 2 +
        (h ^ 3 / 12) * shellInftyMaxEig μ lam * ‖rLift‖ ^ 2 := by
  dsimp only
  rw [koiterShellEnergy_def]
  have hg := shellInftyEnergy_bounds hden
    ((gradTheta0 y₀ x)⁻¹ᵀ *
      liftFlat (linKoiterMetricChange (gradSurfaceMat y₀ x) (gradSurfaceMat v x)) *
      (gradTheta0 y₀ x)⁻¹)
  have hr := shellInftyEnergy_bounds hden
    ((gradTheta0 y₀ x)⁻¹ᵀ * liftFlat (linKoiterBendingStrain y₀ v x) * (gradTheta0 y₀ x)⁻¹)
  have h3 : (0 : ℝ) ≤ h ^ 3 / 12 := by positivity
  refine ⟨?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left hg.1 hh, mul_le_mul_of_nonneg_left hr.1 h3]
  · linarith [mul_le_mul_of_nonneg_left hg.2 hh, mul_le_mul_of_nonneg_left hr.2 h3]

private lemma det_fin_two_deriv_identity (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (A.adjugate * B).trace =
      B 0 0 * A 1 1 + A 0 0 * B 1 1 - (B 0 1 * A 1 0 + A 0 1 * B 1 0) := by
  rw [Matrix.adjugate_fin_two, Matrix.trace, Fin.sum_univ_two]
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  ring

/-- Linearization of the deformed unit normal `t ↦ unitNormal (y₀ + t • v) x` at `t = 0`
(Appendix A normal variation). -/
theorem hasDerivAt_unitNormal_zero {y₀ v : ℝ² → ℝ³} {x : ℝ²}
    (hy0 : DifferentiableAt ℝ y₀ x) (hv : DifferentiableAt ℝ v x)
    (hnc : ParametricSurface.normalCross y₀ x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ ParametricSurface.unitNormal (fun q ↦ y₀ q + t • v q) x)
      ((ParametricSurface.areaElement y₀ x)⁻¹ • WithLp.toLp 2
          (WithLp.ofLp (ParametricSurface.paramTangent y₀ x 0) ⨯₃
              WithLp.ofLp (ParametricSurface.paramTangent v x 1) +
            WithLp.ofLp (ParametricSurface.paramTangent v x 0) ⨯₃
              WithLp.ofLp (ParametricSurface.paramTangent y₀ x 1)) -
        (ParametricSurface.invFirstFundForm y₀ x *
          linKoiterMetricChange (gradSurfaceMat y₀ x) (gradSurfaceMat v x)).trace •
          ParametricSurface.unitNormal y₀ x) 0 := by
  let m_t : ℝ → ℝ² → ℝ³ := fun t q ↦ y₀ q + t • v q
  have hT := hasDerivAt_paramTangent_add_smul hy0 hv
  let nc' : ℝ³ := WithLp.toLp 2
    (WithLp.ofLp (ParametricSurface.paramTangent y₀ x 0) ⨯₃
        WithLp.ofLp (ParametricSurface.paramTangent v x 1) +
      WithLp.ofLp (ParametricSurface.paramTangent v x 0) ⨯₃
        WithLp.ofLp (ParametricSurface.paramTangent y₀ x 1))
  have hcross : HasDerivAt (fun t : ℝ ↦ ParametricSurface.normalCross (m_t t) x) nc' 0 := by
    have hbl := crossBL.hasDerivAt_of_bilinear (fun _ ↦ hT 0) (fun _ ↦ hT 1)
    have hfn : (fun t ↦ crossBL (ParametricSurface.paramTangent (m_t t) x 0)
        (ParametricSurface.paramTangent (m_t t) x 1)) =
        fun t ↦ ParametricSurface.normalCross (m_t t) x :=
      funext fun t ↦ (ParametricSurface.normalCross_def (m_t t) x).symm
    rw [hfn] at hbl
    refine hbl.congr_deriv ?_
    change crossBL (ParametricSurface.paramTangent (m_t 0) x 0)
        (ParametricSurface.paramTangent v x 1) +
      crossBL (ParametricSurface.paramTangent v x 0)
        (ParametricSurface.paramTangent (m_t 0) x 1) = nc'
    simp [crossBL, nc', m_t]
  let I' : Matrix (Fin 2) (Fin 2) ℝ :=
    (gradSurfaceMat v x)ᵀ * gradSurfaceMat y₀ x + (gradSurfaceMat y₀ x)ᵀ * gradSurfaceMat v x
  have hI : HasDerivAt (fun t : ℝ ↦ ParametricSurface.firstFundForm (m_t t) x) I' 0 := by
    have hfn : (fun t : ℝ ↦ ParametricSurface.firstFundForm (m_t t) x) =
        fun t ↦ (gradSurfaceMat (m_t t) x)ᵀ * gradSurfaceMat (m_t t) x :=
      funext fun t ↦ (transpose_gradSurfaceMat_mul_gradSurfaceMat (m_t t) x).symm
    rw [hfn]
    have hm := hasDerivAt_gradSurfaceMat_add_smul_zero hy0 hv
    have hmT : HasDerivAt (fun t : ℝ ↦ (gradSurfaceMat (m_t t) x)ᵀ) (gradSurfaceMat v x)ᵀ 0 :=
      (transposeCLM 3 2).hasFDerivAt.comp_hasDerivAt 0 hm
    have hmul := (matMulBL 2 3 2).hasDerivAt_of_bilinear (fun _ ↦ hmT) (fun _ ↦ hm)
    refine hmul.congr_deriv ?_
    change (gradSurfaceMat (m_t 0) x)ᵀ * gradSurfaceMat v x +
        (gradSurfaceMat v x)ᵀ * gradSurfaceMat (m_t 0) x = I'
    simp [m_t, I', add_comm]
  have hI_entry : ∀ i j : Fin 2,
      HasDerivAt (fun t : ℝ ↦ ParametricSurface.firstFundForm (m_t t) x i j) (I' i j) 0 :=
    hasDerivAt_matrix_frobenius_iff_entrywise.mp hI
  let tr : ℝ := (ParametricSurface.invFirstFundForm y₀ x *
    linKoiterMetricChange (gradSurfaceMat y₀ x) (gradSurfaceMat v x)).trace
  have hI'_eq : I' = (2 : ℝ) •
      linKoiterMetricChange (gradSurfaceMat y₀ x) (gradSurfaceMat v x) := by
    rw [linKoiterMetricChange_def, Matrix.infinitesimalStrain_def, Matrix.transpose_mul,
      Matrix.transpose_transpose]
    ext i j
    simp only [I', Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  have hdet : HasDerivAt (fun t : ℝ ↦ (ParametricSurface.firstFundForm (m_t t) x).det)
      (2 * (ParametricSurface.firstFundForm y₀ x).det * tr) 0 := by
    have hfn : (fun t : ℝ ↦ (ParametricSurface.firstFundForm (m_t t) x).det) =
        fun t ↦ ParametricSurface.firstFundForm (m_t t) x 0 0 *
            ParametricSurface.firstFundForm (m_t t) x 1 1 -
          ParametricSurface.firstFundForm (m_t t) x 0 1 *
            ParametricSurface.firstFundForm (m_t t) x 1 0 :=
      funext fun t ↦ Matrix.det_fin_two _
    rw [hfn]
    have hd := ((hI_entry 0 0).mul (hI_entry 1 1)).sub ((hI_entry 0 1).mul (hI_entry 1 0))
    refine hd.congr_deriv ?_
    have hdet_ne : (ParametricSurface.firstFundForm y₀ x).det ≠ 0 :=
      ((ParametricSurface.firstFundForm_det_pos_iff y₀ x).mpr hnc).ne'
    have hadj : (ParametricSurface.firstFundForm y₀ x).det * tr =
        ((ParametricSurface.firstFundForm y₀ x).adjugate *
          linKoiterMetricChange (gradSurfaceMat y₀ x) (gradSurfaceMat v x)).trace := by
      dsimp only [tr]
      rw [ParametricSurface.invFirstFundForm_def, Matrix.inv_def, Ring.inverse_eq_inv,
        Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ hdet_ne, one_mul]
    rw [mul_assoc, hadj, det_fin_two_deriv_identity]
    simp only [m_t, zero_smul, add_zero, hI'_eq, Matrix.smul_apply, smul_eq_mul]
    ring
  have hm0 : m_t 0 = y₀ := by funext q; simp [m_t]
  have hdet_pos : 0 < (ParametricSurface.firstFundForm y₀ x).det :=
    (ParametricSurface.firstFundForm_det_pos_iff y₀ x).mpr hnc
  have harea_ne : ParametricSurface.areaElement y₀ x ≠ 0 :=
    (ParametricSurface.areaElement_ne_zero_iff y₀ x).mpr hnc
  have hnorm : HasDerivAt (fun t : ℝ ↦ ‖ParametricSurface.normalCross (m_t t) x‖)
      (ParametricSurface.areaElement y₀ x * tr) 0 := by
    have hfn : (fun t : ℝ ↦ ‖ParametricSurface.normalCross (m_t t) x‖) =
        fun t ↦ √((ParametricSurface.firstFundForm (m_t t) x).det) :=
      funext fun t ↦ ParametricSurface.norm_normalCross_eq_sqrt_det (m_t t) x
    rw [hfn]
    have hs := (Real.hasDerivAt_sqrt (by rw [hm0]; exact hdet_pos.ne')).comp 0 hdet
    refine hs.congr_deriv ?_
    rw [hm0, ← ParametricSurface.areaElement_sq y₀ x,
      Real.sqrt_sq (ParametricSurface.areaElement_nonneg y₀ x)]
    field_simp [harea_ne]
  have hinv := hnorm.fun_inv (by
    rw [hm0, ← ParametricSurface.areaElement_eq_norm_normalCross]
    exact harea_ne)
  have hprod := hinv.fun_smul hcross
  have hfn_unit : (fun t : ℝ ↦ ‖ParametricSurface.normalCross (m_t t) x‖⁻¹ •
        ParametricSurface.normalCross (m_t t) x) =
      fun t ↦ ParametricSurface.unitNormal (m_t t) x :=
    funext fun t ↦ (ParametricSurface.unitNormal_def (m_t t) x).symm
  rw [hfn_unit] at hprod
  refine hprod.congr_deriv ?_
  rw [hm0, ← ParametricSurface.areaElement_eq_norm_normalCross, ParametricSurface.unitNormal_def,
    ← ParametricSurface.areaElement_eq_norm_normalCross]
  ext k
  dsimp only [nc', tr]
  simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [harea_ne]
  ring

/-- Exact linearization of the nonlinear Koiter bending strain tensor `\eqref{equ12}` at `t = 0`.
-/
theorem hasDerivAt_nonlinKoiterBendingStrain_zero {y₀ v : ℝ² → ℝ³} {x : ℝ²}
    (hy0 : ContDiffAt ℝ 2 y₀ x) (hv : ContDiffAt ℝ 2 v x)
    (hnc : ParametricSurface.normalCross y₀ x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ nonlinKoiterBendingStrain y₀ (fun q ↦ y₀ q + t • v q) x)
      (linKoiterBendingStrain y₀ v x) 0 := by
  let m_t : ℝ → ℝ² → ℝ³ := fun t q ↦ y₀ q + t • v q
  have hy0_d : DifferentiableAt ℝ y₀ x := hy0.differentiableAt (by norm_num)
  have hv_d : DifferentiableAt ℝ v x := hv.differentiableAt (by norm_num)
  have hT := hasDerivAt_paramTangent_add_smul hy0_d hv_d
  have hnc_cont : ContinuousAt (fun t : ℝ ↦ ParametricSurface.normalCross (m_t t) x) 0 := by
    have hfn : (fun t : ℝ ↦ ParametricSurface.normalCross (m_t t) x) =
        fun t ↦ crossBL (ParametricSurface.paramTangent (m_t t) x 0)
          (ParametricSurface.paramTangent (m_t t) x 1) :=
      funext fun t ↦ (ParametricSurface.normalCross_def (m_t t) x).symm
    rw [hfn]
    exact (crossBL.hasDerivAt_of_bilinear (fun _ ↦ hT 0) (fun _ ↦ hT 1)).continuousAt
  have hev_nc : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ParametricSurface.normalCross (m_t t) x ≠ 0 :=
    hnc_cont.eventually_ne (by simpa [m_t] using hnc)
  have hev_eq : (fun t : ℝ ↦ nonlinKoiterBendingStrain y₀ (m_t t) x) =ᶠ[𝓝 0]
      fun t ↦ ParametricSurface.secondFundFormMat (m_t t) x -
        ParametricSurface.secondFundFormMat y₀ x :=
    hev_nc.mono fun t ht ↦ by
      have hm_c2 : ContDiffAt ℝ 2 (m_t t) x := by
        convert hy0.add ((contDiffAt_const (c := t)).smul hv) using 1
      exact nonlinKoiterBendingStrain_eq_sub_secondFundFormMat hm_c2 ht
  have hm0 : m_t 0 = y₀ := by funext q; simp [m_t]
  have hN := hasDerivAt_unitNormal_zero hy0_d hv_d hnc
  set N' := (ParametricSurface.areaElement y₀ x)⁻¹ • WithLp.toLp 2
      (WithLp.ofLp (ParametricSurface.paramTangent y₀ x 0) ⨯₃
          WithLp.ofLp (ParametricSurface.paramTangent v x 1) +
        WithLp.ofLp (ParametricSurface.paramTangent v x 0) ⨯₃
          WithLp.ofLp (ParametricSurface.paramTangent y₀ x 1)) -
    (ParametricSurface.invFirstFundForm y₀ x *
      linKoiterMetricChange (gradSurfaceMat y₀ x) (gradSurfaceMat v x)).trace •
      ParametricSurface.unitNormal y₀ x
  have hN_self : inner ℝ (ParametricSurface.unitNormal y₀ x) N' = 0 := by
    have hev_one : (fun t : ℝ ↦ inner ℝ (ParametricSurface.unitNormal (m_t t) x)
        (ParametricSurface.unitNormal (m_t t) x)) =ᶠ[𝓝 0] fun _ ↦ (1 : ℝ) :=
      hev_nc.mono fun t ht ↦ ParametricSurface.inner_self_unitNormal_of_ne_zero ht
    have h0 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hev_one
    have hd := (hN.inner ℝ hN).unique h0
    change inner ℝ (ParametricSurface.unitNormal (m_t 0) x) N' +
        inner ℝ N' (ParametricSurface.unitNormal (m_t 0) x) = 0 at hd
    rw [hm0, real_inner_comm (ParametricSurface.unitNormal y₀ x) N'] at hd
    linarith
  have hN_tang : ∀ γ : Fin 2, inner ℝ (ParametricSurface.paramTangent y₀ x γ) N' =
      -inner ℝ (ParametricSurface.paramTangent v x γ) (ParametricSurface.unitNormal y₀ x) := by
    intro γ
    have hzero : (fun t : ℝ ↦ inner ℝ (ParametricSurface.paramTangent (m_t t) x γ)
        (ParametricSurface.unitNormal (m_t t) x)) = fun _ ↦ (0 : ℝ) :=
      funext fun t ↦ ParametricSurface.inner_paramTangent_unitNormal (m_t t) x γ
    have hd := ((hT γ).inner ℝ hN).unique (hzero ▸ hasDerivAt_const (0 : ℝ) (0 : ℝ))
    change inner ℝ (ParametricSurface.paramTangent (m_t 0) x γ) N' +
        inner ℝ (ParametricSurface.paramTangent v x γ)
          (ParametricSurface.unitNormal (m_t 0) x) = 0 at hd
    rw [hm0] at hd
    linarith
  have hentry : ∀ α β : Fin 2,
      HasDerivAt (fun t : ℝ ↦ (ParametricSurface.secondFundFormMat (m_t t) x -
          ParametricSurface.secondFundFormMat y₀ x) α β)
        (linKoiterBendingStrain y₀ v x α β) 0 := by
    intro α β
    have h2 : HasDerivAt (fun t : ℝ ↦ ParametricSurface.paramSecondDeriv (m_t t) x α β)
        (ParametricSurface.paramSecondDeriv v x α β) 0 := by
      have hfun : (fun t : ℝ ↦ ParametricSurface.paramSecondDeriv (m_t t) x α β) =
          fun t ↦ ParametricSurface.paramSecondDeriv y₀ x α β +
            t • ParametricSurface.paramSecondDeriv v x α β :=
        funext fun t ↦ paramSecondDeriv_add_smul hy0 hv t α β
      rw [hfun]
      exact (((hasDerivAt_id (0 : ℝ)).smul_const
        (ParametricSurface.paramSecondDeriv v x α β)).const_add
        (ParametricSurface.paramSecondDeriv y₀ x α β)).congr_deriv (one_smul ℝ _)
    have hd := (h2.inner ℝ hN).sub_const (ParametricSurface.secondFundFormMat y₀ x α β)
    refine hd.congr_deriv ?_
    change inner ℝ (ParametricSurface.paramSecondDeriv (m_t 0) x α β) N' +
        inner ℝ (ParametricSurface.paramSecondDeriv v x α β)
          (ParametricSurface.unitNormal (m_t 0) x) = _
    rw [hm0]
    simp only [linKoiterBendingStrain_apply, inner_sub_right, inner_sum, real_inner_smul_right]
    rw [ParametricSurface.paramSecondDeriv_eq_sum_christoffel_add_secondFundForm hnc α β,
      inner_add_left, sum_inner]
    simp only [real_inner_smul_left, hN_tang, hN_self, mul_zero, add_zero,
      real_inner_comm (ParametricSurface.unitNormal y₀ x)]
    simp_rw [mul_neg]
    rw [Finset.sum_neg_distrib]
    ring
  exact (hasDerivAt_matrix_frobenius_iff_entrywise.mpr hentry).congr_of_eventuallyEq hev_eq

end AppendixAKoiter

/-! ### 3. Covariant Forms `\eqref{formK}` and `\eqref{formR}` -/

section CovariantRepresentations

private lemma differentiableAt_normalCross_local {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hy0 : ContDiffAt ℝ 2 y₀ x) :
    DifferentiableAt ℝ (ParametricSurface.normalCross y₀) x := by
  have hfn : ParametricSurface.normalCross y₀ =
      fun q ↦ crossBL (ParametricSurface.paramTangent y₀ q 0)
        (ParametricSurface.paramTangent y₀ q 1) :=
    funext fun q ↦ (ParametricSurface.normalCross_def y₀ q).symm
  rw [hfn]
  exact (crossBL.differentiableAt.comp x (differentiableAt_paramTangent_pt hy0 0)).clm_apply
    (differentiableAt_paramTangent_pt hy0 1)

private lemma partialDeriv_covariantTan_eq {y₀ v : ℝ² → ℝ³} {x : ℝ²}
    (hy0 : ContDiffAt ℝ 2 y₀ x) (hv : DifferentiableAt ℝ v x)
    (hnc : ParametricSurface.normalCross y₀ x ≠ 0) (α β : Fin 2) :
    Curvilinear.partialDeriv β
        (fun q ↦ (covariantComponents y₀ v q).1 α) x =
      inner ℝ (ParametricSurface.paramTangent v x β)
          (ParametricSurface.paramTangent y₀ x α) +
        (∑ γ : Fin 2, ParametricSurface.christoffelSecond y₀ x γ α β *
          (covariantComponents y₀ v x).1 γ) +
        ParametricSurface.secondFundFormMat y₀ x α β * (covariantComponents y₀ v x).2 := by
  have ht := differentiableAt_paramTangent_pt hy0 α
  rw [Curvilinear.partialDeriv_eq_fderiv]
  have hfn : (fun q ↦ (covariantComponents y₀ v q).1 α) =
      fun q ↦ inner ℝ (v q) (ParametricSurface.paramTangent y₀ q α) :=
    funext fun q ↦ covariantComponents_fst_apply y₀ v q α
  rw [hfn, (hv.hasFDerivAt.inner ℝ ht.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply]
  rw [← ParametricSurface.paramSecondDeriv_def,
    ParametricSurface.paramSecondDeriv_eq_sum_christoffel_add_secondFundForm hnc β α,
    inner_add_right, inner_sum, real_inner_smul_right,
    ← ParametricSurface.paramTangent_def (σ := v)]
  simp only [real_inner_smul_right, ParametricSurface.christoffelSecond_comm hy0 _ β α,
    (ParametricSurface.secondFundFormMat_isSymm hy0).apply β α,
    covariantComponents_fst_apply, covariantComponents_snd]
  ring

/-- Covariant component formula for `linKoiterMetricChange` (`\eqref{formK}`). -/
theorem linKoiterMetricChange_eq_covariant {y₀ v : ℝ² → ℝ³} {x : ℝ²}
    (hy0 : ContDiffAt ℝ 2 y₀ x) (hv : DifferentiableAt ℝ v x)
    (hnc : ParametricSurface.normalCross y₀ x ≠ 0) :
    let vTan : Fin 2 → ℝ² → ℝ := fun α q ↦ (covariantComponents y₀ v q).1 α
    let vNorm : ℝ² → ℝ := fun q ↦ (covariantComponents y₀ v q).2
    linKoiterMetricChange (gradSurfaceMat y₀ x) (gradSurfaceMat v x) =
      Matrix.of fun α β ↦
        (1 / 2 : ℝ) * (Curvilinear.partialDeriv β (vTan α) x +
            Curvilinear.partialDeriv α (vTan β) x) -
          (∑ γ : Fin 2, ParametricSurface.christoffelSecond y₀ x γ α β * vTan γ x) -
          ParametricSurface.secondFundFormMat y₀ x α β * vNorm x := by
  intro vTan vNorm
  ext α β
  rw [linKoiterMetricChange_def, Matrix.infinitesimalStrain_apply, Matrix.of_apply]
  have hent : ∀ a b : Fin 2,
      ((gradSurfaceMat y₀ x)ᵀ * gradSurfaceMat v x) a b =
        inner ℝ (ParametricSurface.paramTangent v x b)
          (ParametricSurface.paramTangent y₀ x a) := fun a b ↦ by
    simp [Matrix.mul_apply, gradSurfaceMat_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct]
  dsimp only [vTan, vNorm]
  rw [hent α β, hent β α,
    partialDeriv_covariantTan_eq hy0 hv hnc α β,
    partialDeriv_covariantTan_eq hy0 hv hnc β α]
  simp only [ParametricSurface.christoffelSecond_comm hy0 _ β α,
    (ParametricSurface.secondFundFormMat_isSymm hy0).apply β α]
  ring

private lemma partialDeriv_covariantNorm_eq {y₀ v : ℝ² → ℝ³} {x : ℝ²}
    (hy0 : ContDiffAt ℝ 2 y₀ x) (hv : DifferentiableAt ℝ v x)
    (hnc : ParametricSurface.normalCross y₀ x ≠ 0) (β : Fin 2) :
    Curvilinear.partialDeriv β (fun q ↦ (covariantComponents y₀ v q).2) x =
      inner ℝ (ParametricSurface.paramTangent v x β) (ParametricSurface.unitNormal y₀ x) -
        ∑ γ : Fin 2, weingartenMap y₀ x γ β * (covariantComponents y₀ v x).1 γ := by
  have hn := differentiableAt_unitNormal hy0 hnc
  rw [Curvilinear.partialDeriv_eq_fderiv]
  have hfn : (fun q ↦ (covariantComponents y₀ v q).2) =
      fun q ↦ inner ℝ (v q) (ParametricSurface.unitNormal y₀ q) :=
    funext fun q ↦ covariantComponents_snd y₀ v q
  rw [hfn, (hv.hasFDerivAt.inner ℝ hn.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply]
  rw [fderiv_unitNormal_eq_sum_weingartenMap hy0 hnc β, ← ParametricSurface.paramTangent_def,
    inner_neg_right, inner_sum]
  simp [real_inner_smul_right, covariantComponents_fst_apply, sub_eq_add_neg]
  ring

private lemma differentiableAt_invFirstFundForm_entry_local {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hy0 : ContDiffAt ℝ 2 y₀ x) (hnc : ParametricSurface.normalCross y₀ x ≠ 0) (i j : Fin 2) :
    DifferentiableAt ℝ (fun q ↦ ParametricSurface.invFirstFundForm y₀ q i j) x := by
  have hI : ∀ a b : Fin 2,
      DifferentiableAt ℝ (fun q ↦ ParametricSurface.firstFundForm y₀ q a b) x :=
    fun a b ↦ (differentiableAt_paramTangent_pt hy0 a).inner ℝ
      (differentiableAt_paramTangent_pt hy0 b)
  have hdet : DifferentiableAt ℝ (fun q ↦ (ParametricSurface.firstFundForm y₀ q).det) x := by
    have hfn : (fun q ↦ (ParametricSurface.firstFundForm y₀ q).det) =
        fun q ↦ ParametricSurface.firstFundForm y₀ q 0 0 *
            ParametricSurface.firstFundForm y₀ q 1 1 -
          ParametricSurface.firstFundForm y₀ q 0 1 *
            ParametricSurface.firstFundForm y₀ q 1 0 :=
      funext fun q ↦ Matrix.det_fin_two _
    rw [hfn]
    exact ((hI 0 0).mul (hI 1 1)).sub ((hI 0 1).mul (hI 1 0))
  have hadj : DifferentiableAt ℝ
      (fun q ↦ (ParametricSurface.firstFundForm y₀ q).adjugate i j) x := by
    fin_cases i <;> fin_cases j <;> simp only [Matrix.adjugate_fin_two, Matrix.of_apply]
    · exact hI 1 1
    · exact (hI 0 1).neg
    · exact (hI 1 0).neg
    · exact hI 0 0
  have hfun : (fun q ↦ ParametricSurface.invFirstFundForm y₀ q i j) =
      fun q ↦ (ParametricSurface.firstFundForm y₀ q).det⁻¹ *
        (ParametricSurface.firstFundForm y₀ q).adjugate i j := by
    funext q
    rw [ParametricSurface.invFirstFundForm_def, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
      Ring.inverse_eq_inv]
  rw [hfun]
  exact (hdet.fun_inv ((ParametricSurface.firstFundForm_det_pos_iff y₀ x).mpr hnc).ne').mul hadj

private lemma differentiableAt_secondFundFormMat_entry {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hy0 : ContDiffAt ℝ 3 y₀ x) (hnc : ParametricSurface.normalCross y₀ x ≠ 0) (i j : Fin 2) :
    DifferentiableAt ℝ (fun q ↦ ParametricSurface.secondFundFormMat y₀ q i j) x := by
  have hy0_2 : ContDiffAt ℝ 2 y₀ x := hy0.of_le (by norm_num)
  have ht2 : ContDiffAt ℝ 2 (fun q ↦ ParametricSurface.paramTangent y₀ q j) x := by
    have hfn : (fun q ↦ ParametricSurface.paramTangent y₀ q j) =
        fun q ↦ fderiv ℝ y₀ q (EuclideanSpace.single j 1) :=
      funext fun q ↦ ParametricSurface.paramTangent_def y₀ q j
    rw [hfn]
    exact (hy0.fderiv_right (m := (2 : ℕ)) (by norm_num)).clm_apply contDiffAt_const
  have hd2 : DifferentiableAt ℝ (fun q ↦ ParametricSurface.paramSecondDeriv y₀ q i j) x := by
    have hfn : (fun q ↦ ParametricSurface.paramSecondDeriv y₀ q i j) =
        fun q ↦ fderiv ℝ (fun r ↦ ParametricSurface.paramTangent y₀ r j) q
          (EuclideanSpace.single i 1) :=
      funext fun q ↦ ParametricSurface.paramSecondDeriv_def y₀ q i j
    rw [hfn]
    exact ((ht2.fderiv_right (m := 1) le_rfl).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const _)
  have hfn : (fun q ↦ ParametricSurface.secondFundFormMat y₀ q i j) =
      fun q ↦ inner ℝ (ParametricSurface.paramSecondDeriv y₀ q i j)
        (ParametricSurface.unitNormal y₀ q) := rfl
  rw [hfn]
  exact hd2.inner ℝ (differentiableAt_unitNormal hy0_2 hnc)

private lemma differentiableAt_weingartenMap_entry {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hy0 : ContDiffAt ℝ 3 y₀ x) (hnc : ParametricSurface.normalCross y₀ x ≠ 0) (γ β : Fin 2) :
    DifferentiableAt ℝ (fun q ↦ weingartenMap y₀ q γ β) x := by
  have hy0_2 : ContDiffAt ℝ 2 y₀ x := hy0.of_le (by norm_num)
  have hfn : (fun q ↦ weingartenMap y₀ q γ β) =
      fun q ↦ ∑ δ : Fin 2, ParametricSurface.invFirstFundForm y₀ q γ δ *
        ParametricSurface.secondFundFormMat y₀ q δ β :=
    funext fun q ↦ by rw [weingartenMap_def, Matrix.mul_apply]; rfl
  rw [hfn]
  exact DifferentiableAt.fun_sum fun δ _ ↦
    (differentiableAt_invFirstFundForm_entry_local hy0_2 hnc γ δ).mul
      (differentiableAt_secondFundFormMat_entry hy0 hnc δ β)

private lemma differentiableAt_covariantTan {y₀ v : ℝ² → ℝ³} {x : ℝ²}
    (hy0 : ContDiffAt ℝ 2 y₀ x) (hv : DifferentiableAt ℝ v x) (γ : Fin 2) :
    DifferentiableAt ℝ (fun q ↦ (covariantComponents y₀ v q).1 γ) x := by
  have hfn : (fun q ↦ (covariantComponents y₀ v q).1 γ) =
      fun q ↦ inner ℝ (v q) (ParametricSurface.paramTangent y₀ q γ) :=
    funext fun q ↦ covariantComponents_fst_apply y₀ v q γ
  rw [hfn]
  exact hv.inner ℝ (differentiableAt_paramTangent_pt hy0 γ)

private lemma partialDeriv_partialDeriv_covariantNorm_eq {y₀ v : ℝ² → ℝ³} {x : ℝ²}
    (hy0 : ContDiffAt ℝ 3 y₀ x) (hv : ContDiffAt ℝ 2 v x)
    (hnc : ParametricSurface.normalCross y₀ x ≠ 0) (α β : Fin 2) :
    let vTan : Fin 2 → ℝ² → ℝ := fun γ q ↦ (covariantComponents y₀ v q).1 γ
    let vNorm : ℝ² → ℝ := fun q ↦ (covariantComponents y₀ v q).2
    Curvilinear.partialDeriv α (Curvilinear.partialDeriv β vNorm) x =
      inner ℝ (ParametricSurface.paramSecondDeriv v x α β) (ParametricSurface.unitNormal y₀ x) -
        (∑ γ : Fin 2, weingartenMap y₀ x γ α *
          (Curvilinear.partialDeriv β (vTan γ) x -
            (∑ τ : Fin 2, ParametricSurface.christoffelSecond y₀ x τ β γ * vTan τ x) -
            ParametricSurface.secondFundFormMat y₀ x γ β * vNorm x)) -
        (∑ γ : Fin 2,
          (Curvilinear.partialDeriv α (fun q ↦ weingartenMap y₀ q γ β) x * vTan γ x +
            weingartenMap y₀ x γ β * Curvilinear.partialDeriv α (vTan γ) x)) := by
  intro vTan vNorm
  have hy0_2 : ContDiffAt ℝ 2 y₀ x := hy0.of_le (by norm_num)
  have hy0_ev : ∀ᶠ q in 𝓝 x, ContDiffAt ℝ 2 y₀ q := hy0_2.eventually (by norm_num)
  have hv_ev : ∀ᶠ q in 𝓝 x, DifferentiableAt ℝ v q :=
    (hv.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num)
  have hnc_ev : ∀ᶠ q in 𝓝 x, ParametricSurface.normalCross y₀ q ≠ 0 :=
    (differentiableAt_normalCross_local hy0_2).continuousAt.eventually_ne hnc
  have hev : Curvilinear.partialDeriv β vNorm =ᶠ[𝓝 x]
      fun q ↦ inner ℝ (ParametricSurface.paramTangent v q β) (ParametricSurface.unitNormal y₀ q) -
        ∑ γ : Fin 2, weingartenMap y₀ q γ β * vTan γ q := by
    filter_upwards [hy0_ev, hv_ev, hnc_ev] with q hq0 hqv hqn
    exact partialDeriv_covariantNorm_eq hq0 hqv hqn β
  have hv_d : DifferentiableAt ℝ v x := hv.differentiableAt (by norm_num)
  have hvT := differentiableAt_paramTangent_pt hv β
  have hn_d := differentiableAt_unitNormal hy0_2 hnc
  have hinner_d : DifferentiableAt ℝ (fun q ↦ inner ℝ (ParametricSurface.paramTangent v q β)
      (ParametricSurface.unitNormal y₀ q)) x := hvT.inner ℝ hn_d
  have hterm_d : ∀ γ : Fin 2, DifferentiableAt ℝ (fun q ↦ weingartenMap y₀ q γ β * vTan γ q) x :=
    fun γ ↦ (differentiableAt_weingartenMap_entry hy0 hnc γ β).mul
      (differentiableAt_covariantTan hy0_2 hv_d γ)
  have hsum_d : DifferentiableAt ℝ (fun q ↦ ∑ γ : Fin 2, weingartenMap y₀ q γ β * vTan γ q) x :=
    DifferentiableAt.fun_sum fun γ _ ↦ hterm_d γ
  rw [Curvilinear.partialDeriv_congr_eventuallyEq hev α,
    Curvilinear.partialDeriv_sub hinner_d hsum_d α,
    Curvilinear.partialDeriv_finset_sum Finset.univ (fun γ _ ↦ hterm_d γ) α]
  have hinner_pd : Curvilinear.partialDeriv α (fun q ↦
      inner ℝ (ParametricSurface.paramTangent v q β) (ParametricSurface.unitNormal y₀ q)) x =
      inner ℝ (ParametricSurface.paramSecondDeriv v x α β) (ParametricSurface.unitNormal y₀ x) -
        ∑ γ : Fin 2, weingartenMap y₀ x γ α *
          (Curvilinear.partialDeriv β (vTan γ) x -
            (∑ τ : Fin 2, ParametricSurface.christoffelSecond y₀ x τ β γ * vTan τ x) -
            ParametricSurface.secondFundFormMat y₀ x γ β * vNorm x) := by
    rw [Curvilinear.partialDeriv_eq_fderiv, (hvT.hasFDerivAt.inner ℝ hn_d.hasFDerivAt).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, ← ParametricSurface.paramSecondDeriv_def,
      fderiv_unitNormal_eq_sum_weingartenMap hy0_2 hnc α, inner_neg_right, inner_sum,
      real_inner_smul_right, real_inner_comm (ParametricSurface.unitNormal y₀ x)]
    have hsum_eq :
        (∑ γ : Fin 2, weingartenMap y₀ x γ α *
            inner ℝ (ParametricSurface.paramTangent v x β)
              (ParametricSurface.paramTangent y₀ x γ)) =
          ∑ γ : Fin 2, weingartenMap y₀ x γ α *
            (Curvilinear.partialDeriv β (vTan γ) x -
              (∑ τ : Fin 2, ParametricSurface.christoffelSecond y₀ x τ β γ * vTan τ x) -
              ParametricSurface.secondFundFormMat y₀ x γ β * vNorm x) := by
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      have htan := partialDeriv_covariantTan_eq hy0_2 hv_d hnc γ β
      have hsym_G : ∑ τ : Fin 2, ParametricSurface.christoffelSecond y₀ x τ γ β * vTan τ x =
          ∑ τ : Fin 2, ParametricSurface.christoffelSecond y₀ x τ β γ * vTan τ x := by
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [ParametricSurface.christoffelSecond_comm hy0_2 τ γ β]
      dsimp only [vTan, vNorm] at htan ⊢
      have heq : inner ℝ (ParametricSurface.paramTangent v x β)
          (ParametricSurface.paramTangent y₀ x γ) =
          Curvilinear.partialDeriv β (fun q ↦ (covariantComponents y₀ v q).1 γ) x -
            ∑ τ : Fin 2, ParametricSurface.christoffelSecond y₀ x τ β γ *
              (covariantComponents y₀ v x).1 τ -
            ParametricSurface.secondFundFormMat y₀ x γ β * (covariantComponents y₀ v x).2 := by
        rw [← hsym_G]
        linarith [htan]
      rw [heq]
    rw [hsum_eq]; ring
  have hsum_pd : (∑ γ : Fin 2, Curvilinear.partialDeriv α
      (fun q ↦ weingartenMap y₀ q γ β * vTan γ q) x) =
      ∑ γ : Fin 2,
        (Curvilinear.partialDeriv α (fun q ↦ weingartenMap y₀ q γ β) x * vTan γ x +
          weingartenMap y₀ x γ β * Curvilinear.partialDeriv α (vTan γ) x) :=
    Finset.sum_congr rfl fun γ _ ↦
      Curvilinear.partialDeriv_mul (differentiableAt_weingartenMap_entry hy0 hnc γ β)
        (differentiableAt_covariantTan hy0_2 hv_d γ) α
  rw [hinner_pd, hsum_pd]

/-- Corrected covariant form `\eqref{formR}` of `linKoiterBendingStrain` at a `C³` regular
reference surface `y₀` and `C²` displacement `v`. -/
theorem linKoiterBendingStrain_eq_covariant {y₀ v : ℝ² → ℝ³} {x : ℝ²}
    (hy0 : ContDiffAt ℝ 3 y₀ x) (hv : ContDiffAt ℝ 2 v x)
    (hnc : ParametricSurface.normalCross y₀ x ≠ 0) :
    let vTan : Fin 2 → ℝ² → ℝ := fun α q ↦ (covariantComponents y₀ v q).1 α
    let vNorm : ℝ² → ℝ := fun q ↦ (covariantComponents y₀ v q).2
    linKoiterBendingStrain y₀ v x =
      Matrix.of fun α β ↦
        Curvilinear.partialDeriv α (Curvilinear.partialDeriv β vNorm) x -
          (∑ γ : Fin 2, ParametricSurface.christoffelSecond y₀ x γ α β *
            Curvilinear.partialDeriv γ vNorm x) -
          (∑ γ : Fin 2, weingartenMap y₀ x γ α *
            ParametricSurface.secondFundFormMat y₀ x γ β * vNorm x) +
          (∑ γ : Fin 2, weingartenMap y₀ x γ α *
            (Curvilinear.partialDeriv β (vTan γ) x -
              ∑ τ : Fin 2, ParametricSurface.christoffelSecond y₀ x τ β γ * vTan τ x)) +
          (∑ γ : Fin 2, weingartenMap y₀ x γ β *
            (Curvilinear.partialDeriv α (vTan γ) x -
              ∑ τ : Fin 2, ParametricSurface.christoffelSecond y₀ x τ α γ * vTan τ x)) +
          (∑ τ : Fin 2,
            (Curvilinear.partialDeriv α (fun q ↦ weingartenMap y₀ q τ β) x +
              (∑ γ : Fin 2, ParametricSurface.christoffelSecond y₀ x τ α γ *
                weingartenMap y₀ x γ β) -
              (∑ γ : Fin 2, ParametricSurface.christoffelSecond y₀ x γ α β *
                weingartenMap y₀ x τ γ)) * vTan τ x) := by
  intro vTan vNorm
  have hy0_2 : ContDiffAt ℝ 2 y₀ x := hy0.of_le (by norm_num)
  have hv_d : DifferentiableAt ℝ v x := hv.differentiableAt (by norm_num)
  ext α β
  rw [linKoiterBendingStrain_apply, inner_sub_right, inner_sum]
  simp only [real_inner_smul_right, Matrix.of_apply]
  have h2norm := partialDeriv_partialDeriv_covariantNorm_eq hy0 hv hnc α β
  have h1norm : ∀ γ : Fin 2, Curvilinear.partialDeriv γ vNorm x =
      inner ℝ (ParametricSurface.paramTangent v x γ) (ParametricSurface.unitNormal y₀ x) -
        ∑ τ : Fin 2, weingartenMap y₀ x τ γ * vTan τ x :=
    fun γ ↦ partialDeriv_covariantNorm_eq hy0_2 hv_d hnc γ
  have hcancel :
      -(∑ γ : Fin 2, weingartenMap y₀ x γ β *
          (∑ τ : Fin 2, ParametricSurface.christoffelSecond y₀ x τ α γ * vTan τ x)) +
        ∑ τ : Fin 2, (∑ γ : Fin 2, ParametricSurface.christoffelSecond y₀ x τ α γ *
          weingartenMap y₀ x γ β) * vTan τ x = 0 := by
    have heq :
        (∑ γ : Fin 2, weingartenMap y₀ x γ β *
            (∑ τ : Fin 2, ParametricSurface.christoffelSecond y₀ x τ α γ * vTan τ x)) =
          ∑ τ : Fin 2, (∑ γ : Fin 2, ParametricSurface.christoffelSecond y₀ x τ α γ *
            weingartenMap y₀ x γ β) * vTan τ x := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
      ring
    rw [heq, neg_add_cancel]
  have hsplit_a :
      (∑ γ : Fin 2, weingartenMap y₀ x γ α *
          (Curvilinear.partialDeriv β (vTan γ) x -
            (∑ τ : Fin 2, ParametricSurface.christoffelSecond y₀ x τ β γ * vTan τ x) -
            ParametricSurface.secondFundFormMat y₀ x γ β * vNorm x)) =
        (∑ γ : Fin 2, weingartenMap y₀ x γ α *
          (Curvilinear.partialDeriv β (vTan γ) x -
            ∑ τ : Fin 2, ParametricSurface.christoffelSecond y₀ x τ β γ * vTan τ x)) -
        (∑ γ : Fin 2, weingartenMap y₀ x γ α *
          ParametricSurface.secondFundFormMat y₀ x γ β * vNorm x) := by
    simp only [mul_sub, Finset.sum_sub_distrib, mul_assoc]
  have hsplit_b :
      (∑ γ : Fin 2, weingartenMap y₀ x γ β *
          (Curvilinear.partialDeriv α (vTan γ) x -
            ∑ τ : Fin 2, ParametricSurface.christoffelSecond y₀ x τ α γ * vTan τ x)) =
        (∑ γ : Fin 2, weingartenMap y₀ x γ β * Curvilinear.partialDeriv α (vTan γ) x) -
        (∑ γ : Fin 2, weingartenMap y₀ x γ β *
          (∑ τ : Fin 2, ParametricSurface.christoffelSecond y₀ x τ α γ * vTan τ x)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  have hsplit_c :
      (∑ τ : Fin 2,
          (Curvilinear.partialDeriv α (fun q ↦ weingartenMap y₀ q τ β) x +
            (∑ γ : Fin 2, ParametricSurface.christoffelSecond y₀ x τ α γ *
              weingartenMap y₀ x γ β) -
            (∑ γ : Fin 2, ParametricSurface.christoffelSecond y₀ x γ α β *
              weingartenMap y₀ x τ γ)) * vTan τ x) =
        (∑ τ : Fin 2,
            Curvilinear.partialDeriv α (fun q ↦ weingartenMap y₀ q τ β) x * vTan τ x) +
          (∑ τ : Fin 2, (∑ γ : Fin 2, ParametricSurface.christoffelSecond y₀ x τ α γ *
              weingartenMap y₀ x γ β) * vTan τ x) -
          (∑ τ : Fin 2, (∑ γ : Fin 2, ParametricSurface.christoffelSecond y₀ x γ α β *
              weingartenMap y₀ x τ γ) * vTan τ x) := by
    simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hchris_w :
      (∑ γ : Fin 2, ParametricSurface.christoffelSecond y₀ x γ α β *
          (∑ τ : Fin 2, weingartenMap y₀ x τ γ * vTan τ x)) =
        ∑ τ : Fin 2, (∑ γ : Fin 2, ParametricSurface.christoffelSecond y₀ x γ α β *
          weingartenMap y₀ x τ γ) * vTan τ x := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun γ _ ↦ by ring
  dsimp only [vTan, vNorm] at h2norm h1norm hcancel hsplit_a hsplit_b hsplit_c hchris_w ⊢
  rw [h2norm, hsplit_a, hsplit_b, hsplit_c]
  simp only [h1norm, mul_sub, Finset.sum_sub_distrib, hchris_w, Finset.sum_add_distrib]
  rw [real_inner_comm (ParametricSurface.unitNormal y₀ x)
    (ParametricSurface.paramSecondDeriv v x α β)]
  simp_rw [real_inner_comm (ParametricSurface.unitNormal y₀ x)
    (ParametricSurface.paramTangent v x _)]
  linarith [hcancel]

end CovariantRepresentations

/-! ### 4. Compiled-Source Discrepancy Counterexamples -/

section ErrataCounterexamples

private lemma parabolicCylinder_tangent_fn (j : Fin 2) :
    (fun q : ℝ² ↦ ParametricSurface.paramTangent ParametricSurface.parabolicCylinderParam q j) =
      if j = 0 then
        fun q ↦ EuclideanSpace.single (0 : Fin 3) 1 +
          PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0 q •
            EuclideanSpace.single (2 : Fin 3) 1
      else fun _ ↦ EuclideanSpace.single (1 : Fin 3) 1 := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hy0_eq : ParametricSurface.parabolicCylinderParam = fun p : ℝ² ↦
      P0 p • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        P1 p • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        ((1 / 2 : ℝ) * (P0 p * P0 p)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    funext p; ext k
    fin_cases k <;> simp [ParametricSurface.parabolicCylinderParam_def, sq, P0, P1]
  funext q
  have hd0 := (P0.hasFDerivAt (x := q)).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have hd1 := (P1.hasFDerivAt (x := q)).smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
  have hd2 : HasFDerivAt (fun p : ℝ² ↦ (1 / 2 : ℝ) * (P0 p * P0 p)) (q 0 • P0) q := by
    convert (((P0.hasFDerivAt (x := q)).mul (P0.hasFDerivAt (x := q))).const_mul
      (1 / 2 : ℝ)) using 1
    ext v; simp [P0]; ring
  have hfd := ((hd0.fun_add hd1).fun_add
    (hd2.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))).fderiv
  rw [← hy0_eq] at hfd
  fin_cases j <;> ext k <;> simp [ParametricSurface.paramTangent_def, hfd, P0, P1]

/-- Counterexample to the printed `\eqref{eq5}` (line 505) bottom-left block sign:
on the parabolic cylinder `y₀(u₀, u₁) = (u₀, u₁, u₀² / 2)` at `x = 0`, with smooth regular
deformation `m(u₀, u₁) = (u₀, u₁, u₀)` and `Q̄ = 1 ∈ SO(3)`, the true expression
`\mathcal{E}_{m,s} B_{y₀}^2 + C_{y₀} \mathcal{K}_{e,s} B_{y₀}` disagrees with the printed
`\eqref{eq5}` right-hand side having `+\mathcal{T} L_{y₀}^2` in the bottom-left block. -/
theorem erratum_eq5_bottom_left_sign :
    let y₀ := ParametricSurface.parabolicCylinderParam
    let m : ℝ² → ℝ³ := fun q ↦ WithLp.toLp 2 ![q 0, q 1, q 0]
    let Qbar : ℝ² → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ 1
    ContDiffAt ℝ 2 y₀ 0 ∧ ParametricSurface.normalCross y₀ 0 ≠ 0 ∧
      DifferentiableAt ℝ Qbar 0 ∧ (∀ q, Qbar q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
      nonlinStrain y₀ m Qbar 0 * (tensorB y₀ 0 * tensorB y₀ 0) +
          tensorC y₀ 0 * nonlinCurv y₀ Qbar 0 * tensorB y₀ 0 ≠
        -(((gradTheta0 y₀ 0)⁻¹)ᵀ *
          appendZero (blockMat
            ((nonlinBendingStrain y₀ Qbar 0 -
                nonlinMetricChange y₀ m Qbar 0 * weingartenMap y₀ 0) * weingartenMap y₀ 0)
            (nonlinTransverseShear y₀ m Qbar 0 ᵥ*
              (weingartenMap y₀ 0 * weingartenMap y₀ 0))) *
          (gradTheta0 y₀ 0)⁻¹) := by
  dsimp only
  let y₀ := ParametricSurface.parabolicCylinderParam
  let m : ℝ² → ℝ³ := fun q ↦ WithLp.toLp 2 ![q 0, q 1, q 0]
  let Qbar : ℝ² → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ 1
  have hy0 : ContDiffAt ℝ 2 y₀ 0 := ParametricSurface.contDiff_parabolicCylinderParam.contDiffAt
  have hnc : ParametricSurface.normalCross y₀ 0 ≠ 0 :=
    ParametricSurface.normalCross_parabolicCylinderParam_ne_zero 0
  have hQ_diff : DifferentiableAt ℝ Qbar 0 := differentiableAt_const _
  have hQ_so : ∀ q, Qbar q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := fun _ ↦
    Submonoid.one_mem _
  refine ⟨hy0, hnc, hQ_diff, hQ_so, ?_⟩
  have hn0 : unitNormalVec y₀ 0 = ![0, 0, 1] := by
    ext i
    rw [unitNormalVec_apply, ParametricSurface.unitNormal_def,
      ← ParametricSurface.areaElement_eq_norm_normalCross,
      ParametricSurface.areaElement_parabolicCylinderParam,
      ParametricSurface.normalCross_parabolicCylinderParam]
    fin_cases i <;> simp
  have hgradY0 : gradSurfaceMat y₀ 0 = Matrix.of ![![1, 0], ![0, 1], ![0, 0]] := by
    have htan0 : ParametricSurface.paramTangent y₀ 0 0 =
        EuclideanSpace.single (0 : Fin 3) 1 := by
      simpa using congrFun (parabolicCylinder_tangent_fn 0) 0
    have htan1 : ParametricSurface.paramTangent y₀ 0 1 =
        EuclideanSpace.single (1 : Fin 3) 1 := by
      simpa using congrFun (parabolicCylinder_tangent_fn 1) 0
    ext i α
    fin_cases α <;> fin_cases i <;>
      simp [gradSurfaceMat_apply, htan0, htan1, EuclideanSpace.single]
  have hgradT : gradTheta0 y₀ 0 = 1 := by
    rw [gradTheta0_def, hgradY0, hn0]
    ext i j; fin_cases i <;> fin_cases j <;> simp [appendCol_apply]
  have hI : ParametricSurface.firstFundForm y₀ 0 = 1 := by
    rw [ParametricSurface.firstFundForm_parabolicCylinderParam]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hII : ParametricSurface.secondFundFormMat y₀ 0 = Matrix.diagonal ![1, 0] := by
    let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
    have h2 : ∀ α β : Fin 2, ParametricSurface.paramSecondDeriv y₀ 0 α β =
        if α = 0 ∧ β = 0 then EuclideanSpace.single (2 : Fin 3) 1 else 0 := by
      intro α β
      fin_cases β
      · rw [ParametricSurface.paramSecondDeriv_def]
        change fderiv ℝ (fun q ↦ ParametricSurface.paramTangent
            ParametricSurface.parabolicCylinderParam q 0) 0 (EuclideanSpace.single α 1) = _
        rw [parabolicCylinder_tangent_fn 0]; simp only [↓reduceIte]
        have hd : HasFDerivAt (fun q : ℝ² ↦ EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
              P0 q • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
            (P0.smulRight (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) 0 := by
          simpa using (hasFDerivAt_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0).fun_add
            ((P0.hasFDerivAt (x := (0 : ℝ²))).smul_const (EuclideanSpace.single (2 : Fin 3) 1))
        rw [hd.fderiv]
        fin_cases α <;> simp [P0]
      · rw [ParametricSurface.paramSecondDeriv_def]
        change fderiv ℝ (fun q ↦ ParametricSurface.paramTangent
            ParametricSurface.parabolicCylinderParam q 1) 0 (EuclideanSpace.single α 1) = _
        rw [parabolicCylinder_tangent_fn 1]; simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
        simp [(hasFDerivAt_const _ (0 : ℝ²)).fderiv]
    ext α β
    rw [ParametricSurface.secondFundFormMat_apply, h2 α β]
    fin_cases α <;> fin_cases β <;>
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
        ← unitNormalVec_apply, hn0, EuclideanSpace.single]
  have hL : weingartenMap y₀ 0 = Matrix.diagonal ![1, 0] := by
    rw [weingartenMap_def, hI, inv_one, Matrix.one_mul, hII]
  have hm_grad : gradSurfaceMat m 0 = Matrix.of ![![1, 0], ![0, 1], ![1, 0]] := by
    let mL : ℝ² →L[ℝ] ℝ³ :=
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0,
          PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1,
          PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0])
    have hm_eq : m = mL := by
      funext q; ext k; fin_cases k <;> simp [m, mL]
    ext i α
    rw [gradSurfaceMat_apply, ParametricSurface.paramTangent_def, hm_eq, mL.hasFDerivAt.fderiv]
    fin_cases i <;> fin_cases α <;> simp [mL]
  have hT : nonlinTransverseShear y₀ m Qbar 0 = ![1, 0] := by
    rw [nonlinTransverseShear_def]
    simp only [Qbar, Matrix.one_mulVec, hn0, hm_grad]
    ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  have htrue := nonlinCurvChange_eq_block hy0 hnc hQ_diff
    (Filter.Eventually.of_forall hQ_so) (m := m)
  intro heq
  have h20 := congrFun (congrFun (htrue.symm.trans heq) 2) 0
  dsimp only [y₀, m, Qbar] at hgradT hT hL h20
  simp only [hgradT, inv_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
    hT, hL, Matrix.neg_apply, appendZero_apply, blockMat_apply] at h20
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h20
  norm_num at h20

/-- Elliptic paraboloid parametrization `(u₀, u₁) ↦ (u₀, u₁, (u₀² + u₁²) / 2)`. -/
def ellipticParaboloidParam (p : ℝ²) : ℝ³ :=
  WithLp.toLp 2 ![p 0, p 1, (1 / 2 : ℝ) * (p 0 ^ 2 + p 1 ^ 2)]

theorem ellipticParaboloidParam_def (p : ℝ²) :
    ellipticParaboloidParam p =
      WithLp.toLp 2 ![p 0, p 1, (1 / 2 : ℝ) * (p 0 ^ 2 + p 1 ^ 2)] := by rfl

private lemma ellipticParaboloid_tangent_fn (j : Fin 2) :
    (fun q : ℝ² ↦ ParametricSurface.paramTangent ellipticParaboloidParam q j) =
      if j = 0 then
        fun q ↦ EuclideanSpace.single (0 : Fin 3) 1 +
          PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0 q •
            EuclideanSpace.single (2 : Fin 3) 1
      else
        fun q ↦ EuclideanSpace.single (1 : Fin 3) 1 +
          PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1 q •
            EuclideanSpace.single (2 : Fin 3) 1 := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hy0_eq : ellipticParaboloidParam = fun p : ℝ² ↦
      P0 p • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        P1 p • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        ((1 / 2 : ℝ) * (P0 p * P0 p + P1 p * P1 p)) •
          EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    funext p; ext k
    fin_cases k <;> simp [ellipticParaboloidParam_def, sq, P0, P1]
  funext q
  have hd0 := (P0.hasFDerivAt (x := q)).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have hd1 := (P1.hasFDerivAt (x := q)).smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
  have hd2 : HasFDerivAt (fun p : ℝ² ↦ (1 / 2 : ℝ) * (P0 p * P0 p + P1 p * P1 p))
      (q 0 • P0 + q 1 • P1) q := by
    convert ((((P0.hasFDerivAt (x := q)).mul (P0.hasFDerivAt (x := q))).add
      ((P1.hasFDerivAt (x := q)).mul (P1.hasFDerivAt (x := q)))).const_mul (1 / 2 : ℝ))
      using 1
    ext w; simp [P0, P1]; ring
  have hfd := ((hd0.fun_add hd1).fun_add
    (hd2.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))).fderiv
  rw [← hy0_eq] at hfd
  fin_cases j <;> ext k <;> simp [ParametricSurface.paramTangent_def, hfd, P0, P1]

/-- The literally printed `\eqref{formR}` formula (lines 1595–1596), containing the swapped
fifth-term Christoffel indices `-\sum_τ Γ^γ_{ατ} v_γ`. -/
def paperFormRBendingStrain (y₀ v : ℝ² → ℝ³) (x : ℝ²) : Matrix (Fin 2) (Fin 2) ℝ :=
  let vTan : Fin 2 → ℝ² → ℝ := fun γ q ↦ (covariantComponents y₀ v q).1 γ
  let vNorm : ℝ² → ℝ := fun q ↦ (covariantComponents y₀ v q).2
  Matrix.of fun α β ↦
    Curvilinear.partialDeriv α (Curvilinear.partialDeriv β vNorm) x -
      (∑ γ : Fin 2, ParametricSurface.christoffelSecond y₀ x γ α β *
        Curvilinear.partialDeriv γ vNorm x) -
      (∑ γ : Fin 2, weingartenMap y₀ x γ α *
        ParametricSurface.secondFundFormMat y₀ x γ β * vNorm x) +
      (∑ γ : Fin 2, weingartenMap y₀ x γ α *
        (Curvilinear.partialDeriv β (vTan γ) x -
          ∑ τ : Fin 2, ParametricSurface.christoffelSecond y₀ x τ β γ * vTan τ x)) +
      (∑ γ : Fin 2, weingartenMap y₀ x γ β *
        (Curvilinear.partialDeriv α (vTan γ) x -
          ∑ τ : Fin 2, ParametricSurface.christoffelSecond y₀ x γ α τ * vTan γ x)) +
      (∑ τ : Fin 2,
        (Curvilinear.partialDeriv α (fun q ↦ weingartenMap y₀ q τ β) x +
          (∑ γ : Fin 2, ParametricSurface.christoffelSecond y₀ x τ α γ *
            weingartenMap y₀ x γ β) -
          (∑ γ : Fin 2, ParametricSurface.christoffelSecond y₀ x γ α β *
            weingartenMap y₀ x τ γ)) * vTan τ x)

theorem paperFormRBendingStrain_def (y₀ v : ℝ² → ℝ³) (x : ℝ²) :
    paperFormRBendingStrain y₀ v x =
      let vTan : Fin 2 → ℝ² → ℝ := fun γ q ↦ (covariantComponents y₀ v q).1 γ
      let vNorm : ℝ² → ℝ := fun q ↦ (covariantComponents y₀ v q).2
      Matrix.of fun α β ↦
        Curvilinear.partialDeriv α (Curvilinear.partialDeriv β vNorm) x -
          (∑ γ : Fin 2, ParametricSurface.christoffelSecond y₀ x γ α β *
            Curvilinear.partialDeriv γ vNorm x) -
          (∑ γ : Fin 2, weingartenMap y₀ x γ α *
            ParametricSurface.secondFundFormMat y₀ x γ β * vNorm x) +
          (∑ γ : Fin 2, weingartenMap y₀ x γ α *
            (Curvilinear.partialDeriv β (vTan γ) x -
              ∑ τ : Fin 2, ParametricSurface.christoffelSecond y₀ x τ β γ * vTan τ x)) +
          (∑ γ : Fin 2, weingartenMap y₀ x γ β *
            (Curvilinear.partialDeriv α (vTan γ) x -
              ∑ τ : Fin 2, ParametricSurface.christoffelSecond y₀ x γ α τ * vTan γ x)) +
          (∑ τ : Fin 2,
            (Curvilinear.partialDeriv α (fun q ↦ weingartenMap y₀ q τ β) x +
              (∑ γ : Fin 2, ParametricSurface.christoffelSecond y₀ x τ α γ *
                weingartenMap y₀ x γ β) -
              (∑ γ : Fin 2, ParametricSurface.christoffelSecond y₀ x γ α β *
                weingartenMap y₀ x τ γ)) * vTan τ x) := by rfl

/-- Exact discrepancy between the printed `\eqref{formR}` expression and `linKoiterBendingStrain`.
-/
theorem paperFormRBendingStrain_sub_linKoiterBendingStrain {y₀ v : ℝ² → ℝ³} {x : ℝ²}
    (hy0 : ContDiffAt ℝ 3 y₀ x) (hv : ContDiffAt ℝ 2 v x)
    (hnc : ParametricSurface.normalCross y₀ x ≠ 0) (α β : Fin 2) :
    paperFormRBendingStrain y₀ v x α β - linKoiterBendingStrain y₀ v x α β =
      ∑ γ : Fin 2, weingartenMap y₀ x γ β *
        ∑ τ : Fin 2, (ParametricSurface.christoffelSecond y₀ x τ α γ *
            (covariantComponents y₀ v x).1 τ -
          ParametricSurface.christoffelSecond y₀ x γ α τ *
            (covariantComponents y₀ v x).1 γ) := by
  rw [paperFormRBendingStrain_def, linKoiterBendingStrain_eq_covariant hy0 hv hnc]
  simp only [Matrix.of_apply]
  have hdiff :
      (∑ γ : Fin 2, weingartenMap y₀ x γ β *
          (Curvilinear.partialDeriv α (fun q ↦ (covariantComponents y₀ v q).1 γ) x -
            ∑ τ : Fin 2, ParametricSurface.christoffelSecond y₀ x γ α τ *
              (covariantComponents y₀ v x).1 γ)) -
        (∑ γ : Fin 2, weingartenMap y₀ x γ β *
          (Curvilinear.partialDeriv α (fun q ↦ (covariantComponents y₀ v q).1 γ) x -
            ∑ τ : Fin 2, ParametricSurface.christoffelSecond y₀ x τ α γ *
              (covariantComponents y₀ v x).1 τ)) =
        ∑ γ : Fin 2, weingartenMap y₀ x γ β *
          ∑ τ : Fin 2, (ParametricSurface.christoffelSecond y₀ x τ α γ *
              (covariantComponents y₀ v x).1 τ -
            ParametricSurface.christoffelSecond y₀ x γ α τ *
              (covariantComponents y₀ v x).1 γ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [← mul_sub]
    congr 1
    have hsub3 : ∀ a b c : ℝ, (a - b) - (a - c) = c - b := fun _ _ _ ↦ by ring
    rw [hsub3, ← Finset.sum_sub_distrib]
  linarith [hdiff]

/-- Counterexample to the index-swapped fifth term in `\eqref{formR}` (line 1595):
on the elliptic paraboloid `y₀(u₀, u₁) = (u₀, u₁, (u₀² + u₁²)/2)` at `x = (1, 0)` and constant
displacement `v = (1, 0, 0)`, `linKoiterBendingStrain y₀ v x` vanishes while
`paperFormRBendingStrain y₀ v x 1 0 = -(1 / (4 * √2)) ≠ 0`. -/
theorem erratum_formR_index_swap :
    let y₀ := ellipticParaboloidParam
    let x : ℝ² := WithLp.toLp 2 ![1, 0]
    let v : ℝ² → ℝ³ := fun _ ↦ WithLp.toLp 2 ![1, 0, 0]
    ContDiffAt ℝ 3 y₀ x ∧ ParametricSurface.normalCross y₀ x ≠ 0 ∧ ContDiffAt ℝ 2 v x ∧
      linKoiterBendingStrain y₀ v x = 0 ∧
      paperFormRBendingStrain y₀ v x 1 0 = -(1 / (4 * √2)) ∧
      paperFormRBendingStrain y₀ v x ≠ linKoiterBendingStrain y₀ v x := by
  dsimp only
  let y₀ := ellipticParaboloidParam
  let x : ℝ² := WithLp.toLp 2 ![1, 0]
  let v : ℝ² → ℝ³ := fun _ ↦ WithLp.toLp 2 ![1, 0, 0]
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hy0_eq : y₀ = fun p : ℝ² ↦
      P0 p • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        P1 p • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        ((1 / 2 : ℝ) * (P0 p * P0 p + P1 p * P1 p)) •
          EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    funext p; ext k
    fin_cases k <;> simp [y₀, ellipticParaboloidParam_def, sq, P0, P1]
  have hy0 : ContDiffAt ℝ 3 y₀ x := by
    rw [hy0_eq]
    exact (((P0.contDiff.smul contDiff_const).add (P1.contDiff.smul contDiff_const)).add
      ((contDiff_const.mul ((P0.contDiff.mul P0.contDiff).add
        (P1.contDiff.mul P1.contDiff))).smul contDiff_const)).contDiffAt
  have hv : ContDiffAt ℝ 2 v x := contDiffAt_const
  have htan : ∀ α : Fin 2, ParametricSurface.paramTangent y₀ x α =
      if α = 0 then
        EuclideanSpace.single (0 : Fin 3) 1 + x 0 • EuclideanSpace.single (2 : Fin 3) 1
      else
        EuclideanSpace.single (1 : Fin 3) 1 + x 1 • EuclideanSpace.single (2 : Fin 3) 1 := by
    intro α
    have ht := congrFun (ellipticParaboloid_tangent_fn α) x
    fin_cases α <;> exact ht
  have hnc_val : ParametricSurface.normalCross y₀ x = WithLp.toLp 2 ![-1, 0, 1] := by
    rw [ParametricSurface.normalCross_def, htan 0, htan 1]
    ext k; fin_cases k <;> simp [x, cross_apply]
  have hnc : ParametricSurface.normalCross y₀ x ≠ 0 := by
    rw [hnc_val]
    intro h; have h2 := congrArg (fun u : ℝ³ ↦ u 2) h; norm_num at h2
  have hnorm_nc : ‖ParametricSurface.normalCross y₀ x‖ = √2 := by
    have hsq : ‖ParametricSurface.normalCross y₀ x‖ ^ 2 = 2 := by
      rw [← real_inner_self_eq_norm_sq, hnc_val, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, WithLp.ofLp_toLp]
      norm_num [dotProduct, Fin.sum_univ_three]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have hunitN : ParametricSurface.unitNormal y₀ x = (√2)⁻¹ • WithLp.toLp 2 ![-1, 0, 1] := by
    rw [ParametricSurface.unitNormal_def, hnorm_nc, hnc_val]
  have hlin0 : linKoiterBendingStrain y₀ v x = 0 := by
    ext α β
    have hv1 : ∀ γ : Fin 2, ParametricSurface.paramTangent v x γ = 0 := fun γ ↦ by
      simp [v, ParametricSurface.paramTangent_def]
    have hv2 : ParametricSurface.paramSecondDeriv v x α β = 0 := by
      have hfn : (fun q : ℝ² ↦ ParametricSurface.paramTangent v q β) = fun _ ↦ 0 := by
        funext q; simp [v, ParametricSurface.paramTangent_def]
      simp [ParametricSurface.paramSecondDeriv_def, hfn]
    simp [linKoiterBendingStrain_apply, hv1, hv2]
  have hI : ParametricSurface.firstFundForm y₀ x = Matrix.of ![![2, 0], ![0, 1]] := by
    ext i j
    rw [ParametricSurface.firstFundForm_apply, htan i, htan j,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    fin_cases i <;> fin_cases j <;>
      simp [x, dotProduct, Fin.sum_univ_three, EuclideanSpace.single]; norm_num
  have hI_inv : ParametricSurface.invFirstFundForm y₀ x =
      Matrix.of ![![1 / 2, 0], ![0, 1]] := by
    rw [ParametricSurface.invFirstFundForm_def]
    refine Matrix.inv_eq_left_inv ?_
    rw [hI]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have h2y0 : ∀ α β : Fin 2, ParametricSurface.paramSecondDeriv y₀ x α β =
      if α = β then EuclideanSpace.single (2 : Fin 3) 1 else 0 := by
    intro α β
    fin_cases β
    · rw [ParametricSurface.paramSecondDeriv_def]
      change fderiv ℝ (fun q ↦ ParametricSurface.paramTangent ellipticParaboloidParam q 0) x
          (EuclideanSpace.single α 1) = _
      rw [ellipticParaboloid_tangent_fn 0]; simp only [↓reduceIte]
      have hd : HasFDerivAt (fun q : ℝ² ↦ EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
            P0 q • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
          (P0.smulRight (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) x := by
        simpa using (hasFDerivAt_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) x).fun_add
          ((P0.hasFDerivAt (x := x)).smul_const (EuclideanSpace.single (2 : Fin 3) 1))
      rw [hd.fderiv]
      fin_cases α <;> simp [P0]
    · rw [ParametricSurface.paramSecondDeriv_def]
      change fderiv ℝ (fun q ↦ ParametricSurface.paramTangent ellipticParaboloidParam q 1) x
          (EuclideanSpace.single α 1) = _
      rw [ellipticParaboloid_tangent_fn 1]; simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
      have hd : HasFDerivAt (fun q : ℝ² ↦ EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
            P1 q • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
          (P1.smulRight (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) x := by
        simpa using (hasFDerivAt_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) x).fun_add
          ((P1.hasFDerivAt (x := x)).smul_const (EuclideanSpace.single (2 : Fin 3) 1))
      rw [hd.fderiv]
      fin_cases α <;> simp [P1]
  have hII : ParametricSurface.secondFundFormMat y₀ x =
      (√2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext α β
    rw [ParametricSurface.secondFundFormMat_apply, h2y0 α β, hunitN]
    fin_cases α <;> fin_cases β <;>
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
        EuclideanSpace.single]
  have hW : weingartenMap y₀ x = Matrix.of ![![1 / (2 * √2), 0], ![0, 1 / √2]] := by
    rw [weingartenMap_def, ← ParametricSurface.invFirstFundForm_def, hI_inv, hII]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, div_eq_mul_inv]; ring
  have hchris : ∀ γ a b : Fin 2, ParametricSurface.christoffelSecond y₀ x γ a b =
      if γ = 0 ∧ a = b then (1 / 2 : ℝ) else 0 := by
    intro γ a b
    rw [ParametricSurface.christoffelSecond_def, Fin.sum_univ_two, hI_inv]
    simp only [ParametricSurface.christoffelFirst_def, h2y0 a b, htan]
    fin_cases γ <;> fin_cases a <;> fin_cases b <;>
      simp [x, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
        EuclideanSpace.single]
  have hvtan : ∀ τ : Fin 2, (covariantComponents y₀ v x).1 τ = if τ = 0 then 1 else 0 := by
    intro τ
    rw [covariantComponents_fst_apply, htan τ]
    fin_cases τ <;>
      simp [v, x, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
        EuclideanSpace.single]
  have h10 : paperFormRBendingStrain y₀ v x 1 0 = -(1 / (4 * √2)) := by
    have hsub := paperFormRBendingStrain_sub_linKoiterBendingStrain hy0 hv hnc 1 0
    rw [hlin0, Matrix.zero_apply, sub_zero] at hsub
    rw [hsub, Fin.sum_univ_two]
    simp_rw [hW, hchris, hvtan]
    simp
    ring
  refine ⟨hy0, hnc, hv, hlin0, h10, ?_⟩
  intro h_eq
  have h10_eq := congrFun (congrFun h_eq 1) 0
  rw [hlin0, Matrix.zero_apply, h10] at h10_eq
  have hpos : (0 : ℝ) < 1 / (4 * √2) := by positivity
  linarith

end ErrataCounterexamples

end Papers.arxiv_2208_04574

end
