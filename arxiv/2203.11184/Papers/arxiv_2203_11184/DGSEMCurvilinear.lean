module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémi Abgrall, Pratik Rai, Florent Renac, "A
   discontinuous Galerkin spectral element method for a nonconservative compressible
   multicomponent flow model", arXiv:2203.11184, https://arxiv.org/abs/2203.11184, DOI:
   https://doi.org/10.1016/j.jcp.2022.111693. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SummationByParts.Accuracy
public import PaperLib.NumericalAnalysis.SummationByParts.CurvilinearTensor
public import PaperLib.NumericalAnalysis.SummationByParts.Nonconservative
public import Papers.arxiv_2203_11184.DGSEMOperators

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.1–3.2: 2D Curvilinear Differential Identities & 1D GLL SBP Design-Order Bridges

Foundational calculus and summation-by-parts bridges for Theorem 3.1 (i)
(`thm: HO accuracy and entropy inequality`, `main.tex:565–580, 614`):
- Continuous divergence `physDivFlux`, nonconservative gradient `nonconsGrad`, 2D curvilinear
  Jacobian `jacDet`, and contravariant metric cofactors `covMetricXi`, `covMetricEta`, together
  with the continuous Piola metric identity (`covMetric_piola_identity`) and curvilinear chain
  rules (`curvilinear_physDivFlux_eq`, `curvilinear_nonconsGrad_eq`).
- Explicit 1D GLL SBP operator bridges to `IsNormBoundedFamily`, `HasDesignOrder`, and reference
  truncation error bounds (`isFSBPOperator_gll_phys`, `isNormBoundedFamily_gll`,
  `hasDesignOrder_gll`, `gllDiffMatrix_truncation_le`), plus `isoparametric_metric_identities`.
-/

public section

namespace Papers.arxiv_2203_11184

noncomputable section

open scoped ContDiff Matrix Nat Topology
open NumericalAnalysis.SummationByParts

/-! ### Section 1: Continuous Operators & 2D Curvilinear Calculus -/

/-- Continuous physical flux divergence `(∇ · f(u))(x) = ∑ α, ∂_{x_α} f_α(u(x))` (eq. (1a)). -/
def physDivFlux {d : ℕ} (u : (Fin d → ℝ) → Fin (d + 4) → ℝ) (x : Fin d → ℝ) :
    Fin (d + 4) → ℝ :=
  ∑ α : Fin d, fderiv ℝ (fun y => physFlux α (u y)) x (Pi.single α 1)

lemma physDivFlux_def {d : ℕ} (u : (Fin d → ℝ) → Fin (d + 4) → ℝ) (x : Fin d → ℝ) :
    physDivFlux u x =
      ∑ α : Fin d, fderiv ℝ (fun y => physFlux α (u y)) x (Pi.single α 1) := by
  rfl

@[simp]
lemma physDivFlux_apply {d : ℕ} (u : (Fin d → ℝ) → Fin (d + 4) → ℝ) (x : Fin d → ℝ)
    (c : Fin (d + 4)) :
    physDivFlux u x c =
      ∑ α : Fin d, fderiv ℝ (fun y => physFlux α (u y)) x (Pi.single α 1) c := by
  simp [physDivFlux_def, Finset.sum_apply]

/-- Continuous nonconservative gradient `(c(u) ∇u)(x) = ∑ α, c_α(u(x)) ∂_{x_α} u(x)`
(eq. (1a)). -/
def nonconsGrad {d : ℕ} (u : (Fin d → ℝ) → Fin (d + 4) → ℝ) (x : Fin d → ℝ) :
    Fin (d + 4) → ℝ :=
  ∑ α : Fin d, nonconsTensorDir α (u x) *ᵥ fderiv ℝ u x (Pi.single α 1)

lemma nonconsGrad_def {d : ℕ} (u : (Fin d → ℝ) → Fin (d + 4) → ℝ) (x : Fin d → ℝ) :
    nonconsGrad u x =
      ∑ α : Fin d, nonconsTensorDir α (u x) *ᵥ fderiv ℝ u x (Pi.single α 1) := by
  rfl

@[simp]
lemma nonconsGrad_apply {d : ℕ} (u : (Fin d → ℝ) → Fin (d + 4) → ℝ) (x : Fin d → ℝ)
    (c : Fin (d + 4)) :
    nonconsGrad u x c =
      ∑ α : Fin d, (nonconsTensorDir α (u x) *ᵥ fderiv ℝ u x (Pi.single α 1)) c := by
  simp [nonconsGrad_def, Finset.sum_apply]

/-- Jacobian determinant `J = ∂_ξ x_0 ∂_η x_1 - ∂_η x_0 ∂_ξ x_1` of a 2D curvilinear map. -/
def jacDet (xMap : ℝ × ℝ → Fin 2 → ℝ) (ξη : ℝ × ℝ) : ℝ :=
  let dx_dξ := fderiv ℝ xMap ξη (1, 0)
  let dx_dη := fderiv ℝ xMap ξη (0, 1)
  dx_dξ 0 * dx_dη 1 - dx_dη 0 * dx_dξ 1

lemma jacDet_def (xMap : ℝ × ℝ → Fin 2 → ℝ) (ξη : ℝ × ℝ) :
    jacDet xMap ξη =
      fderiv ℝ xMap ξη (1, 0) 0 * fderiv ℝ xMap ξη (0, 1) 1 -
        fderiv ℝ xMap ξη (0, 1) 0 * fderiv ℝ xMap ξη (1, 0) 1 := by
  rfl

@[simp]
lemma jacDet_apply (xMap : ℝ × ℝ → Fin 2 → ℝ) (ξη : ℝ × ℝ) :
    jacDet xMap ξη =
      fderiv ℝ xMap ξη (1, 0) 0 * fderiv ℝ xMap ξη (0, 1) 1 -
        fderiv ℝ xMap ξη (0, 1) 0 * fderiv ℝ xMap ξη (1, 0) 1 := by
  rfl

/-- Contravariant `ξ`-metric cofactor `J ∇ξ = (∂_η x_1, -∂_η x_0)ᵀ` of a 2D curvilinear map. -/
def covMetricXi (xMap : ℝ × ℝ → Fin 2 → ℝ) (ξη : ℝ × ℝ) : Fin 2 → ℝ :=
  let dx_dη := fderiv ℝ xMap ξη (0, 1)
  ![dx_dη 1, -dx_dη 0]

lemma covMetricXi_def (xMap : ℝ × ℝ → Fin 2 → ℝ) (ξη : ℝ × ℝ) :
    covMetricXi xMap ξη = ![fderiv ℝ xMap ξη (0, 1) 1, -fderiv ℝ xMap ξη (0, 1) 0] := by
  rfl

@[simp]
lemma covMetricXi_apply (xMap : ℝ × ℝ → Fin 2 → ℝ) (ξη : ℝ × ℝ) :
    covMetricXi xMap ξη = ![fderiv ℝ xMap ξη (0, 1) 1, -fderiv ℝ xMap ξη (0, 1) 0] := by
  rfl

/-- Contravariant `η`-metric cofactor `J ∇η = (-∂_ξ x_1, ∂_ξ x_0)ᵀ` of a 2D curvilinear map. -/
def covMetricEta (xMap : ℝ × ℝ → Fin 2 → ℝ) (ξη : ℝ × ℝ) : Fin 2 → ℝ :=
  let dx_dξ := fderiv ℝ xMap ξη (1, 0)
  ![-dx_dξ 1, dx_dξ 0]

lemma covMetricEta_def (xMap : ℝ × ℝ → Fin 2 → ℝ) (ξη : ℝ × ℝ) :
    covMetricEta xMap ξη = ![-fderiv ℝ xMap ξη (1, 0) 1, fderiv ℝ xMap ξη (1, 0) 0] := by
  rfl

@[simp]
lemma covMetricEta_apply (xMap : ℝ × ℝ → Fin 2 → ℝ) (ξη : ℝ × ℝ) :
    covMetricEta xMap ξη = ![-fderiv ℝ xMap ξη (1, 0) 1, fderiv ℝ xMap ξη (1, 0) 0] := by
  rfl

/-- Continuous linear map extracting `covMetricXi` from the Fréchet derivative `Df`. -/
def covMetricXiCLM : ((ℝ × ℝ) →L[ℝ] Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ :=
  let app := ContinuousLinearMap.apply ℝ (Fin 2 → ℝ) ((0 : ℝ), (1 : ℝ))
  let p0 := (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).comp app
  let p1 := (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).comp app
  ContinuousLinearMap.pi ![p1, -p0]

/-- Continuous linear map extracting `covMetricEta` from the Fréchet derivative `Df`. -/
def covMetricEtaCLM : ((ℝ × ℝ) →L[ℝ] Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ :=
  let app := ContinuousLinearMap.apply ℝ (Fin 2 → ℝ) ((1 : ℝ), (0 : ℝ))
  let p0 := (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).comp app
  let p1 := (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).comp app
  ContinuousLinearMap.pi ![-p1, p0]

lemma covMetricXiCLM_apply (L : (ℝ × ℝ) →L[ℝ] Fin 2 → ℝ) :
    covMetricXiCLM L = ![L (0, 1) 1, -L (0, 1) 0] := by
  ext i; fin_cases i <;> simp [covMetricXiCLM]

lemma covMetricEtaCLM_apply (L : (ℝ × ℝ) →L[ℝ] Fin 2 → ℝ) :
    covMetricEtaCLM L = ![-L (1, 0) 1, L (1, 0) 0] := by
  ext i; fin_cases i <;> simp [covMetricEtaCLM]

lemma covMetricXiCLM_fderiv (xMap : ℝ × ℝ → Fin 2 → ℝ) (ξη : ℝ × ℝ) :
    covMetricXiCLM (fderiv ℝ xMap ξη) = covMetricXi xMap ξη :=
  covMetricXiCLM_apply _

lemma covMetricEtaCLM_fderiv (xMap : ℝ × ℝ → Fin 2 → ℝ) (ξη : ℝ × ℝ) :
    covMetricEtaCLM (fderiv ℝ xMap ξη) = covMetricEta xMap ξη :=
  covMetricEtaCLM_apply _

lemma norm_covMetricXiCLM_le : ‖covMetricXiCLM‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => ?_
  rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg L), covMetricXiCLM_apply]
  have hL : ‖L (0, 1)‖ ≤ ‖L‖ :=
    (L.le_opNorm _).trans_eq (by simp [Prod.norm_def])
  intro i; fin_cases i
  · exact (norm_le_pi_norm (L (0, 1)) 1).trans hL
  · simpa [norm_neg] using (norm_le_pi_norm (L (0, 1)) 0).trans hL

lemma norm_covMetricEtaCLM_le : ‖covMetricEtaCLM‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => ?_
  rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg L), covMetricEtaCLM_apply]
  have hL : ‖L (1, 0)‖ ≤ ‖L‖ :=
    (L.le_opNorm _).trans_eq (by simp [Prod.norm_def])
  intro i; fin_cases i
  · simpa [norm_neg] using (norm_le_pi_norm (L (1, 0)) 1).trans hL
  · exact (norm_le_pi_norm (L (1, 0)) 0).trans hL

lemma hasDerivAt_pair_left (ξ η : ℝ) :
    HasDerivAt (fun t : ℝ => (t, η)) (1, 0) ξ := by
  have h := ((hasFDerivAt_id (𝕜 := ℝ) ξ).prodMk (hasFDerivAt_const (𝕜 := ℝ) η ξ)).hasDerivAt
  refine h.congr_deriv ?_
  simp

lemma hasDerivAt_pair_right (ξ η : ℝ) :
    HasDerivAt (fun t : ℝ => (ξ, t)) (0, 1) η := by
  have h := ((hasFDerivAt_const (𝕜 := ℝ) ξ η).prodMk (hasFDerivAt_id (𝕜 := ℝ) η)).hasDerivAt
  refine h.congr_deriv ?_
  simp

/-- Differentiability of directional physical flux `physFlux α` away from vacuum and `Γ = 0`. -/
theorem differentiableAt_physFlux {d : ℕ} (α : Fin d) {v : Fin (d + 4) → ℝ}
    (hρ : density v ≠ 0) (hΓ : gammaParam v ≠ 0) :
    DifferentiableAt ℝ (physFlux α) v := by
  have heq : (physFlux α : (Fin (d + 4) → ℝ) → Fin (d + 4) → ℝ) =
      fun x => physFluxDot x (Pi.single α 1) := by
    ext x c; rw [physFluxDot_def]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single α]
    · simp
    · intro dir _ hdir; simp [Pi.single_eq_of_ne hdir]
    · intro hmem; exact absurd (Finset.mem_univ α) hmem
  rw [heq]
  exact (hasFDerivAt_physFluxDot hρ hΓ (Pi.single α 1)).differentiableAt

/-- Continuous Piola metric identity `∂_ξ(J ∇ξ) + ∂_η(J ∇η) = 0` for `C^2` mappings. -/
theorem covMetric_piola_identity {xMap : ℝ × ℝ → Fin 2 → ℝ} (ξ η : ℝ)
    (hx : ContDiffAt ℝ 2 xMap (ξ, η)) :
    deriv (fun ξ' => covMetricXi xMap (ξ', η)) ξ +
      deriv (fun η' => covMetricEta xMap (ξ, η')) η = 0 := by
  have hdf' : HasFDerivAt (fderiv ℝ xMap) (fderiv ℝ (fderiv ℝ xMap) (ξ, η)) (ξ, η) :=
    ((hx.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hsym : fderiv ℝ (fderiv ℝ xMap) (ξ, η) (1, 0) (0, 1) =
      fderiv ℝ (fderiv ℝ xMap) (ξ, η) (0, 1) (1, 0) :=
    (hx.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)
  have hxi : HasDerivAt (fun ξ' => covMetricXi xMap (ξ', η))
      (covMetricXiCLM (fderiv ℝ (fderiv ℝ xMap) (ξ, η) (1, 0))) ξ := by
    have hcomp := (covMetricXiCLM.hasFDerivAt.comp (ξ, η) hdf').comp_hasDerivAt ξ
      (hasDerivAt_pair_left ξ η)
    simpa [Function.comp_def, covMetricXiCLM_fderiv] using hcomp
  have heta : HasDerivAt (fun η' => covMetricEta xMap (ξ, η'))
      (covMetricEtaCLM (fderiv ℝ (fderiv ℝ xMap) (ξ, η) (0, 1))) η := by
    have hcomp := (covMetricEtaCLM.hasFDerivAt.comp (ξ, η) hdf').comp_hasDerivAt η
      (hasDerivAt_pair_right ξ η)
    simpa [Function.comp_def, covMetricEtaCLM_fderiv] using hcomp
  rw [hxi.deriv, heta.deriv, covMetricXiCLM_apply, covMetricEtaCLM_apply]
  ext i; fin_cases i
  · simp [hsym]
  · simp [hsym]

private lemma covMetric_tangent_identity (xMap : ℝ × ℝ → Fin 2 → ℝ) (ξη : ℝ × ℝ)
    (α β : Fin 2) :
    covMetricXi xMap ξη α * fderiv ℝ xMap ξη (1, 0) β +
      covMetricEta xMap ξη α * fderiv ℝ xMap ξη (0, 1) β =
      if α = β then jacDet xMap ξη else 0 := by
  fin_cases α <;> fin_cases β <;> simp [covMetricXi_apply, covMetricEta_apply,
    jacDet_apply] <;> ring

private lemma fin2_expand (v : Fin 2 → ℝ) :
    v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by
  ext i; fin_cases i <;> simp

private lemma hasDerivAt_xMap_xi {xMap : ℝ × ℝ → Fin 2 → ℝ} {ξ η : ℝ}
    (hx : DifferentiableAt ℝ xMap (ξ, η)) :
    HasDerivAt (fun ξ' => xMap (ξ', η)) (fderiv ℝ xMap (ξ, η) (1, 0)) ξ :=
  hx.hasFDerivAt.comp_hasDerivAt ξ (hasDerivAt_pair_left ξ η)

private lemma hasDerivAt_xMap_eta {xMap : ℝ × ℝ → Fin 2 → ℝ} {ξ η : ℝ}
    (hx : DifferentiableAt ℝ xMap (ξ, η)) :
    HasDerivAt (fun η' => xMap (ξ, η')) (fderiv ℝ xMap (ξ, η) (0, 1)) η :=
  hx.hasFDerivAt.comp_hasDerivAt η (hasDerivAt_pair_right ξ η)

private lemma deriv_physFluxDot_slice {xMap : ℝ × ℝ → Fin 2 → ℝ}
    {u : (Fin 2 → ℝ) → Fin 6 → ℝ} {axis : ℝ → ℝ × ℝ} {m : ℝ → Fin 2 → ℝ} {t₀ : ℝ}
    {v : ℝ × ℝ} (haxis : HasDerivAt axis v t₀) (hxd : DifferentiableAt ℝ xMap (axis t₀))
    (hu : DifferentiableAt ℝ u (xMap (axis t₀)))
    (hρ : density (u (xMap (axis t₀))) ≠ 0) (hΓ : gammaParam (u (xMap (axis t₀))) ≠ 0)
    (hm : DifferentiableAt ℝ m t₀) (c : Fin 6) :
    deriv (fun t => physFluxDot (u (xMap (axis t))) (m t) c) t₀ =
      ∑ α : Fin 2, (deriv (fun t => m t α) t₀ * physFlux α (u (xMap (axis t₀))) c +
        m t₀ α * fderiv ℝ (fun y => physFlux α (u y)) (xMap (axis t₀))
          (fderiv ℝ xMap (axis t₀) v) c) := by
  have hx := hxd.hasFDerivAt.comp_hasDerivAt t₀ haxis
  have heq : (fun t => physFluxDot (u (xMap (axis t))) (m t) c) =
      fun t => ∑ α : Fin 2, m t α * physFlux α (u (xMap (axis t))) c := by
    ext t; simp [physFluxDot_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [heq]
  refine (HasDerivAt.fun_sum fun α _ => ?_).deriv
  have hmα : HasDerivAt (fun t => m t α) (deriv (fun t => m t α) t₀) t₀ :=
    ((differentiableAt_pi.mp hm) α).hasDerivAt
  have hfComp := ((differentiableAt_physFlux α hρ hΓ).comp (xMap (axis t₀)) hu
    ).hasFDerivAt.comp_hasDerivAt t₀ hx
  have hfα := (ContinuousLinearMap.proj c : (Fin 6 → ℝ) →L[ℝ] ℝ
    ).hasFDerivAt.comp_hasDerivAt t₀ hfComp
  exact hmα.mul hfα

/-- Curvilinear physical flux divergence identity:
`∂_ξ(f(u) · J∇ξ) + ∂_η(f(u) · J∇η) = J (∇ · f(u))`. -/
theorem curvilinear_physDivFlux_eq {xMap : ℝ × ℝ → Fin 2 → ℝ}
    {u : (Fin 2 → ℝ) → Fin 6 → ℝ} {ξ η : ℝ}
    (hx : ContDiffAt ℝ 2 xMap (ξ, η)) (hu : DifferentiableAt ℝ u (xMap (ξ, η)))
    (hρ : density (u (xMap (ξ, η))) ≠ 0) (hΓ : gammaParam (u (xMap (ξ, η))) ≠ 0)
    (c : Fin 6) :
    deriv (fun ξ' => physFluxDot (u (xMap (ξ', η))) (covMetricXi xMap (ξ', η)) c) ξ +
      deriv (fun η' => physFluxDot (u (xMap (ξ, η'))) (covMetricEta xMap (ξ, η')) c) η =
      jacDet xMap (ξ, η) * physDivFlux u (xMap (ξ, η)) c := by
  have hxd : DifferentiableAt ℝ xMap (ξ, η) := hx.differentiableAt two_ne_zero
  have hdf' : DifferentiableAt ℝ (fderiv ℝ xMap) (ξ, η) :=
    (hx.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hmXi : DifferentiableAt ℝ (fun ξ' => covMetricXi xMap (ξ', η)) ξ := by
    have h := covMetricXiCLM.differentiableAt.comp ξ
      (hdf'.comp ξ (differentiableAt_id.prodMk (differentiableAt_const η)))
    simpa [Function.comp_def, covMetricXiCLM_fderiv] using h
  have hmEta : DifferentiableAt ℝ (fun η' => covMetricEta xMap (ξ, η')) η := by
    have h := covMetricEtaCLM.differentiableAt.comp η
      (hdf'.comp η ((differentiableAt_const ξ).prodMk differentiableAt_id))
    simpa [Function.comp_def, covMetricEtaCLM_fderiv] using h
  rw [deriv_physFluxDot_slice (hasDerivAt_pair_left ξ η) hxd hu hρ hΓ hmXi c,
    deriv_physFluxDot_slice (hasDerivAt_pair_right ξ η) hxd hu hρ hΓ hmEta c,
    ← Finset.sum_add_distrib]
  have hPiola := covMetric_piola_identity ξ η hx
  have hPiolaCoord : ∀ α : Fin 2,
      deriv (fun ξ' => covMetricXi xMap (ξ', η) α) ξ +
        deriv (fun η' => covMetricEta xMap (ξ, η') α) η = 0 := fun α => by
    have h1 : deriv (fun ξ' => covMetricXi xMap (ξ', η) α) ξ =
        deriv (fun ξ' => covMetricXi xMap (ξ', η)) ξ α :=
      ((ContinuousLinearMap.proj α : (Fin 2 → ℝ) →L[ℝ] ℝ
        ).hasFDerivAt.comp_hasDerivAt ξ hmXi.hasDerivAt).deriv
    have h2 : deriv (fun η' => covMetricEta xMap (ξ, η') α) η =
        deriv (fun η' => covMetricEta xMap (ξ, η')) η α :=
      ((ContinuousLinearMap.proj α : (Fin 2 → ℝ) →L[ℝ] ℝ
        ).hasFDerivAt.comp_hasDerivAt η hmEta.hasDerivAt).deriv
    rw [h1, h2]
    exact congrFun hPiola α
  have hSplit :
      (∑ α : Fin 2,
        ((deriv (fun ξ' => covMetricXi xMap (ξ', η) α) ξ * physFlux α (u (xMap (ξ, η))) c +
            covMetricXi xMap (ξ, η) α *
              fderiv ℝ (fun y => physFlux α (u y)) (xMap (ξ, η))
                (fderiv ℝ xMap (ξ, η) (1, 0)) c) +
          (deriv (fun η' => covMetricEta xMap (ξ, η') α) η * physFlux α (u (xMap (ξ, η))) c +
            covMetricEta xMap (ξ, η) α *
              fderiv ℝ (fun y => physFlux α (u y)) (xMap (ξ, η))
                (fderiv ℝ xMap (ξ, η) (0, 1)) c))) =
        ∑ α : Fin 2,
          (covMetricXi xMap (ξ, η) α *
              fderiv ℝ (fun y => physFlux α (u y)) (xMap (ξ, η))
                (fderiv ℝ xMap (ξ, η) (1, 0)) c +
            covMetricEta xMap (ξ, η) α *
              fderiv ℝ (fun y => physFlux α (u y)) (xMap (ξ, η))
                (fderiv ℝ xMap (ξ, η) (0, 1)) c) :=
    Finset.sum_congr rfl fun α _ => by
      linear_combination physFlux α (u (xMap (ξ, η))) c * hPiolaCoord α
  rw [hSplit, physDivFlux_apply, Finset.mul_sum]
  have hExpand : ∀ (L : (Fin 2 → ℝ) →L[ℝ] Fin 6 → ℝ) (v : Fin 2 → ℝ),
      L v c = v 0 * L (Pi.single 0 1) c + v 1 * L (Pi.single 1 1) c := fun L v => by
    conv_lhs => rw [fin2_expand v, map_add, map_smul, map_smul]
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hTerm : ∀ α : Fin 2,
      covMetricXi xMap (ξ, η) α *
          fderiv ℝ (fun y => physFlux α (u y)) (xMap (ξ, η)) (fderiv ℝ xMap (ξ, η) (1, 0)) c +
        covMetricEta xMap (ξ, η) α *
          fderiv ℝ (fun y => physFlux α (u y)) (xMap (ξ, η)) (fderiv ℝ xMap (ξ, η) (0, 1)) c =
        ∑ β : Fin 2,
          (covMetricXi xMap (ξ, η) α * fderiv ℝ xMap (ξ, η) (1, 0) β +
            covMetricEta xMap (ξ, η) α * fderiv ℝ xMap (ξ, η) (0, 1) β) *
            fderiv ℝ (fun y => physFlux α (u y)) (xMap (ξ, η)) (Pi.single β 1) c := fun α => by
    rw [hExpand _ (fderiv ℝ xMap (ξ, η) (1, 0)), hExpand _ (fderiv ℝ xMap (ξ, η) (0, 1)),
      Fin.sum_univ_two]
    ring
  simp_rw [hTerm, covMetric_tangent_identity]
  refine Finset.sum_congr rfl fun α _ => ?_
  fin_cases α <;> simp

/-- Curvilinear nonconservative gradient identity:
`(c(u) J∇ξ) ∂_ξ u + (c(u) J∇η) ∂_η u = J (c(u) ∇u)`. -/
theorem curvilinear_nonconsGrad_eq {xMap : ℝ × ℝ → Fin 2 → ℝ}
    {u : (Fin 2 → ℝ) → Fin 6 → ℝ} {ξ η : ℝ}
    (hx : DifferentiableAt ℝ xMap (ξ, η)) (hu : DifferentiableAt ℝ u (xMap (ξ, η)))
    (c : Fin 6) :
    (nonconsMatrix (u (xMap (ξ, η))) (covMetricXi xMap (ξ, η)) *ᵥ
        deriv (fun ξ' => u (xMap (ξ', η))) ξ +
      nonconsMatrix (u (xMap (ξ, η))) (covMetricEta xMap (ξ, η)) *ᵥ
        deriv (fun η' => u (xMap (ξ, η'))) η) c =
      jacDet xMap (ξ, η) * nonconsGrad u (xMap (ξ, η)) c := by
  have hdXi : deriv (fun ξ' => u (xMap (ξ', η))) ξ =
      fderiv ℝ u (xMap (ξ, η)) (fderiv ℝ xMap (ξ, η) (1, 0)) :=
    (hu.hasFDerivAt.comp_hasDerivAt ξ (hasDerivAt_xMap_xi hx)).deriv
  have hdEta : deriv (fun η' => u (xMap (ξ, η'))) η =
      fderiv ℝ u (xMap (ξ, η)) (fderiv ℝ xMap (ξ, η) (0, 1)) :=
    (hu.hasFDerivAt.comp_hasDerivAt η (hasDerivAt_xMap_eta hx)).deriv
  have hLin : ∀ (m : Fin 2 → ℝ) (w : Fin 6 → ℝ),
      nonconsMatrix (u (xMap (ξ, η))) m *ᵥ w =
        ∑ α : Fin 2, m α • (nonconsTensorDir α (u (xMap (ξ, η))) *ᵥ w) := fun m w => by
    rw [nonconsMatrix_def, Matrix.sum_mulVec]
    exact Finset.sum_congr rfl fun α _ => Matrix.smul_mulVec _ _ _
  rw [hdXi, hdEta, Pi.add_apply, hLin, hLin]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
  have hExpand : ∀ (v : Fin 2 → ℝ),
      fderiv ℝ u (xMap (ξ, η)) v =
        v 0 • fderiv ℝ u (xMap (ξ, η)) (Pi.single 0 1) +
        v 1 • fderiv ℝ u (xMap (ξ, η)) (Pi.single 1 1) := fun v => by
    conv_lhs => rw [fin2_expand v, map_add, map_smul, map_smul]
  have hTerm : ∀ α : Fin 2,
      covMetricXi xMap (ξ, η) α *
          (nonconsTensorDir α (u (xMap (ξ, η))) *ᵥ
            fderiv ℝ u (xMap (ξ, η)) (fderiv ℝ xMap (ξ, η) (1, 0))) c +
        covMetricEta xMap (ξ, η) α *
          (nonconsTensorDir α (u (xMap (ξ, η))) *ᵥ
            fderiv ℝ u (xMap (ξ, η)) (fderiv ℝ xMap (ξ, η) (0, 1))) c =
        ∑ β : Fin 2,
          (covMetricXi xMap (ξ, η) α * fderiv ℝ xMap (ξ, η) (1, 0) β +
            covMetricEta xMap (ξ, η) α * fderiv ℝ xMap (ξ, η) (0, 1) β) *
            (nonconsTensorDir α (u (xMap (ξ, η))) *ᵥ
              fderiv ℝ u (xMap (ξ, η)) (Pi.single β 1)) c := fun α => by
    rw [hExpand (fderiv ℝ xMap (ξ, η) (1, 0)), hExpand (fderiv ℝ xMap (ξ, η) (0, 1)),
      Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Fin.sum_univ_two]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  simp_rw [hTerm, covMetric_tangent_identity]
  rw [nonconsGrad_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  fin_cases α <;> simp

/-! ### Section 2: 1D GLL SBP Bridges, Reference Truncation, and Isoparametric Metrics -/

/-- Exact identification of `polySubmodule P` with
`Submodule.span ℝ (Set.range (Real.monomialBasis P))`. -/
theorem polySubmodule_eq_span_monomialBasis (P : ℕ) :
    polySubmodule P = Submodule.span ℝ (Set.range (Real.monomialBasis P)) := by
  apply le_antisymm
  · intro u hu
    obtain ⟨p, hp, rfl⟩ := (mem_polySubmodule_iff P u).mp hu
    have heq : (fun t : ℝ => p.eval t) =
        ∑ i : Fin (P + 1), p.coeff i.1 • Real.monomialBasis P i := by
      ext t
      rw [Polynomial.eval_eq_sum_range, Finset.sum_apply]
      rw [Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hp))]
      · rw [← Fin.sum_univ_eq_sum_range (fun k => p.coeff k * t ^ k)]
        exact Finset.sum_congr rfl fun i _ => by simp [Real.monomialBasis_apply]
      · intro k hkP hknot
        have hgt : p.natDegree < k := by
          rw [Finset.mem_range] at hkP hknot
          omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
    rw [heq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    refine (mem_polySubmodule_iff P _).mpr ⟨Polynomial.X ^ (i : ℕ), ?_, ?_⟩
    · exact (Polynomial.natDegree_X_pow_le (R := ℝ) (i : ℕ)).trans (Nat.le_of_lt_succ i.isLt)
    · ext t; simp [Real.monomialBasis_apply]

/-- Physical-interval GLL FSBP operator on `[xL, xR]` for `1 ≤ P` and `xL < xR`. -/
theorem isFSBPOperator_gll_phys {P : ℕ} (hP : 1 ≤ P) {xL xR : ℝ} (hx : xL < xR) :
    IsFSBPOperator (polySubmodule P)
      (NumericalAnalysis.DiscontinuousGalerkin.gllPhysNodes xL xR P)
      (((xR - xL) / 2) • NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights P)
      (((xR - xL) / 2)⁻¹ • gllDiffMatrix P) := by
  let x₀ : ℝ := (xL + xR) / 2
  let h₂ : ℝ := (xR - xL) / 2
  have hh₂ : 0 < h₂ := half_pos (sub_pos.mpr hx)
  have hnodes : ∀ i : Fin (P + 1),
      NumericalAnalysis.DiscontinuousGalerkin.gllPhysNodes xL xR P i =
        x₀ + h₂ * gllRefNodes P i := fun i => by
    simp only [NumericalAnalysis.DiscontinuousGalerkin.gllPhysNodes_apply, gllRefNodes_apply,
      NumericalAnalysis.DiscontinuousGalerkin.affineFromUnit_apply, x₀, h₂]; ring
  refine (isFSBPOperator_iff _ _ _ _).mpr ⟨?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨p, hp, rfl⟩ := (mem_polySubmodule_iff P u).mp hu
    let q : Polynomial ℝ := p.comp (Polynomial.C x₀ + Polynomial.C h₂ * Polynomial.X)
    have hqDeg : q.natDegree ≤ P := by
      refine Polynomial.natDegree_comp_le.trans ?_
      have hmulDeg : (Polynomial.C h₂ * Polynomial.X).natDegree ≤ 1 :=
        Polynomial.natDegree_mul_le.trans (by
          rw [Polynomial.natDegree_C, zero_add]; exact Polynomial.natDegree_X_le)
      have hlin : (Polynomial.C x₀ + Polynomial.C h₂ * Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans (by
          rw [Polynomial.natDegree_C]
          exact max_le (Nat.zero_le 1) hmulDeg)
      exact (Nat.mul_le_mul_left _ hlin).trans (by simpa using hp)
    have hqEval : (fun ξ : ℝ => q.eval ξ) = fun ξ => p.eval (x₀ + h₂ * ξ) := funext fun ξ => by
      rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
    have hqDeriv : ∀ ξ : ℝ, q.derivative.eval ξ = h₂ * p.derivative.eval (x₀ + h₂ * ξ) := by
      intro ξ
      have hlin : HasDerivAt (fun t : ℝ => x₀ + h₂ * t) h₂ ξ := by
        simpa using ((hasDerivAt_id ξ).const_mul h₂).const_add x₀
      have hcomp := (p.hasDerivAt (x₀ + h₂ * ξ)).comp ξ hlin
      have hq1 := q.hasDerivAt ξ
      rw [hqEval] at hq1
      rw [hq1.unique hcomp, mul_comm]
    ext i
    have hi := congr_fun (congr_arg (fun v => h₂⁻¹ • v) (gllDiffMatrix_mulVec_eval_poly hqDeg)) i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    rw [nodalEval_def, nodalDeriv_apply]
    simp_rw [hnodes]
    rw [(p.hasDerivAt (x₀ + h₂ * gllRefNodes P i)).deriv]
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
      show (fun j => p.eval (x₀ + h₂ * gllRefNodes P j)) =
        fun j => q.eval (gllRefNodes P j) from
          funext fun j => (congrFun hqEval (gllRefNodes P j)).symm]
    change h₂⁻¹ * (gllDiffMatrix P *ᵥ fun j => q.eval (gllRefNodes P j)) i = _
    rw [hi, hqDeriv (gllRefNodes P i), ← mul_assoc, inv_mul_cancel₀ hh₂.ne', one_mul]
  · intro i
    exact mul_pos hh₂ (NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights_pos hP i)
  · have hstiff : stiffnessMatrix
        (h₂ • NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights P)
        (h₂⁻¹ • gllDiffMatrix P) =
        stiffnessMatrix (NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights P)
          (gllDiffMatrix P) := by
      ext i j
      simp only [stiffnessMatrix_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
      calc (h₂ * NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights P i) *
            (h₂⁻¹ * gllDiffMatrix P i j)
          = (h₂ * h₂⁻¹) * (NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights P i *
              gllDiffMatrix P i j) := by ring
        _ = NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights P i *
              gllDiffMatrix P i j := by rw [mul_inv_cancel₀ hh₂.ne', one_mul]
    rw [hstiff]
    exact gll_sbp_identity hP

/-- Norm-boundedness of the scaled GLL differentiation matrix family `((xR - xL) / 2)⁻¹ • D`. -/
theorem isNormBoundedFamily_gll {ι : Type*} {l : Filter ι} (P : ℕ) {xL xR h : ι → ℝ}
    {c : ℝ} (hc : 0 < c) (hgeom : ∀ᶠ n in l, 0 < h n ∧ c * h n ≤ xR n - xL n) :
    IsNormBoundedFamily l (fun _ => P + 1)
      (fun n => ((xR n - xL n) / 2)⁻¹ • gllDiffMatrix P) h := by
  refine ⟨(2 / c) * matrixLinftyNorm (gllDiffMatrix P),
    mul_nonneg (div_nonneg (by norm_num) hc.le) (matrixLinftyNorm_nonneg _), ?_⟩
  refine hgeom.mono fun n ⟨hhpos, hlen⟩ => ⟨hhpos, ?_⟩
  have hpos_len : 0 < (xR n - xL n) / 2 := by nlinarith
  have hbound : ((xR n - xL n) / 2)⁻¹ ≤ (2 / c) * (h n)⁻¹ := by
    have hinv := inv_anti₀ (by positivity) (show c * h n / 2 ≤ (xR n - xL n) / 2 by linarith)
    exact hinv.trans_eq (by field_simp [hc.ne', hhpos.ne'])
  rw [matrixLinftyNorm_le_iff (mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hc.le)
    (matrixLinftyNorm_nonneg _)) (inv_pos.mpr hhpos).le)]
  intro i
  simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hpos_len),
    ← Finset.mul_sum]
  calc ((xR n - xL n) / 2)⁻¹ * ∑ j : Fin (P + 1), |gllDiffMatrix P i j|
      ≤ ((xR n - xL n) / 2)⁻¹ * matrixLinftyNorm (gllDiffMatrix P) :=
        mul_le_mul_of_nonneg_left (sum_abs_row_le_matrixLinftyNorm _ i) (inv_pos.mpr hpos_len).le
    _ ≤ ((2 / c) * (h n)⁻¹) * matrixLinftyNorm (gllDiffMatrix P) :=
        mul_le_mul_of_nonneg_right hbound (matrixLinftyNorm_nonneg _)
    _ = (2 / c) * matrixLinftyNorm (gllDiffMatrix P) * (h n)⁻¹ := by ring

/-- Polynomial design order `P` for physical GLL SBP operators on quasi-uniform meshes. -/
theorem hasDesignOrder_gll {ι : Type*} {l : Filter ι} {P : ℕ} (hP : 1 ≤ P)
    {a b c : ℝ} (hc : 0 < c) {xL xR h : ι → ℝ}
    (hgeom : ∀ᶠ n in l, 0 < h n ∧ xL n ∈ Set.Icc a b ∧ xR n ∈ Set.Icc a b ∧
      c * h n ≤ xR n - xL n ∧ xR n - xL n ≤ h n) :
    HasDesignOrder l (fun _ => P + 1)
      (fun n => NumericalAnalysis.DiscontinuousGalerkin.gllPhysNodes (xL n) (xR n) P)
      (fun n => ((xR n - xL n) / 2)⁻¹ • gllDiffMatrix P) h P := by
  refine hasDesignOrder_of_monomialBasis (a := a) (b := b) (xL := xL) (xR := xR)
    (pW := fun n => ((xR n - xL n) / 2) • NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights P)
    ?_ ?_ (isNormBoundedFamily_gll P hc (hgeom.mono fun n hn => ⟨hn.1, hn.2.2.2.1⟩))
  · refine hgeom.mono fun n ⟨hhpos, hxL, hxR, hlower, hupper⟩ => ?_
    have hlt : xL n < xR n := by nlinarith
    refine ⟨⟨by omega, NumericalAnalysis.DiscontinuousGalerkin.strictMono_gllPhysNodes hlt hP,
      ?_, ?_⟩, hxL, hxR, hupper⟩
    · simp [NumericalAnalysis.DiscontinuousGalerkin.gllPhysNodes_zero]
    · simp only [Nat.add_sub_cancel]
      exact NumericalAnalysis.DiscontinuousGalerkin.gllPhysNodes_last (xL n) (xR n) hP
  · refine hgeom.mono fun n ⟨hhpos, _, _, hlower, _⟩ => ?_
    have hlt : xL n < xR n := by nlinarith
    rw [← polySubmodule_eq_span_monomialBasis P]
    exact isFSBPOperator_gll_phys hP hlt

/-- Reference truncation error bound for `gllDiffMatrix P` on `[-1, 1]` with constant
independent of `g` and `M`. -/
theorem gllDiffMatrix_truncation_le {P : ℕ} (hP : 1 ≤ P) :
    ∃ C_P ≥ 0, ∀ g : ℝ → ℝ,
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ContDiffAt ℝ (P + 1) g y) →
      ∀ M ≥ 0, (∀ y ∈ Set.Icc (-1 : ℝ) 1, |iteratedDeriv (P + 1) g y| ≤ M) →
      ∀ i : Fin (P + 1),
        |(gllDiffMatrix P *ᵥ nodalEval (gllRefNodes P) g) i - deriv g (gllRefNodes P i)| ≤
          C_P * M := by
  refine ⟨matrixLinftyNorm (gllDiffMatrix P) * (2 ^ (P + 1) / ((P + 1)! : ℝ)) +
      2 ^ P / (P ! : ℝ),
    add_nonneg (mul_nonneg (matrixLinftyNorm_nonneg _) (by positivity)) (by positivity), ?_⟩
  intro g hg M hM hBound i
  let f : ℝ → ℝ := Real.taylorPolyAt g P 0
  have hf : f ∈ polySubmodule P := (mem_polySubmodule_iff P f).mpr
    ⟨Real.taylorPoly g P 0, Real.natDegree_taylorPoly_le g P 0,
      funext (Real.taylorPoly_eval g P 0)⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hM0 : 0 ≤ M * (2 : ℝ) ^ (P + 1) / ((P + 1)! : ℝ) := by positivity
  have hgf : ∀ j : Fin (P + 1),
      |g (gllRefNodes P j) - f (gllRefNodes P j)| ≤ M * (2 : ℝ) ^ (P + 1) / ((P + 1)! : ℝ) :=
    fun j => by
      simpa only [f, show (1 : ℝ) - (-1 : ℝ) = 2 by norm_num] using
        Real.abs_sub_taylorPolyAt_le_diam h0 (gllRefNodes_mem_Icc P j) hg hBound
  have hd : |deriv g (gllRefNodes P i) - deriv f (gllRefNodes P i)| ≤
      M * (2 : ℝ) ^ P / (P ! : ℝ) := by
    simpa only [f, show (1 : ℝ) - (-1 : ℝ) = 2 by norm_num] using
      Real.abs_deriv_sub_deriv_taylorPolyAt_le_diam h0 (gllRefNodes_mem_Icc P i) hg hBound
  exact (abs_mulVec_sub_deriv_le (isFSBPOperator_gll hP) hf hM0 hgf i hd).trans_eq (by ring)

/-- Isoparametric 2D GLL coordinate map `x(ξ, η) = ∑ a, b, φ^{ab}(ξ, η) x_{ab}`. -/
def isoparametricMap {P : ℕ} (xNodes : Fin (P + 1) → Fin (P + 1) → Fin 2 → ℝ)
    (ξη : ℝ × ℝ) : Fin 2 → ℝ :=
  ∑ a : Fin (P + 1), ∑ b : Fin (P + 1), lagrange2D P a b ξη.1 ξη.2 • xNodes a b

lemma isoparametricMap_def {P : ℕ} (xNodes : Fin (P + 1) → Fin (P + 1) → Fin 2 → ℝ) :
    isoparametricMap xNodes = fun ξη =>
      ∑ a : Fin (P + 1), ∑ b : Fin (P + 1), lagrange2D P a b ξη.1 ξη.2 • xNodes a b := by
  rfl

@[simp]
lemma isoparametricMap_apply {P : ℕ} (xNodes : Fin (P + 1) → Fin (P + 1) → Fin 2 → ℝ)
    (ξη : ℝ × ℝ) :
    isoparametricMap xNodes ξη =
      ∑ a : Fin (P + 1), ∑ b : Fin (P + 1), lagrange2D P a b ξη.1 ξη.2 • xNodes a b := by
  rfl

/-- Discrete Kopriva `ξ`-metric cofactor on nodal coordinates `xNodes`. -/
def isoMetricXi {P : ℕ} (xNodes : Fin (P + 1) → Fin (P + 1) → Fin 2 → ℝ)
    (i j : Fin (P + 1)) : Fin 2 → ℝ :=
  let dx_dη := ∑ k : Fin (P + 1), gllDiffMatrix P j k • xNodes i k
  ![dx_dη 1, -dx_dη 0]

lemma isoMetricXi_def {P : ℕ} (xNodes : Fin (P + 1) → Fin (P + 1) → Fin 2 → ℝ)
    (i j : Fin (P + 1)) :
    isoMetricXi xNodes i j =
      ![(∑ k : Fin (P + 1), gllDiffMatrix P j k • xNodes i k) 1,
        -(∑ k : Fin (P + 1), gllDiffMatrix P j k • xNodes i k) 0] := by
  rfl

@[simp]
lemma isoMetricXi_apply {P : ℕ} (xNodes : Fin (P + 1) → Fin (P + 1) → Fin 2 → ℝ)
    (i j : Fin (P + 1)) :
    isoMetricXi xNodes i j =
      ![(∑ k : Fin (P + 1), gllDiffMatrix P j k • xNodes i k) 1,
        -(∑ k : Fin (P + 1), gllDiffMatrix P j k • xNodes i k) 0] := by
  rfl

/-- Discrete Kopriva `η`-metric cofactor on nodal coordinates `xNodes`. -/
def isoMetricEta {P : ℕ} (xNodes : Fin (P + 1) → Fin (P + 1) → Fin 2 → ℝ)
    (i j : Fin (P + 1)) : Fin 2 → ℝ :=
  let dx_dξ := ∑ k : Fin (P + 1), gllDiffMatrix P i k • xNodes k j
  ![-dx_dξ 1, dx_dξ 0]

lemma isoMetricEta_def {P : ℕ} (xNodes : Fin (P + 1) → Fin (P + 1) → Fin 2 → ℝ)
    (i j : Fin (P + 1)) :
    isoMetricEta xNodes i j =
      ![-(∑ k : Fin (P + 1), gllDiffMatrix P i k • xNodes k j) 1,
        (∑ k : Fin (P + 1), gllDiffMatrix P i k • xNodes k j) 0] := by
  rfl

@[simp]
lemma isoMetricEta_apply {P : ℕ} (xNodes : Fin (P + 1) → Fin (P + 1) → Fin 2 → ℝ)
    (i j : Fin (P + 1)) :
    isoMetricEta xNodes i j =
      ![-(∑ k : Fin (P + 1), gllDiffMatrix P i k • xNodes k j) 1,
        (∑ k : Fin (P + 1), gllDiffMatrix P i k • xNodes k j) 0] := by
  rfl

/-- Discrete Kopriva cofactors on `xNodes` satisfy the discrete metric identities eq. (24) and
coincide with `covMetricXi` / `covMetricEta` of `isoparametricMap xNodes` at all GLL nodes. -/
theorem isoparametric_metric_identities {P : ℕ}
    (xNodes : Fin (P + 1) → Fin (P + 1) → Fin 2 → ℝ) :
    (∀ i j : Fin (P + 1),
      ∑ k : Fin (P + 1),
        (gllDiffMatrix P i k • isoMetricXi xNodes k j +
          gllDiffMatrix P j k • isoMetricEta xNodes i k) = 0) ∧
    (∀ i j : Fin (P + 1),
      isoMetricXi xNodes i j =
        covMetricXi (isoparametricMap xNodes) (gllRefNodes P i, gllRefNodes P j) ∧
      isoMetricEta xNodes i j =
        covMetricEta (isoparametricMap xNodes) (gllRefNodes P i, gllRefNodes P j)) := by
  have hinj : Set.InjOn (gllRefNodes P) (Finset.univ : Finset (Fin (P + 1))) :=
    (injective_gllRefNodes P).injOn
  have hDiff : Differentiable ℝ (isoparametricMap xNodes) := by
    refine differentiable_pi.mpr fun comp => ?_
    have heq : (fun ξη : ℝ × ℝ => isoparametricMap xNodes ξη comp) =
        fun ξη => ∑ a : Fin (P + 1), ∑ b : Fin (P + 1),
          ((Lagrange.basis Finset.univ (gllRefNodes P) a).eval ξη.1 *
            (Lagrange.basis Finset.univ (gllRefNodes P) b).eval ξη.2) * xNodes a b comp := by
      ext ξη
      simp [isoparametricMap_apply, lagrange2D_apply,
        NumericalAnalysis.DiscontinuousGalerkin.tensorLagrange2D_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
    rw [heq]
    exact Differentiable.fun_sum fun a _ => Differentiable.fun_sum fun b _ =>
      ((((Lagrange.basis Finset.univ (gllRefNodes P) a).differentiable).comp
        differentiable_fst).mul
        (((Lagrange.basis Finset.univ (gllRefNodes P) b).differentiable).comp
          differentiable_snd)).mul_const _
  constructor
  · intro i j
    ext comp
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      isoMetricXi_apply, isoMetricEta_apply]
    have h01 : ∀ α : Fin 2,
        (∑ k : Fin (P + 1),
          (gllDiffMatrix P i k * ∑ l : Fin (P + 1), gllDiffMatrix P j l * xNodes k l α -
            gllDiffMatrix P j k * ∑ l : Fin (P + 1), gllDiffMatrix P i l * xNodes l k α)) = 0 :=
      fun α => by
        simp_rw [Finset.mul_sum, Finset.sum_sub_distrib]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun k l => gllDiffMatrix P j k * (gllDiffMatrix P i l * xNodes l k α))]
        refine sub_eq_zero.mpr (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
          by ring)
    fin_cases comp
    · simpa [sub_eq_add_neg, mul_neg] using h01 1
    · have h0' := neg_eq_zero.mpr (h01 0)
      simp only [← Finset.sum_neg_distrib, neg_sub] at h0'
      simpa [sub_eq_add_neg, mul_neg, add_comm] using h0'
  · intro i j
    have hd_xi : fderiv ℝ (isoparametricMap xNodes) (gllRefNodes P i, gllRefNodes P j) (1, 0) =
        ∑ k : Fin (P + 1), gllDiffMatrix P i k • xNodes k j := by
      rw [← (hasDerivAt_xMap_xi (hDiff _)).deriv]
      have hder : HasDerivAt (fun ξ' => isoparametricMap xNodes (ξ', gllRefNodes P j))
          (∑ a : Fin (P + 1), ∑ b : Fin (P + 1),
            (gllDiffMatrix P i a * if b = j then 1 else 0) • xNodes a b) (gllRefNodes P i) := by
        have heq : (fun ξ' => isoparametricMap xNodes (ξ', gllRefNodes P j)) =
            fun ξ' => ∑ a : Fin (P + 1), ∑ b : Fin (P + 1),
              ((Lagrange.basis Finset.univ (gllRefNodes P) a).eval ξ' *
                (Lagrange.basis Finset.univ (gllRefNodes P) b).eval (gllRefNodes P j)) •
                  xNodes a b := by
          ext ξ'
          simp [isoparametricMap_apply, lagrange2D_apply,
            NumericalAnalysis.DiscontinuousGalerkin.tensorLagrange2D_apply]
        rw [heq]
        refine HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ =>
          (((Lagrange.basis Finset.univ (gllRefNodes P) a).hasDerivAt (gllRefNodes P i)
            |>.mul_const _).smul_const _).congr_deriv ?_
        by_cases hbj : b = j
        · subst hbj; simp [Lagrange.eval_basis_self hinj (Finset.mem_univ b), gllDiffMatrix_apply]
        · rw [Lagrange.eval_basis_of_ne hbj (Finset.mem_univ j)]
          simp [hbj]
      rw [hder.deriv]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single j (fun b _ hbj => by simp [hbj])
        (fun hm => absurd (Finset.mem_univ j) hm)]
      simp
    have hd_eta : fderiv ℝ (isoparametricMap xNodes) (gllRefNodes P i, gllRefNodes P j) (0, 1) =
        ∑ k : Fin (P + 1), gllDiffMatrix P j k • xNodes i k := by
      rw [← (hasDerivAt_xMap_eta (hDiff _)).deriv]
      have hder : HasDerivAt (fun η' => isoparametricMap xNodes (gllRefNodes P i, η'))
          (∑ a : Fin (P + 1), ∑ b : Fin (P + 1),
            ((if a = i then 1 else 0) * gllDiffMatrix P j b) • xNodes a b) (gllRefNodes P j) := by
        have heq : (fun η' => isoparametricMap xNodes (gllRefNodes P i, η')) =
            fun η' => ∑ a : Fin (P + 1), ∑ b : Fin (P + 1),
              ((Lagrange.basis Finset.univ (gllRefNodes P) a).eval (gllRefNodes P i) *
                (Lagrange.basis Finset.univ (gllRefNodes P) b).eval η') •
                  xNodes a b := by
          ext η'
          simp [isoparametricMap_apply, lagrange2D_apply,
            NumericalAnalysis.DiscontinuousGalerkin.tensorLagrange2D_apply]
        rw [heq]
        refine HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ =>
          (((Lagrange.basis Finset.univ (gllRefNodes P) b).hasDerivAt (gllRefNodes P j)
            |>.const_mul _).smul_const _).congr_deriv ?_
        by_cases hai : a = i
        · subst hai; simp [Lagrange.eval_basis_self hinj (Finset.mem_univ a), gllDiffMatrix_apply]
        · rw [Lagrange.eval_basis_of_ne hai (Finset.mem_univ i)]
          simp [hai]
      rw [hder.deriv,
        Finset.sum_eq_single i (fun a _ hai => Finset.sum_eq_zero fun _ _ => by simp [hai])
        (fun hm => absurd (Finset.mem_univ i) hm)]
      refine Finset.sum_congr rfl fun b _ => by simp
    exact ⟨by rw [isoMetricXi_apply, covMetricXi_apply, hd_eta],
      by rw [isoMetricEta_apply, covMetricEta_apply, hd_xi]⟩

end

end Papers.arxiv_2203_11184
