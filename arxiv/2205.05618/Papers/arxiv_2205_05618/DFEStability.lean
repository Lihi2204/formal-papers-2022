module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. K. K. Vamsi, C. Bishal Chhetri, D. Bhanu
   Prakash, Seshasainath Ch., D. Surabhi Pandey, "A Mathematical Modeling Study of COVID-19 With
   Reference to Immigration from Urban to Rural Population", arXiv:2205.05618,
   https://arxiv.org/abs/2205.05618. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05618.ReproductionNumber
public import PaperLib.Analysis.ODE.RouthHurwitz

import PaperLib.Analysis.ODE.HyperbolicLinear
import PaperLib.Analysis.ODE.LocalStability
import PaperLib.Analysis.ODE.PlanarStability
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Stability Analysis of the Disease-Free Equilibrium `E₀`

Formalization of Chapter 4, Sections 4.1–4.2 of Vamsi et al., *A Mathematical Modeling Study of
COVID-19 With Reference to Immigration from Urban to Rural Population* (`arXiv:2205.05618`).

## Main declarations

- **Linearization at `E₀`**: `dfeUrbanInfectedBlock`, `dfeRuralInfectedBlock`,
  `charpoly_seirJacobian_dfe`, `isHurwitzStable_seirJacobian_dfe_iff`,
  `exists_pos_eigenvalue_seirJacobian_dfe_of_R0_gt_one`.
- **Local stability & nonlinear instability of `E₀`**: `dfe_localExpStable`,
  `dfe_localExpStable_globalSEIRSol`, `dfe_nonlinear_unstable_of_R0_gt_one`.
- **Global asymptotic stability of `E₀`**: `dfe_globalAttractor_of_R0_lt_one`,
  `dfe_globalAttractor_of_beta_k_lt`, `paperParams_dfe_globalAttractor`.
- **Section 4.1–4.2 witnesses & source discrepancies**: `sec422UrbanInitialTriples`,
  `sec422RuralInitialTriples`, `mkSec422State`, `sec421_baseline_converges_to_dfe`,
  `sec422_trajectories_converge_to_dfe`, `erratum_sec42_dfe_discrepancies`.

## Source correspondence & discrepancies

- `Chapters/chapter04.tex` (Sections 4.1–4.2, lines 8–128).
- Source discrepancies: (1) Table 4.2 (`paperParams p`) yields `R0 (paperParams p) < 1/100 ≠ 0.15`
  and `dfe (paperParams p) .Su ≠ 487.05` (the same discrepancy persists when `μc = 0.62`), and
  `dfe` has `Eu = Iu = 0` (`≠ 325.24, 45.29`); (2) caption `chapter04.tex:122` prints `E₁`
  instead of `E₀` when `R₀ < 1`. -/

public section

namespace Papers.arxiv_2205_05618

open Filter Function Matrix Metric Polynomial Real Set
open scoped Topology

private lemma continuous_coord (c : Compartment) :
    Continuous (fun y : EuclideanSpace ℝ Compartment ↦ y c) :=
  (EuclideanSpace.proj c).continuous

/-! ## 1. Jacobian Factorization and Hurwitz Threshold at `E₀` -/

section DFELinearization

/-- `2 × 2` infected urban block `(Eu, Iu)` of `seirJacobian params (dfe params)`. -/
noncomputable def dfeUrbanInfectedBlock (params : Params) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -(params.k + params.μc + params.m)
    | 0, 1 => params.β * dfePropUrban params
    | 1, 0 => params.k
    | 1, 1 => -(params.γ + params.μc)

theorem dfeUrbanInfectedBlock_def (params : Params) :
    dfeUrbanInfectedBlock params = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -(params.k + params.μc + params.m)
      | 0, 1 => params.β * dfePropUrban params
      | 1, 0 => params.k
      | 1, 1 => -(params.γ + params.μc) := by rfl

/-- `2 × 2` infected rural block `(Er, Ir)` of `seirJacobian params (dfe params)`. -/
noncomputable def dfeRuralInfectedBlock (params : Params) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -(params.k + params.μc)
    | 0, 1 => params.β * dfePropRural params
    | 1, 0 => params.k
    | 1, 1 => -(params.γ + params.μc)

theorem dfeRuralInfectedBlock_def (params : Params) :
    dfeRuralInfectedBlock params = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -(params.k + params.μc)
      | 0, 1 => params.β * dfePropRural params
      | 1, 0 => params.k
      | 1, 1 => -(params.γ + params.μc) := by rfl

private def dfeBlockOrder : Compartment → ℕ
  | .Ru => 0
  | .Rr => 1
  | .Qr => 2
  | .Sr => 3
  | .Su => 4
  | .Er => 5 | .Ir => 5
  | .Eu => 6 | .Iu => 6

private lemma seirJacobian_dfe_blockTriangular (params : Params) :
    (seirJacobian params (dfe params)).BlockTriangular dfeBlockOrder := by
  intro i j hij
  cases i <;> cases j <;>
    simp only [dfeBlockOrder, seirJacobian_apply, dfe_Iu, dfe_Ir,
      mul_zero, zero_mul, zero_div, sub_zero, zero_sub, add_zero] at hij ⊢ <;>
    omega

private lemma charpoly_fin_one_eq (M : Matrix (Fin 1) (Fin 1) ℝ) :
    M.charpoly = X - C (M 0 0) := by
  rw [Matrix.charpoly, Matrix.det_fin_one]
  simp

private def dfeSingletonEquiv (c : Compartment) (k : ℕ)
    (hk : ∀ d, dfeBlockOrder d = k ↔ d = c) : { d // dfeBlockOrder d = k } ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ⟨c, (hk c).mpr rfl⟩
  left_inv x := Subtype.ext ((hk x.1).mp x.2).symm
  right_inv i := by fin_cases i; rfl

private def dfePairEquiv (c₀ c₁ : Compartment) (hne : c₀ ≠ c₁) (k : ℕ)
    (hk : ∀ d, dfeBlockOrder d = k ↔ d = c₀ ∨ d = c₁) :
    { d // dfeBlockOrder d = k } ≃ Fin 2 where
  toFun x := if x.1 = c₀ then 0 else 1
  invFun i := match i with
    | 0 => ⟨c₀, (hk c₀).mpr (Or.inl rfl)⟩
    | 1 => ⟨c₁, (hk c₁).mpr (Or.inr rfl)⟩
  left_inv x := by
    ext
    rcases (hk x.1).mp x.2 with h0 | h1
    · simp [h0]
    · simp [h1, hne.symm]
  right_inv i := by fin_cases i <;> simp [hne.symm]

private lemma seirJacobian_dfe_N_sq_cancel {params : Params} (hN : totalPop (dfe params) ≠ 0)
    (c : Compartment) :
    params.β * (dfe params c * totalPop (dfe params) / totalPop (dfe params) ^ 2) =
      params.β * (dfe params c / totalPop (dfe params)) := by
  field_simp [hN]

/-- Exact block factorization of the `9 × 9` characteristic polynomial of `seirJacobian` at
`dfe params` when `params.IsBiological` and `0 < params.b₁`. -/
theorem charpoly_seirJacobian_dfe {params : Params} (hp : params.IsBiological)
    (hb₁ : 0 < params.b₁) :
    (seirJacobian params (dfe params)).charpoly =
      (X + C (params.μc + params.m)) * (X + C params.μc) ^ 3 * (X + C params.d₁) *
        (dfeUrbanInfectedBlock params).charpoly * (dfeRuralInfectedBlock params).charpoly := by
  have hN : totalPop (dfe params) ≠ 0 := (totalPop_dfe_pos hp hb₁).ne'
  have hbt := (seirJacobian_dfe_blockTriangular params).charpoly
  have himg : Finset.image dfeBlockOrder Finset.univ = {0, 1, 2, 3, 4, 5, 6} := by decide
  rw [himg] at hbt
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton]
    at hbt
  have hsing : ∀ (c : Compartment) (k : ℕ) (hk : ∀ d, dfeBlockOrder d = k ↔ d = c),
      ((seirJacobian params (dfe params)).toSquareBlock dfeBlockOrder k).charpoly =
        X - C (seirJacobian params (dfe params) c c) := fun c k hk ↦ by
    let e := dfeSingletonEquiv c k hk
    rw [← Matrix.charpoly_reindex e, charpoly_fin_one_eq]
    simp [Matrix.toSquareBlock_def, e, dfeSingletonEquiv]
  have h0 : ((seirJacobian params (dfe params)).toSquareBlock dfeBlockOrder 0).charpoly =
      X + C params.μc := by
    rw [hsing .Ru 0 (by intro d; cases d <;> decide)]; simp [sub_eq_add_neg]
  have h1 : ((seirJacobian params (dfe params)).toSquareBlock dfeBlockOrder 1).charpoly =
      X + C params.μc := by
    rw [hsing .Rr 1 (by intro d; cases d <;> decide)]; simp [sub_eq_add_neg]
  have h2 : ((seirJacobian params (dfe params)).toSquareBlock dfeBlockOrder 2).charpoly =
      X + C params.d₁ := by
    rw [hsing .Qr 2 (by intro d; cases d <;> decide)]; simp [sub_eq_add_neg]
  have h3 : ((seirJacobian params (dfe params)).toSquareBlock dfeBlockOrder 3).charpoly =
      X + C params.μc := by
    rw [hsing .Sr 3 (by intro d; cases d <;> decide)]; simp [sub_eq_add_neg]
  have h4 : ((seirJacobian params (dfe params)).toSquareBlock dfeBlockOrder 4).charpoly =
      X + C (params.μc + params.m) := by
    rw [hsing .Su 4 (by intro d; cases d <;> decide)]; simp [sub_eq_add_neg]; ring
  have h5 : ((seirJacobian params (dfe params)).toSquareBlock dfeBlockOrder 5).charpoly =
      (dfeRuralInfectedBlock params).charpoly := by
    let e := dfePairEquiv .Er .Ir (by decide) 5 (by intro d; cases d <;> decide)
    rw [← Matrix.charpoly_reindex e]; congr 1; ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.toSquareBlock_def,
        Matrix.of_apply, e, dfePairEquiv, seirJacobian_apply, dfe_Ir, sub_zero,
        dfeRuralInfectedBlock, dfePropRural_def]
    · simp
    · exact seirJacobian_dfe_N_sq_cancel hN .Sr
    · simp
    · simp
  have h6 : ((seirJacobian params (dfe params)).toSquareBlock dfeBlockOrder 6).charpoly =
      (dfeUrbanInfectedBlock params).charpoly := by
    let e := dfePairEquiv .Eu .Iu (by decide) 6 (by intro d; cases d <;> decide)
    rw [← Matrix.charpoly_reindex e]; congr 1; ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.toSquareBlock_def,
        Matrix.of_apply, e, dfePairEquiv, seirJacobian_apply, dfe_Iu, sub_zero,
        dfeUrbanInfectedBlock, dfePropUrban_def]
    · simp
    · exact seirJacobian_dfe_N_sq_cancel hN .Su
    · simp
    · simp
  rw [hbt, h0, h1, h2, h3, h4, h5, h6]; ring

private lemma dfeUrbanInfectedBlock_isHurwitzStable_iff {params : Params}
    (hp : params.IsBiological) (hb₁ : 0 < params.b₁) :
    (dfeUrbanInfectedBlock params).IsHurwitzStable ↔ R0u params < 1 := by
  have _ := dfePropUrban_pos hp hb₁
  rcases hp with ⟨_, _, hμ, hm, _, _, hk, hγ, _⟩
  have hden : 0 < (params.γ + params.μc) * (params.k + params.m + params.μc) := by positivity
  rw [Matrix.isHurwitzStable_fin_two_iff]
  have htr : (dfeUrbanInfectedBlock params).trace < 0 := by
    simp [dfeUrbanInfectedBlock, Matrix.trace_fin_two]; linarith
  have hdet : 0 < (dfeUrbanInfectedBlock params).det ↔ R0u params < 1 := by
    simp only [dfeUrbanInfectedBlock, Matrix.det_fin_two, Matrix.of_apply, R0u_def,
      div_lt_one hden]
    constructor <;> intro h <;> nlinarith
  exact ⟨fun h ↦ hdet.mp h.2, fun h ↦ ⟨htr, hdet.mpr h⟩⟩

private lemma dfeRuralInfectedBlock_isHurwitzStable_iff {params : Params}
    (hp : params.IsBiological) (_hb₁ : 0 < params.b₁) :
    (dfeRuralInfectedBlock params).IsHurwitzStable ↔ R0r params < 1 := by
  rcases hp with ⟨_, _, hμ, _, _, _, hk, hγ, _⟩
  have hden : 0 < (params.γ + params.μc) * (params.k + params.μc) := by positivity
  rw [Matrix.isHurwitzStable_fin_two_iff]
  have htr : (dfeRuralInfectedBlock params).trace < 0 := by
    simp [dfeRuralInfectedBlock, Matrix.trace_fin_two]; linarith
  have hdet : 0 < (dfeRuralInfectedBlock params).det ↔ R0r params < 1 := by
    simp only [dfeRuralInfectedBlock, Matrix.det_fin_two, Matrix.of_apply, R0r_def,
      div_lt_one hden]
    constructor <;> intro h <;> nlinarith
  exact ⟨fun h ↦ hdet.mp h.2, fun h ↦ ⟨htr, hdet.mpr h⟩⟩

/-- **Threshold equivalence for linearization at `E₀`**: when `params.IsBiological` and
`0 < params.b₁`, `seirJacobian params (dfe params)` is Hurwitz stable if and only if
`R0 params < 1`. -/
theorem isHurwitzStable_seirJacobian_dfe_iff {params : Params} (hp : params.IsBiological)
    (hb₁ : 0 < params.b₁) :
    (seirJacobian params (dfe params)).IsHurwitzStable ↔ R0 params < 1 := by
  have hμ := hp.2.2.1; have hm := hp.2.2.2.1; have hd := hp.2.2.2.2.2.2.2.2
  have hchar := charpoly_seirJacobian_dfe hp hb₁
  have hBu := dfeUrbanInfectedBlock_isHurwitzStable_iff hp hb₁
  have hBr := dfeRuralInfectedBlock_isHurwitzStable_iff hp hb₁
  rw [Matrix.isHurwitzStable_iff, hchar, R0_def, max_lt_iff]
  constructor
  · intro h
    refine ⟨hBu.mp (Matrix.isHurwitzStable_iff.mpr fun z hz ↦ h z (by simp [hz])),
      hBr.mp (Matrix.isHurwitzStable_iff.mpr fun z hz ↦ h z (by simp [hz]))⟩
  · rintro ⟨hR0u, hR0r⟩ z hz
    simp only [map_mul, map_pow, map_add, aeval_X, aeval_C, mul_eq_zero,
      pow_eq_zero_iff (by norm_num : 3 ≠ 0)] at hz
    rcases hz with ((((h1 | h2) | h3) | h4) | h5)
    · rw [eq_neg_of_add_eq_zero_left h1]; norm_num; linarith
    · rw [eq_neg_of_add_eq_zero_left h2]; norm_num; exact hμ
    · rw [eq_neg_of_add_eq_zero_left h3]; norm_num; exact hd
    · exact Matrix.isHurwitzStable_iff.mp (hBu.mpr hR0u) z h4
    · exact Matrix.isHurwitzStable_iff.mp (hBr.mpr hR0r) z h5

private lemma exists_pos_charRoot_of_fin_two_det_neg (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : M.det < 0) : ∃ μ : ℝ, 0 < μ ∧ aeval (μ : ℂ) M.charpoly = 0 := by
  obtain ⟨μ, hμ, hroot⟩ := ODE.exists_pos_of_isPlanarCharRoot_of_det_neg
    (by simpa [Matrix.det_fin_two] using hdet)
  have hr := (ODE.isPlanarCharRoot_iff_charpoly M (μ : ℂ)).mpr hroot
  have hmap : M.map Complex.ofReal = M.map (algebraMap ℝ ℂ) := rfl
  rw [hmap, Matrix.charpoly_map, Polynomial.eval_map_algebraMap] at hr
  exact ⟨μ, hμ, hr⟩

/-- When `params.IsBiological`, `0 < params.b₁`, and `1 < R0 params`, the `9 × 9` Jacobian at
`dfe params` has a strictly positive real eigenvalue (and in particular is not Hurwitz stable). -/
theorem exists_pos_eigenvalue_seirJacobian_dfe_of_R0_gt_one {params : Params}
    (hp : params.IsBiological) (hb₁ : 0 < params.b₁) (hR0 : 1 < R0 params) :
    (∃ μ : ℝ, 0 < μ ∧ aeval (μ : ℂ) (seirJacobian params (dfe params)).charpoly = 0) ∧
      ¬ (seirJacobian params (dfe params)).IsHurwitzStable := by
  have hchar := charpoly_seirJacobian_dfe hp hb₁
  refine ⟨?_, fun h ↦ by have := (isHurwitzStable_seirJacobian_dfe_iff hp hb₁).mp h; linarith⟩
  have hR0_cases : 1 < R0u params ∨ 1 < R0r params := by simpa [R0_def] using hR0
  rcases hR0_cases with hR0u | hR0r
  · obtain ⟨μ, hμ, hev⟩ := exists_pos_charRoot_of_fin_two_det_neg (dfeUrbanInfectedBlock params)
      (by rcases hp with ⟨_, _, hμ, hm, _, _, hk, hγ, _⟩
          have hden : 0 < (params.γ + params.μc) * (params.k + params.m + params.μc) := by
            positivity
          rw [R0u_def, one_lt_div hden] at hR0u
          simp only [dfeUrbanInfectedBlock, Matrix.det_fin_two, Matrix.of_apply]; nlinarith)
    exact ⟨μ, hμ, by rw [hchar]; simp [hev]⟩
  · obtain ⟨μ, hμ, hev⟩ := exists_pos_charRoot_of_fin_two_det_neg (dfeRuralInfectedBlock params)
      (by rcases hp with ⟨_, _, hμ, _, _, _, hk, hγ, _⟩
          have hden : 0 < (params.γ + params.μc) * (params.k + params.μc) := by positivity
          rw [R0r_def, one_lt_div hden] at hR0r
          simp only [dfeRuralInfectedBlock, Matrix.det_fin_two, Matrix.of_apply]; nlinarith)
    exact ⟨μ, hμ, by rw [hchar]; simp [hev]⟩

end DFELinearization

/-! ## 2. Local Exponential Stability and Nonlinear Instability of `E₀` -/

section DFELocalStability

/-- **Local exponential stability of `E₀` (prescribed ball)**: when `params.IsBiological`,
`0 < params.b₁`, and `R0 params < 1`, for every radius `r > 0` there exist `δ ∈ (0, r)`, `K ≥ 1`,
and `α > 0` such that every forward SEIR solution starting within `δ` of `dfe params` stays in
`ball (dfe params) r` and decays exponentially to `dfe params`. -/
theorem dfe_localExpStable {params : Params} (hp : params.IsBiological) (hb₁ : 0 < params.b₁)
    (hR0 : R0 params < 1) {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → EuclideanSpace ℝ Compartment, ContinuousOn x (Ici 0) →
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (seirField params (x t)) (Ici 0) t) →
        ‖x 0 - dfe params‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - dfe params‖ < r ∧
          ‖x t - dfe params‖ ≤ K * Real.exp (-α * t) * ‖x 0 - dfe params‖ := by
  have hA : (Matrix.toEuclideanCLM (𝕜 := ℝ) (seirJacobian params (dfe params))).IsHurwitzStable :=
    (Matrix.isHurwitzStable_toEuclideanCLM_iff _).mpr
      ((isHurwitzStable_seirJacobian_dfe_iff hp hb₁).mpr hR0)
  exact ODE.exists_ball_localExpDecay_of_hasFDerivAt_isHurwitzStable hr (seirField_dfe hp)
    (hasFDerivAt_seirField params (mem_posPopRegion_iff.mpr (totalPop_dfe_pos hp hb₁))) hA

/-- **Local asymptotic stability of `E₀` for global SEIR solutions**: when `params.IsBiological`,
`0 < params.b₁`, and `R0 params < 1`, any `IsGlobalSEIRSol` starting sufficiently close to
`dfe params` stays near `dfe params` and satisfies `Tendsto x atTop (𝓝 (dfe params))`. -/
theorem dfe_localExpStable_globalSEIRSol {params : Params} (hp : params.IsBiological)
    (hb₁ : 0 < params.b₁) (hR0 : R0 params < 1) {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x₀ : EuclideanSpace ℝ Compartment, ‖x₀ - dfe params‖ < δ →
        ∀ x : ℝ → EuclideanSpace ℝ Compartment, IsGlobalSEIRSol params x₀ x →
          (∀ t ≥ (0 : ℝ), ‖x t - dfe params‖ < r ∧
            ‖x t - dfe params‖ ≤ K * Real.exp (-α * t) * ‖x₀ - dfe params‖) ∧
          Tendsto x atTop (𝓝 (dfe params)) := by
  obtain ⟨δ, hδ, K, hK, α, hα, hdec⟩ := dfe_localExpStable hp hb₁ hR0 hr
  refine ⟨δ, hδ, K, hK, α, hα, fun x₀ hx₀ x hx_sol ↦ ?_⟩
  have hdec' := hdec x hx_sol.continuousOn (fun t ht ↦ hx_sol.hasDerivWithinAt ht)
    (hx_sol.apply_zero.symm ▸ hx₀)
  refine ⟨by simpa only [hx_sol.apply_zero] using hdec', ?_⟩
  have h_bound : Tendsto (fun t : ℝ ↦ K * Real.exp (-α * t) * ‖x 0 - dfe params‖) atTop (𝓝 0) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα) tendsto_id)
    simpa only [mul_zero, zero_mul] using (hexp.const_mul K).mul_const ‖x 0 - dfe params‖
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ (hdec' t ht).2) h_bound)

private lemma hasDerivAt_coord_of_globalSEIRSol {params : Params}
    {x₀ : EuclideanSpace ℝ Compartment} {x : ℝ → EuclideanSpace ℝ Compartment}
    (hx : IsGlobalSEIRSol params x₀ x) (c : Compartment) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ x s c) (seirField params (x t) c) t := by
  change HasDerivAt (EuclideanSpace.proj c ∘ x) (EuclideanSpace.proj c (seirField params (x t))) t
  exact (EuclideanSpace.proj c).hasFDerivAt.comp_hasDerivAt t (hx.hasDerivAt ht)

private lemma exists_pos_root_of_planar_block (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : M.det < 0) :
    ∃ lam : ℝ, 0 < lam ∧ (lam - M 0 0) * (lam - M 1 1) = M 0 1 * M 1 0 := by
  obtain ⟨lam, hlam_pos, hroot⟩ := ODE.exists_pos_of_isPlanarCharRoot_of_det_neg
    (by simpa [Matrix.det_fin_two] using hdet)
  rw [ODE.isPlanarCharRoot_iff] at hroot
  have hr := Complex.ofReal_injective (by
    simpa using hroot :
      ((lam ^ 2 - (M 0 0 + M 1 1) * lam + (M 0 0 * M 1 1 - M 0 1 * M 1 0) : ℝ) : ℂ) = 0)
  exact ⟨lam, hlam_pos, by linear_combination hr⟩

private lemma exists_pos_root_of_R0u_gt_one {params : Params} (hp : params.IsBiological)
    (hb₁ : 0 < params.b₁) (hR0u : 1 < R0u params) :
    0 < params.k ∧ 0 < params.β ∧ ∃ lam : ℝ, 0 < lam ∧
      (lam + params.k + params.m + params.μc) * (lam + params.γ + params.μc) =
        params.k * params.β * dfePropUrban params := by
  have _ := dfePropUrban_pos hp hb₁
  rcases hp with ⟨_, hβ0, hμ, hm, _, _, hk0, hγ, _⟩
  rw [R0u_def, one_lt_div (by positivity)] at hR0u
  have hpk : 0 < params.β * dfePropUrban params * params.k := by nlinarith
  obtain ⟨lam, hlam, hroot⟩ := exists_pos_root_of_planar_block (dfeUrbanInfectedBlock params)
    (by simp [dfeUrbanInfectedBlock, Matrix.det_fin_two]; nlinarith)
  simp only [dfeUrbanInfectedBlock, Matrix.of_apply] at hroot
  exact ⟨lt_of_le_of_ne hk0 fun h ↦ by simp [← h] at hpk,
    lt_of_le_of_ne hβ0 fun h ↦ by simp [← h] at hpk, lam, hlam, by linear_combination hroot⟩

private lemma exists_pos_root_of_R0r_gt_one {params : Params} (hp : params.IsBiological)
    (hb₁ : 0 < params.b₁) (hR0r : 1 < R0r params) :
    0 < params.k ∧ 0 < params.β ∧ 0 < dfePropRural params ∧ ∃ lam : ℝ, 0 < lam ∧
      (lam + params.k + params.μc) * (lam + params.γ + params.μc) =
        params.k * params.β * dfePropRural params := by
  have hp2_nn := dfePropRural_nonneg hp hb₁
  rcases hp with ⟨_, hβ0, hμ, _, _, _, hk0, hγ, _⟩
  rw [R0r_def, one_lt_div (by positivity)] at hR0r
  have hpk : 0 < params.β * dfePropRural params * params.k := by nlinarith
  obtain ⟨lam, hlam, hroot⟩ := exists_pos_root_of_planar_block (dfeRuralInfectedBlock params)
    (by simp [dfeRuralInfectedBlock, Matrix.det_fin_two]; nlinarith)
  simp only [dfeRuralInfectedBlock, Matrix.of_apply] at hroot
  exact ⟨lt_of_le_of_ne hk0 fun h ↦ by simp [← h] at hpk,
    lt_of_le_of_ne hβ0 fun h ↦ by simp [← h] at hpk,
    lt_of_le_of_ne hp2_nn fun h ↦ by simp [← h] at hpk, lam, hlam, by linear_combination hroot⟩

private lemma exists_convex_pos_point_near {params : Params} (hp : params.IsBiological)
    (hb₁ : 0 < params.b₁) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x₀ ∈ posFeasibleRegion params, (∀ c : Compartment, 0 < x₀ c) ∧
      ‖x₀ - dfe params‖ < δ := by
  have hμd := hp.minDeathRate_pos
  let M : ℝ := params.b₁ / params.minDeathRate
  have hM : 0 < M := div_pos hb₁ hμd
  let w : EuclideanSpace ℝ Compartment :=
    mkState (M / 9) (M / 9) (M / 9) (M / 9) (M / 9) (M / 9) (M / 9) (M / 9) (M / 9)
  have hw_pos : ∀ c : Compartment, 0 < w c := fun c ↦ by
    cases c <;> (simp only [w, mkState_Su, mkState_Eu, mkState_Iu, mkState_Ru, mkState_Qr,
      mkState_Sr, mkState_Er, mkState_Ir, mkState_Rr]; positivity)
  have hw_pop : totalPop w = M := by simp [w]; ring
  let D : ℝ := ‖w - dfe params‖ + 1
  have hD : 0 < D := by positivity
  let θ : ℝ := min (1 / 2) (δ / (2 * D))
  have hθ0 : 0 < θ := lt_min (by norm_num) (div_pos hδ (by positivity))
  have hθ1 : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let x₀ : EuclideanSpace ℝ Compartment := (1 - θ) • dfe params + θ • w
  refine ⟨x₀, ⟨⟨fun c ↦ ?_, ?_⟩, mem_posPopRegion_iff.mpr ?_⟩, fun c ↦ ?_, ?_⟩
  · have h1 := (dfe_mem_feasibleRegion hp).1 c; have h2 := (hw_pos c).le
    change 0 ≤ (1 - θ) * dfe params c + θ * w c; nlinarith
  · rw [totalPop_add, totalPop_smul, totalPop_smul, hw_pop]
    have hle := (dfe_mem_feasibleRegion hp).2
    change (1 - θ) * totalPop (dfe params) + θ * M ≤ M; nlinarith
  · rw [totalPop_add, totalPop_smul, totalPop_smul, hw_pop]
    have hd_pos := totalPop_dfe_pos hp hb₁; nlinarith
  · have h1 := (dfe_mem_feasibleRegion hp).1 c
    change 0 < (1 - θ) * dfe params c + θ * w c; nlinarith [hw_pos c]
  · have hsub : x₀ - dfe params = θ • (w - dfe params) := by dsimp [x₀]; module
    rw [hsub, norm_smul, Real.norm_of_nonneg hθ0.le]
    have h1 : θ * ‖w - dfe params‖ < (δ / (2 * D)) * D :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left (by linarith [norm_nonneg (w - dfe params)])
          (div_pos hδ (by positivity)))
    have h2 : (δ / (2 * D)) * D = δ / 2 := by field_simp [hD.ne']
    linarith

private lemma not_stay_in_ball_of_exp_growth {V : EuclideanSpace ℝ Compartment → ℝ}
    {x₀ xeq : EuclideanSpace ℝ Compartment} {x : ℝ → EuclideanSpace ℝ Compartment}
    {r α : ℝ} (hα : 0 < α) (hV_pos : 0 < V x₀)
    (hV_bound : ∃ C > 0, ∀ y, |V y| ≤ C * ‖y - xeq‖)
    (hx0 : x 0 = x₀) (hcont : ContinuousOn (fun t ↦ V (x t)) (Ici 0))
    (hderiv : ∀ t > 0, HasDerivAt (fun s ↦ V (x s)) ((deriv (fun s ↦ V (x s))) t) t)
    (hgrow : ∀ t > 0, (∀ s ∈ Ici 0, ‖x s - xeq‖ < r) →
      α * V (x t) ≤ deriv (fun s ↦ V (x s)) t)
    (hall : ∀ t ∈ Ici 0, ‖x t - xeq‖ < r) : False := by
  obtain ⟨C, _, hC⟩ := hV_bound
  have hle : ∀ t ≥ (0 : ℝ), V x₀ * Real.exp (α * t) ≤ V (x t) := fun t ht ↦ by
    have hcomp := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht (q := fun _ ↦ -α)
      (hcont.mono Icc_subset_Ici_self) continuousOn_const intervalIntegrable_const
      (fun s hs ↦ hderiv s hs.1) (fun s hs ↦ by linarith [hgrow s hs.1 hall])
    simp only [hx0, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hcomp
    rwa [mul_neg, neg_neg, mul_comm t α] at hcomp
  have h_tend : Tendsto (fun t : ℝ ↦ V x₀ * Real.exp (α * t)) atTop atTop :=
    Tendsto.const_mul_atTop hV_pos
      (Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hα tendsto_id))
  obtain ⟨t, ht0, ht_gt⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (h_tend.eventually_gt_atTop (C * r))).exists
  have hV_le : V (x t) ≤ C * r :=
    (le_abs_self _).trans ((hC (x t)).trans (by gcongr; exact (hall t ht0).le))
  linarith [hle t ht0]

private lemma dfe_nonlinear_unstable_pair {params : Params} (hp : params.IsBiological)
    (hb₁ : 0 < params.b₁) (hk : 0 < params.k) (hβ : 0 < params.β)
    (cS cE cI : Compartment) (hcE_dfe : dfe params cE = 0) (hcI_dfe : dfe params cI = 0)
    (dE bM lam : ℝ) (hbM : 0 ≤ bM) (hlam : 0 < lam) (ha : 0 < lam + dE)
    (hlam_eq : (lam + dE) * (lam + params.γ + params.μc) =
      params.k * params.β * (dfe params cS / totalPop (dfe params)))
    (hderivE : ∀ ⦃x₀ x⦄, IsGlobalSEIRSol params x₀ x → ∀ t > (0 : ℝ),
      HasDerivAt (fun s ↦ x s cE)
        (bM * x t .Eu + params.β * (x t cS / totalPop (x t)) * x t cI - dE * x t cE) t)
    (hderivI : ∀ ⦃x₀ x⦄, IsGlobalSEIRSol params x₀ x → ∀ t > (0 : ℝ),
      HasDerivAt (fun s ↦ x s cI) (params.k * x t cE - (params.γ + params.μc) * x t cI) t) :
    ∃ r > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ x₀ ∈ posFeasibleRegion params,
      (∀ c : Compartment, 0 < x₀ c) ∧ ‖x₀ - dfe params‖ < δ ∧
      ∃ x : ℝ → EuclideanSpace ℝ Compartment, IsGlobalSEIRSol params x₀ x ∧
        ∃ t ≥ (0 : ℝ), r ≤ ‖x t - dfe params‖ := by
  have hdfe_pop := totalPop_dfe_pos hp hb₁
  let a : ℝ := lam + dE
  let η : ℝ := lam * a / (2 * params.k * params.β)
  have hη : 0 < η := by positivity
  have hcont : ContinuousAt (fun y : EuclideanSpace ℝ Compartment ↦ y cS / totalPop y)
      (dfe params) :=
    (continuous_coord cS).continuousAt.div continuous_totalPop.continuousAt hdfe_pop.ne'
  obtain ⟨r, hr, hr_ball⟩ := Metric.continuousAt_iff.mp hcont η hη
  refine ⟨r, hr, fun δ hδ ↦ ?_⟩
  obtain ⟨x₀, hx₀_mem, hx₀_pos, hx₀_dist⟩ := exists_convex_pos_point_near hp hb₁ hδ
  obtain ⟨x, hx_sol, -, -⟩ := existsUnique_globalSEIRSol_pos hp hx₀_pos
  refine ⟨x₀, hx₀_mem, hx₀_pos, hx₀_dist, x, hx_sol, ?_⟩
  by_contra hstay; push Not at hstay
  let V : EuclideanSpace ℝ Compartment → ℝ := fun y ↦ params.k * y cE + a * y cI
  have hV_pos : 0 < V x₀ := by have := hx₀_pos cE; have := hx₀_pos cI; positivity
  have hV_bound : ∃ C > 0, ∀ y, |V y| ≤ C * ‖y - dfe params‖ := by
    refine ⟨params.k + a, by positivity, fun y ↦ ?_⟩
    have h1 : |y cE| ≤ ‖y - dfe params‖ := by
      simpa [hcE_dfe] using abs_coord_le_norm (y - dfe params) cE
    have h2 : |y cI| ≤ ‖y - dfe params‖ := by
      simpa [hcI_dfe] using abs_coord_le_norm (y - dfe params) cI
    calc |params.k * y cE + a * y cI| ≤ |params.k * y cE| + |a * y cI| := abs_add_le _ _
      _ = params.k * |y cE| + a * |y cI| := by
          rw [abs_mul, abs_of_pos hk, abs_mul, abs_of_pos ha]
      _ ≤ params.k * ‖y - dfe params‖ + a * ‖y - dfe params‖ := by gcongr
      _ = (params.k + a) * ‖y - dfe params‖ := by ring
  have hV_cont : ContinuousOn (fun t ↦ V (x t)) (Ici 0) :=
    (continuousOn_const.mul ((continuous_coord cE).comp_continuousOn hx_sol.continuousOn)).add
      (continuousOn_const.mul ((continuous_coord cI).comp_continuousOn hx_sol.continuousOn))
  have hV_deriv : ∀ t > (0 : ℝ), HasDerivAt (fun s ↦ V (x s))
      (params.k * (bM * x t .Eu + params.β * (x t cS / totalPop (x t)) * x t cI - dE * x t cE) +
        a * (params.k * x t cE - (params.γ + params.μc) * x t cI)) t := fun t ht ↦
    ((hderivE hx_sol t ht).const_mul params.k).add ((hderivI hx_sol t ht).const_mul a)
  refine not_stay_in_ball_of_exp_growth (half_pos hlam) hV_pos hV_bound hx_sol.apply_zero
    hV_cont (fun t ht ↦ (hV_deriv t ht).deriv.symm ▸ hV_deriv t ht) (fun t ht hall ↦ ?_) hstay
  rw [(hV_deriv t ht).deriv]
  have hx_nn := globalSEIRSol_mem_nonnegOrthant hp hx₀_mem.1.1 hx_sol t ht.le
  have hcSN : dfe params cS / totalPop (dfe params) - η ≤ x t cS / totalPop (x t) := by
    have hd := hr_ball (mem_ball_iff_norm.mpr (hall t ht.le))
    rw [Real.dist_eq, abs_sub_lt_iff] at hd; linarith
  have hid : params.k * (bM * x t .Eu + params.β * (x t cS / totalPop (x t)) * x t cI -
        dE * x t cE) + a * (params.k * x t cE - (params.γ + params.μc) * x t cI) =
      params.k * bM * x t .Eu + lam * (params.k * x t cE) +
        (params.k * params.β * (x t cS / totalPop (x t)) - a * (params.γ + params.μc)) *
          x t cI := by dsimp [a]; ring
  have hcoeff : lam * a / 2 ≤
      params.k * params.β * (x t cS / totalPop (x t)) - a * (params.γ + params.μc) := by
    have h1 := mul_le_mul_of_nonneg_left hcSN (by positivity : 0 ≤ params.k * params.β)
    have h2 : params.k * params.β * η = lam * a / 2 := by
      dsimp [η]; field_simp [hk.ne', hβ.ne']
    have h3 : params.k * params.β * (dfe params cS / totalPop (dfe params)) -
        a * (params.γ + params.μc) = lam * a := by
      dsimp [a] at hlam_eq ⊢; linarith
    linarith
  have h_imm : 0 ≤ params.k * bM * x t .Eu := mul_nonneg (mul_nonneg hk.le hbM) (hx_nn .Eu)
  have h_e : (lam / 2) * (params.k * x t cE) ≤ lam * (params.k * x t cE) := by
    have : 0 ≤ (lam / 2) * (params.k * x t cE) := mul_nonneg (half_pos hlam).le
      (mul_nonneg hk.le (hx_nn cE))
    linarith
  have h_i : (lam / 2) * (a * x t cI) ≤
      (params.k * params.β * (x t cS / totalPop (x t)) - a * (params.γ + params.μc)) * x t cI :=
    (by ring : (lam / 2) * (a * x t cI) = (lam * a / 2) * x t cI).symm ▸
      mul_le_mul_of_nonneg_right hcoeff (hx_nn cI)
  rw [hid]; dsimp [V]; linarith

/-- **Nonlinear Lyapunov instability of `E₀` for `1 < R0 params`**: when `params.IsBiological`,
`0 < params.b₁`, and `1 < R0 params`, there exists a uniform threshold radius `r > 0` such that
arbitrarily close to `dfe params` inside `posFeasibleRegion params` (with all coordinates strictly
positive), the unique global SEIR trajectory exits `ball (dfe params) r` in finite time. -/
theorem dfe_nonlinear_unstable_of_R0_gt_one {params : Params} (hp : params.IsBiological)
    (hb₁ : 0 < params.b₁) (hR0 : 1 < R0 params) :
    ∃ r > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ x₀ ∈ posFeasibleRegion params,
      (∀ c : Compartment, 0 < x₀ c) ∧ ‖x₀ - dfe params‖ < δ ∧
      ∃ x : ℝ → EuclideanSpace ℝ Compartment, IsGlobalSEIRSol params x₀ x ∧
        ∃ t ≥ (0 : ℝ), r ≤ ‖x t - dfe params‖ := by
  have hR0_cases : 1 < R0u params ∨ 1 < R0r params := by simpa [R0_def] using hR0
  rcases hR0_cases with hR0u | hR0r
  · obtain ⟨hk, hβ, lam, hlam, hlam_eq⟩ := exists_pos_root_of_R0u_gt_one hp hb₁ hR0u
    exact dfe_nonlinear_unstable_pair hp hb₁ hk hβ .Su .Eu .Iu (dfe_Eu _) (dfe_Iu _)
      (params.k + params.m + params.μc) 0 lam le_rfl hlam
      (by have := hp.2.2.1; have := hp.2.2.2.1; linarith)
      (by rw [← dfePropUrban_def]; linear_combination hlam_eq)
      (fun _ _ h _ ht ↦ (hasDerivAt_coord_of_globalSEIRSol h .Eu ht).congr_deriv (by
        simp only [seirField_Eu]; ring))
      (fun _ _ h _ ht ↦ (hasDerivAt_coord_of_globalSEIRSol h .Iu ht).congr_deriv (by
        simp only [seirField_Iu]; ring))
  · obtain ⟨hk, hβ, _, lam, hlam, hlam_eq⟩ := exists_pos_root_of_R0r_gt_one hp hb₁ hR0r
    exact dfe_nonlinear_unstable_pair hp hb₁ hk hβ .Sr .Er .Ir (dfe_Er _) (dfe_Ir _)
      (params.k + params.μc) ((1 - params.p) * params.m) lam
      (mul_nonneg hp.one_sub_p_nonneg hp.2.2.2.1) hlam (by have := hp.2.2.1; linarith)
      (by rw [← dfePropRural_def]; linear_combination hlam_eq)
      (fun _ _ h _ ht ↦ (hasDerivAt_coord_of_globalSEIRSol h .Er ht).congr_deriv (by
        simp only [seirField_Er]; ring))
      (fun _ _ h _ ht ↦ (hasDerivAt_coord_of_globalSEIRSol h .Ir ht).congr_deriv (by
        simp only [seirField_Ir]; ring))

end DFELocalStability

/-! ## 3. Global Asymptotic Stability of `E₀` -/

section DFEGlobalStability

private lemma eventually_le_of_deriv_le_neg_mul_add {T₀ c : ℝ} (L M : ℝ) (hc : 0 < c)
    {y y' g : ℝ → ℝ} (hy_cont : ContinuousOn y (Ici T₀))
    (hy_deriv : ∀ t > T₀, HasDerivAt y (y' t) t)
    (hineq : ∀ t > T₀, y' t ≤ -c * (y t - L) + g t)
    (hg : ∃ T ≥ T₀, ∀ t ≥ T, g t ≤ c * M) :
    ∀ ε > (0 : ℝ), ∀ᶠ t in atTop, y t ≤ L + M + ε := by
  intro ε hε
  obtain ⟨T, hTT₀, hTg⟩ := hg
  have h_tend :
      Tendsto (fun t : ℝ ↦ (y T - (L + M)) * Real.exp (-c * (t - T))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ Real.exp (c * T) * Real.exp (-c * t)) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def, id_eq] using
        (Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_id)).const_mul _
    simpa only [mul_zero] using (h1.congr fun t ↦ by rw [← Real.exp_add]; congr 1; ring).const_mul _
  filter_upwards [eventually_ge_atTop T, h_tend.eventually (Iic_mem_nhds hε)] with t ht hr
  have hsub : Icc T t ⊆ Ici T₀ := fun _ hs ↦ hTT₀.trans hs.1
  have hcomp := TauCeti.le_mul_exp_integral_of_deriv_le_mul ht (q := fun _ ↦ -c)
    ((hy_cont.mono hsub).sub continuousOn_const) continuousOn_const intervalIntegrable_const
    (fun s hs ↦ (hy_deriv s (hTT₀.trans_lt hs.1)).sub_const (L + M))
    (fun s hs ↦ by
      dsimp only [Pi.sub_apply]; linarith [hineq s (hTT₀.trans_lt hs.1), hTg s hs.1.le])
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hcomp
  rw [mul_comm (t - T) (-c)] at hcomp
  change y t - (L + M) ≤ (y T - (L + M)) * Real.exp (-c * (t - T)) at hcomp
  linarith

private lemma tendsto_of_deriv_eq_neg_mul_add {T₀ c L : ℝ} (hc : 0 < c) {y g : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Ici T₀))
    (hy_deriv : ∀ t > T₀, HasDerivAt y (-c * (y t - L) + g t) t)
    (hg : Tendsto g atTop (𝓝 0)) : Tendsto y atTop (𝓝 L) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  have h0_mem : ∀ᶠ z : ℝ in 𝓝 0, z ≤ c * (ε / 4) := Iic_mem_nhds (by positivity)
  obtain ⟨T₁, hT₁⟩ := (eventually_ge_atTop T₀ |>.and (hg.eventually h0_mem)).exists_forall_of_atTop
  obtain ⟨T₂, hT₂⟩ := (eventually_ge_atTop T₀ |>.and
    ((by simpa only [neg_zero] using hg.neg :
      Tendsto (fun t ↦ -g t) atTop (𝓝 0)).eventually h0_mem)).exists_forall_of_atTop
  have hup := eventually_le_of_deriv_le_neg_mul_add L (ε / 4) hc hy_cont hy_deriv (fun t _ ↦ le_rfl)
    ⟨max T₀ T₁, le_max_left _ _, fun t ht ↦ (hT₁ t (le_trans (le_max_right _ _) ht)).2⟩
    (ε / 4) (by positivity)
  have hlo := eventually_le_of_deriv_le_neg_mul_add (-L) (ε / 4) hc hy_cont.neg
    (fun t ht ↦ (hy_deriv t ht).neg) (fun t _ ↦ by dsimp; linarith)
    ⟨max T₀ T₂, le_max_left _ _, fun t ht ↦ (hT₂ t (le_trans (le_max_right _ _) ht)).2⟩
    (ε / 4) (by positivity)
  obtain ⟨N, hN⟩ := (hup.and hlo).exists_forall_of_atTop
  refine ⟨N, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  have ⟨h1, h2⟩ := hN t ht; dsimp at h2; constructor <;> linarith

private lemma tendsto_zero_of_deriv_le_neg_mul_add {T₀ c : ℝ} (hc : 0 < c) {y y' g : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Ici T₀)) (hy_nn : ∀ t ≥ T₀, 0 ≤ y t)
    (hy_deriv : ∀ t > T₀, HasDerivAt y (y' t) t)
    (hineq : ∀ t > T₀, y' t ≤ -c * y t + g t) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto y atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  have h0_mem : ∀ᶠ z : ℝ in 𝓝 0, z ≤ c * (ε / 4) := Iic_mem_nhds (by positivity)
  obtain ⟨T₁, hT₁⟩ := (eventually_ge_atTop T₀ |>.and (hg.eventually h0_mem)).exists_forall_of_atTop
  have hup := eventually_le_of_deriv_le_neg_mul_add 0 (ε / 4) hc hy_cont hy_deriv
    (fun t ht ↦ by simpa only [sub_zero] using hineq t ht)
    ⟨max T₀ T₁, le_max_left _ _, fun t ht ↦ (hT₁ t (le_trans (le_max_right _ _) ht)).2⟩
    (ε / 4) (by positivity)
  obtain ⟨N, hN⟩ := ((eventually_ge_atTop T₀).and hup).exists_forall_of_atTop
  refine ⟨N, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hy_nn t (hN t ht).1)]; linarith [(hN t ht).2]

private lemma infected_pair_tendsto_zero {params : Params} (hp : params.IsPos)
    {x₀ : EuclideanSpace ℝ Compartment} (hx₀ : x₀ ∈ ODE.nonnegOrthant Compartment)
    {x : ℝ → EuclideanSpace ℝ Compartment} (hx : IsGlobalSEIRSol params x₀ x)
    (cS cE cI : Compartment) {dE bM pM : ℝ} (hdE : 0 < dE) (hpM : 0 ≤ pM) (_hbM : 0 ≤ bM)
    (hR_lt : params.β * pM * params.k < (params.γ + params.μc) * dE)
    (hderivE : ∀ t > (0 : ℝ), HasDerivAt (fun s ↦ x s cE)
      (bM * x t .Eu + params.β * (x t cS / totalPop (x t)) * x t cI - dE * x t cE) t)
    (hderivI : ∀ t > (0 : ℝ), HasDerivAt (fun s ↦ x s cI)
      (params.k * x t cE - (params.γ + params.μc) * x t cI) t)
    (hb_tend : Tendsto (fun t ↦ bM * x t .Eu) atTop (𝓝 0))
    (hev : ∀ᶠ t in atTop, x t cS / totalPop (x t) ≤ pM) :
    Tendsto (fun t ↦ x t cE) atTop (𝓝 0) ∧ Tendsto (fun t ↦ x t cI) atTop (𝓝 0) := by
  have hx_nn := globalSEIRSol_mem_nonnegOrthant hp.isBiological hx₀ hx
  rcases hp with ⟨_, hβ, hμ, _, _, _, hk, hγ, _⟩
  have hc_I : 0 < params.γ + params.μc := by positivity
  let q : ℝ := params.β * pM * params.k / ((params.γ + params.μc) * dE)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := (div_lt_one (mul_pos hc_I hdE)).mpr hR_lt
  let α : ℝ := ((q + 1) / 2) * dE
  have hα_pos : 0 < α := by positivity
  have hα_prod : params.k * params.β * pM < α * (params.γ + params.μc) := by
    have heq : q * dE * (params.γ + params.μc) = params.k * params.β * pM := by
      dsimp [q]; field_simp [hc_I.ne', hdE.ne']
    dsimp [α]; nlinarith [mul_pos hdE hc_I]
  let δ₁ : ℝ := (1 - q) / 2 * dE
  let δ₂ : ℝ := (α * (params.γ + params.μc) - params.k * params.β * pM) / α
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min (by positivity) (div_pos (by linarith) hα_pos)
  obtain ⟨T, hT⟩ := ((eventually_ge_atTop (0 : ℝ)).and hev).exists_forall_of_atTop
  have hT0 : 0 ≤ T := (hT T le_rfl).1
  let W : ℝ → ℝ := fun t ↦ params.k * x t cE + α * x t cI
  have hW_cont : ContinuousOn W (Ici T) :=
    (continuousOn_const.mul ((continuous_coord cE).comp_continuousOn
      (hx.continuousOn.mono (Ici_subset_Ici.mpr hT0)))).add
      (continuousOn_const.mul ((continuous_coord cI).comp_continuousOn
        (hx.continuousOn.mono (Ici_subset_Ici.mpr hT0))))
  have hW_tend : Tendsto W atTop (𝓝 0) :=
    tendsto_zero_of_deriv_le_neg_mul_add (g := fun t ↦ params.k * (bM * x t .Eu)) hδ hW_cont
      (fun t ht ↦ add_nonneg (mul_nonneg hk.le (hx_nn t (hT t ht).1 cE))
        (mul_nonneg hα_pos.le (hx_nn t (hT t ht).1 cI)))
      (fun t ht ↦ ((hderivE t (hT0.trans_lt ht)).const_mul params.k).add
        ((hderivI t (hT0.trans_lt ht)).const_mul α))
      (fun t ht ↦ by
        have ⟨ht0, hprop⟩ := hT t ht.le; have hnn := hx_nn t ht0
        have hc1 : α - dE ≤ -δ := by
          have : α - dE = -δ₁ := by dsimp [α, δ₁]; ring
          linarith [min_le_left δ₁ δ₂]
        have hc2 : params.k * params.β * (x t cS / totalPop (x t)) - α * (params.γ + params.μc) ≤
            -δ * α := by
          have h1 := mul_le_mul_of_nonneg_left hprop (by positivity : 0 ≤ params.k * params.β)
          linarith [(le_div_iff₀ hα_pos).mp (min_le_right δ₁ δ₂)]
        have hE_le := mul_le_mul_of_nonneg_right hc1 (mul_nonneg hk.le (hnn cE))
        have hI_le := mul_le_mul_of_nonneg_right hc2 (hnn cI)
        dsimp [W] at *; linarith)
      (by simpa only [mul_zero] using hb_tend.const_mul params.k)
  refine ⟨squeeze_zero' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hx_nn t ht cE)
      ((eventually_ge_atTop T).mono fun t ht ↦ ?_)
      (by simpa only [zero_div] using hW_tend.div_const params.k),
    squeeze_zero' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hx_nn t ht cI)
      ((eventually_ge_atTop T).mono fun t ht ↦ ?_)
      (by simpa only [zero_div] using hW_tend.div_const α)⟩
  · rw [le_div_iff₀ hk]; dsimp [W]; nlinarith [mul_nonneg hα_pos.le (hx_nn t (hT t ht).1 cI)]
  · rw [le_div_iff₀ hα_pos]; dsimp [W]; nlinarith [mul_nonneg hk.le (hx_nn t (hT t ht).1 cE)]

private lemma foi_tendsto_zero {params : Params} (hp : params.IsBiological)
    {x₀ : EuclideanSpace ℝ Compartment} (hx₀ : x₀ ∈ ODE.nonnegOrthant Compartment)
    {x : ℝ → EuclideanSpace ℝ Compartment} (hx : IsGlobalSEIRSol params x₀ x)
    (a b : Compartment) (hb0 : Tendsto (fun t ↦ x t b) atTop (𝓝 0)) :
    Tendsto (fun t ↦ -(params.β * x t a * x t b / totalPop (x t))) atTop (𝓝 0) := by
  have hx_nn := globalSEIRSol_mem_nonnegOrthant hp hx₀ hx
  refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hb0.const_mul params.β)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hN : 0 < totalPop (x t) := hx.mem_posPopRegion ht
  have hnn := hx_nn t ht
  rw [Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg hp.2.1 (hnn a)) (hnn b)) hN.le)]
  have hle1 : x t a / totalPop (x t) ≤ 1 := (div_le_one hN).mpr (coord_le_totalPop_of_nonneg hnn a)
  calc params.β * x t a * x t b / totalPop (x t)
      = (params.β * x t b) * (x t a / totalPop (x t)) := by ring
    _ ≤ (params.β * x t b) * 1 := mul_le_mul_of_nonneg_left hle1 (mul_nonneg hp.2.1 (hnn b))
    _ = params.β * x t b := mul_one _

private lemma tendsto_Su_Qr_of_urban_infected_zero {params : Params} (hp : params.IsBiological)
    {x₀ : EuclideanSpace ℝ Compartment} (hx₀ : x₀ ∈ ODE.nonnegOrthant Compartment)
    {x : ℝ → EuclideanSpace ℝ Compartment} (hx : IsGlobalSEIRSol params x₀ x)
    (hEu : Tendsto (fun t ↦ x t .Eu) atTop (𝓝 0))
    (hIu : Tendsto (fun t ↦ x t .Iu) atTop (𝓝 0)) :
    Tendsto (fun t ↦ x t .Su) atTop (𝓝 (dfe params .Su)) ∧
      Tendsto (fun t ↦ x t .Qr) atTop (𝓝 (dfe params .Qr)) := by
  have hmm : 0 < params.μc + params.m := add_pos_of_pos_of_nonneg hp.2.2.1 hp.2.2.2.1
  have hSu : Tendsto (fun t ↦ x t .Su) atTop (𝓝 (dfe params .Su)) :=
    tendsto_of_deriv_eq_neg_mul_add hmm ((continuous_coord .Su).comp_continuousOn hx.continuousOn)
      (fun t ht ↦ (hasDerivAt_coord_of_globalSEIRSol hx .Su ht).congr_deriv (by
        simp only [seirField_Su]; rw [dfe_Su]; field_simp [hmm.ne']; ring))
      (foi_tendsto_zero hp hx₀ hx .Su .Iu hIu)
  have hQr : Tendsto (fun t ↦ x t .Qr) atTop (𝓝 (dfe params .Qr)) :=
    tendsto_of_deriv_eq_neg_mul_add (g := fun t ↦ params.p * params.m *
        ((x t .Su - dfe params .Su) + x t .Eu)) hp.2.2.2.2.2.2.2.2
      ((continuous_coord .Qr).comp_continuousOn hx.continuousOn)
      (fun t ht ↦ (hasDerivAt_coord_of_globalSEIRSol hx .Qr ht).congr_deriv (by
        simp only [seirField_Qr]; rw [dfe_Qr, dfe_Su]
        field_simp [hp.2.2.2.2.2.2.2.2.ne', hmm.ne']; ring))
      (by simpa only [sub_self, zero_add, mul_zero] using
        ((hSu.sub_const (dfe params .Su)).add hEu).const_mul (params.p * params.m))
  exact ⟨hSu, hQr⟩

private lemma tendsto_rest_of_infected_tendsto_zero {params : Params} (hp : params.IsBiological)
    {x₀ : EuclideanSpace ℝ Compartment} (hx₀ : x₀ ∈ ODE.nonnegOrthant Compartment)
    {x : ℝ → EuclideanSpace ℝ Compartment} (hx : IsGlobalSEIRSol params x₀ x)
    (hEu : Tendsto (fun t ↦ x t .Eu) atTop (𝓝 0))
    (hIu : Tendsto (fun t ↦ x t .Iu) atTop (𝓝 0))
    (hEr : Tendsto (fun t ↦ x t .Er) atTop (𝓝 0))
    (hIr : Tendsto (fun t ↦ x t .Ir) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 (dfe params)) := by
  have hμ := hp.2.2.1; have hmm : 0 < params.μc + params.m := add_pos_of_pos_of_nonneg hμ hp.2.2.2.1
  have hcc (c : Compartment) : ContinuousOn (fun t ↦ x t c) (Ici 0) :=
    (continuous_coord c).comp_continuousOn hx.continuousOn
  obtain ⟨hSu, hQr⟩ := tendsto_Su_Qr_of_urban_infected_zero hp hx₀ hx hEu hIu
  have hRu : Tendsto (fun t ↦ x t .Ru) atTop (𝓝 0) :=
    tendsto_of_deriv_eq_neg_mul_add (g := fun t ↦ params.γ * x t .Iu) hμ (hcc .Ru)
      (fun t ht ↦ (hasDerivAt_coord_of_globalSEIRSol hx .Ru ht).congr_deriv (by
        simp only [seirField_Ru]; ring)) (by simpa only [mul_zero] using hIu.const_mul params.γ)
  have hRr : Tendsto (fun t ↦ x t .Rr) atTop (𝓝 0) :=
    tendsto_of_deriv_eq_neg_mul_add (g := fun t ↦ params.γ * x t .Ir) hμ (hcc .Rr)
      (fun t ht ↦ (hasDerivAt_coord_of_globalSEIRSol hx .Rr ht).congr_deriv (by
        simp only [seirField_Rr]; ring)) (by simpa only [mul_zero] using hIr.const_mul params.γ)
  have hSr : Tendsto (fun t ↦ x t .Sr) atTop (𝓝 (dfe params .Sr)) :=
    tendsto_of_deriv_eq_neg_mul_add (g := fun t ↦ (1 - params.p) * params.m *
        (x t .Su - dfe params .Su) + -(params.β * x t .Sr * x t .Ir / totalPop (x t)))
      hμ (hcc .Sr) (fun t ht ↦ (hasDerivAt_coord_of_globalSEIRSol hx .Sr ht).congr_deriv (by
        simp only [seirField_Sr]; rw [dfe_Sr, dfe_Su]; field_simp [hμ.ne', hmm.ne']; ring))
      (by
        have h1 := (hSu.sub_const (dfe params .Su)).const_mul ((1 - params.p) * params.m)
        simpa only [sub_self, mul_zero, add_zero] using
          h1.add (foi_tendsto_zero hp hx₀ hx .Sr .Ir hIr))
  have hcoord_tend : ∀ c : Compartment, Tendsto (fun t ↦ |x t c - dfe params c|) atTop (𝓝 0) := by
    intro c
    have hc : Tendsto (fun t ↦ x t c) atTop (𝓝 (dfe params c)) := by
      cases c <;> simp only [dfe_Eu, dfe_Iu, dfe_Ru, dfe_Er, dfe_Ir, dfe_Rr]
      exacts [hSu, hEu, hIu, hRu, hQr, hSr, hEr, hIr, hRr]
    simpa only [sub_self, abs_zero] using (hc.sub_const (dfe params c)).abs
  have hsum_tend : Tendsto (fun t ↦ ∑ c : Compartment, |x t c - dfe params c|) atTop (𝓝 0) := by
    simp only [sum_compartment]
    simpa only [add_zero] using
      ((((((((hcoord_tend .Su).add (hcoord_tend .Eu)).add (hcoord_tend .Iu)).add
        (hcoord_tend .Ru)).add (hcoord_tend .Qr)).add (hcoord_tend .Sr)).add
        (hcoord_tend .Er)).add (hcoord_tend .Ir)).add (hcoord_tend .Rr)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ norm_le_sum_abs_compartment _) hsum_tend)

private lemma global_infected_decay_of_prop_bound {params : Params} (hp : params.IsPos)
    {x₀ : EuclideanSpace ℝ Compartment} (hx₀ : x₀ ∈ ODE.nonnegOrthant Compartment)
    {x : ℝ → EuclideanSpace ℝ Compartment} (hx : IsGlobalSEIRSol params x₀ x)
    {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hR0u : params.β * p₁ * params.k < (params.γ + params.μc) * (params.k + params.m + params.μc))
    (hR0r : params.β * p₂ * params.k < (params.γ + params.μc) * (params.k + params.μc))
    (hev_u : ∀ᶠ t in atTop, x t .Su / totalPop (x t) ≤ p₁)
    (hev_r : ∀ᶠ t in atTop, x t .Sr / totalPop (x t) ≤ p₂) :
    Tendsto x atTop (𝓝 (dfe params)) := by
  have hp_bio := hp.isBiological; have hμ := hp.2.2.1; have hm := hp.2.2.2.1
  have hk := hp.2.2.2.2.2.2.1; have hγ := hp.2.2.2.2.2.2.2.1
  have h_u := infected_pair_tendsto_zero hp hx₀ hx .Su .Eu .Iu
    (dE := params.k + params.m + params.μc) (bM := 0) (pM := p₁) (by positivity) hp₁ le_rfl hR0u
    (fun t ht ↦ (hasDerivAt_coord_of_globalSEIRSol hx .Eu ht).congr_deriv
      (by simp only [seirField_Eu]; ring))
    (fun t ht ↦ (hasDerivAt_coord_of_globalSEIRSol hx .Iu ht).congr_deriv
      (by simp only [seirField_Iu]; ring))
    (by simpa only [zero_mul] using (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) atTop _))
    hev_u
  have h_r := infected_pair_tendsto_zero hp hx₀ hx .Sr .Er .Ir
    (dE := params.k + params.μc) (bM := (1 - params.p) * params.m) (pM := p₂)
    (by positivity) hp₂ (mul_nonneg hp_bio.one_sub_p_nonneg hm) hR0r
    (fun t ht ↦ (hasDerivAt_coord_of_globalSEIRSol hx .Er ht).congr_deriv
      (by simp only [seirField_Er]; ring))
    (fun t ht ↦ (hasDerivAt_coord_of_globalSEIRSol hx .Ir ht).congr_deriv
      (by simp only [seirField_Ir]; ring))
    (by simpa only [mul_zero] using h_u.1.const_mul ((1 - params.p) * params.m)) hev_r
  exact tendsto_rest_of_infected_tendsto_zero hp_bio hx₀ hx h_u.1 h_u.2 h_r.1 h_r.2

private lemma eventually_su_add_eu_le {params : Params} (hp : params.IsPos)
    {x₀ : EuclideanSpace ℝ Compartment} (hx₀ : x₀ ∈ ODE.nonnegOrthant Compartment)
    {x : ℝ → EuclideanSpace ℝ Compartment} (hx : IsGlobalSEIRSol params x₀ x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, x t .Su + x t .Eu ≤ dfe params .Su + ε := by
  have hx_nn := globalSEIRSol_mem_nonnegOrthant hp.isBiological hx₀ hx
  have hmm : 0 < params.μc + params.m := add_pos_of_pos_of_nonneg hp.2.2.1 hp.2.2.2.1
  have hcont : ContinuousOn (fun t ↦ x t .Su + x t .Eu) (Ici 0) :=
    ((continuous_coord .Su).comp_continuousOn hx.continuousOn).add
      ((continuous_coord .Eu).comp_continuousOn hx.continuousOn)
  have hderiv : ∀ t > (0 : ℝ), HasDerivAt (fun t ↦ x t .Su + x t .Eu)
      (seirField params (x t) .Su + seirField params (x t) .Eu) t := fun t ht ↦
    (hasDerivAt_coord_of_globalSEIRSol hx .Su ht).add (hasDerivAt_coord_of_globalSEIRSol hx .Eu ht)
  simpa only [add_zero] using eventually_le_of_deriv_le_neg_mul_add (g := fun _ ↦ (0 : ℝ))
    (dfe params .Su) 0 hmm hcont hderiv (fun t ht ↦ by
      have hnn := hx_nn t ht.le; simp only [seirField_Su, seirField_Eu]
      have heq : params.b₁ - params.μc * x t .Su - params.m * x t .Su -
          params.μc * x t .Eu - params.m * x t .Eu =
          -(params.μc + params.m) * (x t .Su + x t .Eu - dfe params .Su) := by
        rw [dfe_Su]; field_simp [hmm.ne']; ring
      linarith [mul_nonneg hp.2.2.2.2.2.2.1.le (hnn .Eu)]) ⟨0, le_rfl, fun _ _ ↦ by simp⟩ ε hε

private lemma eventually_qr_le {params : Params} (hp : params.IsPos)
    {x₀ : EuclideanSpace ℝ Compartment} (hx₀ : x₀ ∈ ODE.nonnegOrthant Compartment)
    {x : ℝ → EuclideanSpace ℝ Compartment} (hx : IsGlobalSEIRSol params x₀ x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, x t .Qr ≤ dfe params .Qr + ε := by
  have hm := hp.2.2.2.1; have hp0 := hp.2.2.2.2.1; have hd := hp.2.2.2.2.2.2.2.2
  have hmm : 0 < params.μc + params.m := add_pos_of_pos_of_nonneg hp.2.2.1 hm
  let ε₁ : ℝ := params.d₁ * (ε / 2) / (params.p * params.m + 1)
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨T, hT⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (eventually_su_add_eu_le hp hx₀ hx hε₁)).exists_forall_of_atTop
  have hT0 : 0 ≤ T := (hT T le_rfl).1
  have hcont : ContinuousOn (fun t ↦ x t .Qr) (Ici T) :=
    (continuous_coord .Qr).comp_continuousOn (hx.continuousOn.mono (Ici_subset_Ici.mpr hT0))
  have hbound : params.p * params.m * ε₁ ≤ params.d₁ * (ε / 2) := by
    dsimp [ε₁]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hd.le (half_pos hε).le]
  have hle := eventually_le_of_deriv_le_neg_mul_add (dfe params .Qr) (ε / 2) hd hcont
    (fun t ht ↦ hasDerivAt_coord_of_globalSEIRSol hx .Qr (hT0.trans_lt ht))
    (fun t ht ↦ by
      simp only [seirField_Qr]
      have heq : params.p * params.m * dfe params .Su - params.d₁ * x t .Qr =
          -params.d₁ * (x t .Qr - dfe params .Qr) := by
        rw [dfe_Qr, dfe_Su]; field_simp [hd.ne', hmm.ne']; ring
      linarith [mul_le_mul_of_nonneg_left (hT t ht.le).2 (mul_nonneg hp0 hm)])
    ⟨T, le_rfl, fun _ _ ↦ hbound⟩ (ε / 2) (half_pos hε)
  filter_upwards [hle] with t ht; linarith

private lemma eventually_non_qr_ge {params : Params} (hp : params.IsPos)
    {x₀ : EuclideanSpace ℝ Compartment} (hx₀ : x₀ ∈ ODE.nonnegOrthant Compartment)
    {x : ℝ → EuclideanSpace ℝ Compartment} (hx : IsGlobalSEIRSol params x₀ x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, dfe params .Su + dfe params .Sr - ε ≤ totalPop (x t) - x t .Qr := by
  have hμ := hp.2.2.1; have hm := hp.2.2.2.1; have hp0 := hp.2.2.2.2.1
  have hmm : 0 < params.μc + params.m := add_pos_of_pos_of_nonneg hμ hm
  let ε₁ : ℝ := params.μc * (ε / 2) / (params.p * params.m + 1)
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨T, hT⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (eventually_su_add_eu_le hp hx₀ hx hε₁)).exists_forall_of_atTop
  have hT0 : 0 ≤ T := (hT T le_rfl).1
  have hcont : ContinuousOn (fun t ↦ -(totalPop (x t) - x t .Qr)) (Ici T) :=
    ((continuous_totalPop.sub (continuous_coord .Qr)).comp_continuousOn
      (hx.continuousOn.mono (Ici_subset_Ici.mpr hT0))).neg
  have hderiv : ∀ t > T, HasDerivAt (fun t ↦ -(totalPop (x t) - x t .Qr))
      (-(params.b₁ - params.μc * (totalPop (x t) - x t .Qr) -
        params.p * params.m * (x t .Su + x t .Eu))) t := fun t ht ↦ by
    have ht0 : 0 < t := hT0.trans_lt ht
    have hsum : HasDerivAt (fun s ↦ ∑ c : Compartment, x s c)
        (∑ c : Compartment, seirField params (x t) c) t :=
      HasDerivAt.fun_sum fun c _ ↦ hasDerivAt_coord_of_globalSEIRSol hx c ht0
    rw [sum_seirField] at hsum
    have hq := hasDerivAt_coord_of_globalSEIRSol hx .Qr ht0; simp only [seirField_Qr] at hq
    have hfn : (fun s ↦ -(totalPop (x s) - x s .Qr)) =
        fun s ↦ -((∑ c : Compartment, x s c) - x s .Qr) := funext fun s ↦ by rw [totalPop_def]
    rw [hfn]; exact (hsum.sub hq).fun_neg.congr_deriv (by ring)
  have hbal : params.b₁ - params.p * params.m * dfe params .Su =
      params.μc * (dfe params .Su + dfe params .Sr) := by
    rw [dfe_Su, dfe_Sr]; field_simp [hμ.ne', hmm.ne']; ring
  have hbound : params.p * params.m * ε₁ ≤ params.μc * (ε / 2) := by
    dsimp [ε₁]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hμ.le (half_pos hε).le]
  let Mstar := dfe params .Su + dfe params .Sr
  have hle := eventually_le_of_deriv_le_neg_mul_add (-Mstar) (ε / 2) hμ hcont hderiv
    (fun t ht ↦ by
      have hmul := mul_le_mul_of_nonneg_left (hT t ht.le).2 (mul_nonneg hp0 hm)
      dsimp [Mstar] at *; linarith) ⟨T, le_rfl, fun _ _ ↦ hbound⟩ (ε / 2) (half_pos hε)
  filter_upwards [hle] with t ht; dsimp [Mstar] at ht; linarith

private lemma urban_infected_eq_zero_of_init_zero {params : Params} (hp : params.IsPos)
    {x₀ : EuclideanSpace ℝ Compartment} (hx₀ : x₀ ∈ ODE.nonnegOrthant Compartment)
    {x : ℝ → EuclideanSpace ℝ Compartment} (hx : IsGlobalSEIRSol params x₀ x)
    (hEu0 : x₀ .Eu = 0) (hIu0 : x₀ .Iu = 0) :
    ∀ t ≥ (0 : ℝ), x t .Eu = 0 ∧ x t .Iu = 0 := by
  have hx_nn := globalSEIRSol_mem_nonnegOrthant hp.isBiological hx₀ hx
  intro t ht
  let E : ℝ → ℝ := fun s ↦ (x s .Eu) ^ 2 + (x s .Iu) ^ 2
  have hE_cont : ContinuousOn E (Icc 0 t) :=
    (((continuous_coord .Eu).comp_continuousOn (hx.continuousOn.mono Icc_subset_Ici_self)).pow
      2).add
      (((continuous_coord .Iu).comp_continuousOn (hx.continuousOn.mono Icc_subset_Ici_self)).pow 2)
  have hE_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt E
      (2 * x s .Eu * seirField params (x s) .Eu + 2 * x s .Iu * seirField params (x s) .Iu) s :=
    fun s hs ↦ by
      have hEu : HasDerivAt (fun s ↦ (x s .Eu) ^ 2)
          (2 * x s .Eu * seirField params (x s) .Eu) s :=
        ((hasDerivAt_coord_of_globalSEIRSol hx .Eu hs.1).pow 2).congr_deriv (by simp)
      have hIu : HasDerivAt (fun s ↦ (x s .Iu) ^ 2)
          (2 * x s .Iu * seirField params (x s) .Iu) s :=
        ((hasDerivAt_coord_of_globalSEIRSol hx .Iu hs.1).pow 2).congr_deriv (by simp)
      exact hEu.add hIu
  have hE_ineq : ∀ s ∈ Ioo 0 t, deriv E s ≤ (params.β + params.k) * E s := fun s hs ↦ by
    rw [(hE_deriv s hs).deriv]
    have hnn := hx_nn s hs.1.le
    have hle1 : x s .Su / totalPop (x s) ≤ 1 :=
      (div_le_one (hx.mem_posPopRegion hs.1.le)).mpr (coord_le_totalPop_of_nonneg hnn .Su)
    have hβ := hp.2.1; have hμ := hp.2.2.1; have hm := hp.2.2.2.1
    have hk := hp.2.2.2.2.2.2.1; have hγ := hp.2.2.2.2.2.2.2.1
    have hdiv_le : x s .Su * x s .Iu / totalPop (x s) ≤ x s .Iu := by
      simpa only [one_mul, mul_div_right_comm] using mul_le_mul_of_nonneg_right hle1 (hnn .Iu)
    have hmul : 2 * x s .Eu * (params.β * x s .Su * x s .Iu / totalPop (x s)) ≤
        params.β * (2 * x s .Eu * x s .Iu) := by
      have h1 := mul_le_mul_of_nonneg_left hdiv_le
        (mul_nonneg (mul_nonneg zero_le_two hβ.le) (hnn .Eu))
      convert h1 using 1 <;> ring
    have h1 : 2 * x s .Eu * (params.β * x s .Su * x s .Iu / totalPop (x s)) ≤
        params.β * ((x s .Eu) ^ 2 + (x s .Iu) ^ 2) := by
      nlinarith [sq_nonneg (x s .Eu - x s .Iu)]
    have h2 : 2 * x s .Iu * (params.k * x s .Eu) ≤ params.k * ((x s .Eu) ^ 2 + (x s .Iu) ^ 2) := by
      nlinarith [sq_nonneg (x s .Eu - x s .Iu)]
    have h3 : 0 ≤ (params.k + params.μc + params.m) * (x s .Eu) ^ 2 := by positivity
    have h4 : 0 ≤ (params.γ + params.μc) * (x s .Iu) ^ 2 := by positivity
    simp only [seirField_Eu, seirField_Iu]; dsimp [E]; linarith
  have hE_zero := TauCeti.eq_zero_on_interval_of_deriv_le_mul hE_cont
    (fun s hs ↦ (hE_deriv s hs).differentiableAt) (by simp [E, hx.apply_zero, hEu0, hIu0])
    (fun s _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) hE_ineq ⟨ht, le_rfl⟩
  exact ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x t .Eu), sq_nonneg (x t .Iu)]),
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x t .Eu), sq_nonneg (x t .Iu)])⟩

private lemma urban_infected_pos_Iu_of_init {params : Params} (hp : params.IsPos)
    {x₀ : EuclideanSpace ℝ Compartment} (hx₀ : x₀ ∈ ODE.nonnegOrthant Compartment)
    {x : ℝ → EuclideanSpace ℝ Compartment} (hx : IsGlobalSEIRSol params x₀ x)
    (hpos_init : 0 < x₀ .Eu ∨ 0 < x₀ .Iu) :
    ∀ t > (0 : ℝ), 0 < x t .Iu := by
  rcases hpos_init with hEpos | hIpos
  · intro t ht
    have hEu_pos : ∀ s ≥ (0 : ℝ), 0 < x s .Eu := fun s hs ↦
      lt_of_lt_of_le (mul_pos hEpos (Real.exp_pos _))
        (globalSEIRSol_coord_ge_mul_exp hp.isBiological hx₀ hx s hs .Eu)
    let h : ℝ → ℝ := fun s ↦ x s .Iu * Real.exp ((params.γ + params.μc) * s)
    have hcont : ContinuousOn h (Ici 0) :=
      ((continuous_coord .Iu).comp_continuousOn hx.continuousOn).mul
        (Continuous.continuousOn (by fun_prop))
    have hderiv : ∀ s ∈ interior (Ici (0 : ℝ)),
        HasDerivWithinAt h (params.k * x s .Eu * Real.exp ((params.γ + params.μc) * s))
          (interior (Ici (0 : ℝ))) s := fun s hs ↦ by
      rw [interior_Ici] at hs
      have hdI := hasDerivAt_coord_of_globalSEIRSol hx .Iu hs
      have hdE := ((hasDerivAt_id' s).const_mul (params.γ + params.μc)).exp
      exact ((hdI.mul hdE).congr_deriv (by simp only [seirField_Iu]; ring)).hasDerivWithinAt
    have hmono := strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (0 : ℝ)) hcont hderiv
      fun s hs ↦ by
        rw [interior_Ici] at hs
        exact mul_pos (mul_pos hp.2.2.2.2.2.2.1 (hEu_pos s hs.le)) (Real.exp_pos _)
    have hlt : h 0 < h t := hmono (Set.mem_Ici.mpr le_rfl) ht.le ht
    have h0_nn : 0 ≤ h 0 := by simp [h, hx.apply_zero, hx₀ .Iu]
    exact pos_of_mul_pos_left (h0_nn.trans_lt hlt) (Real.exp_pos _).le
  · intro t ht
    exact lt_of_lt_of_le (mul_pos hIpos (Real.exp_pos _))
      (globalSEIRSol_coord_ge_mul_exp hp.isBiological hx₀ hx t ht.le .Iu)

private lemma urban_infected_tendsto_zero_of_pos_init {params : Params} (hp : params.IsPos)
    (hpm_pos : 0 < params.p * params.m) (hR0u : R0u params < 1)
    {x₀ : EuclideanSpace ℝ Compartment} (hx₀ : x₀ ∈ ODE.nonnegOrthant Compartment)
    {x : ℝ → EuclideanSpace ℝ Compartment} (hx : IsGlobalSEIRSol params x₀ x)
    (hpos_init : 0 < x₀ .Eu ∨ 0 < x₀ .Iu) :
    Tendsto (fun t ↦ x t .Eu) atTop (𝓝 0) ∧ Tendsto (fun t ↦ x t .Iu) atTop (𝓝 0) := by
  have hx_nn := globalSEIRSol_mem_nonnegOrthant hp.isBiological hx₀ hx
  have hp_pos := hp
  rcases hp with ⟨hb₁, hβ, hμ, hm, hp0, hp1, hk, hγ, hd⟩
  have hmm : 0 < params.μc + params.m := add_pos_of_pos_of_nonneg hμ hm
  have hIu_pos := urban_infected_pos_Iu_of_init hp_pos hx₀ hx hpos_init
  let a : ℝ := params.k + params.m + params.μc
  let c : ℝ := params.γ + params.μc
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hc_pos : 0 < c := by dsimp [c]; positivity
  rw [R0u_def, div_lt_one (mul_pos hc_pos ha_pos)] at hR0u
  let gap : ℝ := a * c - params.β * dfePropUrban params * params.k
  have hgap : 0 < gap := by dsimp [gap, a, c]; linarith
  let Mstar : ℝ := dfe params .Su + dfe params .Sr
  have hMstar_pos : 0 < Mstar := by
    have h1 : 0 < dfe params .Su := by rw [dfe_Su]; positivity
    have h2 : 0 ≤ dfe params .Sr := by rw [dfe_Sr]; positivity
    linarith
  have hNstar_eq : Mstar + dfe params .Qr = totalPop (dfe params) := by
    rw [totalPop_def, sum_compartment]; simp [Mstar, dfe_Eu, dfe_Iu, dfe_Ru, dfe_Er, dfe_Ir, dfe_Rr]
    ring
  have hNstar_pos : 0 < Mstar + dfe params .Qr :=
    hNstar_eq.symm ▸ totalPop_dfe_pos hp_pos.isBiological hb₁
  have hval_eq : (params.d₁ / (params.p * params.m)) *
      (dfe params .Qr / (Mstar + dfe params .Qr)) = dfePropUrban params := by
    rw [hNstar_eq, dfePropUrban_def, dfe_Qr, dfe_Su]
    field_simp [hd.ne', left_ne_zero_of_mul hpm_pos.ne', right_ne_zero_of_mul hpm_pos.ne',
      hmm.ne', hNstar_pos.ne']
  have hcont_r : ContinuousAt
      (fun z : ℝ × ℝ ↦ (params.d₁ / (params.p * params.m)) * (z.2 / (z.1 + z.2)))
      (Mstar, dfe params .Qr) :=
    continuousAt_const.mul (continuousAt_snd.div (continuousAt_fst.add continuousAt_snd)
      hNstar_pos.ne')
  obtain ⟨δ₀, hδ₀, hδ₀_lt⟩ := Metric.continuousAt_iff.mp hcont_r
    (gap / (2 * params.k * params.β)) (by positivity)
  let δ := min δ₀ (Mstar / 2)
  have hδ : 0 < δ := lt_min hδ₀ (half_pos hMstar_pos)
  let A : ℝ := Mstar - δ / 2
  let Qhi : ℝ := dfe params .Qr + δ / 2
  have hA_pos : 0 < A := by have := min_le_right δ₀ (Mstar / 2); dsimp [A]; linarith
  have hQhi_pos : 0 < Qhi := by
    have : 0 ≤ dfe params .Qr := by rw [dfe_Qr]; positivity
    dsimp [Qhi]; linarith
  have hR_bound : params.k * params.β *
      ((params.d₁ / (params.p * params.m)) * (Qhi / (A + Qhi))) - a * c ≤ -(gap / 2) := by
    have hdist : dist (A, Qhi) (Mstar, dfe params .Qr) < δ₀ := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      have hδ_le : δ ≤ δ₀ := min_le_left _ _
      constructor <;> simp only [A, Qhi, sub_sub_cancel_left, add_sub_cancel_left, abs_neg] <;>
        rw [abs_of_pos (half_pos hδ)] <;> linarith
    have hval := hδ₀_lt hdist
    rw [Real.dist_eq, abs_sub_lt_iff, hval_eq] at hval
    have h1 := mul_lt_mul_of_pos_left hval.1 (mul_pos hk hβ)
    have h2 : params.k * params.β * (gap / (2 * params.k * params.β)) = gap / 2 := by
      field_simp [hk.ne', hβ.ne']
    dsimp [gap] at *; linarith
  obtain ⟨T, hT⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((eventually_non_qr_ge hp_pos hx₀ hx (half_pos hδ)).and
      (eventually_qr_le hp_pos hx₀ hx (half_pos hδ)))).exists_forall_of_atTop
  have hT1 : 1 ≤ T := (hT T le_rfl).1
  have hT0 : 0 ≤ T := by linarith
  let K_log : ℝ := params.k * params.β / (params.p * params.m)
  let F : ℝ → ℝ := fun t ↦ (a + c) * Real.log (x t .Iu) + params.k * x t .Eu / x t .Iu -
      K_log * Real.log (A + x t .Qr)
  let G : ℝ → ℝ := fun t ↦ F t + (gap / 2) * t
  have hG_cont : ContinuousOn G (Ici T) := by
    have hc (s : Compartment) : ContinuousOn (fun t ↦ x t s) (Ici T) :=
      (continuous_coord s).comp_continuousOn (hx.continuousOn.mono (Ici_subset_Ici.mpr hT0))
    have hI_nz : ∀ t ∈ Ici T, x t .Iu ≠ 0 :=
      fun t ht ↦ (hIu_pos t (by linarith [hT1, Set.mem_Ici.mp ht])).ne'
    have hAQ_nz : ∀ t ∈ Ici T, A + x t .Qr ≠ 0 := fun t ht ↦ by
      have hq := hx_nn t (Set.mem_Ici.mpr (by linarith [hT1, Set.mem_Ici.mp ht])) .Qr
      linarith [hA_pos]
    exact (((continuousOn_const.mul ((hc .Iu).log hI_nz)).add
      ((continuousOn_const.mul (hc .Eu)).div (hc .Iu) hI_nz)).sub
      (continuousOn_const.mul ((continuousOn_const.add (hc .Qr)).log hAQ_nz))).add
      (continuousOn_const.mul continuousOn_id)
  have hG_anti : AntitoneOn G (Ici T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici T) hG_cont
      (f' := fun t ↦ (a + c) * (seirField params (x t) .Iu / x t .Iu) +
        ((params.k * seirField params (x t) .Eu) * x t .Iu -
          (params.k * x t .Eu) * seirField params (x t) .Iu) / (x t .Iu) ^ 2 -
        K_log * (seirField params (x t) .Qr / (A + x t .Qr)) + gap / 2) ?_ ?_
    · intro t ht; rw [interior_Ici] at ht
      have ht0 : 0 < t := by linarith [hT1, Set.mem_Ioi.mp ht]
      have hI_pos := hIu_pos t ht0
      have hAQ_pos : 0 < A + x t .Qr := by linarith [hx_nn t ht0.le .Qr]
      have h1 := ((hasDerivAt_coord_of_globalSEIRSol hx .Iu ht0).log hI_pos.ne').const_mul (a + c)
      have h2 := ((hasDerivAt_coord_of_globalSEIRSol hx .Eu ht0).const_mul params.k).div
        (hasDerivAt_coord_of_globalSEIRSol hx .Iu ht0) hI_pos.ne'
      have h3 := (((hasDerivAt_coord_of_globalSEIRSol hx .Qr ht0).const_add A).log
        hAQ_pos.ne').const_mul K_log
      have h4 := ((hasDerivAt_id' t).const_mul (gap / 2)).congr_deriv (mul_one _)
      exact (((h1.fun_add h2).fun_sub h3).fun_add h4).hasDerivWithinAt
    · intro t ht; rw [interior_Ici] at ht
      have ht_ge : T ≤ t := (Set.mem_Ioi.mp ht).le
      have ht0 : 0 < t := by linarith [hT1, ht_ge]
      have hI_pos := hIu_pos t ht0; have hnn := hx_nn t ht0.le
      have hN_pos : 0 < totalPop (x t) := hx.mem_posPopRegion ht0.le
      have hM_ge : A ≤ totalPop (x t) - x t .Qr := (hT t ht_ge).2.1
      have hQ_le : x t .Qr ≤ Qhi := (hT t ht_ge).2.2
      have hAQ_pos : 0 < A + x t .Qr := by linarith [hnn .Qr]
      have hid1 : (a + c) * (seirField params (x t) .Iu / x t .Iu) +
          ((params.k * seirField params (x t) .Eu) * x t .Iu -
            (params.k * x t .Eu) * seirField params (x t) .Iu) / (x t .Iu) ^ 2 =
          params.k * params.β * (x t .Su / totalPop (x t)) - a * c -
            (params.k * x t .Eu / x t .Iu - c) ^ 2 := by
        simp only [seirField_Eu, seirField_Iu, a, c]; field_simp [hI_pos.ne', hN_pos.ne']; ring
      have hSu_div : x t .Su / totalPop (x t) ≤ x t .Su / (A + x t .Qr) :=
        div_le_div_of_nonneg_left (hnn .Su) hAQ_pos (by linarith)
      have hSu_Qr : x t .Su ≤ (seirField params (x t) .Qr + params.d₁ * x t .Qr) /
          (params.p * params.m) := by
        rw [le_div_iff₀ hpm_pos]; simp only [seirField_Qr]; nlinarith [hnn .Eu]
      have hQr_ratio : x t .Qr / (A + x t .Qr) ≤ Qhi / (A + Qhi) := by
        rw [div_le_div_iff₀ hAQ_pos (by linarith)]; nlinarith
      have hid2 : params.k * params.β * (x t .Su / totalPop (x t)) ≤
          K_log * (seirField params (x t) .Qr / (A + x t .Qr)) +
            params.k * params.β * ((params.d₁ / (params.p * params.m)) * (Qhi / (A + Qhi))) := by
        calc params.k * params.β * (x t .Su / totalPop (x t))
            ≤ params.k * params.β * (x t .Su / (A + x t .Qr)) :=
                mul_le_mul_of_nonneg_left hSu_div (by positivity)
          _ ≤ params.k * params.β * (((seirField params (x t) .Qr + params.d₁ * x t .Qr) /
                (params.p * params.m)) / (A + x t .Qr)) := by gcongr
          _ = K_log * (seirField params (x t) .Qr / (A + x t .Qr)) +
                params.k * params.β * ((params.d₁ / (params.p * params.m)) *
                  (x t .Qr / (A + x t .Qr))) := by dsimp [K_log]; ring
          _ ≤ K_log * (seirField params (x t) .Qr / (A + x t .Qr)) +
                params.k * params.β * ((params.d₁ / (params.p * params.m)) *
                  (Qhi / (A + Qhi))) := by gcongr
      linarith [sq_nonneg (params.k * x t .Eu / x t .Iu - c)]
  have hlogI_tend : Tendsto (fun t ↦ Real.log (x t .Iu)) atTop atBot := by
    have hlin : Tendsto (fun t ↦ (F T + (gap / 2) * T + K_log * Real.log (A + Qhi) -
        (gap / 2) * t) / (a + c)) atTop atBot := by
      have htop : Tendsto (fun t ↦ -(gap / 2) * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
      simpa only [neg_mul, ← sub_eq_add_neg] using
        (tendsto_const_nhds.add_atBot htop).atBot_div_const (add_pos ha_pos hc_pos)
    refine tendsto_atBot_mono' _ ?_ hlin
    filter_upwards [eventually_ge_atTop T] with t ht
    have hGt := hG_anti (Set.mem_Ici.mpr le_rfl) ht ht
    have hI_pos := hIu_pos t (by linarith)
    have hnn := hx_nn t (hT0.trans ht)
    have hz_nn : 0 ≤ params.k * x t .Eu / x t .Iu :=
      div_nonneg (mul_nonneg hk.le (hnn .Eu)) hI_pos.le
    have hQ : x t .Qr ≤ Qhi := (hT t ht).2.2
    have hmul_log : K_log * Real.log (A + x t .Qr) ≤ K_log * Real.log (A + Qhi) :=
      mul_le_mul_of_nonneg_left
        (Real.log_le_log (by linarith [hnn .Qr]) (by linarith [hQ])) (by positivity)
    rw [le_div_iff₀ (add_pos ha_pos hc_pos)]
    dsimp [G, F] at hGt; linarith
  have hIu_tend : Tendsto (fun t ↦ x t .Iu) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp hlogI_tend).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ Real.exp_log (hIu_pos t ht))
  have hEu_tend : Tendsto (fun t ↦ x t .Eu) atTop (𝓝 0) := by
    refine tendsto_zero_of_deriv_le_neg_mul_add (T₀ := 0) (c := a)
      (y := fun t ↦ x t .Eu) (y' := fun t ↦ seirField params (x t) .Eu)
      (g := fun t ↦ params.β * x t .Iu) ha_pos
      ((continuous_coord .Eu).comp_continuousOn hx.continuousOn)
      (fun t ht ↦ hx_nn t ht .Eu) (fun t ht ↦ hasDerivAt_coord_of_globalSEIRSol hx .Eu ht)
      (fun t ht ↦ ?_) (by simpa only [mul_zero] using hIu_tend.const_mul params.β)
    have hnn := hx_nn t ht.le
    have hle1 : x t .Su / totalPop (x t) ≤ 1 :=
      (div_le_one (hx.mem_posPopRegion ht.le)).mpr (coord_le_totalPop_of_nonneg hnn .Su)
    have hdiv : x t .Su / totalPop (x t) * (params.β * x t .Iu) ≤ params.β * x t .Iu := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hle1 (mul_nonneg hβ.le (hnn .Iu))
    have hfoi : params.β * x t .Su * x t .Iu / totalPop (x t) =
        x t .Su / totalPop (x t) * (params.β * x t .Iu) := by ring
    simp only [seirField_Eu]; dsimp [a]; linarith
  exact ⟨hEu_tend, hIu_tend⟩

private lemma urban_infected_tendsto_zero_of_R0u_lt_one {params : Params} (hp : params.IsPos)
    (hR0u : R0u params < 1)
    {x₀ : EuclideanSpace ℝ Compartment} (hx₀ : x₀ ∈ ODE.nonnegOrthant Compartment)
    {x : ℝ → EuclideanSpace ℝ Compartment} (hx : IsGlobalSEIRSol params x₀ x) :
    Tendsto (fun t ↦ x t .Eu) atTop (𝓝 0) ∧ Tendsto (fun t ↦ x t .Iu) atTop (𝓝 0) := by
  have hx_nn := globalSEIRSol_mem_nonnegOrthant hp.isBiological hx₀ hx
  have hp_pos := hp
  rcases hp with ⟨hb₁, hβ, hμ, hm, hp0, hp1, hk, hγ, hd⟩
  have hmm : 0 < params.μc + params.m := add_pos_of_pos_of_nonneg hμ hm
  have hc_u : 0 < (params.γ + params.μc) * (params.k + params.m + params.μc) := by positivity
  by_cases hpm : params.p * params.m = 0
  · rw [R0u_def, div_lt_one hc_u] at hR0u
    have hQr0 : dfe params .Qr = 0 := by
      simp [dfe_Qr, show params.p * params.b₁ * params.m = params.b₁ * (params.p * params.m) by
        ring, hpm]
    have hNstar := totalPop_dfe_pos hp_pos.isBiological hb₁
    have hSu_nn : 0 ≤ dfe params .Su := by rw [dfe_Su]; positivity
    let gap_u : ℝ := (params.γ + params.μc) * (params.k + params.m + params.μc) -
        params.β * dfePropUrban params * params.k
    let η : ℝ := gap_u / (2 * params.β * params.k)
    have hη : 0 < η := div_pos (by linarith) (by positivity)
    obtain ⟨δu, hδu, hδu_lt⟩ := Metric.continuousAt_iff.mp
      (continuousAt_fst.div continuousAt_snd hNstar.ne' :
        ContinuousAt (fun z : ℝ × ℝ ↦ z.1 / z.2) (dfe params .Su, totalPop (dfe params))) η hη
    let δ := min δu (totalPop (dfe params) / 2)
    have hδ : 0 < δ := lt_min hδu (half_pos hNstar)
    have hev_u : ∀ᶠ t in atTop, x t .Su / totalPop (x t) ≤ dfePropUrban params + η := by
      filter_upwards [eventually_ge_atTop (0 : ℝ),
        eventually_su_add_eu_le hp_pos hx₀ hx (half_pos hδ),
        eventually_non_qr_ge hp_pos hx₀ hx (half_pos hδ)] with t ht hsu hM
      have hnn := hx_nn t ht
      have hM_eq : dfe params .Su + dfe params .Sr = totalPop (dfe params) := by
        rw [totalPop_def, sum_compartment]
        simp [dfe_Eu, dfe_Iu, dfe_Ru, hQr0, dfe_Er, dfe_Ir, dfe_Rr]
      have hδ_leN : δ ≤ totalPop (dfe params) / 2 := min_le_right _ _
      have hdiv_le : x t .Su / totalPop (x t) ≤
          (dfe params .Su + δ / 2) / (totalPop (dfe params) - δ / 2) :=
        div_le_div₀ (by linarith [hSu_nn, hδ]) (by linarith [hnn .Eu, hsu])
          (by linarith [hNstar, hδ_leN]) (by linarith [hnn .Qr, hM, hM_eq])
      have hdist : dist (dfe params .Su + δ / 2, totalPop (dfe params) - δ / 2)
          (dfe params .Su, totalPop (dfe params)) < δu := by
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
        have hδ_le : δ ≤ δu := min_le_left _ _
        constructor <;> simp only [add_sub_cancel_left, sub_sub_cancel_left, abs_neg] <;>
          rw [abs_of_pos (half_pos hδ)] <;> linarith
      have hval := hδu_lt hdist
      rw [Real.dist_eq, abs_sub_lt_iff] at hval
      dsimp only [Pi.div_apply] at hval; rw [dfePropUrban_def]; linarith
    have hR0u_eta : params.β * (dfePropUrban params + η) * params.k <
        (params.γ + params.μc) * (params.k + params.m + params.μc) := by
      have : params.β * η * params.k = gap_u / 2 := by dsimp [η]; field_simp [hβ.ne', hk.ne']
      dsimp [gap_u] at this ⊢; linarith
    exact infected_pair_tendsto_zero hp_pos hx₀ hx .Su .Eu .Iu
      (dE := params.k + params.m + params.μc) (bM := 0) (pM := dfePropUrban params + η)
      (by positivity) (add_nonneg (dfePropUrban_pos hp_pos.isBiological hb₁).le hη.le)
      le_rfl hR0u_eta
      (fun t ht ↦ (hasDerivAt_coord_of_globalSEIRSol hx .Eu ht).congr_deriv (by
        simp only [seirField_Eu]; ring))
      (fun t ht ↦ (hasDerivAt_coord_of_globalSEIRSol hx .Iu ht).congr_deriv (by
        simp only [seirField_Iu]; ring))
      (by simpa only [zero_mul] using (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) atTop _))
      hev_u
  · have hpm_pos : 0 < params.p * params.m :=
      lt_of_le_of_ne (mul_nonneg hp0 hm) (Ne.symm hpm)
    by_cases hzero : x₀ .Eu = 0 ∧ x₀ .Iu = 0
    · have hz := urban_infected_eq_zero_of_init_zero hp_pos hx₀ hx hzero.1 hzero.2
      exact ⟨tendsto_const_nhds.congr'
          ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hz t ht).1.symm),
        tendsto_const_nhds.congr'
          ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hz t ht).2.symm)⟩
    · have hpos_init : 0 < x₀ .Eu ∨ 0 < x₀ .Iu := by
        rcases eq_or_lt_of_le (hx₀ .Eu) with hE0 | hEpos
        · right; exact lt_of_le_of_ne (hx₀ .Iu) (fun hI0 ↦ hzero ⟨hE0.symm, hI0.symm⟩)
        · exact Or.inl hEpos
      exact urban_infected_tendsto_zero_of_pos_init hp_pos hpm_pos hR0u hx₀ hx hpos_init

/-- **Unconditional global asymptotic stability of `E₀` (`R0 < 1`)**: whenever `params.IsPos` and
`R0 params < 1`, every global SEIR trajectory starting in
`ODE.nonnegOrthant Compartment ∩ posPopRegion` converges to `dfe params`. -/
theorem dfe_globalAttractor_of_R0_lt_one {params : Params} (hp : params.IsPos)
    (hR0 : R0 params < 1)
    {x₀ : EuclideanSpace ℝ Compartment} (hx₀ : x₀ ∈ ODE.nonnegOrthant Compartment)
    {x : ℝ → EuclideanSpace ℝ Compartment} (hx : IsGlobalSEIRSol params x₀ x) :
    Tendsto x atTop (𝓝 (dfe params)) := by
  have hx_nn := globalSEIRSol_mem_nonnegOrthant hp.isBiological hx₀ hx
  have hp_pos := hp
  rcases hp with ⟨hb₁, hβ, hμ, hm, hp0, hp1, hk, hγ, hd⟩
  have h1p := hp_pos.isBiological.one_sub_p_nonneg
  have hmm : 0 < params.μc + params.m := add_pos_of_pos_of_nonneg hμ hm
  rw [R0_def] at hR0
  have hR0u : R0u params < 1 := lt_of_le_of_lt (le_max_left _ _) hR0
  have hR0r : R0r params < 1 := lt_of_le_of_lt (le_max_right _ _) hR0
  obtain ⟨hEu, hIu⟩ := urban_infected_tendsto_zero_of_R0u_lt_one hp_pos hR0u hx₀ hx
  obtain ⟨hSu, hQr⟩ := tendsto_Su_Qr_of_urban_infected_zero hp_pos.isBiological hx₀ hx hEu hIu
  let Nu : ℝ → ℝ := fun t ↦ x t .Su + x t .Eu + x t .Iu + x t .Ru
  let Nr : ℝ → ℝ := fun t ↦ x t .Sr + x t .Er + x t .Ir + x t .Rr
  have hNu : Tendsto Nu atTop (𝓝 (dfe params .Su)) := by
    refine tendsto_of_deriv_eq_neg_mul_add (g := fun t ↦ (-params.m) *
        (x t .Su - dfe params .Su + x t .Eu)) hμ
      (((((continuous_coord .Su).add (continuous_coord .Eu)).add (continuous_coord .Iu)).add
        (continuous_coord .Ru)).comp_continuousOn hx.continuousOn) (fun t ht ↦ ?_)
      (by simpa only [sub_self, zero_add, mul_zero] using
        ((hSu.sub_const (dfe params .Su)).add hEu).const_mul (-params.m))
    have hderiv := (((hasDerivAt_coord_of_globalSEIRSol hx .Su ht).add
      (hasDerivAt_coord_of_globalSEIRSol hx .Eu ht)).add
      (hasDerivAt_coord_of_globalSEIRSol hx .Iu ht)).add
      (hasDerivAt_coord_of_globalSEIRSol hx .Ru ht)
    simp only [seirField_Su, seirField_Eu, seirField_Iu, seirField_Ru] at hderiv
    exact hderiv.congr_deriv (by rw [dfe_Su]; field_simp [hmm.ne']; ring)
  have hNr : Tendsto Nr atTop (𝓝 (dfe params .Sr)) := by
    refine tendsto_of_deriv_eq_neg_mul_add (g := fun t ↦ (1 - params.p) * params.m *
        (x t .Su - dfe params .Su + x t .Eu)) hμ
      (((((continuous_coord .Sr).add (continuous_coord .Er)).add (continuous_coord .Ir)).add
        (continuous_coord .Rr)).comp_continuousOn hx.continuousOn) (fun t ht ↦ ?_)
      (by simpa only [sub_self, zero_add, mul_zero] using
        ((hSu.sub_const (dfe params .Su)).add hEu).const_mul ((1 - params.p) * params.m))
    have hderiv := (((hasDerivAt_coord_of_globalSEIRSol hx .Sr ht).add
      (hasDerivAt_coord_of_globalSEIRSol hx .Er ht)).add
      (hasDerivAt_coord_of_globalSEIRSol hx .Ir ht)).add
      (hasDerivAt_coord_of_globalSEIRSol hx .Rr ht)
    simp only [seirField_Sr, seirField_Er, seirField_Ir, seirField_Rr] at hderiv
    exact hderiv.congr_deriv (by rw [dfe_Sr, dfe_Su]; field_simp [hμ.ne', hmm.ne']; ring)
  have hN_tend : Tendsto (fun t ↦ totalPop (x t)) atTop (𝓝 (totalPop (dfe params))) := by
    have h1 : (fun t ↦ totalPop (x t)) = fun t ↦ Nu t + x t .Qr + Nr t := by
      funext t; rw [totalPop_def, sum_compartment]; dsimp [Nu, Nr]; ring
    have h2 : totalPop (dfe params) = dfe params .Su + dfe params .Qr + dfe params .Sr := by
      rw [totalPop_def, sum_compartment]; simp [dfe_Eu, dfe_Iu, dfe_Ru, dfe_Er, dfe_Ir, dfe_Rr]
    rw [h1, h2]; exact (hNu.add hQr).add hNr
  have hNr_div : Tendsto (fun t ↦ Nr t / totalPop (x t)) atTop (𝓝 (dfePropRural params)) := by
    rw [dfePropRural_def]; exact hNr.div hN_tend (totalPop_dfe_pos hp_pos.isBiological hb₁).ne'
  have hc_r : 0 < (params.γ + params.μc) * (params.k + params.μc) := by positivity
  rw [R0r_def, div_lt_one hc_r] at hR0r
  let gap_r : ℝ := (params.γ + params.μc) * (params.k + params.μc) -
      params.β * dfePropRural params * params.k
  let η : ℝ := gap_r / (2 * params.β * params.k)
  have hη : 0 < η := div_pos (by linarith) (by positivity)
  have hev_r : ∀ᶠ t in atTop, x t .Sr / totalPop (x t) ≤ dfePropRural params + η := by
    filter_upwards [eventually_ge_atTop (0 : ℝ),
      hNr_div.eventually (Iic_mem_nhds (lt_add_of_pos_right _ hη))] with t ht hnr
    exact (div_le_div_of_nonneg_right
      (by dsimp [Nr]; linarith [(hx_nn t ht) .Er, (hx_nn t ht) .Ir, (hx_nn t ht) .Rr])
      (hx.mem_posPopRegion ht).le).trans hnr
  have hR0r_eta : params.β * (dfePropRural params + η) * params.k <
      (params.γ + params.μc) * (params.k + params.μc) := by
    have : params.β * η * params.k = gap_r / 2 := by dsimp [η]; field_simp [hβ.ne', hk.ne']
    dsimp [gap_r] at this ⊢; linarith
  have h_r := infected_pair_tendsto_zero hp_pos hx₀ hx .Sr .Er .Ir
    (dE := params.k + params.μc) (bM := (1 - params.p) * params.m) (pM := dfePropRural params + η)
    (by positivity) (add_nonneg (dfePropRural_nonneg hp_pos.isBiological hb₁) hη.le)
    (mul_nonneg h1p hm) hR0r_eta
    (fun t ht ↦ (hasDerivAt_coord_of_globalSEIRSol hx .Er ht).congr_deriv (by
      simp only [seirField_Er]; ring))
    (fun t ht ↦ (hasDerivAt_coord_of_globalSEIRSol hx .Ir ht).congr_deriv (by
      simp only [seirField_Ir]; ring))
    (by simpa only [mul_zero] using hEu.const_mul ((1 - params.p) * params.m)) hev_r
  exact tendsto_rest_of_infected_tendsto_zero hp_pos.isBiological hx₀ hx hEu hIu h_r.1 h_r.2

/-- **Unconditional global asymptotic stability of `E₀` when `β * k < (γ + μc) * (k + μc)`**. -/
theorem dfe_globalAttractor_of_beta_k_lt {params : Params} (hp : params.IsPos)
    (hbk : params.β * params.k < (params.γ + params.μc) * (params.k + params.μc))
    {x₀ : EuclideanSpace ℝ Compartment} (hx₀ : x₀ ∈ ODE.nonnegOrthant Compartment)
    {x : ℝ → EuclideanSpace ℝ Compartment} (hx : IsGlobalSEIRSol params x₀ x) :
    Tendsto x atTop (𝓝 (dfe params)) := by
  have hx_nn := globalSEIRSol_mem_nonnegOrthant hp.isBiological hx₀ hx
  have hR0u : params.β * 1 * params.k <
      (params.γ + params.μc) * (params.k + params.m + params.μc) := by
    have := hp.2.2.2.1; have := hp.2.2.1; have := hp.2.2.2.2.2.2.2.1; nlinarith
  have hev : ∀ (c : Compartment), ∀ᶠ t in atTop, x t c / totalPop (x t) ≤ 1 := fun c ↦ by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (div_le_one (hx.mem_posPopRegion ht)).mpr (coord_le_totalPop_of_nonneg (hx_nn t ht) c)
  exact global_infected_decay_of_prop_bound hp hx₀ hx zero_le_one zero_le_one
    hR0u (by simpa only [mul_one] using hbk) (hev .Su) (hev .Sr)

/-- For every `p ∈ [0, 1]`, every global SEIR trajectory of `paperParams p` starting in
`ODE.nonnegOrthant Compartment ∩ posPopRegion` converges to `dfe (paperParams p)`. -/
theorem paperParams_dfe_globalAttractor {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {x₀ : EuclideanSpace ℝ Compartment} (hx₀ : x₀ ∈ ODE.nonnegOrthant Compartment)
    {x : ℝ → EuclideanSpace ℝ Compartment} (hx : IsGlobalSEIRSol (paperParams p) x₀ x) :
    Tendsto x atTop (𝓝 (dfe (paperParams p))) :=
  dfe_globalAttractor_of_beta_k_lt (paperParams_isPos hp0 hp1)
    (by simp only [paperParams_β, paperParams_k, paperParams_γ, paperParams_μc]; norm_num)
    hx₀ hx

end DFEGlobalStability

/-! ## 4. Section 4.1–4.2 Simulation Witnesses and Source Discrepancies -/

section Sec42Witnesses

/-- Five `(S_u, E_u, I_u)` initial triples used in Section 4.2.2 (`chapter04.tex:102`). -/
def sec422UrbanInitialTriples : Fin 5 → ℝ × ℝ × ℝ
  | 0 => (20, 40, 10)
  | 1 => (107, 36, 21)
  | 2 => (238, 46, 32)
  | 3 => (175, 14, 30)
  | 4 => (175, 34, 50)

/-- Five `(S_r, E_r, I_r)` initial triples used in Section 4.2.2 (`chapter04.tex:102`). -/
noncomputable def sec422RuralInitialTriples : Fin 5 → ℝ × ℝ × ℝ
  | 0 => (50, 40, 4)
  | 1 => (63.376, 49.1008, 30.2826)
  | 2 => (69.376, 19.1008, 49.2826)
  | 3 => (73.654, 20.527, 9.019)
  | 4 => (80.654, 39.527, 9.019)

/-- Combine urban and rural `(S, E, I)` triples with `(R_u, Q_r, R_r) = (0, 0, 0)` into a
9-compartment state. -/
def mkSec422State (u r : ℝ × ℝ × ℝ) : EuclideanSpace ℝ Compartment :=
  mkState u.1 u.2.1 u.2.2 0 0 r.1 r.2.1 r.2.2 0

theorem sec422UrbanInitialTriples_def (i : Fin 5) :
    sec422UrbanInitialTriples i = match i with
      | 0 => (20, 40, 10) | 1 => (107, 36, 21) | 2 => (238, 46, 32)
      | 3 => (175, 14, 30) | 4 => (175, 34, 50) := by fin_cases i <;> rfl

theorem sec422RuralInitialTriples_def (i : Fin 5) :
    sec422RuralInitialTriples i = match i with
      | 0 => (50, 40, 4) | 1 => (63.376, 49.1008, 30.2826) | 2 => (69.376, 19.1008, 49.2826)
      | 3 => (73.654, 20.527, 9.019) | 4 => (80.654, 39.527, 9.019) := by fin_cases i <;> rfl

theorem mkSec422State_def (u r : ℝ × ℝ × ℝ) :
    mkSec422State u r = mkState u.1 u.2.1 u.2.2 0 0 r.1 r.2.1 r.2.2 0 := by rfl

/-- Section 4.2.1 initial state `paperBaselineInitialState` admits a unique global positive
trajectory under `paperParams p` (`p ∈ [0, 1]`) converging to `dfe (paperParams p)`. -/
theorem sec421_baseline_converges_to_dfe {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    paperBaselineInitialState ∈ posFeasibleRegion (paperParams p) ∧
      ∃ x : ℝ → EuclideanSpace ℝ Compartment,
        IsGlobalSEIRSol (paperParams p) paperBaselineInitialState x ∧
        (∀ t ∈ Ici 0, x t ∈ posFeasibleRegion (paperParams p)) ∧
        (∀ t ∈ Ici 0, ∀ c : Compartment, 0 < x t c) ∧
        Tendsto x atTop (𝓝 (dfe (paperParams p))) := by
  have hp := paperParams_isPos hp0 hp1
  obtain ⟨_, hpos⟩ := paperBaselineInitialState_mem_posFeasibleRegion
  have hmem : paperBaselineInitialState ∈ posFeasibleRegion (paperParams p) := by
    refine ⟨⟨fun c ↦ (hpos c).le, ?_⟩, mem_posPopRegion_iff.mpr ?_⟩ <;>
      simp only [paperBaselineInitialState_def, totalPop_mkState, Params.minDeathRate_def,
        paperParams_b₁, paperParams_μc, paperParams_d₁] <;> norm_num
  obtain ⟨x, hx, hp_pos, _⟩ := existsUnique_globalSEIRSol_pos hp.isBiological hpos
  exact ⟨hmem, x, hx, globalSEIRSol_mem_posFeasibleRegion hp.isBiological hmem hx, hp_pos,
    paperParams_dfe_globalAttractor hp0 hp1 hmem.1.1 hx⟩

/-- Every `(i, j)` pair of Section 4.2.2 urban and rural initial triples produces a state in
`posFeasibleRegion (paperParams p)` whose unique global SEIR solution converges to
`dfe (paperParams p)`. -/
theorem sec422_trajectories_converge_to_dfe {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (i j : Fin 5) :
    let x₀ := mkSec422State (sec422UrbanInitialTriples i) (sec422RuralInitialTriples j)
    x₀ ∈ posFeasibleRegion (paperParams p) ∧
      ∃ x : ℝ → EuclideanSpace ℝ Compartment,
        IsGlobalSEIRSol (paperParams p) x₀ x ∧
        (∀ t ∈ Ici 0, x t ∈ posFeasibleRegion (paperParams p)) ∧
        Tendsto x atTop (𝓝 (dfe (paperParams p))) := by
  intro x₀
  have hp := paperParams_isPos hp0 hp1
  have hu_pos : 0 < (sec422UrbanInitialTriples i).1 ∧ 0 < (sec422UrbanInitialTriples i).2.1 ∧
      0 < (sec422UrbanInitialTriples i).2.2 ∧ (sec422UrbanInitialTriples i).1 +
        (sec422UrbanInitialTriples i).2.1 + (sec422UrbanInitialTriples i).2.2 ≤ 320 := by
    fin_cases i <;> simp [sec422UrbanInitialTriples] <;> norm_num
  have hr_pos : 0 < (sec422RuralInitialTriples j).1 ∧ 0 < (sec422RuralInitialTriples j).2.1 ∧
      0 < (sec422RuralInitialTriples j).2.2 ∧ (sec422RuralInitialTriples j).1 +
        (sec422RuralInitialTriples j).2.1 + (sec422RuralInitialTriples j).2.2 ≤ 150 := by
    fin_cases j <;> simp [sec422RuralInitialTriples] <;> norm_num
  have hpop : 0 < totalPop x₀ ∧ totalPop x₀ ≤ 500 := by
    simp only [x₀, mkSec422State, totalPop_mkState]; constructor <;> linarith
  have hmem : x₀ ∈ posFeasibleRegion (paperParams p) := by
    refine ⟨⟨fun c ↦ ?_, ?_⟩, mem_posPopRegion_iff.mpr hpop.1⟩
    · cases c <;> simp only [x₀, mkSec422State, mkState_Su, mkState_Eu, mkState_Iu, mkState_Ru,
        mkState_Qr, mkState_Sr, mkState_Er, mkState_Ir, mkState_Rr] <;> linarith
    · have hbd : (500 : ℝ) ≤ (paperParams p).b₁ / (paperParams p).minDeathRate := by
        simp only [Params.minDeathRate_def, paperParams_b₁, paperParams_μc, paperParams_d₁]
        norm_num
      linarith [hpop.2]
  obtain ⟨x, hx, -, -⟩ := existsUnique_globalSEIRSol hp.isBiological hmem.1.1 hmem.2
  exact ⟨hmem, x, hx, globalSEIRSol_mem_posFeasibleRegion hp.isBiological hmem hx,
    paperParams_dfe_globalAttractor hp0 hp1 hmem.1.1 hx⟩

/-- **Source discrepancy witness for Sections 4.2.1–4.2.2 (`chapter04.tex:49, 122`)**:
1. Both Table 4.2 (`paperParams p`) and `{ paperParams p with μc := 0.62 }` (`0 ≤ p ≤ 1`) yield
   `R0 < 0.01 ≠ 0.15` and `dfe .Su ≠ 487.05` (with `dfe .Eu = dfe .Iu = 0 ≠ 325.24, 45.29`).
2. `chapter04.tex:122` claims convergence to `E₁` when `R0 < 1`, whereas `paperParams p` satisfies
   `R0 < 1` and admits no endemic equilibrium (`Iu > 0` or `Ir > 0`) in `ODE.nonnegOrthant ∩
   posPopRegion`. -/
theorem erratum_sec42_dfe_discrepancies {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (R0 (paperParams p) < 1 / 100 ∧ R0 (paperParams p) ≠ 0.15 ∧
      dfe (paperParams p) .Su ≠ 487.05 ∧ dfe (paperParams p) .Eu ≠ 325.24 ∧
      dfe (paperParams p) .Iu ≠ 45.29) ∧
    (let q := { paperParams p with μc := 0.62 };
      R0 q < 1 / 1000 ∧ R0 q ≠ 0.15 ∧ dfe q .Su ≠ 487.05) ∧
    (∀ x ∈ ODE.nonnegOrthant Compartment, 0 < totalPop x → seirField (paperParams p) x = 0 →
      x .Iu = 0 ∧ x .Ir = 0) := by
  have hp := paperParams_isPos hp0 hp1
  let q : Params := { paperParams p with μc := 0.62 }
  have hp_q : q.IsPos := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [q, paperParams_b₁, paperParams_β, paperParams_m, paperParams_p, paperParams_k,
        paperParams_γ, paperParams_d₁] <;> linarith
  have hle1 (r : Params) (hr : r.IsPos) : dfePropUrban r ≤ 1 ∧ dfePropRural r ≤ 1 := by
    have := dfePropUrban_add_dfePropRural_le_one hr.isBiological hr.1
    exact ⟨by linarith [dfePropRural_nonneg hr.isBiological hr.1],
      by linarith [dfePropUrban_pos hr.isBiological hr.1]⟩
  have hp_r0 : R0 (paperParams p) < 1 / 100 := by
    obtain ⟨h1, h2⟩ := hle1 _ hp
    have hu0 := (dfePropUrban_pos hp.isBiological hp.1).le
    have hr0 := dfePropRural_nonneg hp.isBiological hp.1
    rw [R0_def, max_lt_iff]; constructor
    · rw [R0u_def, div_lt_iff₀ (by
        simp only [paperParams_γ, paperParams_μc, paperParams_k, paperParams_m]; norm_num)]
      simp only [paperParams_β, paperParams_k, paperParams_γ, paperParams_μc, paperParams_m]
      nlinarith
    · rw [R0r_def, div_lt_iff₀ (by
        simp only [paperParams_γ, paperParams_μc, paperParams_k]; norm_num)]
      simp only [paperParams_β, paperParams_k, paperParams_γ, paperParams_μc]; nlinarith
  have hqβ : q.β = 28e-5 := paperParams_β p
  have hqμ : q.μc = 0.62 := rfl; have hqm : q.m = 182e-6 := paperParams_m p
  have hqk : q.k = 0.1961 := paperParams_k p; have hqγ : q.γ = 714e-4 := paperParams_γ p
  have hq_r0 : R0 q < 1 / 1000 := by
    obtain ⟨h1, h2⟩ := hle1 _ hp_q
    have hu0 := (dfePropUrban_pos hp_q.isBiological hp_q.1).le
    have hr0 := dfePropRural_nonneg hp_q.isBiological hp_q.1
    rw [R0_def, max_lt_iff]; constructor
    · rw [R0u_def, div_lt_iff₀ (by rw [hqγ, hqμ, hqk, hqm]; norm_num), hqβ, hqk, hqγ, hqμ, hqm]
      nlinarith
    · rw [R0r_def, div_lt_iff₀ (by rw [hqγ, hqμ, hqk]; norm_num), hqβ, hqk, hqγ, hqμ]; nlinarith
  refine ⟨⟨hp_r0, by linarith, ?_, by simp [dfe_Eu]; norm_num, by simp [dfe_Iu]; norm_num⟩,
    ⟨hq_r0, ne_of_lt (lt_trans hq_r0 (by norm_num)), ?_⟩, fun x hx_nn hx_pos hx_eq ↦ ?_⟩
  · simp only [dfe_Su, paperParams_b₁, paperParams_μc, paperParams_m]; norm_num
  · rw [dfe_Su, show q.b₁ = (paperParams p).b₁ from rfl, paperParams_b₁, hqμ, hqm]; norm_num
  · have htend := paperParams_dfe_globalAttractor hp0 hp1 hx_nn
      ⟨rfl, fun _ _ ↦ mem_posPopRegion_iff.mpr hx_pos, fun t _ ↦ by
        simpa [hx_eq] using hasDerivWithinAt_const t (Ici (0 : ℝ)) x⟩
    have heq := tendsto_nhds_unique htend tendsto_const_nhds
    exact ⟨by rw [← heq]; simp [dfe_Iu], by rw [← heq]; simp [dfe_Ir]⟩

end Sec42Witnesses

end Papers.arxiv_2205_05618
