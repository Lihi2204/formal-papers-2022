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
public import PaperLib.Analysis.ODE.HyperbolicLinear
public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Analysis.ODE.PlanarStability
public import PaperLib.Analysis.ODE.RouthHurwitz

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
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

@[expose] public section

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
      | 1, 1 => -(params.γ + params.μc) := rfl

/-- `2 × 2` infected rural block `(Er, Ir)` of `seirJacobian params (dfe params)`. -/
noncomputable def dfeRuralInfectedBlock (params : Params) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -(params.k + params.μc)
    | 0, 1 => params.β * dfePropRural params
    | 1, 0 => params.k
    | 1, 1 => -(params.γ + params.μc)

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
  have h0 : ((seirJacobian params (dfe params)).toSquareBlock dfeBlockOrder 0).charpoly =
      X + C params.μc := by
    let e := dfeSingletonEquiv .Ru 0 (by intro d; cases d <;> decide)
    rw [← Matrix.charpoly_reindex e, charpoly_fin_one_eq]
    simp [Matrix.toSquareBlock_def, e, dfeSingletonEquiv, sub_eq_add_neg]
  have h1 : ((seirJacobian params (dfe params)).toSquareBlock dfeBlockOrder 1).charpoly =
      X + C params.μc := by
    let e := dfeSingletonEquiv .Rr 1 (by intro d; cases d <;> decide)
    rw [← Matrix.charpoly_reindex e, charpoly_fin_one_eq]
    simp [Matrix.toSquareBlock_def, e, dfeSingletonEquiv, sub_eq_add_neg]
  have h2 : ((seirJacobian params (dfe params)).toSquareBlock dfeBlockOrder 2).charpoly =
      X + C params.d₁ := by
    let e := dfeSingletonEquiv .Qr 2 (by intro d; cases d <;> decide)
    rw [← Matrix.charpoly_reindex e, charpoly_fin_one_eq]
    simp [Matrix.toSquareBlock_def, e, dfeSingletonEquiv, sub_eq_add_neg]
  have h3 : ((seirJacobian params (dfe params)).toSquareBlock dfeBlockOrder 3).charpoly =
      X + C params.μc := by
    let e := dfeSingletonEquiv .Sr 3 (by intro d; cases d <;> decide)
    rw [← Matrix.charpoly_reindex e, charpoly_fin_one_eq]
    simp [Matrix.toSquareBlock_def, e, dfeSingletonEquiv, sub_eq_add_neg]
  have h4 : ((seirJacobian params (dfe params)).toSquareBlock dfeBlockOrder 4).charpoly =
      X + C (params.μc + params.m) := by
    let e := dfeSingletonEquiv .Su 4 (by intro d; cases d <;> decide)
    rw [← Matrix.charpoly_reindex e, charpoly_fin_one_eq]
    simp [Matrix.toSquareBlock_def, e, dfeSingletonEquiv, sub_eq_add_neg]
    ring
  have h5 : ((seirJacobian params (dfe params)).toSquareBlock dfeBlockOrder 5).charpoly =
      (dfeRuralInfectedBlock params).charpoly := by
    let e := dfePairEquiv .Er .Ir (by decide) 5 (by intro d; cases d <;> decide)
    rw [← Matrix.charpoly_reindex e]
    congr 1; ext i j
    fin_cases i <;> fin_cases j
    · simp [Matrix.toSquareBlock_def, e, dfePairEquiv, dfeRuralInfectedBlock]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.toSquareBlock_def,
        Matrix.of_apply, e, dfePairEquiv, seirJacobian_apply, dfe_Ir, sub_zero,
        dfeRuralInfectedBlock, dfePropRural_def]
      exact seirJacobian_dfe_N_sq_cancel hN .Sr
    · simp [Matrix.toSquareBlock_def, e, dfePairEquiv, dfeRuralInfectedBlock]
    · simp [Matrix.toSquareBlock_def, e, dfePairEquiv, dfeRuralInfectedBlock]
  have h6 : ((seirJacobian params (dfe params)).toSquareBlock dfeBlockOrder 6).charpoly =
      (dfeUrbanInfectedBlock params).charpoly := by
    let e := dfePairEquiv .Eu .Iu (by decide) 6 (by intro d; cases d <;> decide)
    rw [← Matrix.charpoly_reindex e]
    congr 1; ext i j
    fin_cases i <;> fin_cases j
    · simp [Matrix.toSquareBlock_def, e, dfePairEquiv, dfeUrbanInfectedBlock]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.toSquareBlock_def,
        Matrix.of_apply, e, dfePairEquiv, seirJacobian_apply, dfe_Iu, sub_zero,
        dfeUrbanInfectedBlock, dfePropUrban_def]
      exact seirJacobian_dfe_N_sq_cancel hN .Su
    · simp [Matrix.toSquareBlock_def, e, dfePairEquiv, dfeUrbanInfectedBlock]
    · simp [Matrix.toSquareBlock_def, e, dfePairEquiv, dfeUrbanInfectedBlock]
  rw [hbt, h0, h1, h2, h3, h4, h5, h6]; ring

private lemma dfeUrbanInfectedBlock_isHurwitzStable_iff {params : Params}
    (hp : params.IsBiological) (hb₁ : 0 < params.b₁) :
    (dfeUrbanInfectedBlock params).IsHurwitzStable ↔ R0u params < 1 := by
  have _ := dfePropUrban_pos hp hb₁
  rcases hp with ⟨_, _, hμ, hm, _, _, hk, hγ, _⟩
  have ha : 0 < params.k + params.m + params.μc := by linarith
  have hc : 0 < params.γ + params.μc := by linarith
  have hden : 0 < (params.γ + params.μc) * (params.k + params.m + params.μc) := mul_pos hc ha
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
  have hb : 0 < params.k + params.μc := by linarith
  have hc : 0 < params.γ + params.μc := by linarith
  have hden : 0 < (params.γ + params.μc) * (params.k + params.μc) := mul_pos hc hb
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
    have hzBu : (dfeUrbanInfectedBlock params).IsHurwitzStable :=
      Matrix.isHurwitzStable_iff.mpr fun z hz ↦ h z (by
        simp only [map_mul, map_pow, hz, mul_zero, zero_mul])
    have hzBr : (dfeRuralInfectedBlock params).IsHurwitzStable :=
      Matrix.isHurwitzStable_iff.mpr fun z hz ↦ h z (by
        simp only [map_mul, map_pow, hz, mul_zero])
    exact ⟨hBu.mp hzBu, hBr.mp hzBr⟩
  · rintro ⟨hR0u, hR0r⟩ z hz
    simp only [map_mul, map_pow, map_add, aeval_X, aeval_C, mul_eq_zero,
      pow_eq_zero_iff (by norm_num : 3 ≠ 0)] at hz
    rcases hz with ((((h1 | h2) | h3) | h4) | h5)
    · rw [eq_neg_of_add_eq_zero_left h1]; norm_num; linarith
    · rw [eq_neg_of_add_eq_zero_left h2]; norm_num; exact hμ
    · rw [eq_neg_of_add_eq_zero_left h3]; norm_num; exact hd
    · exact Matrix.isHurwitzStable_iff.mp (hBu.mpr hR0u) z h4
    · exact Matrix.isHurwitzStable_iff.mp (hBr.mpr hR0r) z h5

/-- When `params.IsBiological`, `0 < params.b₁`, and `1 < R0 params`, the `9 × 9` Jacobian at
`dfe params` has a strictly positive real eigenvalue (and in particular is not Hurwitz stable). -/
theorem exists_pos_eigenvalue_seirJacobian_dfe_of_R0_gt_one {params : Params}
    (hp : params.IsBiological) (hb₁ : 0 < params.b₁) (hR0 : 1 < R0 params) :
    (∃ μ : ℝ, 0 < μ ∧ aeval (μ : ℂ) (seirJacobian params (dfe params)).charpoly = 0) ∧
      ¬ (seirJacobian params (dfe params)).IsHurwitzStable := by
  have hchar := charpoly_seirJacobian_dfe hp hb₁
  have hnot : ¬ (seirJacobian params (dfe params)).IsHurwitzStable := fun h ↦ by
    have := (isHurwitzStable_seirJacobian_dfe_iff hp hb₁).mp h; linarith
  refine ⟨?_, hnot⟩
  have hR0_cases : 1 < R0u params ∨ 1 < R0r params := by simpa [R0_def] using hR0
  rcases hR0_cases with hR0u | hR0r
  · have hdet : (dfeUrbanInfectedBlock params).det < 0 := by
      rcases hp with ⟨_, _, hμ, hm, _, _, hk, hγ, _⟩
      have ha : 0 < params.k + params.m + params.μc := by linarith
      have hc : 0 < params.γ + params.μc := by linarith
      have hden : 0 < (params.γ + params.μc) * (params.k + params.m + params.μc) := mul_pos hc ha
      rw [R0u_def, one_lt_div hden] at hR0u
      simp only [dfeUrbanInfectedBlock, Matrix.det_fin_two, Matrix.of_apply]; nlinarith
    obtain ⟨μ, hμ_pos, hroot⟩ := ODE.exists_pos_of_isPlanarCharRoot_of_det_neg
      (a := dfeUrbanInfectedBlock params 0 0) (b := dfeUrbanInfectedBlock params 0 1)
      (c := dfeUrbanInfectedBlock params 1 0) (d := dfeUrbanInfectedBlock params 1 1)
      (by simpa [Matrix.det_fin_two] using hdet)
    have hev : aeval (μ : ℂ) (dfeUrbanInfectedBlock params).charpoly = 0 := by
      have hr' := (ODE.isPlanarCharRoot_iff_charpoly (dfeUrbanInfectedBlock params) (μ : ℂ)).mpr
        hroot
      have hmap : (dfeUrbanInfectedBlock params).map Complex.ofReal =
          (dfeUrbanInfectedBlock params).map (algebraMap ℝ ℂ) := rfl
      rw [hmap, Matrix.charpoly_map, Polynomial.eval_map_algebraMap] at hr'
      exact hr'
    refine ⟨μ, hμ_pos, ?_⟩
    rw [hchar]; simp only [map_mul, map_pow, hev, mul_zero, zero_mul]
  · have hdet : (dfeRuralInfectedBlock params).det < 0 := by
      rcases hp with ⟨_, _, hμ, _, _, _, hk, hγ, _⟩
      have hb : 0 < params.k + params.μc := by linarith
      have hc : 0 < params.γ + params.μc := by linarith
      have hden : 0 < (params.γ + params.μc) * (params.k + params.μc) := mul_pos hc hb
      rw [R0r_def, one_lt_div hden] at hR0r
      simp only [dfeRuralInfectedBlock, Matrix.det_fin_two, Matrix.of_apply]; nlinarith
    obtain ⟨μ, hμ_pos, hroot⟩ := ODE.exists_pos_of_isPlanarCharRoot_of_det_neg
      (a := dfeRuralInfectedBlock params 0 0) (b := dfeRuralInfectedBlock params 0 1)
      (c := dfeRuralInfectedBlock params 1 0) (d := dfeRuralInfectedBlock params 1 1)
      (by simpa [Matrix.det_fin_two] using hdet)
    have hev : aeval (μ : ℂ) (dfeRuralInfectedBlock params).charpoly = 0 := by
      have hr' := (ODE.isPlanarCharRoot_iff_charpoly (dfeRuralInfectedBlock params) (μ : ℂ)).mpr
        hroot
      have hmap : (dfeRuralInfectedBlock params).map Complex.ofReal =
          (dfeRuralInfectedBlock params).map (algebraMap ℝ ℂ) := rfl
      rw [hmap, Matrix.charpoly_map, Polynomial.eval_map_algebraMap] at hr'
      exact hr'
    refine ⟨μ, hμ_pos, ?_⟩
    rw [hchar]; simp only [map_mul, map_pow, hev, mul_zero]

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

private lemma exists_pos_root_of_R0u_gt_one {params : Params} (hp : params.IsBiological)
    (hb₁ : 0 < params.b₁) (hR0u : 1 < R0u params) :
    0 < params.k ∧ 0 < params.β ∧ ∃ lam : ℝ, 0 < lam ∧
      (lam + params.k + params.m + params.μc) * (lam + params.γ + params.μc) =
        params.k * params.β * dfePropUrban params := by
  have hpk : 0 < params.β * dfePropUrban params * params.k := by
    by_contra hle; push Not at hle
    have hden : 0 < (params.γ + params.μc) * (params.k + params.m + params.μc) := by
      have := hp.2.2.1; have := hp.2.2.2.1; have := hp.2.2.2.2.2.2.1
      have := hp.2.2.2.2.2.2.2.1; positivity
    have hRle : R0u params ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle hden.le
    linarith
  have hk : 0 < params.k := lt_of_le_of_ne hp.2.2.2.2.2.2.1 fun h ↦ by simp [← h] at hpk
  have hβ : 0 < params.β := lt_of_le_of_ne hp.2.1 fun h ↦ by simp [← h] at hpk
  have _ := dfePropUrban_pos hp hb₁
  have ha : 0 < params.k + params.m + params.μc := by
    have := hp.2.2.1; have := hp.2.2.2.1; positivity
  have hc : 0 < params.γ + params.μc := by
    have := hp.2.2.1; have := hp.2.2.2.2.2.2.2.1; positivity
  have hdet : (dfeUrbanInfectedBlock params).det < 0 := by
    rw [R0u_def, one_lt_div (mul_pos hc ha)] at hR0u
    simp [dfeUrbanInfectedBlock, Matrix.det_fin_two]; nlinarith
  obtain ⟨lam, hlam_pos, hroot⟩ := ODE.exists_pos_of_isPlanarCharRoot_of_det_neg (by
    simpa [dfeUrbanInfectedBlock, Matrix.det_fin_two] using hdet)
  rw [ODE.isPlanarCharRoot_iff] at hroot
  have hr : ((lam ^ 2 - (-(params.k + params.μc + params.m) + -(params.γ + params.μc)) * lam +
      (-(params.k + params.μc + params.m) * -(params.γ + params.μc) -
        params.β * dfePropUrban params * params.k) : ℝ) : ℂ) = 0 := by
    simpa [dfeUrbanInfectedBlock] using hroot
  have hreal : (lam + params.k + params.m + params.μc) * (lam + params.γ + params.μc) =
      params.k * params.β * dfePropUrban params := by
    have hr' := Complex.ofReal_injective hr
    linear_combination hr'
  exact ⟨hk, hβ, lam, hlam_pos, hreal⟩

private lemma exists_pos_root_of_R0r_gt_one {params : Params} (hp : params.IsBiological)
    (hb₁ : 0 < params.b₁) (hR0r : 1 < R0r params) :
    0 < params.k ∧ 0 < params.β ∧ 0 < dfePropRural params ∧ ∃ lam : ℝ, 0 < lam ∧
      (lam + params.k + params.μc) * (lam + params.γ + params.μc) =
        params.k * params.β * dfePropRural params := by
  have hpk : 0 < params.β * dfePropRural params * params.k := by
    by_contra hle; push Not at hle
    have hden : 0 < (params.γ + params.μc) * (params.k + params.μc) := by
      have := hp.2.2.1; have := hp.2.2.2.2.2.2.1; have := hp.2.2.2.2.2.2.2.1; positivity
    have hRle : R0r params ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle hden.le
    linarith
  have hk : 0 < params.k := lt_of_le_of_ne hp.2.2.2.2.2.2.1 fun h ↦ by simp [← h] at hpk
  have hβ : 0 < params.β := lt_of_le_of_ne hp.2.1 fun h ↦ by simp [← h] at hpk
  have hp2 : 0 < dfePropRural params :=
    lt_of_le_of_ne (dfePropRural_nonneg hp hb₁) fun h ↦ by simp [← h] at hpk
  have hb : 0 < params.k + params.μc := by have := hp.2.2.1; positivity
  have hc : 0 < params.γ + params.μc := by
    have := hp.2.2.1; have := hp.2.2.2.2.2.2.2.1; positivity
  have hdet : (dfeRuralInfectedBlock params).det < 0 := by
    rw [R0r_def, one_lt_div (mul_pos hc hb)] at hR0r
    simp [dfeRuralInfectedBlock, Matrix.det_fin_two]; nlinarith
  obtain ⟨lam, hlam_pos, hroot⟩ := ODE.exists_pos_of_isPlanarCharRoot_of_det_neg (by
    simpa [dfeRuralInfectedBlock, Matrix.det_fin_two] using hdet)
  rw [ODE.isPlanarCharRoot_iff] at hroot
  have hr : ((lam ^ 2 - (-(params.k + params.μc) + -(params.γ + params.μc)) * lam +
      (-(params.k + params.μc) * -(params.γ + params.μc) -
        params.β * dfePropRural params * params.k) : ℝ) : ℂ) = 0 := by
    simpa [dfeRuralInfectedBlock] using hroot
  have hreal : (lam + params.k + params.μc) * (lam + params.γ + params.μc) =
      params.k * params.β * dfePropRural params := by
    have hr' := Complex.ofReal_injective hr
    linear_combination hr'
  exact ⟨hk, hβ, hp2, lam, hlam_pos, hreal⟩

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
  · have h1 := (dfe_mem_feasibleRegion hp).1 c
    have h2 := (hw_pos c).le
    change 0 ≤ (1 - θ) * dfe params c + θ * w c
    nlinarith
  · rw [totalPop_add, totalPop_smul, totalPop_smul, hw_pop]
    have hle := (dfe_mem_feasibleRegion hp).2
    change (1 - θ) * totalPop (dfe params) + θ * M ≤ M
    nlinarith
  · rw [totalPop_add, totalPop_smul, totalPop_smul, hw_pop]
    have hd_pos := totalPop_dfe_pos hp hb₁
    nlinarith
  · have h1 := (dfe_mem_feasibleRegion hp).1 c
    change 0 < (1 - θ) * dfe params c + θ * w c
    nlinarith [hw_pos c]
  · have hsub : x₀ - dfe params = θ • (w - dfe params) := by
      dsimp [x₀]; module
    rw [hsub, norm_smul, Real.norm_of_nonneg hθ0.le]
    calc θ * ‖w - dfe params‖ ≤ (δ / (2 * D)) * ‖w - dfe params‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
      _ < (δ / (2 * D)) * D := by gcongr; linarith [norm_nonneg (w - dfe params)]
      _ = δ / 2 := by field_simp [hD.ne']
      _ < δ := half_lt_self hδ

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
    have hineq : ∀ s ∈ Ioo 0 t, 0 ≤ deriv (fun u ↦ V (x u)) s + (-α) * V (x s) :=
      fun s hs ↦ by linarith [hgrow s hs.1 hall]
    have hcomp := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht
      (hcont.mono Icc_subset_Ici_self) continuousOn_const intervalIntegrable_const
      (fun s hs ↦ hderiv s hs.1) hineq
    simp only [hx0, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hcomp
    rwa [mul_neg, neg_neg, mul_comm t α] at hcomp
  have h_tend : Tendsto (fun t : ℝ ↦ V x₀ * Real.exp (α * t)) atTop atTop :=
    Tendsto.const_mul_atTop hV_pos
      (Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hα tendsto_id))
  obtain ⟨t, ht0, ht_gt⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (h_tend.eventually_gt_atTop (C * r))).exists
  have hV_le : V (x t) ≤ C * r := by
    calc V (x t) ≤ |V (x t)| := le_abs_self _
      _ ≤ C * ‖x t - xeq‖ := hC (x t)
      _ ≤ C * r := by gcongr; exact (hall t ht0).le
  linarith [hle t ht0]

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
  have hdfe_pop := totalPop_dfe_pos hp hb₁
  have hR0_cases : 1 < R0u params ∨ 1 < R0r params := by simpa [R0_def] using hR0
  rcases hR0_cases with hR0u | hR0r
  · obtain ⟨hk, hβ, lam, hlam, hlam_eq⟩ := exists_pos_root_of_R0u_gt_one hp hb₁ hR0u
    let a : ℝ := lam + params.k + params.m + params.μc
    have ha : 0 < a := by
      have := hp.2.2.1; have := hp.2.2.2.1; dsimp [a]; linarith
    let η : ℝ := lam * a / (2 * params.k * params.β)
    have hη : 0 < η := by positivity
    have hcont : ContinuousAt (fun y : EuclideanSpace ℝ Compartment ↦ y .Su / totalPop y)
        (dfe params) :=
      (continuous_coord .Su).continuousAt.div continuous_totalPop.continuousAt hdfe_pop.ne'
    obtain ⟨r, hr, hr_ball⟩ := Metric.continuousAt_iff.mp hcont η hη
    refine ⟨r, hr, fun δ hδ ↦ ?_⟩
    obtain ⟨x₀, hx₀_mem, hx₀_pos, hx₀_dist⟩ := exists_convex_pos_point_near hp hb₁ hδ
    obtain ⟨x, hx_sol, -, -⟩ := existsUnique_globalSEIRSol_pos hp hx₀_pos
    refine ⟨x₀, hx₀_mem, hx₀_pos, hx₀_dist, x, hx_sol, ?_⟩
    by_contra hstay; push Not at hstay
    let V : EuclideanSpace ℝ Compartment → ℝ := fun y ↦ params.k * y .Eu + a * y .Iu
    have hV_pos : 0 < V x₀ := by
      have := hx₀_pos .Eu; have := hx₀_pos .Iu; positivity
    have hV_bound : ∃ C > 0, ∀ y, |V y| ≤ C * ‖y - dfe params‖ := by
      refine ⟨params.k + a, by positivity, fun y ↦ ?_⟩
      have h1 : |y .Eu| ≤ ‖y - dfe params‖ := by
        simpa [dfe_Eu] using abs_coord_le_norm (y - dfe params) .Eu
      have h2 : |y .Iu| ≤ ‖y - dfe params‖ := by
        simpa [dfe_Iu] using abs_coord_le_norm (y - dfe params) .Iu
      calc |params.k * y .Eu + a * y .Iu| ≤ |params.k * y .Eu| + |a * y .Iu| := abs_add_le _ _
        _ = params.k * |y .Eu| + a * |y .Iu| := by
            rw [abs_mul, abs_of_pos hk, abs_mul, abs_of_pos ha]
        _ ≤ params.k * ‖y - dfe params‖ + a * ‖y - dfe params‖ := by gcongr
        _ = (params.k + a) * ‖y - dfe params‖ := by ring
    have hV_cont : ContinuousOn (fun t ↦ V (x t)) (Ici 0) :=
      (continuousOn_const.mul ((continuous_coord .Eu).comp_continuousOn
        hx_sol.continuousOn)).add
        (continuousOn_const.mul ((continuous_coord .Iu).comp_continuousOn
          hx_sol.continuousOn))
    have hV_deriv : ∀ t > (0 : ℝ), HasDerivAt (fun s ↦ V (x s))
        (params.k * seirField params (x t) .Eu + a * seirField params (x t) .Iu) t :=
      fun t ht ↦ ((hasDerivAt_coord_of_globalSEIRSol hx_sol .Eu ht).const_mul params.k).add
        ((hasDerivAt_coord_of_globalSEIRSol hx_sol .Iu ht).const_mul a)
    refine not_stay_in_ball_of_exp_growth (half_pos hlam) hV_pos hV_bound hx_sol.apply_zero
      hV_cont (fun t ht ↦ (hV_deriv t ht).deriv.symm ▸ hV_deriv t ht) (fun t ht hall ↦ ?_) hstay
    rw [(hV_deriv t ht).deriv]
    have hx_nn := globalSEIRSol_mem_nonnegOrthant hp hx₀_mem.1.1 hx_sol t ht.le
    have hSuN : dfePropUrban params - η ≤ x t .Su / totalPop (x t) := by
      have hd := hr_ball (mem_ball_iff_norm.mpr (hall t ht.le))
      rw [Real.dist_eq, abs_sub_lt_iff] at hd
      rw [dfePropUrban_def]; linarith
    have hid : params.k * seirField params (x t) .Eu + a * seirField params (x t) .Iu =
        lam * (params.k * x t .Eu) +
          (params.k * params.β * (x t .Su / totalPop (x t)) -
            a * (params.γ + params.μc)) * x t .Iu := by
      simp only [seirField_Eu, seirField_Iu, a]; ring
    have hcoeff : lam * a / 2 ≤
        params.k * params.β * (x t .Su / totalPop (x t)) - a * (params.γ + params.μc) := by
      have h1 : params.k * params.β * (dfePropUrban params - η) ≤
          params.k * params.β * (x t .Su / totalPop (x t)) :=
        mul_le_mul_of_nonneg_left hSuN (by positivity)
      have h2 : params.k * params.β * η = lam * a / 2 := by
        dsimp [η]; field_simp [hk.ne', hβ.ne']
      have h3 : params.k * params.β * dfePropUrban params - a * (params.γ + params.μc) =
          lam * a := by
        dsimp [a] at hlam_eq ⊢; linarith
      linarith
    have hIu_nn := hx_nn .Iu; have hEu_nn := hx_nn .Eu
    rw [hid]
    have h_eu_ineq : (lam / 2) * (params.k * x t .Eu) ≤ lam * (params.k * x t .Eu) := by
      have : 0 ≤ (lam / 2) * (params.k * x t .Eu) := by positivity
      linarith
    have h_iu_ineq : (lam / 2) * (a * x t .Iu) ≤
        (params.k * params.β * (x t .Su / totalPop (x t)) - a * (params.γ + params.μc)) *
          x t .Iu :=
      (by ring : (lam / 2) * (a * x t .Iu) = (lam * a / 2) * x t .Iu).symm ▸
        mul_le_mul_of_nonneg_right hcoeff hIu_nn
    linarith
  · obtain ⟨hk, hβ, _, lam, hlam, hlam_eq⟩ := exists_pos_root_of_R0r_gt_one hp hb₁ hR0r
    let a : ℝ := lam + params.k + params.μc
    have ha : 0 < a := by have := hp.2.2.1; dsimp [a]; linarith
    let η : ℝ := lam * a / (2 * params.k * params.β)
    have hη : 0 < η := by positivity
    have hcont : ContinuousAt (fun y : EuclideanSpace ℝ Compartment ↦ y .Sr / totalPop y)
        (dfe params) :=
      (continuous_coord .Sr).continuousAt.div continuous_totalPop.continuousAt hdfe_pop.ne'
    obtain ⟨r, hr, hr_ball⟩ := Metric.continuousAt_iff.mp hcont η hη
    refine ⟨r, hr, fun δ hδ ↦ ?_⟩
    obtain ⟨x₀, hx₀_mem, hx₀_pos, hx₀_dist⟩ := exists_convex_pos_point_near hp hb₁ hδ
    obtain ⟨x, hx_sol, -, -⟩ := existsUnique_globalSEIRSol_pos hp hx₀_pos
    refine ⟨x₀, hx₀_mem, hx₀_pos, hx₀_dist, x, hx_sol, ?_⟩
    by_contra hstay; push Not at hstay
    let V : EuclideanSpace ℝ Compartment → ℝ := fun y ↦ params.k * y .Er + a * y .Ir
    have hV_pos : 0 < V x₀ := by
      have := hx₀_pos .Er; have := hx₀_pos .Ir; positivity
    have hV_bound : ∃ C > 0, ∀ y, |V y| ≤ C * ‖y - dfe params‖ := by
      refine ⟨params.k + a, by positivity, fun y ↦ ?_⟩
      have h1 : |y .Er| ≤ ‖y - dfe params‖ := by
        simpa [dfe_Er] using abs_coord_le_norm (y - dfe params) .Er
      have h2 : |y .Ir| ≤ ‖y - dfe params‖ := by
        simpa [dfe_Ir] using abs_coord_le_norm (y - dfe params) .Ir
      calc |params.k * y .Er + a * y .Ir| ≤ |params.k * y .Er| + |a * y .Ir| := abs_add_le _ _
        _ = params.k * |y .Er| + a * |y .Ir| := by
            rw [abs_mul, abs_of_pos hk, abs_mul, abs_of_pos ha]
        _ ≤ params.k * ‖y - dfe params‖ + a * ‖y - dfe params‖ := by gcongr
        _ = (params.k + a) * ‖y - dfe params‖ := by ring
    have hV_cont : ContinuousOn (fun t ↦ V (x t)) (Ici 0) :=
      (continuousOn_const.mul ((continuous_coord .Er).comp_continuousOn
        hx_sol.continuousOn)).add
        (continuousOn_const.mul ((continuous_coord .Ir).comp_continuousOn
          hx_sol.continuousOn))
    have hV_deriv : ∀ t > (0 : ℝ), HasDerivAt (fun s ↦ V (x s))
        (params.k * seirField params (x t) .Er + a * seirField params (x t) .Ir) t :=
      fun t ht ↦ ((hasDerivAt_coord_of_globalSEIRSol hx_sol .Er ht).const_mul params.k).add
        ((hasDerivAt_coord_of_globalSEIRSol hx_sol .Ir ht).const_mul a)
    refine not_stay_in_ball_of_exp_growth (half_pos hlam) hV_pos hV_bound hx_sol.apply_zero
      hV_cont (fun t ht ↦ (hV_deriv t ht).deriv.symm ▸ hV_deriv t ht) (fun t ht hall ↦ ?_) hstay
    rw [(hV_deriv t ht).deriv]
    have hx_nn := globalSEIRSol_mem_nonnegOrthant hp hx₀_mem.1.1 hx_sol t ht.le
    have hSrN : dfePropRural params - η ≤ x t .Sr / totalPop (x t) := by
      have hd := hr_ball (mem_ball_iff_norm.mpr (hall t ht.le))
      rw [Real.dist_eq, abs_sub_lt_iff] at hd
      rw [dfePropRural_def]; linarith
    have hid : params.k * seirField params (x t) .Er + a * seirField params (x t) .Ir =
        params.k * (1 - params.p) * params.m * x t .Eu + lam * (params.k * x t .Er) +
          (params.k * params.β * (x t .Sr / totalPop (x t)) -
            a * (params.γ + params.μc)) * x t .Ir := by
      simp only [seirField_Er, seirField_Ir, a]; ring
    have hcoeff : lam * a / 2 ≤
        params.k * params.β * (x t .Sr / totalPop (x t)) - a * (params.γ + params.μc) := by
      have h1 : params.k * params.β * (dfePropRural params - η) ≤
          params.k * params.β * (x t .Sr / totalPop (x t)) :=
        mul_le_mul_of_nonneg_left hSrN (by positivity)
      have h2 : params.k * params.β * η = lam * a / 2 := by
        dsimp [η]; field_simp [hk.ne', hβ.ne']
      have h3 : params.k * params.β * dfePropRural params - a * (params.γ + params.μc) =
          lam * a := by
        dsimp [a] at hlam_eq ⊢; linarith
      linarith
    have hIr_nn := hx_nn .Ir; have hEr_nn := hx_nn .Er; have hEu_nn := hx_nn .Eu
    have h1p := hp.one_sub_p_nonneg; have hm := hp.2.2.2.1
    have h_imm_nn : 0 ≤ params.k * (1 - params.p) * params.m * x t .Eu := by positivity
    have h_er_ineq : (lam / 2) * (params.k * x t .Er) ≤ lam * (params.k * x t .Er) := by
      have : 0 ≤ (lam / 2) * (params.k * x t .Er) := by positivity
      linarith
    have h_ir_ineq : (lam / 2) * (a * x t .Ir) ≤
        (params.k * params.β * (x t .Sr / totalPop (x t)) - a * (params.γ + params.μc)) *
          x t .Ir :=
      (by ring : (lam / 2) * (a * x t .Ir) = (lam * a / 2) * x t .Ir).symm ▸
        mul_le_mul_of_nonneg_right hcoeff hIr_nn
    rw [hid]; linarith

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
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-c * (t - T))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ Real.exp (c * T) * Real.exp (-c * t)) atTop (𝓝 0) := by
        simpa only [mul_zero, Function.comp_def, id_eq] using
          (Real.tendsto_exp_atBot.comp
            (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_id)).const_mul _
      exact h1.congr fun t ↦ by rw [← Real.exp_add]; congr 1; ring
    simpa only [mul_zero] using hexp.const_mul _
  filter_upwards [eventually_ge_atTop T, h_tend.eventually (Iic_mem_nhds hε)] with t ht hr
  have hsub : Icc T t ⊆ Ici T₀ := fun _ hs ↦ hTT₀.trans hs.1
  have hineq' : ∀ s ∈ Ioo T t, y' s ≤ (-c) * (y s - (L + M)) := fun s hs ↦ by
    linarith [hineq s (hTT₀.trans_lt hs.1), hTg s hs.1.le]
  have hcomp := TauCeti.le_mul_exp_integral_of_deriv_le_mul ht
    ((hy_cont.mono hsub).sub continuousOn_const) continuousOn_const intervalIntegrable_const
    (fun s hs ↦ (hy_deriv s (hTT₀.trans_lt hs.1)).sub_const (L + M)) hineq'
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hcomp
  rw [mul_comm (t - T) (-c)] at hcomp
  change y t - (L + M) ≤ (y T - (L + M)) * Real.exp (-c * (t - T)) at hcomp
  linarith

private lemma tendsto_of_deriv_eq_neg_mul_add {T₀ c L : ℝ} (hc : 0 < c) {y g : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Ici T₀))
    (hy_deriv : ∀ t > T₀, HasDerivAt y (-c * (y t - L) + g t) t)
    (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto y atTop (𝓝 L) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  have hg_pos : ∀ᶠ t in atTop, g t ≤ c * (ε / 4) := hg.eventually (Iic_mem_nhds (by positivity))
  have h0_mem : ∀ᶠ z : ℝ in 𝓝 0, z ≤ c * (ε / 4) := Iic_mem_nhds (by positivity)
  have hg_neg : ∀ᶠ t in atTop, -g t ≤ c * (ε / 4) := by
    have hg_neg0 : Tendsto (fun t ↦ -g t) atTop (𝓝 0) := by simpa only [neg_zero] using hg.neg
    exact hg_neg0.eventually h0_mem
  obtain ⟨T₁, hT₁⟩ := (eventually_ge_atTop T₀ |>.and hg_pos).exists_forall_of_atTop
  obtain ⟨T₂, hT₂⟩ := (eventually_ge_atTop T₀ |>.and hg_neg).exists_forall_of_atTop
  have hup := eventually_le_of_deriv_le_neg_mul_add L (ε / 4) hc hy_cont hy_deriv
    (fun t _ ↦ le_rfl) ⟨max T₀ T₁, le_max_left _ _, fun t ht ↦ (hT₁ t (le_trans (le_max_right _ _)
      ht)).2⟩ (ε / 4) (by positivity)
  have hlo := eventually_le_of_deriv_le_neg_mul_add (-L) (ε / 4) hc hy_cont.neg
    (fun t ht ↦ (hy_deriv t ht).neg) (fun t _ ↦ by dsimp; linarith)
    ⟨max T₀ T₂, le_max_left _ _, fun t ht ↦ (hT₂ t (le_trans (le_max_right _ _) ht)).2⟩
    (ε / 4) (by positivity)
  obtain ⟨N, hN⟩ := (hup.and hlo).exists_forall_of_atTop
  refine ⟨N, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  have ⟨h1, h2⟩ := hN t ht
  dsimp at h2
  constructor <;> linarith

private lemma tendsto_zero_of_deriv_le_neg_mul_add {T₀ c : ℝ} (hc : 0 < c) {y y' g : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Ici T₀)) (hy_nn : ∀ t ≥ T₀, 0 ≤ y t)
    (hy_deriv : ∀ t > T₀, HasDerivAt y (y' t) t)
    (hineq : ∀ t > T₀, y' t ≤ -c * y t + g t) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto y atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  have hg_ev : ∀ᶠ t in atTop, g t ≤ c * (ε / 4) := hg.eventually (Iic_mem_nhds (by positivity))
  obtain ⟨T₁, hT₁⟩ := (eventually_ge_atTop T₀ |>.and hg_ev).exists_forall_of_atTop
  have hup := eventually_le_of_deriv_le_neg_mul_add 0 (ε / 4) hc hy_cont hy_deriv
    (fun t ht ↦ by simpa only [sub_zero] using hineq t ht)
    ⟨max T₀ T₁, le_max_left _ _, fun t ht ↦ (hT₁ t (le_trans (le_max_right _ _) ht)).2⟩
    (ε / 4) (by positivity)
  obtain ⟨N, hN⟩ := ((eventually_ge_atTop T₀).and hup).exists_forall_of_atTop
  refine ⟨N, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hy_nn t (hN t ht).1)]
  linarith [(hN t ht).2]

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
  have hδ₁ : 0 < δ₁ := by positivity
  have hδ₂ : 0 < δ₂ := div_pos (by linarith) hα_pos
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  obtain ⟨T, hT⟩ := ((eventually_ge_atTop (0 : ℝ)).and hev).exists_forall_of_atTop
  have hT0 : 0 ≤ T := (hT T le_rfl).1
  let W : ℝ → ℝ := fun t ↦ params.k * x t cE + α * x t cI
  have hW_cont : ContinuousOn W (Ici T) := by
    have hcE : ContinuousOn (fun t ↦ params.k * x t cE) (Ici T) :=
      continuousOn_const.mul ((EuclideanSpace.proj cE).continuous.comp_continuousOn (f := x)
        (hx.continuousOn.mono (Ici_subset_Ici.mpr hT0)))
    have hcI : ContinuousOn (fun t ↦ α * x t cI) (Ici T) :=
      continuousOn_const.mul ((EuclideanSpace.proj cI).continuous.comp_continuousOn (f := x)
        (hx.continuousOn.mono (Ici_subset_Ici.mpr hT0)))
    exact hcE.add hcI
  have hW_nn : ∀ t ≥ T, 0 ≤ W t := fun t ht ↦
    add_nonneg (mul_nonneg hk.le (hx_nn t (hT t ht).1 cE))
      (mul_nonneg hα_pos.le (hx_nn t (hT t ht).1 cI))
  have hW_deriv : ∀ t > T, HasDerivAt W
      (params.k * (bM * x t .Eu + params.β * (x t cS / totalPop (x t)) * x t cI -
        dE * x t cE) + α * (params.k * x t cE - (params.γ + params.μc) * x t cI)) t :=
    fun t ht ↦ ((hderivE t (hT0.trans_lt ht)).const_mul params.k).add
      ((hderivI t (hT0.trans_lt ht)).const_mul α)
  have hg : Tendsto (fun t ↦ params.k * (bM * x t .Eu)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hb_tend.const_mul params.k
  have hW_tend : Tendsto W atTop (𝓝 0) :=
    tendsto_zero_of_deriv_le_neg_mul_add hδ hW_cont hW_nn hW_deriv (fun t ht ↦ by
      have ⟨ht0, hprop⟩ := hT t ht.le
      have hnn := hx_nn t ht0
      have hid : params.k * (bM * x t .Eu + params.β * (x t cS / totalPop (x t)) * x t cI -
            dE * x t cE) + α * (params.k * x t cE - (params.γ + params.μc) * x t cI) =
          (α - dE) * (params.k * x t cE) +
            (params.k * params.β * (x t cS / totalPop (x t)) -
              α * (params.γ + params.μc)) * x t cI +
            params.k * (bM * x t .Eu) := by ring
      have hc1 : α - dE ≤ -δ := by
        have hsub : α - dE = -δ₁ := by dsimp [α, δ₁]; ring
        have hmin : δ ≤ δ₁ := min_le_left δ₁ δ₂
        linarith
      have hc2 : params.k * params.β * (x t cS / totalPop (x t)) - α * (params.γ + params.μc) ≤
          -δ * α := by
        have h1 : params.k * params.β * (x t cS / totalPop (x t)) ≤ params.k * params.β * pM :=
          mul_le_mul_of_nonneg_left hprop (by positivity)
        have hmin : δ ≤ δ₂ := min_le_right δ₁ δ₂
        have h2 : δ * α ≤ α * (params.γ + params.μc) - params.k * params.β * pM := by
          exact (le_div_iff₀ hα_pos).mp hmin
        linarith
      rw [hid]
      have hE_le := mul_le_mul_of_nonneg_right hc1 (mul_nonneg hk.le (hnn cE))
      have hI_le := mul_le_mul_of_nonneg_right hc2 (hnn cI)
      have hW_eq : -δ * W t = -δ * (params.k * x t cE) + (-δ * α) * x t cI := by
        dsimp [W]; ring
      linarith) hg
  refine ⟨?_, ?_⟩
  · have h0 : Tendsto (fun t ↦ W t / params.k) atTop (𝓝 0) := by
      simpa only [zero_div] using hW_tend.div_const params.k
    refine squeeze_zero' (eventually_ge_atTop 0 |>.mono fun t ht ↦ hx_nn t ht cE)
      (eventually_ge_atTop T |>.mono fun t ht ↦ ?_) h0
    rw [le_div_iff₀ hk]
    have hI_nn : 0 ≤ α * x t cI := mul_nonneg hα_pos.le (hx_nn t (hT t ht).1 cI)
    dsimp [W]; nlinarith
  · have h0 : Tendsto (fun t ↦ W t / α) atTop (𝓝 0) := by
      simpa only [zero_div] using hW_tend.div_const α
    refine squeeze_zero' (eventually_ge_atTop 0 |>.mono fun t ht ↦ hx_nn t ht cI)
      (eventually_ge_atTop T |>.mono fun t ht ↦ ?_) h0
    rw [le_div_iff₀ hα_pos]
    have hE_nn : 0 ≤ params.k * x t cE := mul_nonneg hk.le (hx_nn t (hT t ht).1 cE)
    dsimp [W]; nlinarith

private lemma tendsto_rest_of_infected_tendsto_zero {params : Params} (hp : params.IsBiological)
    {x₀ : EuclideanSpace ℝ Compartment} (hx₀ : x₀ ∈ ODE.nonnegOrthant Compartment)
    {x : ℝ → EuclideanSpace ℝ Compartment} (hx : IsGlobalSEIRSol params x₀ x)
    (hEu : Tendsto (fun t ↦ x t .Eu) atTop (𝓝 0))
    (hIu : Tendsto (fun t ↦ x t .Iu) atTop (𝓝 0))
    (hEr : Tendsto (fun t ↦ x t .Er) atTop (𝓝 0))
    (hIr : Tendsto (fun t ↦ x t .Ir) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 (dfe params)) := by
  have hx_nn := globalSEIRSol_mem_nonnegOrthant hp hx₀ hx
  have hμ := hp.2.2.1; have hm := hp.2.2.2.1; have hd := hp.2.2.2.2.2.2.2.2
  have hmm : 0 < params.μc + params.m := add_pos_of_pos_of_nonneg hμ hm
  have hcoord_cont (c : Compartment) : ContinuousOn (fun t ↦ x t c) (Ici 0) :=
    (EuclideanSpace.proj c).continuous.comp_continuousOn (f := x) hx.continuousOn
  have h_foi_tendsto (a b : Compartment) (hb0 : Tendsto (fun t ↦ x t b) atTop (𝓝 0)) :
      Tendsto (fun t ↦ -(params.β * x t a * x t b / totalPop (x t))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t ↦ params.β * x t b) atTop (𝓝 0) := by
      simpa only [mul_zero] using hb0.const_mul params.β
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hN : 0 < totalPop (x t) := hx.mem_posPopRegion ht
    have hnn := hx_nn t ht
    rw [Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg hp.2.1 (hnn a)) (hnn b)) hN.le)]
    have hle1 : x t a / totalPop (x t) ≤ 1 :=
      (div_le_one hN).mpr (coord_le_totalPop_of_nonneg hnn a)
    calc params.β * x t a * x t b / totalPop (x t)
        = (params.β * x t b) * (x t a / totalPop (x t)) := by ring
      _ ≤ (params.β * x t b) * 1 := mul_le_mul_of_nonneg_left hle1 (mul_nonneg hp.2.1 (hnn b))
      _ = params.β * x t b := mul_one _
  have hRu : Tendsto (fun t ↦ x t .Ru) atTop (𝓝 0) :=
    tendsto_of_deriv_eq_neg_mul_add (g := fun t ↦ params.γ * x t .Iu) hμ (hcoord_cont .Ru)
      (fun t ht ↦ by
        have h := hasDerivAt_coord_of_globalSEIRSol hx .Ru ht
        simp only [seirField_Ru] at h
        exact h.congr_deriv (by ring)) (by simpa only [mul_zero] using hIu.const_mul params.γ)
  have hRr : Tendsto (fun t ↦ x t .Rr) atTop (𝓝 0) :=
    tendsto_of_deriv_eq_neg_mul_add (g := fun t ↦ params.γ * x t .Ir) hμ (hcoord_cont .Rr)
      (fun t ht ↦ by
        have h := hasDerivAt_coord_of_globalSEIRSol hx .Rr ht
        simp only [seirField_Rr] at h
        exact h.congr_deriv (by ring)) (by simpa only [mul_zero] using hIr.const_mul params.γ)
  have hSu : Tendsto (fun t ↦ x t .Su) atTop (𝓝 (dfe params .Su)) :=
    tendsto_of_deriv_eq_neg_mul_add hmm (hcoord_cont .Su) (fun t ht ↦ by
      have h := hasDerivAt_coord_of_globalSEIRSol hx .Su ht
      simp only [seirField_Su] at h
      exact h.congr_deriv (by rw [dfe_Su]; field_simp [hmm.ne']; ring)) (h_foi_tendsto .Su .Iu hIu)
  have hQr : Tendsto (fun t ↦ x t .Qr) atTop (𝓝 (dfe params .Qr)) := by
    have hg : Tendsto (fun t ↦ params.p * params.m * ((x t .Su - dfe params .Su) + x t .Eu))
        atTop (𝓝 0) := by
      have := ((hSu.sub_const (dfe params .Su)).add hEu).const_mul (params.p * params.m)
      simpa only [sub_self, zero_add, mul_zero] using this
    exact tendsto_of_deriv_eq_neg_mul_add hd (hcoord_cont .Qr) (fun t ht ↦ by
      have h := hasDerivAt_coord_of_globalSEIRSol hx .Qr ht
      simp only [seirField_Qr] at h
      exact h.congr_deriv (by rw [dfe_Qr, dfe_Su]; field_simp [hd.ne', hmm.ne']; ring)) hg
  have hSr : Tendsto (fun t ↦ x t .Sr) atTop (𝓝 (dfe params .Sr)) := by
    have hg : Tendsto (fun t ↦ (1 - params.p) * params.m * (x t .Su - dfe params .Su) -
        params.β * x t .Sr * x t .Ir / totalPop (x t)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t ↦ (1 - params.p) * params.m * (x t .Su - dfe params .Su))
          atTop (𝓝 0) := by
        simpa only [sub_self, mul_zero] using
          (hSu.sub_const (dfe params .Su)).const_mul ((1 - params.p) * params.m)
      have h2 := h_foi_tendsto .Sr .Ir hIr
      simpa only [add_zero, sub_eq_add_neg] using h1.add h2
    exact tendsto_of_deriv_eq_neg_mul_add hμ (hcoord_cont .Sr) (fun t ht ↦ by
      have h := hasDerivAt_coord_of_globalSEIRSol hx .Sr ht
      simp only [seirField_Sr] at h
      exact h.congr_deriv (by rw [dfe_Sr, dfe_Su]; field_simp [hμ.ne', hmm.ne']; ring)) hg
  have hcoord_tend : ∀ c : Compartment, Tendsto (fun t ↦ |x t c - dfe params c|) atTop (𝓝 0) := by
    intro c
    have hc : Tendsto (fun t ↦ x t c) atTop (𝓝 (dfe params c)) := by
      cases c <;> simp only [dfe_Eu, dfe_Iu, dfe_Ru, dfe_Er, dfe_Ir, dfe_Rr]
      exacts [hSu, hEu, hIu, hRu, hQr, hSr, hEr, hIr, hRr]
    simpa only [sub_self, abs_zero] using (hc.sub_const (dfe params c)).abs
  have hsum_tend : Tendsto (fun t ↦ ∑ c : Compartment, |x t c - dfe params c|) atTop (𝓝 0) := by
    suffices ∀ s : Finset Compartment,
        Tendsto (fun t ↦ ∑ c ∈ s, |x t c - dfe params c|) atTop (𝓝 0) from this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
    | @insert a s' ha ih =>
      simp only [Finset.sum_insert ha]
      simpa only [add_zero] using (hcoord_tend a).add ih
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
  have hp_bio := hp.isBiological
  have h1p := hp_bio.one_sub_p_nonneg
  have hμ := hp.2.2.1; have hm := hp.2.2.2.1; have hk := hp.2.2.2.2.2.2.1
  have h_u := infected_pair_tendsto_zero hp hx₀ hx .Su .Eu .Iu
    (dE := params.k + params.m + params.μc) (bM := 0) (pM := p₁)
    (by positivity) hp₁ le_rfl hR0u
    (fun t ht ↦ (hasDerivAt_coord_of_globalSEIRSol hx .Eu ht).congr_deriv (by
      simp only [seirField_Eu]; ring))
    (fun t ht ↦ (hasDerivAt_coord_of_globalSEIRSol hx .Iu ht).congr_deriv (by
      simp only [seirField_Iu]; ring))
    (by simpa only [zero_mul] using (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) atTop _))
    hev_u
  have hg_r : Tendsto (fun t ↦ ((1 - params.p) * params.m) * x t .Eu) atTop (𝓝 0) := by
    simpa only [mul_zero] using h_u.1.const_mul ((1 - params.p) * params.m)
  have h_r := infected_pair_tendsto_zero hp hx₀ hx .Sr .Er .Ir
    (dE := params.k + params.μc) (bM := (1 - params.p) * params.m) (pM := p₂)
    (by positivity) hp₂ (mul_nonneg h1p hm) hR0r
    (fun t ht ↦ (hasDerivAt_coord_of_globalSEIRSol hx .Er ht).congr_deriv (by
      simp only [seirField_Er]; ring))
    (fun t ht ↦ (hasDerivAt_coord_of_globalSEIRSol hx .Ir ht).congr_deriv (by
      simp only [seirField_Ir]; ring))
    hg_r hev_r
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
    (hasDerivAt_coord_of_globalSEIRSol hx .Su ht).add
      (hasDerivAt_coord_of_globalSEIRSol hx .Eu ht)
  have h := eventually_le_of_deriv_le_neg_mul_add (g := fun _ ↦ (0 : ℝ)) (dfe params .Su) 0 hmm
    hcont hderiv (fun t ht ↦ by
      have hnn := hx_nn t ht.le
      simp only [seirField_Su, seirField_Eu]
      have heq : params.b₁ - params.μc * x t .Su - params.m * x t .Su -
          params.μc * x t .Eu - params.m * x t .Eu =
          -(params.μc + params.m) * (x t .Su + x t .Eu - dfe params .Su) := by
        rw [dfe_Su]; field_simp [hmm.ne']; ring
      have h_eu_nn := mul_nonneg hp.2.2.2.2.2.2.1.le (hnn .Eu)
      linarith) ⟨0, le_rfl, fun _ _ ↦ by simp⟩ ε hε
  simpa only [add_zero] using h

/-- **Global asymptotic stability of `E₀` (`R0 < 1` with `μc ≤ d₁`)**: whenever `params.IsPos`,
`params.μc ≤ params.d₁`, and `R0 params < 1`, every global SEIR trajectory starting in
`ODE.nonnegOrthant Compartment ∩ posPopRegion` converges to `dfe params`. -/
theorem dfe_globalAttractor_of_R0_lt_one {params : Params} (hp : params.IsPos)
    (hμd : params.μc ≤ params.d₁) (hR0 : R0 params < 1)
    {x₀ : EuclideanSpace ℝ Compartment} (hx₀ : x₀ ∈ ODE.nonnegOrthant Compartment)
    {x : ℝ → EuclideanSpace ℝ Compartment} (hx : IsGlobalSEIRSol params x₀ x) :
    Tendsto x atTop (𝓝 (dfe params)) := by
  have hx_nn := globalSEIRSol_mem_nonnegOrthant hp.isBiological hx₀ hx
  have hp_pos := hp
  rcases hp with ⟨hb₁, hβ, hμ, hm, hp0, hp1, hk, hγ, hd⟩
  have h1p := hp_pos.isBiological.one_sub_p_nonneg
  have hmm : 0 < params.μc + params.m := add_pos_of_pos_of_nonneg hμ hm
  have hR0u : R0u params < 1 := lt_of_le_of_lt (le_max_left _ _) hR0
  have hR0r : R0r params < 1 := lt_of_le_of_lt (le_max_right _ _) hR0
  have hNstar := totalPop_dfe_pos hp_pos.isBiological hb₁
  have hc_u : 0 < (params.γ + params.μc) * (params.k + params.m + params.μc) := by positivity
  have hc_r : 0 < (params.γ + params.μc) * (params.k + params.μc) := by positivity
  rw [R0u_def, div_lt_one hc_u] at hR0u
  rw [R0r_def, div_lt_one hc_r] at hR0r
  let gap_u : ℝ := (params.γ + params.μc) * (params.k + params.m + params.μc) -
      params.β * dfePropUrban params * params.k
  let gap_r : ℝ := (params.γ + params.μc) * (params.k + params.μc) -
      params.β * dfePropRural params * params.k
  let η : ℝ := min (gap_u / (2 * params.β * params.k)) (gap_r / (2 * params.β * params.k))
  have hη : 0 < η := lt_min (div_pos (by linarith) (by positivity))
    (div_pos (by linarith) (by positivity))
  have hcont_u : ContinuousAt (fun z : ℝ × ℝ ↦ z.1 / z.2)
      (dfe params .Su, totalPop (dfe params)) :=
    continuousAt_fst.div continuousAt_snd hNstar.ne'
  have hcont_r : ContinuousAt (fun z : ℝ × ℝ ↦ z.1 / z.2)
      (dfe params .Sr, totalPop (dfe params)) :=
    continuousAt_fst.div continuousAt_snd hNstar.ne'
  obtain ⟨δu, hδu, hδu_lt⟩ := Metric.continuousAt_iff.mp hcont_u η hη
  obtain ⟨δr, hδr, hδr_lt⟩ := Metric.continuousAt_iff.mp hcont_r η hη
  let δ := min δu (min δr (totalPop (dfe params) / 2))
  have hδ : 0 < δ := lt_min hδu (lt_min hδr (half_pos hNstar))
  -- 1. Eventually Su + Eu ≤ Su^* + δ/2
  have hSuEu_ev := eventually_su_add_eu_le hp_pos hx₀ hx (half_pos hδ)
  -- 2. Eventually Qr ≤ Qr^* + ε_Qr
  let ε_Qr : ℝ := δ * params.μc / (4 * (params.d₁ - params.μc + 1))
  have hε_Qr : 0 < ε_Qr := by
    have : 0 ≤ params.d₁ - params.μc := sub_nonneg.mpr hμd
    positivity
  let ε₁ : ℝ := min (δ / 2) (params.d₁ * (ε_Qr / 2) / (params.p * params.m + 1))
  have hε₁ : 0 < ε₁ := lt_min (half_pos hδ) (by positivity)
  have hSuEu_ev1 := eventually_su_add_eu_le hp_pos hx₀ hx hε₁
  obtain ⟨T₁, hT₁⟩ := ((eventually_ge_atTop (0 : ℝ)).and hSuEu_ev1).exists_forall_of_atTop
  have hT₁0 : 0 ≤ T₁ := (hT₁ T₁ le_rfl).1
  have hQr_cont : ContinuousOn (fun t ↦ x t .Qr) (Ici T₁) :=
    (continuous_coord .Qr).comp_continuousOn
      (hx.continuousOn.mono (Ici_subset_Ici.mpr hT₁0))
  have hQr_deriv : ∀ t > T₁, HasDerivAt (fun t ↦ x t .Qr) (seirField params (x t) .Qr) t :=
    fun t ht ↦ hasDerivAt_coord_of_globalSEIRSol hx .Qr (hT₁0.trans_lt ht)
  have hε₁_bound : params.p * params.m * ε₁ ≤ params.d₁ * (ε_Qr / 2) := by
    have h2 : ε₁ ≤ params.d₁ * (ε_Qr / 2) / (params.p * params.m + 1) := min_le_right _ _
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hp0 hm)
    have h4 : params.p * params.m * (params.d₁ * (ε_Qr / 2) / (params.p * params.m + 1)) ≤
        params.d₁ * (ε_Qr / 2) := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hd.le (half_pos hε_Qr).le]
    exact h3.trans h4
  have hQr_le := eventually_le_of_deriv_le_neg_mul_add (dfe params .Qr) (ε_Qr / 2) hd hQr_cont
    hQr_deriv (fun t ht ↦ by
      have h1 := (hT₁ t ht.le).2
      simp only [seirField_Qr]
      have heq : params.p * params.m * dfe params .Su - params.d₁ * x t .Qr =
          -params.d₁ * (x t .Qr - dfe params .Qr) := by
        rw [dfe_Qr, dfe_Su]; field_simp [hd.ne', hmm.ne']; ring
      have hmul : params.p * params.m * (x t .Su + x t .Eu) ≤
          params.p * params.m * (dfe params .Su + ε₁) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg hp0 hm)
      linarith) ⟨T₁, le_rfl, fun _ _ ↦ hε₁_bound⟩ (ε_Qr / 2) (half_pos hε_Qr)
  have hQr_ev : ∀ᶠ t in atTop, x t .Qr ≤ dfe params .Qr + ε_Qr := by
    filter_upwards [hQr_le] with t ht; linarith
  -- 3. Eventually N ≥ N^* - δ/2
  obtain ⟨T₂, hT₂⟩ := ((eventually_ge_atTop (0 : ℝ)).and hQr_ev).exists_forall_of_atTop
  have hT₂0 : 0 ≤ T₂ := (hT₂ T₂ le_rfl).1
  have hN_cont : ContinuousOn (fun t ↦ -totalPop (x t)) (Ici T₂) :=
    (continuous_totalPop.comp_continuousOn (hx.continuousOn.mono (Ici_subset_Ici.mpr hT₂0))).neg
  have hN_deriv : ∀ t > T₂, HasDerivAt (fun t ↦ -totalPop (x t))
      (-(params.b₁ - params.μc * (totalPop (x t) - x t .Qr) - params.d₁ * x t .Qr)) t := by
    intro t ht
    have ht0 : 0 < t := hT₂0.trans_lt ht
    have hsum : HasDerivAt (fun s ↦ ∑ c : Compartment, x s c)
        (∑ c : Compartment, seirField params (x t) c) t :=
      HasDerivAt.fun_sum fun c _ ↦ hasDerivAt_coord_of_globalSEIRSol hx c ht0
    rw [sum_seirField] at hsum
    exact hsum.neg
  have hdfe_bal : params.b₁ - params.μc * (totalPop (dfe params) - dfe params .Qr) -
      params.d₁ * dfe params .Qr = 0 := by
    have hs := congrArg totalPop (seirField_dfe hp_pos.isBiological)
    simpa [totalPop_def, sum_seirField] using hs
  have hεQr_bound : (params.d₁ - params.μc) * ε_Qr ≤ params.μc * (δ / 4) := by
    have hdm : 0 ≤ params.d₁ - params.μc := sub_nonneg.mpr hμd
    have hden_pos : 0 < 4 * (params.d₁ - params.μc + 1) := by linarith
    dsimp [ε_Qr]
    rw [mul_div_assoc', div_le_iff₀ hden_pos]
    nlinarith
  have hN_neg_ev : ∀ᶠ t in atTop, -totalPop (x t) ≤ -totalPop (dfe params) + δ / 2 := by
    have h := eventually_le_of_deriv_le_neg_mul_add (-totalPop (dfe params)) (δ / 4) hμ hN_cont
      hN_deriv (fun t ht ↦ by
        have hq := (hT₂ t ht.le).2
        have hmul : (params.d₁ - params.μc) * x t .Qr ≤
            (params.d₁ - params.μc) * (dfe params .Qr + ε_Qr) :=
          mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hμd)
        linarith) ⟨T₂, le_rfl, fun _ _ ↦ hεQr_bound⟩ (δ / 4) (by positivity)
    filter_upwards [h] with t ht; linarith
  -- 4. Eventually Sr + Er ≤ Sr^* + δ/2
  let ε₂ : ℝ := min (δ / 2) (params.μc * (δ / 4) / ((1 - params.p) * params.m + 1))
  have hε₂ : 0 < ε₂ := lt_min (half_pos hδ) (by positivity)
  have hSuEu_ev2 := eventually_su_add_eu_le hp_pos hx₀ hx hε₂
  obtain ⟨T₃, hT₃⟩ := ((eventually_ge_atTop (0 : ℝ)).and hSuEu_ev2).exists_forall_of_atTop
  have hT₃0 : 0 ≤ T₃ := (hT₃ T₃ le_rfl).1
  have hSrEr_cont : ContinuousOn (fun t ↦ x t .Sr + x t .Er) (Ici T₃) := by
    have hcSr : ContinuousOn (fun t ↦ x t .Sr) (Ici T₃) :=
      (continuous_coord .Sr).comp_continuousOn
        (hx.continuousOn.mono (Ici_subset_Ici.mpr hT₃0))
    have hcEr : ContinuousOn (fun t ↦ x t .Er) (Ici T₃) :=
      (continuous_coord .Er).comp_continuousOn
        (hx.continuousOn.mono (Ici_subset_Ici.mpr hT₃0))
    exact hcSr.add hcEr
  have hSrEr_deriv : ∀ t > T₃, HasDerivAt (fun t ↦ x t .Sr + x t .Er)
      (seirField params (x t) .Sr + seirField params (x t) .Er) t := fun t ht ↦
    (hasDerivAt_coord_of_globalSEIRSol hx .Sr (hT₃0.trans_lt ht)).add
      (hasDerivAt_coord_of_globalSEIRSol hx .Er (hT₃0.trans_lt ht))
  have hε₂_bound : (1 - params.p) * params.m * ε₂ ≤ params.μc * (δ / 4) := by
    have h2 : ε₂ ≤ params.μc * (δ / 4) / ((1 - params.p) * params.m + 1) := min_le_right _ _
    have hpm := mul_le_mul_of_nonneg_left h2 (mul_nonneg h1p hm)
    have hpm2 : (1 - params.p) * params.m * (params.μc * (δ / 4) /
        ((1 - params.p) * params.m + 1)) ≤ params.μc * (δ / 4) := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hμ.le (by positivity : (0 : ℝ) ≤ δ / 4)]
    exact hpm.trans hpm2
  have hSrEr_ev : ∀ᶠ t in atTop, x t .Sr + x t .Er ≤ dfe params .Sr + δ / 2 := by
    have h := eventually_le_of_deriv_le_neg_mul_add (dfe params .Sr) (δ / 4) hμ hSrEr_cont
      hSrEr_deriv (fun t ht ↦ by
        have hnn := hx_nn t (hT₃ t ht.le).1
        have h1 := (hT₃ t ht.le).2
        simp only [seirField_Sr, seirField_Er]
        have heq : (1 - params.p) * params.m * dfe params .Su -
            params.μc * (x t .Sr + x t .Er) =
            -params.μc * (x t .Sr + x t .Er - dfe params .Sr) := by
          rw [dfe_Sr, dfe_Su]; field_simp [hμ.ne', hmm.ne']; ring
        have h_er_nn := mul_nonneg hk.le (hnn .Er)
        have h_mul := mul_le_mul_of_nonneg_left h1 (mul_nonneg h1p hm)
        linarith) ⟨T₃, le_rfl, fun _ _ ↦ hε₂_bound⟩ (δ / 4) (by positivity)
    filter_upwards [h] with t ht; linarith
  -- 5. Combine bounds to obtain Su/N ≤ p₁ + η and Sr/N ≤ p₂ + η eventually
  have hdfeSu_nn : 0 ≤ dfe params .Su := by rw [dfe_Su]; positivity
  have hdfeSr_nn : 0 ≤ dfe params .Sr := by rw [dfe_Sr]; positivity
  have hev_u : ∀ᶠ t in atTop, x t .Su / totalPop (x t) ≤ dfePropUrban params + η := by
    filter_upwards [eventually_ge_atTop (0 : ℝ), hSuEu_ev, hN_neg_ev] with t ht hsu hN
    have hnn := hx_nn t ht
    have hδ_quart : δ / 2 ≤ totalPop (dfe params) / 4 := by
      have := min_le_right δu (min δr (totalPop (dfe params) / 2))
      have := min_le_right δr (totalPop (dfe params) / 2)
      linarith
    have hN_gt : totalPop (dfe params) / 2 < totalPop (x t) := by linarith
    have hSu_le : x t .Su ≤ dfe params .Su + δ / 2 := by linarith [hnn .Eu]
    have hdiv_le : x t .Su / totalPop (x t) ≤
        (dfe params .Su + δ / 2) / (totalPop (dfe params) - δ / 2) :=
      div_le_div₀ (by linarith) hSu_le (by linarith) (by linarith)
    have hdist : dist (dfe params .Su + δ / 2, totalPop (dfe params) - δ / 2)
        (dfe params .Su, totalPop (dfe params)) < δu := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      have hδ_le : δ ≤ δu := min_le_left _ _
      constructor <;> simp only [add_sub_cancel_left, sub_sub_cancel_left, abs_neg] <;>
        rw [abs_of_pos (half_pos hδ)] <;> linarith
    have hval := hδu_lt hdist
    rw [Real.dist_eq, abs_sub_lt_iff] at hval
    rw [dfePropUrban_def]; linarith
  have hev_r : ∀ᶠ t in atTop, x t .Sr / totalPop (x t) ≤ dfePropRural params + η := by
    filter_upwards [eventually_ge_atTop (0 : ℝ), hSrEr_ev, hN_neg_ev] with t ht hsr hN
    have hnn := hx_nn t ht
    have hδ_quart : δ / 2 ≤ totalPop (dfe params) / 4 := by
      have := min_le_right δu (min δr (totalPop (dfe params) / 2))
      have := min_le_right δr (totalPop (dfe params) / 2)
      linarith
    have hN_gt : totalPop (dfe params) / 2 < totalPop (x t) := by linarith
    have hSr_le : x t .Sr ≤ dfe params .Sr + δ / 2 := by linarith [hnn .Er]
    have hdiv_le : x t .Sr / totalPop (x t) ≤
        (dfe params .Sr + δ / 2) / (totalPop (dfe params) - δ / 2) :=
      div_le_div₀ (by linarith) hSr_le (by linarith) (by linarith)
    have hdist : dist (dfe params .Sr + δ / 2, totalPop (dfe params) - δ / 2)
        (dfe params .Sr, totalPop (dfe params)) < δr := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      have hδ_le : δ ≤ δr := (min_le_right _ _).trans (min_le_left _ _)
      constructor <;> simp only [add_sub_cancel_left, sub_sub_cancel_left, abs_neg] <;>
        rw [abs_of_pos (half_pos hδ)] <;> linarith
    have hval := hδr_lt hdist
    rw [Real.dist_eq, abs_sub_lt_iff] at hval
    rw [dfePropRural_def]; linarith
  have hR0u_eta : params.β * (dfePropUrban params + η) * params.k <
      (params.γ + params.μc) * (params.k + params.m + params.μc) := by
    have : η ≤ gap_u / (2 * params.β * params.k) := min_le_left _ _
    have : params.β * η * params.k ≤ gap_u / 2 := by
      calc params.β * η * params.k = (params.β * params.k) * η := by ring
        _ ≤ (params.β * params.k) * (gap_u / (2 * params.β * params.k)) := by gcongr
        _ = gap_u / 2 := by field_simp [hβ.ne', hk.ne']
    dsimp [gap_u] at this ⊢; linarith
  have hR0r_eta : params.β * (dfePropRural params + η) * params.k <
      (params.γ + params.μc) * (params.k + params.μc) := by
    have : η ≤ gap_r / (2 * params.β * params.k) := min_le_right _ _
    have : params.β * η * params.k ≤ gap_r / 2 := by
      calc params.β * η * params.k = (params.β * params.k) * η := by ring
        _ ≤ (params.β * params.k) * (gap_r / (2 * params.β * params.k)) := by gcongr
        _ = gap_r / 2 := by field_simp [hβ.ne', hk.ne']
    dsimp [gap_r] at this ⊢; linarith
  exact global_infected_decay_of_prop_bound hp_pos hx₀ hx
    (add_nonneg (dfePropUrban_pos hp_pos.isBiological hb₁).le hη.le)
    (add_nonneg (dfePropRural_nonneg hp_pos.isBiological hb₁) hη.le)
    hR0u_eta hR0r_eta hev_u hev_r

/-- **Unconditional global asymptotic stability of `E₀` when `β * k < (γ + μc) * (k + μc)`**
(requires no `μc ≤ d₁` comparison). -/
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
    refine ⟨⟨fun c ↦ (hpos c).le, ?_⟩, mem_posPopRegion_iff.mpr ?_⟩
    · simp only [paperBaselineInitialState_def, totalPop_mkState, Params.minDeathRate_def,
        paperParams_b₁, paperParams_μc, paperParams_d₁]
      norm_num
    · simp only [paperBaselineInitialState_def, totalPop_mkState]; norm_num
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
      0 < (sec422UrbanInitialTriples i).2.2 ∧
      (sec422UrbanInitialTriples i).1 + (sec422UrbanInitialTriples i).2.1 +
        (sec422UrbanInitialTriples i).2.2 ≤ 320 := by
    fin_cases i <;> simp [sec422UrbanInitialTriples] <;> norm_num
  have hr_pos : 0 < (sec422RuralInitialTriples j).1 ∧ 0 < (sec422RuralInitialTriples j).2.1 ∧
      0 < (sec422RuralInitialTriples j).2.2 ∧
      (sec422RuralInitialTriples j).1 + (sec422RuralInitialTriples j).2.1 +
        (sec422RuralInitialTriples j).2.2 ≤ 150 := by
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
  have hp_q : ({ paperParams p with μc := 0.62 } : Params).IsPos := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [paperParams_b₁, paperParams_β, paperParams_m, paperParams_p, paperParams_k,
        paperParams_γ, paperParams_d₁] <;> linarith
  have hp_r0 : R0 (paperParams p) < 1 / 100 := by
    have hp1_le : dfePropUrban (paperParams p) ≤ 1 := by
      have := dfePropUrban_add_dfePropRural_le_one hp.isBiological hp.1
      linarith [dfePropRural_nonneg hp.isBiological hp.1]
    have hp2_le : dfePropRural (paperParams p) ≤ 1 := by
      have := dfePropUrban_add_dfePropRural_le_one hp.isBiological hp.1
      linarith [dfePropUrban_pos hp.isBiological hp.1]
    rw [R0_def, max_lt_iff]
    constructor
    · rw [R0u_def, div_lt_iff₀ (by
        simp only [paperParams_γ, paperParams_μc, paperParams_k, paperParams_m]; norm_num)]
      simp only [paperParams_β, paperParams_k, paperParams_γ, paperParams_μc, paperParams_m]
      nlinarith
    · rw [R0r_def, div_lt_iff₀ (by
        simp only [paperParams_γ, paperParams_μc, paperParams_k]; norm_num)]
      simp only [paperParams_β, paperParams_k, paperParams_γ, paperParams_μc]
      nlinarith
  have hq_r0 : R0 { paperParams p with μc := 0.62 } < 1 / 1000 := by
    set q : Params := { paperParams p with μc := 0.62 }
    have hq1_le : dfePropUrban q ≤ 1 := by
      have := dfePropUrban_add_dfePropRural_le_one hp_q.isBiological hp_q.1
      linarith [dfePropRural_nonneg hp_q.isBiological hp_q.1]
    have hq2_le : dfePropRural q ≤ 1 := by
      have := dfePropUrban_add_dfePropRural_le_one hp_q.isBiological hp_q.1
      linarith [dfePropUrban_pos hp_q.isBiological hp_q.1]
    rw [R0_def, max_lt_iff]
    constructor
    · rw [R0u_def, div_lt_iff₀ (by
        simp only [q, paperParams_γ, paperParams_k, paperParams_m]; norm_num)]
      have hq1_nn : 0 ≤ dfePropUrban q := (dfePropUrban_pos hp_q.isBiological hp_q.1).le
      change 0.00028 * dfePropUrban q * 0.1961 <
        1 / 1000 * ((0.0714 + 0.62) * (0.1961 + 0.000182 + 0.62))
      nlinarith
    · rw [R0r_def, div_lt_iff₀ (by
        simp only [q, paperParams_γ, paperParams_k]; norm_num)]
      have hq2_nn : 0 ≤ dfePropRural q := dfePropRural_nonneg hp_q.isBiological hp_q.1
      change 0.00028 * dfePropRural q * 0.1961 <
        1 / 1000 * ((0.0714 + 0.62) * (0.1961 + 0.62))
      nlinarith
  refine ⟨⟨hp_r0, by linarith, ?_, by simp [dfe_Eu]; norm_num, by simp [dfe_Iu]; norm_num⟩,
    ⟨hq_r0, by linarith, ?_⟩, fun x hx_nn hx_pos hx_eq ↦ ?_⟩
  · simp only [dfe_Su, paperParams_b₁, paperParams_μc, paperParams_m]; norm_num
  · simp only [dfe_Su, paperParams_b₁, paperParams_m]; norm_num
  · have hx_const : IsGlobalSEIRSol (paperParams p) x (fun _ ↦ x) :=
      ⟨rfl, fun _ _ ↦ mem_posPopRegion_iff.mpr hx_pos, fun t _ ↦ by
        simpa [hx_eq] using hasDerivWithinAt_const t (Ici (0 : ℝ)) x⟩
    have htend := paperParams_dfe_globalAttractor hp0 hp1 hx_nn hx_const
    have heq := tendsto_nhds_unique htend tendsto_const_nhds
    refine ⟨?_, ?_⟩
    · rw [← heq]; simp [dfe_Iu]
    · rw [← heq]; simp [dfe_Ir]

end Sec42Witnesses

end Papers.arxiv_2205_05618
