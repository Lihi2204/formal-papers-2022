module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Ransford, Nathan Walsh, "Norms of
   polynomials of the Volterra operator", arXiv:2206.09947, https://arxiv.org/abs/2206.09947,
   DOI: https://doi.org/10.1016/j.jmaa.2022.126626. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09947.QuadraticMode

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Operator Norm of Real-Quadratic Polynomials of the Classical Volterra Operator

Formalization of , the `\|V^2\|` corollary, verified numerical bounds
$0.2844 < \|V^2\| < 0.2845$, and the a priori root upper bound in Section 3 of Thomas Ransford
and Nathan Walsh, *Norms of polynomials of the
Volterra operator* (`arXiv:2206.09947v2`, `manuscript2.tex`).

## Main declarations

- `Papers.arxiv_2206_09947.norm_volterraL2CLM_real_quad`,
  `Papers.arxiv_2206_09947.norm_volterraL2CLM_quad`,
  `Papers.arxiv_2206_09947.norm_volterraL2CLM_quad_of_isGreatest`,
  `Papers.arxiv_2206_09947.not_nonempty_pos_root_volterraQuadDet_of_norm_le_abs`,
  `Papers.arxiv_2206_09947.lt_of_volterraQuadDet_eq_zero`.
- `Papers.arxiv_2206_09947.volterraSqSmallestRoot`,
  `Papers.arxiv_2206_09947.volterraSqSmallestRoot_def`,
  `Papers.arxiv_2206_09947.isLeast_volterraSqSmallestRoot`,
  `Papers.arxiv_2206_09947.volterraSqSmallestRoot_pos`,
  `Papers.arxiv_2206_09947.nonempty_pos_root_volterraQuadDet_zero_zero`,
  `Papers.arxiv_2206_09947.volterraSqSmallestRoot_mem_Ioo`,
  `Papers.arxiv_2206_09947.norm_volterraL2CLM_sq`,
  `Papers.arxiv_2206_09947.norm_volterraL2CLM_sq_rpow`,
  `Papers.arxiv_2206_09947.norm_volterraL2CLM_real_sq`,
  `Papers.arxiv_2206_09947.norm_volterraL2CLM_sq_mem_Ioo`.

## Source correspondence

- `manuscript2.tex`, Section 3:
  - : `Papers.arxiv_2206_09947.norm_volterraL2CLM_quad`,
    `Papers.arxiv_2206_09947.norm_volterraL2CLM_real_quad`,
    `Papers.arxiv_2206_09947.norm_volterraL2CLM_quad_of_isGreatest`,
    `Papers.arxiv_2206_09947.not_nonempty_pos_root_volterraQuadDet_of_norm_le_abs`,
    `Papers.arxiv_2206_09947.nonempty_pos_root_volterraQuadDet_zero_zero`.
  - Root upper bound (lines 557–559):
    `Papers.arxiv_2206_09947.lt_of_volterraQuadDet_eq_zero`.
  - Corollary (`\|V^2\| = \gamma_0^{-2}`, lines 518–540):
    `Papers.arxiv_2206_09947.volterraSqSmallestRoot`,
    `Papers.arxiv_2206_09947.isLeast_volterraSqSmallestRoot`,
    `Papers.arxiv_2206_09947.norm_volterraL2CLM_sq`,
    `Papers.arxiv_2206_09947.norm_volterraL2CLM_sq_rpow`,
    `Papers.arxiv_2206_09947.norm_volterraL2CLM_real_sq`,
    `Papers.arxiv_2206_09947.volterraSqSmallestRoot_mem_Ioo`,
    `Papers.arxiv_2206_09947.norm_volterraL2CLM_sq_mem_Ioo`.

## Formalization notes

None.
-/

public section

open scoped InnerProductSpace Topology

namespace Papers.arxiv_2206_09947

open MeasureTheory

section QuadraticNormTheorem

private lemma isCompactOperator_volterraL2CLM_adj :
    IsCompactOperator (volterraL2CLM ℝ).adjoint := by
  rw [← unitIccRevLIE_conj_volterraL2CLM ℝ]
  exact ((isCompactOperator_volterraL2CLM ℝ).comp_clm _).clm_comp _

private lemma quad_operator_compact_decomp (σ τ : ℝ) :
    let P : Lp ℝ 2 unitIccMeasure →L[ℝ] Lp ℝ 2 unitIccMeasure :=
      (volterraL2CLM ℝ) ^ 2 + σ • volterraL2CLM ℝ +
        τ • (1 : Lp ℝ 2 unitIccMeasure →L[ℝ] Lp ℝ 2 unitIccMeasure)
    let A := P.adjoint ∘L P
    ∃ K : Lp ℝ 2 unitIccMeasure →L[ℝ] Lp ℝ 2 unitIccMeasure,
      IsCompactOperator K ∧
      A = K + (τ ^ 2 : ℝ) • (1 : Lp ℝ 2 unitIccMeasure →L[ℝ] Lp ℝ 2 unitIccMeasure) ∧
      IsSelfAdjoint A ∧
      ∀ x : Lp ℝ 2 unitIccMeasure, 0 ≤ RCLike.re ⟪x, A x⟫_ℝ := by
  intro P A
  let V := volterraL2CLM ℝ
  let Q : Lp ℝ 2 unitIccMeasure →L[ℝ] Lp ℝ 2 unitIccMeasure := V ^ 2 + σ • V
  have hQ_comp : IsCompactOperator Q := by
    dsimp [Q]; rw [pow_two, ContinuousLinearMap.mul_def]
    exact ((isCompactOperator_volterraL2CLM ℝ).clm_comp V).add
      ((isCompactOperator_volterraL2CLM ℝ).smul σ)
  have hQadj_comp : IsCompactOperator Q.adjoint := by
    have hQadj_eq : Q.adjoint = V.adjoint ∘L V.adjoint + σ • V.adjoint := by
      dsimp [Q]
      rw [map_add ContinuousLinearMap.adjoint, map_smulₛₗ ContinuousLinearMap.adjoint,
        starRingEnd_apply, star_trivial, pow_two, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.adjoint_comp]
    rw [hQadj_eq]
    exact (isCompactOperator_volterraL2CLM_adj.clm_comp V.adjoint).add
      (isCompactOperator_volterraL2CLM_adj.smul σ)
  let K : Lp ℝ 2 unitIccMeasure →L[ℝ] Lp ℝ 2 unitIccMeasure :=
    Q.adjoint ∘L Q + τ • Q.adjoint + τ • Q
  refine ⟨K, ((hQ_comp.clm_comp Q.adjoint).add (hQadj_comp.smul τ)).add (hQ_comp.smul τ), ?_, ?_,
    ?_⟩
  · have hP : P = Q + τ • (1 : Lp ℝ 2 unitIccMeasure →L[ℝ] Lp ℝ 2 unitIccMeasure) := rfl
    have hPadj : P.adjoint =
        Q.adjoint + τ • (1 : Lp ℝ 2 unitIccMeasure →L[ℝ] Lp ℝ 2 unitIccMeasure) := by
      rw [hP, map_add ContinuousLinearMap.adjoint, map_smulₛₗ ContinuousLinearMap.adjoint,
        ContinuousLinearMap.adjoint_one, starRingEnd_apply, star_trivial]
    ext1 u
    change (P.adjoint (P u)) = K u + (τ ^ 2) • u
    rw [hPadj, hP]
    simp only [K, add_apply, ContinuousLinearMap.comp_apply, smul_apply, one_apply_eq_self,
      map_add, map_smul, smul_add, smul_smul, ← sq]
    abel
  · rw [ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
  · intro x
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K, RCLike.re_to_real]
    exact sq_nonneg _

/-- **Real-Hilbert-space quadratic Volterra norm**: for all $\sigma, \tau \in \mathbb{R}$, if
$\{\delta > 0 \mid \mathrm{volterraQuadDet}\,\sigma\,\tau\,\delta = 0\}$ is nonempty, it has a
greatest element $\delta$ and $\|V_{\mathbb{R}}^2 + \sigma V_{\mathbb{R}} + \tau I\| =
\sqrt{\tau^2 + \delta}$; otherwise the operator norm equals $|\tau|$. -/
theorem norm_volterraL2CLM_real_quad (σ τ : ℝ) :
    ({δ : ℝ | 0 < δ ∧ volterraQuadDet σ τ δ = 0}.Nonempty →
      ∃ δ : ℝ, IsGreatest {δ : ℝ | 0 < δ ∧ volterraQuadDet σ τ δ = 0} δ ∧
        ‖(volterraL2CLM ℝ) ^ 2 + σ • volterraL2CLM ℝ +
          τ • (1 : Lp ℝ 2 unitIccMeasure →L[ℝ] Lp ℝ 2 unitIccMeasure)‖ =
            Real.sqrt (τ ^ 2 + δ)) ∧
    (¬ {δ : ℝ | 0 < δ ∧ volterraQuadDet σ τ δ = 0}.Nonempty →
      ‖(volterraL2CLM ℝ) ^ 2 + σ • volterraL2CLM ℝ +
        τ • (1 : Lp ℝ 2 unitIccMeasure →L[ℝ] Lp ℝ 2 unitIccMeasure)‖ = |τ|) := by
  let P : Lp ℝ 2 unitIccMeasure →L[ℝ] Lp ℝ 2 unitIccMeasure :=
    (volterraL2CLM ℝ) ^ 2 + σ • volterraL2CLM ℝ +
      τ • (1 : Lp ℝ 2 unitIccMeasure →L[ℝ] Lp ℝ 2 unitIccMeasure)
  let A := P.adjoint ∘L P
  obtain ⟨K, hKc, hAK, hAsa, hAnn⟩ := quad_operator_compact_decomp σ τ
  obtain ⟨_, _, h_greatest, h_empty⟩ :=
    ContinuousLinearMap.opNorm_eq_of_isCompactOperator_sub_smul_one
      (not_finiteDimensional_Lp_unitIccMeasure ℝ) (sq_nonneg τ) hAsa hAnn hKc hAK
  have hset :
      {δ : ℝ | 0 < δ ∧
        Module.End.eigenspace (A : Module.End ℝ (Lp ℝ 2 unitIccMeasure)) (τ ^ 2 + δ) ≠ ⊥} =
      {δ : ℝ | 0 < δ ∧ volterraQuadDet σ τ δ = 0} := by
    ext δ; simp only [Set.mem_ofPred_eq]
    exact and_congr_right fun hδ ↦ eigenspace_volterraQuad_ne_bot_iff σ τ hδ
  have hAnorm : ‖A‖ = ‖P‖ ^ 2 := by rw [ContinuousLinearMap.norm_adjoint_comp_self, sq]
  have hPnorm : ‖P‖ = Real.sqrt ‖A‖ := by rw [hAnorm, Real.sqrt_sq (norm_nonneg P)]
  refine ⟨fun hne ↦ ?_, fun hempty ↦ ?_⟩
  · have hne' :
        {δ : ℝ | 0 < δ ∧
          Module.End.eigenspace (A : Module.End ℝ (Lp ℝ 2 unitIccMeasure))
            (τ ^ 2 + δ) ≠ ⊥}.Nonempty := hset.symm ▸ hne
    refine ⟨‖A‖ - τ ^ 2, hset ▸ h_greatest hne', ?_⟩
    rw [hPnorm, add_sub_cancel]
  · have hempty' : ¬ ∃ δ : ℝ, 0 < δ ∧
        Module.End.eigenspace (A : Module.End ℝ (Lp ℝ 2 unitIccMeasure)) (τ ^ 2 + δ) ≠ ⊥ := by
      rintro ⟨δ, hδ, heig⟩
      exact hempty ⟨δ, hδ, (eigenspace_volterraQuad_ne_bot_iff σ τ hδ).mp heig⟩
    rw [hPnorm, h_empty hempty', Real.sqrt_sq_eq_abs]

private lemma norm_volterraL2CLM_complex_eq_real_quad (σ τ : ℝ) :
    ‖(volterraL2CLM ℂ) ^ 2 + (σ : ℂ) • volterraL2CLM ℂ +
        (τ : ℂ) • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ =
      ‖(volterraL2CLM ℝ) ^ 2 + σ • volterraL2CLM ℝ +
        τ • (1 : Lp ℝ 2 unitIccMeasure →L[ℝ] Lp ℝ 2 unitIccMeasure)‖ := by
  let p : Polynomial ℝ := Polynomial.X ^ 2 + Polynomial.C σ * Polynomial.X + Polynomial.C τ
  have hC : Polynomial.aeval (volterraL2CLM ℂ) (Polynomial.map (algebraMap ℝ ℂ) p) =
      (volterraL2CLM ℂ) ^ 2 + (σ : ℂ) • volterraL2CLM ℂ +
        (τ : ℂ) • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) := by
    simp only [p, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
      Polynomial.map_C, map_add, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      Complex.coe_algebraMap]
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have hR : Polynomial.aeval (volterraL2CLM ℝ) p =
      (volterraL2CLM ℝ) ^ 2 + σ • volterraL2CLM ℝ +
        τ • (1 : Lp ℝ 2 unitIccMeasure →L[ℝ] Lp ℝ 2 unitIccMeasure) := by
    simp only [p, map_add, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [← hC, ← hR, norm_aeval_map_volterraL2CLM p]

/-- **Operator norm of real-quadratic polynomials of the classical Volterra operator** on
$L^2([0, 1]; \mathbb{C})$: for all $\sigma, \tau \in \mathbb{R}$, if
$\{\delta > 0 \mid \mathrm{volterraQuadDet}\,\sigma\,\tau\,\delta = 0\}$ is nonempty, it attains a
largest element $\delta$ and $\|V^2 + \sigma V + \tau I\| = \sqrt{\tau^2 + \delta}$; otherwise
$\|V^2 + \sigma V + \tau I\| = |\tau|$. -/
theorem norm_volterraL2CLM_quad (σ τ : ℝ) :
    ({δ : ℝ | 0 < δ ∧ volterraQuadDet σ τ δ = 0}.Nonempty →
      ∃ δ : ℝ, IsGreatest {δ : ℝ | 0 < δ ∧ volterraQuadDet σ τ δ = 0} δ ∧
        ‖(volterraL2CLM ℂ) ^ 2 + (σ : ℂ) • volterraL2CLM ℂ +
          (τ : ℂ) • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ =
            Real.sqrt (τ ^ 2 + δ)) ∧
    (¬ {δ : ℝ | 0 < δ ∧ volterraQuadDet σ τ δ = 0}.Nonempty →
      ‖(volterraL2CLM ℂ) ^ 2 + (σ : ℂ) • volterraL2CLM ℂ +
        (τ : ℂ) • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ = |τ|) := by
  rw [norm_volterraL2CLM_complex_eq_real_quad σ τ]
  exact norm_volterraL2CLM_real_quad σ τ

/-- Direct evaluation of $\|V^2 + \sigma V + \tau I\|$ given the greatest positive root $\delta$
of `volterraQuadDet σ τ δ = 0`. -/
theorem norm_volterraL2CLM_quad_of_isGreatest {σ τ δ : ℝ}
    (hδ : IsGreatest {δ : ℝ | 0 < δ ∧ volterraQuadDet σ τ δ = 0} δ) :
    ‖(volterraL2CLM ℂ) ^ 2 + (σ : ℂ) • volterraL2CLM ℂ +
      (τ : ℂ) • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ =
        Real.sqrt (τ ^ 2 + δ) := by
  obtain ⟨δ', hδ', hnorm⟩ := (norm_volterraL2CLM_quad σ τ).1 ⟨δ, hδ.1⟩
  rw [hnorm, hδ'.unique hδ]

/-- If $\|V^2 + \sigma V + \tau I\| \le |\tau|$, then the characteristic determinant
`volterraQuadDet σ τ δ` has no positive root $\delta > 0$. -/
theorem not_nonempty_pos_root_volterraQuadDet_of_norm_le_abs {σ τ : ℝ}
    (hle : ‖(volterraL2CLM ℂ) ^ 2 + (σ : ℂ) • volterraL2CLM ℂ +
      (τ : ℂ) • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ ≤ |τ|) :
    ¬ {δ : ℝ | 0 < δ ∧ volterraQuadDet σ τ δ = 0}.Nonempty := by
  intro hne
  obtain ⟨δ, hδ, hnorm⟩ := (norm_volterraL2CLM_quad σ τ).1 hne
  have hlt : |τ| < Real.sqrt (τ ^ 2 + δ) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg τ) (lt_add_of_pos_right _ hδ.1.1)
  linarith

end QuadraticNormTheorem

/-! ### 5. Exact norm of $V^2$ and verified numerical estimate -/

section VolterraSquareNorm

/-- Smallest positive root $\gamma_0$ of $\cosh \gamma \cdot \cos \gamma = -1$. -/
noncomputable def volterraSqSmallestRoot : ℝ :=
  sInf {γ : ℝ | 0 < γ ∧ Real.cosh γ * Real.cos γ = -1}

/-- Defining formula for `volterraSqSmallestRoot`. -/
theorem volterraSqSmallestRoot_def :
    volterraSqSmallestRoot = sInf {γ : ℝ | 0 < γ ∧ Real.cosh γ * Real.cos γ = -1} := by rfl

private lemma cosh_mul_cos_add_one_strictAntiOn :
    StrictAntiOn (fun γ : ℝ ↦ Real.cosh γ * Real.cos γ + 1) (Set.Icc (Real.pi / 2) Real.pi) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (Real.pi / 2) Real.pi)
  · exact ((Real.continuous_cosh.mul Real.continuous_cos).add continuous_const).continuousOn
  · intro γ hγ
    rw [interior_Icc] at hγ
    have hd : HasDerivAt (fun t : ℝ ↦ Real.cosh t * Real.cos t + 1)
        (Real.sinh γ * Real.cos γ + Real.cosh γ * (-Real.sin γ)) γ := by
      simpa using ((Real.hasDerivAt_cosh γ).mul (Real.hasDerivAt_cos γ)).add_const 1
    rw [hd.deriv]
    have hγ_pos : 0 < γ := lt_trans (by positivity) hγ.1
    have hsinh_pos : 0 < Real.sinh γ := Real.sinh_pos_iff.mpr hγ_pos
    have hcosh_pos : 0 < Real.cosh γ := Real.cosh_pos γ
    have hcos_neg : Real.cos γ < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt hγ.1 (hγ.2.trans (by linarith [Real.pi_pos]))
    have hsin_pos : 0 < Real.sin γ :=
      Real.sin_pos_of_mem_Ioo ⟨lt_trans (by positivity) hγ.1, hγ.2⟩
    nlinarith

private lemma exists_unique_root_in_Ioo_pi_div_two_pi :
    ∃ γ₀ ∈ Set.Ioo (Real.pi / 2) Real.pi, Real.cosh γ₀ * Real.cos γ₀ = -1 := by
  let F : ℝ → ℝ := fun γ ↦ Real.cosh γ * Real.cos γ + 1
  have hcont : ContinuousOn F (Set.Icc (Real.pi / 2) Real.pi) :=
    ((Real.continuous_cosh.mul Real.continuous_cos).add continuous_const).continuousOn
  have hpi2 : F (Real.pi / 2) = 1 := by simp [F]
  have hpi : F Real.pi < 0 := by
    have h1 : 1 < Real.cosh Real.pi := Real.one_lt_cosh.mpr Real.pi_pos.ne'
    dsimp [F]; rw [Real.cos_pi]; linarith
  obtain ⟨γ₀, hγ₀_icc, hγ₀_eq⟩ := intermediate_value_Icc' (half_le_self Real.pi_pos.le) hcont
    ⟨hpi.le, by linarith⟩
  have hne1 : γ₀ ≠ Real.pi / 2 := fun heq ↦ by rw [heq, hpi2] at hγ₀_eq; linarith
  have hne2 : γ₀ ≠ Real.pi := fun heq ↦ by rw [heq] at hγ₀_eq; linarith
  refine ⟨γ₀, ⟨lt_of_le_of_ne hγ₀_icc.1 hne1.symm, lt_of_le_of_ne hγ₀_icc.2 hne2⟩, ?_⟩
  dsimp [F] at hγ₀_eq; linarith

private lemma isLeast_of_unique_root_in_Ioo {γ₀ : ℝ}
    (hγ₀_mem : γ₀ ∈ Set.Ioo (Real.pi / 2) Real.pi)
    (hγ₀_eq : Real.cosh γ₀ * Real.cos γ₀ = -1) :
    IsLeast {γ : ℝ | 0 < γ ∧ Real.cosh γ * Real.cos γ = -1} γ₀ := by
  refine ⟨⟨lt_trans (by positivity) hγ₀_mem.1, hγ₀_eq⟩, fun γ hγ ↦ ?_⟩
  rcases le_or_gt γ (Real.pi / 2) with hle | hgt
  · have hcos_nn : 0 ≤ Real.cos γ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hγ.1, Real.pi_pos], hle⟩
    have hprod_nn : 0 ≤ Real.cosh γ * Real.cos γ := mul_nonneg (Real.cosh_pos γ).le hcos_nn
    linarith [hγ.2]
  · rcases le_or_gt γ Real.pi with hle_pi | hgt_pi
    · have hF : Real.cosh γ * Real.cos γ + 1 = Real.cosh γ₀ * Real.cos γ₀ + 1 := by
        rw [hγ.2, hγ₀_eq]
      exact (cosh_mul_cos_add_one_strictAntiOn.injOn ⟨hgt.le, hle_pi⟩
        (Set.Ioo_subset_Icc_self hγ₀_mem) hF).symm.le
    · exact (hγ₀_mem.2.trans hgt_pi).le

/-- `volterraSqSmallestRoot` is the least element of
$\{\gamma > 0 \mid \cosh \gamma \cdot \cos \gamma = -1\}$. -/
theorem isLeast_volterraSqSmallestRoot :
    IsLeast {γ : ℝ | 0 < γ ∧ Real.cosh γ * Real.cos γ = -1} volterraSqSmallestRoot := by
  obtain ⟨γ₀, hγ₀_mem, hγ₀_eq⟩ := exists_unique_root_in_Ioo_pi_div_two_pi
  have hleast := isLeast_of_unique_root_in_Ioo hγ₀_mem hγ₀_eq
  rwa [volterraSqSmallestRoot_def, hleast.csInf_eq]

/-- `volterraSqSmallestRoot` is strictly positive. -/
theorem volterraSqSmallestRoot_pos : 0 < volterraSqSmallestRoot :=
  isLeast_volterraSqSmallestRoot.1.1

/-- Non-vacuity witness for the nonempty-root branch of the quadratic Volterra norm formula at
$(\sigma, \tau) = (0, 0)$: `volterraQuadDet 0 0 δ` admits a positive root $\delta > 0$. -/
theorem nonempty_pos_root_volterraQuadDet_zero_zero :
    {δ : ℝ | 0 < δ ∧ volterraQuadDet 0 0 δ = 0}.Nonempty := by
  set γ₀ := volterraSqSmallestRoot
  have hγ₀_pos : 0 < γ₀ := volterraSqSmallestRoot_pos
  have hγ₀_eq : Real.cosh γ₀ * Real.cos γ₀ = -1 := isLeast_volterraSqSmallestRoot.1.2
  let δ₀ : ℝ := (γ₀ ^ 4)⁻¹
  have hδ₀_pos : 0 < δ₀ := inv_pos.mpr (pow_pos hγ₀_pos 4)
  have hδ₀_rpow : δ₀ ^ (-(1 / 4 : ℝ)) = γ₀ := by
    dsimp [δ₀]
    rw [← Real.rpow_natCast γ₀ 4, ← Real.rpow_neg hγ₀_pos.le, ← Real.rpow_mul hγ₀_pos.le]
    norm_num
  exact ⟨δ₀, hδ₀_pos, (volterraQuadDet_zero_zero_eq_zero_iff hδ₀_pos).2 (hδ₀_rpow.symm ▸ hγ₀_eq)⟩

/-- **Exact operator norm of $V^2$** on $L^2([0, 1]; \mathbb{C})$:
$\|V^2\| = \gamma_0^{-2}$. -/
theorem norm_volterraL2CLM_sq :
    ‖(volterraL2CLM ℂ) ^ 2‖ = (volterraSqSmallestRoot ^ 2)⁻¹ := by
  set γ₀ := volterraSqSmallestRoot
  have hγ₀_pos : 0 < γ₀ := volterraSqSmallestRoot_pos
  have hγ₀_eq : Real.cosh γ₀ * Real.cos γ₀ = -1 := isLeast_volterraSqSmallestRoot.1.2
  let δ₀ : ℝ := (γ₀ ^ 4)⁻¹
  have hδ₀_pos : 0 < δ₀ := inv_pos.mpr (pow_pos hγ₀_pos 4)
  have hδ₀_rpow : δ₀ ^ (-(1 / 4 : ℝ)) = γ₀ := by
    dsimp [δ₀]
    rw [← Real.rpow_natCast γ₀ 4, ← Real.rpow_neg hγ₀_pos.le, ← Real.rpow_mul hγ₀_pos.le]
    norm_num
  have hgr : IsGreatest {δ : ℝ | 0 < δ ∧ volterraQuadDet 0 0 δ = 0} δ₀ := by
    refine ⟨⟨hδ₀_pos, (volterraQuadDet_zero_zero_eq_zero_iff hδ₀_pos).2 ?_⟩, fun δ hδ ↦ ?_⟩
    · rwa [hδ₀_rpow]
    · set γ : ℝ := δ ^ (-(1 / 4 : ℝ))
      have hγ₀_le : γ₀ ≤ γ := isLeast_volterraSqSmallestRoot.2
        ⟨Real.rpow_pos_of_pos hδ.1 _, (volterraQuadDet_zero_zero_eq_zero_iff hδ.1).1 hδ.2⟩
      have hγ4 : γ ^ 4 = δ⁻¹ := by
        dsimp [γ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.1.le]; norm_num [Real.rpow_neg_one]
      have hpow_le : γ₀ ^ 4 ≤ γ ^ 4 := pow_le_pow_left₀ hγ₀_pos.le hγ₀_le 4
      rw [hγ4] at hpow_le
      simpa only [δ₀, inv_inv] using inv_anti₀ (pow_pos hγ₀_pos 4) hpow_le
  have hnorm := norm_volterraL2CLM_quad_of_isGreatest hgr
  simp only [Complex.ofReal_zero, zero_smul, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_add] at hnorm
  rw [hnorm, show δ₀ = ((γ₀ ^ 2)⁻¹) ^ 2 by dsimp [δ₀]; ring,
    Real.sqrt_sq (inv_nonneg.mpr (sq_nonneg γ₀))]

/-- Power-form formula for the operator norm of $V^2$: $\|V^2\| = \gamma_0^{-2}$. -/
theorem norm_volterraL2CLM_sq_rpow :
    ‖(volterraL2CLM ℂ) ^ 2‖ = volterraSqSmallestRoot ^ (-2 : ℝ) := by
  rw [norm_volterraL2CLM_sq, Real.rpow_neg volterraSqSmallestRoot_pos.le,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- Real-Hilbert-space counterpart of `norm_volterraL2CLM_sq`:
$\|V_{\mathbb{R}}^2\| = \gamma_0^{-2}$. -/
theorem norm_volterraL2CLM_real_sq :
    ‖(volterraL2CLM ℝ) ^ 2‖ = (volterraSqSmallestRoot ^ 2)⁻¹ := by
  have h := norm_volterraL2CLM_complex_eq_real_quad 0 0
  simp only [Complex.ofReal_zero, zero_smul, add_zero] at h
  exact h.symm.trans norm_volterraL2CLM_sq

private lemma exp_add_taylor_bounds {c t c_lo c_hi : ℝ} (hc : Real.exp c ∈ Set.Icc c_lo c_hi)
    (hc_lo : 0 ≤ c_lo) (ht : |t| ≤ 1) :
    Real.exp (c + t) ∈ Set.Icc
      (c_lo * ((∑ m ∈ Finset.range 5, t ^ m / (m.factorial : ℝ)) - |t| ^ 5 * (6 / (120 * 5))))
      (c_hi * ((∑ m ∈ Finset.range 5, t ^ m / (m.factorial : ℝ)) + |t| ^ 5 * (6 / (120 * 5)))) := by
  have hb := abs_sub_le_iff.1 (Real.exp_bound ht (by decide : 0 < 5))
  norm_num [Nat.factorial] at hb
  have hlow : (∑ m ∈ Finset.range 5, t ^ m / (m.factorial : ℝ)) -
      |t| ^ 5 * (6 / (120 * 5)) ≤ Real.exp t := by linarith [hb.2]
  have hhi : Real.exp t ≤ (∑ m ∈ Finset.range 5, t ^ m / (m.factorial : ℝ)) +
      |t| ^ 5 * (6 / (120 * 5)) := by linarith [hb.1]
  rw [Real.exp_add]
  refine ⟨?_, mul_le_mul hc.2 hhi (Real.exp_pos t).le (hc_lo.trans (hc.1.trans hc.2))⟩
  by_cases hnn : 0 ≤ (∑ m ∈ Finset.range 5, t ^ m / (m.factorial : ℝ)) - |t| ^ 5 * (6 / (120 * 5))
  · exact mul_le_mul hc.1 hlow hnn (Real.exp_pos c).le
  · push Not at hnn
    exact (mul_nonpos_of_nonneg_of_nonpos hc_lo hnn.le).trans
      (mul_nonneg (Real.exp_pos c).le (Real.exp_pos t).le)

private lemma cosh_two_sub_bounds {y : ℝ} (hy : |y| ≤ 1) :
    Real.cosh (2 - y) ∈ Set.Icc
      (((27182818283 / 10 ^ 10 : ℝ) ^ 2 *
          ((∑ m ∈ Finset.range 5, (-y) ^ m / (m.factorial : ℝ)) - |y| ^ 5 * (6 / (120 * 5))) +
        (36787944116 / 10 ^ 11 : ℝ) ^ 2 *
          ((∑ m ∈ Finset.range 5, y ^ m / (m.factorial : ℝ)) - |y| ^ 5 * (6 / (120 * 5)))) / 2)
      (((27182818286 / 10 ^ 10 : ℝ) ^ 2 *
          ((∑ m ∈ Finset.range 5, (-y) ^ m / (m.factorial : ℝ)) + |y| ^ 5 * (6 / (120 * 5))) +
        (3678794412 / 10 ^ 10 : ℝ) ^ 2 *
          ((∑ m ∈ Finset.range 5, y ^ m / (m.factorial : ℝ)) +
            |y| ^ 5 * (6 / (120 * 5)))) / 2) := by
  have he2 : Real.exp 2 ∈ Set.Icc ((27182818283 / 10 ^ 10 : ℝ) ^ 2)
      ((27182818286 / 10 ^ 10 : ℝ) ^ 2) := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, ← sq]
    exact ⟨by gcongr; exact le_trans (by norm_num) Real.exp_one_gt_d9.le,
      by gcongr; exact le_trans Real.exp_one_lt_d9.le (by norm_num)⟩
  have hem2 : Real.exp (-2) ∈ Set.Icc ((36787944116 / 10 ^ 11 : ℝ) ^ 2)
      ((3678794412 / 10 ^ 10 : ℝ) ^ 2) := by
    rw [show (-2 : ℝ) = (-1) + (-1) by norm_num, Real.exp_add, ← sq]
    exact ⟨by gcongr; exact le_trans (by norm_num) Real.exp_neg_one_gt_d9.le,
      by gcongr; exact le_trans Real.exp_neg_one_lt_d9.le (by norm_num)⟩
  have h1 := exp_add_taylor_bounds he2 (by positivity) (show |-y| ≤ 1 by rwa [abs_neg])
  have h2 := exp_add_taylor_bounds hem2 (by positivity) hy
  rw [abs_neg] at h1
  rw [Real.cosh_eq, show 2 - y = 2 + -y by ring, show -(2 + -y) = -2 + y by ring]
  exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

private lemma cosh_mul_cos_add_one_left_pos :
    0 < Real.cosh (1875 / 10 ^ 3 : ℝ) * Real.cos (1875 / 10 ^ 3 : ℝ) + 1 := by
  let x : ℝ := 1875 / 10 ^ 3
  let t : ℝ := x - 3141592 / 10 ^ 6 / 2
  change 0 < Real.cosh x * Real.cos x + 1
  have hcosh_hi : Real.cosh x < 333709 / 10 ^ 5 := by
    have hbd := (cosh_two_sub_bounds (y := 1 / 8) (by norm_num)).2
    rw [show (2 : ℝ) - 1 / 8 = x by norm_num [x]] at hbd
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hbd
    norm_num at hbd; linarith
  have hpi_lt : (3141592 / 10 ^ 6 : ℝ) < Real.pi :=
    (by norm_num : (3141592 / 10 ^ 6 : ℝ) = 3.141592) ▸ Real.pi_gt_d6
  have hpi_gt : Real.pi < (3141593 / 10 ^ 6 : ℝ) :=
    (by norm_num : (3141593 / 10 ^ 6 : ℝ) = 3.141593) ▸ Real.pi_lt_d6
  have hcos_gt : Real.cos (Real.pi / 2 + t) < Real.cos x :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num [x]) (by norm_num [t, x]; linarith)
      (by norm_num [t, x]; linarith)
  rw [add_comm (Real.pi / 2) t, Real.cos_add_pi_div_two] at hcos_gt
  have hsin_bd := (abs_sub_le_iff.1 (Real.sin_bound (x := t) (by norm_num [t, x]))).1
  have hcos_lo : -((t - t ^ 3 / 6) + t ^ 5 / 100) < Real.cos x := by
    rw [abs_of_nonneg (by norm_num [t, x] : 0 ≤ t)] at hsin_bd
    exact lt_of_le_of_lt (neg_le_neg (sub_le_iff_le_add'.1 hsin_bd)) hcos_gt
  have hcos_num : (-29954 / 10 ^ 5 : ℝ) < Real.cos x :=
    (by norm_num [t, x] : (-29954 / 10 ^ 5 : ℝ) ≤ -((t - t ^ 3 / 6) + t ^ 5 / 100)).trans_lt
      hcos_lo
  have hmul : (333709 / 10 ^ 5 : ℝ) * (-29954 / 10 ^ 5 : ℝ) < Real.cosh x * Real.cos x := calc
    (333709 / 10 ^ 5 : ℝ) * (-29954 / 10 ^ 5 : ℝ) < Real.cosh x * (-29954 / 10 ^ 5 : ℝ) :=
      mul_lt_mul_of_neg_right hcosh_hi (by norm_num)
    _ < Real.cosh x * Real.cos x := mul_lt_mul_of_pos_left hcos_num (Real.cosh_pos x)
  have hnum : (-1 : ℝ) < (333709 / 10 ^ 5 : ℝ) * (-29954 / 10 ^ 5 : ℝ) := by norm_num
  linarith [hnum.trans hmul]

private lemma cosh_mul_cos_add_one_right_neg :
    Real.cosh (187514 / 10 ^ 5 : ℝ) * Real.cos (187514 / 10 ^ 5 : ℝ) + 1 < 0 := by
  let x : ℝ := 187514 / 10 ^ 5
  let t : ℝ := x - 3141593 / 10 ^ 6 / 2
  change Real.cosh x * Real.cos x + 1 < 0
  have hcosh_lo : (3337532 / 10 ^ 6 : ℝ) < Real.cosh x := by
    have hbd := (cosh_two_sub_bounds (y := 2 - x) (by norm_num [x])).1
    rw [show (2 : ℝ) - (2 - x) = x by ring] at hbd
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hbd
    norm_num [x] at hbd; linarith
  have hpi_gt : Real.pi < (3141593 / 10 ^ 6 : ℝ) :=
    (by norm_num : (3141593 / 10 ^ 6 : ℝ) = 3.141593) ▸ Real.pi_lt_d6
  have hpi_lt : (3141592 / 10 ^ 6 : ℝ) < Real.pi :=
    (by norm_num : (3141592 / 10 ^ 6 : ℝ) = 3.141592) ▸ Real.pi_gt_d6
  have hcos_lt : Real.cos x < Real.cos (Real.pi / 2 + t) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num [t, x]; linarith)
      (by norm_num [x]; linarith) (by norm_num [t, x]; linarith)
  rw [add_comm (Real.pi / 2) t, Real.cos_add_pi_div_two] at hcos_lt
  have hsin_gt := Real.sin_gt_sub_cube (by norm_num [t, x] : 0 < t)
  have hcos_num : Real.cos x < (-29964 / 10 ^ 5 : ℝ) :=
    (hcos_lt.trans (neg_lt_neg hsin_gt)).trans_le (by norm_num [t, x])
  have hmul : Real.cosh x * Real.cos x < (3337532 / 10 ^ 6 : ℝ) * (-29964 / 10 ^ 5 : ℝ) := calc
    Real.cosh x * Real.cos x < (3337532 / 10 ^ 6 : ℝ) * Real.cos x :=
      mul_lt_mul_of_neg_right hcosh_lo (hcos_num.trans (by norm_num))
    _ < (3337532 / 10 ^ 6 : ℝ) * (-29964 / 10 ^ 5 : ℝ) :=
      mul_lt_mul_of_pos_left hcos_num (by norm_num)
  have hnum : (3337532 / 10 ^ 6 : ℝ) * (-29964 / 10 ^ 5 : ℝ) < -1 := by norm_num
  linarith [hmul.trans hnum]

/-- Verified enclosure of `volterraSqSmallestRoot`:
$1.875 < \gamma_0 < 1.87514$. -/
theorem volterraSqSmallestRoot_mem_Ioo :
    volterraSqSmallestRoot ∈ Set.Ioo (1875 / 10 ^ 3 : ℝ) (187514 / 10 ^ 5 : ℝ) := by
  set γ₀ := volterraSqSmallestRoot
  have hγ₀_eq : Real.cosh γ₀ * Real.cos γ₀ = -1 := isLeast_volterraSqSmallestRoot.1.2
  have h1 := Real.pi_gt_d6; have h2 := Real.pi_lt_d6
  have h_left : (1875 / 10 ^ 3 : ℝ) < γ₀ := by
    by_contra! hle
    have h_le_pi : γ₀ ≤ Real.pi := by
      obtain ⟨γ₁, hγ₁_mem, hγ₁_eq⟩ := exists_unique_root_in_Ioo_pi_div_two_pi
      exact (isLeast_volterraSqSmallestRoot.2 ⟨lt_trans (by positivity) hγ₁_mem.1, hγ₁_eq⟩).trans
        hγ₁_mem.2.le
    have hγ₀_mem : γ₀ ∈ Set.Icc (Real.pi / 2) Real.pi := by
      rcases le_or_gt γ₀ (Real.pi / 2) with hpi2 | hpi2
      · have hcos_nn : 0 ≤ Real.cos γ₀ :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [volterraSqSmallestRoot_pos, Real.pi_pos], hpi2⟩
        linarith [mul_nonneg (Real.cosh_pos γ₀).le hcos_nn]
      · exact ⟨hpi2.le, h_le_pi⟩
    have hmono := cosh_mul_cos_add_one_strictAntiOn.antitoneOn hγ₀_mem
      ⟨by norm_num; linarith, by norm_num; linarith⟩ hle
    rw [hγ₀_eq] at hmono
    linarith [cosh_mul_cos_add_one_left_pos]
  have h_right : γ₀ < (187514 / 10 ^ 5 : ℝ) := by
    by_contra! hle
    have hF_x2 := cosh_mul_cos_add_one_right_neg
    have hF_pi2 : 0 < Real.cosh (Real.pi / 2) * Real.cos (Real.pi / 2) + 1 := by simp
    have hcont : ContinuousOn (fun t : ℝ ↦ Real.cosh t * Real.cos t + 1)
        (Set.Icc (Real.pi / 2) (187514 / 10 ^ 5 : ℝ)) :=
      ((Real.continuous_cosh.mul Real.continuous_cos).add continuous_const).continuousOn
    obtain ⟨γ₁, hγ₁_icc, hγ₁_eq⟩ := intermediate_value_Icc' (by norm_num; linarith) hcont
      ⟨hF_x2.le, hF_pi2.le⟩
    have hγ₀_le_γ₁ : γ₀ ≤ γ₁ := isLeast_volterraSqSmallestRoot.2
      ⟨lt_of_lt_of_le (by positivity) hγ₁_icc.1, by linarith⟩
    have hγ₀_eq_x2 : γ₀ = 187514 / 10 ^ 5 := le_antisymm (hγ₀_le_γ₁.trans hγ₁_icc.2) hle
    rw [← hγ₀_eq_x2, hγ₀_eq] at hF_x2
    linarith
  exact ⟨h_left, h_right⟩

/-- Verified numerical bracket for $\|V^2\|$:
$0.2844 < \|V^2\| < 0.2845$. -/
theorem norm_volterraL2CLM_sq_mem_Ioo :
    ‖(volterraL2CLM ℂ) ^ 2‖ ∈ Set.Ioo ((2844 : ℝ) / 10 ^ 4) ((2845 : ℝ) / 10 ^ 4) := by
  rw [norm_volterraL2CLM_sq]
  obtain ⟨hlo, hhi⟩ := volterraSqSmallestRoot_mem_Ioo
  have hlo_sq : (1875 / 10 ^ 3 : ℝ) ^ 2 < volterraSqSmallestRoot ^ 2 := by nlinarith
  have hhi_sq : volterraSqSmallestRoot ^ 2 < (187514 / 10 ^ 5 : ℝ) ^ 2 := by nlinarith
  exact ⟨lt_trans (by norm_num) (inv_strictAnti₀ (sq_pos_of_pos volterraSqSmallestRoot_pos) hhi_sq),
    lt_trans (inv_strictAnti₀ (by positivity) hlo_sq) (by norm_num)⟩

end VolterraSquareNorm

/-- Upper bound on positive solutions $\delta > 0$ of the characteristic determinant equation:
every $\delta > 0$ satisfying `volterraQuadDet σ τ δ = 0` obeys
$\delta < (1 + |\sigma| + |\tau|)^2 - \tau^2$. -/
theorem lt_of_volterraQuadDet_eq_zero {σ τ δ : ℝ} (hδ : 0 < δ)
    (hdet : volterraQuadDet σ τ δ = 0) :
    δ < (1 + |σ| + |τ|) ^ 2 - τ ^ 2 := by
  let V := volterraL2CLM ℂ
  let Iop : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure := 1
  let P := V ^ 2 + (σ : ℂ) • V + (τ : ℂ) • Iop
  obtain ⟨δ_max, hmax, hnorm⟩ := (norm_volterraL2CLM_quad σ τ).1 ⟨δ, hδ, hdet⟩
  have hδ_le : δ ≤ δ_max := hmax.2 ⟨hδ, hdet⟩
  have hV_norm : ‖V‖ = 2 / Real.pi := norm_volterraL2CLM ℂ
  have hV_lt : ‖V‖ < 1 := by
    rw [hV_norm, div_lt_one Real.pi_pos]
    linarith [Real.pi_gt_three]
  have hV2_lt : ‖V ^ 2‖ < 1 := by
    calc ‖V ^ 2‖ ≤ ‖V‖ ^ 2 := norm_pow_le' V two_pos
      _ < 1 ^ 2 := sq_lt_sq' (by linarith [norm_nonneg V]) hV_lt
      _ = 1 := one_pow 2
  have hI_le : ‖Iop‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hP_lt : ‖P‖ < 1 + |σ| + |τ| := by
    have htri : ‖P‖ ≤ ‖V ^ 2‖ + ‖(σ : ℂ) • V‖ + ‖(τ : ℂ) • Iop‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs] at htri
    have hσV : |σ| * ‖V‖ ≤ |σ| * 1 := mul_le_mul_of_nonneg_left hV_lt.le (abs_nonneg σ)
    have hτI : |τ| * ‖Iop‖ ≤ |τ| * 1 := mul_le_mul_of_nonneg_left hI_le (abs_nonneg τ)
    linarith
  have hsq_lt : τ ^ 2 + δ_max < (1 + |σ| + |τ|) ^ 2 := by
    have hnn : 0 ≤ τ ^ 2 + δ_max := by linarith [sq_nonneg τ, hδ.trans_le hδ_le]
    rw [← Real.sq_sqrt hnn, ← hnorm]
    exact sq_lt_sq' (by linarith [norm_nonneg P, abs_nonneg σ, abs_nonneg τ]) hP_lt
  linarith

end Papers.arxiv_2206_09947

end
