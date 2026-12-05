module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harrison H. Li, Art B. Owen, "A general
   characterization of optimal tie-breaker designs", arXiv:2202.12511 (v1),
   https://arxiv.org/abs/2202.12511. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_12511.GlobalOptimal
public import Papers.arxiv_2202_12511.CdfDifferentiability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Efficiency Trade-Off Claims and Monotonicity of Optimal Efficiency (Theorem 3)

Positive definiteness of the expected information matrix for atomless running-variable measures,
moment-based efficiency `optEffAll`, counterexamples and repaired forms of Claims 1 and 2, and
strict monotonicity of the optimal efficiency trade-off curve (Theorem 3) under standard Lean
axioms.

## Source correspondence (`rev2.tex`)

- Corollary 1 & optimal efficiency (`\label{corollary:M11}`, `\label{eq:detM}`,
  `\label{eq:a_star}`, `\label{eq:quad_min}`, `898-923`, `2348-2377`):
  `infoMatrix_posDef_of_noAtoms`, `infoMatrix_det_pos_of_noAtoms`, `schurM_det_pos_of_noAtoms`,
  `detMOfMoments`, `det_schurM_eq_detMOfMoments`, `effOfMoments`, `eff_eq_effOfMoments`,
  `optEffAll`, `exists_isOptimal_eff_allDesigns`, `eff_eq_optEffAll_of_isOptimal`,
  `eff_eq_optEffAll_of_isOptimal_psiD`.
- Claims 1 & 2 (`\label{claim:p_opt_min}`, `\label{claim:p_opt_max}`, `2404-2432`):
  `claim1_zero_counterexample`, `claim2_zero_counterexample`, `IAllMin_nonpos_of_zBar_neg`,
  `IAllMax_nonneg_of_zBar_pos`.
- Theorem 3 (`\label{thm:opt_eff_monotonicity}`, `1744-1753`, `2346-2502`):
  `optEffAll_eq_of_zBar_zero`, `strictAntiOn_optEffAll`, `thm_opt_eff_monotonicity`,
  `thm_opt_eff_monotonicity_psiD`.
-/

public section

namespace Papers.arxiv_2202_12511

open Filter MeasureTheory ProbabilityTheory Set
open scoped Matrix Topology

/-! ### 1. Positive Definiteness, Moment-Based Efficiency, and `optEffAll` -/

section PosDefAndOptEff

/-- If `μ` is centered with finite variance and atomless (`NullSingletonClass μ`), then
`infoMatrix μ p` is positive definite for every `p ∈ allDesigns` with `ez μ p ∈ (-1, 1)`. -/
theorem infoMatrix_posDef_of_noAtoms {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    [NullSingletonClass μ] {p : ℝ → ℝ} (hp : p ∈ allDesigns)
    (hz : ez μ p ∈ Ioo (-1 : ℝ) 1) : (infoMatrix μ p).PosDef := by
  have _ := hμ.isProbabilityMeasure
  have hpR := mem_allDesigns_iff.mp hp
  have hH : (infoMatrix μ p).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (infoMatrix_isSymm μ p).eq
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun w hw ↦ ?_
  have hpsd := (infoMatrix_posSemidef hμ hp).dotProduct_mulVec_nonneg w
  simp only [star_trivial] at hpsd ⊢
  refine lt_of_le_of_ne hpsd fun h0 ↦ hw ?_
  rw [dotProduct_infoMatrix_mulVec hμ hp w] at h0
  let g₁ : ℝ → ℝ := fun x ↦ w 0 + w 1 * x + w 2 + w 3 * x
  let g₂ : ℝ → ℝ := fun x ↦ w 0 + w 1 * x - w 2 - w 3 * x
  let F : ℝ → ℝ := fun x ↦ p x * (g₁ x) ^ 2 + (1 - p x) * (g₂ x) ^ 2
  have hF_nn : ∀ x, 0 ≤ F x := fun x ↦
    add_nonneg (mul_nonneg (hpR.nonneg x) (sq_nonneg _))
      (mul_nonneg (sub_nonneg.mpr (hpR.le_one x)) (sq_nonneg _))
  have hquad_int : ∀ q : ℝ → ℝ, IsRandomizedTest q → ∀ a b : ℝ,
      Integrable (fun x ↦ q x * (a + b * x) ^ 2) μ := fun q hq a b ↦ by
    have hrew : (fun x : ℝ ↦ q x * (a + b * x) ^ 2) =
        fun x ↦ a ^ 2 * q x + 2 * a * b * (x * q x) + b ^ 2 * (x ^ 2 * q x) := by ext x; ring
    rw [hrew]
    exact (((hq.integrable μ).const_mul (a ^ 2)).add
      ((exz_integrable hμ hq).const_mul (2 * a * b))).add
      ((ex2z_integrable hμ hq).const_mul (b ^ 2))
  have h1pR : IsRandomizedTest (fun x ↦ 1 - p x) := isRandomizedTest_iff.mpr
    ⟨measurable_const.sub hpR.measurable,
      fun x ↦ ⟨sub_nonneg.mpr (hpR.le_one x), by linarith [hpR.nonneg x]⟩⟩
  have hF_int : Integrable F μ := by
    have hg1 : (fun x ↦ p x * (g₁ x) ^ 2) =
        fun x ↦ p x * ((w 0 + w 2) + (w 1 + w 3) * x) ^ 2 := by ext x; dsimp [g₁]; ring
    have hg2 : (fun x ↦ (1 - p x) * (g₂ x) ^ 2) =
        fun x ↦ (1 - p x) * ((w 0 - w 2) + (w 1 - w 3) * x) ^ 2 := by ext x; dsimp [g₂]; ring
    exact (hg1.symm ▸ hquad_int p hpR (w 0 + w 2) (w 1 + w 3)).add
      (hg2.symm ▸ hquad_int (fun x ↦ 1 - p x) h1pR (w 0 - w 2) (w 1 - w 3))
  have hae : F =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hF_nn hF_int).mp h0.symm
  have hp_pos : 0 < ∫ x, p x ∂μ := by rw [ez_def] at hz; linarith [hz.1]
  have h1p_pos : 0 < ∫ x, (1 - p x) ∂μ := by
    rw [integral_sub (integrable_const 1) (hpR.integrable μ), integral_const, probReal_univ,
      smul_eq_mul, mul_one]; rw [ez_def] at hz; linarith [hz.2]
  have hvanish : ∀ q : ℝ → ℝ, 0 < ∫ x, q x ∂μ → ∀ a b : ℝ,
      (∀ᵐ x ∂μ, q x * (a + b * x) ^ 2 = 0) → a = 0 ∧ b = 0 := by
    intro q hq_pos a b hzero
    have hb : b = 0 := by
      by_contra hb0
      have hne : ∀ᵐ x ∂μ, a + b * x ≠ 0 := by
        rw [ae_iff]
        have hsub : {x : ℝ | ¬ a + b * x ≠ 0} ⊆ {-(a / b)} := fun x hx ↦ by
          simp only [mem_ofPred_eq, not_not, mem_singleton_iff] at hx ⊢
          field_simp [hb0]; linarith
        exact measure_mono_null hsub (measure_singleton _)
      exact hq_pos.ne' (integral_eq_zero_of_ae (by
        filter_upwards [hzero, hne] with x hx1 hx2
        exact (mul_eq_zero.mp hx1).resolve_right (pow_ne_zero 2 hx2)))
    subst hb
    have ha : a = 0 := by
      by_contra ha0
      exact hq_pos.ne' (integral_eq_zero_of_ae (hzero.mono fun x hx ↦
        (mul_eq_zero.mp hx).resolve_right (pow_ne_zero 2 (by simpa using ha0))))
    exact ⟨ha, rfl⟩
  have hz1 : ∀ᵐ x ∂μ, p x * ((w 0 + w 2) + (w 1 + w 3) * x) ^ 2 = 0 := by
    filter_upwards [hae] with x hx
    dsimp only [Pi.zero_apply, F] at hx
    have hnn1 : 0 ≤ p x * (g₁ x) ^ 2 := mul_nonneg (hpR.nonneg x) (sq_nonneg _)
    have hnn2 : 0 ≤ (1 - p x) * (g₂ x) ^ 2 :=
      mul_nonneg (sub_nonneg.mpr (hpR.le_one x)) (sq_nonneg _)
    rw [show (w 0 + w 2) + (w 1 + w 3) * x = g₁ x by dsimp [g₁]; ring]; linarith
  have hz2 : ∀ᵐ x ∂μ, (1 - p x) * ((w 0 - w 2) + (w 1 - w 3) * x) ^ 2 = 0 := by
    filter_upwards [hae] with x hx
    dsimp only [Pi.zero_apply, F] at hx
    have hnn1 : 0 ≤ p x * (g₁ x) ^ 2 := mul_nonneg (hpR.nonneg x) (sq_nonneg _)
    have hnn2 : 0 ≤ (1 - p x) * (g₂ x) ^ 2 :=
      mul_nonneg (sub_nonneg.mpr (hpR.le_one x)) (sq_nonneg _)
    rw [show (w 0 - w 2) + (w 1 - w 3) * x = g₂ x by dsimp [g₂]; ring]; linarith
  obtain ⟨h02p, h13p⟩ := hvanish p hp_pos _ _ hz1
  obtain ⟨h02m, h13m⟩ := hvanish (fun x ↦ 1 - p x) h1p_pos _ _ hz2
  ext i; fin_cases i <;> simp <;> linarith

theorem infoMatrix_det_pos_of_noAtoms {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    [NullSingletonClass μ] {p : ℝ → ℝ} (hp : p ∈ allDesigns)
    (hz : ez μ p ∈ Ioo (-1 : ℝ) 1) : 0 < (infoMatrix μ p).det :=
  (infoMatrix_posDef_of_noAtoms hμ hp hz).det_pos

theorem schurM_det_pos_of_noAtoms {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    [NullSingletonClass μ] {p : ℝ → ℝ} (hp : p ∈ allDesigns)
    (hz : ez μ p ∈ Ioo (-1 : ℝ) 1) : 0 < (schurM μ p).det :=
  (infoMatrix_det_pos_iff hμ p).mp (infoMatrix_det_pos_of_noAtoms hμ hp hz)

/-- Moment parameterization of `det(M(p))` from `\label{eq:detM}` (`rev2.tex:2351-2357`). -/
noncomputable def detMOfMoments (v zBar xzBar a : ℝ) : ℝ :=
  -((1 - zBar ^ 2) * a ^ 2) / v - 2 * zBar * xzBar ^ 2 * a / v +
    v * (1 - zBar ^ 2) + xzBar ^ 2 * (xzBar ^ 2 / v - 2)

theorem detMOfMoments_def (v zBar xzBar a : ℝ) :
    detMOfMoments v zBar xzBar a =
      -((1 - zBar ^ 2) * a ^ 2) / v - 2 * zBar * xzBar ^ 2 * a / v +
        v * (1 - zBar ^ 2) + xzBar ^ 2 * (xzBar ^ 2 / v - 2) := by rfl

theorem det_schurM_eq_detMOfMoments {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ) (p : ℝ → ℝ) :
    (schurM μ p).det = detMOfMoments (∫ x, x ^ 2 ∂μ) (ez μ p) (exz μ p) (ex2z μ p) := by
  rw [detMOfMoments_def]
  exact det_schurM_eq hμ p

/-- Moment parameterization of efficiency `eff(p) = det(M(p)) / M₁₁(p)`. -/
noncomputable def effOfMoments (v zBar xzBar a : ℝ) : ℝ :=
  detMOfMoments v zBar xzBar a / (1 - zBar ^ 2 - xzBar ^ 2 / v)

theorem effOfMoments_def (v zBar xzBar a : ℝ) :
    effOfMoments v zBar xzBar a =
      detMOfMoments v zBar xzBar a / (1 - zBar ^ 2 - xzBar ^ 2 / v) := by rfl

theorem eff_eq_effOfMoments {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ) (p : ℝ → ℝ) :
    eff μ p = effOfMoments (∫ x, x ^ 2 ∂μ) (ez μ p) (exz μ p) (ex2z μ p) := by
  rw [eff_def, effOfMoments_def, det_schurM_eq_detMOfMoments hμ p]
  simp [schurM_apply]

/-- Optimal unconstrained `eff` value over `allDesigns` at `(zBar, xzBar)`. -/
noncomputable def optEffAll (μ : Measure ℝ) (zBar xzBar : ℝ) : ℝ :=
  effOfMoments (∫ x, x ^ 2 ∂μ) zBar xzBar
    (optX2ZEff zBar xzBar (IAllMin μ zBar xzBar) (IAllMax μ zBar xzBar))

theorem optEffAll_def (μ : Measure ℝ) (zBar xzBar : ℝ) :
    optEffAll μ zBar xzBar =
      effOfMoments (∫ x, x ^ 2 ∂μ) zBar xzBar
        (optX2ZEff zBar xzBar (IAllMin μ zBar xzBar) (IAllMax μ zBar xzBar)) := by rfl

/-- The convex combination optimizer between `pMinAll` and `pMaxAll` at `optX2ZEff` maximizes both
`eff` over all feasible designs and `psiD` over all feasible designs with positive information
determinant, attaining efficiency `optEffAll μ zBar xzBar`. -/
theorem exists_isOptimal_eff_allDesigns {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    [NullSingletonClass μ] {zBar xzBar : ℝ} (hq : (zBar, xzBar) ∈ feasibleInputSpace μ) :
    let aOpt := optX2ZEff zBar xzBar (IAllMin μ zBar xzBar) (IAllMax μ zBar xzBar)
    let pOpt := convexCombinationOptimizer μ (pMinAll μ zBar xzBar) (pMaxAll μ zBar xzBar) aOpt
    IsFeasibleFor μ allDesigns zBar xzBar pOpt ∧
      0 < (infoMatrix μ pOpt).det ∧
      (∀ q, IsFeasibleFor μ allDesigns zBar xzBar q → eff μ q ≤ eff μ pOpt) ∧
      IsOptimalDesign μ (allDesigns ∩ {q | 0 < (infoMatrix μ q).det}) psiD zBar xzBar pOpt ∧
      eff μ pOpt = optEffAll μ zBar xzBar := by
  have hz_mem : zBar ∈ Ioo (-1 : ℝ) 1 := by
    rw [mem_feasibleInputSpace_iff] at hq; exact ⟨hq.1, hq.2.1⟩
  have hz_abs : |zBar| < 1 := abs_lt.mpr hz_mem
  have hm11 : 0 < 1 - zBar ^ 2 - xzBar ^ 2 / (∫ x, x ^ 2 ∂μ) := schurM_00_pos_of_noAtoms hμ hq
  let aOpt := optX2ZEff zBar xzBar (IAllMin μ zBar xzBar) (IAllMax μ zBar xzBar)
  let pOpt := convexCombinationOptimizer μ (pMinAll μ zBar xzBar) (pMaxAll μ zBar xzBar) aOpt
  have ha_lo : ex2z μ (pMinAll μ zBar xzBar) ≤ aOpt := by
    rw [← IAllMin_def]
    exact (optX2ZEff_mem_Icc (IAllMin_le_IAllMax hμ hq)).1
  have ha_hi : aOpt ≤ ex2z μ (pMaxAll μ zBar xzBar) := by
    rw [← IAllMax_def]
    exact (optX2ZEff_mem_Icc (IAllMin_le_IAllMax hμ hq)).2
  obtain ⟨hpOpt_feas, hpOpt_ex2z⟩ := convexCombinationOptimizer_feasible_and_ex2z hμ
    (fun _ h ↦ h) convex_allDesigns (pMinAll_isFeasibleFor hμ hq)
    (pMaxAll_isFeasibleFor hμ hq) ha_lo ha_hi
  have hpOpt_det : 0 < (infoMatrix μ pOpt).det :=
    infoMatrix_det_pos_of_noAtoms hμ hpOpt_feas.mem (by rw [hpOpt_feas.ez_eq]; exact hz_mem)
  have hpOpt_eff : ∀ q, IsFeasibleFor μ allDesigns zBar xzBar q → eff μ q ≤ eff μ pOpt := by
    intro q hqf
    have hq_mem : ex2z μ q ∈ Icc (IAllMin μ zBar xzBar) (IAllMax μ zBar xzBar) := by
      rw [← attainableX2Z_allDesigns_eq_Icc hμ hq]
      exact mem_attainableX2Z_iff.mpr ⟨q, hqf, rfl⟩
    have hdist := (optX2ZEff_unique_maximizer (zBar := zBar) (xzBar := xzBar) hq_mem).1
    dsimp only [aOpt] at hpOpt_ex2z
    rw [← hpOpt_ex2z] at hdist
    exact (eff_le_of_aStar hμ hz_abs hm11 hqf.ez_eq hqf.exz_eq
      hpOpt_feas.ez_eq hpOpt_feas.exz_eq).1.mpr hdist
  have hpOpt_psiD :
      IsOptimalDesign μ (allDesigns ∩ {q | 0 < (infoMatrix μ q).det}) psiD zBar xzBar pOpt := by
    refine (dOptimality_iff_eff hμ allDesigns hm11).mpr
      ⟨isFeasibleFor_iff.mpr ⟨⟨hpOpt_feas.mem, hpOpt_det⟩, hpOpt_feas.ez_eq, hpOpt_feas.exz_eq⟩,
        fun q hqf ↦ hpOpt_eff q (isFeasibleFor_iff.mpr ⟨hqf.mem.1, hqf.ez_eq, hqf.exz_eq⟩)⟩
  have hpOpt_val : eff μ pOpt = optEffAll μ zBar xzBar := by
    rw [eff_eq_effOfMoments hμ pOpt, hpOpt_feas.ez_eq, hpOpt_feas.exz_eq, hpOpt_ex2z, optEffAll_def]
  exact ⟨hpOpt_feas, hpOpt_det, hpOpt_eff, hpOpt_psiD, hpOpt_val⟩

theorem eff_eq_optEffAll_of_isOptimal {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    [NullSingletonClass μ] {zBar xzBar : ℝ} (hq : (zBar, xzBar) ∈ feasibleInputSpace μ)
    {p : ℝ → ℝ} (hpf : IsFeasibleFor μ allDesigns zBar xzBar p)
    (hp_max : ∀ q, IsFeasibleFor μ allDesigns zBar xzBar q → eff μ q ≤ eff μ p) :
    eff μ p = optEffAll μ zBar xzBar := by
  obtain ⟨hpOpt_feas, _, hpOpt_max, _, hpOpt_val⟩ := exists_isOptimal_eff_allDesigns hμ hq
  exact le_antisymm (hpOpt_max p hpf) (hp_max _ hpOpt_feas) |>.trans hpOpt_val

theorem eff_eq_optEffAll_of_isOptimal_psiD {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    [NullSingletonClass μ] {zBar xzBar : ℝ} (hq : (zBar, xzBar) ∈ feasibleInputSpace μ)
    {p : ℝ → ℝ}
    (hp_opt : IsOptimalDesign μ (allDesigns ∩ {q | 0 < (infoMatrix μ q).det}) psiD zBar xzBar p) :
    eff μ p = optEffAll μ zBar xzBar := by
  have hm11 : 0 < 1 - zBar ^ 2 - xzBar ^ 2 / (∫ x, x ^ 2 ∂μ) := schurM_00_pos_of_noAtoms hμ hq
  obtain ⟨hp_feas, hp_max⟩ := (dOptimality_iff_eff hμ allDesigns hm11).mp hp_opt
  obtain ⟨hpOpt_feas, hpOpt_det, hpOpt_eff, _, hpOpt_val⟩ := exists_isOptimal_eff_allDesigns hμ hq
  have hpOpt_feas' : IsFeasibleFor μ (allDesigns ∩ {q | 0 < (infoMatrix μ q).det}) zBar xzBar _ :=
    isFeasibleFor_iff.mpr ⟨⟨hpOpt_feas.mem, hpOpt_det⟩, hpOpt_feas.ez_eq, hpOpt_feas.exz_eq⟩
  have hp_feas' : IsFeasibleFor μ allDesigns zBar xzBar p :=
    isFeasibleFor_iff.mpr ⟨hp_feas.mem.1, hp_feas.ez_eq, hp_feas.exz_eq⟩
  exact le_antisymm (hpOpt_eff p hp_feas') (hp_max _ hpOpt_feas') |>.trans hpOpt_val

end PosDefAndOptEff

/-! ### 2. Claims 1 and 2: Counterexamples and Sharp Repairs -/

section Claims1And2

/-- Counterexample refuting the literal strict inequality `0 < aStar zBar xzBar` in Claim 1
(`\label{claim:p_opt_min}`, `rev2.tex:2404-2406`) at `(zBar, xzBar) = (-1/2, 0)` on `N(0, 1)`. -/
theorem claim1_zero_counterexample :
    IsCenteredFiniteVar (gaussianReal 0 1) ∧
      (-1 / 2, 0) ∈ feasibleInputSpace (gaussianReal 0 1) ∧
      (-1 / 2 : ℝ) < 0 ∧ aStar (-1 / 2) 0 = 0 := by
  have hμ := isCenteredFiniteVar_gaussianReal_zero_one
  have hpos := (exzMin_lt_zero_lt_exzMax hμ (by norm_num : (-1 / 2 : ℝ) ∈ Ioo (-1) 1)).2
  refine ⟨hμ, mem_feasibleInputSpace_iff.mpr ⟨by norm_num, by norm_num, le_rfl, hpos.le⟩,
    by norm_num, ?_⟩
  rw [aStar_def]; norm_num

/-- Counterexample refuting the literal strict inequality `aStar zBar xzBar < 0` in Claim 2
(`\label{claim:p_opt_max}`, `rev2.tex:2407-2409`) at `(zBar, xzBar) = (1/2, 0)` on `N(0, 1)`. -/
theorem claim2_zero_counterexample :
    IsCenteredFiniteVar (gaussianReal 0 1) ∧
      (1 / 2, 0) ∈ feasibleInputSpace (gaussianReal 0 1) ∧
      (0 : ℝ) < 1 / 2 ∧ aStar (1 / 2) 0 = 0 := by
  have hμ := isCenteredFiniteVar_gaussianReal_zero_one
  have hpos := (exzMin_lt_zero_lt_exzMax hμ (by norm_num : (1 / 2 : ℝ) ∈ Ioo (-1) 1)).2
  refine ⟨hμ, mem_feasibleInputSpace_iff.mpr ⟨by norm_num, by norm_num, le_rfl, hpos.le⟩,
    by norm_num, ?_⟩
  rw [aStar_def]; norm_num

private noncomputable def reflectDesign (p : ℝ → ℝ) : ℝ → ℝ := fun x ↦ 1 - p (-x)

private lemma reflectDesign_mem_allDesigns {p : ℝ → ℝ} (hp : p ∈ allDesigns) :
    reflectDesign p ∈ allDesigns := by
  have hpR := mem_allDesigns_iff.mp hp
  refine mem_allDesigns_iff.mpr (isRandomizedTest_iff.mpr
    ⟨measurable_const.sub (hpR.measurable.comp measurable_neg), fun x ↦ ?_⟩)
  dsimp [reflectDesign]
  exact ⟨sub_nonneg.mpr (hpR.le_one (-x)), by linarith [hpR.nonneg (-x)]⟩

private lemma measurePreserving_neg (μ : Measure ℝ) [μ.IsNegInvariant] :
    MeasurePreserving Neg.neg μ μ :=
  ⟨measurable_neg, by rw [← Measure.neg_def]; exact Measure.IsNegInvariant.neg_eq_self⟩

private lemma ez_reflectDesign {μ : Measure ℝ} [IsProbabilityMeasure μ] [μ.IsNegInvariant]
    {p : ℝ → ℝ} (hp : p ∈ allDesigns) : ez μ (reflectDesign p) = -ez μ p := by
  have hpR := mem_allDesigns_iff.mp hp
  have hmp := measurePreserving_neg μ
  have hint_neg : ∫ x, p (-x) ∂μ = ∫ x, p x ∂μ := by
    conv_rhs => rw [← hmp.map_eq]
    exact (integral_map measurable_neg.aemeasurable
      (hmp.map_eq.symm ▸ (hpR.integrable μ).aestronglyMeasurable)).symm
  have hi : Integrable (fun x ↦ p (-x)) μ :=
    (hmp.integrable_comp (hpR.integrable μ).aestronglyMeasurable).mpr (hpR.integrable μ)
  rw [ez_def, ez_def]
  change 2 * ∫ x, (1 - p (-x)) ∂μ - 1 = -(2 * ∫ x, p x ∂μ - 1)
  rw [integral_sub (integrable_const 1) hi, integral_const, probReal_univ, smul_eq_mul,
    mul_one, hint_neg]
  ring

private lemma exz_reflectDesign {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ) [μ.IsNegInvariant]
    {p : ℝ → ℝ} (hp : p ∈ allDesigns) : exz μ (reflectDesign p) = exz μ p := by
  have _ := hμ.isProbabilityMeasure
  have hmp := measurePreserving_neg μ
  have hxp_int : Integrable (fun x : ℝ ↦ x * p x) μ := exz_integrable hμ (mem_allDesigns_iff.mp hp)
  have hint_neg : ∫ x, x * p (-x) ∂μ = -(∫ x, x * p x ∂μ) := by
    have h1 : ∫ x, (-x) * p (-x) ∂μ = ∫ x, x * p x ∂μ := by
      conv_rhs => rw [← hmp.map_eq]
      exact (integral_map measurable_neg.aemeasurable
        (hmp.map_eq.symm ▸ hxp_int.aestronglyMeasurable)).symm
    rw [show (fun x : ℝ ↦ x * p (-x)) = fun x ↦ -((-x) * p (-x)) by ext x; ring,
      integral_neg, h1]
  have hint_neg_int : Integrable (fun x : ℝ ↦ x * p (-x)) μ := by
    rw [show (fun x : ℝ ↦ x * p (-x)) = fun x ↦ -((-x) * p (-x)) by ext x; ring]
    exact ((hmp.integrable_comp hxp_int.aestronglyMeasurable).mpr hxp_int).neg
  rw [exz_eq_two_mul_integral hμ, exz_eq_two_mul_integral hμ]
  change 2 * ∫ x, x * (1 - p (-x)) ∂μ = 2 * ∫ x, x * p x ∂μ
  have hid : Integrable (fun x : ℝ ↦ x) μ := hμ.integrable_id
  have hid0 : ∫ x : ℝ, x ∂μ = 0 := hμ.integral_id_eq_zero
  rw [show (fun x : ℝ ↦ x * (1 - p (-x))) = fun x ↦ x - x * p (-x) by ext x; ring,
    integral_sub hid hint_neg_int, hid0, hint_neg]
  ring

private lemma ex2z_reflectDesign {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ) [μ.IsNegInvariant]
    {p : ℝ → ℝ} (hp : p ∈ allDesigns) : ex2z μ (reflectDesign p) = -ex2z μ p := by
  have _ := hμ.isProbabilityMeasure
  have hmp := measurePreserving_neg μ
  have hx2p_int : Integrable (fun x : ℝ ↦ x ^ 2 * p x) μ :=
    ex2z_integrable hμ (mem_allDesigns_iff.mp hp)
  have hint_neg : ∫ x, x ^ 2 * p (-x) ∂μ = ∫ x, x ^ 2 * p x ∂μ := by
    have h1 : ∫ x, (-x) ^ 2 * p (-x) ∂μ = ∫ x, x ^ 2 * p x ∂μ := by
      conv_rhs => rw [← hmp.map_eq]
      exact (integral_map measurable_neg.aemeasurable
        (hmp.map_eq.symm ▸ hx2p_int.aestronglyMeasurable)).symm
    rw [show (fun x : ℝ ↦ x ^ 2 * p (-x)) = fun x ↦ (-x) ^ 2 * p (-x) by ext x; ring, h1]
  have hint_neg_int : Integrable (fun x : ℝ ↦ x ^ 2 * p (-x)) μ := by
    rw [show (fun x : ℝ ↦ x ^ 2 * p (-x)) = fun x ↦ (-x) ^ 2 * p (-x) by ext x; ring]
    exact (hmp.integrable_comp hx2p_int.aestronglyMeasurable).mpr hx2p_int
  rw [ex2z_def, ex2z_def]
  change 2 * ∫ x, x ^ 2 * (1 - p (-x)) ∂μ - ∫ x, x ^ 2 ∂μ =
    -(2 * ∫ x, x ^ 2 * p x ∂μ - ∫ x, x ^ 2 ∂μ)
  rw [show (fun x : ℝ ↦ x ^ 2 * (1 - p (-x))) = fun x ↦ x ^ 2 - x ^ 2 * p (-x) by ext x; ring,
    integral_sub hμ.integrable_sq hint_neg_int, hint_neg]
  ring

private lemma exzMax_neg_eq {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ) [μ.IsNegInvariant]
    {zBar : ℝ} (hz : zBar ∈ Icc (-1 : ℝ) 1) : exzMax μ (-zBar) = exzMax μ zBar := by
  have _ := hμ.isProbabilityMeasure
  have hbound : ∀ w ∈ Icc (-1 : ℝ) 1, exzMax μ w ≤ exzMax μ (-w) := by
    intro w hw
    have hw_neg : -w ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hw.2], by linarith [hw.1]⟩
    let q := reflectDesign (genRdd μ w)
    have hq_mem : q ∈ allDesigns :=
      reflectDesign_mem_allDesigns (mem_allDesigns_iff.mpr (genRdd_isRandomizedTest μ w))
    have hq_ez : ez μ q = -w := by
      dsimp [q]
      rw [ez_reflectDesign (mem_allDesigns_iff.mpr (genRdd_isRandomizedTest μ w)), ez_genRdd μ hw]
    have hq_exz : exz μ q = exzMax μ w := by
      dsimp [q]
      rw [exz_reflectDesign hμ (mem_allDesigns_iff.mpr (genRdd_isRandomizedTest μ w)), exzMax_def]
    rw [← hq_exz]
    exact (exz_le_exzMax hμ hw_neg hq_mem hq_ez).1
  exact le_antisymm (hbound (-zBar) ⟨by linarith [hz.2], by linarith [hz.1]⟩ |>.trans_eq
    (by rw [neg_neg])) (hbound zBar hz)

private lemma feasibleInputSpace_neg_iff {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    [μ.IsNegInvariant] {zBar xzBar : ℝ} :
    (-zBar, xzBar) ∈ feasibleInputSpace μ ↔ (zBar, xzBar) ∈ feasibleInputSpace μ := by
  rw [mem_feasibleInputSpace_iff, mem_feasibleInputSpace_iff]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩
  · have hz : zBar ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    rw [exzMax_neg_eq hμ hz] at h4
    exact ⟨by linarith, by linarith, h3, h4⟩
  · have hz : zBar ∈ Icc (-1 : ℝ) 1 := ⟨h1.le, h2.le⟩
    rw [exzMax_neg_eq hμ hz]
    exact ⟨by linarith, by linarith, h3, h4⟩

private lemma IAllMax_eq_neg_IAllMin {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    [μ.IsNegInvariant] {zBar xzBar : ℝ} (hq : (zBar, xzBar) ∈ feasibleInputSpace μ) :
    IAllMax μ zBar xzBar = -IAllMin μ (-zBar) xzBar := by
  have _ := hμ.isProbabilityMeasure
  have hq' : (-zBar, xzBar) ∈ feasibleInputSpace μ :=
    (feasibleInputSpace_neg_iff hμ).mpr hq
  have hpMax_f := pMaxAll_isFeasibleFor hμ hq
  have hpMin_f := pMinAll_isFeasibleFor hμ hq'
  have hr1 : IsFeasibleFor μ allDesigns (-zBar) xzBar (reflectDesign (pMaxAll μ zBar xzBar)) :=
    isFeasibleFor_iff.mpr ⟨reflectDesign_mem_allDesigns hpMax_f.mem,
      by rw [ez_reflectDesign hpMax_f.mem, hpMax_f.ez_eq],
      by rw [exz_reflectDesign hμ hpMax_f.mem, hpMax_f.exz_eq]⟩
  have hr2 : IsFeasibleFor μ allDesigns zBar xzBar (reflectDesign (pMinAll μ (-zBar) xzBar)) :=
    isFeasibleFor_iff.mpr ⟨reflectDesign_mem_allDesigns hpMin_f.mem,
      by rw [ez_reflectDesign hpMin_f.mem, hpMin_f.ez_eq, neg_neg],
      by rw [exz_reflectDesign hμ hpMin_f.mem, hpMin_f.exz_eq]⟩
  have hle1 : IAllMin μ (-zBar) xzBar ≤ -IAllMax μ zBar xzBar := by
    rw [IAllMin_def, IAllMax_def, ← ex2z_reflectDesign hμ hpMax_f.mem]
    exact pMinAll_isMin hμ hq' hr1
  have hle2 : -IAllMin μ (-zBar) xzBar ≤ IAllMax μ zBar xzBar := by
    rw [IAllMin_def, IAllMax_def, ← ex2z_reflectDesign hμ hpMin_f.mem]
    exact pMaxAll_isMax hμ hq hr2
  linarith

private lemma integral_Ioo_sq_le_half_of_sub_nonneg {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) {b₁ b₂ : ℝ} (hb₁₂ : b₁ ≤ b₂)
    (hcdf : cdf μ b₂ - cdf μ b₁ < 1 / 2) :
    ∫ x in Ioo b₁ b₂, x ^ 2 ∂μ ≤ (∫ x, x ^ 2 ∂μ) / 2 := by
  have _ := h.isProbabilityMeasure
  have _ := h.noAtoms
  have _ := h.isNegInvariant
  have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2) μ := h.isCenteredFiniteVar.integrable_sq
  have hle_half_of_neg_le : ∀ {c₁ c₂ : ℝ}, c₁ ≤ c₂ → cdf μ c₂ - cdf μ c₁ < 1 / 2 →
      c₁ < 0 → 0 < c₂ → -c₁ ≤ c₂ →
      ∫ x in Ioo c₁ c₂, x ^ 2 ∂μ ≤ (∫ x, x ^ 2 ∂μ) / 2 := by
    intro c₁ c₂ hc₁₂ hcdf_c hc₁ hc₂ hsym
    have hunion : Ioo c₁ c₂ = Ioo c₁ 0 ∪ Ico 0 c₂ := by
      ext x; simp only [mem_Ioo, mem_union, mem_Ico]
      exact ⟨fun ⟨h1, h2⟩ ↦ (lt_or_ge x 0).imp (fun h0 ↦ ⟨h1, h0⟩) (fun h0 ↦ ⟨h0, h2⟩),
        fun h ↦ h.elim (fun ⟨h1, h0⟩ ↦ ⟨h1, h0.trans hc₂⟩) (fun ⟨h0, h2⟩ ↦ ⟨hc₁.trans_le h0, h2⟩)⟩
    have hdisj : Disjoint (Ioo c₁ 0) (Ico 0 c₂) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.2 h2.1
    have hsplit : ∫ x in Ioo c₁ c₂, x ^ 2 ∂μ =
        (∫ x in Ioo c₁ 0, x ^ 2 ∂μ) + ∫ x in Ico 0 c₂, x ^ 2 ∂μ := by
      rw [hunion, setIntegral_union hdisj measurableSet_Ico hsq_int.integrableOn
        hsq_int.integrableOn]
    have hcdf0 : cdf μ 0 = 1 / 2 := h.cdf_zero
    have hc1_le : cdf μ c₁ ≤ 1 / 2 := hcdf0 ▸ monotone_cdf μ hc₁.le
    have hc2_ge : 1 / 2 ≤ cdf μ c₂ := hcdf0 ▸ monotone_cdf μ hc₂.le
    have hc2_lt1 : cdf μ c₂ < 1 := by linarith
    let u : ℝ := cdf μ c₂ + (1 / 2 - cdf μ c₁)
    have hu_mem : u ∈ Ioo (0 : ℝ) 1 := by
      dsimp [u]
      exact ⟨by linarith [cdf_nonneg μ c₁], by linarith⟩
    let d : ℝ := μ.quantile u
    have hd_mem : d ∈ I := h.quantile_mem hu_mem
    have hc2_mem : c₂ ∈ I := h.mem_iff_cdf_mem_Ioo.mpr ⟨by linarith, hc2_lt1⟩
    have hcdf_d : cdf μ d = u := Measure.cdf_quantile μ h.continuous_cdf hu_mem.1 hu_mem.2
    have hle_cd : c₂ ≤ d := by
      by_contra! hlt
      have := h.strictMonoOn_cdf hd_mem hc2_mem hlt
      have : cdf μ c₂ ≤ u := by dsimp [u]; linarith
      linarith
    have hleft_bd : ∫ x in Ioo c₁ 0, x ^ 2 ∂μ ≤ c₂ ^ 2 * (1 / 2 - cdf μ c₁) := by
      have h1 : ∫ x in Ioo c₁ 0, x ^ 2 ∂μ ≤ ∫ _x in Ioo c₁ 0, c₂ ^ 2 ∂μ := by
        refine setIntegral_mono_on hsq_int.integrableOn integrableOn_const measurableSet_Ioo
          fun x hx ↦ ?_
        have hx_abs : |x| ≤ c₂ := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
        nlinarith [abs_nonneg x, sq_abs x]
      have hmeas : μ.real (Ioo c₁ 0) = 1 / 2 - cdf μ c₁ := by
        rw [measureReal_congr Ioo_ae_eq_Ioc, Measure.measureReal_Ioc_eq_cdf_sub μ hc₁.le, hcdf0]
      simpa [setIntegral_const, smul_eq_mul, mul_comm, hmeas] using h1
    have hright_bd : c₂ ^ 2 * (1 / 2 - cdf μ c₁) ≤ ∫ x in Ico c₂ d, x ^ 2 ∂μ := by
      have h1 : ∫ _x in Ico c₂ d, c₂ ^ 2 ∂μ ≤ ∫ x in Ico c₂ d, x ^ 2 ∂μ :=
        setIntegral_mono_on integrableOn_const hsq_int.integrableOn measurableSet_Ico
          fun x hx ↦ by nlinarith [hc₂.le, hx.1]
      have hmeas : μ.real (Ico c₂ d) = 1 / 2 - cdf μ c₁ := by
        rw [measureReal_congr Ico_ae_eq_Ioc, Measure.measureReal_Ioc_eq_cdf_sub μ hle_cd, hcdf_d]
        dsimp [u]; ring
      simpa [setIntegral_const, smul_eq_mul, mul_comm, hmeas] using h1
    have hunion2 : Ico 0 c₂ ∪ Ico c₂ d = Ico 0 d := Ico_union_Ico_eq_Ico hc₂.le hle_cd
    have hdisj2 : Disjoint (Ico 0 c₂) (Ico c₂ d) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.2 h2.1
    have hcombine : (∫ x in Ico 0 c₂, x ^ 2 ∂μ) + ∫ x in Ico c₂ d, x ^ 2 ∂μ =
        ∫ x in Ico 0 d, x ^ 2 ∂μ := by
      rw [← hunion2, setIntegral_union hdisj2 measurableSet_Ico hsq_int.integrableOn
        hsq_int.integrableOn]
    have hsub_ici : ∫ x in Ico 0 d, x ^ 2 ∂μ ≤ ∫ x in Ici 0, x ^ 2 ∂μ :=
      setIntegral_mono_set hsq_int.integrableOn (ae_of_all _ fun _ ↦ sq_nonneg _)
        (Eventually.of_forall Ico_subset_Ici_self)
    rw [integral_Ici_zero_sq hsq_int] at hsub_ici
    linarith
  rcases le_or_gt b₂ 0 with hb2 | hb2
  · have hle : ∫ x in Ioo b₁ b₂, x ^ 2 ∂μ ≤ ∫ x in Iic 0, x ^ 2 ∂μ :=
      setIntegral_mono_set hsq_int.integrableOn (ae_of_all _ fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun _ hx ↦ hx.2.le.trans hb2)
    rwa [integral_Iic_zero_sq hsq_int] at hle
  rcases le_or_gt 0 b₁ with hb1 | hb1
  · have hle : ∫ x in Ioo b₁ b₂, x ^ 2 ∂μ ≤ ∫ x in Ici 0, x ^ 2 ∂μ :=
      setIntegral_mono_set hsq_int.integrableOn (ae_of_all _ fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun _ hx ↦ hb1.trans hx.1.le)
    rwa [integral_Ici_zero_sq hsq_int] at hle
  rcases le_or_gt (-b₁) b₂ with hsym | hsym
  · exact hle_half_of_neg_le hb₁₂ hcdf hb1 hb2 hsym
  · have hpre : Neg.neg ⁻¹' Ioo b₁ b₂ = Ioo (-b₂) (-b₁) := by
      ext x; simp only [mem_preimage, mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
    have heq : ∫ x in Ioo b₁ b₂, x ^ 2 ∂μ = ∫ x in Ioo (-b₂) (-b₁), x ^ 2 ∂μ := by
      rw [setIntegral_neg_eq_preimage _ measurableSet_Ioo (by fun_prop), hpre]
      exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by ring
    have hcdf_neg : cdf μ (-b₁) - cdf μ (-b₂) < 1 / 2 := by
      rw [h.cdf_neg, h.cdf_neg]; linarith
    rw [heq]
    exact hle_half_of_neg_le (by linarith) hcdf_neg (by linarith) (by linarith) (by linarith)

/-- Repaired Claim 1 (`\label{claim:p_opt_min}`, `rev2.tex:2404-2406`): for symmetric positive
density `μ`, feasible `(zBar, xzBar)` with `zBar < 0`, `IAllMin μ zBar xzBar ≤ 0 ≤ aStar zBar
xzBar`, with `0 < aStar zBar xzBar` whenever `0 < xzBar`. -/
theorem IAllMin_nonpos_of_zBar_neg {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) {zBar xzBar : ℝ}
    (hq : (zBar, xzBar) ∈ feasibleInputSpace μ) (hz : zBar < 0) :
    IAllMin μ zBar xzBar ≤ 0 ∧ 0 ≤ aStar zBar xzBar ∧ (0 < xzBar → 0 < aStar zBar xzBar) := by
  have _ := h.isProbabilityMeasure
  have _ := h.noAtoms
  have _ := h.isNegInvariant
  have hμ := h.isCenteredFiniteVar
  obtain ⟨hz1, hz2, hxz0, hxz_max⟩ := mem_feasibleInputSpace_iff.mp hq
  have h1z : 0 < 1 - zBar ^ 2 := by nlinarith
  have ha_nn : 0 ≤ aStar zBar xzBar := by
    rw [aStar_def]
    exact div_nonneg (by nlinarith [sq_nonneg xzBar]) h1z.le
  have ha_pos : 0 < xzBar → 0 < aStar zBar xzBar := fun hxz ↦ by
    rw [aStar_def]
    exact div_pos (mul_pos (neg_pos.mpr hz) (sq_pos_of_pos hxz) |> fun hh ↦ by linarith) h1z
  refine ⟨?_, ha_nn, ha_pos⟩
  let p := pMinAll μ zBar xzBar
  have hp_feas : IsFeasibleFor μ allDesigns zBar xzBar p := pMinAll_isFeasibleFor hμ hq
  have hint_sq_le : ∫ x, x ^ 2 * p x ∂μ ≤ (∫ x, x ^ 2 ∂μ) / 2 := by
    rcases eq_or_lt_of_le hxz_max with h_eq | h_lt
    · have hae_gen : p =ᵐ[μ] genRdd μ zBar :=
        (exz_le_exzMax hμ ⟨hz1.le, hz2.le⟩ hp_feas.mem hp_feas.ez_eq).2.mp
          (hp_feas.exz_eq.trans h_eq)
      have hae_two := genRdd_ae_eq_twoLevelDesign_of_noAtoms (μ := μ) ⟨hz1, hz2⟩
      set t := μ.quantile ((1 - zBar) / 2)
      have ht_mem : (1 - zBar) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have ht_pos : 0 < t := by
        rw [← h.quantile_half]
        exact h.strictMonoOn_quantile (by norm_num) ht_mem (by linarith)
      have hp_ae_ind : p =ᵐ[μ] (Ioi t).indicator (1 : ℝ → ℝ) := by
        have hne : ∀ᵐ x ∂μ, x ≠ t := by rw [ae_iff]; simp [measure_singleton t]
        filter_upwards [hae_gen, hae_two, hne] with x hx1 hx2 hxt
        rw [hx1, hx2, twoLevelDesign_coe]
        rcases lt_or_gt_of_ne hxt with hlt' | hgt'
        · rw [ite_eq_left hlt', indicator_of_notMem]
          exact not_lt.mpr hlt'.le
        · rw [ite_eq_right hgt'.not_gt, indicator_of_mem hgt']; rfl
      have heq : ∫ x, x ^ 2 * p x ∂μ = ∫ x in Ioi t, x ^ 2 ∂μ := by
        rw [← integral_indicator measurableSet_Ioi]
        refine integral_congr_ae ?_
        filter_upwards [hp_ae_ind] with x hx
        rw [hx]; by_cases hmem : x ∈ Ioi t <;> simp [hmem]
      have hle : ∫ x in Ioi t, x ^ 2 ∂μ ≤ ∫ x in Ioi 0, x ^ 2 ∂μ :=
        setIntegral_mono_set hμ.integrable_sq.integrableOn (ae_of_all _ fun _ ↦ sq_nonneg _)
          (Eventually.of_forall (Ioi_subset_Ioi ht_pos.le))
      rw [integral_Ioi_zero_sq hμ.integrable_sq] at hle
      linarith
    · obtain ⟨b₁, b₂, hb₁₂, hae⟩ := pMinAll_finite_roots hμ hq h_lt
      have hne : ∀ᵐ x ∂μ, x ≠ b₁ ∧ x ≠ b₂ := by
        have h1 : ∀ᵐ x ∂μ, x ≠ b₁ := by rw [ae_iff]; simp [measure_singleton b₁]
        have h2 : ∀ᵐ x ∂μ, x ≠ b₂ := by rw [ae_iff]; simp [measure_singleton b₂]
        filter_upwards [h1, h2] with x hx1 hx2; exact ⟨hx1, hx2⟩
      have hp_ind : p =ᵐ[μ] (Ioo b₁ b₂).indicator (1 : ℝ → ℝ) := by
        filter_upwards [hae, hne] with x ⟨h1, h0⟩ ⟨hb1, hb2⟩
        dsimp only [p]
        rcases lt_trichotomy x b₁ with hlt1 | rfl | hgt1
        · rw [h0 (Or.inl hlt1), indicator_of_notMem]
          exact fun hmem ↦ hlt1.not_ge hmem.1.le
        · exact absurd rfl hb1
        · rcases lt_trichotomy x b₂ with hlt2 | rfl | hgt2
          · rw [h1 ⟨hgt1, hlt2⟩, indicator_of_mem (s := Ioo b₁ b₂) ⟨hgt1, hlt2⟩]; rfl
          · exact absurd rfl hb2
          · rw [h0 (Or.inr hgt2), indicator_of_notMem]
            exact fun hmem ↦ hgt2.not_ge hmem.2.le
      have hprob : ∫ x, p x ∂μ = cdf μ b₂ - cdf μ b₁ := by
        rw [integral_congr_ae hp_ind, integral_indicator_one measurableSet_Ioo,
          measureReal_congr Ioo_ae_eq_Ioc, Measure.measureReal_Ioc_eq_cdf_sub μ hb₁₂]
      have hcdf_lt : cdf μ b₂ - cdf μ b₁ < 1 / 2 := by
        have hez := hp_feas.ez_eq
        rw [ez_def, hprob] at hez; linarith
      have hx2_eq : ∫ x, x ^ 2 * p x ∂μ = ∫ x in Ioo b₁ b₂, x ^ 2 ∂μ := by
        rw [← integral_indicator measurableSet_Ioo]
        refine integral_congr_ae ?_
        filter_upwards [hp_ind] with x hx
        rw [hx]; by_cases hmem : x ∈ Ioo b₁ b₂ <;> simp [hmem]
      rw [hx2_eq]
      exact integral_Ioo_sq_le_half_of_sub_nonneg h hb₁₂ hcdf_lt
  rw [IAllMin_def, ex2z_def]
  change 2 * ∫ x, x ^ 2 * p x ∂μ - ∫ x, x ^ 2 ∂μ ≤ 0
  linarith

/-- Repaired Claim 2 (`\label{claim:p_opt_max}`, `rev2.tex:2407-2409`): for symmetric positive
density `μ`, feasible `(zBar, xzBar)` with `0 < zBar`, `0 ≤ IAllMax μ zBar xzBar` and `aStar zBar
xzBar ≤ 0`, with `aStar zBar xzBar < 0` whenever `0 < xzBar`. -/
theorem IAllMax_nonneg_of_zBar_pos {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) {zBar xzBar : ℝ}
    (hq : (zBar, xzBar) ∈ feasibleInputSpace μ) (hz : 0 < zBar) :
    0 ≤ IAllMax μ zBar xzBar ∧ aStar zBar xzBar ≤ 0 ∧ (0 < xzBar → aStar zBar xzBar < 0) := by
  have _ := h.isNegInvariant
  have hμ := h.isCenteredFiniteVar
  have hq' : (-zBar, xzBar) ∈ feasibleInputSpace μ := (feasibleInputSpace_neg_iff hμ).mpr hq
  obtain ⟨hmin, ha_nn, ha_pos⟩ := IAllMin_nonpos_of_zBar_neg h hq' (by linarith)
  rw [IAllMax_eq_neg_IAllMin hμ hq]
  have ha_eq : aStar zBar xzBar = -aStar (-zBar) xzBar := by rw [aStar_def, aStar_def]; ring
  rw [ha_eq]
  exact ⟨by linarith, by linarith, fun hxz ↦ by linarith [ha_pos hxz]⟩

end Claims1And2

/-! ### 3. Monotonicity of Optimal Efficiency (Theorem 3) -/

section Theorem3

private lemma detMOfMoments_neg_zBar (v zBar xzBar a : ℝ) :
    detMOfMoments v (-zBar) xzBar (-a) = detMOfMoments v zBar xzBar a := by
  rw [detMOfMoments_def, detMOfMoments_def]; ring

private lemma effOfMoments_neg_zBar (v zBar xzBar a : ℝ) :
    effOfMoments v (-zBar) xzBar (-a) = effOfMoments v zBar xzBar a := by
  rw [effOfMoments_def, effOfMoments_def, detMOfMoments_neg_zBar]; ring

private lemma optX2ZEff_neg_bounds (zBar xzBar m M : ℝ) (hle : m ≤ M) :
    optX2ZEff (-zBar) xzBar (-M) (-m) = -optX2ZEff zBar xzBar m M := by
  rw [optX2ZEff_def, optX2ZEff_def,
    show aStar (-zBar) xzBar = -aStar zBar xzBar by rw [aStar_def, aStar_def]; ring]
  dsimp only
  split_ifs <;> linarith

/-- Symmetry of optimal unconstrained efficiency under `zBar ↦ -zBar` for negation-invariant
running-variable laws. -/
theorem optEffAll_neg_zBar {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ) [μ.IsNegInvariant]
    {zBar xzBar : ℝ} (hq : (zBar, xzBar) ∈ feasibleInputSpace μ) :
    optEffAll μ (-zBar) xzBar = optEffAll μ zBar xzBar := by
  have hq' : (-zBar, xzBar) ∈ feasibleInputSpace μ := (feasibleInputSpace_neg_iff hμ).mpr hq
  have hmin : IAllMin μ (-zBar) xzBar = -IAllMax μ zBar xzBar := by
    rw [IAllMax_eq_neg_IAllMin hμ hq]; ring
  rw [optEffAll_def, optEffAll_def, IAllMax_eq_neg_IAllMin hμ hq', neg_neg, hmin,
    optX2ZEff_neg_bounds zBar xzBar _ _ (IAllMin_le_IAllMax hμ hq), effOfMoments_neg_zBar]

private lemma tendsto_integral_Ici_id_quantile_nhdsLT_one {μ : Measure ℝ} {f : ℝ → ℝ}
    {I : Set ℝ} (h : IsSymmetricPositiveDensity μ f I) :
    Tendsto (fun u ↦ ∫ x in Ici (μ.quantile u), x ∂μ) (𝓝[<] 1) (𝓝 0) := by
  have _ := h.isProbabilityMeasure
  have _ := h.noAtoms
  have hid : Integrable (fun x : ℝ ↦ x) μ := h.isCenteredFiniteVar.integrable_id
  by_cases hb : BddAbove I
  · have hq := h.tendsto_quantile_nhdsLT_one_of_bddAbove hb
    have hcont : Continuous (fun t : ℝ ↦ ∫ x in Ici t, x ∂μ) := continuous_integral_Ici hid
    have hlim := (hcont.tendsto (sSup I)).comp hq
    have hsub : Ioi (sSup I) ⊆ Iᶜ := fun _ hx hy ↦ not_le_of_gt hx (le_csSup hb hy)
    have h0 : ∫ x in Ici (sSup I), x ∂μ = 0 := by
      rw [integral_Ici_eq_integral_Ioi,
        Measure.restrict_zero_set (measure_mono_null hsub h.measure_compl), integral_zero_measure]
    simpa only [Function.comp_def, h0] using hlim
  · have hq := h.tendsto_quantile_nhdsLT_one_of_not_bddAbove hb
    have hid0 : ∫ x : ℝ, x ∂μ = 0 := h.isCenteredFiniteVar.integral_id_eq_zero
    have hrew : (fun t : ℝ ↦ ∫ x in Ici t, x ∂μ) = fun t ↦ -(∫ x in Iic t, x ∂μ) := by
      ext t
      have hsum :=
        intervalIntegral.integral_Iic_add_Ioi (b := t) hid.integrableOn hid.integrableOn
      rw [hid0] at hsum; rw [integral_Ici_eq_integral_Ioi]; linarith
    have ht : Tendsto (fun t : ℝ ↦ -(∫ x in Iic t, x ∂μ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ ∫ x in Iic t, x ∂μ) atTop (𝓝 0) := by
        simpa only [hid0] using tendsto_integral_Iic_atTop hid
      simpa only [neg_zero] using h1.neg
    simpa only [Function.comp_def, ← hrew] using ht.comp hq

private lemma tendsto_integral_Iio_quantile_nhdsGT_zero {μ : Measure ℝ} {f : ℝ → ℝ}
    {I : Set ℝ} (h : IsSymmetricPositiveDensity μ f I) {g : ℝ → ℝ} (hg : Integrable g μ) :
    Tendsto (fun u ↦ ∫ x in Iio (μ.quantile u), g x ∂μ) (𝓝[>] 0) (𝓝 0) := by
  have _ := h.isProbabilityMeasure
  have _ := h.noAtoms
  by_cases hb : BddAbove I
  · have hq := h.tendsto_quantile_nhdsGT_zero_of_bddAbove hb
    have hI := h.eq_Ioo_of_bddAbove hb
    have hsub : Iio (-sSup I) ⊆ Iᶜ := fun _ hx hy ↦ by rw [hI] at hy; exact not_lt_of_ge hx.le hy.1
    have h0 : ∫ x in Iio (-sSup I), g x ∂μ = 0 := by
      rw [Measure.restrict_zero_set (measure_mono_null hsub h.measure_compl), integral_zero_measure]
    simpa only [Function.comp_def, h0] using
      ((continuous_integral_Iio hg).tendsto (-sSup I)).comp hq
  · have hrew : (fun t : ℝ ↦ ∫ x in Iio t, g x ∂μ) = fun t ↦ ∫ x in Iic t, g x ∂μ :=
      funext fun t ↦ integral_Iio_eq_integral_Iic g t
    simpa only [Function.comp_def, ← hrew] using
      (tendsto_integral_Iic_atBot hg).comp (h.tendsto_quantile_nhdsGT_zero_of_not_bddAbove hb)

private lemma genRdd_exz_and_ex2z {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) {zBar : ℝ} (hz : zBar ∈ Ioo (-1 : ℝ) 1) :
    let t₀ := μ.quantile ((1 - zBar) / 2)
    exzMax μ zBar = 2 * ∫ x in Ioi t₀, x ∂μ ∧
      IAllMax μ zBar (exzMax μ zBar) = 2 * ∫ x in Ioi t₀, x ^ 2 ∂μ - ∫ x, x ^ 2 ∂μ := by
  have _ := h.isProbabilityMeasure; have _ := h.noAtoms; have hμ := h.isCenteredFiniteVar
  set t₀ := μ.quantile ((1 - zBar) / 2)
  have hae_two := genRdd_ae_eq_twoLevelDesign_of_noAtoms (μ := μ) hz
  have hne : ∀ᵐ x ∂μ, x ≠ t₀ := by rw [ae_iff]; simp [measure_singleton t₀]
  have hae_ind : genRdd μ zBar =ᵐ[μ] (Ioi t₀).indicator (1 : ℝ → ℝ) := by
    filter_upwards [hae_two, hne] with x hx1 hxt
    rw [hx1, twoLevelDesign_coe]
    rcases lt_or_gt_of_ne hxt with hlt | hgt
    · rw [ite_eq_left hlt, indicator_of_notMem (not_lt.mpr hlt.le)]
    · rw [ite_eq_right hgt.not_gt, indicator_of_mem hgt]; rfl
  have hexz_eq : exzMax μ zBar = 2 * ∫ x in Ioi t₀, x ∂μ := by
    rw [exzMax_def, exz_eq_two_mul_integral hμ, ← integral_indicator measurableSet_Ioi]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [hae_ind] with x hx; rw [hx]; by_cases hm : x ∈ Ioi t₀ <;> simp [hm]
  have hq : (zBar, exzMax μ zBar) ∈ feasibleInputSpace μ := mem_feasibleInputSpace_iff.mpr
    ⟨hz.1, hz.2, (exzMin_lt_zero_lt_exzMax hμ hz).2.le, le_rfl⟩
  have hpMax_f := pMaxAll_isFeasibleFor hμ hq
  have hpMax_ae : pMaxAll μ zBar (exzMax μ zBar) =ᵐ[μ] genRdd μ zBar :=
    (exz_le_exzMax hμ ⟨hz.1.le, hz.2.le⟩ hpMax_f.mem hpMax_f.ez_eq).2.mp hpMax_f.exz_eq
  have hex2z_eq : IAllMax μ zBar (exzMax μ zBar) =
      2 * ∫ x in Ioi t₀, x ^ 2 ∂μ - ∫ x, x ^ 2 ∂μ := by
    rw [IAllMax_def, ex2z_ae_eq hpMax_ae, ex2z_def, ← integral_indicator measurableSet_Ioi]
    congr 1; congr 1; refine integral_congr_ae ?_
    filter_upwards [hae_ind] with x hx; rw [hx]; by_cases hm : x ∈ Ioi t₀ <;> simp [hm]
  exact ⟨hexz_eq, hex2z_eq⟩

/-- Exact formula for `optEffAll μ 0 xz` (`rev2.tex:2382-2401`). -/
theorem optEffAll_eq_of_zBar_zero {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) {xz : ℝ} (hxz : xz ∈ Icc 0 (exzMax μ 0)) :
    optEffAll μ 0 xz = ∫ x, x ^ 2 ∂μ - xz ^ 2 := by
  have _ := h.isProbabilityMeasure; have _ := h.noAtoms
  have _ := h.isNegInvariant; have hμ := h.isCenteredFiniteVar
  have hq : (0, xz) ∈ feasibleInputSpace μ :=
    mem_feasibleInputSpace_iff.mpr ⟨by norm_num, by norm_num, hxz.1, hxz.2⟩
  have hm11 : 0 < 1 - (0 : ℝ) ^ 2 - xz ^ 2 / (∫ x, x ^ 2 ∂μ) := schurM_00_pos_of_noAtoms hμ hq
  have hzero_mem : (0 : ℝ) ∈ attainableX2Z μ allDesigns 0 xz := by
    rcases eq_or_lt_of_le hxz.1 with rfl | hxz_pos
    · refine mem_attainableX2Z_iff.mpr ⟨fun _ ↦ 1 / 2, isFeasibleFor_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩
      · exact mem_allDesigns_iff.mpr (isRandomizedTest_const ⟨by norm_num, by norm_num⟩)
      · rw [ez_const]; norm_num
      · rw [exz_eq_two_mul_integral hμ,
          show (fun x : ℝ ↦ x * (1 / 2 : ℝ)) = fun x ↦ (1 / 2 : ℝ) * x by ext x; ring,
          integral_const_mul, hμ.integral_id_eq_zero]; ring
      · rw [ex2z_def,
          show (fun x : ℝ ↦ x ^ 2 * (1 / 2 : ℝ)) = fun x ↦ (1 / 2 : ℝ) * x ^ 2 by ext x; ring,
          integral_const_mul]; ring
    · rcases eq_or_lt_of_le hxz.2 with hxz_eq | hxz_lt
      · subst hxz_eq
        refine mem_attainableX2Z_iff.mpr ⟨genRdd μ 0, isFeasibleFor_iff.mpr
          ⟨mem_allDesigns_iff.mpr (genRdd_isRandomizedTest μ 0),
            ez_genRdd μ ⟨by norm_num, by norm_num⟩, by rw [exzMax_def]⟩, ?_⟩
        have hae := genRdd_ae_eq_twoLevelDesign_of_noAtoms (μ := μ)
          (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1)
        rw [show (1 - (0 : ℝ)) / 2 = 1 / 2 by norm_num, h.quantile_half] at hae
        have hne : ∀ᵐ x ∂μ, x ≠ (0 : ℝ) := by rw [ae_iff]; simp [measure_singleton (0 : ℝ)]
        have hind : genRdd μ 0 =ᵐ[μ] (Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) := by
          filter_upwards [hae, hne] with x hx h0
          rw [hx, twoLevelDesign_coe]
          rcases lt_or_gt_of_ne h0 with hl | hg
          · rw [ite_eq_left hl, indicator_of_notMem (not_lt.mpr hl.le)]
          · rw [ite_eq_right hg.not_gt, indicator_of_mem hg]; rfl
        have heq : ∫ x, x ^ 2 * genRdd μ 0 x ∂μ = ∫ x in Ioi 0, x ^ 2 ∂μ := by
          rw [← integral_indicator measurableSet_Ioi]
          refine integral_congr_ae ?_
          filter_upwards [hind] with x hx; rw [hx]; by_cases hm : x ∈ Ioi (0 : ℝ) <;> simp [hm]
        rw [ex2z_def, heq, integral_Ioi_zero_sq hμ.integrable_sq]; ring
      · let p3 : ℝ → ℝ → ℝ := threeLevelQuantileTieBreaker μ 0
        let φ : ℝ → ℝ := fun Δ ↦ 2 * ∫ x in Ici (μ.quantile (1 / 2 + Δ)), x ∂μ
        have hq_ab : ∀ Δ ∈ Ico (0 : ℝ) (1 / 2),
            μ.quantile ((1 - (0 : ℝ)) / 2 - Δ) = -μ.quantile (1 / 2 + Δ) ∧
              μ.quantile ((1 - (0 : ℝ)) / 2 + Δ) = μ.quantile (1 / 2 + Δ) := fun Δ hΔ ↦
          ⟨by rw [show (1 - (0 : ℝ)) / 2 - Δ = 1 - (1 / 2 + Δ) by ring]
              exact h.quantile_one_sub ⟨by linarith [hΔ.1], by linarith [hΔ.2]⟩,
            by congr 1; ring⟩
        have hp3_sym : ∀ Δ ∈ Ico (0 : ℝ) (1 / 2), reflectDesign (p3 Δ) =ᵐ[μ] p3 Δ := fun Δ hΔ ↦ by
          obtain ⟨ha_eq, hb_eq⟩ := hq_ab Δ hΔ
          set b := μ.quantile (1 / 2 + Δ)
          have hb_nn : 0 ≤ b := h.quantile_half ▸ h.strictMonoOn_quantile.monotoneOn
            (by norm_num) ⟨by linarith [hΔ.1], by linarith [hΔ.2]⟩ (by linarith [hΔ.1])
          have hne : ∀ᵐ x ∂μ, x ≠ -b ∧ x ≠ b := by
            have h1 : ∀ᵐ x ∂μ, x ≠ -b := by rw [ae_iff]; simp [measure_singleton (-b)]
            have h2 : ∀ᵐ x ∂μ, x ≠ b := by rw [ae_iff]; simp [measure_singleton b]
            filter_upwards [h1, h2] with x h1 h2; exact ⟨h1, h2⟩
          filter_upwards [hne] with x ⟨hx1, hx2⟩
          dsimp only [reflectDesign, p3]
          rw [threeLevelQuantileTieBreaker_apply, threeLevelQuantileTieBreaker_apply, ha_eq, hb_eq]
          change 1 - (if b ≤ -x then (1 : ℝ) else if -b < -x then 1 / 2 else 0) =
            if b ≤ x then 1 else if -b < x then 1 / 2 else 0
          rcases lt_or_gt_of_ne hx1 with hlt1 | hgt1 <;>
            rcases lt_or_gt_of_ne hx2 with hlt2 | hgt2
          · rw [ite_eq_left (by linarith : b ≤ -x), ite_eq_right hlt2.not_ge,
              ite_eq_right hlt1.not_gt]; norm_num
          · linarith
          · rw [ite_eq_right (by linarith : ¬ b ≤ -x), ite_eq_left (by linarith : -b < -x),
              ite_eq_right hlt2.not_ge, ite_eq_left hgt1]; norm_num
          · rw [ite_eq_right (by linarith : ¬ b ≤ -x), ite_eq_right (by linarith : ¬ -b < -x),
              ite_eq_left hgt2.le]; norm_num
        have hp3_mem : ∀ Δ, p3 Δ ∈ allDesigns := fun Δ ↦ mem_allDesigns_iff.mpr
          (isMonotoneRandomizedTest_threeLevelQuantileTieBreaker μ 0 Δ).isRandomizedTest
        have hp3_ez : ∀ Δ ∈ Ico (0 : ℝ) (1 / 2), ez μ (p3 Δ) = 0 := fun Δ hΔ ↦ by
          have heq := ez_ae_eq (hp3_sym Δ hΔ); rw [ez_reflectDesign (hp3_mem Δ)] at heq; linarith
        have hp3_ex2z : ∀ Δ ∈ Ico (0 : ℝ) (1 / 2), ex2z μ (p3 Δ) = 0 := fun Δ hΔ ↦ by
          have heq := ex2z_ae_eq (hp3_sym Δ hΔ)
          rw [ex2z_reflectDesign hμ (hp3_mem Δ)] at heq; linarith
        have hp3_exz : ∀ Δ ∈ Ico (0 : ℝ) (1 / 2), exz μ (p3 Δ) = φ Δ := fun Δ hΔ ↦ by
          obtain ⟨ha_eq, hb_eq⟩ := hq_ab Δ hΔ
          set b := μ.quantile (1 / 2 + Δ)
          have hsym_int : ∫ x in Ioo (-b) b, x ∂μ = 0 := by
            have hpre : Neg.neg ⁻¹' Ioo (-b) b = Ioo (-b) b := by
              ext x; simp only [mem_preimage, mem_Ioo]
              constructor <;> intro hh <;> constructor <;> linarith
            have heq : ∫ x in Ioo (-b) b, x ∂μ = -(∫ x in Ioo (-b) b, x ∂μ) := by
              conv_lhs => rw [setIntegral_neg_eq_preimage _ measurableSet_Ioo (by fun_prop), hpre]
              rw [integral_neg]
            linarith
          have hp_eq : (fun x : ℝ ↦ x * p3 Δ x) =
              fun x ↦ (0.5 : ℝ) * (Ioo (-b) b).indicator (fun y : ℝ ↦ y) x +
                (Ici b).indicator (fun y : ℝ ↦ y) x := by
            ext x; dsimp only [p3]
            rw [threeLevelQuantileTieBreaker_eq_indicator, ha_eq, hb_eq]
            by_cases h1 : x ∈ Ioo (-b) b <;> by_cases h2 : x ∈ Ici b
            · exact absurd (h1.2.trans_le h2) (lt_irrefl x)
            · simp [h1, h2]; ring
            · simp [h1, h2]
            · simp [h1, h2]
          have hi1 : Integrable (fun x ↦ (0.5 : ℝ) * (Ioo (-b) b).indicator (fun y : ℝ ↦ y) x) μ :=
            ((hμ.integrable_id : Integrable (fun y : ℝ ↦ y) μ).indicator
              measurableSet_Ioo).const_mul _
          have hi2 : Integrable ((Ici b).indicator (fun y : ℝ ↦ y)) μ :=
            (hμ.integrable_id : Integrable (fun y : ℝ ↦ y) μ).indicator measurableSet_Ici
          rw [exz_eq_two_mul_integral hμ, hp_eq, integral_add hi1 hi2, integral_const_mul,
            integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ici,
            hsym_int, mul_zero, zero_add]
        have hφ_cont : ContinuousOn φ (Ico 0 (1 / 2)) := by
          have h1 : ContinuousOn (fun Δ : ℝ ↦ μ.quantile (1 / 2 + Δ)) (Ico 0 (1 / 2)) :=
            h.continuousOn_quantile.comp (continuous_const.add continuous_id).continuousOn
              fun Δ hΔ ↦ ⟨by linarith [hΔ.1], by linarith [hΔ.2]⟩
          exact continuousOn_const.mul ((continuous_integral_Ici hμ.integrable_id).continuousOn.comp
            h1 fun _ _ ↦ mem_univ _)
        have hφ_0 : φ 0 = exzMax μ 0 := by
          dsimp [φ]; rw [add_zero]
          have hgen := (genRdd_exz_and_ex2z h (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1)).1
          rw [show (1 - (0 : ℝ)) / 2 = 1 / 2 by norm_num] at hgen
          rw [hgen, integral_Ici_eq_integral_Ioi]
        have hφ_lim : Tendsto φ (𝓝[<] (1 / 2)) (𝓝 0) := by
          have hadd : Tendsto (fun Δ : ℝ ↦ 1 / 2 + Δ) (𝓝[<] (1 / 2)) (𝓝 1) :=
            ((continuousAt_const.add continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds).trans_eq
              (by norm_num)
          have hmap : Tendsto (fun Δ : ℝ ↦ 1 / 2 + Δ) (𝓝[<] (1 / 2)) (𝓝[<] 1) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hadd
              (eventually_nhdsWithin_of_forall fun Δ (hΔ : Δ < 1 / 2) ↦ by
                change 1 / 2 + Δ < 1; linarith)
          simpa only [Function.comp_def, mul_zero] using
            ((tendsto_integral_Ici_id_quantile_nhdsLT_one h).comp hmap).const_mul 2
        obtain ⟨Δ₁, hΔ₁_lt, hΔ₁_mem⟩ :=
          ((hφ_lim.eventually (eventually_lt_nhds hxz_pos)).and
            (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2))).exists
        have hsub : Icc 0 Δ₁ ⊆ Ico 0 (1 / 2) := fun Δ hΔ ↦ ⟨hΔ.1, hΔ.2.trans_lt hΔ₁_mem.2⟩
        obtain ⟨Δ, hΔ_icc, hΔ_eq⟩ := intermediate_value_Icc' hΔ₁_mem.1.le
          (hφ_cont.mono hsub) ⟨hΔ₁_lt.le, hφ_0.symm ▸ hxz_lt.le⟩
        have hΔ_ico : Δ ∈ Ico (0 : ℝ) (1 / 2) := hsub hΔ_icc
        exact mem_attainableX2Z_iff.mpr ⟨p3 Δ, isFeasibleFor_iff.mpr
          ⟨hp3_mem Δ, hp3_ez Δ hΔ_ico, (hp3_exz Δ hΔ_ico).trans hΔ_eq⟩, hp3_ex2z Δ hΔ_ico⟩
  obtain ⟨hlo, hhi⟩ := (attainableX2Z_allDesigns_eq_Icc hμ hq) ▸ hzero_mem
  have hopt0 : optX2ZEff 0 xz (IAllMin μ 0 xz) (IAllMax μ 0 xz) = 0 := by
    rw [optX2ZEff_def, show aStar 0 xz = 0 by rw [aStar_def]; ring]
    dsimp only; split_ifs <;> linarith
  rw [optEffAll_def, hopt0, effOfMoments_def, detMOfMoments_def]
  have hv_pos : 0 < ∫ x, x ^ 2 ∂μ := hμ.integral_sq_pos
  have hm0 : ∫ x, x ^ 2 ∂μ - xz ^ 2 ≠ 0 := by
    have hmul : 0 < (∫ x, x ^ 2 ∂μ) * (1 - (0 : ℝ) ^ 2 - xz ^ 2 / (∫ x, x ^ 2 ∂μ)) :=
      mul_pos hv_pos hm11
    have heq : (∫ x, x ^ 2 ∂μ) * (1 - (0 : ℝ) ^ 2 - xz ^ 2 / (∫ x, x ^ 2 ∂μ)) =
        ∫ x, x ^ 2 ∂μ - xz ^ 2 := by field_simp [hv_pos.ne']; ring
    linarith
  rw [show 1 - (0 : ℝ) ^ 2 - xz ^ 2 / (∫ x, x ^ 2 ∂μ) =
      (∫ x, x ^ 2 ∂μ - xz ^ 2) / (∫ x, x ^ 2 ∂μ) by field_simp [hv_pos.ne']; ring]
  field_simp [hv_pos.ne', hm0]; ring

private noncomputable def pNegBranch (μ : Measure ℝ) (zBar u : ℝ) : ℝ → ℝ :=
  fun x ↦ if μ.quantile u ≤ x ∧ x ≤ μ.quantile ((1 - zBar) / 2 + u) then 0 else 1

private noncomputable def xBranch (μ : Measure ℝ) (zBar u : ℝ) : ℝ :=
  exz μ (pNegBranch μ zBar u)

private noncomputable def gBranch (μ : Measure ℝ) (zBar u : ℝ) : ℝ :=
  ex2z μ (pNegBranch μ zBar u)

private noncomputable def hStarEff (v zBar xz : ℝ) : ℝ :=
  v - xz ^ 2 / (1 - zBar ^ 2)

private lemma pNegBranch_u_bounds {zBar u : ℝ} (hz : zBar ∈ Ioo (-1 : ℝ) 0)
    (hu : u ∈ Ioo 0 ((1 + zBar) / 2)) :
    u ∈ Ioo (0 : ℝ) 1 ∧ (1 - zBar) / 2 + u ∈ Ioo (0 : ℝ) 1 ∧ u < (1 - zBar) / 2 + u := by
  have hu1 : u < 1 / 2 := by linarith [hu.2, hz.2]
  exact ⟨⟨hu.1, by linarith⟩, ⟨by linarith [hz.2, hu.1], by linarith [hu.2]⟩, by linarith [hz.2]⟩

private lemma pNegBranch_mem_and_form {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) {zBar u : ℝ} (hz : zBar ∈ Ioo (-1 : ℝ) 0)
    (hu : u ∈ Ioo 0 ((1 + zBar) / 2)) :
    pNegBranch μ zBar u ∈ allDesigns ∧
      IsTwoRootComplForm μ (pNegBranch μ zBar u) ∧
      ez μ (pNegBranch μ zBar u) = zBar ∧
      pNegBranch μ zBar u =
        (Iio (μ.quantile u)).indicator (1 : ℝ → ℝ) +
          (Ioi (μ.quantile ((1 - zBar) / 2 + u))).indicator (1 : ℝ → ℝ) := by
  have _ := h.isProbabilityMeasure; have _ := h.noAtoms
  obtain ⟨hu01, hv01, huv⟩ := pNegBranch_u_bounds hz hu
  set a₁ := μ.quantile u
  set a₂ := μ.quantile ((1 - zBar) / 2 + u)
  have ha₁₂ : a₁ < a₂ := h.strictMonoOn_quantile hu01 hv01 huv
  have hmem : pNegBranch μ zBar u ∈ allDesigns := by
    refine mem_allDesigns_iff.mpr (isRandomizedTest_iff.mpr ⟨?_, fun x ↦ ?_⟩)
    · have hfun : pNegBranch μ zBar u = fun x ↦ if x ∈ Icc a₁ a₂ then (0 : ℝ) else 1 := rfl
      rw [hfun]; exact measurable_const.ite measurableSet_Icc measurable_const
    · dsimp [pNegBranch]; split_ifs <;> norm_num
  have hform : IsTwoRootComplForm μ (pNegBranch μ zBar u) := by
    refine isTwoRootComplForm_iff.mpr ⟨(a₁ : EReal), (a₂ : EReal),
      EReal.coe_le_coe_iff.mpr ha₁₂.le, ae_of_all _ fun x ↦ ?_⟩
    simp only [EReal.coe_lt_coe_iff, pNegBranch]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rw [ite_eq_right]; rintro ⟨h1, h2⟩; rcases hx with hlt | hgt <;> linarith
    · rw [ite_eq_left ⟨hx.1.le, hx.2.le⟩]
  have hsplit_fun : pNegBranch μ zBar u =
      (Iio a₁).indicator (1 : ℝ → ℝ) + (Ioi a₂).indicator (1 : ℝ → ℝ) := by
    ext x; dsimp [pNegBranch, Pi.add_apply]
    rcases lt_or_ge x a₁ with h1 | h1
    · rw [ite_eq_right (fun hh ↦ h1.not_ge hh.1), indicator_of_mem h1,
        indicator_of_notMem (fun hh : a₂ < x ↦ by linarith)]; norm_num
    · rcases le_or_gt x a₂ with h2 | h2
      · rw [ite_eq_left ⟨h1, h2⟩, indicator_of_notMem (not_lt.mpr h1),
          indicator_of_notMem (not_lt.mpr h2)]; norm_num
      · rw [ite_eq_right (fun hh ↦ h2.not_ge hh.2), indicator_of_notMem (not_lt.mpr h1),
          indicator_of_mem h2]; norm_num
  have hez : ez μ (pNegBranch μ zBar u) = zBar := by
    have hi1 : Integrable ((Iio a₁).indicator (1 : ℝ → ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator measurableSet_Iio
    have hi2 : Integrable ((Ioi a₂).indicator (1 : ℝ → ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator measurableSet_Ioi
    rw [ez_def, hsplit_fun]; simp only [Pi.add_apply]
    rw [integral_add hi1 hi2, integral_indicator_one measurableSet_Iio,
      integral_indicator_one measurableSet_Ioi, measureReal_congr Iio_ae_eq_Iic, ← cdf_eq_real,
      Measure.measureReal_Ioi_eq_one_sub_cdf,
      Measure.cdf_quantile μ h.continuous_cdf hu01.1 hu01.2,
      Measure.cdf_quantile μ h.continuous_cdf hv01.1 hv01.2]
    ring
  exact ⟨hmem, hform, hez, hsplit_fun⟩

private lemma xBranch_gBranch_eq {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) {zBar u : ℝ} (hz : zBar ∈ Ioo (-1 : ℝ) 0)
    (hu : u ∈ Ioo 0 ((1 + zBar) / 2)) :
    xBranch μ zBar u = 2 * ((∫ x in Iio (μ.quantile u), x ∂μ) +
        (∫ x in Ioi (μ.quantile ((1 - zBar) / 2 + u)), x ∂μ)) ∧
      gBranch μ zBar u = 2 * ((∫ x in Iio (μ.quantile u), x ^ 2 ∂μ) +
        (∫ x in Ioi (μ.quantile ((1 - zBar) / 2 + u)), x ^ 2 ∂μ)) - ∫ x, x ^ 2 ∂μ := by
  have _ := h.isProbabilityMeasure; have hμ := h.isCenteredFiniteVar
  have hsplit := (pNegBranch_mem_and_form h hz hu).2.2.2
  set a₁ := μ.quantile u; set a₂ := μ.quantile ((1 - zBar) / 2 + u)
  have hx1 : Integrable ((Iio a₁).indicator (fun x : ℝ ↦ x)) μ :=
    (hμ.integrable_id : Integrable (fun x : ℝ ↦ x) μ).indicator measurableSet_Iio
  have hx2 : Integrable ((Ioi a₂).indicator (fun x : ℝ ↦ x)) μ :=
    (hμ.integrable_id : Integrable (fun x : ℝ ↦ x) μ).indicator measurableSet_Ioi
  have hxq : (fun x : ℝ ↦ x * pNegBranch μ zBar u x) =
      fun x ↦ (Iio a₁).indicator (fun x : ℝ ↦ x) x + (Ioi a₂).indicator (fun x : ℝ ↦ x) x := by
    ext x; rw [hsplit]; dsimp [Pi.add_apply]
    by_cases h1 : x ∈ Iio a₁ <;> by_cases h2 : x ∈ Ioi a₂ <;> simp [h1, h2]
    ring
  have hexz : xBranch μ zBar u = 2 * ((∫ x in Iio a₁, x ∂μ) + (∫ x in Ioi a₂, x ∂μ)) := by
    rw [xBranch, exz_eq_two_mul_integral hμ, hxq, integral_add hx1 hx2,
      integral_indicator measurableSet_Iio, integral_indicator measurableSet_Ioi]
  have hx21 : Integrable ((Iio a₁).indicator (fun x : ℝ ↦ x ^ 2)) μ :=
    hμ.integrable_sq.indicator measurableSet_Iio
  have hx22 : Integrable ((Ioi a₂).indicator (fun x : ℝ ↦ x ^ 2)) μ :=
    hμ.integrable_sq.indicator measurableSet_Ioi
  have hx2q : (fun x : ℝ ↦ x ^ 2 * pNegBranch μ zBar u x) =
      fun x ↦ (Iio a₁).indicator (fun x : ℝ ↦ x ^ 2) x +
        (Ioi a₂).indicator (fun x : ℝ ↦ x ^ 2) x := by
    ext x; rw [hsplit]; dsimp [Pi.add_apply]
    by_cases h1 : x ∈ Iio a₁ <;> by_cases h2 : x ∈ Ioi a₂ <;> simp [h1, h2]
    ring
  have hex2z : gBranch μ zBar u =
      2 * ((∫ x in Iio a₁, x ^ 2 ∂μ) + (∫ x in Ioi a₂, x ^ 2 ∂μ)) - ∫ x, x ^ 2 ∂μ := by
    rw [gBranch, ex2z_def, hx2q, integral_add hx21 hx22,
      integral_indicator measurableSet_Iio, integral_indicator measurableSet_Ioi]
  exact ⟨hexz, hex2z⟩

private lemma hasDerivAt_xBranch_gBranch {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) {zBar u : ℝ} (hz : zBar ∈ Ioo (-1 : ℝ) 0)
    (hu : u ∈ Ioo 0 ((1 + zBar) / 2)) :
    HasDerivAt (xBranch μ zBar) (2 * (μ.quantile u - μ.quantile ((1 - zBar) / 2 + u))) u ∧
      HasDerivAt (gBranch μ zBar)
        (2 * (μ.quantile u ^ 2 - μ.quantile ((1 - zBar) / 2 + u) ^ 2)) u := by
  have _ := h.isProbabilityMeasure; have _ := h.noAtoms
  obtain ⟨hu01, hv01, _⟩ := pNegBranch_u_bounds hz hu
  set a₁ := μ.quantile u; set a₂ := μ.quantile ((1 - zBar) / 2 + u)
  have ha₁_mem : a₁ ∈ I := h.quantile_mem hu01
  have ha₂_mem : a₂ ∈ I := h.quantile_mem hv01
  have hda₁ : HasDerivAt μ.quantile (1 / f a₁) u := h.hasDerivAt_quantile hu01
  have hda₂ : HasDerivAt (fun y ↦ μ.quantile ((1 - zBar) / 2 + y)) (1 / f a₂) u := by
    simpa only [Function.comp_def, one_div, mul_one] using
      (h.hasDerivAt_quantile hv01).comp u ((hasDerivAt_id u).const_add ((1 - zBar) / 2))
  have hIio_x : HasDerivAt (fun y ↦ ∫ x in Iio (μ.quantile y), x ∂μ) a₁ u := by
    have hc := (h.hasDerivAt_integral_Iio_id ha₁_mem).comp u hda₁
    rwa [mul_assoc, mul_one_div_cancel (h.pos_of_mem ha₁_mem).ne', mul_one] at hc
  have hIoi_x : HasDerivAt (fun y ↦ ∫ x in Ioi (μ.quantile ((1 - zBar) / 2 + y)), x ∂μ)
      (-a₂) u := by
    have hc := (h.hasDerivAt_integral_Ioi_id ha₂_mem).comp u hda₂
    rwa [neg_mul, mul_assoc, mul_one_div_cancel (h.pos_of_mem ha₂_mem).ne', mul_one] at hc
  have hIio_x2 : HasDerivAt (fun y ↦ ∫ x in Iio (μ.quantile y), x ^ 2 ∂μ) (a₁ ^ 2) u := by
    have hc := (h.hasDerivAt_integral_Iio_sq ha₁_mem).comp u hda₁
    rwa [mul_assoc, mul_one_div_cancel (h.pos_of_mem ha₁_mem).ne', mul_one] at hc
  have hIoi_x2 : HasDerivAt (fun y ↦ ∫ x in Ioi (μ.quantile ((1 - zBar) / 2 + y)), x ^ 2 ∂μ)
      (-(a₂ ^ 2)) u := by
    have hc := (h.hasDerivAt_integral_Ioi_sq ha₂_mem).comp u hda₂
    rwa [neg_mul, mul_assoc, mul_one_div_cancel (h.pos_of_mem ha₂_mem).ne', mul_one] at hc
  have hdx := ((hIio_x.add hIoi_x).const_mul 2).congr_of_eventuallyEq
    (eventually_of_mem (Ioo_mem_nhds hu.1 hu.2) fun y hy ↦ (xBranch_gBranch_eq h hz hy).1)
  have hdg := (((hIio_x2.add hIoi_x2).const_mul 2).sub_const _).congr_of_eventuallyEq
    (eventually_of_mem (Ioo_mem_nhds hu.1 hu.2) fun y hy ↦ (xBranch_gBranch_eq h hz hy).2)
  rw [← sub_eq_add_neg] at hdx hdg; exact ⟨hdx, hdg⟩

private lemma tendsto_xBranch_gBranch {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) {zBar : ℝ} (hz : zBar ∈ Ioo (-1 : ℝ) 0) :
    Tendsto (xBranch μ zBar) (𝓝[>] 0) (𝓝 (exzMax μ zBar)) ∧
      Tendsto (gBranch μ zBar) (𝓝[>] 0) (𝓝 (IAllMax μ zBar (exzMax μ zBar))) := by
  have _ := h.isProbabilityMeasure; have _ := h.noAtoms; have hμ := h.isCenteredFiniteVar
  have hv_mem : (1 - zBar) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hz.2], by linarith [hz.1]⟩
  set t₀ := μ.quantile ((1 - zBar) / 2)
  have hq_t₀ : Tendsto (fun u ↦ μ.quantile ((1 - zBar) / 2 + u)) (𝓝[>] 0) (𝓝 t₀) :=
    (h.continuousOn_quantile.continuousAt (Ioo_mem_nhds hv_mem.1 hv_mem.2)).tendsto.comp
      (((continuousAt_const.add continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds).trans_eq
        (by simp))
  have hid : Integrable (fun x : ℝ ↦ x) μ := hμ.integrable_id
  have hIio_x := tendsto_integral_Iio_quantile_nhdsGT_zero h hid
  have hIio_x2 := tendsto_integral_Iio_quantile_nhdsGT_zero h hμ.integrable_sq
  have hIoi_x := (continuous_integral_Ioi hid).continuousAt.tendsto.comp hq_t₀
  have hIoi_x2 := (continuous_integral_Ioi hμ.integrable_sq).continuousAt.tendsto.comp hq_t₀
  have hev : ∀ᶠ u in 𝓝[>] 0, u ∈ Ioo 0 ((1 + zBar) / 2) := Ioo_mem_nhdsGT (by linarith [hz.1])
  obtain ⟨hexz_max, hex2z_max⟩ := genRdd_exz_and_ex2z h ⟨hz.1, hz.2.trans (by norm_num)⟩
  refine ⟨?_, ?_⟩
  · have hlim := ((hIio_x.add hIoi_x).const_mul 2).congr'
      (hev.mono fun u hu ↦ (xBranch_gBranch_eq h hz hu).1.symm)
    rw [zero_add, ← hexz_max] at hlim; exact hlim
  · have hlim := (((hIio_x2.add hIoi_x2).const_mul 2).sub_const (∫ x, x ^ 2 ∂μ)).congr'
      (hev.mono fun u hu ↦ (xBranch_gBranch_eq h hz hu).2.symm)
    rw [zero_add, ← hex2z_max] at hlim; exact hlim

private lemma xBranch_param {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) {zBar : ℝ} (hz : zBar ∈ Ioo (-1 : ℝ) 0) :
    let uMax := (1 + zBar) / 4
    StrictAntiOn (xBranch μ zBar) (Ioc 0 uMax) ∧
      xBranch μ zBar uMax = 0 ∧
      (∀ u ∈ Ioc 0 uMax, (zBar, xBranch μ zBar u) ∈ feasibleInputSpace μ ∧
        gBranch μ zBar u = IAllMax μ zBar (xBranch μ zBar u)) ∧
      (∀ xz ∈ Ioo 0 (exzMax μ zBar), ∃ u ∈ Ioo 0 uMax, xBranch μ zBar u = xz) := by
  have _ := h.isProbabilityMeasure; have _ := h.noAtoms
  have _ := h.isNegInvariant; have hμ := h.isCenteredFiniteVar
  let uMax := (1 + zBar) / 4
  have huMax_pos : 0 < uMax := by dsimp [uMax]; linarith [hz.1]
  have huMax_lt : uMax < (1 + zBar) / 2 := by dsimp [uMax]; linarith [hz.1]
  have hcont : ContinuousOn (xBranch μ zBar) (Ioc 0 uMax) := fun u hu ↦
    (hasDerivAt_xBranch_gBranch h hz
      ⟨hu.1, hu.2.trans_lt huMax_lt⟩).1.continuousAt.continuousWithinAt
  have hanti : StrictAntiOn (xBranch μ zBar) (Ioc 0 uMax) := by
    intro u₁ hu₁ u₂ hu₂ hlt
    have hsub : Icc u₁ u₂ ⊆ Ioc 0 uMax := fun w hw ↦ ⟨hu₁.1.trans_le hw.1, hw.2.trans hu₂.2⟩
    refine strictAntiOn_of_deriv_neg (convex_Icc u₁ u₂) (hcont.mono hsub) (fun w hw ↦ ?_)
      (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt
    have hw_mem : w ∈ Ioo 0 ((1 + zBar) / 2) :=
      ⟨(hsub (interior_subset hw)).1, (hsub (interior_subset hw)).2.trans_lt huMax_lt⟩
    rw [(hasDerivAt_xBranch_gBranch h hz hw_mem).1.deriv]
    obtain ⟨hw01, hv01, hwv⟩ := pNegBranch_u_bounds hz hw_mem
    linarith [h.strictMonoOn_quantile hw01 hv01 hwv]
  have hx_uMax : xBranch μ zBar uMax = 0 := by
    have hu_mem : uMax ∈ Ioo 0 ((1 + zBar) / 2) := ⟨huMax_pos, huMax_lt⟩
    rw [(xBranch_gBranch_eq h hz hu_mem).1]
    have hq_eq : (1 - zBar) / 2 + uMax = 1 - uMax := by dsimp [uMax]; ring
    have hu01 : uMax ∈ Ioo (0 : ℝ) 1 := (pNegBranch_u_bounds hz hu_mem).1
    have hi := integral_Iio_neg_id (μ := μ) (-μ.quantile uMax)
    rw [neg_neg] at hi
    rw [hq_eq, h.quantile_one_sub hu01, hi]; ring
  have hfeas_g : ∀ u ∈ Ioc 0 uMax, (zBar, xBranch μ zBar u) ∈ feasibleInputSpace μ ∧
      gBranch μ zBar u = IAllMax μ zBar (xBranch μ zBar u) := by
    intro u hu
    have hu_mem : u ∈ Ioo 0 ((1 + zBar) / 2) := ⟨hu.1, hu.2.trans_lt huMax_lt⟩
    obtain ⟨hmem, hform, hez, _⟩ := pNegBranch_mem_and_form h hz hu_mem
    have hx_nn : 0 ≤ xBranch μ zBar u := by
      rcases eq_or_lt_of_le hu.2 with rfl | hlt
      · rw [hx_uMax]
      · exact hx_uMax ▸ (hanti hu ⟨huMax_pos, le_rfl⟩ hlt).le
    have hx_le : xBranch μ zBar u ≤ exzMax μ zBar :=
      (exz_le_exzMax hμ ⟨hz.1.le, hz.2.le.trans (by norm_num)⟩ hmem hez).1
    have hqu : (zBar, xBranch μ zBar u) ∈ feasibleInputSpace μ :=
      mem_feasibleInputSpace_iff.mpr ⟨hz.1, hz.2.trans (by norm_num), hx_nn, hx_le⟩
    have hpf : IsFeasibleFor μ allDesigns zBar (xBranch μ zBar u) (pNegBranch μ zBar u) :=
      isFeasibleFor_iff.mpr ⟨hmem, hez, rfl⟩
    have hae := pMaxAll_unique_ae_of_isTwoRootComplForm hμ hqu hpf hform
    exact ⟨hqu, (ex2z_ae_eq hae).trans (IAllMax_def μ zBar (xBranch μ zBar u)).symm⟩
  have hsurj : ∀ xz ∈ Ioo 0 (exzMax μ zBar), ∃ u ∈ Ioo 0 uMax, xBranch μ zBar u = xz := by
    intro xz hxz
    obtain ⟨u₀, hu₀_gt, hu₀_mem⟩ :=
      (((tendsto_xBranch_gBranch h hz).1.eventually (eventually_gt_nhds hxz.2)).and
        (Ioo_mem_nhdsGT huMax_pos)).exists
    have hsub : Icc u₀ uMax ⊆ Ioc 0 uMax := fun w hw ↦ ⟨hu₀_mem.1.trans_le hw.1, hw.2⟩
    obtain ⟨u, hu_icc, hu_eq⟩ := intermediate_value_Icc' hu₀_mem.2.le (hcont.mono hsub)
      ⟨hx_uMax.symm ▸ hxz.1.le, hu₀_gt.le⟩
    have hu_lt : u < uMax :=
      lt_of_le_of_ne hu_icc.2 fun heq ↦ by rw [heq, hx_uMax] at hu_eq; linarith [hxz.1]
    exact ⟨u, ⟨hu₀_mem.1.trans_le hu_icc.1, hu_lt⟩, hu_eq⟩
  exact ⟨hanti, hx_uMax, hfeas_g, hsurj⟩

private lemma effOfMoments_deriv_pos_on_negBranch {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) {zBar u : ℝ} (hz : zBar ∈ Ioo (-1 : ℝ) 0)
    (hu : u ∈ Ioo 0 ((1 + zBar) / 4)) (hle : gBranch μ zBar u ≤ aStar zBar (xBranch μ zBar u)) :
    0 < deriv (fun y ↦ effOfMoments (∫ x, x ^ 2 ∂μ) zBar
      (xBranch μ zBar y) (gBranch μ zBar y)) u := by
  have _ := h.isProbabilityMeasure; have _ := h.noAtoms; have hμ := h.isCenteredFiniteVar
  set v := ∫ x, x ^ 2 ∂μ
  have hv_pos : 0 < v := hμ.integral_sq_pos
  have h1z_pos : 0 < 1 - zBar ^ 2 := by nlinarith [hz.1, hz.2]
  have huMax_lt : (1 + zBar) / 4 < (1 + zBar) / 2 := by linarith [hz.1]
  have hu_mem : u ∈ Ioo 0 ((1 + zBar) / 2) := ⟨hu.1, hu.2.trans huMax_lt⟩
  obtain ⟨hanti, hx_max, hfeas_g, _⟩ := xBranch_param h hz
  have hqu : (zBar, xBranch μ zBar u) ∈ feasibleInputSpace μ := (hfeas_g u ⟨hu.1, hu.2.le⟩).1
  have hx_pos : 0 < xBranch μ zBar u :=
    hx_max ▸ hanti ⟨hu.1, hu.2.le⟩ ⟨by linarith [hz.1], le_rfl⟩ hu.2
  have hm0_pos : 0 < 1 - zBar ^ 2 - (xBranch μ zBar u) ^ 2 / v := schurM_00_pos_of_noAtoms hμ hqu
  obtain ⟨hdx, hdg⟩ := hasDerivAt_xBranch_gBranch h hz hu_mem
  set a₁ := μ.quantile u; set a₂ := μ.quantile ((1 - zBar) / 2 + u)
  set x := xBranch μ zBar u; set g := gBranch μ zBar u; set M₀₀ := 1 - zBar ^ 2 - x ^ 2 / v
  have hnum_deriv := (((((hdg.fun_pow 2).const_mul (1 - zBar ^ 2)).fun_neg.div_const v).fun_sub
    ((((hdx.fun_pow 2).const_mul (2 * zBar)).fun_mul hdg).div_const v)).add_const
      (v * (1 - zBar ^ 2))).fun_add
    ((hdx.fun_pow 2).fun_mul (((hdx.fun_pow 2).div_const v).sub_const 2))
  have hden_deriv := ((hdx.fun_pow 2).div_const v).const_sub (1 - zBar ^ 2)
  have hquot := hnum_deriv.fun_div hden_deriv hm0_pos.ne'
  have heq_fn : (fun y ↦ effOfMoments v zBar (xBranch μ zBar y) (gBranch μ zBar y)) =
      fun y ↦ ((-((1 - zBar ^ 2) * gBranch μ zBar y ^ 2) / v -
          2 * zBar * xBranch μ zBar y ^ 2 * gBranch μ zBar y / v) + v * (1 - zBar ^ 2) +
          xBranch μ zBar y ^ 2 * (xBranch μ zBar y ^ 2 / v - 2)) /
        (1 - zBar ^ 2 - xBranch μ zBar y ^ 2 / v) := by
    ext y; rw [effOfMoments_def, detMOfMoments_def]
  have hderiv_eq : deriv (fun y ↦ effOfMoments v zBar (xBranch μ zBar y) (gBranch μ zBar y)) u =
      (-2 * (a₁ - a₂)) * (2 / (v ^ 2 * M₀₀ ^ 2)) *
        (x * ((1 - zBar ^ 2) * (g + v * zBar) ^ 2 + (v * M₀₀) ^ 2) +
          (-((1 - zBar ^ 2) * g + zBar * x ^ 2)) * (v * M₀₀) * (-(a₁ + a₂))) := by
    rw [heq_fn, hquot.deriv]
    change _ / M₀₀ ^ 2 = _
    rw [div_eq_iff (sq_pos_of_pos hm0_pos).ne']
    simp only [Nat.cast_ofNat]
    have hm0_ne : M₀₀ ≠ 0 := hm0_pos.ne'
    field_simp [hm0_ne, hv_pos.ne']
    dsimp only [M₀₀]
    field_simp [hv_pos.ne']
    ring
  rw [hderiv_eq]
  obtain ⟨hu01, hv01, huv⟩ := pNegBranch_u_bounds hz hu_mem
  have ha12_neg : a₁ - a₂ < 0 := sub_neg.mpr (h.strictMonoOn_quantile hu01 hv01 huv)
  have hu1_mem : 1 - u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu01.2], by linarith [hu01.1]⟩
  have ha12_sum : a₁ + a₂ < 0 := by
    have hq := h.strictMonoOn_quantile hv01 hu1_mem
      (by linarith [hu.2] : (1 - zBar) / 2 + u < 1 - u)
    rw [h.quantile_one_sub hu01] at hq; linarith
  have hterm_g : 0 ≤ -((1 - zBar ^ 2) * g + zBar * x ^ 2) := by
    rw [aStar_def] at hle; linarith [(le_div_iff₀ h1z_pos).mp hle]
  have hf1 : 0 < -2 * (a₁ - a₂) := by linarith
  have hf2 : 0 < 2 / (v ^ 2 * M₀₀ ^ 2) := by positivity
  have ht1 : 0 < x * ((1 - zBar ^ 2) * (g + v * zBar) ^ 2 + (v * M₀₀) ^ 2) := by positivity
  have ht2 : 0 ≤ (-((1 - zBar ^ 2) * g + zBar * x ^ 2)) * (v * M₀₀) * (-(a₁ + a₂)) :=
    mul_nonneg (mul_nonneg hterm_g (mul_pos hv_pos hm0_pos).le) (neg_pos.mpr ha12_sum).le
  exact mul_pos (mul_pos hf1 hf2) (add_pos_of_pos_of_nonneg ht1 ht2)

private lemma effOfMoments_aStar_and_le {v zBar xz g : ℝ} (hv : 0 < v) (h1z : 0 < 1 - zBar ^ 2)
    (hm : 0 < 1 - zBar ^ 2 - xz ^ 2 / v) :
    effOfMoments v zBar xz (aStar zBar xz) = hStarEff v zBar xz ∧
      effOfMoments v zBar xz g ≤ hStarEff v zBar xz := by
  have heq : effOfMoments v zBar xz (aStar zBar xz) = hStarEff v zBar xz := by
    rw [effOfMoments_def, div_eq_iff hm.ne', detMOfMoments_def, aStar_def, hStarEff]
    field_simp [hv.ne', h1z.ne']; ring
  have hdiff : (hStarEff v zBar xz - effOfMoments v zBar xz g) * (1 - zBar ^ 2 - xz ^ 2 / v) =
      ((1 - zBar ^ 2) / v) * (g - aStar zBar xz) ^ 2 := by
    rw [effOfMoments_def, sub_mul, div_mul_cancel₀ _ hm.ne', detMOfMoments_def, aStar_def, hStarEff]
    field_simp [hv.ne', h1z.ne']; ring
  have hle : effOfMoments v zBar xz g ≤ hStarEff v zBar xz := by
    have hnn :
        0 ≤ (hStarEff v zBar xz - effOfMoments v zBar xz g) * (1 - zBar ^ 2 - xz ^ 2 / v) := by
      rw [hdiff]; positivity
    nlinarith
  exact ⟨heq, hle⟩

private lemma optEffAll_cases_of_zBar_neg {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) {zBar xz : ℝ}
    (hq : (zBar, xz) ∈ feasibleInputSpace μ) (hz : zBar < 0) :
    let v := ∫ x, x ^ 2 ∂μ
    optEffAll μ zBar xz =
        (if aStar zBar xz ≤ IAllMax μ zBar xz then hStarEff v zBar xz
         else effOfMoments v zBar xz (IAllMax μ zBar xz)) ∧
      effOfMoments v zBar xz (IAllMax μ zBar xz) ≤ optEffAll μ zBar xz ∧
      optEffAll μ zBar xz ≤ hStarEff v zBar xz := by
  have _ := h.noAtoms; have hμ := h.isCenteredFiniteVar
  obtain ⟨hz1, hz2, _, _⟩ := mem_feasibleInputSpace_iff.mp hq
  let v := ∫ x, x ^ 2 ∂μ
  have hv_pos : 0 < v := hμ.integral_sq_pos
  have h1z_pos : 0 < 1 - zBar ^ 2 := by nlinarith
  have hm_pos : 0 < 1 - zBar ^ 2 - xz ^ 2 / v := schurM_00_pos_of_noAtoms hμ hq
  obtain ⟨hmin_le, ha_nn, _⟩ := IAllMin_nonpos_of_zBar_neg h hq hz
  have hle_mm := IAllMin_le_IAllMax hμ hq
  have hopt_min : optX2ZEff zBar xz (IAllMin μ zBar xz) (IAllMax μ zBar xz) =
      if aStar zBar xz ≤ IAllMax μ zBar xz then aStar zBar xz else IAllMax μ zBar xz := by
    rw [optX2ZEff_def]; dsimp only; split_ifs <;> linarith
  obtain ⟨hstar_eq, hle_star⟩ :=
    effOfMoments_aStar_and_le (g := IAllMax μ zBar xz) hv_pos h1z_pos hm_pos
  have hval : optEffAll μ zBar xz =
      if aStar zBar xz ≤ IAllMax μ zBar xz then hStarEff v zBar xz
      else effOfMoments v zBar xz (IAllMax μ zBar xz) := by
    rw [optEffAll_def, hopt_min]; split_ifs; exacts [hstar_eq, rfl]
  refine ⟨hval, ?_, ?_⟩
  · rw [hval]; split_ifs; exacts [hle_star, le_rfl]
  · rw [hval]; split_ifs; exacts [le_rfl, hle_star]

private lemma strictAntiOn_optEffAll_of_zBar_neg {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) {zBar : ℝ} (hz : zBar ∈ Ioo (-1 : ℝ) 0) :
    StrictAntiOn (optEffAll μ zBar) (Icc 0 (exzMax μ zBar)) := by
  have _ := h.noAtoms; have hμ := h.isCenteredFiniteVar
  let v := ∫ x, x ^ 2 ∂μ
  have h1z_pos : 0 < 1 - zBar ^ 2 := by nlinarith [hz.1, hz.2]
  have hStar_anti : StrictAntiOn (hStarEff v zBar) (Ici 0) := fun x₁ hx₁ x₂ hx₂ hlt ↦ by
    dsimp [hStarEff]; have hsq : x₁ ^ 2 < x₂ ^ 2 := by nlinarith [hx₁.out, hx₂.out]
    linarith [div_lt_div_of_pos_right hsq h1z_pos]
  let uMax := (1 + zBar) / 4
  have huMax_pos : 0 < uMax := by dsimp [uMax]; linarith [hz.1]
  have huMax_lt : uMax < (1 + zBar) / 2 := by dsimp [uMax]; linarith [hz.1]
  obtain ⟨hX_anti, hX_max, hfeas_g, hsurj⟩ := xBranch_param h hz
  let E : ℝ → ℝ := fun u ↦ effOfMoments v zBar (xBranch μ zBar u) (gBranch μ zBar u)
  let gBar : ℝ → ℝ := fun u ↦ gBranch μ zBar u - aStar zBar (xBranch μ zBar u)
  have hX_cont : ContinuousOn (xBranch μ zBar) (Ioc 0 uMax) := fun u hu ↦
    (hasDerivAt_xBranch_gBranch h hz
      ⟨hu.1, hu.2.trans_lt huMax_lt⟩).1.continuousAt.continuousWithinAt
  have hG_cont : ContinuousOn (gBranch μ zBar) (Ioc 0 uMax) := fun u hu ↦
    (hasDerivAt_xBranch_gBranch h hz
      ⟨hu.1, hu.2.trans_lt huMax_lt⟩).2.continuousAt.continuousWithinAt
  have hgBar_cont : ContinuousOn gBar (Ioc 0 uMax) := by
    have ha : ContinuousOn (fun u ↦ aStar zBar (xBranch μ zBar u)) (Ioc 0 uMax) := by
      simp_rw [aStar_def]; exact ((continuousOn_const.mul (hX_cont.pow 2)).neg).div_const _
    exact hG_cont.sub ha
  have hdet_cont : Continuous (fun p : ℝ × ℝ ↦ detMOfMoments v zBar p.1 p.2) := by
    simp_rw [detMOfMoments_def]; fun_prop
  have hden_cont : Continuous (fun x : ℝ ↦ 1 - zBar ^ 2 - x ^ 2 / v) := by fun_prop
  have hE_cont : ContinuousOn E (Ioc 0 uMax) := by
    simp_rw [E, effOfMoments_def]
    exact (hdet_cont.comp_continuousOn (hX_cont.prodMk hG_cont)).div
      (hden_cont.comp_continuousOn hX_cont)
      fun u hu ↦ (schurM_00_pos_of_noAtoms hμ (hfeas_g u hu).1).ne'
  have hE_eq_of_le : ∀ u ∈ Ioc 0 uMax, gBar u ≤ 0 → optEffAll μ zBar (xBranch μ zBar u) = E u := by
    intro u hu hle
    have hqu := (hfeas_g u hu).1; have hg_eq := (hfeas_g u hu).2
    have hle' : gBranch μ zBar u ≤ aStar zBar (xBranch μ zBar u) := by dsimp [gBar] at hle; linarith
    rw [(optEffAll_cases_of_zBar_neg h hqu hz.2).1, ← hg_eq]
    split_ifs with hge
    · have heq : gBranch μ zBar u = aStar zBar (xBranch μ zBar u) := le_antisymm hle' hge
      have heff := (effOfMoments_aStar_and_le (g := aStar zBar (xBranch μ zBar u))
        hμ.integral_sq_pos h1z_pos (schurM_00_pos_of_noAtoms hμ hqu)).1
      rw [← heff, ← heq]
    · rfl
  have hE_eq_of_ge : ∀ u ∈ Ioc 0 uMax, 0 ≤ gBar u →
      optEffAll μ zBar (xBranch μ zBar u) = hStarEff v zBar (xBranch μ zBar u) := by
    intro u hu hge
    have hge' : aStar zBar (xBranch μ zBar u) ≤ IAllMax μ zBar (xBranch μ zBar u) := by
      rw [← (hfeas_g u hu).2]; dsimp [gBar] at hge; linarith
    rw [(optEffAll_cases_of_zBar_neg h (hfeas_g u hu).1 hz.2).1]
    simp only [hge', ↓reduceIte]; rfl
  have hE_mono : ∀ {u₂ u₁ : ℝ}, u₂ ∈ Ioc 0 uMax → u₁ ∈ Ioc 0 uMax → u₂ < u₁ →
      (∀ u ∈ Ioo u₂ u₁, gBar u ≤ 0) → E u₂ < E u₁ := by
    intro u₂ u₁ hu₂ hu₁ hlt hle
    have hsub : Icc u₂ u₁ ⊆ Ioc 0 uMax := fun w hw ↦ ⟨hu₂.1.trans_le hw.1, hw.2.trans hu₁.2⟩
    refine strictMonoOn_of_deriv_pos (convex_Icc u₂ u₁) (hE_cont.mono hsub) (fun w hw ↦ ?_)
      (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt
    rw [interior_Icc] at hw
    have hw_ioo : w ∈ Ioo 0 ((1 + zBar) / 4) := ⟨hu₂.1.trans hw.1, hw.2.trans_le hu₁.2⟩
    have hw_le : gBranch μ zBar w ≤ aStar zBar (xBranch μ zBar w) := by
      have := hle w hw; dsimp [gBar] at this; linarith
    exact effOfMoments_deriv_pos_on_negBranch h hz hw_ioo hw_le
  have hIco : StrictAntiOn (optEffAll μ zBar) (Ico 0 (exzMax μ zBar)) := by
    intro x₁ hx₁ x₂ hx₂ hlt
    obtain ⟨u₂, hu₂_mem, hx₂_eq⟩ := hsurj x₂ ⟨hx₁.1.trans_lt hlt, hx₂.2⟩
    have hu₂_ioc : u₂ ∈ Ioc 0 uMax := ⟨hu₂_mem.1, hu₂_mem.2.le⟩
    obtain ⟨u₁, hu₁_ioc, hx₁_eq⟩ : ∃ u₁ ∈ Ioc 0 uMax, xBranch μ zBar u₁ = x₁ := by
      rcases eq_or_lt_of_le hx₁.1 with rfl | hpos
      · exact ⟨uMax, ⟨huMax_pos, le_rfl⟩, hX_max⟩
      · obtain ⟨u₁, hu₁, heq⟩ := hsurj x₁ ⟨hpos, hx₁.2⟩; exact ⟨u₁, ⟨hu₁.1, hu₁.2.le⟩, heq⟩
    have hu₂_lt_u₁ : u₂ < u₁ := by
      by_contra! hle
      rcases eq_or_lt_of_le hle with rfl | hgt
      · linarith
      · linarith [hX_anti hu₁_ioc hu₂_ioc hgt]
    by_cases hg1 : 0 ≤ gBar u₁
    · have hopt1 := hx₁_eq ▸ hE_eq_of_ge u₁ hu₁_ioc hg1
      have hopt2 := (optEffAll_cases_of_zBar_neg h (hx₂_eq ▸ (hfeas_g u₂ hu₂_ioc).1) hz.2).2.2
      exact lt_of_le_of_lt hopt2 (hopt1 ▸ hStar_anti hx₁.1 hx₂.1 hlt)
    · push Not at hg1
      let S : Set ℝ := {u ∈ Icc u₂ u₁ | 0 ≤ gBar u}
      by_cases hS : S.Nonempty
      · have hsub : Icc u₂ u₁ ⊆ Ioc 0 uMax :=
          fun w hw ↦ ⟨hu₂_ioc.1.trans_le hw.1, hw.2.trans hu₁_ioc.2⟩
        have hS_closed : IsClosed S :=
          (hgBar_cont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
        let u₃ : ℝ := sSup S
        have hu₃_mem : u₃ ∈ S := hS_closed.csSup_mem hS ⟨u₁, fun _ hw ↦ hw.1.2⟩
        have hu₃_lt : u₃ < u₁ := lt_of_le_of_ne hu₃_mem.1.2 fun heq ↦ by
          have := hu₃_mem.2; rw [heq] at this; linarith
        have hg₃_zero : gBar u₃ = 0 := by
          refine le_antisymm ?_ hu₃_mem.2
          by_contra! hpos
          have hsub3 : Icc u₃ u₁ ⊆ Ioc 0 uMax := fun w hw ↦ hsub ⟨hu₃_mem.1.1.trans hw.1, hw.2⟩
          obtain ⟨w, hw_icc, hw_eq⟩ := intermediate_value_Icc' hu₃_lt.le
            (hgBar_cont.mono hsub3) ⟨hg1.le, hpos.le⟩
          have hw_gt : u₃ < w := lt_of_le_of_ne hw_icc.1 fun heq ↦ by linarith [heq ▸ hw_eq]
          have hw_S : w ∈ S := ⟨⟨hu₃_mem.1.1.trans hw_icc.1, hw_icc.2⟩, hw_eq.symm.le⟩
          exact hw_gt.not_ge (le_csSup ⟨u₁, fun _ hq ↦ hq.1.2⟩ hw_S)
        have hu₃_ioc : u₃ ∈ Ioc 0 uMax := hsub hu₃_mem.1
        have hE_lt : E u₃ < E u₁ := hE_mono hu₃_ioc hu₁_ioc hu₃_lt fun w hw ↦ by
          by_contra! hw_pos
          have hw_S : w ∈ S := ⟨⟨hu₃_mem.1.1.trans hw.1.le, hw.2.le⟩, hw_pos.le⟩
          exact hw.1.not_ge (le_csSup ⟨u₁, fun _ hq ↦ hq.1.2⟩ hw_S)
        have hE₃_eq : E u₃ = hStarEff v zBar (xBranch μ zBar u₃) := by
          rw [← hE_eq_of_le u₃ hu₃_ioc hg₃_zero.le, hE_eq_of_ge u₃ hu₃_ioc hg₃_zero.symm.le]
        have hx₃_le : xBranch μ zBar u₃ ≤ x₂ := by
          rw [← hx₂_eq]; exact hX_anti.antitoneOn hu₂_ioc hu₃_ioc hu₃_mem.1.1
        have hopt2 := (optEffAll_cases_of_zBar_neg h (hx₂_eq ▸ (hfeas_g u₂ hu₂_ioc).1) hz.2).2.2
        have hstar_le : hStarEff v zBar x₂ ≤ E u₃ := by
          rw [hE₃_eq]
          exact hStar_anti.antitoneOn
            (mem_feasibleInputSpace_iff.mp (hfeas_g u₃ hu₃_ioc).1).2.2.1 hx₂.1 hx₃_le
        rw [← hx₁_eq, hE_eq_of_le u₁ hu₁_ioc hg1.le]
        exact lt_of_le_of_lt (hopt2.trans hstar_le) hE_lt
      · have hneg_all : ∀ u ∈ Icc u₂ u₁, gBar u < 0 := fun u hu ↦ by
          by_contra! hnn; exact hS ⟨u, hu, hnn⟩
        have hE_lt := hE_mono hu₂_ioc hu₁_ioc hu₂_lt_u₁
          fun w hw ↦ (hneg_all w ⟨hw.1.le, hw.2.le⟩).le
        rw [← hx₂_eq, ← hx₁_eq,
          hE_eq_of_le u₂ hu₂_ioc (hneg_all u₂ (left_mem_Icc.mpr hu₂_lt_u₁.le)).le,
          hE_eq_of_le u₁ hu₁_ioc hg1.le]
        exact hE_lt
  intro x₁ hx₁ x₂ hx₂ hlt
  rcases lt_or_eq_of_le hx₂.2 with hx₂_lt | rfl
  · exact hIco ⟨hx₁.1, hlt.trans hx₂_lt⟩ ⟨hx₂.1, hx₂_lt⟩ hlt
  · set xMid := (x₁ + exzMax μ zBar) / 2
    have hxMid_gt : x₁ < xMid := by dsimp [xMid]; linarith
    have hxMid_lt : xMid < exzMax μ zBar := by dsimp [xMid]; linarith
    have hmid_mem : xMid ∈ Ico 0 (exzMax μ zBar) := ⟨hx₁.1.trans hxMid_gt.le, hxMid_lt⟩
    have hlt_mid : optEffAll μ zBar xMid < optEffAll μ zBar x₁ :=
      hIco ⟨hx₁.1, hlt⟩ hmid_mem hxMid_gt
    have hq_max : (zBar, exzMax μ zBar) ∈ feasibleInputSpace μ :=
      mem_feasibleInputSpace_iff.mpr ⟨hz.1, hz.2.trans (by norm_num),
        (exzMin_lt_zero_lt_exzMax hμ ⟨hz.1, hz.2.trans (by norm_num)⟩).2.le, le_rfl⟩
    have hI_eq : IAllMax μ zBar (exzMax μ zBar) = IAllMin μ zBar (exzMax μ zBar) := by
      have hpMax_f := pMaxAll_isFeasibleFor hμ hq_max
      have hpMin_f := pMinAll_isFeasibleFor hμ hq_max
      have hae1 : pMaxAll μ zBar (exzMax μ zBar) =ᵐ[μ] genRdd μ zBar :=
        (exz_le_exzMax hμ ⟨hz.1.le, hz.2.le.trans (by norm_num)⟩ hpMax_f.mem hpMax_f.ez_eq).2.mp
          hpMax_f.exz_eq
      have hae2 : pMinAll μ zBar (exzMax μ zBar) =ᵐ[μ] genRdd μ zBar :=
        (exz_le_exzMax hμ ⟨hz.1.le, hz.2.le.trans (by norm_num)⟩ hpMin_f.mem hpMin_f.ez_eq).2.mp
          hpMin_f.exz_eq
      rw [IAllMax_def, IAllMin_def, ex2z_ae_eq (hae1.trans hae2.symm)]
    have hI_lt : IAllMax μ zBar (exzMax μ zBar) < aStar zBar (exzMax μ zBar) := by
      obtain ⟨hmin, _, ha_pos⟩ := IAllMin_nonpos_of_zBar_neg h hq_max hz.2
      have hx_pos := (exzMin_lt_zero_lt_exzMax hμ ⟨hz.1, hz.2.trans (by norm_num)⟩).2
      linarith [ha_pos hx_pos]
    have hlim_E : Tendsto (fun u ↦ optEffAll μ zBar (xBranch μ zBar u)) (𝓝[>] 0)
        (𝓝 (optEffAll μ zBar (exzMax μ zBar))) := by
      obtain ⟨hlX, hlG⟩ := tendsto_xBranch_gBranch h hz
      have hlA : Tendsto (fun u ↦ aStar zBar (xBranch μ zBar u)) (𝓝[>] 0)
          (𝓝 (aStar zBar (exzMax μ zBar))) := by
        simp_rw [aStar_def]
        exact (((continuous_const.mul (continuous_id.pow 2)).neg).div_const
          _).continuousAt.tendsto.comp hlX
      let m := (IAllMax μ zBar (exzMax μ zBar) + aStar zBar (exzMax μ zBar)) / 2
      have hm1 : IAllMax μ zBar (exzMax μ zBar) < m := by dsimp [m]; linarith
      have hm2 : m < aStar zBar (exzMax μ zBar) := by dsimp [m]; linarith
      have hev_lt : ∀ᶠ u in 𝓝[>] 0, gBranch μ zBar u < aStar zBar (xBranch μ zBar u) := by
        filter_upwards [hlG.eventually (eventually_lt_nhds hm1),
          hlA.eventually (eventually_gt_nhds hm2)] with u h1 h2
        exact h1.trans h2
      have hev_eq : ∀ᶠ u in 𝓝[>] 0, optEffAll μ zBar (xBranch μ zBar u) = E u := by
        filter_upwards [hev_lt, Ioo_mem_nhdsGT huMax_pos] with u hlt_u hu_ioo
        exact hE_eq_of_le u ⟨hu_ioo.1, hu_ioo.2.le⟩ (sub_nonpos.mpr hlt_u.le)
      have hm_max : 0 < 1 - zBar ^ 2 - (exzMax μ zBar) ^ 2 / v :=
        schurM_00_pos_of_noAtoms hμ hq_max
      have hE_lim : Tendsto E (𝓝[>] 0)
          (𝓝 (effOfMoments v zBar (exzMax μ zBar) (IAllMax μ zBar (exzMax μ zBar)))) := by
        simp_rw [E, effOfMoments_def]
        exact (hdet_cont.continuousAt.tendsto.comp (hlX.prodMk_nhds hlG)).div
          (hden_cont.continuousAt.tendsto.comp hlX) hm_max.ne'
      have hopt_max : optEffAll μ zBar (exzMax μ zBar) =
          effOfMoments v zBar (exzMax μ zBar) (IAllMax μ zBar (exzMax μ zBar)) := by
        rw [(optEffAll_cases_of_zBar_neg h hq_max hz.2).1]
        simp only [hI_lt.not_ge, ↓reduceIte]; rfl
      rw [hopt_max]
      exact hE_lim.congr' (hev_eq.mono fun _ h ↦ h.symm)
    obtain ⟨uMid, huMid, hxMid_eq⟩ := hsurj xMid ⟨hx₁.1.trans_lt hxMid_gt, hxMid_lt⟩
    have hev_le : ∀ᶠ u in 𝓝[>] 0, optEffAll μ zBar (xBranch μ zBar u) ≤ optEffAll μ zBar xMid := by
      filter_upwards [Ioo_mem_nhdsGT huMid.1] with u hu
      have hu_ioc : u ∈ Ioc 0 uMax := ⟨hu.1, hu.2.le.trans huMid.2.le⟩
      have hu2_ioc : u / 2 ∈ Ioc 0 uMax := ⟨half_pos hu.1, (half_lt_self hu.1).le.trans hu_ioc.2⟩
      have hx_mem : xBranch μ zBar u ∈ Ico 0 (exzMax μ zBar) :=
        ⟨(mem_feasibleInputSpace_iff.mp (hfeas_g u hu_ioc).1).2.2.1,
          (hX_anti hu2_ioc hu_ioc (half_lt_self hu.1)).trans_le
            (mem_feasibleInputSpace_iff.mp (hfeas_g (u / 2) hu2_ioc).1).2.2.2⟩
      exact (hIco hmid_mem hx_mem (hxMid_eq ▸ hX_anti hu_ioc ⟨huMid.1, huMid.2.le⟩ hu.2)).le
    exact lt_of_le_of_lt (le_of_tendsto hlim_E hev_le) hlt_mid

/-- **Theorem 3 (`\label{thm:opt_eff_monotonicity}`, `rev2.tex:1744-1753`)**: for any symmetric
positive density `μ` and fixed `zBar ∈ (-1, 1)`, the optimal unconstrained efficiency
`optEffAll μ zBar` is strictly decreasing in `xzBar` on `[0, exzMax μ zBar]`. -/
theorem strictAntiOn_optEffAll {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) {zBar : ℝ} (hz : zBar ∈ Ioo (-1 : ℝ) 1) :
    StrictAntiOn (optEffAll μ zBar) (Icc 0 (exzMax μ zBar)) := by
  have _ := h.isNegInvariant
  have hμ := h.isCenteredFiniteVar
  rcases lt_trichotomy zBar 0 with hz_neg | rfl | hz_pos
  · exact strictAntiOn_optEffAll_of_zBar_neg h ⟨hz.1, hz_neg⟩
  · intro x₁ hx₁ x₂ hx₂ hlt
    rw [optEffAll_eq_of_zBar_zero h hx₁, optEffAll_eq_of_zBar_zero h hx₂]
    have hsq : x₁ ^ 2 < x₂ ^ 2 := by nlinarith [hx₁.1, hx₂.1]
    linarith
  · have hanti_neg := strictAntiOn_optEffAll_of_zBar_neg h
      (⟨by linarith [hz.2], neg_lt_zero.mpr hz_pos⟩ : -zBar ∈ Ioo (-1 : ℝ) 0)
    rw [exzMax_neg_eq hμ ⟨hz.1.le, hz.2.le⟩] at hanti_neg
    intro x₁ hx₁ x₂ hx₂ hlt
    have hq₁ : (zBar, x₁) ∈ feasibleInputSpace μ :=
      mem_feasibleInputSpace_iff.mpr ⟨hz.1, hz.2, hx₁.1, hx₁.2⟩
    have hq₂ : (zBar, x₂) ∈ feasibleInputSpace μ :=
      mem_feasibleInputSpace_iff.mpr ⟨hz.1, hz.2, hx₂.1, hx₂.2⟩
    rw [← optEffAll_neg_zBar hμ hq₁, ← optEffAll_neg_zBar hμ hq₂]
    exact hanti_neg hx₁ hx₂ hlt

/-- **Theorem 3 (`\label{thm:opt_eff_monotonicity}`) — Design Form (`eff`)**: for `0 ≤ xz₁ < xz₂
≤ exzMax μ zBar`, any `eff`-optimal unconstrained designs `p₁` at `(zBar, xz₁)` and `p₂` at
`(zBar, xz₂)` satisfy `eff μ p₂ < eff μ p₁`. -/
theorem thm_opt_eff_monotonicity {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) {zBar xz₁ xz₂ : ℝ} (hz : zBar ∈ Ioo (-1 : ℝ) 1)
    (hxz₁ : 0 ≤ xz₁) (hlt : xz₁ < xz₂) (hxz₂ : xz₂ ≤ exzMax μ zBar) {p₁ p₂ : ℝ → ℝ}
    (hp₁ : IsFeasibleFor μ allDesigns zBar xz₁ p₁)
    (hp₁_opt : ∀ q, IsFeasibleFor μ allDesigns zBar xz₁ q → eff μ q ≤ eff μ p₁)
    (hp₂ : IsFeasibleFor μ allDesigns zBar xz₂ p₂)
    (hp₂_opt : ∀ q, IsFeasibleFor μ allDesigns zBar xz₂ q → eff μ q ≤ eff μ p₂) :
    eff μ p₂ < eff μ p₁ := by
  have _ := h.noAtoms
  have hμ := h.isCenteredFiniteVar
  have hq₁ : (zBar, xz₁) ∈ feasibleInputSpace μ :=
    mem_feasibleInputSpace_iff.mpr ⟨hz.1, hz.2, hxz₁, hlt.le.trans hxz₂⟩
  have hq₂ : (zBar, xz₂) ∈ feasibleInputSpace μ :=
    mem_feasibleInputSpace_iff.mpr ⟨hz.1, hz.2, hxz₁.trans hlt.le, hxz₂⟩
  rw [eff_eq_optEffAll_of_isOptimal hμ hq₁ hp₁ hp₁_opt,
    eff_eq_optEffAll_of_isOptimal hμ hq₂ hp₂ hp₂_opt]
  exact strictAntiOn_optEffAll h hz ⟨hxz₁, hlt.le.trans hxz₂⟩ ⟨hxz₁.trans hlt.le, hxz₂⟩ hlt

/-- **Theorem 3 (`\label{thm:opt_eff_monotonicity}`) — D-Optimality Form (`psiD`)**: for `0 ≤ xz₁
< xz₂ ≤ exzMax μ zBar`, any D-optimal unconstrained designs `p₁` at `(zBar, xz₁)` and `p₂` at
`(zBar, xz₂)` satisfy `eff μ p₂ < eff μ p₁`. -/
theorem thm_opt_eff_monotonicity_psiD {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) {zBar xz₁ xz₂ : ℝ} (hz : zBar ∈ Ioo (-1 : ℝ) 1)
    (hxz₁ : 0 ≤ xz₁) (hlt : xz₁ < xz₂) (hxz₂ : xz₂ ≤ exzMax μ zBar) {p₁ p₂ : ℝ → ℝ}
    (hp₁_opt : IsOptimalDesign μ (allDesigns ∩ {q | 0 < (infoMatrix μ q).det}) psiD zBar xz₁ p₁)
    (hp₂_opt : IsOptimalDesign μ (allDesigns ∩ {q | 0 < (infoMatrix μ q).det}) psiD zBar xz₂ p₂) :
    eff μ p₂ < eff μ p₁ := by
  have _ := h.noAtoms
  have hμ := h.isCenteredFiniteVar
  have hq₁ : (zBar, xz₁) ∈ feasibleInputSpace μ :=
    mem_feasibleInputSpace_iff.mpr ⟨hz.1, hz.2, hxz₁, hlt.le.trans hxz₂⟩
  have hq₂ : (zBar, xz₂) ∈ feasibleInputSpace μ :=
    mem_feasibleInputSpace_iff.mpr ⟨hz.1, hz.2, hxz₁.trans hlt.le, hxz₂⟩
  rw [eff_eq_optEffAll_of_isOptimal_psiD hμ hq₁ hp₁_opt,
    eff_eq_optEffAll_of_isOptimal_psiD hμ hq₂ hp₂_opt]
  exact strictAntiOn_optEffAll h hz ⟨hxz₁, hlt.le.trans hxz₂⟩ ⟨hxz₁.trans hlt.le, hxz₂⟩ hlt

end Theorem3

end Papers.arxiv_2202_12511

