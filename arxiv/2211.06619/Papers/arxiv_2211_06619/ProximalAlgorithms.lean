module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Huibin Chang, Li Yang, Stefano Marchesini, "Fast Iterative Algorithms for Blind Phase Retrieval: A
survey", arXiv:2211.06619 (v1), https://arxiv.org/abs/2211.06619. Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2211_06619.AlternatingProjection

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Proximal Algorithms (PHeBIE and Proximal Ptychography Variant) for BPR

Formalization of Section 3.3 of Chang, Yang, and Marchesini (`arXiv:2211.06619v1`):
- $\ell^\infty$-norm ball constraint sets and closed-form projections: `infBallSet`, `infBallProj`
  (`infBallProj_eq_self_of_mem`, `isMinOn_weighted_infBallProj`, `isMinOn_infBallProj`,
  `eq_infBallProj_of_norm_sub_le`).
- Partial gradients and PHeBIE Lipschitz moduli (`ptychoGradW`, `ptychoGradU`,
  `ptychoGradW_eq_sum`, `ptychoGradU_eq_sum`, `phebieLipW`, `phebieLipU`,
  `lipschitz_ptychoGradW`, `lipschitz_ptychoGradU`).
- PHeBIE Step 1 updates and sufficient descent (`phebieStepW`, `phebieStepU`,
  `phebie_step1_w_descent`, `phebie_step1_u_descent`), literal paper formula comparison and
  counterexample (`phebieGradWPaper`, `phebieStepWPaper`,
  `erratum_phebie_step1_gradient_counterexample`), PHeBIE Step 2 exact optimality
  (`phebie_step2_isMinOn`), and the proximal ptychography variant (`proxPtychoStep1Set`,
  `isMinOn_proxPtycho_subproblem_iff`).

## Main declarations

- `Papers.arxiv_2211_06619.infBallSet`, `Papers.arxiv_2211_06619.infBallProj`,
  `Papers.arxiv_2211_06619.infBallProj_eq_self_of_mem`,
  `Papers.arxiv_2211_06619.isMinOn_weighted_infBallProj`,
  `Papers.arxiv_2211_06619.isMinOn_infBallProj`,
  `Papers.arxiv_2211_06619.eq_infBallProj_of_norm_sub_le`.
- `Papers.arxiv_2211_06619.ptychoGradW`, `Papers.arxiv_2211_06619.ptychoGradU`,
  `Papers.arxiv_2211_06619.phebieLipW`, `Papers.arxiv_2211_06619.phebieLipU`,
  `Papers.arxiv_2211_06619.lipschitz_ptychoGradW`,
  `Papers.arxiv_2211_06619.lipschitz_ptychoGradU`.
- `Papers.arxiv_2211_06619.phebieStepW`, `Papers.arxiv_2211_06619.phebieStepU`,
  `Papers.arxiv_2211_06619.phebie_step1_w_descent`,
  `Papers.arxiv_2211_06619.phebie_step1_u_descent`,
  `Papers.arxiv_2211_06619.phebieGradWPaper`, `Papers.arxiv_2211_06619.phebieStepWPaper`,
  `Papers.arxiv_2211_06619.erratum_phebie_step1_gradient_counterexample`,
  `Papers.arxiv_2211_06619.phebie_step2_isMinOn`,
  `Papers.arxiv_2211_06619.proxPtychoStep1Set`,
  `Papers.arxiv_2211_06619.isMinOn_proxPtycho_subproblem_iff`.

## Source correspondence

`main_arxiv.tex` (`arXiv:2211.06619v1`), Section 3.3:
- `\label{eqLS}`,
  `\label{eq:proximal-ptycho}`: `infBallSet`, `infBallProj`, `isMinOn_infBallProj`,
  `lipschitz_ptychoGradW`, `lipschitz_ptychoGradU`, `phebie_step1_w_descent`,
  `phebie_step1_u_descent`, `phebieGradWPaper`, `phebieStepWPaper`,
  `erratum_phebie_step1_gradient_counterexample`, `phebie_step2_isMinOn`, `proxPtychoStep1Set`,
  `isMinOn_proxPtycho_subproblem_iff`.

## Formalization Notes

- **PHeBIE Step 1 gradient (`\label{eq:PGM-step1}`, lines 578–579)**: prints
  `\mathcal F^{-1}(w^k \circ \mathcal S_j u^k - \Psi_j^k)` and
  `\mathcal F^{-1}(w^{k+1} \circ \mathcal S_j u^k - \Psi_j^k)` instead of
  `w^k \circ \mathcal S_j u^k - \mathcal F^{-1}\Psi_j^k` and
  `w^{k+1} \circ \mathcal S_j u^k - \mathcal F^{-1}\Psi_j^k`. At the exact global minimizer of
  `\label{eqLS}` on the 3-frame ptychography witness (`ptychoOp (ZMod.unitaryDFT 2)`), the true
  gradient `ptychoGradW` vanishes so `phebieStepW` fixes `w`, whereas `phebieGradWPaper` is
  nonzero and `phebieStepWPaper` increases `ptychoLSObj` strictly from `0`
  (`erratum_phebie_step1_gradient_counterexample`).
-/

public section

noncomputable section

open scoped BigOperators InnerProductSpace Matrix NNReal ZMod

namespace Papers.arxiv_2211_06619

/-! ### 1. Section 3.3: Proximal Algorithms (PHeBIE and Variant) -/

section InfBallDefs

/-- Closed $\ell^\infty$-norm ball $\mathscr X = \{x \in \mathbb C^\iota : \forall t,\,
\|x(t)\| \le C\}$. -/
def infBallSet {ι : Type*} (C : ℝ) : Set (EuclideanSpace ℂ ι) := {x | ∀ t, ‖x t‖ ≤ C}

theorem infBallSet_def {ι : Type*} (C : ℝ) :
    infBallSet (ι := ι) C = {x | ∀ t, ‖x t‖ ≤ C} := by rfl

@[simp, grind =] theorem mem_infBallSet_iff {ι : Type*} {C : ℝ} {x : EuclideanSpace ℂ ι} :
    x ∈ infBallSet C ↔ ∀ t, ‖x t‖ ≤ C := Iff.rfl

/-- `infBallSet C` is convex. -/
theorem convex_infBallSet {ι : Type*} (C : ℝ) : Convex ℝ (infBallSet (ι := ι) C) := by
  intro x hx y hy a b ha hb hab t
  calc ‖(a • x + b • y) t‖ = ‖(a : ℂ) * x t + (b : ℂ) * y t‖ := by simp [Complex.real_smul]
    _ ≤ ‖(a : ℂ) * x t‖ + ‖(b : ℂ) * y t‖ := norm_add_le _ _
    _ = a * ‖x t‖ + b * ‖y t‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha,
          Real.norm_of_nonneg hb]
    _ ≤ a * C + b * C := add_le_add (mul_le_mul_of_nonneg_left (hx t) ha)
        (mul_le_mul_of_nonneg_left (hy t) hb)
    _ = (a + b) * C := by ring
    _ = C := by rw [hab, one_mul]

/-- `infBallSet C` is topologically closed. -/
theorem isClosed_infBallSet {ι : Type*} (C : ℝ) : IsClosed (infBallSet (ι := ι) C) := by
  rw [show infBallSet (ι := ι) C = ⋂ t : ι, {x : EuclideanSpace ℂ ι | ‖x t‖ ≤ C} by ext x; simp]
  exact isClosed_iInter fun t ↦ isClosed_le ((PiLp.continuous_apply 2 _ t).norm) continuous_const

/-- Closed-form $\ell^\infty$-ball projection $\mathrm{Proj}(w; C)(t) = \min\{C, |w(t)|\}\,
\mathrm{sign}(w(t))$ (line 560 of `main_arxiv.tex`). -/
def infBallProj {ι : Type*} (C : ℝ) (c : ℂ) (w : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun t ↦ ((min C ‖w t‖ : ℝ) : ℂ) * unitPhase c (w t)

theorem infBallProj_def {ι : Type*} (C : ℝ) (c : ℂ) (w : EuclideanSpace ℂ ι) :
    infBallProj C c w =
      WithLp.toLp 2 fun t ↦ ((min C ‖w t‖ : ℝ) : ℂ) * unitPhase c (w t) := by rfl

@[simp, grind =] theorem infBallProj_apply {ι : Type*} (C : ℝ) (c : ℂ)
    (w : EuclideanSpace ℂ ι) (t : ι) :
    infBallProj C c w t = ((min C ‖w t‖ : ℝ) : ℂ) * unitPhase c (w t) := by rfl

/-- When `0 ≤ C`, `infBallProj C c w` is independent of the zero-phase fallback `c`. -/
theorem infBallProj_indep_of_phase {ι : Type*} {C : ℝ} (hC : 0 ≤ C) (c₁ c₂ : ℂ)
    (w : EuclideanSpace ℂ ι) : infBallProj C c₁ w = infBallProj C c₂ w := by
  ext t; rw [infBallProj_apply, infBallProj_apply]
  by_cases hw : w t = 0
  · rw [hw, norm_zero, min_eq_right hC, Complex.ofReal_zero, zero_mul, zero_mul]
  · rw [unitPhase_of_ne_zero c₁ hw, unitPhase_of_ne_zero c₂ hw]

/-- `infBallProj C c w` belongs to `infBallSet C` whenever `0 ≤ C` and `‖c‖ = 1`. -/
theorem infBallProj_mem {ι : Type*} {C : ℝ} (hC : 0 ≤ C) {c : ℂ} (hc : ‖c‖ = 1)
    (w : EuclideanSpace ℂ ι) : infBallProj C c w ∈ infBallSet C := fun t ↦ by
  rw [infBallProj_apply, norm_mul_unitPhase hc (le_min hC (norm_nonneg _))]
  exact min_le_left C ‖w t‖

/-- If `w ∈ infBallSet C`, then `infBallProj C c w = w`. -/
theorem infBallProj_eq_self_of_mem {ι : Type*} {C : ℝ} (c : ℂ) {w : EuclideanSpace ℂ ι}
    (hw : w ∈ infBallSet C) : infBallProj C c w = w := by
  ext t; rw [infBallProj_apply, min_eq_right (hw t), norm_mul_unitPhase_eq_self]

private lemma scalar_infBallProj_sub_le {C : ℝ} (hC : 0 ≤ C) {c : ℂ} (hc : ‖c‖ = 1)
    (z x : ℂ) (hx : ‖x‖ ≤ C) :
    ‖((min C ‖z‖ : ℝ) : ℂ) * unitPhase c z - z‖ ^ 2 ≤ ‖x - z‖ ^ 2 ∧
      (‖x - z‖ ^ 2 ≤ ‖((min C ‖z‖ : ℝ) : ℂ) * unitPhase c z - z‖ ^ 2 →
        x = ((min C ‖z‖ : ℝ) : ℂ) * unitPhase c z) := by
  have hm_nn : 0 ≤ min C ‖z‖ := le_min hC (norm_nonneg z)
  have h1 : ‖((min C ‖z‖ : ℝ) : ℂ) * unitPhase c z - z‖ ^ 2 = (min C ‖z‖ - ‖z‖) ^ 2 :=
    norm_mul_unitPhase_sub_sq hc hm_nn z
  have h2 : (min C ‖z‖ - ‖z‖) ^ 2 ≤ (‖x‖ - ‖z‖) ^ 2 := by
    rcases le_total C ‖z‖ with hCz | hzC
    · rw [min_eq_left hCz]
      have : 0 ≤ ‖z‖ - C := sub_nonneg.mpr hCz
      have : ‖z‖ - C ≤ ‖z‖ - ‖x‖ := by linarith
      nlinarith
    · rw [min_eq_right hzC, sub_self, zero_pow two_ne_zero]; exact sq_nonneg _
  have h3 := norm_sub_ge_norm_sub_norm x z
  refine ⟨by linarith, fun hle ↦ ?_⟩
  have hrad_eq : (min C ‖z‖ - ‖z‖) ^ 2 = (‖x‖ - ‖z‖) ^ 2 := by linarith
  have hnorm_eq : ‖x‖ = min C ‖z‖ := by
    rcases le_total C ‖z‖ with hCz | hzC
    · rw [min_eq_left hCz] at hrad_eq ⊢
      have hsq : (‖z‖ - ‖x‖) ^ 2 = (‖z‖ - C) ^ 2 := by linarith
      linarith [(sq_eq_sq₀ (by linarith : 0 ≤ ‖z‖ - ‖x‖) (sub_nonneg.mpr hCz)).mp hsq]
    · rw [min_eq_right hzC, sub_self, zero_pow two_ne_zero] at hrad_eq
      rw [min_eq_right hzC]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hrad_eq.symm)
  by_cases hz : z = 0
  · subst hz; rw [norm_zero, min_eq_right hC] at hnorm_eq ⊢
    rw [norm_eq_zero.mp hnorm_eq, Complex.ofReal_zero, zero_mul]
  · by_contra hne
    linarith [norm_sub_gt_norm_sub_norm (c := c) hz (by rwa [hnorm_eq])]

end InfBallDefs

section InfBallOptimality
variable {ι : Type*} [Fintype ι]

/-- For `0 ≤ C`, `x ∈ infBallSet C ↔ lInfNorm x ≤ C`. -/
theorem mem_infBallSet_iff_lInfNorm_le {C : ℝ} (hC : 0 ≤ C) {x : EuclideanSpace ℂ ι} :
    x ∈ infBallSet C ↔ lInfNorm x ≤ C :=
  (lInfNorm_le_iff x hC).symm

/-- **Weighted diagonal box-projection theorem**: for strictly positive weights `a : ι → ℝ`,
`0 ≤ C`, and `‖c‖ = 1`, `infBallProj C c w` uniquely minimizes `x ↦ ∑ t, a t * ‖x t - w t‖ ^ 2`
over `infBallSet C`. -/
theorem isMinOn_weighted_infBallProj {a : ι → ℝ} (ha : ∀ t, 0 < a t) {C : ℝ} (hC : 0 ≤ C)
    {c : ℂ} (hc : ‖c‖ = 1) (w : EuclideanSpace ℂ ι) :
    IsMinOn (fun x ↦ ∑ t : ι, a t * ‖x t - w t‖ ^ 2) (infBallSet C) (infBallProj C c w) ∧
      ∀ x ∈ infBallSet C,
        ∑ t : ι, a t * ‖x t - w t‖ ^ 2 ≤
          ∑ t : ι, a t * ‖infBallProj C c w t - w t‖ ^ 2 →
        x = infBallProj C c w := by
  refine ⟨fun x hx ↦ Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left
    (scalar_infBallProj_sub_le hC hc (w t) (x t) (hx t)).1 (ha t).le, fun x hx hle ↦ ?_⟩
  have hge : ∀ t ∈ Finset.univ,
      0 ≤ a t * (‖x t - w t‖ ^ 2 - ‖infBallProj C c w t - w t‖ ^ 2) := fun t _ ↦
    mul_nonneg (ha t).le (sub_nonneg.mpr (scalar_infBallProj_sub_le hC hc (w t) (x t) (hx t)).1)
  have hsum0 : ∑ t : ι, a t * (‖x t - w t‖ ^ 2 - ‖infBallProj C c w t - w t‖ ^ 2) = 0 := by
    have hge_sum := Finset.sum_nonneg hge
    have hle_sum : ∑ t : ι, a t * (‖x t - w t‖ ^ 2 - ‖infBallProj C c w t - w t‖ ^ 2) ≤ 0 := by
      simpa only [mul_sub, Finset.sum_sub_distrib, sub_nonpos] using hle
    linarith
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hge).mp hsum0
  ext t
  have ht := (mul_eq_zero.mp (hall t (Finset.mem_univ t))).resolve_left (ha t).ne'
  exact (scalar_infBallProj_sub_le hC hc (w t) (x t) (hx t)).2 (sub_eq_zero.mp ht).le

/-- **Closed-form Euclidean projection onto `infBallSet C`** (lines 560–565). -/
theorem isMinOn_infBallProj {C : ℝ} (hC : 0 ≤ C) {c : ℂ} (hc : ‖c‖ = 1)
    (w : EuclideanSpace ℂ ι) :
    IsMinOn (fun x ↦ (1 / 2 : ℝ) * ‖x - w‖ ^ 2) (infBallSet C) (infBallProj C c w) := by
  have hw := (isMinOn_weighted_infBallProj (a := fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num)
    hC hc w).1
  intro x hx
  simpa only [EuclideanSpace.norm_sq_eq, Finset.mul_sum, PiLp.sub_apply] using hw hx

/-- Uniqueness of the Euclidean projection `infBallProj C c w` onto `infBallSet C`. -/
theorem eq_infBallProj_of_norm_sub_le {C : ℝ} (hC : 0 ≤ C) {c : ℂ} (hc : ‖c‖ = 1)
    {w x : EuclideanSpace ℂ ι} (hx : x ∈ infBallSet C)
    (hle : ‖x - w‖ ≤ ‖infBallProj C c w - w‖) : x = infBallProj C c w := by
  refine (isMinOn_weighted_infBallProj (a := fun _ ↦ 1) (fun _ ↦ one_pos) hC hc w).2 x hx ?_
  simpa only [one_mul, ← PiLp.sub_apply, ← EuclideanSpace.norm_sq_eq] using
    pow_le_pow_left₀ (norm_nonneg _) hle 2

private lemma palm_proj_descent {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] (L : EuclideanSpace ℂ ι →L[ℂ] G) (Ψ : G) {C μ M : ℝ} {c : ℂ}
    (hC : 0 ≤ C) (hc : ‖c‖ = 1) (hμ : 0 < μ) (hM : ∀ d, ‖L d‖ ^ 2 ≤ M * ‖d‖ ^ 2)
    {x : EuclideanSpace ℂ ι} (hx : x ∈ infBallSet C) :
    let xNext := infBallProj C c (x - ((1 / μ : ℝ) : ℂ) • L.adjoint (L x - Ψ))
    (1 / 2 : ℝ) * ‖Ψ - L xNext‖ ^ 2 + ((μ - M) / 2) * ‖xNext - x‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖Ψ - L x‖ ^ 2 := by
  intro xNext
  set g := L.adjoint (L x - Ψ)
  set v := x - ((1 / μ : ℝ) : ℂ) • g
  have hmin : (1 / 2 : ℝ) * ‖xNext - v‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖x - v‖ ^ 2 :=
    isMinOn_infBallProj hC hc v hx
  rw [show xNext - v = (xNext - x) + ((1 / μ : ℝ) : ℂ) • g by simp [v]; abel,
    show x - v = ((1 / μ : ℝ) : ℂ) • g by simp [v], norm_add_complex_sq] at hmin
  have hsmul : (⟪xNext - x, ((1 / μ : ℝ) : ℂ) • g⟫_ℂ).re = (1 / μ) * (⟪g, xNext - x⟫_ℂ).re := by
    rw [inner_smul_right, Complex.re_ofReal_mul, ← Complex.conj_re, inner_conj_symm]
  rw [hsmul] at hmin
  have hlin := mul_le_mul_of_nonneg_left hmin hμ.le
  have h1 : μ * ((1 / 2 : ℝ) * (‖xNext - x‖ ^ 2 + 2 * (1 / μ * (⟪g, xNext - x⟫_ℂ).re) +
      ‖((1 / μ : ℝ) : ℂ) • g‖ ^ 2)) =
      (μ / 2) * ‖xNext - x‖ ^ 2 + (⟪g, xNext - x⟫_ℂ).re +
        (μ / 2) * ‖((1 / μ : ℝ) : ℂ) • g‖ ^ 2 := by field_simp [hμ.ne']
  have hquad : (1 / 2 : ℝ) * ‖Ψ - L xNext‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖Ψ - L x‖ ^ 2 + (⟪g, xNext - x⟫_ℂ).re + (M / 2) * ‖xNext - x‖ ^ 2 := by
    rw [show Ψ - L xNext = (Ψ - L x) - L (xNext - x) by rw [map_sub]; abel, norm_sub_complex_sq]
    have hadj : (⟪Ψ - L x, L (xNext - x)⟫_ℂ).re = -(⟪g, xNext - x⟫_ℂ).re := by
      rw [← ContinuousLinearMap.adjoint_inner_left, show Ψ - L x = -(L x - Ψ) by abel, map_neg,
        inner_neg_left, Complex.neg_re]
    linarith [hM (xNext - x)]
  linarith

end InfBallOptimality

section PHeBIE
variable {ιJ α β : Type*} [Fintype ιJ] [Fintype α] [Fintype β]

/-- Partial gradient of `ptychoLSObj` with respect to `w`. -/
def ptychoGradW (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (σ : ιJ → α → β)
    (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β) (Ψ : EuclideanSpace ℂ (ιJ × α)) :
    EuclideanSpace ℂ α :=
  (ptychoAu F σ u).adjoint (ptychoOp F σ w u - Ψ)

theorem ptychoGradW_def (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (σ : ιJ → α → β)
    (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β) (Ψ : EuclideanSpace ℂ (ιJ × α)) :
    ptychoGradW F σ w u Ψ = (ptychoAu F σ u).adjoint (ptychoOp F σ w u - Ψ) := by rfl

/-- Partial gradient of `ptychoLSObj` with respect to `u`. -/
def ptychoGradU (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (σ : ιJ → α → β)
    (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β) (Ψ : EuclideanSpace ℂ (ιJ × α)) :
    EuclideanSpace ℂ β :=
  (ptychoAw F σ w).adjoint (ptychoOp F σ w u - Ψ)

theorem ptychoGradU_def (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (σ : ιJ → α → β)
    (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β) (Ψ : EuclideanSpace ℂ (ιJ × α)) :
    ptychoGradU F σ w u Ψ = (ptychoAw F σ w).adjoint (ptychoOp F σ w u - Ψ) := by rfl

omit [Fintype ιJ] in
private lemma frameOf_ptychoOp_sub
    (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (σ : ιJ → α → β)
    (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β) (Ψ : EuclideanSpace ℂ (ιJ × α)) (j : ιJ) :
    F.symm (frameOf (ptychoOp F σ w u - Ψ) j) =
      hadamard w (patchCLM (σ j) u) - F.symm (frameOf Ψ j) := by
  have hfr : frameOf (ptychoOp F σ w u - Ψ) j = ptychoFrame F σ j w u - frameOf Ψ j := by
    ext t
    rw [frameOf_apply, PiLp.sub_apply, ← frameOf_apply (ptychoOp F σ w u) j t, frameOf_ptychoOp,
      ← frameOf_apply Ψ j t, PiLp.sub_apply]
  rw [hfr, map_sub, ptychoFrame_def, LinearIsometryEquiv.symm_apply_apply]

/-- Explicit sum formula for `ptychoGradW`, matching `\label{eq:PGM-step1}` (line 578). -/
theorem ptychoGradW_eq_sum (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (σ : ιJ → α → β) (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β)
    (Ψ : EuclideanSpace ℂ (ιJ × α)) :
    ptychoGradW F σ w u Ψ =
      ∑ j : ιJ, hadamard (patchCLM (σ j) (vecConj u))
        (hadamard w (patchCLM (σ j) u) - F.symm (frameOf Ψ j)) := by
  rw [ptychoGradW_def, ptychoAu_adjoint]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [patchCLM_vecConj, frameOf_ptychoOp_sub]

/-- Explicit sum formula for `ptychoGradU`, matching `\label{eq:PGM-step1}` (line 579). -/
theorem ptychoGradU_eq_sum (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (σ : ιJ → α → β) (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β)
    (Ψ : EuclideanSpace ℂ (ιJ × α)) :
    ptychoGradU F σ w u Ψ =
      ∑ j : ιJ, patchAdjCLM (σ j) (hadamard (vecConj w)
        (hadamard w (patchCLM (σ j) u) - F.symm (frameOf Ψ j))) := by
  rw [ptychoGradU_def, ptychoAw_adjoint]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [frameOf_ptychoOp_sub]

/-- PHeBIE probe Lipschitz modulus $\big\|\sum_j |\mathcal S_j u|\big\|_\infty^2$ (line 583). -/
def phebieLipW (σ : ιJ → α → β) (u : EuclideanSpace ℂ β) : ℝ :=
  lInfNorm (WithLp.toLp 2 fun t ↦ ((∑ j : ιJ, ‖patchCLM (σ j) u t‖ : ℝ) : ℂ)) ^ 2

theorem phebieLipW_def (σ : ιJ → α → β) (u : EuclideanSpace ℂ β) :
    phebieLipW σ u =
      lInfNorm (WithLp.toLp 2 fun t ↦ ((∑ j : ιJ, ‖patchCLM (σ j) u t‖ : ℝ) : ℂ)) ^ 2 := by rfl

/-- PHeBIE sample Lipschitz modulus $\big\|\sum_j \mathcal S_j^T |w|\big\|_\infty^2$ (line 583). -/
def phebieLipU (σ : ιJ → α → β) (w : EuclideanSpace ℂ α) : ℝ :=
  lInfNorm (WithLp.toLp 2 fun k ↦ ((∑ j : ιJ, realPatchAdj (σ j) (vecAbs w) k : ℝ) : ℂ)) ^ 2

theorem phebieLipU_def (σ : ιJ → α → β) (w : EuclideanSpace ℂ α) :
    phebieLipU σ w =
      lInfNorm (WithLp.toLp 2 fun k ↦ ((∑ j : ιJ, realPatchAdj (σ j) (vecAbs w) k : ℝ) : ℂ)) ^ 2 :=
  by rfl

private lemma sum_sq_le_sq_sum_of_nonneg {κ : Type*} (s : Finset κ) {g : κ → ℝ}
    (hg : ∀ i ∈ s, 0 ≤ g i) : ∑ i ∈ s, g i ^ 2 ≤ (∑ i ∈ s, g i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    linarith [ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      mul_nonneg (mul_nonneg zero_le_two (hg a (Finset.mem_insert_self a s)))
        (Finset.sum_nonneg fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))]

private lemma realMulVec_norm_le {κ : Type*} [Fintype κ] {q : κ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hq : ∀ t, 0 ≤ q t) (hcoord : ∀ t, q t ≤ L) (d : EuclideanSpace ℂ κ) :
    ‖realMulVec q d‖ ≤ L * ‖d‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  rw [realMulVec_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (hq t)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hq t) (hcoord t) 2) (sq_nonneg _)

/-- Partial gradient Lipschitz bound for `ptychoGradW` with PHeBIE constant `phebieLipW σ u`. -/
theorem lipschitz_ptychoGradW (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (σ : ιJ → α → β) (u : EuclideanSpace ℂ β) (Ψ : EuclideanSpace ℂ (ιJ × α))
    (w₁ w₂ : EuclideanSpace ℂ α) :
    ‖ptychoGradW F σ w₁ u Ψ - ptychoGradW F σ w₂ u Ψ‖ ≤ phebieLipW σ u * ‖w₁ - w₂‖ := by
  have hdiff : ptychoGradW F σ w₁ u Ψ - ptychoGradW F σ w₂ u Ψ =
      realMulVec (fun t ↦ ∑ j : ιJ, vecNormSq u (σ j t)) (w₁ - w₂) := by
    rw [ptychoGradW_def, ptychoGradW_def, ← map_sub,
      show ptychoOp F σ w₁ u - Ψ - (ptychoOp F σ w₂ u - Ψ) = ptychoAu F σ u (w₁ - w₂) by
        rw [map_sub, ptychoAu_apply, ptychoAu_apply]; abel,
      ptychoAu_normal]
  have hcoord : ∀ t, ∑ j : ιJ, vecNormSq u (σ j t) ≤ phebieLipW σ u := fun t ↦ by
    rw [phebieLipW_def]
    simp_rw [vecNormSq_apply, patchCLM_apply]
    have h1 : ∑ j : ιJ, ‖u (σ j t)‖ ^ 2 ≤ (∑ j : ιJ, ‖u (σ j t)‖) ^ 2 :=
      sum_sq_le_sq_sum_of_nonneg Finset.univ fun _ _ ↦ norm_nonneg _
    have h2 := norm_apply_le_lInfNorm
      (WithLp.toLp 2 fun s ↦ ((∑ j : ιJ, ‖u (σ j s)‖ : ℝ) : ℂ)) t
    rw [PiLp.toLp_apply, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at h2
    exact h1.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) h2 2)
  rw [hdiff]
  exact realMulVec_norm_le (by rw [phebieLipW_def]; exact sq_nonneg _)
    (fun t ↦ Finset.sum_nonneg fun _ _ ↦ vecNormSq_nonneg u _) hcoord (w₁ - w₂)

/-- Partial gradient Lipschitz bound for `ptychoGradU` with PHeBIE constant `phebieLipU σ w`. -/
theorem lipschitz_ptychoGradU (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (σ : ιJ → α → β) (w : EuclideanSpace ℂ α) (Ψ : EuclideanSpace ℂ (ιJ × α))
    (u₁ u₂ : EuclideanSpace ℂ β) :
    ‖ptychoGradU F σ w u₁ Ψ - ptychoGradU F σ w u₂ Ψ‖ ≤ phebieLipU σ w * ‖u₁ - u₂‖ := by
  have hdiff : ptychoGradU F σ w u₁ Ψ - ptychoGradU F σ w u₂ Ψ =
      realMulVec (fun k ↦ ∑ j : ιJ, realPatchAdj (σ j) (vecNormSq w) k) (u₁ - u₂) := by
    rw [ptychoGradU_def, ptychoGradU_def, ← map_sub,
      show ptychoOp F σ w u₁ - Ψ - (ptychoOp F σ w u₂ - Ψ) = ptychoAw F σ w (u₁ - u₂) by
        rw [map_sub, ptychoAw_apply, ptychoAw_apply]; abel,
      ptychoAw_normal]
  have hcoord : ∀ k, ∑ j : ιJ, realPatchAdj (σ j) (vecNormSq w) k ≤ phebieLipU σ w := fun k ↦ by
    classical
    rw [phebieLipU_def]
    have hpatch : ∀ j : ιJ, realPatchAdj (σ j) (vecNormSq w) k ≤
        (realPatchAdj (σ j) (vecAbs w) k) ^ 2 := fun j ↦ by
      rw [realPatchAdj_apply, realPatchAdj_apply]
      simp_rw [vecNormSq_apply, vecAbs_apply]
      exact sum_sq_le_sq_sum_of_nonneg _ fun _ _ ↦ norm_nonneg _
    have hsum_nn : 0 ≤ ∑ j : ιJ, realPatchAdj (σ j) (vecAbs w) k :=
      Finset.sum_nonneg fun j _ ↦ by
        rw [realPatchAdj_apply]; exact Finset.sum_nonneg fun _ _ ↦ by rw [vecAbs_apply]; positivity
    have h1 : ∑ j : ιJ, realPatchAdj (σ j) (vecNormSq w) k ≤
        (∑ j : ιJ, realPatchAdj (σ j) (vecAbs w) k) ^ 2 :=
      (Finset.sum_le_sum fun j _ ↦ hpatch j).trans
        (sum_sq_le_sq_sum_of_nonneg Finset.univ fun j _ ↦ by
          rw [realPatchAdj_apply]
          exact Finset.sum_nonneg fun _ _ ↦ by rw [vecAbs_apply]; positivity)
    have h2 := norm_apply_le_lInfNorm
      (WithLp.toLp 2 fun s ↦ ((∑ j : ιJ, realPatchAdj (σ j) (vecAbs w) s : ℝ) : ℂ)) k
    rw [PiLp.toLp_apply, Complex.norm_real, Real.norm_of_nonneg hsum_nn] at h2
    exact h1.trans (pow_le_pow_left₀ hsum_nn h2 2)
  rw [hdiff]
  exact realMulVec_norm_le (by rw [phebieLipU_def]; exact sq_nonneg _) (fun k ↦ by
    classical
    exact Finset.sum_nonneg fun _ _ ↦ by
      rw [realPatchAdj_apply]; exact Finset.sum_nonneg fun _ _ ↦ vecNormSq_nonneg w _)
    hcoord (u₁ - u₂)

/-- PHeBIE Step 1 probe update `w^{k+1}` (`\label{eq:PGM-step1}`, line 578). -/
def phebieStepW (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (σ : ιJ → α → β)
    (Cw d₁ : ℝ) (c : ℂ) (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β)
    (Ψ : EuclideanSpace ℂ (ιJ × α)) : EuclideanSpace ℂ α :=
  infBallProj Cw c (w - ((1 / (d₁ * phebieLipW σ u) : ℝ) : ℂ) • ptychoGradW F σ w u Ψ)

theorem phebieStepW_def (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (σ : ιJ → α → β)
    (Cw d₁ : ℝ) (c : ℂ) (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β)
    (Ψ : EuclideanSpace ℂ (ιJ × α)) :
    phebieStepW F σ Cw d₁ c w u Ψ =
      infBallProj Cw c (w - ((1 / (d₁ * phebieLipW σ u) : ℝ) : ℂ) • ptychoGradW F σ w u Ψ) := by
  rfl

/-- PHeBIE Step 1 sample update `u^{k+1}` (`\label{eq:PGM-step1}`, line 579). -/
def phebieStepU (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (σ : ιJ → α → β)
    (Cu d₂ : ℝ) (c : ℂ) (wNext : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β)
    (Ψ : EuclideanSpace ℂ (ιJ × α)) : EuclideanSpace ℂ β :=
  infBallProj Cu c (u - ((1 / (d₂ * phebieLipU σ wNext) : ℝ) : ℂ) • ptychoGradU F σ wNext u Ψ)

theorem phebieStepU_def (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (σ : ιJ → α → β)
    (Cu d₂ : ℝ) (c : ℂ) (wNext : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β)
    (Ψ : EuclideanSpace ℂ (ιJ × α)) :
    phebieStepU F σ Cu d₂ c wNext u Ψ =
      infBallProj Cu c
        (u - ((1 / (d₂ * phebieLipU σ wNext) : ℝ) : ℂ) • ptychoGradU F σ wNext u Ψ) := by rfl

/-- Literal paper probe gradient appearing inside `\label{eq:PGM-step1}` (line 578), where
`\mathcal F^{-1}` wraps the difference `w^k \circ \mathcal S_j u^k - \Psi_j^k`. -/
def phebieGradWPaper (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (σ : ιJ → α → β)
    (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β) (Ψ : EuclideanSpace ℂ (ιJ × α)) :
    EuclideanSpace ℂ α :=
  ∑ j : ιJ, hadamard (patchCLM (σ j) (vecConj u))
    (F.symm (hadamard w (patchCLM (σ j) u) - frameOf Ψ j))

theorem phebieGradWPaper_def (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (σ : ιJ → α → β)
    (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β) (Ψ : EuclideanSpace ℂ (ιJ × α)) :
    phebieGradWPaper F σ w u Ψ =
      ∑ j : ιJ, hadamard (patchCLM (σ j) (vecConj u))
        (F.symm (hadamard w (patchCLM (σ j) u) - frameOf Ψ j)) := by rfl

/-- Literal PHeBIE Step 1 probe update constructed from `phebieGradWPaper` (line 578). -/
def phebieStepWPaper (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (σ : ιJ → α → β)
    (Cw d₁ : ℝ) (c : ℂ) (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β)
    (Ψ : EuclideanSpace ℂ (ιJ × α)) : EuclideanSpace ℂ α :=
  infBallProj Cw c (w - ((1 / (d₁ * phebieLipW σ u) : ℝ) : ℂ) • phebieGradWPaper F σ w u Ψ)

theorem phebieStepWPaper_def (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (σ : ιJ → α → β)
    (Cw d₁ : ℝ) (c : ℂ) (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β)
    (Ψ : EuclideanSpace ℂ (ιJ × α)) :
    phebieStepWPaper F σ Cw d₁ c w u Ψ =
      infBallProj Cw c
        (w - ((1 / (d₁ * phebieLipW σ u) : ℝ) : ℂ) • phebieGradWPaper F σ w u Ψ) := by rfl

/-- **Erratum counterexample for PHeBIE Step 1 gradient (`\label{eq:PGM-step1}`, lines 578–579)**:
at the exact global minimizer `(probeWitness, sampleWitness, ptychoOp ...)` of `\label{eqLS}`
(`Cw = 2`, `Cu = 4`, `d₁ = 1`), the true gradient `ptychoGradW` vanishes so `phebieStepW` fixes
`probeWitness`, whereas `phebieGradWPaper` is nonzero and `phebieStepWPaper` moves off
`probeWitness`, strictly increasing `ptychoLSObj` from `0`. -/
theorem erratum_phebie_step1_gradient_counterexample :
    let F := ZMod.unitaryDFT 2
    let w₀ := probeWitness
    let u₀ := sampleWitness
    let Ψ := ptychoOp F witnessPatch w₀ u₀
    w₀ ∈ infBallSet 2 ∧ u₀ ∈ infBallSet 4 ∧
      ptychoLSObj F witnessPatch w₀ u₀ Ψ = 0 ∧
      ptychoGradW F witnessPatch w₀ u₀ Ψ = 0 ∧
      phebieStepW F witnessPatch 2 1 1 w₀ u₀ Ψ = w₀ ∧
      phebieGradWPaper F witnessPatch w₀ u₀ Ψ ≠ 0 ∧
      phebieStepWPaper F witnessPatch 2 1 1 w₀ u₀ Ψ ≠ w₀ ∧
      0 < ptychoLSObj F witnessPatch (phebieStepWPaper F witnessPatch 2 1 1 w₀ u₀ Ψ) u₀ Ψ := by
  intro F w₀ u₀ Ψ
  have hZ2 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  have hZ4 : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  have hF3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  have hw00 : w₀ 0 = 1 := by simp [w₀]
  have hw01 : w₀ 1 = 1 + Complex.I := by simp [w₀, show (1 : ZMod 2) ≠ 0 by decide]
  have hu00 : u₀ 0 = 1 := by simp [u₀]
  have hu01 : u₀ 1 = 2 := by simp [u₀, show (1 : ZMod 4) ≠ 0 by decide]
  have hu02 : u₀ 2 = 1 := by
    simp [u₀, show (2 : ZMod 4) ≠ 0 by decide, show (2 : ZMod 4) ≠ 1 by decide]
  have hu03 : u₀ 3 = 3 := by
    simp [u₀, show (3 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 1 by decide,
      show (3 : ZMod 4) ≠ 2 by decide]
  have hp00 : witnessPatch 0 0 = 0 := by rw [witnessPatch_def]; decide
  have hp01 : witnessPatch 0 1 = 1 := by rw [witnessPatch_def]; decide
  have hp10 : witnessPatch 1 0 = 1 := by rw [witnessPatch_def]; decide
  have hp11 : witnessPatch 1 1 = 2 := by rw [witnessPatch_def]; decide
  have hp20 : witnessPatch 2 0 = 2 := by rw [witnessPatch_def]; decide
  have hp21 : witnessPatch 2 1 = 3 := by rw [witnessPatch_def]; decide
  have hw_mem : w₀ ∈ infBallSet 2 := fun t ↦ (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp <| by
    rw [Complex.sq_norm, Complex.normSq_apply]
    rcases hZ2 t with rfl | rfl <;> [rw [hw00]; rw [hw01]] <;> norm_num
  have hu_mem : u₀ ∈ infBallSet 4 := fun k ↦ (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp <| by
    rw [Complex.sq_norm, Complex.normSq_apply]
    rcases hZ4 k with rfl | rfl | rfl | rfl <;> [rw [hu00]; rw [hu01]; rw [hu02]; rw [hu03]] <;>
      norm_num
  have hobj0 : ptychoLSObj F witnessPatch w₀ u₀ Ψ = 0 := by
    rw [ptychoLSObj_eq_half_norm_sub_sq, show Ψ = ptychoOp F witnessPatch w₀ u₀ from rfl,
      sub_self, norm_zero]; norm_num
  have hgrad0 : ptychoGradW F witnessPatch w₀ u₀ Ψ = 0 := by
    rw [ptychoGradW_def, show Ψ = ptychoOp F witnessPatch w₀ u₀ from rfl, sub_self, map_zero]
  have hrep : phebieStepW F witnessPatch 2 1 1 w₀ u₀ Ψ = w₀ := by
    rw [phebieStepW_def, hgrad0, smul_zero, sub_zero]; exact infBallProj_eq_self_of_mem 1 hw_mem
  have him_grad : (phebieGradWPaper F witnessPatch w₀ u₀ Ψ 0).im = (7 / 2 : ℝ) * Real.sqrt 2 := by
    have hdiff : ∀ j : Fin 3,
        F.symm (hadamard w₀ (patchCLM (witnessPatch j) u₀) - frameOf Ψ j) =
          F.symm (hadamard w₀ (patchCLM (witnessPatch j) u₀)) -
            hadamard w₀ (patchCLM (witnessPatch j) u₀) := fun j ↦ by
      rw [map_sub, show Ψ = ptychoOp F witnessPatch w₀ u₀ from rfl, frameOf_ptychoOp,
        ptychoFrame_def, LinearIsometryEquiv.symm_apply_apply]
    have hsymm0 (x : EuclideanSpace ℂ (ZMod 2)) :
        (F.symm x 0).im = (Real.sqrt 2 / 2) * ((x 0).im + (x 1).im) := by
      rw [show F = ZMod.unitaryDFT 2 from rfl, ZMod.unitaryDFT_symm_apply, ZMod.invDFT_apply',
        neg_zero, ZMod.dft_apply_zero, show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
        Finset.sum_pair (by decide), smul_eq_mul]
      simp only [Nat.cast_ofNat]
      rw [show (Real.sqrt 2 : ℂ) * ((2 : ℂ)⁻¹ * (x 0 + x 1)) =
        ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (x 0 + x 1) by push_cast; ring,
        Complex.im_ofReal_mul, Complex.add_im]
    have hu0_re : ∀ j : Fin 3, patchCLM (witnessPatch j) (vecConj u₀) 0 =
        ((if j = 0 then (1 : ℝ) else if j = 1 then 2 else 1 : ℝ) : ℂ) := fun j ↦ by
      rw [patchCLM_apply, vecConj_apply]
      rcases hF3 j with rfl | rfl | rfl <;>
        [(rw [hp00, hu00]; simp); (rw [hp10, hu01]; norm_num); (rw [hp20, hu02]; norm_num)]
    have hx_im : ∀ j : Fin 3, (hadamard w₀ (patchCLM (witnessPatch j) u₀) 0).im = 0 ∧
        (hadamard w₀ (patchCLM (witnessPatch j) u₀) 1).im =
          if j = 0 then 2 else if j = 1 then 1 else 3 := fun j ↦ by
      simp only [hadamard_apply, patchCLM_apply]
      rcases hF3 j with rfl | rfl | rfl <;>
        [(rw [hw00, hw01, hp00, hp01, hu00, hu01]); (rw [hw00, hw01, hp10, hp11, hu01, hu02]);
          (rw [hw00, hw01, hp20, hp21, hu02, hu03])] <;> exact ⟨by norm_num, by norm_num⟩
    have hsum0 : (∑ j : Fin 3, hadamard (patchCLM (witnessPatch j) (vecConj u₀))
        (F.symm (hadamard w₀ (patchCLM (witnessPatch j) u₀) - frameOf Ψ j))) 0 =
        ∑ j : Fin 3, (hadamard (patchCLM (witnessPatch j) (vecConj u₀))
          (F.symm (hadamard w₀ (patchCLM (witnessPatch j) u₀) - frameOf Ψ j))) 0 :=
      (congrFun (WithLp.ofLp_sum 2 _ _ _) 0).trans (Finset.sum_apply 0 Finset.univ _)
    have hterm : ∀ j : Fin 3, ∀ r : ℝ, ((r : ℂ) *
        (F.symm (hadamard w₀ (patchCLM (witnessPatch j) u₀)) 0 -
          w₀ 0 * patchCLM (witnessPatch j) u₀ 0)).im =
        r * (Real.sqrt 2 / 2 * ((hadamard w₀ (patchCLM (witnessPatch j) u₀) 1).im)) :=
      fun j r ↦ by
        rw [← hadamard_apply, Complex.im_ofReal_mul, Complex.sub_im, hsymm0, (hx_im j).1,
          zero_add, sub_zero]
    rw [phebieGradWPaper_def, hsum0, Complex.im_sum]
    simp only [hadamard_apply, hdiff, PiLp.sub_apply, hu0_re]
    rw [show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [ite_true, (by decide : (1 : Fin 3) ≠ 0), ite_false, (by decide : (2 : Fin 3) ≠ 0),
      (by decide : (2 : Fin 3) ≠ 1)]
    rw [hterm 0 1, hterm 1 2, hterm 2 1, (hx_im 0).2, (hx_im 1).2, (hx_im 2).2]
    norm_num; ring
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hgrad_ne : phebieGradWPaper F witnessPatch w₀ u₀ Ψ ≠ 0 := fun h0 ↦ by
    have ht0 := congrArg (fun v : EuclideanSpace ℂ (ZMod 2) ↦ (v 0).im) h0
    simp only [PiLp.zero_apply, Complex.zero_im] at ht0; linarith [him_grad]
  have hLip_pos : 0 < phebieLipW witnessPatch u₀ := by
    have h1 : 0 < ∑ j : Fin 3, ‖patchCLM (witnessPatch j) u₀ 0‖ :=
      Finset.sum_pos' (fun _ _ ↦ norm_nonneg _)
        ⟨0, Finset.mem_univ 0, by rw [patchCLM_apply, hp00, hu00, norm_one]; exact one_pos⟩
    have h2 := norm_apply_le_lInfNorm
      (WithLp.toLp 2 fun t ↦ ((∑ j : Fin 3, ‖patchCLM (witnessPatch j) u₀ t‖ : ℝ) : ℂ)) 0
    rw [PiLp.toLp_apply, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at h2
    rw [phebieLipW_def]; exact pow_pos (lt_of_lt_of_le h1 h2) 2
  set wCand : EuclideanSpace ℂ (ZMod 2) :=
    w₀ - ((1 / (1 * phebieLipW witnessPatch u₀) : ℝ) : ℂ) • phebieGradWPaper F witnessPatch w₀ u₀ Ψ
  have hw00_im : (w₀ 0).im = 0 := by rw [hw00, Complex.one_im]
  have hcand_im : (wCand 0).im < 0 := by
    rw [show (wCand 0).im = (w₀ 0).im -
        (1 / (1 * phebieLipW witnessPatch u₀)) * (phebieGradWPaper F witnessPatch w₀ u₀ Ψ 0).im by
      simp [wCand], hw00_im, zero_sub, him_grad, one_mul, one_div]
    nlinarith [inv_pos.mpr hLip_pos, hsqrt2_pos]
  have hcand_ne : wCand 0 ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_im] at hcand_im; exact lt_irrefl _ hcand_im
  have hstep_im : (phebieStepWPaper F witnessPatch 2 1 1 w₀ u₀ Ψ 0).im < 0 := by
    rw [phebieStepWPaper_def, infBallProj_apply]
    change (((min 2 ‖wCand 0‖ : ℝ) : ℂ) * unitPhase 1 (wCand 0)).im < 0
    rw [unitPhase_of_ne_zero 1 hcand_ne,
      show ((min 2 ‖wCand 0‖ : ℝ) : ℂ) * (wCand 0 / (‖wCand 0‖ : ℂ)) =
        (((min 2 ‖wCand 0‖ / ‖wCand 0‖ : ℝ) : ℂ) * wCand 0) by push_cast; ring,
      Complex.im_ofReal_mul]
    exact mul_neg_of_pos_of_neg
      (div_pos (lt_min (by norm_num) (norm_pos_iff.mpr hcand_ne)) (norm_pos_iff.mpr hcand_ne))
      hcand_im
  have hstep_ne : phebieStepWPaper F witnessPatch 2 1 1 w₀ u₀ Ψ ≠ w₀ := fun h0 ↦ by
    have ht0 := congrArg (fun v : EuclideanSpace ℂ (ZMod 2) ↦ (v 0).im) h0
    rw [hw00_im] at ht0; linarith [hstep_im]
  have hobj_pos : 0 < ptychoLSObj F witnessPatch
      (phebieStepWPaper F witnessPatch 2 1 1 w₀ u₀ Ψ) u₀ Ψ := by
    set wP := phebieStepWPaper F witnessPatch 2 1 1 w₀ u₀ Ψ
    have hterm_pos :
        0 < ‖F.symm (frameOf Ψ 0) - hadamard wP (patchCLM (witnessPatch 0) u₀)‖ ^ 2 := by
      rw [show F.symm (frameOf Ψ 0) = hadamard w₀ (patchCLM (witnessPatch 0) u₀) by
        rw [show Ψ = ptychoOp F witnessPatch w₀ u₀ from rfl, frameOf_ptychoOp, ptychoFrame_def,
          LinearIsometryEquiv.symm_apply_apply]]
      have hdiff0 : (hadamard w₀ (patchCLM (witnessPatch 0) u₀) -
          hadamard wP (patchCLM (witnessPatch 0) u₀)) 0 ≠ 0 := fun h0 ↦ by
        have him0 := congrArg Complex.im h0
        simp only [PiLp.sub_apply, hadamard_apply, patchCLM_apply, hp00, hw00, hu00, mul_one,
          Complex.sub_im, Complex.one_im, Complex.zero_im, zero_sub, neg_eq_zero] at him0
        linarith [hstep_im]
      exact pow_pos (norm_pos_iff.mpr fun hvec ↦ hdiff0 (by rw [hvec]; rfl)) 2
    rw [ptychoLSObj_def]
    exact mul_pos (by norm_num)
      (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨0, Finset.mem_univ 0, hterm_pos⟩)
  exact ⟨hw_mem, hu_mem, hobj0, hgrad0, hrep, hgrad_ne, hstep_ne, hobj_pos⟩

private lemma norm_sq_le_of_adjoint_apply {E G : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] (L : E →L[ℂ] G) {M : ℝ}
    (hcs : ∀ d, ‖L.adjoint (L d)‖ ≤ M * ‖d‖) (d : E) : ‖L d‖ ^ 2 ≤ M * ‖d‖ ^ 2 := by
  have hin : (⟪d, L.adjoint (L d)⟫_ℂ).re = ‖L d‖ ^ 2 := by
    rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  calc ‖L d‖ ^ 2 = (⟪d, L.adjoint (L d)⟫_ℂ).re := hin.symm
    _ ≤ ‖d‖ * ‖L.adjoint (L d)‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    _ ≤ ‖d‖ * (M * ‖d‖) := mul_le_mul_of_nonneg_left (hcs d) (norm_nonneg d)
    _ = M * ‖d‖ ^ 2 := by ring

/-- **PHeBIE Step 1 probe sufficient descent**. -/
theorem phebie_step1_w_descent (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (σ : ιJ → α → β) {Cw d₁ : ℝ} {c : ℂ} (hCw : 0 ≤ Cw) (hc : ‖c‖ = 1) (hd₁ : 0 < d₁)
    {w : EuclideanSpace ℂ α} (hw : w ∈ infBallSet Cw) {u : EuclideanSpace ℂ β}
    (hL : 0 < phebieLipW σ u) (Ψ : EuclideanSpace ℂ (ιJ × α)) :
    let wNext := phebieStepW F σ Cw d₁ c w u Ψ
    ptychoLSObj F σ wNext u Ψ + ((d₁ - 1) / 2) * phebieLipW σ u * ‖wNext - w‖ ^ 2 ≤
      ptychoLSObj F σ w u Ψ := by
  intro wNext
  have hM : ∀ d, ‖ptychoAu F σ u d‖ ^ 2 ≤ phebieLipW σ u * ‖d‖ ^ 2 :=
    norm_sq_le_of_adjoint_apply (ptychoAu F σ u) fun d ↦ by
      simpa only [ptychoGradW_def, ← ptychoAu_apply, map_zero, sub_zero] using
        lipschitz_ptychoGradW F σ u 0 d 0
  have hdesc := palm_proj_descent (ptychoAu F σ u) Ψ hCw hc (mul_pos hd₁ hL) hM hw
  have hwNext : wNext = infBallProj Cw c
      (w - ((1 / (d₁ * phebieLipW σ u) : ℝ) : ℂ) •
        (ptychoAu F σ u).adjoint (ptychoAu F σ u w - Ψ)) := by
    rw [show wNext = phebieStepW F σ Cw d₁ c w u Ψ from rfl, phebieStepW_def, ptychoGradW_def,
      ptychoAu_apply]
  rw [ptychoLSObj_eq_half_norm_sub_sq, ptychoLSObj_eq_half_norm_sub_sq, hwNext]
  simpa only [ptychoAu_apply, show (d₁ * phebieLipW σ u - phebieLipW σ u) / 2 =
    (d₁ - 1) / 2 * phebieLipW σ u by ring] using hdesc

/-- **PHeBIE Step 1 sample sufficient descent**. -/
theorem phebie_step1_u_descent (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (σ : ιJ → α → β) {Cu d₂ : ℝ} {c : ℂ} (hCu : 0 ≤ Cu) (hc : ‖c‖ = 1) (hd₂ : 0 < d₂)
    {wNext : EuclideanSpace ℂ α} (hL : 0 < phebieLipU σ wNext)
    {u : EuclideanSpace ℂ β} (hu : u ∈ infBallSet Cu) (Ψ : EuclideanSpace ℂ (ιJ × α)) :
    let uNext := phebieStepU F σ Cu d₂ c wNext u Ψ
    ptychoLSObj F σ wNext uNext Ψ + ((d₂ - 1) / 2) * phebieLipU σ wNext * ‖uNext - u‖ ^ 2 ≤
      ptychoLSObj F σ wNext u Ψ := by
  intro uNext
  have hM : ∀ d, ‖ptychoAw F σ wNext d‖ ^ 2 ≤ phebieLipU σ wNext * ‖d‖ ^ 2 :=
    norm_sq_le_of_adjoint_apply (ptychoAw F σ wNext) fun d ↦ by
      simpa only [ptychoGradU_def, ← ptychoAw_apply, map_zero, sub_zero] using
        lipschitz_ptychoGradU F σ wNext 0 d 0
  have hdesc := palm_proj_descent (ptychoAw F σ wNext) Ψ hCu hc (mul_pos hd₂ hL) hM hu
  have huNext : uNext = infBallProj Cu c
      (u - ((1 / (d₂ * phebieLipU σ wNext) : ℝ) : ℂ) •
        (ptychoAw F σ wNext).adjoint (ptychoAw F σ wNext u - Ψ)) := by
    rw [show uNext = phebieStepU F σ Cu d₂ c wNext u Ψ from rfl, phebieStepU_def, ptychoGradU_def,
      ptychoAw_apply]
  rw [ptychoLSObj_eq_half_norm_sub_sq, ptychoLSObj_eq_half_norm_sub_sq, huNext]
  simpa only [ptychoAw_apply, show (d₂ * phebieLipU σ wNext - phebieLipU σ wNext) / 2 =
    (d₂ - 1) / 2 * phebieLipU σ wNext by ring] using hdesc

/-- **PHeBIE Step 2 exact optimality** (lines 588–592): for `γ > 0` and `‖c‖ = 1`,
`modulusProj f c ((1 / (1 + γ)) • ptychoOp F σ w u + (γ / (1 + γ)) • Ψk)` minimizes
`Ψ ↦ ptychoLSObj F σ w u Ψ + (γ / 2) * ‖Ψ - Ψk‖ ^ 2` over `modulusConstraintSet f`. -/
theorem phebie_step2_isMinOn (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (σ : ιJ → α → β) (f : ιJ × α → ℝ) {c : ℂ} (hc : ‖c‖ = 1) {γ : ℝ} (hγ : 0 < γ)
    (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β) (Ψk : EuclideanSpace ℂ (ιJ × α)) :
    let Ψavg := ((1 / (1 + γ) : ℝ) : ℂ) • ptychoOp F σ w u + ((γ / (1 + γ) : ℝ) : ℂ) • Ψk
    IsMinOn (fun Ψ ↦ ptychoLSObj F σ w u Ψ + (γ / 2) * ‖Ψ - Ψk‖ ^ 2)
      (modulusConstraintSet f) (modulusProj f c Ψavg) := by
  intro Ψavg Ψ hΨ
  change ptychoLSObj F σ w u (modulusProj f c Ψavg) +
      (γ / 2) * ‖modulusProj f c Ψavg - Ψk‖ ^ 2 ≤
    ptychoLSObj F σ w u Ψ + (γ / 2) * ‖Ψ - Ψk‖ ^ 2
  set A := ptychoOp F σ w u
  have h1γ : 0 < 1 + γ := by linarith
  have hcomplete : ∀ X : EuclideanSpace ℂ (ιJ × α),
      (1 / 2 : ℝ) * ‖X - A‖ ^ 2 + (γ / 2) * ‖X - Ψk‖ ^ 2 =
        ((1 + γ) / 2) * ‖X - Ψavg‖ ^ 2 +
          (γ / (2 * (1 + γ))) * ‖A - Ψk‖ ^ 2 := fun X ↦ by
    rw [EuclideanSpace.norm_sq_eq (X - A), EuclideanSpace.norm_sq_eq (X - Ψk),
      EuclideanSpace.norm_sq_eq (X - Ψavg), EuclideanSpace.norm_sq_eq (A - Ψk)]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Ψavg, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im]
    field_simp [h1γ.ne']; ring
  rw [ptychoLSObj_eq_half_norm_sub_sq, ptychoLSObj_eq_half_norm_sub_sq,
    hcomplete (modulusProj f c Ψavg), hcomplete Ψ]
  have hmin := isMinOn_modulusProj hc Ψavg hΨ
  change ‖modulusProj f c Ψavg - Ψavg‖ ^ 2 ≤ ‖Ψ - Ψavg‖ ^ 2 at hmin
  linarith [mul_le_mul_of_nonneg_left hmin (show 0 ≤ (1 + γ) / 2 by positivity)]

end PHeBIE

section ProxPtychoSet
variable {ι α β : Type*} [Fintype ι]

/-- Variant proximal ptychography Step 1 (`\label{eq:proximal-ptycho}`, line 628). -/
def proxPtychoStep1Set (M : EuclideanSpace ℂ ι → EReal) (βParam : ℝ)
    (A : EuclideanSpace ℂ α → EuclideanSpace ℂ β → EuclideanSpace ℂ ι)
    (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β) : Set (EuclideanSpace ℂ ι) :=
  complexProxSet M βParam (A w u)

theorem proxPtychoStep1Set_def (M : EuclideanSpace ℂ ι → EReal)
    (βParam : ℝ) (A : EuclideanSpace ℂ α → EuclideanSpace ℂ β → EuclideanSpace ℂ ι)
    (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β) :
    proxPtychoStep1Set M βParam A w u = complexProxSet M βParam (A w u) := by rfl

private lemma proxPtycho_ls_normal_iff [Fintype α] (L : EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ ι)
    (z : EuclideanSpace ℂ ι) (xStar : EuclideanSpace ℂ α) :
    L.adjoint (L xStar) = L.adjoint z ↔ IsMinOn (fun x ↦ ‖z - L x‖ ^ 2) Set.univ xStar := by
  refine ⟨fun h x _ ↦ ?_, fun hmin ↦ ?_⟩
  · change ‖z - L xStar‖ ^ 2 ≤ ‖z - L x‖ ^ 2
    have hnorm : tikhonovNormalCLM L 0 xStar = L.adjoint z := by simp [h]
    have hdiff := tikhonovLSObj_sub_of_normal_eq L 0 z hnorm x
    simp only [tikhonovLSObj_def, zero_div, zero_mul, add_zero] at hdiff
    linarith [sq_nonneg ‖L (x - xStar)‖]
  · refine ext_inner_right ℂ fun d ↦ ?_
    have hd_re : ∀ v : EuclideanSpace ℂ α, (⟪L.adjoint (L xStar - z), v⟫_ℂ).re = 0 := fun v ↦ by
      have hf := hasFDerivAt_half_norm_map_sub_sq L z xStar
      have hmin' : IsMinOn (fun x ↦ (1 / 2 : ℝ) * ‖z - L x‖ ^ 2) Set.univ xStar := fun x hx ↦
        mul_le_mul_of_nonneg_left (hmin hx) (by positivity)
      let _ : InnerProductSpace ℝ (EuclideanSpace ℂ α) := InnerProductSpace.rclikeToReal ℂ _
      have h0 := (hmin'.isLocalMin Filter.univ_mem).fderiv_eq_zero
      have hl :
          @innerSL ℝ _ _ _ (InnerProductSpace.rclikeToReal ℂ _) (L.adjoint (L xStar - z)) = 0 :=
        hf.fderiv.symm.trans h0
      have hcongr := DFunLike.congr_fun hl v
      simp only [innerSL_apply_apply, zero_apply] at hcongr
      exact hcongr
    have h1 := hd_re d
    have h2 := hd_re (Complex.I • d)
    rw [inner_smul_right, Complex.mul_re, Complex.I_re, Complex.I_im] at h2
    have hzero : ⟪L.adjoint (L xStar - z), d⟫_ℂ = 0 :=
      Complex.ext (by simpa using h1) (by simp only [Complex.zero_im]; linarith)
    rw [map_sub, inner_sub_left, sub_eq_zero] at hzero
    exact hzero

/-- **Full 3-step optimality characterization of the proximal ptychography variant**
(`\label{eq:proximal-ptycho}`, lines 628–630): Step 1 membership in `proxPtychoStep1Set` paired
with normal-equation optimality of the Steps 2–3 `(w, u)` updates. -/
theorem isMinOn_proxPtycho_subproblem_iff [Fintype α] [Fintype β]
    (M : EuclideanSpace ℂ ι → EReal) (βParam : ℝ)
    (A : EuclideanSpace ℂ α → EuclideanSpace ℂ β → EuclideanSpace ℂ ι)
    (Aw : EuclideanSpace ℂ α → EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι)
    (Au : EuclideanSpace ℂ β → EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ ι)
    (hAw : ∀ w u, Aw w u = A w u) (hAu : ∀ w u, Au u w = A w u)
    (w wNext : EuclideanSpace ℂ α) (u uNext : EuclideanSpace ℂ β)
    (zNext : EuclideanSpace ℂ ι) :
    (zNext ∈ proxPtychoStep1Set M βParam A w u ∧
        IsMinOn (fun w' ↦ ‖zNext - A w' u‖ ^ 2) Set.univ wNext ∧
        IsMinOn (fun u' ↦ ‖zNext - A wNext u'‖ ^ 2) Set.univ uNext) ↔
      (IsMinOn (fun z ↦ M z + ((βParam / 2 * ‖z - A w u‖ ^ 2 : ℝ) : EReal)) Set.univ zNext ∧
        (Au u).adjoint (Au u wNext) = (Au u).adjoint zNext ∧
        (Aw wNext).adjoint (Aw wNext uNext) = (Aw wNext).adjoint zNext) := by
  have hw_fun : (fun w' ↦ ‖zNext - A w' u‖ ^ 2) = fun w' ↦ ‖zNext - Au u w'‖ ^ 2 := by
    ext w'; rw [hAu w' u]
  have hu_fun : (fun u' ↦ ‖zNext - A wNext u'‖ ^ 2) = fun u' ↦ ‖zNext - Aw wNext u'‖ ^ 2 := by
    ext u'; rw [hAw wNext u']
  rw [proxPtychoStep1Set_def, mem_complexProxSet_iff, hw_fun, hu_fun,
    ← proxPtycho_ls_normal_iff (Au u) zNext wNext,
    ← proxPtycho_ls_normal_iff (Aw wNext) zNext uNext, isMinOn_univ_iff]

end ProxPtychoSet

end Papers.arxiv_2211_06619

end
