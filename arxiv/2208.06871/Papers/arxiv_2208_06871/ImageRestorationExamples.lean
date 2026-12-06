module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinedu Izuchukwu, Simeon Reich, Yekini
   Shehu, Adeolu Taiwo, "Strong Convergence of Forward–Reflected–Backward Splitting Methods for
   Solving Monotone Inclusions with Applications to Image Restoration and Optimal Control",
   arXiv:2208.06871v4, https://arxiv.org/abs/2208.06871, DOI:
   https://doi.org/10.1007/s10915-023-02132-6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import PaperLib.Optimization.SparseSphere.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Papers.arxiv_2208_06871.AdaptiveStep

/-!
# Euclidean $\ell_1$ Subdifferentials, Image Restoration, and Three-Dimensional Minimization

Finite-dimensional monotone-inclusion models (`0 ∈ (S + T)(w)`) on Euclidean spaces formalized
under standard Lean axioms from Section 6 of Izuchukwu, Reich, Shehu, and Taiwo
(`arXiv:2208.06871v4`, `IRST.tex`), stated directly on the canonical
carriers `EuclideanSpace.l1Norm` and `EuclideanSpace.softThreshold`:

1. **Euclidean $\ell_1$-norm subdifferentials and soft-thresholding resolvents**: bridge identity
   identifying `EuclideanSpace.l1Norm w` with `‖WithLp.toLp 1 w.ofLp‖`, maximal monotonicity of
   $\partial(\bar{\delta}\|\cdot\|_1)$ on `EuclideanSpace ℝ (Fin d)`, and the coordinatewise
   soft-thresholding formula `EuclideanSpace.softThreshold` for
   $J_{\gamma \partial(\bar{\delta}\|\cdot\|_1)}$ and $J_{\gamma \partial \|\cdot\|_1}$.
2. **$\ell_1$-regularized least-squares image restoration**: Fréchet gradient `HasGradientAt`,
   monotonicity, and $(2\|P\|^2)$-Lipschitz continuity of $w \mapsto 2 P^*(Pw - e)$, equivalence
   between monotone-inclusion zeros and global minimizers of
   $\|Pw - e\|^2 + \bar{\delta}\|w\|_1$, and coercive attainment.
3. **Three-dimensional $\ell_1$-regularized quadratic minimization**: smooth quadratic-linear term
   `academicMinSmooth`, convexity and Fréchet gradient `HasGradientAt` (`\nabla \mathcal{P}w =
   2w + (-3, 1, -3)^\top`), equivalence between $0 \in (\nabla \mathcal{P} + \partial \|\cdot\|_1)w$
   and global optimality for `academicMinObj`, unique zero `academicMinSol = (1, 0, 1)^\top`,
   metric projection evaluation, and strict global optimality.

## Main declarations

- Euclidean $\ell_1$-norm & soft-thresholding resolvent on `EuclideanSpace.l1Norm` and
  `EuclideanSpace.softThreshold`:
  `Papers.arxiv_2208_06871.l1Norm_eq_piLp_one_norm`,
  `Papers.arxiv_2208_06871.convexOn_l1Norm`,
  `Papers.arxiv_2208_06871.mem_subdifferential_smul_l1Norm_iff`,
  `Papers.arxiv_2208_06871.isMaximalMonotone_subdifferential_smul_l1Norm`,
  `Papers.arxiv_2208_06871.isMaximalMonotone_subdifferential_l1Norm`,
  `Papers.arxiv_2208_06871.softThreshold_apply_eq_sign_mul_max`,
  `Papers.arxiv_2208_06871.resolvent_subdifferential_smul_l1Norm`,
  `Papers.arxiv_2208_06871.resolvent_subdifferential_l1Norm`.
- Image restoration model:
  `Papers.arxiv_2208_06871.imageRestorationObj`,
  `Papers.arxiv_2208_06871.imageRestorationGrad`,
  `Papers.arxiv_2208_06871.hasGradientAt_imageRestorationDataFidelity`,
  `Papers.arxiv_2208_06871.gradient_imageRestorationDataFidelity`,
  `Papers.arxiv_2208_06871.isMonotoneOperator_imageRestorationGrad`,
  `Papers.arxiv_2208_06871.lipschitzWith_imageRestorationGrad`,
  `Papers.arxiv_2208_06871.lipschitzWith_pos_imageRestorationGrad`,
  `Papers.arxiv_2208_06871.mem_zeroSet_imageRestoration_iff_isMinOn`,
  `Papers.arxiv_2208_06871.nonempty_zeroSet_imageRestoration`.
- Three-dimensional convex minimization benchmark:
  `Papers.arxiv_2208_06871.academicMinSmooth`,
  `Papers.arxiv_2208_06871.academicMinObj`,
  `Papers.arxiv_2208_06871.academicMinGrad`,
  `Papers.arxiv_2208_06871.academicMinSol`,
  `Papers.arxiv_2208_06871.convexOn_academicMinSmooth`,
  `Papers.arxiv_2208_06871.hasGradientAt_academicMinSmooth`,
  `Papers.arxiv_2208_06871.gradient_academicMinSmooth`,
  `Papers.arxiv_2208_06871.isMonotoneOperator_academicMinGrad`,
  `Papers.arxiv_2208_06871.lipschitzWith_academicMinGrad`,
  `Papers.arxiv_2208_06871.zeroSet_academicMin`,
  `Papers.arxiv_2208_06871.nonempty_zeroSet_academicMin`,
  `Papers.arxiv_2208_06871.nearestPointProj_zeroSet_academicMin`,
  `Papers.arxiv_2208_06871.academicMinObj_lt_of_ne`,
  `Papers.arxiv_2208_06871.mem_zeroSet_academicMin_iff_isMinOn`.

## Source correspondence

Anchored to `IRST.tex` (`arXiv:2208.06871v4`, Section 6):

- Examples 6.1 and 6.3 (`IRST.tex:766-807, 909-995`): `l1Norm_eq_piLp_one_norm`, `convexOn_l1Norm`,
  `mem_subdifferential_smul_l1Norm_iff`, `isMaximalMonotone_subdifferential_smul_l1Norm`,
  `isMaximalMonotone_subdifferential_l1Norm`, `softThreshold_apply_eq_sign_mul_max`,
  `resolvent_subdifferential_smul_l1Norm`, `resolvent_subdifferential_l1Norm`.
- Example 6.1, Eq. (6.1) (`IRST.tex:766-807`): `imageRestorationObj`, `imageRestorationObj_def`,
  `imageRestorationObj_apply`, `imageRestorationGrad`, `imageRestorationGrad_def`,
  `imageRestorationGrad_apply`, `hasGradientAt_imageRestorationDataFidelity`,
  `gradient_imageRestorationDataFidelity`, `isMonotoneOperator_imageRestorationGrad`,
  `lipschitzWith_imageRestorationGrad`, `lipschitzWith_pos_imageRestorationGrad`,
  `mem_zeroSet_imageRestoration_iff_isMinOn`, `nonempty_zeroSet_imageRestoration`.
- Example 6.3, Eq. (6.7) (`IRST.tex:909-995`): `academicMinSmooth`, `academicMinSmooth_def`,
  `academicMinSmooth_apply`, `academicMinObj`, `academicMinObj_def`, `academicMinObj_apply`,
  `academicMinObj_eq_add_l1Norm`, `academicMinGrad`, `academicMinGrad_def`, `academicMinGrad_apply`,
  `academicMinSol`, `academicMinSol_def`, `academicMinSol_ofLp_zero`, `academicMinSol_ofLp_one`,
  `academicMinSol_ofLp_two`, `convexOn_academicMinSmooth`, `hasGradientAt_academicMinSmooth`,
  `gradient_academicMinSmooth`, `isMonotoneOperator_academicMinGrad`,
  `lipschitzWith_academicMinGrad`, `zeroSet_academicMin`, `nonempty_zeroSet_academicMin`,
  `nearestPointProj_zeroSet_academicMin`, `academicMinObj_lt_of_ne`,
  `mem_zeroSet_academicMin_iff_isMinOn`.

## Formalization Notes

None in the scope of this module.
-/

public section

namespace Papers.arxiv_2208_06871

noncomputable section

open Filter MonotoneOperator Set Topology
open scoped BigOperators NNReal InnerProductSpace

private lemma mem_zeroSet_opAdd_ofFun_iff {H : Type*} [AddGroup H] {S : H → Set H} {G : H → H}
    {w : H} : w ∈ zeroSet (opAdd S (ofFun G)) ↔ -G w ∈ S w := by
  rw [mem_zeroSet_iff, mem_opAdd_iff]
  exact ⟨fun ⟨u, hu, v, hv, huv⟩ ↦
      (eq_neg_of_add_eq_zero_left ((mem_ofFun_iff.mp hv) ▸ huv)) ▸ hu,
    fun hneg ↦ ⟨-G w, hneg, G w, (mem_ofFun_iff).mpr rfl, neg_add_cancel _⟩⟩

private lemma hasGradientAt_of_quad_remainder {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {g x : H} {C : ℝ}
    (hrem : ∀ z : H, |f z - f x - ⟪g, z - x⟫_ℝ| ≤ C * ‖z - x‖ ^ 2) :
    HasGradientAt f g x := by
  rw [hasGradientAt_iff_tendsto]
  refine squeeze_zero (g := fun z : H ↦ C * ‖z - x‖) (fun _ ↦ by positivity) (fun z ↦ ?_) ?_
  · rw [Real.norm_eq_abs]
    rcases eq_or_ne z x with rfl | hzx
    · simp
    · have hpos : 0 < ‖z - x‖ := norm_sub_pos_iff.mpr hzx
      calc ‖z - x‖⁻¹ * |f z - f x - ⟪g, z - x⟫_ℝ|
          ≤ ‖z - x‖⁻¹ * (C * ‖z - x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hrem z) (inv_nonneg.mpr hpos.le)
        _ = C * ‖z - x‖ := by field_simp [hpos.ne']
  · have hc : Continuous (fun z : H ↦ C * ‖z - x‖) :=
      continuous_const.mul ((continuous_id.sub continuous_const).norm)
    simpa only [sub_self, norm_zero, mul_zero] using hc.tendsto x

/-! ### 1. Euclidean $\ell_1$-Norm Subdifferential and Soft-Thresholding Resolvent -/

section L1AndSoftThreshold

/-- Bridge identity identifying `EuclideanSpace.l1Norm w` on `EuclideanSpace ℝ (Fin d)` with the
canonical `PiLp 1` norm `‖WithLp.toLp 1 w.ofLp‖`. -/
theorem l1Norm_eq_piLp_one_norm (d : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace.l1Norm w = ‖WithLp.toLp 1 w.ofLp‖ := by
  rw [EuclideanSpace.l1Norm_def, PiLp.norm_eq_of_L1]
  exact Finset.sum_congr rfl fun _ _ ↦ (Real.norm_eq_abs _).symm

/-- Convexity of `EuclideanSpace.l1Norm` on `Set.univ`. -/
theorem convexOn_l1Norm (d : ℕ) :
    ConvexOn ℝ Set.univ (EuclideanSpace.l1Norm : EuclideanSpace ℝ (Fin d) → ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul]
  calc EuclideanSpace.l1Norm (a • x + b • y)
      ≤ EuclideanSpace.l1Norm (a • x) + EuclideanSpace.l1Norm (b • y) :=
        EuclideanSpace.l1Norm_add_le _ _
    _ = a * EuclideanSpace.l1Norm x + b * EuclideanSpace.l1Norm y := by
        rw [EuclideanSpace.l1Norm_smul, EuclideanSpace.l1Norm_smul, abs_of_nonneg ha,
          abs_of_nonneg hb]

/-- Coordinatewise characterization of the Hilbert-space convex subdifferential of
$\bar{\delta}\|\cdot\|_1$ on `EuclideanSpace ℝ (Fin d)`. -/
theorem mem_subdifferential_smul_l1Norm_iff {d : ℕ} {δBar : ℝ}
    {x u : EuclideanSpace ℝ (Fin d)} :
    u ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
          (fun w : EuclideanSpace ℝ (Fin d) ↦ ((δBar * EuclideanSpace.l1Norm w : ℝ) : EReal)) x ↔
      ∀ i : Fin d, |u i| ≤ δBar ∧ u i * x i = δBar * |x i| := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  constructor
  · intro h i
    have h1d : ∀ t : ℝ, δBar * |x i| + u i * (t - x i) ≤ δBar * |t| := fun t ↦ by
      classical
      let z : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Function.update x.ofLp i t)
      have hz := h z
      simp only [innerₗ_apply_apply, PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply,
        conj_trivial, EuclideanSpace.l1Norm_def, Finset.mul_sum] at hz
      have hdiff : ∑ j : Fin d, u j * (z j - x j) = u i * (t - x i) := by
        rw [Finset.sum_eq_single i]
        · simp [z]
        · intro j _ hji; simp [z, Function.update_of_ne hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hlhs : ∑ j : Fin d, δBar * |x j| + u i * (t - x i) ≤
          ∑ j : Fin d, δBar * |z j| := by rwa [hdiff] at hz
      have hsplit_x := (Finset.add_sum_erase Finset.univ (fun j : Fin d ↦ δBar * |x j|)
        (Finset.mem_univ i)).symm
      have hsplit_z := (Finset.add_sum_erase Finset.univ (fun j : Fin d ↦ δBar * |z j|)
        (Finset.mem_univ i)).symm
      have herase : ∑ j ∈ Finset.univ.erase i, δBar * |z j| =
          ∑ j ∈ Finset.univ.erase i, δBar * |x j| :=
        Finset.sum_congr rfl fun j hj ↦ by
          simp [z, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      have hzi : z i = t := by simp [z]
      rw [hsplit_x, hsplit_z, herase, hzi] at hlhs; linarith
    have h0 := h1d 0; simp only [abs_zero] at h0
    have h2x := h1d (2 * x i)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h2x
    have heq : u i * x i = δBar * |x i| := by linarith
    have h1 := h1d 1; have hm1 := h1d (-1)
    simp only [abs_one, abs_neg] at h1 hm1
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, heq⟩
  · intro hc z
    simp only [innerₗ_apply_apply, PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply,
      conj_trivial, EuclideanSpace.l1Norm_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    obtain ⟨hub, heq⟩ := hc i
    have hprod : u i * z i ≤ δBar * |z i| :=
      (le_abs_self _).trans <| by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hub (abs_nonneg _)
    linarith

/-- For $\bar{\delta} > 0$, the Hilbert-space convex subdifferential of
$w \mapsto \bar{\delta}\|w\|_1$ on `EuclideanSpace ℝ (Fin d)` is maximally monotone. -/
theorem isMaximalMonotone_subdifferential_smul_l1Norm {d : ℕ} {δBar : ℝ} (hδ : 0 < δBar) :
    IsMaximalMonotone (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun w : EuclideanSpace ℝ (Fin d) ↦ ((δBar * EuclideanSpace.l1Norm w : ℝ) : EReal))) := by
  have hprop : VariationalAnalysis.IsProperPotential
      (fun w : EuclideanSpace ℝ (Fin d) ↦ ((δBar * EuclideanSpace.l1Norm w : ℝ) : EReal)) :=
    ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hconv : Convex ℝ {q : EuclideanSpace ℝ (Fin d) × ℝ |
      ((δBar * EuclideanSpace.l1Norm q.1 : ℝ) : EReal) ≤ q.2} := by
    convert ((convexOn_l1Norm d).smul hδ.le).convex_epigraph using 1
    ext ⟨w, r⟩; simp only [mem_ofPred_eq, mem_univ, true_and, smul_eq_mul, EReal.coe_le_coe_iff]
  have hlsc : LowerSemicontinuous
      (fun w : EuclideanSpace ℝ (Fin d) ↦ ((δBar * EuclideanSpace.l1Norm w : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.comp
      (continuous_const.mul EuclideanSpace.continuous_l1Norm)).lowerSemicontinuous
  exact isMaximalMonotone_subdifferential hprop hconv hlsc

/-- The Hilbert-space convex subdifferential of `EuclideanSpace.l1Norm` on
`EuclideanSpace ℝ (Fin d)` is maximally monotone. -/
theorem isMaximalMonotone_subdifferential_l1Norm (d : ℕ) :
    IsMaximalMonotone (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun w : EuclideanSpace ℝ (Fin d) ↦ ((EuclideanSpace.l1Norm w : ℝ) : EReal))) := by
  simpa only [one_mul] using isMaximalMonotone_subdifferential_smul_l1Norm (d := d) zero_lt_one

/-- Sign-magnitude coordinate formula for `EuclideanSpace.softThreshold` when $\gamma \ge 0$:
`(EuclideanSpace.softThreshold γ w) i = Real.sign (w i) * max (|w i| - γ) 0`. -/
theorem softThreshold_apply_eq_sign_mul_max {d : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (w : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (EuclideanSpace.softThreshold γ w) i = Real.sign (w i) * max (|w i| - γ) 0 :=
  (EuclideanSpace.softThreshold_apply γ w i).trans (Real.softThreshold_eq_sign_mul_max hγ (w i))

private lemma softThreshold_scalar_subgrad {γ δBar : ℝ} (hγ : 0 < γ) (hδ : 0 < δBar) (t : ℝ) :
    let μ := Real.sign t * max (|t| - γ * δBar) 0
    |γ⁻¹ * (t - μ)| ≤ δBar ∧ (γ⁻¹ * (t - μ)) * μ = δBar * |μ| := by
  intro μ; have hγδ : 0 < γ * δBar := mul_pos hγ hδ
  rcases le_or_gt |t| (γ * δBar) with hle | hgt
  · have hμ : μ = 0 := by simp only [μ, max_eq_right (sub_nonpos.mpr hle), mul_zero]
    rw [hμ, sub_zero, mul_zero, abs_zero, mul_zero, abs_mul, abs_of_pos (inv_pos.mpr hγ)]
    exact ⟨(inv_mul_le_iff₀ hγ).mpr hle, rfl⟩
  · rcases lt_trichotomy t 0 with ht | rfl | ht
    · have habs : |t| = -t := abs_of_neg ht
      have hμ : μ = t + γ * δBar := by
        simp only [μ, Real.sign_of_neg ht, habs, max_eq_left (by linarith : 0 ≤ -t - γ * δBar)]
        ring
      have hu : γ⁻¹ * (t - μ) = -δBar := by rw [hμ]; field_simp [hγ.ne']; ring
      rw [hu, abs_neg, abs_of_pos hδ, abs_of_neg (by rw [hμ]; linarith : μ < 0)]
      exact ⟨le_rfl, by rw [hμ]; ring⟩
    · simp only [abs_zero] at hgt; exact absurd hgt (not_lt_of_ge hγδ.le)
    · have habs : |t| = t := abs_of_pos ht
      have hμ : μ = t - γ * δBar := by
        simp only [μ, Real.sign_of_pos ht, habs, max_eq_left (by linarith : 0 ≤ t - γ * δBar),
          one_mul]
      have hu : γ⁻¹ * (t - μ) = δBar := by rw [hμ]; field_simp [hγ.ne']; ring
      rw [hu, abs_of_pos hδ, abs_of_pos (by rw [hμ]; linarith : 0 < μ)]; exact ⟨le_rfl, rfl⟩

/-- For $\bar{\delta} > 0$ and $\gamma > 0$, the resolvent of
$\partial(\bar{\delta}\|\cdot\|_1)$ at step size $\gamma$ equals
`EuclideanSpace.softThreshold (γ * δBar) w`. -/
theorem resolvent_subdifferential_smul_l1Norm {d : ℕ} {δBar γ : ℝ} (hδ : 0 < δBar) (hγ : 0 < γ)
    (w : EuclideanSpace ℝ (Fin d)) :
    resolvent (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ((δBar * EuclideanSpace.l1Norm x : ℝ) : EReal))) γ w =
        EuclideanSpace.softThreshold (γ * δBar) w := by
  symm; rw [(isMaximalMonotone_subdifferential_smul_l1Norm hδ).eq_resolvent_iff_mem hγ,
    mem_subdifferential_smul_l1Norm_iff]
  intro i
  rw [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
    softThreshold_apply_eq_sign_mul_max (mul_pos hγ hδ).le]
  exact softThreshold_scalar_subgrad hγ hδ (w i)

/-- For $\gamma > 0$, the resolvent of $\partial \|\cdot\|_1$ at step size $\gamma$ on
`EuclideanSpace ℝ (Fin d)` equals `EuclideanSpace.softThreshold γ w`. -/
theorem resolvent_subdifferential_l1Norm {d : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (w : EuclideanSpace ℝ (Fin d)) :
    resolvent (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ((EuclideanSpace.l1Norm x : ℝ) : EReal))) γ w =
        EuclideanSpace.softThreshold γ w := by
  simpa only [one_mul, mul_one] using
    resolvent_subdifferential_smul_l1Norm (d := d) zero_lt_one hγ w

end L1AndSoftThreshold

/-! ### 2. $\ell_1$-Regularized Least-Squares Image Restoration -/

section ImageRestoration

variable {l d : ℕ}

/-- The $\ell_1$-regularized least-squares objective $\|Pw - e\|^2 + \bar{\delta}\|w\|_1$. -/
def imageRestorationObj (P : EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (e : EuclideanSpace ℝ (Fin d)) (δBar : ℝ) (w : EuclideanSpace ℝ (Fin l)) : ℝ :=
  ‖P w - e‖ ^ 2 + δBar * EuclideanSpace.l1Norm w

/-- Definitional unfolding of `imageRestorationObj`. -/
theorem imageRestorationObj_def (P : EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (e : EuclideanSpace ℝ (Fin d)) (δBar : ℝ) (w : EuclideanSpace ℝ (Fin l)) :
    imageRestorationObj P e δBar w = ‖P w - e‖ ^ 2 + δBar * EuclideanSpace.l1Norm w := by rfl

/-- Pointwise evaluation of `imageRestorationObj`. -/
@[simp, grind =]
theorem imageRestorationObj_apply (P : EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (e : EuclideanSpace ℝ (Fin d)) (δBar : ℝ) (w : EuclideanSpace ℝ (Fin l)) :
    imageRestorationObj P e δBar w = ‖P w - e‖ ^ 2 + δBar * EuclideanSpace.l1Norm w := by rfl

/-- Forward gradient operator $T(w) = 2 P^*(Pw - e)$ of $\|Pw - e\|^2$. -/
def imageRestorationGrad (P : EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (e : EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin l)) : EuclideanSpace ℝ (Fin l) :=
  (2 : ℝ) • P.adjoint (P w - e)

/-- Definitional unfolding of `imageRestorationGrad`. -/
theorem imageRestorationGrad_def (P : EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (e : EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin l)) :
    imageRestorationGrad P e w = (2 : ℝ) • P.adjoint (P w - e) := by rfl

/-- Pointwise evaluation of `imageRestorationGrad`. -/
@[simp, grind =]
theorem imageRestorationGrad_apply (P : EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (e : EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin l)) :
    imageRestorationGrad P e w = (2 : ℝ) • P.adjoint (P w - e) := by rfl

private lemma norm_apply_sub_sq_expansion
    (P : EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (e : EuclideanSpace ℝ (Fin d)) (w z : EuclideanSpace ℝ (Fin l)) :
    ‖P z - e‖ ^ 2 =
      ‖P w - e‖ ^ 2 + ⟪z - w, imageRestorationGrad P e w⟫_ℝ + ‖P (z - w)‖ ^ 2 := by
  have hsplit : P z - e = (P w - e) + P (z - w) := by rw [map_sub]; abel
  rw [hsplit, norm_add_sq_real, imageRestorationGrad_def, real_inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right, real_inner_comm]

/-- `imageRestorationGrad P e w = 2 P^*(P w - e)` is the exact Fréchet Hilbert-space gradient of
the smooth least-squares data-fidelity term $z \mapsto \|P z - e\|^2$ at $w$. -/
theorem hasGradientAt_imageRestorationDataFidelity
    (P : EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (e : EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin l)) :
    HasGradientAt (fun z ↦ ‖P z - e‖ ^ 2) (imageRestorationGrad P e w) w := by
  refine hasGradientAt_of_quad_remainder (C := ‖P‖ ^ 2) fun z ↦ ?_
  have hdiff : ‖P z - e‖ ^ 2 - ‖P w - e‖ ^ 2 - ⟪imageRestorationGrad P e w, z - w⟫_ℝ =
      ‖P (z - w)‖ ^ 2 := by
    rw [norm_apply_sub_sq_expansion P e w z, real_inner_comm (imageRestorationGrad P e w)]; ring
  rw [hdiff, abs_of_nonneg (sq_nonneg _), ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (P.le_opNorm (z - w)) 2

/-- Functional gradient identity
$\nabla(z \mapsto \|P z - e\|^2) = \mathrm{imageRestorationGrad}\,P\,e$. -/
theorem gradient_imageRestorationDataFidelity
    (P : EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (e : EuclideanSpace ℝ (Fin d)) :
    gradient (fun z ↦ ‖P z - e‖ ^ 2) = imageRestorationGrad P e :=
  gradient_eq (hasGradientAt_imageRestorationDataFidelity P e)

/-- The forward gradient $w \mapsto 2 P^*(Pw - e)$ is monotone on `EuclideanSpace ℝ (Fin l)`. -/
theorem isMonotoneOperator_imageRestorationGrad
    (P : EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (e : EuclideanSpace ℝ (Fin d)) : IsMonotoneOperator (imageRestorationGrad P e) := by
  rw [isMonotoneOperator_iff]; intro x y
  have hsub : imageRestorationGrad P e x - imageRestorationGrad P e y =
      (2 : ℝ) • P.adjoint (P (x - y)) := by
    rw [imageRestorationGrad_def, imageRestorationGrad_def, ← smul_sub, ← map_sub,
      sub_sub_sub_cancel_right, ← map_sub]
  rw [hsub, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
    real_inner_self_eq_norm_sq]; positivity

/-- The forward gradient $w \mapsto 2 P^*(Pw - e)$ is $(2\|P\|^2)$-Lipschitz continuous. -/
theorem lipschitzWith_imageRestorationGrad
    (P : EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (e : EuclideanSpace ℝ (Fin d)) : LipschitzWith (2 * ‖P‖₊ ^ 2) (imageRestorationGrad P e) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y; rw [dist_eq_norm, dist_eq_norm]
  have hsub : imageRestorationGrad P e x - imageRestorationGrad P e y =
      (2 : ℝ) • P.adjoint (P (x - y)) := by
    rw [imageRestorationGrad_def, imageRestorationGrad_def, ← smul_sub, ← map_sub,
      sub_sub_sub_cancel_right, ← map_sub]
  rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hadj : ‖P.adjoint‖ = ‖P‖ := LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint P
  calc 2 * ‖P.adjoint (P (x - y))‖
      ≤ 2 * (‖P.adjoint‖ * ‖P (x - y)‖) := by gcongr; exact P.adjoint.le_opNorm _
    _ ≤ 2 * (‖P‖ * (‖P‖ * ‖x - y‖)) := by rw [hadj]; gcongr; exact P.le_opNorm _
    _ = ((2 * ‖P‖₊ ^ 2 : ℝ≥0) : ℝ) * ‖x - y‖ := by push_cast [coe_nnNorm]; ring

/-- When $P \neq 0$, the Lipschitz constant $2\|P\|^2$ of `imageRestorationGrad P e` is strictly
positive. -/
theorem lipschitzWith_pos_imageRestorationGrad
    {P : EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin d)} (hP : P ≠ 0)
    (e : EuclideanSpace ℝ (Fin d)) :
    0 < (2 * ‖P‖₊ ^ 2 : ℝ≥0) ∧ LipschitzWith (2 * ‖P‖₊ ^ 2) (imageRestorationGrad P e) := by
  have hnorm : 0 < ‖P‖₊ := nnNorm_pos.mpr hP
  exact ⟨by positivity, lipschitzWith_imageRestorationGrad P e⟩

/-- For $\bar{\delta} > 0$, $w$ is a zero of
$\partial(\bar{\delta}\|\cdot\|_1) + \mathrm{imageRestorationGrad}_{P, e}$ if and only if $w$
globally minimizes `imageRestorationObj P e δBar`. -/
theorem mem_zeroSet_imageRestoration_iff_isMinOn
    (P : EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (e : EuclideanSpace ℝ (Fin d)) {δBar : ℝ} (hδ : 0 < δBar)
    (w : EuclideanSpace ℝ (Fin l)) :
    w ∈ zeroSet (opAdd (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin l)))
          (fun x : EuclideanSpace ℝ (Fin l) ↦ ((δBar * EuclideanSpace.l1Norm x : ℝ) : EReal)))
          (ofFun (imageRestorationGrad P e))) ↔
      IsMinOn (imageRestorationObj P e δBar) Set.univ w := by
  rw [mem_zeroSet_opAdd_ofFun_iff, TauCeti.mem_subdifferential_coe_iff, isMinOn_univ_iff]
  constructor
  · intro hsub z
    have hz := hsub z; rw [innerₗ_apply_apply, inner_neg_right] at hz
    rw [imageRestorationObj_def, imageRestorationObj_def, norm_apply_sub_sq_expansion P e w z]
    linarith [sq_nonneg ‖P (z - w)‖]
  · intro hmin z
    rw [innerₗ_apply_apply, inner_neg_right]
    suffices hle : ∀ ε > (0 : ℝ),
        δBar * EuclideanSpace.l1Norm w - ⟪z - w, imageRestorationGrad P e w⟫_ℝ ≤
          δBar * EuclideanSpace.l1Norm z + ε by linarith [le_of_forall_pos_le_add hle]
    intro ε hε
    set t : ℝ := min (1 / 2) (ε / (‖P (z - w)‖ ^ 2 + 1))
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
    have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    set wt : EuclideanSpace ℝ (Fin l) := (1 - t) • w + t • z
    have hwt_sub : wt - w = t • (z - w) := by dsimp only [wt]; module
    have hconv := ((convexOn_l1Norm l).smul hδ.le).2 (mem_univ w) (mem_univ z)
      (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hconv
    have hmin_wt := hmin wt
    rw [imageRestorationObj_def, imageRestorationObj_def,
      norm_apply_sub_sq_expansion P e w wt, hwt_sub, real_inner_smul_left, map_smul, norm_smul,
      Real.norm_of_nonneg ht0.le, mul_pow] at hmin_wt
    have hmul : 0 ≤ t * (δBar * EuclideanSpace.l1Norm z - δBar * EuclideanSpace.l1Norm w +
        ⟪z - w, imageRestorationGrad P e w⟫_ℝ + t * ‖P (z - w)‖ ^ 2) := by linarith
    have hstep := nonneg_of_mul_nonneg_right hmul ht0
    have ht_bound : t * ‖P (z - w)‖ ^ 2 ≤ ε := by
      have h1 : t * (‖P (z - w)‖ ^ 2 + 1) ≤ ε :=
        (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
      nlinarith
    linarith

/-- For $\bar{\delta} > 0$, the monotone inclusion for $\ell_1$-regularized least-squares image
restoration has a nonempty solution set. -/
theorem nonempty_zeroSet_imageRestoration
    (P : EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (e : EuclideanSpace ℝ (Fin d)) {δBar : ℝ} (hδ : 0 < δBar) :
    (zeroSet (opAdd (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin l)))
      (fun x : EuclideanSpace ℝ (Fin l) ↦ ((δBar * EuclideanSpace.l1Norm x : ℝ) : EReal)))
      (ofFun (imageRestorationGrad P e)))).Nonempty := by
  set R : ℝ := ‖e‖ ^ 2 / δBar
  have hR : 0 ≤ R := div_nonneg (sq_nonneg _) hδ.le
  have hcont : Continuous (imageRestorationObj P e δBar) :=
    (((P.continuous.sub continuous_const).norm).pow 2).add
      (continuous_const.mul EuclideanSpace.continuous_l1Norm)
  obtain ⟨wStar, _, hwStar_min⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin l)) R).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self hR⟩ hcont.continuousOn
  have hwStar_le_zero : imageRestorationObj P e δBar wStar ≤ ‖e‖ ^ 2 := by
    simpa [imageRestorationObj_def] using hwStar_min (Metric.mem_closedBall_self hR)
  refine ⟨wStar, (mem_zeroSet_imageRestoration_iff_isMinOn P e hδ wStar).mpr ?_⟩
  rw [isMinOn_univ_iff]; intro z
  by_cases hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin l)) R
  · exact hwStar_min hz
  · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
    have hl1 : R ≤ EuclideanSpace.l1Norm z := hz.le.trans (EuclideanSpace.norm_le_l1Norm z)
    have hprod : ‖e‖ ^ 2 ≤ δBar * EuclideanSpace.l1Norm z :=
      calc ‖e‖ ^ 2 = δBar * R := by rw [mul_div_cancel₀ _ hδ.ne']
        _ ≤ δBar * EuclideanSpace.l1Norm z := mul_le_mul_of_nonneg_left hl1 hδ.le
    refine hwStar_le_zero.trans ?_
    rw [imageRestorationObj_def]; linarith [sq_nonneg ‖P z - e‖]

end ImageRestoration

/-! ### 3. Three-Dimensional Convex $\ell_1$-Regularized Minimization -/

section AcademicMin

/-- Smooth quadratic-linear component $\mathcal{P}(w) = \|w\|_2^2 + (-7 w_0 + w_1 - 3 w_2) + 4 w_0$
on `EuclideanSpace ℝ (Fin 3)`. -/
def academicMinSmooth (w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖w‖ ^ 2 + (-7 * w 0 + 1 * w 1 - 3 * w 2) + 4 * w 0

/-- Definitional unfolding of `academicMinSmooth`. -/
theorem academicMinSmooth_def (w : EuclideanSpace ℝ (Fin 3)) :
    academicMinSmooth w = ‖w‖ ^ 2 + (-7 * w 0 + 1 * w 1 - 3 * w 2) + 4 * w 0 := by rfl

/-- Pointwise evaluation of `academicMinSmooth`. -/
@[simp, grind =]
theorem academicMinSmooth_apply (w : EuclideanSpace ℝ (Fin 3)) :
    academicMinSmooth w = ‖w‖ ^ 2 + (-7 * w 0 + 1 * w 1 - 3 * w 2) + 4 * w 0 := by rfl

/-- Three-dimensional $\ell_1$-regularized quadratic objective
$\|w\|_2^2 + (-7 w_0 + w_1 - 3 w_2) + 4 w_0 + \|w\|_1$ on `EuclideanSpace ℝ (Fin 3)`. -/
def academicMinObj (w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖w‖ ^ 2 + (-7 * w 0 + 1 * w 1 - 3 * w 2) + 4 * w 0 + EuclideanSpace.l1Norm w

/-- Definitional unfolding of `academicMinObj`. -/
theorem academicMinObj_def (w : EuclideanSpace ℝ (Fin 3)) :
    academicMinObj w =
      ‖w‖ ^ 2 + (-7 * w 0 + 1 * w 1 - 3 * w 2) + 4 * w 0 + EuclideanSpace.l1Norm w := by rfl

/-- Pointwise evaluation of `academicMinObj`. -/
@[simp, grind =]
theorem academicMinObj_apply (w : EuclideanSpace ℝ (Fin 3)) :
    academicMinObj w =
      ‖w‖ ^ 2 + (-7 * w 0 + 1 * w 1 - 3 * w 2) + 4 * w 0 + EuclideanSpace.l1Norm w := by rfl

/-- Decomposition of `academicMinObj` into `academicMinSmooth` plus `EuclideanSpace.l1Norm`. -/
theorem academicMinObj_eq_add_l1Norm (w : EuclideanSpace ℝ (Fin 3)) :
    academicMinObj w = academicMinSmooth w + EuclideanSpace.l1Norm w := by rfl

/-- Forward gradient operator $T(w) = 2w + (-3, 1, -3)^\top$ of `academicMinSmooth`. -/
def academicMinGrad (w : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (2 : ℝ) • w + WithLp.toLp 2 ![-3, 1, -3]

/-- Definitional unfolding of `academicMinGrad`. -/
theorem academicMinGrad_def (w : EuclideanSpace ℝ (Fin 3)) :
    academicMinGrad w = (2 : ℝ) • w + WithLp.toLp 2 ![-3, 1, -3] := by rfl

/-- Pointwise evaluation of `academicMinGrad`. -/
@[simp, grind =]
theorem academicMinGrad_apply (w : EuclideanSpace ℝ (Fin 3)) :
    academicMinGrad w = (2 : ℝ) • w + WithLp.toLp 2 ![-3, 1, -3] := by rfl

private lemma academicMinSmooth_expansion (w z : EuclideanSpace ℝ (Fin 3)) :
    academicMinSmooth z =
      academicMinSmooth w + ⟪academicMinGrad w, z - w⟫_ℝ + ‖z - w‖ ^ 2 := by
  have hnorm_w : ‖w‖ ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have hnorm_z : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have hnorm_sub : ‖z - w‖ ^ 2 = (z 0 - w 0) ^ 2 + (z 1 - w 1) ^ 2 + (z 2 - w 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp
  have hinner : ⟪academicMinGrad w, z - w⟫_ℝ =
      (2 * w 0 - 3) * (z 0 - w 0) + (2 * w 1 + 1) * (z 1 - w 1) +
        (2 * w 2 - 3) * (z 2 - w 2) := by
    rw [academicMinGrad_def, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, RCLike.inner_apply,
      conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [academicMinSmooth_def, academicMinSmooth_def, hnorm_w, hnorm_z, hnorm_sub, hinner]
  ring

/-- The smooth quadratic-linear objective `academicMinSmooth` is convex on `Set.univ`. -/
theorem convexOn_academicMinSmooth : ConvexOn ℝ Set.univ academicMinSmooth := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  set m : EuclideanSpace ℝ (Fin 3) := a • x + b • y
  have hx := academicMinSmooth_expansion m x
  have hy := academicMinSmooth_expansion m y
  have hlin : a * ⟪academicMinGrad m, x - m⟫_ℝ + b * ⟪academicMinGrad m, y - m⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]
    have hzero : a • (x - m) + b • (y - m) = 0 := by
      ext i; dsimp only [m]
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
      linear_combination -(a * x i + b * y i) * hab
    rw [hzero, inner_zero_right]
  have hm : (a + b) * academicMinSmooth m = academicMinSmooth m := by rw [hab, one_mul]
  rw [hx, hy]
  linarith [hm, hlin, mul_nonneg ha (sq_nonneg ‖x - m‖), mul_nonneg hb (sq_nonneg ‖y - m‖)]

/-- `academicMinGrad w = 2 w + (-3, 1, -3)^\top` is the exact Fréchet Hilbert-space gradient of
`academicMinSmooth` at `w`. -/
theorem hasGradientAt_academicMinSmooth (w : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt academicMinSmooth (academicMinGrad w) w := by
  refine hasGradientAt_of_quad_remainder (C := 1) fun z ↦ ?_
  rw [academicMinSmooth_expansion w z,
    show academicMinSmooth w + ⟪academicMinGrad w, z - w⟫_ℝ + ‖z - w‖ ^ 2 -
      academicMinSmooth w - ⟪academicMinGrad w, z - w⟫_ℝ = ‖z - w‖ ^ 2 by ring,
    abs_of_nonneg (sq_nonneg _), one_mul]

/-- Functional gradient identity $\nabla \mathcal{P} = \mathrm{academicMinGrad}$ on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem gradient_academicMinSmooth : gradient academicMinSmooth = academicMinGrad :=
  gradient_eq hasGradientAt_academicMinSmooth

/-- Exact unique minimizer $w^* = (1, 0, 1)^\top$ of `academicMinObj`. -/
def academicMinSol : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 1]

/-- Definitional unfolding of `academicMinSol`. -/
theorem academicMinSol_def : academicMinSol = WithLp.toLp 2 ![1, 0, 1] := by rfl

/-- Coordinate `0` of `academicMinSol` equals `1`. -/
@[simp, grind =]
theorem academicMinSol_ofLp_zero : academicMinSol 0 = 1 := by rfl

/-- Coordinate `1` of `academicMinSol` equals `0`. -/
@[simp, grind =]
theorem academicMinSol_ofLp_one : academicMinSol 1 = 0 := by rfl

/-- Coordinate `2` of `academicMinSol` equals `1`. -/
@[simp, grind =]
theorem academicMinSol_ofLp_two : academicMinSol 2 = 1 := by rfl

/-- The forward gradient `academicMinGrad` is monotone on `EuclideanSpace ℝ (Fin 3)`. -/
theorem isMonotoneOperator_academicMinGrad : IsMonotoneOperator academicMinGrad := by
  rw [isMonotoneOperator_iff]; intro x y
  have hsub : academicMinGrad x - academicMinGrad y = (2 : ℝ) • (x - y) := by
    rw [academicMinGrad_def, academicMinGrad_def, add_sub_add_right_eq_sub, ← smul_sub]
  rw [hsub, real_inner_smul_left, real_inner_self_eq_norm_sq]; positivity

/-- The forward gradient `academicMinGrad` is $2$-Lipschitz continuous on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem lipschitzWith_academicMinGrad : LipschitzWith 2 academicMinGrad := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  rw [dist_eq_norm, dist_eq_norm, academicMinGrad_def, academicMinGrad_def,
    add_sub_add_right_eq_sub, ← smul_sub, norm_smul]; simp

/-- The zero set of $\partial \|\cdot\|_1 + \mathrm{academicMinGrad}$ on `EuclideanSpace ℝ (Fin 3)`
is `{academicMinSol}`. -/
theorem zeroSet_academicMin :
    zeroSet (opAdd (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 3)))
      (fun w : EuclideanSpace ℝ (Fin 3) ↦ ((EuclideanSpace.l1Norm w : ℝ) : EReal)))
      (ofFun academicMinGrad)) = {academicMinSol} := by
  ext w; rw [mem_zeroSet_opAdd_ofFun_iff, mem_singleton_iff]
  have h1mul : (fun x : EuclideanSpace ℝ (Fin 3) ↦ ((EuclideanSpace.l1Norm x : ℝ) : EReal)) =
      fun x ↦ ((1 * EuclideanSpace.l1Norm x : ℝ) : EReal) := by simp
  rw [h1mul, mem_subdifferential_smul_l1Norm_iff]
  constructor
  · intro hc
    have h0 := hc 0; have h1 := hc 1; have h2 := hc 2
    simp only [PiLp.neg_apply, academicMinGrad_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, one_mul, abs_le] at h0 h1 h2
    have hw0 : w 0 = 1 := by
      rw [abs_of_pos (by linarith [h0.1.2])] at h0; nlinarith [h0.2]
    have hw1 : w 1 = 0 := by
      rw [abs_of_nonpos (by linarith [h1.1.1])] at h1; nlinarith [h1.2]
    have hw2 : w 2 = 1 := by
      rw [abs_of_pos (by linarith [h2.1.2])] at h2; nlinarith [h2.2]
    ext i; fin_cases i; exacts [hw0, hw1, hw2]
  · rintro rfl i; fin_cases i <;> norm_num [academicMinGrad_def, academicMinSol_def]

/-- The monotone inclusion for the three-dimensional $\ell_1$-regularized quadratic minimization
has a nonempty zero set. -/
theorem nonempty_zeroSet_academicMin :
    (zeroSet (opAdd (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 3)))
      (fun w : EuclideanSpace ℝ (Fin 3) ↦ ((EuclideanSpace.l1Norm w : ℝ) : EReal)))
      (ofFun academicMinGrad))).Nonempty := by
  rw [zeroSet_academicMin]
  exact singleton_nonempty academicMinSol

/-- For every anchor $\hat{v} \in \mathbb{R}^3$, the metric projection onto the zero set of
$\partial \|\cdot\|_1 + \mathrm{academicMinGrad}$ equals `academicMinSol`. -/
theorem nearestPointProj_zeroSet_academicMin (vHat : EuclideanSpace ℝ (Fin 3)) :
    Metric.nearestPointProj (zeroSet (opAdd
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 3)))
        (fun w : EuclideanSpace ℝ (Fin 3) ↦ ((EuclideanSpace.l1Norm w : ℝ) : EReal)))
      (ofFun academicMinGrad))) vHat = academicMinSol := by
  have hmem := nearestPointProj_zeroSet_opAdd_mem (isMaximalMonotone_subdifferential_l1Norm 3)
    isMonotoneOperator_academicMinGrad lipschitzWith_academicMinGrad
    nonempty_zeroSet_academicMin vHat
  exact mem_singleton_iff.mp (zeroSet_academicMin.subset hmem)

/-- Strict global optimality: `academicMinObj academicMinSol < academicMinObj w` for every
`w ≠ academicMinSol`. -/
theorem academicMinObj_lt_of_ne {w : EuclideanSpace ℝ (Fin 3)} (hw : w ≠ academicMinSol) :
    academicMinObj academicMinSol < academicMinObj w := by
  have hpos_norm : 0 < ‖w - academicMinSol‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hw)
  have hnorm_w : ‖w‖ ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have hnorm_sol : ‖academicMinSol‖ ^ 2 = 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; norm_num [academicMinSol_def]
  have hnorm_sub : ‖w - academicMinSol‖ ^ 2 =
      (w 0 - 1) ^ 2 + (w 1) ^ 2 + (w 2 - 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp [academicMinSol_def]
  have hl1_w : EuclideanSpace.l1Norm w = |w 0| + |w 1| + |w 2| := by
    rw [EuclideanSpace.l1Norm_def, Fin.sum_univ_three]
  have hl1_sol : EuclideanSpace.l1Norm academicMinSol = 2 := by
    rw [EuclideanSpace.l1Norm_def, Fin.sum_univ_three]; norm_num [academicMinSol_def]
  rw [academicMinObj_def, academicMinObj_def, hnorm_w, hnorm_sol, hl1_w, hl1_sol]
  simp only [academicMinSol_ofLp_zero, academicMinSol_ofLp_one, academicMinSol_ofLp_two]
  have hident :
      ((w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 +
        (-7 * w 0 + 1 * w 1 - 3 * w 2) + 4 * w 0 +
        (|w 0| + |w 1| + |w 2|)) -
      (2 + (-7 * 1 + 1 * 0 - 3 * 1) + 4 * 1 + 2) =
      ((w 0 - 1) ^ 2 + (w 1) ^ 2 + (w 2 - 1) ^ 2) +
        (|w 0| - w 0) + (|w 1| + w 1) + (|w 2| - w 2) := by ring
  rw [← hnorm_sub] at hident
  linarith [le_abs_self (w 0), neg_le_abs (w 1), le_abs_self (w 2)]

/-- Equivalence between the monotone inclusion $0 \in (\partial \|\cdot\|_1 + \nabla \mathcal{P})w$
and global minimization of `academicMinObj` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem mem_zeroSet_academicMin_iff_isMinOn (w : EuclideanSpace ℝ (Fin 3)) :
    w ∈ zeroSet (opAdd (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 3)))
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ ((EuclideanSpace.l1Norm x : ℝ) : EReal)))
      (ofFun academicMinGrad)) ↔ IsMinOn academicMinObj Set.univ w := by
  rw [zeroSet_academicMin, mem_singleton_iff, isMinOn_univ_iff]
  refine ⟨?_, fun hmin ↦ by_contra fun hw ↦ not_lt_of_ge (hmin academicMinSol)
    (academicMinObj_lt_of_ne hw)⟩
  rintro rfl z
  rcases eq_or_ne z academicMinSol with rfl | hz
  · exact le_rfl
  · exact (academicMinObj_lt_of_ne hz).le

end AcademicMin

end

end Papers.arxiv_2208_06871
