module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukang Sun, Peter Richtárik, "Improved
   Stein Variational Gradient Descent with Importance Weights", arXiv:2210.00462 (v1),
   https://arxiv.org/abs/2210.00462. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00462.Defs

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.CompactSupport

/-!
# Spatial Integration by Parts and the Continuity Equation PDE Bridge

Spatial divergence theorem on $\mathbb{R}^d$, time-derivative regularity lemmas for jointly $C^1$
space-time functions, and the bidirectional equivalence between `TauCeti.IsContinuityEquation` and
the pointwise continuity PDE $\partial_t \rho_t + \mathrm{div}(\rho_t v_t) = 0$ for
*Improved Stein Variational Gradient Descent with Importance Weights* (`arXiv:2210.00462v1`,
Lukang Sun and Peter Richtárik), proved under standard Lean axioms.

## Main declarations

* `integral_eucDiv_eq_zero`: spatial integration by parts for $C^1$ integrable vector fields with
  integrable Euclidean divergence.
* `hasDerivAt_uncurry_time`, `continuous_deriv_uncurry_time`: pointwise time differentiability and
  spatial continuity of $\partial_t \rho_t(x)$ for jointly $C^1$ space-time maps.
* `isContinuityEquation_implies_pde`: `TauCeti.IsContinuityEquation` implies the pointwise PDE
  $\partial_t \rho_t(x) + \mathrm{div}(\rho_t v_t)(x) = 0$ on $(a, b) \times \mathbb{R}^d$.
* `isContinuityEquation_of_pde`: converse construction of `TauCeti.IsContinuityEquation` from a
  measurable family of smooth probability densities, a jointly $C^1$ velocity field, an $L^1$
  momentum bound, and the pointwise continuity PDE.

## Source correspondence

* `iclr2023_conference.tex:222-226, 470-473` (`\label{eq:conservationofmass}`): continuity
  equation PDE bridge.
-/

public section

namespace Papers.arxiv_2210_00462

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

/-! ### Spatial Integration by Parts and the Continuity Equation PDE Bridge -/

section ContinuityBridge

private lemma integral_eucDiv_eq_zero_of_hasCompactSupport {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    Integrable (eucDiv f) ∧ ∫ x, eucDiv f x = 0 := by
  rcases d with _ | n
  · have h0 : ∀ x, eucDiv f x = 0 := fun x ↦ by
      rw [← trace_jacobianMatrix]
      simp [Matrix.trace]
    simp [h0]
  · let e := EuclideanSpace.equiv (Fin (n + 1)) ℝ
    let g : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun y ↦ e (f (e.symm y))
    have hg : ContDiff ℝ 1 g := (e.contDiff.comp hf).comp e.symm.contDiff
    have hgc : HasCompactSupport g :=
      (hc.comp_isClosedEmbedding e.symm.toHomeomorph.isClosedEmbedding).comp_left (map_zero e)
    obtain ⟨hD_int, hD_zero⟩ := MeasureTheory.integral_divergence_eq_zero hg hgc
    have hDeq : ∀ y, ∑ i : Fin (n + 1), fderiv ℝ g y (Pi.single i 1) i =
        eucDiv f (e.symm y) := by
      intro y
      rw [← trace_jacobianMatrix, Matrix.trace]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.diag_apply, jacobianMatrix_apply]
      have hfd : fderiv ℝ g y =
          (e : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] (Fin (n + 1) → ℝ)) ∘L
          (fderiv ℝ f (e.symm y)) ∘L
          (e.symm : (Fin (n + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) := by
        have h1 : HasFDerivAt (fun z ↦ f (e.symm z))
            ((fderiv ℝ f (e.symm y)).comp (e.symm : _ →L[ℝ] _)) y :=
          (hf.differentiable one_ne_zero _).hasFDerivAt.comp y e.symm.hasFDerivAt
        exact (e.hasFDerivAt.comp y h1).fderiv
      rw [hfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      have hbas : e.symm (Pi.single i 1) = EuclideanSpace.basisFun (Fin (n + 1)) ℝ i := by
        refine PiLp.ext fun j ↦ ?_
        by_cases hij : j = i <;> simp [e, EuclideanSpace.basisFun_apply, hij]
      change e (fderiv ℝ f (e.symm y) (e.symm (Pi.single i 1))) i =
        fderiv ℝ f (e.symm y) (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i) i
      rw [hbas]
      rfl
    have hDeq' : (fun y ↦ ∑ i : Fin (n + 1), fderiv ℝ g y (Pi.single i 1) i) =
        fun y ↦ eucDiv f (e.symm y) := funext hDeq
    rw [hDeq'] at hD_int hD_zero
    let me := e.symm.toHomeomorph.toMeasurableEquiv
    have hmp : MeasurePreserving me := PiLp.volume_preserving_toLp (Fin (n + 1))
    have hint : Integrable (eucDiv f) := (hmp.integrable_comp_emb me.measurableEmbedding).1 hD_int
    refine ⟨hint, ?_⟩
    rw [← hmp.integral_comp' (g := eucDiv f)]
    exact hD_zero

private lemma trace_clm_continuous {d : ℕ} :
    Continuous (fun f : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) := by
  let L : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
      map_add' := fun _ _ ↦ LinearMap.map_add _ _ _
      map_smul' := fun _ _ ↦ LinearMap.map_smul _ _ _ }
  exact L.continuous_of_finiteDimensional

private lemma continuous_eucDiv {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hf : ContDiff ℝ 1 f) :
    Continuous (eucDiv f) := by
  refine (trace_clm_continuous.comp (hf.continuous_fderiv one_ne_zero)).congr fun x ↦ ?_
  rw [eucDiv_def]
  rfl

/-- Spatial integration by parts: if $f : \mathbb{R}^d \to \mathbb{R}^d$ is $C^1$, integrable,
and has integrable Euclidean divergence, then
$\int_{\mathbb{R}^d} \mathrm{div}(f)(x)\, dx = 0$. -/
theorem integral_eucDiv_eq_zero {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ContDiff ℝ 1 f) (hf_int : Integrable f) (hdiv_int : Integrable (eucDiv f)) :
    ∫ x, eucDiv f x = 0 := by
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hχ1 : ContDiff ℝ 1 (χ : EuclideanSpace ℝ (Fin d) → ℝ) := χ.contDiff
  have hχ_grad_cont : Continuous (gradient (χ : EuclideanSpace ℝ (Fin d) → ℝ)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hχ1.continuous_fderiv one_ne_zero)
  have hχ_grad_supp : HasCompactSupport (gradient (χ : EuclideanSpace ℝ (Fin d) → ℝ)) := by
    refine HasCompactSupport.of_support_subset_isCompact χ.hasCompactSupport fun x hx ↦ ?_
    by_contra hnx
    have hfd0 : fderiv ℝ (χ : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 :=
      fderiv_of_notMem_tsupport ℝ hnx
    have hg0 : gradient (χ : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
      refine ext_inner_right ℝ fun w ↦ ?_
      rw [inner_gradient_left, hfd0]
      simp
    exact hx hg0
  obtain ⟨C, hC⟩ := hχ_grad_cont.bounded_above_of_compact_support hχ_grad_supp
  let χn : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x ↦ χ (((n : ℝ) + 1)⁻¹ • x)
  let F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x ↦ eucDiv (fun y ↦ χn n y • f y) x
  have hχn_diff : ∀ n, ContDiff ℝ 1 (χn n) := fun n ↦
    hχ1.comp ((contDiff_const : ContDiff ℝ 1
      (fun _ : EuclideanSpace ℝ (Fin d) ↦ ((n : ℝ) + 1)⁻¹)).smul contDiff_id)
  have hF_zero : ∀ n, ∫ x, F n x = 0 := fun n ↦ by
    have hrn_ne : ((n : ℝ) + 1)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    have hχn_supp : HasCompactSupport (χn n) :=
      χ.hasCompactSupport.comp_isClosedEmbedding
        (Homeomorph.smulOfNeZero ((n : ℝ) + 1)⁻¹ hrn_ne).isClosedEmbedding
    exact (integral_eucDiv_eq_zero_of_hasCompactSupport ((hχn_diff n).smul hf)
      hχn_supp.smul_right).2
  have hχn_grad : ∀ n x,
      gradient (χn n) x = ((n : ℝ) + 1)⁻¹ • gradient (χ : EuclideanSpace ℝ (Fin d) → ℝ)
        (((n : ℝ) + 1)⁻¹ • x) := by
    intro n x
    have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ((n : ℝ) + 1)⁻¹ • y)
        (((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ _) x :=
      (hasFDerivAt_id x).const_smul ((n : ℝ) + 1)⁻¹
    have hcomp : HasFDerivAt (χn n)
        ((fderiv ℝ (χ : EuclideanSpace ℝ (Fin d) → ℝ) (((n : ℝ) + 1)⁻¹ • x)).comp
          (((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ _)) x :=
      (hχ1.differentiable one_ne_zero _).hasFDerivAt.comp x hlin
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [inner_gradient_left, hcomp.fderiv, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.id_apply, map_smul,
      real_inner_smul_left, inner_gradient_left, smul_eq_mul]
  have hF_eq : ∀ n x, F n x = χn n x * eucDiv f x + ⟪gradient (χn n) x, f x⟫_ℝ :=
    fun n x ↦ eucDiv_smul
      ((hχn_diff n).differentiable one_ne_zero x) (hf.differentiable one_ne_zero x)
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) volume := fun n ↦
    (continuous_eucDiv ((hχn_diff n).smul hf)).aestronglyMeasurable
  have hbound_int : Integrable (fun x ↦ ‖eucDiv f x‖ + C * ‖f x‖) :=
    hdiv_int.norm.add (hf_int.norm.const_mul C)
  have hbound : ∀ n, ∀ᵐ x, ‖F n x‖ ≤ ‖eucDiv f x‖ + C * ‖f x‖ := by
    refine fun n ↦ Filter.Eventually.of_forall fun x ↦ ?_
    rw [hF_eq]
    have h1 : |χn n x| ≤ 1 := by rw [abs_of_nonneg χ.nonneg]; exact χ.le_one
    have hrn_ge : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [n.cast_nonneg (α := ℝ)]
    have h2 : ‖gradient (χn n) x‖ ≤ C := by
      rw [hχn_grad, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc ((n : ℝ) + 1)⁻¹ * ‖gradient (χ : EuclideanSpace ℝ (Fin d) → ℝ)
              (((n : ℝ) + 1)⁻¹ • x)‖
          ≤ 1 * C := mul_le_mul (inv_le_one_of_one_le₀ hrn_ge) (hC _) (norm_nonneg _) zero_le_one
        _ = C := one_mul C
    calc ‖χn n x * eucDiv f x + ⟪gradient (χn n) x, f x⟫_ℝ‖
        ≤ ‖χn n x * eucDiv f x‖ + ‖⟪gradient (χn n) x, f x⟫_ℝ‖ := norm_add_le _ _
      _ ≤ 1 * ‖eucDiv f x‖ + C * ‖f x‖ := by
          refine add_le_add ?_ ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)))
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = ‖eucDiv f x‖ + C * ‖f x‖ := by rw [one_mul]
  have hlim : ∀ᵐ x, Tendsto (fun n ↦ F n x) atTop (𝓝 (eucDiv f x)) := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    simp_rw [hF_eq]
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ one_div ((n : ℝ) + 1)
    have hpt : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • x) atTop
        (𝓝 (0 : EuclideanSpace ℝ (Fin d))) := by simpa using hinv.smul_const x
    have hχlim : Tendsto (fun n ↦ χn n x) atTop (𝓝 1) := by
      rw [← χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)]
      exact (χ.continuous.tendsto 0).comp hpt
    have hgrad_lim : Tendsto (fun n ↦ ⟪gradient (χn n) x, f x⟫_ℝ) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ ?_) (by simpa using hinv.mul_const (C * ‖f x‖)))
      rw [hχn_grad, real_inner_smul_left, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ ((n : ℝ) + 1)⁻¹)]
      exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))) (by positivity)
    simpa using (hχlim.mul_const (eucDiv f x)).add hgrad_lim
  have htend := tendsto_integral_of_dominated_convergence _ hF_meas hbound_int hbound hlim
  simp_rw [hF_zero] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

private lemma fderiv_prod_apply_one_vel {d : ℕ}
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ} {x v : EuclideanSpace ℝ (Fin d)}
    (hφ : DifferentiableAt ℝ φ (t, x)) :
    fderiv ℝ φ (t, x) (1, v) =
      deriv (fun s ↦ φ (s, x)) t + ⟪gradient (fun y ↦ φ (t, y)) x, v⟫_ℝ := by
  have hsplit : fderiv ℝ φ (t, x) (1, v) = fderiv ℝ φ (t, x) ((1, 0) + (0, v)) := by
    congr 1; ext <;> simp
  rw [hsplit, map_add]
  congr 1
  · have h1 : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, (0 : EuclideanSpace ℝ (Fin d))) t :=
      HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t x)
    exact (hφ.hasFDerivAt.comp_hasDerivAt t h1).deriv.symm
  · have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (t, y))
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) x :=
      (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
    have hgrad : fderiv ℝ (fun y ↦ φ (t, y)) x =
        (fderiv ℝ φ (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ _) :=
      (hφ.hasFDerivAt.comp x h2).fderiv
    have h0v : (fderiv ℝ φ (t, x)) (0, v) = (fderiv ℝ (fun y ↦ φ (t, y)) x) v := by
      rw [hgrad]; rfl
    rw [h0v, inner_gradient_left]

/-- For a jointly $C^1$ family `ρ` on `(a, b) × E`, the time slice `s ↦ ρ s x` is
differentiable at every `t ∈ (a, b)` with derivative `deriv (fun s ↦ ρ s x) t`. -/
theorem hasDerivAt_uncurry_time {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : ℝ → E → F} {a b t : ℝ} {x : E}
    (ht : t ∈ Ioo a b) (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ) (Ioo a b ×ˢ univ)) :
    HasDerivAt (fun s ↦ ρ s x) (deriv (fun s ↦ ρ s x) t) t := by
  have hopen : IsOpen (Ioo a b ×ˢ (univ : Set E)) := isOpen_Ioo.prod isOpen_univ
  have hfd : DifferentiableAt ℝ (Function.uncurry ρ) (t, x) :=
    (hρ.contDiffAt (hopen.mem_nhds ⟨ht, mem_univ x⟩)).differentiableAt one_ne_zero
  have h1 : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, (0 : E)) t :=
    HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t x)
  have hcomp := hfd.hasFDerivAt.comp_hasDerivAt t h1
  change HasDerivAt (fun s ↦ ρ s x) (fderiv ℝ (Function.uncurry ρ) (t, x) (1, 0)) t at hcomp
  exact hcomp.deriv ▸ hcomp

private lemma deriv_uncurry_eq_fderiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : ℝ → E → F} {a b t : ℝ} {x : E}
    (ht : t ∈ Ioo a b) (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ) (Ioo a b ×ˢ univ)) :
    deriv (fun s ↦ ρ s x) t = fderiv ℝ (Function.uncurry ρ) (t, x) (1, 0) := by
  have hopen : IsOpen (Ioo a b ×ˢ (univ : Set E)) := isOpen_Ioo.prod isOpen_univ
  have hfd : DifferentiableAt ℝ (Function.uncurry ρ) (t, x) :=
    (hρ.contDiffAt (hopen.mem_nhds ⟨ht, mem_univ x⟩)).differentiableAt one_ne_zero
  have h1 : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, (0 : E)) t :=
    HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t x)
  exact (hfd.hasFDerivAt.comp_hasDerivAt t h1).deriv

/-- For a jointly $C^1$ family `ρ` on `(a, b) × E` and `t₀ ∈ (a, b)`, the spatial map
`x ↦ deriv (fun u ↦ ρ u x) t₀` is continuous on `E`. -/
theorem continuous_deriv_uncurry_time {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : ℝ → E → F} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo a b) (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ) (Ioo a b ×ˢ univ)) :
    Continuous (fun x ↦ deriv (fun u ↦ ρ u x) t₀) := by
  have hopen : IsOpen (Ioo a b ×ˢ (univ : Set E)) := isOpen_Ioo.prod isOpen_univ
  have hD : ContinuousOn (fderiv ℝ (Function.uncurry ρ)) (Ioo a b ×ˢ univ) :=
    (hρ.continuousOn_fderivWithin hopen.uniqueDiffOn le_rfl).congr fun p hp ↦
      (fderivWithin_eq_fderiv (hopen.uniqueDiffWithinAt hp)
        ((hρ.contDiffAt (hopen.mem_nhds hp)).differentiableAt one_ne_zero)).symm
  have hDc : Continuous (fun x : E ↦ fderiv ℝ (Function.uncurry ρ) (t₀, x) (1, (0 : E))) :=
    (hD.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x ↦ ⟨ht₀, mem_univ x⟩)).clm_apply continuous_const
  exact hDc.congr fun x ↦ (deriv_uncurry_eq_fderiv ht₀ hρ).symm

private lemma gradient_uncurry_eq_fderiv {d : ℕ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {a b t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (ht : t ∈ Ioo a b) (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ) (Ioo a b ×ˢ univ)) :
    gradient (ρ t) x = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
      ((fderiv ℝ (Function.uncurry ρ) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ _)) := by
  have hopen : IsOpen (Ioo a b ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d)))) :=
    isOpen_Ioo.prod isOpen_univ
  have hfd : DifferentiableAt ℝ (Function.uncurry ρ) (t, x) :=
    (hρ.contDiffAt (hopen.mem_nhds ⟨ht, mem_univ x⟩)).differentiableAt one_ne_zero
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (t, y))
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  rw [← (InnerProductSpace.toDual ℝ _).symm_apply_apply (gradient (ρ t) x), toDual_gradient]
  exact congrArg (InnerProductSpace.toDual ℝ _).symm (hfd.hasFDerivAt.comp x h2).fderiv

private lemma eucDiv_uncurry_eq_trace {d : ℕ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {a b t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (ht : t ∈ Ioo a b) (hv : ContDiffOn ℝ 1 (Function.uncurry v) (Ioo a b ×ˢ univ)) :
    eucDiv (v t) x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (((fderiv ℝ (Function.uncurry v) (t, x)).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
  have hopen : IsOpen (Ioo a b ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d)))) :=
    isOpen_Ioo.prod isOpen_univ
  have hfd : DifferentiableAt ℝ (Function.uncurry v) (t, x) :=
    (hv.contDiffAt (hopen.mem_nhds ⟨ht, mem_univ x⟩)).differentiableAt one_ne_zero
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (t, y))
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  rw [eucDiv_def]
  have hfeq : fderiv ℝ (v t) x =
      (fderiv ℝ (Function.uncurry v) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ _) :=
    (hfd.hasFDerivAt.comp x h2).fderiv
  rw [hfeq]

private lemma continuousOn_pde_residual {d : ℕ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {a b : ℝ}
    (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ) (Ioo a b ×ˢ univ))
    (hv : ContDiffOn ℝ 1 (Function.uncurry v) (Ioo a b ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      deriv (fun s ↦ ρ s p.2) p.1 + eucDiv (fun y ↦ ρ p.1 y • v p.1 y) p.2)
      (Ioo a b ×ˢ univ) := by
  let U : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Ioo a b ×ˢ univ
  have hopen : IsOpen U := isOpen_Ioo.prod isOpen_univ
  have hDρ : ContinuousOn (fderiv ℝ (Function.uncurry ρ)) U :=
    (hρ.continuousOn_fderivWithin hopen.uniqueDiffOn le_rfl).congr fun p hp ↦
      (fderivWithin_eq_fderiv (hopen.uniqueDiffWithinAt hp)
        ((hρ.contDiffAt (hopen.mem_nhds hp)).differentiableAt one_ne_zero)).symm
  have hDv : ContinuousOn (fderiv ℝ (Function.uncurry v)) U :=
    (hv.continuousOn_fderivWithin hopen.uniqueDiffOn le_rfl).congr fun p hp ↦
      (fderivWithin_eq_fderiv (hopen.uniqueDiffWithinAt hp)
        ((hv.contDiffAt (hopen.mem_nhds hp)).differentiableAt one_ne_zero)).symm
  have hdt : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      deriv (fun s ↦ ρ s p.2) p.1) U :=
    (hDρ.clm_apply (continuousOn_const : ContinuousOn
      (fun _ ↦ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))) U)).congr fun p hp ↦
      deriv_uncurry_eq_fderiv hp.1 hρ
  have hgrad : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ gradient (ρ p.1) p.2) U :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp_continuousOn
      (hDρ.clm_comp continuousOn_const)).congr fun p hp ↦ gradient_uncurry_eq_fderiv hp.1 hρ
  have hdiv : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ eucDiv (v p.1) p.2) U :=
    (trace_clm_continuous.comp_continuousOn
      (hDv.clm_comp continuousOn_const)).congr fun p hp ↦ eucDiv_uncurry_eq_trace hp.1 hv
  have hsmul : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      eucDiv (fun y ↦ ρ p.1 y • v p.1 y) p.2) U := by
    refine ((hρ.continuousOn.mul hdiv).add (hgrad.inner hv.continuousOn)).congr fun p hp ↦ ?_
    have hdρ : DifferentiableAt ℝ (ρ p.1) p.2 :=
      ((hρ.contDiffAt (hopen.mem_nhds hp)).comp p.2
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero
    have hdv : DifferentiableAt ℝ (v p.1) p.2 :=
      ((hv.contDiffAt (hopen.mem_nhds hp)).comp p.2
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero
    exact eucDiv_smul hdρ hdv
  exact hdt.add hsmul

private lemma integral_integral_fderiv_densityMeasure_eq {d : ℕ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {a b : ℝ}
    (hρ_nonneg : ∀ t ∈ Ioo a b, ∀ x, 0 ≤ ρ t x)
    (hρ_diff : ContDiffOn ℝ 1 (Function.uncurry ρ) (Ioo a b ×ˢ univ))
    (hv_diff : ContDiffOn ℝ 1 (Function.uncurry v) (Ioo a b ×ˢ univ))
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo a b ×ˢ univ) :
    ∫ t in Ioo a b, ∫ x, fderiv ℝ φ (t, x) (1, v t x) ∂(densityMeasure (ρ t)) =
      - ∫ p in Ioo a b ×ˢ univ, φ p *
        (deriv (fun s ↦ ρ s p.2) p.1 + eucDiv (fun y ↦ ρ p.1 y • v p.1 y) p.2) := by
  let U : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Ioo a b ×ˢ univ
  have hopen : IsOpen U := isOpen_Ioo.prod isOpen_univ
  have hφd : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  have hK2 : IsCompact (Prod.snd '' tsupport φ) := hφc.isCompact.image continuous_snd
  have hzero_out : ∀ t x, (t, x) ∉ tsupport φ →
      φ (t, x) = 0 ∧ deriv (fun s ↦ φ (s, x)) t = 0 ∧
      gradient (fun y ↦ φ (t, y)) x = 0 := by
    intro t x hnt
    have h0 : φ (t, x) = 0 := image_eq_zero_of_notMem_tsupport hnt
    have hfd0 : fderiv ℝ φ (t, x) = 0 := fderiv_of_notMem_tsupport ℝ hnt
    have h1' : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, (0 : EuclideanSpace ℝ (Fin d))) t :=
      HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t x)
    have hdt0 : deriv (fun s ↦ φ (s, x)) t = 0 := by
      have hcd := ((hφd (t, x)).hasFDerivAt.comp_hasDerivAt t h1').deriv
      change deriv (fun s ↦ φ (s, x)) t = fderiv ℝ φ (t, x) (1, 0) at hcd
      rw [hcd, hfd0]
      simp
    have h2' : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (t, y))
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) x :=
      (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
    have hgr0 : gradient (fun y ↦ φ (t, y)) x = 0 := by
      have hfeq : fderiv ℝ (fun y ↦ φ (t, y)) x =
          (fderiv ℝ φ (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ _) :=
        ((hφd (t, x)).hasFDerivAt.comp x h2').fderiv
      refine ext_inner_right ℝ fun w ↦ ?_
      rw [inner_gradient_left, hfeq, hfd0]
      simp
    exact ⟨h0, hdt0, hgr0⟩
  have h1 : ∀ t ∈ Ioo a b,
      ∫ x, fderiv ℝ φ (t, x) (1, v t x) ∂(densityMeasure (ρ t)) =
      (∫ x, deriv (fun s ↦ φ (s, x)) t * ρ t x) -
        ∫ x, φ (t, x) * eucDiv (fun y ↦ ρ t y • v t y) x := by
    intro t ht
    have hρt_diff : ContDiff ℝ 1 (ρ t) :=
      hρ_diff.comp_contDiff (contDiff_const.prodMk contDiff_id) fun x ↦ ⟨ht, mem_univ x⟩
    have hvt_diff : ContDiff ℝ 1 (v t) :=
      hv_diff.comp_contDiff (contDiff_const.prodMk contDiff_id) fun x ↦ ⟨ht, mem_univ x⟩
    rw [integral_densityMeasure hρt_diff.continuous.measurable (hρ_nonneg t ht)]
    have hsplit : ∀ x, ρ t x • fderiv ℝ φ (t, x) (1, v t x) =
        deriv (fun s ↦ φ (s, x)) t * ρ t x +
        ⟪gradient (fun y ↦ φ (t, y)) x, ρ t x • v t x⟫_ℝ := fun x ↦ by
      rw [smul_eq_mul, fderiv_prod_apply_one_vel (hφd (t, x)), mul_add, mul_comm (ρ t x),
        real_inner_smul_right]
    simp_rw [hsplit]
    have hK2_out : ∀ x, x ∉ Prod.snd '' tsupport φ → (t, x) ∉ tsupport φ := fun x hx h ↦
      hx ⟨(t, x), h, rfl⟩
    have hA_supp : HasCompactSupport (fun x ↦ deriv (fun s ↦ φ (s, x)) t * ρ t x) :=
      HasCompactSupport.of_support_subset_isCompact hK2 fun x hx ↦ by
        by_contra hnx
        simp [(hzero_out t x (hK2_out x hnx)).2.1] at hx
    have hA_cont : Continuous (fun x ↦ deriv (fun s ↦ φ (s, x)) t * ρ t x) := by
      have hdt_cont : Continuous (fun x ↦ deriv (fun s ↦ φ (s, x)) t) := by
        have hcomp : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
            fderiv ℝ φ (t, x) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))) :=
          ((hφ.continuous_fderiv one_ne_zero).comp
            ((continuous_const : Continuous
              (fun _ : EuclideanSpace ℝ (Fin d) ↦ t)).prodMk continuous_id)).clm_apply
            continuous_const
        refine hcomp.congr fun x ↦ ?_
        have h1' : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, (0 : EuclideanSpace ℝ (Fin d))) t :=
          HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t x)
        exact ((hφd (t, x)).hasFDerivAt.comp_hasDerivAt t h1').deriv.symm
      exact hdt_cont.mul hρt_diff.continuous
    have hA_int := hA_cont.integrable_of_hasCompactSupport (μ := volume) hA_supp
    have hB_supp : HasCompactSupport (fun x ↦
        ⟪gradient (fun y ↦ φ (t, y)) x, ρ t x • v t x⟫_ℝ) :=
      HasCompactSupport.of_support_subset_isCompact hK2 fun x hx ↦ by
        by_contra hnx
        have : ⟪gradient (fun y ↦ φ (t, y)) x, ρ t x • v t x⟫_ℝ = 0 := by
          rw [(hzero_out t x (hK2_out x hnx)).2.2, inner_zero_left]
        exact hx this
    have hφt : ContDiff ℝ 1 (fun y ↦ φ (t, y)) := hφ.comp (contDiff_const.prodMk contDiff_id)
    have hB_cont : Continuous (fun x ↦ ⟪gradient (fun y ↦ φ (t, y)) x, ρ t x • v t x⟫_ℝ) :=
      ((InnerProductSpace.toDual ℝ _).symm.continuous.comp
        (hφt.continuous_fderiv one_ne_zero)).inner (hρt_diff.continuous.smul hvt_diff.continuous)
    have hB_int := hB_cont.integrable_of_hasCompactSupport (μ := volume) hB_supp
    rw [integral_add hA_int hB_int]
    congr 1
    have hW_diff : ContDiff ℝ 1 (fun y ↦ φ (t, y) • (ρ t y • v t y)) :=
      hφt.smul (hρt_diff.smul hvt_diff)
    have hW_supp : HasCompactSupport (fun y ↦ φ (t, y) • (ρ t y • v t y)) :=
      HasCompactSupport.of_support_subset_isCompact hK2 fun x hx ↦ by
        by_contra hnx
        simp [(hzero_out t x (hK2_out x hnx)).1] at hx
    have hW_ibp := (integral_eucDiv_eq_zero_of_hasCompactSupport hW_diff hW_supp).2
    have hW_smul : ∀ x, eucDiv (fun y ↦ φ (t, y) • (ρ t y • v t y)) x =
        φ (t, x) * eucDiv (fun y ↦ ρ t y • v t y) x +
        ⟪gradient (fun y ↦ φ (t, y)) x, ρ t x • v t x⟫_ℝ := fun x ↦
      eucDiv_smul (hφt.differentiable one_ne_zero x)
        ((hρt_diff.smul hvt_diff).differentiable one_ne_zero x)
    simp_rw [hW_smul] at hW_ibp
    have hC_cont : Continuous (fun x ↦ φ (t, x) * eucDiv (fun y ↦ ρ t y • v t y) x) :=
      (hφ.continuous.comp (continuous_const.prodMk continuous_id)).mul
        (continuous_eucDiv (hρt_diff.smul hvt_diff))
    have hC_supp : HasCompactSupport (fun x ↦ φ (t, x) * eucDiv (fun y ↦ ρ t y • v t y) x) :=
      HasCompactSupport.of_support_subset_isCompact hK2 fun x hx ↦ by
        by_contra hnx
        simp [(hzero_out t x (hK2_out x hnx)).1] at hx
    rw [integral_add (hC_cont.integrable_of_hasCompactSupport (μ := volume) hC_supp) hB_int]
      at hW_ibp
    linarith
  rw [setIntegral_congr_fun measurableSet_Ioo h1]
  rcases le_or_gt b a with hba | hab
  · simp [Ioo_eq_empty_of_le hba]
  by_cases hne : (tsupport φ).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty] at hne
    have hφ0 : ∀ p, φ p = 0 := fun p ↦ image_eq_zero_of_notMem_tsupport (by simp [hne])
    simp [hφ0]
  have hK1_ne : (Prod.fst '' tsupport φ).Nonempty := hne.image Prod.fst
  have hK1_cmp : IsCompact (Prod.fst '' tsupport φ) := hφc.isCompact.image continuous_fst
  have hK1_sub : Prod.fst '' tsupport φ ⊆ Ioo a b := by
    rintro t ⟨p, hp, rfl⟩
    exact (hφs hp).1
  let c0 := sInf (Prod.fst '' tsupport φ)
  let d0 := sSup (Prod.fst '' tsupport φ)
  have hc0_mem : c0 ∈ Prod.fst '' tsupport φ := hK1_cmp.sInf_mem hK1_ne
  have hd0_mem : d0 ∈ Prod.fst '' tsupport φ := hK1_cmp.sSup_mem hK1_ne
  have hc0_gt : a < c0 := (hK1_sub hc0_mem).1
  have hd0_lt : d0 < b := (hK1_sub hd0_mem).2
  set c := (a + c0) / 2
  set d' := (d0 + b) / 2
  have hac : a < c := by dsimp [c]; linarith
  have hcc0 : c < c0 := by dsimp [c]; linarith
  have hc0d0 : c0 ≤ d0 := le_csSup hK1_cmp.bddAbove hc0_mem
  have hd0d' : d0 < d' := by dsimp [d']; linarith
  have hd'b : d' < b := by dsimp [d']; linarith
  have hcd' : c ≤ d' := by linarith
  have hIcc_sub : Icc c d' ⊆ Ioo a b := fun t ⟨ht1, ht2⟩ ↦ ⟨by linarith, by linarith⟩
  have hK1_Ioo : Prod.fst '' tsupport φ ⊆ Ioo c d' := fun t ht ↦
    ⟨lt_of_lt_of_le hcc0 (csInf_le hK1_cmp.bddBelow ht),
      lt_of_le_of_lt (le_csSup hK1_cmp.bddAbove ht) hd0d'⟩
  have hφ_out : ∀ t x, t ∉ Ioo c d' → φ (t, x) = 0 ∧ deriv (fun s ↦ φ (s, x)) t = 0 := by
    intro t x ht
    have hnt : (t, x) ∉ tsupport φ := fun h ↦ ht (hK1_Ioo ⟨(t, x), h, rfl⟩)
    exact ⟨(hzero_out t x hnt).1, (hzero_out t x hnt).2.1⟩
  let Afun : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    deriv (fun s ↦ φ (s, p.2)) p.1 * ρ p.1 p.2
  let Bfun : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    φ p * deriv (fun s ↦ ρ s p.2) p.1
  let Cfun : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    φ p * eucDiv (fun y ↦ ρ p.1 y • v p.1 y) p.2
  have hsupp_U : ∀ F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ p, p ∉ tsupport φ → F p = 0) → ContinuousOn F U → IntegrableOn F U := by
    intro F hF0 hFcont
    have hsupp : HasCompactSupport F :=
      HasCompactSupport.of_support_subset_isCompact hφc.isCompact fun p hp ↦ by
        by_contra hnp
        exact hp (hF0 p hnp)
    refine IntegrableOn.mono_set (integrableOn_univ.2 ?_) (subset_univ U)
    refine Continuous.integrable_of_hasCompactSupport
      (continuous_iff_continuousAt.2 fun p ↦ ?_) hsupp
    by_cases hp : p ∈ U
    · exact hFcont.continuousAt (hopen.mem_nhds hp)
    · have hp_not : p ∉ tsupport φ := fun h ↦ hp (hφs h)
      have h0 : ∀ᶠ q in 𝓝 p, F q = 0 :=
        eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hp_not) fun q hq ↦ hF0 q hq
      exact (continuousAt_const : ContinuousAt (fun _ ↦ (0 : ℝ)) p).congr
        (h0.mono fun q hq ↦ hq.symm)
  have hA_cont : ContinuousOn Afun U := by
    have hdt_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        deriv (fun s ↦ φ (s, p.2)) p.1) := by
      refine ((hφ.continuous_fderiv one_ne_zero).clm_apply
        (continuous_const : Continuous
          (fun _ ↦ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))))).congr fun p ↦ ?_
      have h1' : HasDerivAt (fun s : ℝ ↦ (s, p.2)) (1, (0 : EuclideanSpace ℝ (Fin d))) p.1 :=
        HasDerivAt.prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2)
      exact ((hφd p).hasFDerivAt.comp_hasDerivAt p.1 h1').deriv.symm
    exact hdt_cont.continuousOn.mul hρ_diff.continuousOn
  have hA_int_U := hsupp_U Afun (fun p hp ↦ by simp [Afun, (hzero_out p.1 p.2 hp).2.1]) hA_cont
  have hDρ : ContinuousOn (fderiv ℝ (Function.uncurry ρ)) U :=
    (hρ_diff.continuousOn_fderivWithin hopen.uniqueDiffOn le_rfl).congr fun p hp ↦
      (fderivWithin_eq_fderiv (hopen.uniqueDiffWithinAt hp)
        ((hρ_diff.contDiffAt (hopen.mem_nhds hp)).differentiableAt one_ne_zero)).symm
  have hdt_ρ : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      deriv (fun s ↦ ρ s p.2) p.1) U :=
    (hDρ.clm_apply (continuousOn_const : ContinuousOn
      (fun _ ↦ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))) U)).congr fun p hp ↦
      deriv_uncurry_eq_fderiv hp.1 hρ_diff
  have hB_cont : ContinuousOn Bfun U := hφ.continuous.continuousOn.mul hdt_ρ
  have hB_int_U :=
    hsupp_U Bfun (fun p hp ↦ by simp [Bfun, image_eq_zero_of_notMem_tsupport hp]) hB_cont
  have hC_cont : ContinuousOn Cfun U :=
    hφ.continuous.continuousOn.mul
      (((continuousOn_pde_residual hρ_diff hv_diff).sub hdt_ρ).congr fun p _ ↦
        (add_sub_cancel_left _ _).symm)
  have hC_int_U :=
    hsupp_U Cfun (fun p hp ↦ by simp [Cfun, image_eq_zero_of_notMem_tsupport hp]) hC_cont
  have hU_eq : (volume.restrict (Ioo a b)).prod (volume : Measure (EuclideanSpace ℝ (Fin d))) =
      volume.restrict U := by
    conv_lhs =>
      rw [← Measure.restrict_univ (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))]
    rw [Measure.prod_restrict, Measure.volume_eq_prod]
  have hA_int_prod : Integrable Afun ((volume.restrict (Ioo a b)).prod volume) := by
    rw [hU_eq]; exact hA_int_U
  have hB_int_prod : Integrable Bfun ((volume.restrict (Ioo a b)).prod volume) := by
    rw [hU_eq]; exact hB_int_U
  have hC_int_prod : Integrable Cfun ((volume.restrict (Ioo a b)).prod volume) := by
    rw [hU_eq]; exact hC_int_U
  have hibp_x : ∀ x : EuclideanSpace ℝ (Fin d),
      ∫ t in Ioo a b, Afun (t, x) = - ∫ t in Ioo a b, Bfun (t, x) := by
    intro x
    have hA_eq : ∫ t in Ioo a b, Afun (t, x) = ∫ t in c..d', Afun (t, x) := by
      have hsub := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume)
        (f := fun t ↦ Afun (t, x)) measurableSet_Ioo (Ioo_subset_Ioo hac.le hd'b.le)
        fun t ht ↦ mul_eq_zero_of_left (hφ_out t x ht.2).2 _
      rw [intervalIntegral.integral_of_le hcd', integral_Ioc_eq_integral_Ioo]
      exact hsub
    have hB_eq : ∫ t in Ioo a b, Bfun (t, x) = ∫ t in c..d', Bfun (t, x) := by
      have hsub := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume)
        (f := fun t ↦ Bfun (t, x)) measurableSet_Ioo (Ioo_subset_Ioo hac.le hd'b.le)
        fun t ht ↦ mul_eq_zero_of_left (hφ_out t x ht.2).1 _
      rw [intervalIntegral.integral_of_le hcd', integral_Ioc_eq_integral_Ioo]
      exact hsub
    have hderiv_t : ∀ t ∈ uIcc c d',
        HasDerivAt (fun s ↦ φ (s, x) * ρ s x) (Afun (t, x) + Bfun (t, x)) t := by
      intro t ht
      rw [uIcc_of_le hcd'] at ht
      have h1' : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, (0 : EuclideanSpace ℝ (Fin d))) t :=
        HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t x)
      have hφt : HasDerivAt (fun s ↦ φ (s, x)) (deriv (fun s ↦ φ (s, x)) t) t := by
        have hcomp := (hφd (t, x)).hasFDerivAt.comp_hasDerivAt t h1'
        change HasDerivAt (fun s ↦ φ (s, x)) (fderiv ℝ φ (t, x) (1, 0)) t at hcomp
        exact hcomp.deriv ▸ hcomp
      have hρt : HasDerivAt (fun s ↦ ρ s x) (deriv (fun s ↦ ρ s x) t) t :=
        hasDerivAt_uncurry_time (hIcc_sub ht) hρ_diff
      exact hφt.mul hρt
    have hA_int_Icc : IntervalIntegrable (fun t ↦ Afun (t, x)) volume c d' := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hcd']
      exact hA_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun t ht ↦ ⟨hIcc_sub ht, mem_univ x⟩
    have hB_int_Icc : IntervalIntegrable (fun t ↦ Bfun (t, x)) volume c d' := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hcd']
      exact hB_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun t ht ↦ ⟨hIcc_sub ht, mem_univ x⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_t
      (hA_int_Icc.add hB_int_Icc)
    have hc_out : c ∉ Ioo c d' := fun h ↦ lt_irrefl c h.1
    have hd_out : d' ∉ Ioo c d' := fun h ↦ lt_irrefl d' h.2
    rw [(hφ_out c x hc_out).1, (hφ_out d' x hd_out).1, zero_mul, zero_mul, sub_zero,
      intervalIntegral.integral_add hA_int_Icc hB_int_Icc] at hftc
    rw [hA_eq, hB_eq]
    linarith
  have hAB_swap : ∫ t in Ioo a b, ∫ x, Afun (t, x) = - ∫ t in Ioo a b, ∫ x, Bfun (t, x) := by
    calc ∫ t in Ioo a b, ∫ x, Afun (t, x)
        = ∫ x, ∫ t in Ioo a b, Afun (t, x) :=
            integral_integral_swap (f := fun t x ↦ Afun (t, x)) hA_int_prod
      _ = ∫ x, (- ∫ t in Ioo a b, Bfun (t, x)) :=
            integral_congr_ae (Filter.Eventually.of_forall hibp_x)
      _ = - ∫ x, ∫ t in Ioo a b, Bfun (t, x) := integral_neg _
      _ = - ∫ t in Ioo a b, ∫ x, Bfun (t, x) := by
            rw [integral_integral_swap (f := fun t x ↦ Bfun (t, x)) hB_int_prod]
  have hBC_int_t : (∫ t in Ioo a b, ∫ x, Bfun (t, x)) + ∫ t in Ioo a b, ∫ x, Cfun (t, x) =
      ∫ p in Ioo a b ×ˢ univ, φ p * (deriv (fun s ↦ ρ s p.2) p.1 +
        eucDiv (fun y ↦ ρ p.1 y • v p.1 y) p.2) := by
    rw [← integral_prod Bfun hB_int_prod, ← integral_prod Cfun hC_int_prod, hU_eq,
      ← integral_add hB_int_U hC_int_U]
    refine setIntegral_congr_fun (measurableSet_Ioo.prod MeasurableSet.univ) fun p _ ↦ ?_
    simp [Bfun, Cfun, mul_add]
  change (∫ t in Ioo a b, (∫ x, Afun (t, x)) - ∫ x, Cfun (t, x)) = _
  rw [integral_sub hA_int_prod.integral_prod_left hC_int_prod.integral_prod_left, hAB_swap]
  linarith [hBC_int_t]

/-- If `densityMeasure ∘ ρ` solves `TauCeti.IsContinuityEquation` with velocity `v` on `(a, b)`
and `(ρ, v)` is jointly $C^1$ on `(a, b) × ℝ^d`, then the pointwise PDE
$\partial_t \rho_t + \mathrm{div}(\rho_t v_t) = 0$ holds everywhere on `(a, b) × ℝ^d`. -/
theorem isContinuityEquation_implies_pde {d : ℕ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {a b : ℝ}
    (hce : TauCeti.IsContinuityEquation (fun t ↦ densityMeasure (ρ t)) v a b)
    (hρ_nonneg : ∀ t ∈ Ioo a b, ∀ x, 0 ≤ ρ t x)
    (hρ_diff : ContDiffOn ℝ 1 (Function.uncurry ρ) (Ioo a b ×ˢ univ))
    (hv_diff : ContDiffOn ℝ 1 (Function.uncurry v) (Ioo a b ×ˢ univ)) :
    ∀ t ∈ Ioo a b, ∀ x,
      deriv (fun s ↦ ρ s x) t + eucDiv (fun y ↦ ρ t y • v t y) x = 0 := by
  let U : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Ioo a b ×ˢ univ
  let F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    deriv (fun s ↦ ρ s p.2) p.1 + eucDiv (fun y ↦ ρ p.1 y • v p.1 y) p.2
  have hopen : IsOpen U := isOpen_Ioo.prod isOpen_univ
  have hF_cont : ContinuousOn F U := continuousOn_pde_residual hρ_diff hv_diff
  have hae : ∀ᵐ p, p ∈ U → F p = 0 := by
    refine hopen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hF_cont.locallyIntegrableOn hopen.measurableSet) fun g hg hgc hgs ↦ ?_
    have h0 := hce.integral_integral_fderiv_eq_zero hg hgc hgs
    have heq := integral_integral_fderiv_densityMeasure_eq hρ_nonneg hρ_diff hv_diff
      (hg.of_le (by simp)) hgc hgs
    rw [h0] at heq
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
    · simpa [smul_eq_mul, F] using (neg_eq_zero.1 heq.symm)
    · intro p hp
      simp [image_eq_zero_of_notMem_tsupport (fun h ↦ hp (hgs h))]
  intro t ht x
  by_contra hne
  have hmem : (t, x) ∈ U := ⟨ht, mem_univ x⟩
  have hV_mem : U ∩ F ⁻¹' ({0}ᶜ) ∈ 𝓝 (t, x) :=
    Filter.inter_mem (hopen.mem_nhds hmem)
      ((hF_cont.continuousAt (hopen.mem_nhds hmem)).preimage_mem_nhds
        (isOpen_compl_singleton.mem_nhds hne))
  obtain ⟨V, hV_sub, hV_open, hV_mem'⟩ := mem_nhds_iff.1 hV_mem
  have hV_zero : volume V = 0 := by
    refine measure_mono_null (fun p hp ↦ ?_) (ae_iff.1 hae)
    intro himp
    exact (hV_sub hp).2 (himp (hV_sub hp).1)
  exact (hV_open.measure_pos volume ⟨(t, x), hV_mem'⟩).ne' hV_zero

/-- Conversely, if `ρ_t` is a measurable family of smooth probability densities, `v` is
measurable and jointly $C^1$ on `(a, b) × ℝ^d`, $\int_a^b \int \|v_t\| \rho_t < \infty$, and
the PDE $\partial_t \rho_t + \mathrm{div}(\rho_t v_t) = 0$ holds on `(a, b) × ℝ^d`, then
`densityMeasure ∘ ρ` solves `TauCeti.IsContinuityEquation`. -/
theorem isContinuityEquation_of_pde {d : ℕ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {a b : ℝ}
    (hρ_meas : Measurable (Function.uncurry ρ))
    (hv_meas : Measurable (Function.uncurry v))
    (hρ_prob : ∀ t ∈ Ioo a b, IsSmoothProbDensity (ρ t))
    (hρ_diff : ContDiffOn ℝ 1 (Function.uncurry ρ) (Ioo a b ×ˢ univ))
    (hv_diff : ContDiffOn ℝ 1 (Function.uncurry v) (Ioo a b ×ˢ univ))
    (hv_int : IntegrableOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ‖v p.1 p.2‖ * ρ p.1 p.2) (Ioo a b ×ˢ univ))
    (hpde : ∀ t ∈ Ioo a b, ∀ x,
      deriv (fun s ↦ ρ s x) t + eucDiv (fun y ↦ ρ t y • v t y) x = 0) :
    TauCeti.IsContinuityEquation (fun t ↦ densityMeasure (ρ t)) v a b where
  measurable := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp_rw [densityMeasure_def, withDensity_apply _ hs]
    have hfn : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        s.indicator (fun y ↦ ENNReal.ofReal (ρ p.1 y)) p.2) =
        (Set.univ ×ˢ s).indicator (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (Function.uncurry ρ p)) := by
      ext ⟨t, x⟩; by_cases hx : x ∈ s <;> simp [hx]
    have hm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        s.indicator (fun y ↦ ENNReal.ofReal (ρ p.1 y)) p.2) := by
      rw [hfn]; exact (hρ_meas.ennreal_ofReal).indicator (MeasurableSet.univ.prod hs)
    simpa [Measure.restrict_univ, lintegral_indicator hs] using hm.lintegral_prod_right'
  measurable_velocity := hv_meas
  lintegral_measure_univ_lt_top := by
    have hle : ∫⁻ t in Ioo a b, densityMeasure (ρ t) univ ≤ ∫⁻ _ in Ioo a b, (1 : ℝ≥0∞) := by
      refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
      have := (hρ_prob t ht).isProbabilityMeasure
      simp
    exact hle.trans_lt (by simp)
  lintegral_lintegral_enorm_lt_top := by
    have heq : ∀ t ∈ Ioo a b,
        ∫⁻ x, ‖v t x‖ₑ ∂(densityMeasure (ρ t)) =
          ∫⁻ x, ENNReal.ofReal (‖v t x‖ * ρ t x) := by
      intro t ht
      have hv_t : Measurable (fun x ↦ ‖v t x‖ₑ) := (hv_meas.comp measurable_prodMk_left).eNorm
      rw [densityMeasure_def, lintegral_withDensity_eq_lintegral_mul₀
        (hρ_prob t ht).measurable.ennreal_ofReal.aemeasurable hv_t.aemeasurable]
      refine lintegral_congr fun x ↦ ?_
      change ENNReal.ofReal (ρ t x) * ‖v t x‖ₑ = ENNReal.ofReal (‖v t x‖ * ρ t x)
      have hρ_pos := (hρ_prob t ht).pos x
      rw [← eNorm_norm (v t x), Real.eNorm_eq_ofReal (norm_nonneg _),
        ← ENNReal.ofReal_mul hρ_pos.le, mul_comm (ρ t x)]
    rw [setLIntegral_congr_fun measurableSet_Ioo (fun t ht ↦ heq t ht)]
    have hU : (volume.restrict (Ioo a b)).prod (volume : Measure (EuclideanSpace ℝ (Fin d))) =
        volume.restrict (Ioo a b ×ˢ univ) := by
      conv_lhs =>
        rw [← Measure.restrict_univ (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))]
      rw [Measure.prod_restrict, Measure.volume_eq_prod]
    have hmeas : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (‖v p.1 p.2‖ * ρ p.1 p.2)) :=
      (hv_meas.norm.mul hρ_meas).ennreal_ofReal
    rw [← lintegral_prod _ hmeas.aemeasurable, hU]
    have hfin := hv_int.2
    rw [hasFiniteIntegral_iff_eNorm] at hfin
    exact (lintegral_mono fun p ↦ Real.ofReal_le_eNorm _).trans_lt hfin
  integral_integral_fderiv_eq_zero φ hφ hφc hφs := by
    rw [integral_integral_fderiv_densityMeasure_eq
      (fun t ht x ↦ ((hρ_prob t ht).pos x).le)
      hρ_diff hv_diff (hφ.of_le (by simp)) hφc hφs]
    have h0 : Set.EqOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ φ p *
        (deriv (fun s ↦ ρ s p.2) p.1 + eucDiv (fun y ↦ ρ p.1 y • v p.1 y) p.2)) 0
        (Ioo a b ×ˢ univ) := fun p hp ↦ by simp [hpde p.1 hp.1 p.2]
    rw [setIntegral_congr_fun (measurableSet_Ioo.prod MeasurableSet.univ) h0]
    simp

end ContinuityBridge

end Papers.arxiv_2210_00462
