module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cenk Demir, Shumon Koga, Miroslav Krstic,
   "Neuron Growth Output-Feedback Control by PDE Backstepping", arXiv:2203.16733,
   https://arxiv.org/abs/2203.16733. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16733.ObserverBackstepping

import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import PaperLib.MeasureTheory.Integral.MovingBoundaryWedge

/-!
# Observer Target System Transformation

This module formalizes the guarded and unguarded observer estimation error and target PDE-ODE
systems (`\eqref{error-PDE}`–`\eqref{error-ODE}` and
`\eqref{error-tar-PDE1}`–`\eqref{error-tar-ODE}`)
and derives `IsObserverTargetSol` from `IsObserverErrorSol` under the direct observer backstepping
transformation `observerBkstFwd` for `arXiv:2203.16733` ("Neuron Growth Output-Feedback Control by
PDE Backstepping" by Cenk Demir, Shumon Koga, and Miroslav Krstic).

Lyapunov decay and exponential stability are
formalized in `Papers.arxiv_2203_16733.ObserverExponentialStability`.

All results are proved under standard Lean axioms.

## Main declarations

* `IsObserverErrorSolGuarded`, `isObserverErrorSol_toGuarded`, `isObserverErrorSol_sub_guarded`:
  guarded observer error system with `0 ≤ l t` guard on the `x = 0` boundary condition.
* `IsObserverTargetSolGuarded`, `isObserverTargetSol_toGuarded`, `isObserverTargetSol_guarded`,
  `isObserverTargetSol_of_isObserverErrorSol`: derivation of the observer target system from the
  observer estimation error system under `observerBkstFwd`.
* `stationary_nonlinearPlantSol_witness`, `stationary_linearizedPlantSol_witness`,
  `decaying_observerError_mode`: non-vacuity witnesses for the nonlinear plant, linearized plant,
  and exponentially decaying observer error mode.

## Source correspondence

* `BIB_CDC21.tex` (Section 3, Subsections 3.1, 3.3):
  –, –.

## Source discrepancy notes

* In `\eqref{obulin-PDE}`, the observer PDE injects
  `+p₁(x, l(t))(u_x(l(t), t) - \hat{u}_x(l(t), t))` with `p₁(x, l(t)) = D P(x, l(t))`;
  subtracting `\hat{u}_t` from `u_t` yields `-p₁ \tilde{u}_x(l)`,
  whereas `\eqref{error-PDE}` writes `+p₁ \tilde{u}_x(l)`. Formalizing `p₁ = -D P` aligns the
  observer subtraction (`isObserverErrorSol_sub`) with `\eqref{error-PDE}` and cancels the boundary
  term in `isObserverTargetSol_guarded`.
* In `\eqref{error-tar-PDE1}`, the moving-boundary reaction term is stated as
  `\dot{l}(t)(Q(x, l(t)) - P(x, l(t))) \tilde{w}(l(t), t)` rather than
  `(D Q_y(x, l(t)) + (a - \dot{l}(t)) Q(x, l(t))) \tilde{w}(l(t), t)`.
-/

public section

namespace Papers.arxiv_2203_16733

open Filter MeasureTheory Set
open scoped ContDiff Interval Matrix Topology

/-! ### 1. Observer Target System Transformation -/

section TargetTransformation

private lemma contDiffOn_one_of_hasDerivWithinAt_Ici {l l' : ℝ → ℝ}
    (hl_deriv : ∀ t ≥ 0, HasDerivWithinAt l (l' t) (Set.Ici 0) t)
    (hl'_cont : ContinuousOn l' (Set.Ici 0)) :
    ContDiffOn ℝ 1 l (Set.Ici 0) := by
  have huniq : UniqueDiffOn ℝ (Set.Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
  have hdiff : DifferentiableOn ℝ l (Set.Ici 0) :=
    fun t ht ↦ (hl_deriv t ht).differentiableWithinAt
  have hcont_fd : ContinuousOn (fderivWithin ℝ l (Set.Ici 0)) (Set.Ici 0) := by
    have hmap : ContinuousOn (fun t : ℝ ↦ l' t • ContinuousLinearMap.id ℝ ℝ) (Set.Ici 0) :=
      hl'_cont.smul continuousOn_const
    refine hmap.congr fun t ht ↦ ?_
    ext
    have hd := (hl_deriv t ht).hasFDerivWithinAt
    rw [hd.fderivWithin (huniq t ht)]
    simp [smul_eq_mul, mul_comm]
  exact contDiffOn_succ_of_fderivWithin hdiff (fun h ↦ by simp at h)
    (contDiffOn_zero.mpr hcont_fd)

private lemma diag_partialFst_add_partialSnd_observerKernelQ (p : AxonParams) (lam gamma₁ x : ℝ) :
    partialFst (observerKernelQ p lam gamma₁) (x, x) +
      partialSnd (observerKernelQ p lam gamma₁) (x, x) = lam / (2 * p.D) := by
  set Q := observerKernelQ p lam gamma₁
  have hQ1 : ContDiff ℝ 1 Q := (contDiff_observerKernelQ p lam gamma₁).of_le (by norm_num)
  have h1 : HasDerivAt (fun y : ℝ ↦ Q (y, y))
      (partialFst Q (x, x) + partialSnd Q (x, x)) x := by
    have hfd : HasFDerivAt Q (fderiv ℝ Q (x, x)) (x, x) :=
      (hQ1.differentiable one_ne_zero (x, x)).hasFDerivAt
    have hline : HasDerivAt (fun y : ℝ ↦ (y, y)) ((1 : ℝ), (1 : ℝ)) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_id x)
    have hcomp := hfd.comp_hasDerivAt (f := fun y : ℝ ↦ (y, y)) x hline
    have hdecomp : ((1 : ℝ), (1 : ℝ)) = ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    refine hcomp.congr_deriv ?_
    rw [hdecomp, map_add, hfd.partialFst_eq, hfd.partialSnd_eq]
  have h2 : HasDerivAt (fun y : ℝ ↦ Q (y, y)) (lam / (2 * p.D)) x := by
    have heq : (fun y : ℝ ↦ Q (y, y)) = fun y : ℝ ↦ (lam / (2 * p.D)) * y + gamma₁ :=
      funext (observerKernelQ_diag p lam gamma₁)
    rw [heq]
    simpa using ((hasDerivAt_id x).const_mul (lam / (2 * p.D))).add_const gamma₁
  exact h1.unique h2

private lemma exists_slice_box_subset_open {U : Set (ℝ × ℝ)} {l : ℝ → ℝ} {t₀ : ℝ}
    (hU : IsOpen U) (hlU : movingDomain l ⊆ U) (ht₀ : 0 ≤ t₀) (hl0 : 0 ≤ l t₀) :
    ∃ A B : ℝ, A < 0 ∧ l t₀ < B ∧ Icc A B ×ˢ {t₀} ⊆ U ∩ halfPlanePos := by
  have hs_cpt : IsCompact (Icc (0 : ℝ) (l t₀) ×ˢ ({t₀} : Set ℝ)) :=
    isCompact_Icc.prod isCompact_singleton
  have hs_sub : Icc (0 : ℝ) (l t₀) ×ˢ ({t₀} : Set ℝ) ⊆ U := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    simp only [mem_singleton_iff] at ht
    subst t
    exact hlU ⟨ht₀, hx⟩
  obtain ⟨r, hr, hthick⟩ := hs_cpt.exists_thickening_subset_open hU hs_sub
  refine ⟨-(r / 2), l t₀ + r / 2, by linarith, by linarith, ?_⟩
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  simp only [mem_singleton_iff] at ht
  subst t
  refine ⟨hthick (Metric.mem_thickening_iff.mpr ?_), trivial, ht₀⟩
  let x₀ : ℝ := max 0 (min x (l t₀))
  have hx₀_mem : x₀ ∈ Icc 0 (l t₀) :=
    ⟨le_max_left _ _, max_le hl0 (min_le_right _ _)⟩
  refine ⟨(x₀, t₀), ⟨hx₀_mem, mem_singleton t₀⟩, ?_⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
    max_eq_left (abs_nonneg _)]
  dsimp only
  rw [abs_lt]
  rcases le_total x 0 with hx0 | hx0
  · have hx₀_eq : x₀ = 0 := max_eq_left (min_le_of_left_le hx0)
    rw [hx₀_eq, sub_zero]
    exact ⟨by linarith [hx.1], by linarith⟩
  · rcases le_total x (l t₀) with hxl | hxl
    · have hx₀_eq : x₀ = x := by
        dsimp [x₀]
        rw [min_eq_left hxl, max_eq_right hx0]
      rw [hx₀_eq, sub_self]
      exact ⟨by linarith, by linarith⟩
    · have hmin_eq : min x (l t₀) = l t₀ := min_eq_right hxl
      have hx₀_eq : x₀ = l t₀ := by dsimp [x₀]; rw [hmin_eq, max_eq_right hl0]
      rw [hx₀_eq]
      exact ⟨by linarith, by linarith [hx.2]⟩

private lemma spaceDeriv_observerBkstFwd_eq (p : AxonParams) (lam gamma₁ : ℝ)
    {l : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hlU : movingDomain l ⊆ U)
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (U ∩ halfPlanePos))
    {x₀ t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hl0 : 0 ≤ l t₀) (hx₀ : x₀ ∈ Icc 0 (l t₀)) :
    let Q := observerKernelQ p lam gamma₁
    spaceDeriv (observerBkstFwd p lam gamma₁ l u) x₀ t₀ =
      spaceDeriv u x₀ t₀ + Q (x₀, x₀) * u x₀ t₀ -
        ∫ σ in x₀..(l t₀), partialFst Q (x₀, σ) * u σ t₀ := by
  intro Q
  have hQ2 := contDiff_observerKernelQ p lam gamma₁
  have hQ1 : ContDiff ℝ 1 Q := hQ2.of_le (by norm_num)
  have hQx1 : ContDiff ℝ 1 (partialFst Q) :=
    contDiffOn_univ.mp (hQ2.contDiffOn.partialFst (n := 1) isOpen_univ)
  obtain ⟨A, B, hA, hB, hslice⟩ := exists_slice_box_subset_open hU hlU ht₀ hl0
  have hx₀_ioo : x₀ ∈ Ioo A B := ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩
  have hl_icc : l t₀ ∈ Icc A B := ⟨by linarith, by linarith⟩
  have hu_slice : ContinuousOn (fun σ ↦ u σ t₀) (Icc A B) :=
    hu.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      fun σ hσ ↦ hslice ⟨hσ, mem_singleton t₀⟩
  have hQ_deriv : ∀ x ∈ Icc A B, ∀ σ ∈ Icc A B,
      HasDerivWithinAt (fun y ↦ Q (y, σ)) (partialFst Q (x, σ)) (Icc A B) x := fun x _ σ _ ↦ by
    have hd := (hQ1.differentiable one_ne_zero (x, σ)).hasFDerivAt.hasDerivAt_fst
    rw [← (hQ1.differentiable one_ne_zero (x, σ)).hasFDerivAt.partialFst_eq] at hd
    exact hd.hasDerivWithinAt
  have hv_deriv := intervalIntegral.hasDerivAt_integral_kernel_mul_lower
    (K := fun x σ ↦ Q (x, σ)) (Kx := fun x σ ↦ partialFst Q (x, σ))
    hQ1.continuous.continuousOn hQx1.continuous.continuousOn hQ_deriv hu_slice hl_icc hx₀_ioo
  have hu_deriv := hasDerivAt_spaceDeriv hU hu
    (hslice ⟨Ioo_subset_Icc_self hx₀_ioo, mem_singleton t₀⟩)
  have hw_deriv : HasDerivAt (fun x ↦ observerBkstFwd p lam gamma₁ l u x t₀)
      (spaceDeriv u x₀ t₀ - (-Q (x₀, x₀) * u x₀ t₀ +
        ∫ σ in x₀..(l t₀), partialFst Q (x₀, σ) * u σ t₀)) x₀ :=
    hu_deriv.fun_sub hv_deriv
  change deriv (fun x ↦ observerBkstFwd p lam gamma₁ l u x t₀) x₀ = _
  rw [hw_deriv.deriv]
  ring

private lemma spaceDeriv2_observerBkstFwd_eq (p : AxonParams) (lam gamma₁ : ℝ)
    {l : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hlU : movingDomain l ⊆ U)
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (U ∩ halfPlanePos))
    (hux : ContDiffOn ℝ 1 (partialFst (Function.uncurry u)) (U ∩ halfPlanePos))
    {x₀ t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hl0 : 0 ≤ l t₀) (hx₀ : x₀ ∈ Icc 0 (l t₀)) :
    let Q := observerKernelQ p lam gamma₁
    spaceDeriv2 (observerBkstFwd p lam gamma₁ l u) x₀ t₀ =
      spaceDeriv2 u x₀ t₀ +
        (2 * partialFst Q (x₀, x₀) + partialSnd Q (x₀, x₀)) * u x₀ t₀ +
        Q (x₀, x₀) * spaceDeriv u x₀ t₀ -
        ∫ σ in x₀..(l t₀), partialFst (partialFst Q) (x₀, σ) * u σ t₀ := by
  intro Q
  have hQ2 := contDiff_observerKernelQ p lam gamma₁
  have hQ1 : ContDiff ℝ 1 Q := hQ2.of_le (by norm_num)
  have hQx1 : ContDiff ℝ 1 (partialFst Q) :=
    contDiffOn_univ.mp (hQ2.contDiffOn.partialFst (n := 1) isOpen_univ)
  have hQxx_cont : Continuous (partialFst (partialFst Q)) := by
    have heq : partialFst (partialFst Q) = fun q ↦ fderiv ℝ (partialFst Q) q (1, 0) :=
      funext fun q ↦ hQx1.contDiffOn.partialFst_eq_fderiv isOpen_univ le_rfl (mem_univ q)
    rw [heq]
    exact (hQx1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨A, B, hA, hB, hslice⟩ := exists_slice_box_subset_open hU hlU ht₀ hl0
  have hx₀_ioo : x₀ ∈ Ioo A B := ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩
  have hl_icc : l t₀ ∈ Icc A B := ⟨by linarith, by linarith⟩
  have hu_slice : ContinuousOn (fun σ ↦ u σ t₀) (Icc A B) :=
    hu.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      fun σ hσ ↦ hslice ⟨hσ, mem_singleton t₀⟩
  have hQx_deriv : ∀ x ∈ Icc A B, ∀ σ ∈ Icc A B,
      HasDerivWithinAt (fun y ↦ partialFst Q (y, σ))
        (partialFst (partialFst Q) (x, σ)) (Icc A B) x := fun x _ σ _ ↦ by
    have hd := (hQx1.differentiable one_ne_zero (x, σ)).hasFDerivAt.hasDerivAt_fst
    rw [← (hQx1.differentiable one_ne_zero (x, σ)).hasFDerivAt.partialFst_eq] at hd
    exact hd.hasDerivWithinAt
  have hv_deriv : HasDerivAt (fun x ↦ spaceDeriv (observerBkstFwd p lam gamma₁ l u) x t₀)
      (spaceDeriv2 u x₀ t₀ +
        (2 * partialFst Q (x₀, x₀) + partialSnd Q (x₀, x₀)) * u x₀ t₀ +
        Q (x₀, x₀) * spaceDeriv u x₀ t₀ -
        ∫ σ in x₀..(l t₀), partialFst (partialFst Q) (x₀, σ) * u σ t₀) x₀ := by
    have hev : (fun x ↦ spaceDeriv (observerBkstFwd p lam gamma₁ l u) x t₀) =ᶠ[𝓝 x₀]
        fun x ↦ spaceDeriv u x t₀ + Q (x, x) * u x t₀ -
          ∫ σ in x..(l t₀), partialFst Q (x, σ) * u σ t₀ := by
      filter_upwards [Ioo_mem_nhds hx₀_ioo.1 hx₀_ioo.2] with x hx
      have hQ_deriv : ∀ y ∈ Icc A B, ∀ σ ∈ Icc A B,
          HasDerivWithinAt (fun z ↦ Q (z, σ)) (partialFst Q (y, σ)) (Icc A B) y :=
        fun y _ σ _ ↦ by
          have hd := (hQ1.differentiable one_ne_zero (y, σ)).hasFDerivAt.hasDerivAt_fst
          rw [← (hQ1.differentiable one_ne_zero (y, σ)).hasFDerivAt.partialFst_eq] at hd
          exact hd.hasDerivWithinAt
      have hv_x := intervalIntegral.hasDerivAt_integral_kernel_mul_lower
        (K := fun y σ ↦ Q (y, σ)) (Kx := fun y σ ↦ partialFst Q (y, σ))
        hQ1.continuous.continuousOn hQx1.continuous.continuousOn hQ_deriv hu_slice hl_icc hx
      have hu_x := hasDerivAt_spaceDeriv hU hu
        (hslice ⟨Ioo_subset_Icc_self hx, mem_singleton t₀⟩)
      have hsub_x := hu_x.fun_sub hv_x
      change deriv (fun y ↦ u y t₀ - ∫ σ in y..(l t₀), Q (y, σ) * u σ t₀) x = _
      rw [hsub_x.deriv]
      ring
    have h1 := hasDerivAt_spaceDeriv2 hU hux
      (hslice ⟨Ioo_subset_Icc_self hx₀_ioo, mem_singleton t₀⟩)
    have hdiag : HasDerivAt (fun x ↦ Q (x, x))
        (partialFst Q (x₀, x₀) + partialSnd Q (x₀, x₀)) x₀ := by
      have hfd : HasFDerivAt Q (fderiv ℝ Q (x₀, x₀)) (x₀, x₀) :=
        (hQ1.differentiable one_ne_zero (x₀, x₀)).hasFDerivAt
      have hline : HasDerivAt (fun y : ℝ ↦ (y, y)) ((1 : ℝ), (1 : ℝ)) x₀ :=
        (hasDerivAt_id x₀).prodMk (hasDerivAt_id x₀)
      have hcomp := hfd.comp_hasDerivAt (f := fun y : ℝ ↦ (y, y)) x₀ hline
      have hdecomp : ((1 : ℝ), (1 : ℝ)) = ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      refine hcomp.congr_deriv ?_
      rw [hdecomp, map_add, hfd.partialFst_eq, hfd.partialSnd_eq]
    have h2 := hdiag.mul (hasDerivAt_spaceDeriv hU hu
      (hslice ⟨Ioo_subset_Icc_self hx₀_ioo, mem_singleton t₀⟩))
    have h3 := intervalIntegral.hasDerivAt_integral_kernel_mul_lower
      (K := fun y σ ↦ partialFst Q (y, σ))
      (Kx := fun y σ ↦ partialFst (partialFst Q) (y, σ))
      hQx1.continuous.continuousOn hQxx_cont.continuousOn hQx_deriv hu_slice hl_icc hx₀_ioo
    refine (((h1.add h2).fun_sub h3).congr_of_eventuallyEq hev).congr_deriv ?_
    ring
  change deriv (fun x ↦ spaceDeriv (observerBkstFwd p lam gamma₁ l u) x t₀) x₀ = _
  rw [hv_deriv.deriv]

private lemma timeDeriv_observerBkstFwd_eq (p : AxonParams) (lam gamma₁ : ℝ)
    {l l' : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hlU : movingDomain l ⊆ U)
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (U ∩ halfPlanePos))
    (hl_deriv : ∀ t ≥ 0, HasDerivWithinAt l (l' t) (Set.Ici 0) t)
    (hl'_cont : ContinuousOn l' (Set.Ici 0))
    {x₀ t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hl0 : 0 ≤ l t₀) (hx₀ : x₀ ∈ Icc 0 (l t₀)) :
    let Q := observerKernelQ p lam gamma₁
    timeDeriv (observerBkstFwd p lam gamma₁ l u) x₀ t₀ =
      timeDeriv u x₀ t₀ - Q (x₀, l t₀) * u (l t₀) t₀ * l' t₀ -
        ∫ σ in x₀..(l t₀), Q (x₀, σ) * timeDeriv u σ t₀ := by
  intro Q
  have hl_cd : ContDiffOn ℝ 1 l (Set.Ici 0) :=
    contDiffOn_one_of_hasDerivWithinAt_Ici hl_deriv hl'_cont
  obtain ⟨A, B, t₁, t₂, hA, hB, _, ht₀_mem, ht_sub, ht_nhd, hrect, hl_maps⟩ :=
    exists_moving_rect_Ici hU hlU hl_cd.continuousOn ht₀ hl0
  have hx₀_icc : x₀ ∈ Icc A B := ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩
  have hQ_cont : ContinuousOn (fun σ ↦ Q (x₀, σ)) (Icc A B) :=
    ((contDiff_observerKernelQ p lam gamma₁).continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn
  have hut_cont : ContinuousOn (Function.uncurry (timeDeriv u)) (Icc A B ×ˢ Icc t₁ t₂) :=
    (continuousOn_timeDeriv hU hu).mono hrect
  have hu_dt : ∀ σ ∈ Icc A B, ∀ t ∈ Icc t₁ t₂,
      HasDerivWithinAt (fun τ ↦ u σ τ) (timeDeriv u σ t) (Icc t₁ t₂) t := fun σ hσ t ht ↦
    (hasDerivWithinAt_timeDeriv hU hu (hrect ⟨hσ, ht⟩)).mono ht_sub
  have hv_dt_icc := intervalIntegral.hasDerivWithinAt_integral_kernel_mul
    (K := fun x σ ↦ Q (x, σ))
    hQ_cont (hu.continuousOn.mono hrect) hut_cont hu_dt hx₀_icc ht₀_mem
    (eventually_mem_nhdsWithin.mono fun _ ht ↦ hl_maps ht)
    ((hl_deriv t₀ ht₀).mono ht_sub)
  have hv_dt : HasDerivWithinAt (fun t ↦ ∫ σ in x₀..(l t), Q (x₀, σ) * u σ t)
      (Q (x₀, l t₀) * u (l t₀) t₀ * l' t₀ + ∫ σ in x₀..(l t₀), Q (x₀, σ) * timeDeriv u σ t₀)
      (Set.Ici 0) t₀ :=
    hv_dt_icc.mono_of_mem_nhdsWithin ht_nhd
  have hu_dt0 := hasDerivWithinAt_timeDeriv hU hu (hrect ⟨hx₀_icc, ht₀_mem⟩)
  have hw_dt : HasDerivWithinAt (fun s ↦ observerBkstFwd p lam gamma₁ l u x₀ s)
      (timeDeriv u x₀ t₀ -
        (Q (x₀, l t₀) * u (l t₀) t₀ * l' t₀ + ∫ σ in x₀..(l t₀), Q (x₀, σ) * timeDeriv u σ t₀))
      (Set.Ici 0) t₀ :=
    hu_dt0.fun_sub hv_dt
  change derivWithin (fun s ↦ observerBkstFwd p lam gamma₁ l u x₀ s) (Set.Ici 0) t₀ = _
  rw [hw_dt.derivWithin (uniqueDiffOn_Ici 0 t₀ ht₀)]
  ring

/-- Guarded observer estimation error system where the `x = 0` boundary condition is only
enforced at times `t ≥ 0` with `0 ≤ l t`. -/
def IsObserverErrorSolGuarded (p : AxonParams) (u_tilde : ℝ → ℝ → ℝ) (X_tilde : ℝ → Fin 2 → ℝ)
    (l : ℝ → ℝ) (p₁ : ℝ → ℝ → ℝ) (l₁ l₂ : ℝ) : Prop :=
  IsMovingDomainReg u_tilde l ∧
    (∀ p₀ ∈ movingDomain l, timeDeriv u_tilde p₀.1 p₀.2 =
      p.D * spaceDeriv2 u_tilde p₀.1 p₀.2 - p.a * spaceDeriv u_tilde p₀.1 p₀.2 -
        p.g * u_tilde p₀.1 p₀.2 - p₁ p₀.1 (l p₀.2) * spaceDeriv u_tilde (l p₀.2) p₀.2) ∧
    (∀ t ≥ 0, 0 ≤ l t → spaceDeriv u_tilde 0 t = 0) ∧
    (∀ t ≥ 0, u_tilde (l t) t = dotProduct (plantH p) (X_tilde t)) ∧
    (∀ t ≥ 0, HasDerivWithinAt X_tilde (observerErrorMat p l₁ l₂ *ᵥ X_tilde t) (Set.Ici 0) t)

theorem isObserverErrorSolGuarded_iff (p : AxonParams) (u_tilde : ℝ → ℝ → ℝ)
    (X_tilde : ℝ → Fin 2 → ℝ) (l : ℝ → ℝ) (p₁ : ℝ → ℝ → ℝ) (l₁ l₂ : ℝ) :
    IsObserverErrorSolGuarded p u_tilde X_tilde l p₁ l₁ l₂ ↔
      IsMovingDomainReg u_tilde l ∧
        (∀ p₀ ∈ movingDomain l, timeDeriv u_tilde p₀.1 p₀.2 =
          p.D * spaceDeriv2 u_tilde p₀.1 p₀.2 - p.a * spaceDeriv u_tilde p₀.1 p₀.2 -
            p.g * u_tilde p₀.1 p₀.2 - p₁ p₀.1 (l p₀.2) * spaceDeriv u_tilde (l p₀.2) p₀.2) ∧
        (∀ t ≥ 0, 0 ≤ l t → spaceDeriv u_tilde 0 t = 0) ∧
        (∀ t ≥ 0, u_tilde (l t) t = dotProduct (plantH p) (X_tilde t)) ∧
        (∀ t ≥ 0,
          HasDerivWithinAt X_tilde (observerErrorMat p l₁ l₂ *ᵥ X_tilde t) (Set.Ici 0) t) :=
  Iff.rfl

theorem isObserverErrorSol_toGuarded {p : AxonParams} {u_tilde : ℝ → ℝ → ℝ}
    {X_tilde : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ} {p₁ : ℝ → ℝ → ℝ} {l₁ l₂ : ℝ}
    (hu : IsObserverErrorSol p u_tilde X_tilde l p₁ l₁ l₂) :
    IsObserverErrorSolGuarded p u_tilde X_tilde l p₁ l₁ l₂ :=
  ⟨hu.1, hu.2.1, fun t ht _ ↦ hu.2.2.1 t ht, hu.2.2.2.1, hu.2.2.2.2⟩

/-- Subtracting an observer solution from a linearized plant solution yields
`IsObserverErrorSolGuarded` without assuming `0 ≤ l t` globally. -/
theorem isObserverErrorSol_sub_guarded {p : AxonParams} {u u_hat : ℝ → ℝ → ℝ}
    {X X_hat : ℝ → Fin 2 → ℝ} {l U : ℝ → ℝ} {p₁ : ℝ → ℝ → ℝ} {l₁ l₂ : ℝ}
    (hu : IsLinearizedPlantSol p u X l U)
    (hu_hat : IsObserverSol p u_hat X_hat l U p₁ l₁ l₂
      (fun t ↦ spaceDeriv u (l t) t) (fun t ↦ dotProduct measC (X t))) :
    IsObserverErrorSolGuarded p (fun x t ↦ u x t - u_hat x t) (fun t ↦ X t - X_hat t)
      l p₁ l₁ l₂ := by
  rcases hu with ⟨⟨U₁, hU₁, hl₁, hu1, hux1⟩, hpde, hbc0, hbcL, hode⟩
  rcases hu_hat with ⟨⟨U₂, hU₂, hl₂, hu2, hux2⟩, hpde_h, hbc0_h, hbcL_h, hode_h⟩
  have hreg : IsMovingDomainReg (fun x t ↦ u x t - u_hat x t) l :=
    isMovingDomainReg_sub ⟨U₁, hU₁, hl₁, hu1, hux1⟩ ⟨U₂, hU₂, hl₂, hu2, hux2⟩
  have hsd : ∀ x t, (x, t) ∈ movingDomain l →
      spaceDeriv (fun y s ↦ u y s - u_hat y s) x t = spaceDeriv u x t - spaceDeriv u_hat x t := by
    intro x t hp
    have h1 := hasDerivAt_spaceDeriv hU₁ hu1 ⟨hl₁ hp, movingDomain_subset_halfPlanePos l hp⟩
    have h2 := hasDerivAt_spaceDeriv hU₂ hu2 ⟨hl₂ hp, movingDomain_subset_halfPlanePos l hp⟩
    exact (h1.sub h2).deriv
  have hsd2 : ∀ x t, (x, t) ∈ movingDomain l →
      spaceDeriv2 (fun y s ↦ u y s - u_hat y s) x t =
        spaceDeriv2 u x t - spaceDeriv2 u_hat x t := by
    intro x t hp
    have hp1 : (x, t) ∈ U₁ ∩ halfPlanePos := ⟨hl₁ hp, movingDomain_subset_halfPlanePos l hp⟩
    have hp2 : (x, t) ∈ U₂ ∩ halfPlanePos := ⟨hl₂ hp, movingDomain_subset_halfPlanePos l hp⟩
    have h1 := hasDerivAt_spaceDeriv2 hU₁ hux1 hp1
    have h2 := hasDerivAt_spaceDeriv2 hU₂ hux2 hp2
    have hnhd1 : {y : ℝ | (y, t) ∈ U₁} ∈ 𝓝 x :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hU₁.mem_nhds hp1.1)
    have hnhd2 : {y : ℝ | (y, t) ∈ U₂} ∈ 𝓝 x :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hU₂.mem_nhds hp2.1)
    have hev : (fun y ↦ spaceDeriv (fun z s ↦ u z s - u_hat z s) y t) =ᶠ[𝓝 x]
        fun y ↦ spaceDeriv u y t - spaceDeriv u_hat y t := by
      filter_upwards [hnhd1, hnhd2] with y hy1 hy2
      have hd1 := hasDerivAt_spaceDeriv hU₁ hu1 ⟨hy1, trivial, hp.1⟩
      have hd2 := hasDerivAt_spaceDeriv hU₂ hu2 ⟨hy2, trivial, hp.1⟩
      exact (hd1.sub hd2).deriv
    exact ((h1.sub h2).congr_of_eventuallyEq hev).deriv
  have htd : ∀ x t, (x, t) ∈ movingDomain l →
      timeDeriv (fun y s ↦ u y s - u_hat y s) x t = timeDeriv u x t - timeDeriv u_hat x t := by
    intro x t hp
    have h1 := hasDerivWithinAt_timeDeriv hU₁ hu1 ⟨hl₁ hp, movingDomain_subset_halfPlanePos l hp⟩
    have h2 := hasDerivWithinAt_timeDeriv hU₂ hu2 ⟨hl₂ hp, movingDomain_subset_halfPlanePos l hp⟩
    exact (h1.sub h2).derivWithin (uniqueDiffOn_Ici 0 t hp.1)
  refine ⟨hreg, ?_, ?_, ?_, ?_⟩
  · intro p₀ hp₀
    have hpL : (l p₀.2, p₀.2) ∈ movingDomain l := ⟨hp₀.1, hp₀.2.1.trans hp₀.2.2, le_rfl⟩
    rw [htd p₀.1 p₀.2 hp₀, hsd p₀.1 p₀.2 hp₀, hsd2 p₀.1 p₀.2 hp₀, hsd (l p₀.2) p₀.2 hpL,
      hpde p₀ hp₀, hpde_h p₀ hp₀]
    ring
  · intro t ht hl0
    have hp0 : (0, t) ∈ movingDomain l := ⟨ht, le_rfl, hl0⟩
    rw [hsd 0 t hp0, hbc0 t ht, hbc0_h t ht, sub_self]
  · intro t ht
    dsimp only
    rw [hbcL t ht, hbcL_h t ht]
    simp [dotProduct, mul_sub]
  · intro t ht
    have heq : plantA p *ᵥ X t + spaceDeriv u (l t) t • plantB p -
        (plantA p *ᵥ X_hat t + spaceDeriv u (l t) t • plantB p +
          (dotProduct measC (X t) - dotProduct measC (X_hat t)) • observerGainVec l₁ l₂) =
        observerErrorMat p l₁ l₂ *ᵥ (X t - X_hat t) := by
      ext i
      fin_cases i <;>
        simp [observerErrorMat_def, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct] <;>
        ring
    exact ((hode t ht).sub (hode_h t ht)).congr_deriv heq

/-- Guarded observer target system where the `x = 0` Robin boundary condition is guarded by
`0 ≤ l t`. -/
def IsObserverTargetSolGuarded (p : AxonParams) (w_tilde : ℝ → ℝ → ℝ) (X_tilde : ℝ → Fin 2 → ℝ)
    (l l' : ℝ → ℝ) (Q : ℝ → ℝ → ℝ) (l₁ l₂ lam gamma₁ : ℝ) : Prop :=
  IsMovingDomainReg w_tilde l ∧
    (∀ p₀ ∈ movingDomain l, timeDeriv w_tilde p₀.1 p₀.2 =
      p.D * spaceDeriv2 w_tilde p₀.1 p₀.2 - p.a * spaceDeriv w_tilde p₀.1 p₀.2 -
        (p.g + lam) * w_tilde p₀.1 p₀.2 +
        (p.D * partialSnd (Function.uncurry Q) (p₀.1, l p₀.2) +
          (p.a - l' p₀.2) * Q p₀.1 (l p₀.2)) * w_tilde (l p₀.2) p₀.2) ∧
    (∀ t ≥ 0, 0 ≤ l t → spaceDeriv w_tilde 0 t = gamma₁ * w_tilde 0 t) ∧
    (∀ t ≥ 0, w_tilde (l t) t = dotProduct (plantH p) (X_tilde t)) ∧
    (∀ t ≥ 0, HasDerivWithinAt X_tilde (observerErrorMat p l₁ l₂ *ᵥ X_tilde t) (Set.Ici 0) t)

theorem isObserverTargetSolGuarded_iff (p : AxonParams) (w_tilde : ℝ → ℝ → ℝ)
    (X_tilde : ℝ → Fin 2 → ℝ) (l l' : ℝ → ℝ) (Q : ℝ → ℝ → ℝ) (l₁ l₂ lam gamma₁ : ℝ) :
    IsObserverTargetSolGuarded p w_tilde X_tilde l l' Q l₁ l₂ lam gamma₁ ↔
      IsMovingDomainReg w_tilde l ∧
        (∀ p₀ ∈ movingDomain l, timeDeriv w_tilde p₀.1 p₀.2 =
          p.D * spaceDeriv2 w_tilde p₀.1 p₀.2 - p.a * spaceDeriv w_tilde p₀.1 p₀.2 -
            (p.g + lam) * w_tilde p₀.1 p₀.2 +
            (p.D * partialSnd (Function.uncurry Q) (p₀.1, l p₀.2) +
              (p.a - l' p₀.2) * Q p₀.1 (l p₀.2)) * w_tilde (l p₀.2) p₀.2) ∧
        (∀ t ≥ 0, 0 ≤ l t → spaceDeriv w_tilde 0 t = gamma₁ * w_tilde 0 t) ∧
        (∀ t ≥ 0, w_tilde (l t) t = dotProduct (plantH p) (X_tilde t)) ∧
        (∀ t ≥ 0,
          HasDerivWithinAt X_tilde (observerErrorMat p l₁ l₂ *ᵥ X_tilde t) (Set.Ici 0) t) :=
  Iff.rfl

theorem isObserverTargetSol_toGuarded {p : AxonParams} {w_tilde : ℝ → ℝ → ℝ}
    {X_tilde : ℝ → Fin 2 → ℝ} {l l' : ℝ → ℝ} {Q : ℝ → ℝ → ℝ} {l₁ l₂ lam gamma₁ : ℝ}
    (hw : IsObserverTargetSol p w_tilde X_tilde l l' Q l₁ l₂ lam gamma₁) :
    IsObserverTargetSolGuarded p w_tilde X_tilde l l' Q l₁ l₂ lam gamma₁ :=
  ⟨hw.1, hw.2.1, fun t ht _ ↦ hw.2.2.1 t ht, hw.2.2.2.1, hw.2.2.2.2⟩

/-- Guarded derivation of `IsObserverTargetSolGuarded` from `IsObserverErrorSolGuarded` under
`observerBkstFwd`, without assuming `0 ≤ l t` globally. -/
theorem isObserverTargetSol_guarded (p : AxonParams)
    {u_tilde : ℝ → ℝ → ℝ} {X_tilde : ℝ → Fin 2 → ℝ} {l l' : ℝ → ℝ}
    {lam gamma₁ l₁ l₂ : ℝ}
    (hu_err : IsObserverErrorSolGuarded p u_tilde X_tilde l
      (fun x y ↦ -(p.D * observerKernelP p lam gamma₁ (x, y))) l₁ l₂)
    (hl_deriv : ∀ t ≥ 0, HasDerivWithinAt l (l' t) (Set.Ici 0) t)
    (hl'_cont : ContinuousOn l' (Set.Ici 0)) :
    IsObserverTargetSolGuarded p (observerBkstFwd p lam gamma₁ l u_tilde) X_tilde l l'
      (fun x y ↦ observerKernelQ p lam gamma₁ (x, y)) l₁ l₂ lam gamma₁ := by
  rcases hu_err with ⟨⟨U, hU, hlU, hu1, hux1⟩, hpde, hbc0, hbcL, hode⟩
  let P := observerKernelP p lam gamma₁
  let Q := observerKernelQ p lam gamma₁
  let w := observerBkstFwd p lam gamma₁ l u_tilde
  have hl_cd : ContDiffOn ℝ 1 l (Set.Ici 0) :=
    contDiffOn_one_of_hasDerivWithinAt_Ici hl_deriv hl'_cont
  have hQ2 := contDiff_observerKernelQ p lam gamma₁
  have hQ1 : ContDiff ℝ 1 Q := hQ2.of_le (by norm_num)
  have hQy1 : ContDiff ℝ 1 (partialSnd Q) :=
    contDiffOn_univ.mp (hQ2.contDiffOn.partialSnd (n := 1) isOpen_univ)
  have hQyy_cont : Continuous (partialSnd (partialSnd Q)) := by
    have heq : partialSnd (partialSnd Q) = fun q ↦ fderiv ℝ (partialSnd Q) q (0, 1) :=
      funext fun q ↦ hQy1.contDiffOn.partialSnd_eq_fderiv isOpen_univ le_rfl (mem_univ q)
    rw [heq]
    exact (hQy1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hw_reg : IsMovingDomainReg w l :=
    isMovingDomainReg_volterra_sub ⟨U, hU, hlU, hu1, hux1⟩ hl_cd isOpen_univ
      (fun _ _ ↦ subset_univ _) hQ2.contDiffOn
  refine ⟨hw_reg, ?_, ?_, ?_, hode⟩
  · rintro ⟨x₀, t₀⟩ ⟨ht₀, hx₀0, hx₀l⟩
    have hl0 : 0 ≤ l t₀ := hx₀0.trans hx₀l
    have hx₀_icc : x₀ ∈ Icc 0 (l t₀) := ⟨hx₀0, hx₀l⟩
    have hwx := spaceDeriv_observerBkstFwd_eq p lam gamma₁ hU hlU hu1 ht₀ hl0 hx₀_icc
    have hwxx := spaceDeriv2_observerBkstFwd_eq p lam gamma₁ hU hlU hu1 hux1 ht₀ hl0 hx₀_icc
    have hwt := timeDeriv_observerBkstFwd_eq p lam gamma₁ hU hlU hu1 hl_deriv hl'_cont
      ht₀ hl0 hx₀_icc
    have hp_sub : ∀ σ ∈ uIcc x₀ (l t₀), (σ, t₀) ∈ movingDomain l := by
      intro σ hσ
      rw [uIcc_of_le hx₀l] at hσ
      exact ⟨ht₀, hx₀0.trans hσ.1, hσ.2⟩
    have hp_uhp : ∀ σ ∈ uIcc x₀ (l t₀), (σ, t₀) ∈ U ∩ halfPlanePos :=
      fun σ hσ ↦ ⟨hlU (hp_sub σ hσ), trivial, ht₀⟩
    have hu_slice_cont : ContinuousOn (fun σ ↦ u_tilde σ t₀) (uIcc x₀ (l t₀)) :=
      hu1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        fun σ hσ ↦ hp_uhp σ hσ
    have hux_slice_cont : ContinuousOn (fun σ ↦ spaceDeriv u_tilde σ t₀) (uIcc x₀ (l t₀)) :=
      (continuousOn_spaceDeriv hU hu1).comp (continuousOn_id.prodMk continuousOn_const)
        fun σ hσ ↦ hp_uhp σ hσ
    have huxx_slice_cont : ContinuousOn (fun σ ↦ spaceDeriv2 u_tilde σ t₀) (uIcc x₀ (l t₀)) :=
      (continuousOn_spaceDeriv2 hU hux1).comp (continuousOn_id.prodMk continuousOn_const)
        fun σ hσ ↦ hp_uhp σ hσ
    have hQ_slice_cont : ContinuousOn (fun σ ↦ Q (x₀, σ)) (uIcc x₀ (l t₀)) :=
      (hQ1.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    have hQy_slice_cont : ContinuousOn (fun σ ↦ partialSnd Q (x₀, σ)) (uIcc x₀ (l t₀)) :=
      (hQy1.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    have hQyy_slice_cont : ContinuousOn (fun σ ↦ partialSnd (partialSnd Q) (x₀, σ))
        (uIcc x₀ (l t₀)) :=
      (hQyy_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
    have hP_slice_cont : ContinuousOn (fun σ ↦ P (σ, l t₀)) (uIcc x₀ (l t₀)) :=
      ((contDiff_observerKernelP p lam gamma₁).continuous.comp
        (continuous_id.prodMk continuous_const)).continuousOn
    have hQ_snd_deriv : ∀ σ ∈ Ioo (min x₀ (l t₀)) (max x₀ (l t₀)),
        HasDerivAt (fun y ↦ Q (x₀, y)) (partialSnd Q (x₀, σ)) σ := fun σ _ ↦ by
      have hd := (hQ1.differentiable one_ne_zero (x₀, σ)).hasFDerivAt.hasDerivAt_snd
      rwa [← (hQ1.differentiable one_ne_zero (x₀, σ)).hasFDerivAt.partialSnd_eq] at hd
    have hQy_snd_deriv : ∀ σ ∈ Ioo (min x₀ (l t₀)) (max x₀ (l t₀)),
        HasDerivAt (fun y ↦ partialSnd Q (x₀, y)) (partialSnd (partialSnd Q) (x₀, σ)) σ :=
      fun σ _ ↦ by
        have hd := (hQy1.differentiable one_ne_zero (x₀, σ)).hasFDerivAt.hasDerivAt_snd
        rwa [← (hQy1.differentiable one_ne_zero (x₀, σ)).hasFDerivAt.partialSnd_eq] at hd
    have hu_fst_deriv : ∀ σ ∈ Ioo (min x₀ (l t₀)) (max x₀ (l t₀)),
        HasDerivAt (fun y ↦ u_tilde y t₀) (spaceDeriv u_tilde σ t₀) σ := fun σ hσ ↦
      hasDerivAt_spaceDeriv hU hu1 (hp_uhp σ (Ioo_subset_Icc_self hσ))
    have hux_fst_deriv : ∀ σ ∈ Ioo (min x₀ (l t₀)) (max x₀ (l t₀)),
        HasDerivAt (fun y ↦ spaceDeriv u_tilde y t₀) (spaceDeriv2 u_tilde σ t₀) σ := fun σ hσ ↦
      hasDerivAt_spaceDeriv2 hU hux1 (hp_uhp σ (Ioo_subset_Icc_self hσ))
    have hibp1 : (∫ σ in x₀..(l t₀), Q (x₀, σ) * spaceDeriv2 u_tilde σ t₀) =
        Q (x₀, l t₀) * spaceDeriv u_tilde (l t₀) t₀ - Q (x₀, x₀) * spaceDeriv u_tilde x₀ t₀ -
          ∫ σ in x₀..(l t₀), partialSnd Q (x₀, σ) * spaceDeriv u_tilde σ t₀ :=
      intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        hQ_slice_cont hux_slice_cont hQ_snd_deriv hux_fst_deriv
        (hQy_slice_cont.intervalIntegrable) (huxx_slice_cont.intervalIntegrable)
    have hibp2 : (∫ σ in x₀..(l t₀), partialSnd Q (x₀, σ) * spaceDeriv u_tilde σ t₀) =
        partialSnd Q (x₀, l t₀) * u_tilde (l t₀) t₀ - partialSnd Q (x₀, x₀) * u_tilde x₀ t₀ -
          ∫ σ in x₀..(l t₀), partialSnd (partialSnd Q) (x₀, σ) * u_tilde σ t₀ :=
      intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        hQy_slice_cont hu_slice_cont hQy_snd_deriv hu_fst_deriv
        (hQyy_slice_cont.intervalIntegrable) (hux_slice_cont.intervalIntegrable)
    have hibp3 : (∫ σ in x₀..(l t₀), Q (x₀, σ) * spaceDeriv u_tilde σ t₀) =
        Q (x₀, l t₀) * u_tilde (l t₀) t₀ - Q (x₀, x₀) * u_tilde x₀ t₀ -
          ∫ σ in x₀..(l t₀), partialSnd Q (x₀, σ) * u_tilde σ t₀ :=
      intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        hQ_slice_cont hu_slice_cont hQ_snd_deriv hu_fst_deriv
        (hQy_slice_cont.intervalIntegrable) (hux_slice_cont.intervalIntegrable)
    have hint_pde : (∫ σ in x₀..(l t₀), Q (x₀, σ) * timeDeriv u_tilde σ t₀) =
        p.D * (∫ σ in x₀..(l t₀), Q (x₀, σ) * spaceDeriv2 u_tilde σ t₀) -
          p.a * (∫ σ in x₀..(l t₀), Q (x₀, σ) * spaceDeriv u_tilde σ t₀) -
          p.g * (∫ σ in x₀..(l t₀), Q (x₀, σ) * u_tilde σ t₀) +
          p.D * spaceDeriv u_tilde (l t₀) t₀ *
            (∫ σ in x₀..(l t₀), Q (x₀, σ) * P (σ, l t₀)) := by
      have hcongr : (∫ σ in x₀..(l t₀), Q (x₀, σ) * timeDeriv u_tilde σ t₀) =
          ∫ σ in x₀..(l t₀),
            (p.D * (Q (x₀, σ) * spaceDeriv2 u_tilde σ t₀) -
              p.a * (Q (x₀, σ) * spaceDeriv u_tilde σ t₀) -
              p.g * (Q (x₀, σ) * u_tilde σ t₀) +
              (p.D * spaceDeriv u_tilde (l t₀) t₀) * (Q (x₀, σ) * P (σ, l t₀))) := by
        refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
        rw [hpde (σ, t₀) (hp_sub σ hσ)]
        dsimp only [P]
        ring
      have hi1 : IntervalIntegrable (fun σ ↦ Q (x₀, σ) * spaceDeriv2 u_tilde σ t₀)
          volume x₀ (l t₀) := (hQ_slice_cont.mul huxx_slice_cont).intervalIntegrable
      have hi2 : IntervalIntegrable (fun σ ↦ Q (x₀, σ) * spaceDeriv u_tilde σ t₀)
          volume x₀ (l t₀) := (hQ_slice_cont.mul hux_slice_cont).intervalIntegrable
      have hi3 : IntervalIntegrable (fun σ ↦ Q (x₀, σ) * u_tilde σ t₀)
          volume x₀ (l t₀) := (hQ_slice_cont.mul hu_slice_cont).intervalIntegrable
      have hi4 : IntervalIntegrable (fun σ ↦ Q (x₀, σ) * P (σ, l t₀))
          volume x₀ (l t₀) := (hQ_slice_cont.mul hP_slice_cont).intervalIntegrable
      rw [hcongr,
        intervalIntegral.integral_add
          (((hi1.const_mul p.D).sub (hi2.const_mul p.a)).sub (hi3.const_mul p.g))
          (hi4.const_mul _),
        intervalIntegral.integral_sub
          ((hi1.const_mul p.D).sub (hi2.const_mul p.a)) (hi3.const_mul p.g),
        intervalIntegral.integral_sub (hi1.const_mul p.D) (hi2.const_mul p.a),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hint_kpde :
        p.D * (∫ σ in x₀..(l t₀), partialFst (partialFst Q) (x₀, σ) * u_tilde σ t₀) -
          p.a * (∫ σ in x₀..(l t₀), partialFst Q (x₀, σ) * u_tilde σ t₀) -
          p.D * (∫ σ in x₀..(l t₀), partialSnd (partialSnd Q) (x₀, σ) * u_tilde σ t₀) -
          p.a * (∫ σ in x₀..(l t₀), partialSnd Q (x₀, σ) * u_tilde σ t₀) -
          lam * (∫ σ in x₀..(l t₀), Q (x₀, σ) * u_tilde σ t₀) = 0 := by
      have hQx_slice : ContinuousOn (fun σ ↦ partialFst Q (x₀, σ)) (uIcc x₀ (l t₀)) :=
        ((contDiffOn_univ.mp (hQ2.contDiffOn.partialFst (n := 1) isOpen_univ)).continuous.comp
          (continuous_const.prodMk continuous_id)).continuousOn
      have hQxx_slice : ContinuousOn (fun σ ↦ partialFst (partialFst Q) (x₀, σ))
          (uIcc x₀ (l t₀)) := by
        have hQx1' : ContDiff ℝ 1 (partialFst Q) :=
          contDiffOn_univ.mp (hQ2.contDiffOn.partialFst (n := 1) isOpen_univ)
        have hcont : Continuous (partialFst (partialFst Q)) := by
          have heq : partialFst (partialFst Q) = fun q ↦ fderiv ℝ (partialFst Q) q (1, 0) :=
            funext fun q ↦ hQx1'.contDiffOn.partialFst_eq_fderiv isOpen_univ le_rfl (mem_univ q)
          rw [heq]
          exact (hQx1'.continuous_fderiv one_ne_zero).clm_apply continuous_const
        exact (hcont.comp (continuous_const.prodMk continuous_id)).continuousOn
      have hj1 : IntervalIntegrable (fun σ ↦ partialFst (partialFst Q) (x₀, σ) * u_tilde σ t₀)
          volume x₀ (l t₀) := (hQxx_slice.mul hu_slice_cont).intervalIntegrable
      have hj2 : IntervalIntegrable (fun σ ↦ partialFst Q (x₀, σ) * u_tilde σ t₀)
          volume x₀ (l t₀) := (hQx_slice.mul hu_slice_cont).intervalIntegrable
      have hj3 : IntervalIntegrable (fun σ ↦ partialSnd (partialSnd Q) (x₀, σ) * u_tilde σ t₀)
          volume x₀ (l t₀) := (hQyy_slice_cont.mul hu_slice_cont).intervalIntegrable
      have hj4 : IntervalIntegrable (fun σ ↦ partialSnd Q (x₀, σ) * u_tilde σ t₀)
          volume x₀ (l t₀) := (hQy_slice_cont.mul hu_slice_cont).intervalIntegrable
      have hj5 : IntervalIntegrable (fun σ ↦ Q (x₀, σ) * u_tilde σ t₀)
          volume x₀ (l t₀) := (hQ_slice_cont.mul hu_slice_cont).intervalIntegrable
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (hj1.const_mul p.D) (hj2.const_mul p.a),
        ← intervalIntegral.integral_sub ((hj1.const_mul p.D).sub (hj2.const_mul p.a))
          (hj3.const_mul p.D),
        ← intervalIntegral.integral_sub
          (((hj1.const_mul p.D).sub (hj2.const_mul p.a)).sub (hj3.const_mul p.D))
          (hj4.const_mul p.a),
        ← intervalIntegral.integral_sub
          ((((hj1.const_mul p.D).sub (hj2.const_mul p.a)).sub (hj3.const_mul p.D)).sub
            (hj4.const_mul p.a))
          (hj5.const_mul lam)]
      have hzero : (fun σ ↦ p.D * (partialFst (partialFst Q) (x₀, σ) * u_tilde σ t₀) -
          p.a * (partialFst Q (x₀, σ) * u_tilde σ t₀) -
          p.D * (partialSnd (partialSnd Q) (x₀, σ) * u_tilde σ t₀) -
          p.a * (partialSnd Q (x₀, σ) * u_tilde σ t₀) -
          lam * (Q (x₀, σ) * u_tilde σ t₀)) = fun _ ↦ 0 := by
        ext σ
        have hqp := observerKernelQ_pde p lam gamma₁ (x₀, σ)
        change p.D * partialFst (partialFst Q) (x₀, σ) - p.a * partialFst Q (x₀, σ) -
          p.D * partialSnd (partialSnd Q) (x₀, σ) - p.a * partialSnd Q (x₀, σ) =
          lam * Q (x₀, σ) at hqp
        calc p.D * (partialFst (partialFst Q) (x₀, σ) * u_tilde σ t₀) -
              p.a * (partialFst Q (x₀, σ) * u_tilde σ t₀) -
              p.D * (partialSnd (partialSnd Q) (x₀, σ) * u_tilde σ t₀) -
              p.a * (partialSnd Q (x₀, σ) * u_tilde σ t₀) -
              lam * (Q (x₀, σ) * u_tilde σ t₀)
            = (p.D * partialFst (partialFst Q) (x₀, σ) - p.a * partialFst Q (x₀, σ) -
                p.D * partialSnd (partialSnd Q) (x₀, σ) - p.a * partialSnd Q (x₀, σ) -
                lam * Q (x₀, σ)) * u_tilde σ t₀ := by ring
          _ = 0 := by rw [hqp, sub_self, zero_mul]
      rw [hzero, intervalIntegral.integral_zero]
    have hdiag_cancel : 2 * p.D * (partialFst Q (x₀, x₀) + partialSnd Q (x₀, x₀)) = lam := by
      rw [diag_partialFst_add_partialSnd_observerKernelQ p lam gamma₁ x₀]
      have hD : p.D ≠ 0 := p.hD.ne'
      field_simp [hD]
    have hres_q := observerKernel_resolvent_QP p lam gamma₁ (x₀, l t₀)
    change P (x₀, l t₀) - Q (x₀, l t₀) =
      ∫ σ in x₀..(l t₀), Q (x₀, σ) * P (σ, l t₀) at hres_q
    have hwL : w (l t₀) t₀ = u_tilde (l t₀) t₀ := by
      simp [w, observerBkstFwd_apply]
    have hpde0 := hpde (x₀, t₀) ⟨ht₀, hx₀0, hx₀l⟩
    dsimp only [P] at hpde0
    have hpde0' : timeDeriv u_tilde x₀ t₀ = p.D * spaceDeriv2 u_tilde x₀ t₀ -
        p.a * spaceDeriv u_tilde x₀ t₀ - p.g * u_tilde x₀ t₀ +
        p.D * P (x₀, l t₀) * spaceDeriv u_tilde (l t₀) t₀ := by
      dsimp only [P]; linarith
    have huncurry_Q : Function.uncurry (fun x y ↦ Q (x, y)) = Q := rfl
    change timeDeriv w x₀ t₀ = p.D * spaceDeriv2 w x₀ t₀ - p.a * spaceDeriv w x₀ t₀ -
      (p.g + lam) * w x₀ t₀ +
      (p.D * partialSnd (Function.uncurry fun x y ↦ Q (x, y)) (x₀, l t₀) +
        (p.a - l' t₀) * Q (x₀, l t₀)) * w (l t₀) t₀
    rw [huncurry_Q, hwL]
    dsimp only [w] at hwx hwxx hwt ⊢
    rw [hwt, hwxx, hwx, hpde0', hint_pde, hibp1, hibp2, hibp3, observerBkstFwd_apply]
    dsimp only [Q] at hdiag_cancel ⊢
    linear_combination hint_kpde + (-u_tilde x₀ t₀) * hdiag_cancel +
      (p.D * spaceDeriv u_tilde (l t₀) t₀) * hres_q
  · intro t ht hl0
    have hwx0 := spaceDeriv_observerBkstFwd_eq p lam gamma₁ hU hlU hu1 ht hl0 ⟨le_rfl, hl0⟩
    change spaceDeriv w 0 t = gamma₁ * w 0 t
    dsimp only [w] at hwx0 ⊢
    rw [hwx0, hbc0 t ht hl0, observerBkstFwd_apply]
    have hQ00 : Q (0, 0) = gamma₁ := by
      dsimp only [Q]
      rw [observerKernelQ_diag]
      ring
    have hint0 : (∫ σ in (0 : ℝ)..(l t), partialFst Q (0, σ) * u_tilde σ t) =
        gamma₁ * ∫ σ in (0 : ℝ)..(l t), Q (0, σ) * u_tilde σ t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun σ _ ↦ ?_
      have hq := partialFst_observerKernelQ_zero p lam gamma₁ σ
      change partialFst Q (0, σ) = gamma₁ * Q (0, σ) at hq
      rw [hq]
      ring
    dsimp only [Q] at hQ00 hint0
    rw [hQ00, hint0]
    ring
  · intro t ht
    simp [observerBkstFwd_apply, hbcL t ht]

/-- Derivation of the observer target system (`\eqref{error-tar-PDE1}`–`\eqref{error-tar-ODE}`)
from the observer estimation error system (`\eqref{error-PDE}`–`\eqref{error-ODE}`) via the direct
observer backstepping transformation `observerBkstFwd`. -/
theorem isObserverTargetSol_of_isObserverErrorSol (p : AxonParams)
    {u_tilde : ℝ → ℝ → ℝ} {X_tilde : ℝ → Fin 2 → ℝ} {l l' : ℝ → ℝ}
    {lam gamma₁ l₁ l₂ : ℝ}
    (hu_err : IsObserverErrorSol p u_tilde X_tilde l
      (fun x y ↦ -(p.D * observerKernelP p lam gamma₁ (x, y))) l₁ l₂)
    (hl_deriv : ∀ t ≥ 0, HasDerivWithinAt l (l' t) (Set.Ici 0) t)
    (hl'_cont : ContinuousOn l' (Set.Ici 0))
    (hl_nonneg : ∀ t ≥ 0, 0 ≤ l t) :
    IsObserverTargetSol p (observerBkstFwd p lam gamma₁ l u_tilde) X_tilde l l'
      (fun x y ↦ observerKernelQ p lam gamma₁ (x, y)) l₁ l₂ lam gamma₁ := by
  have hg := isObserverTargetSol_guarded p (isObserverErrorSol_toGuarded hu_err) hl_deriv hl'_cont
  exact ⟨hg.1, hg.2.1, fun t ht ↦ hg.2.2.1 t ht (hl_nonneg t ht), hg.2.2.2.1, hg.2.2.2.2⟩

end TargetTransformation

/-! ### 2. Explicit Non-Zero Plant and Observer Error Mode Witnesses -/

section NontrivialModes

/-- Explicit non-zero stationary solution `(u₀, X₀)` to `IsLinearizedPlantSol` on constant
axon length `l(t) = p.l_s` with `X₀(t) = ![0, 1]` and `∂_x u₀(p.l_s, t) = 0`. -/
theorem stationary_linearizedPlantSol_witness (p : AxonParams) :
    ∃ (u₀ : ℝ → ℝ → ℝ) (X₀ : ℝ → Fin 2 → ℝ),
      IsLinearizedPlantSol p u₀ X₀ (fun _ ↦ p.l_s) (fun t ↦ spaceDeriv u₀ 0 t) ∧
      u₀ p.l_s 0 = plantH p 1 ∧
      X₀ 0 1 = 1 ∧
      (∀ t : ℝ, spaceDeriv u₀ p.l_s t = 0) := by
  let disc : ℝ := p.a ^ 2 + 4 * p.D * p.g
  have hdisc_pos : 0 < disc := by
    dsimp [disc]
    have ha2 : 0 ≤ p.a ^ 2 := sq_nonneg _
    have h4Dg : 0 < 4 * p.D * p.g := mul_pos (mul_pos (by norm_num) p.hD) p.hg
    linarith
  let r₁ : ℝ := (p.a + Real.sqrt disc) / (2 * p.D)
  let r₂ : ℝ := (p.a - Real.sqrt disc) / (2 * p.D)
  have hD_ne : p.D ≠ 0 := p.hD.ne'
  have hr_diff : r₁ - r₂ = Real.sqrt disc / p.D := by
    dsimp [r₁, r₂]; field_simp [hD_ne]; ring
  have hr_ne : r₁ - r₂ ≠ 0 := by
    rw [hr_diff]
    exact div_ne_zero (Real.sqrt_pos.mpr hdisc_pos).ne' hD_ne
  have hsqrt_sq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt hdisc_pos.le
  have hr₁_root : p.D * r₁ ^ 2 - p.a * r₁ - p.g = 0 := by
    dsimp [r₁]
    field_simp [hD_ne]
    nlinarith [hsqrt_sq, show disc = p.a ^ 2 + 4 * p.D * p.g from rfl]
  have hr₂_root : p.D * r₂ ^ 2 - p.a * r₂ - p.g = 0 := by
    dsimp [r₂]
    field_simp [hD_ne]
    nlinarith [hsqrt_sq, show disc = p.a ^ 2 + 4 * p.D * p.g from rfl]
  let c : ℝ := plantH p 1 / (r₁ - r₂)
  let f : ℝ → ℝ := fun x ↦
    c * (r₁ * Real.exp (r₂ * (x - p.l_s)) - r₂ * Real.exp (r₁ * (x - p.l_s)))
  let f' : ℝ → ℝ := fun x ↦
    c * r₁ * r₂ * (Real.exp (r₂ * (x - p.l_s)) - Real.exp (r₁ * (x - p.l_s)))
  let f'' : ℝ → ℝ := fun x ↦
    c * r₁ * r₂ * (r₂ * Real.exp (r₂ * (x - p.l_s)) - r₁ * Real.exp (r₁ * (x - p.l_s)))
  have hf_cd : ContDiff ℝ 2 f := by
    refine contDiff_const.mul ((contDiff_const.mul (Real.contDiff_exp.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const)))).sub
      (contDiff_const.mul (Real.contDiff_exp.comp
        (contDiff_const.mul (contDiff_id.sub contDiff_const)))))
  have hf_d1 : ∀ x : ℝ, HasDerivAt f (f' x) x := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp (r₂ * (y - p.l_s)))
        (r₂ * Real.exp (r₂ * (x - p.l_s))) x := by
      simpa [mul_comm] using (((hasDerivAt_id x).sub_const p.l_s).const_mul r₂).exp
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (r₁ * (y - p.l_s)))
        (r₁ * Real.exp (r₁ * (x - p.l_s))) x := by
      simpa [mul_comm] using (((hasDerivAt_id x).sub_const p.l_s).const_mul r₁).exp
    have h3 := ((h1.const_mul r₁).sub (h2.const_mul r₂)).const_mul c
    exact h3.congr_deriv (by dsimp [f']; ring)
  have hf_d2 : ∀ x : ℝ, HasDerivAt f' (f'' x) x := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp (r₂ * (y - p.l_s)))
        (r₂ * Real.exp (r₂ * (x - p.l_s))) x := by
      simpa [mul_comm] using (((hasDerivAt_id x).sub_const p.l_s).const_mul r₂).exp
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (r₁ * (y - p.l_s)))
        (r₁ * Real.exp (r₁ * (x - p.l_s))) x := by
      simpa [mul_comm] using (((hasDerivAt_id x).sub_const p.l_s).const_mul r₁).exp
    exact ((h1.sub h2).const_mul (c * r₁ * r₂)).congr_deriv (by dsimp only [f''])
  have hf_ode : ∀ x : ℝ, p.D * f'' x - p.a * f' x - p.g * f x = 0 := fun x ↦ by
    calc p.D * f'' x - p.a * f' x - p.g * f x
        = c * r₁ * Real.exp (r₂ * (x - p.l_s)) * (p.D * r₂ ^ 2 - p.a * r₂ - p.g) -
            c * r₂ * Real.exp (r₁ * (x - p.l_s)) * (p.D * r₁ ^ 2 - p.a * r₁ - p.g) := by
          dsimp only [f, f', f'']; ring
      _ = 0 := by rw [hr₁_root, hr₂_root]; ring
  let u₀ : ℝ → ℝ → ℝ := fun x _ ↦ f x
  let X₀ : ℝ → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 0 else 1
  have hsd_u₀ : ∀ x t : ℝ, spaceDeriv u₀ x t = f' x := fun x t ↦ by
    have hfst : HasDerivAt (fun y ↦ Function.uncurry u₀ (y, t)) (f' x) x := hf_d1 x
    rw [spaceDeriv_eq_partialFst, partialFst_def]
    exact hfst.deriv
  have hsd2_u₀ : ∀ x t : ℝ, spaceDeriv2 u₀ x t = f'' x := fun x t ↦ by
    have hfst : HasDerivAt (fun y ↦ partialFst (Function.uncurry u₀) (y, t)) (f'' x) x := by
      have heq : (fun y : ℝ ↦ partialFst (Function.uncurry u₀) (y, t)) = f' := by
        ext y; exact hsd_u₀ y t
      rw [heq]
      exact hf_d2 x
    rw [spaceDeriv2_eq_partialFst, partialFst_def]
    exact hfst.deriv
  have hcd_u₀ : ContDiffOn ℝ 1 (Function.uncurry u₀) Set.univ :=
    ((hf_cd.of_le (by norm_num)).comp contDiff_fst).contDiffOn
  have hu₀_reg : IsMovingDomainReg u₀ (fun _ ↦ p.l_s) := by
    have hpf : partialFst (Function.uncurry u₀) = fun q : ℝ × ℝ ↦ f' q.1 := by
      ext q; exact hsd_u₀ q.1 q.2
    refine ⟨Set.univ, isOpen_univ, subset_univ _, hcd_u₀.mono inter_subset_left, ?_⟩
    rw [hpf]
    have hf'_cd : ContDiff ℝ 1 f' := by
      have hderiv : f' = deriv f := funext fun x ↦ (hf_d1 x).deriv.symm
      rw [hderiv]
      exact (show ContDiff ℝ ((1 : WithTop ℕ∞) + 1) f from hf_cd).deriv'
    exact ((hf'_cd.comp contDiff_fst).contDiffOn).mono inter_subset_left
  have htd_u₀ : ∀ x t : ℝ, 0 ≤ t → timeDeriv u₀ x t = 0 := fun x t ht ↦ by
    have hd : HasDerivWithinAt (fun s ↦ u₀ x s) (timeDeriv u₀ x t) (Set.Ici 0) t :=
      hasDerivWithinAt_timeDeriv isOpen_univ (hcd_u₀.mono inter_subset_left) ⟨trivial, trivial, ht⟩
    have hc := (hasDerivWithinAt_const t (Set.Ici 0) (f x)).derivWithin (uniqueDiffOn_Ici 0 t ht)
    exact (hd.derivWithin (uniqueDiffOn_Ici 0 t ht)).symm.trans hc
  refine ⟨u₀, X₀, ⟨hu₀_reg, ?_, fun _ _ ↦ rfl, ?_, ?_⟩, ?_, rfl, ?_⟩
  · intro p₀ hp₀
    rw [htd_u₀ p₀.1 p₀.2 hp₀.1, hsd_u₀, hsd2_u₀, hf_ode]
  · intro t _
    dsimp only [u₀, f, c]
    rw [sub_self, mul_zero, mul_zero, Real.exp_zero, mul_one, mul_one]
    have hdiv : plantH p 1 / (r₁ - r₂) * (r₁ - r₂) = plantH p 1 := div_mul_cancel₀ _ hr_ne
    rw [hdiv]
    simp [X₀, dotProduct]
  · intro t _
    have h0 : plantA p *ᵥ X₀ t + spaceDeriv u₀ p.l_s t • plantB p = fun _ ↦ 0 := by
      rw [hsd_u₀]
      have hf'L : f' p.l_s = 0 := by simp [f']
      rw [hf'L, zero_smul, add_zero]
      ext i; fin_cases i <;> simp [X₀, Matrix.mulVec, dotProduct]
    rw [h0]
    exact hasDerivWithinAt_const t (Set.Ici 0) (X₀ t)
  · dsimp only [u₀, f, c]
    rw [sub_self, mul_zero, mul_zero, Real.exp_zero, mul_one, mul_one]
    exact div_mul_cancel₀ _ hr_ne
  · intro t
    rw [hsd_u₀]
    simp [f']

/-- Explicit non-zero exponentially decaying observer error mode `(u_tilde, X_tilde)` on
constant axon length `l(t) = p.l_s` with `p.a_tilde < 0`,
satisfying `∂_x u_tilde(0, t) = 0`, `∂_x u_tilde(p.l_s, t) = 0`, `X_tilde 0 0 = 1`, and
`(observerErrorMat p l₁ l₂).IsHurwitzStable`. -/
theorem decaying_observerError_mode (p : AxonParams)
    (hat_neg : p.a_tilde < 0) :
    ∃ (l₁ l₂ : ℝ) (u_tilde : ℝ → ℝ → ℝ) (X_tilde : ℝ → Fin 2 → ℝ),
      (observerErrorMat p l₁ l₂).IsHurwitzStable ∧
      IsMovingDomainReg u_tilde (fun _ ↦ p.l_s) ∧
      (∀ p₀ ∈ movingDomain (fun _ ↦ p.l_s), timeDeriv u_tilde p₀.1 p₀.2 =
        p.D * spaceDeriv2 u_tilde p₀.1 p₀.2 - p.a * spaceDeriv u_tilde p₀.1 p₀.2 -
          p.g * u_tilde p₀.1 p₀.2) ∧
      (∀ t : ℝ, spaceDeriv u_tilde 0 t = 0) ∧
      (∀ t : ℝ, spaceDeriv u_tilde p.l_s t = 0) ∧
      (∀ t : ℝ, u_tilde p.l_s t = dotProduct (plantH p) (X_tilde t)) ∧
      (∀ t ≥ 0, HasDerivWithinAt X_tilde (observerErrorMat p l₁ l₂ *ᵥ X_tilde t) (Set.Ici 0) t) ∧
      X_tilde 0 0 = 1 := by
  let α : ℝ := p.a / (2 * p.D)
  let k : ℝ := Real.pi / p.l_s
  let μ : ℝ := -(p.D * (α ^ 2 + k ^ 2) + p.g)
  have hk_pos : 0 < k := div_pos Real.pi_pos p.hl_s
  have hμ_neg : μ < 0 := by
    dsimp [μ]
    have h1 : 0 < p.D * (α ^ 2 + k ^ 2) := mul_pos p.hD (by positivity)
    linarith [p.hg]
  let μ₂ : ℝ := p.a_tilde - 1
  have hμ₂_neg : μ₂ < 0 := by dsimp [μ₂]; linarith
  let l₂ : ℝ := 1 - μ
  let l₁ : ℝ := (p.a_tilde * l₂ + μ * μ₂) / p.r_g
  have hobs_hurwitz : (observerErrorMat p l₁ l₂).IsHurwitzStable := by
    rw [isHurwitzStable_observerErrorMat_iff]
    refine ⟨?_, ?_⟩
    · have hm : 0 < μ * μ₂ := mul_pos_of_neg_of_neg hμ_neg hμ₂_neg
      dsimp [l₁]
      rw [gt_iff_lt, lt_div_iff₀ p.hr_g, div_mul_cancel₀ _ p.hr_g.ne']
      linarith
    · dsimp [l₂]; linarith
  let ψ : ℝ → ℝ := fun x ↦
    Real.exp (α * x) * (k * Real.cos (k * x) - α * Real.sin (k * x))
  let ψ' : ℝ → ℝ := fun x ↦
    Real.exp (α * x) * (-(α ^ 2 + k ^ 2) * Real.sin (k * x))
  let ψ'' : ℝ → ℝ := fun x ↦
    Real.exp (α * x) * (-(α ^ 2 + k ^ 2)) * (α * Real.sin (k * x) + k * Real.cos (k * x))
  have hψ_cd : ContDiff ℝ 2 ψ := by
    refine (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul ?_
    exact (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).sub
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
  have hψ_d1 : ∀ x : ℝ, HasDerivAt ψ (ψ' x) x := fun x ↦ by
    have he : HasDerivAt (fun y : ℝ ↦ Real.exp (α * y)) (α * Real.exp (α * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul α).exp
    have hc : HasDerivAt (fun y : ℝ ↦ Real.cos (k * y)) (-k * Real.sin (k * x)) x := by
      simpa [mul_comm, neg_mul] using ((hasDerivAt_id x).const_mul k).cos
    have hs : HasDerivAt (fun y : ℝ ↦ Real.sin (k * y)) (k * Real.cos (k * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul k).sin
    exact (he.mul ((hc.const_mul k).sub (hs.const_mul α))).congr_deriv (by dsimp [ψ']; ring)
  have hψ_d2 : ∀ x : ℝ, HasDerivAt ψ' (ψ'' x) x := fun x ↦ by
    have he : HasDerivAt (fun y : ℝ ↦ Real.exp (α * y)) (α * Real.exp (α * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul α).exp
    have hs : HasDerivAt (fun y : ℝ ↦ Real.sin (k * y)) (k * Real.cos (k * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul k).sin
    exact (he.mul (hs.const_mul (-(α ^ 2 + k ^ 2)))).congr_deriv (by dsimp [ψ'']; ring)
  have hψ_ode : ∀ x : ℝ, p.D * ψ'' x - p.a * ψ' x - p.g * ψ x = μ * ψ x := fun x ↦ by
    have ha_eq : p.a = 2 * p.D * α := by dsimp [α]; field_simp [p.hD.ne']
    dsimp only [ψ, ψ', ψ'', μ]
    rw [ha_eq]
    ring
  have hψL_ne : ψ p.l_s ≠ 0 := by
    dsimp [ψ, k]
    rw [div_mul_cancel₀ _ p.hl_s.ne', Real.cos_pi, Real.sin_pi]
    have he_pos : 0 < Real.exp (α * p.l_s) := Real.exp_pos _
    nlinarith
  let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else p.r_g
  let c : ℝ := dotProduct (plantH p) v / ψ p.l_s
  let u_tilde : ℝ → ℝ → ℝ := fun x t ↦ c * Real.exp (μ * t) * ψ x
  let X_tilde : ℝ → Fin 2 → ℝ := fun t ↦ Real.exp (μ * t) • v
  have hsd_ut : ∀ x t : ℝ, spaceDeriv u_tilde x t = c * Real.exp (μ * t) * ψ' x := fun x t ↦ by
    have hf : HasDerivAt (fun y ↦ Function.uncurry u_tilde (y, t))
        (c * Real.exp (μ * t) * ψ' x) x :=
      ((hψ_d1 x).const_mul (c * Real.exp (μ * t))).congr_deriv (by ring)
    rw [spaceDeriv_eq_partialFst, partialFst_def]
    exact hf.deriv
  have hsd2_ut : ∀ x t : ℝ, spaceDeriv2 u_tilde x t = c * Real.exp (μ * t) * ψ'' x := fun x t ↦ by
    have heq : (fun y : ℝ ↦ partialFst (Function.uncurry u_tilde) (y, t)) =
        fun y ↦ c * Real.exp (μ * t) * ψ' y := by
      ext y; exact hsd_ut y t
    have hf : HasDerivAt (fun y : ℝ ↦ partialFst (Function.uncurry u_tilde) (y, t))
        (c * Real.exp (μ * t) * ψ'' x) x := by
      rw [heq]
      exact ((hψ_d2 x).const_mul (c * Real.exp (μ * t))).congr_deriv (by ring)
    rw [spaceDeriv2_eq_partialFst, partialFst_def]
    exact hf.deriv
  have hcd_t : ContDiff ℝ 1 (fun t : ℝ ↦ c * Real.exp (μ * t)) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hcd_ut : ContDiffOn ℝ 1 (Function.uncurry u_tilde) Set.univ :=
    ((hcd_t.comp contDiff_snd).mul ((hψ_cd.of_le (by norm_num)).comp contDiff_fst)).contDiffOn
  have hut_reg : IsMovingDomainReg u_tilde (fun _ ↦ p.l_s) := by
    have hpf : partialFst (Function.uncurry u_tilde) =
        fun q : ℝ × ℝ ↦ c * Real.exp (μ * q.2) * ψ' q.1 := by
      ext q; exact hsd_ut q.1 q.2
    have hψ'_cd : ContDiff ℝ 1 ψ' := by
      have hderiv : ψ' = deriv ψ := funext fun x ↦ (hψ_d1 x).deriv.symm
      rw [hderiv]
      exact (show ContDiff ℝ ((1 : WithTop ℕ∞) + 1) ψ from hψ_cd).deriv'
    refine ⟨Set.univ, isOpen_univ, subset_univ _, hcd_ut.mono inter_subset_left, ?_⟩
    rw [hpf]
    exact (((hcd_t.comp contDiff_snd).mul (hψ'_cd.comp contDiff_fst)).contDiffOn).mono
      inter_subset_left
  have htd_ut : ∀ x t : ℝ, 0 ≤ t → timeDeriv u_tilde x t = μ * u_tilde x t := fun x t ht ↦ by
    have hd : HasDerivWithinAt (fun s ↦ u_tilde x s) (timeDeriv u_tilde x t) (Set.Ici 0) t :=
      hasDerivWithinAt_timeDeriv isOpen_univ (hcd_ut.mono inter_subset_left) ⟨trivial, trivial, ht⟩
    have ht_d : HasDerivWithinAt (fun s : ℝ ↦ u_tilde x s) (μ * u_tilde x t) (Set.Ici 0) t := by
      have he : HasDerivAt (fun s : ℝ ↦ Real.exp (μ * s)) (μ * Real.exp (μ * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul μ).exp
      exact (((he.const_mul c).mul_const (ψ x)).hasDerivWithinAt).congr_deriv
        (by dsimp [u_tilde]; ring)
    exact (hd.derivWithin (uniqueDiffOn_Ici 0 t ht)).symm.trans
      (ht_d.derivWithin (uniqueDiffOn_Ici 0 t ht))
  refine ⟨l₁, l₂, u_tilde, X_tilde, hobs_hurwitz, hut_reg, ?_, ?_, ?_, ?_, ?_, by simp [X_tilde, v]⟩
  · intro p₀ hp₀
    calc timeDeriv u_tilde p₀.1 p₀.2
        = c * Real.exp (μ * p₀.2) * (μ * ψ p₀.1) := by
          rw [htd_ut p₀.1 p₀.2 hp₀.1]; dsimp only [u_tilde]; ring
      _ = c * Real.exp (μ * p₀.2) * (p.D * ψ'' p₀.1 - p.a * ψ' p₀.1 - p.g * ψ p₀.1) := by
          rw [hψ_ode p₀.1]
      _ = p.D * spaceDeriv2 u_tilde p₀.1 p₀.2 - p.a * spaceDeriv u_tilde p₀.1 p₀.2 -
            p.g * u_tilde p₀.1 p₀.2 := by
          rw [hsd_ut, hsd2_ut]; dsimp only [u_tilde]; ring
  · intro t
    rw [hsd_ut]
    simp [ψ']
  · intro t
    rw [hsd_ut]
    dsimp [ψ', k]
    rw [div_mul_cancel₀ _ p.hl_s.ne', Real.sin_pi]
    ring
  · intro t
    dsimp only [u_tilde, c, X_tilde]
    rw [mul_assoc, mul_comm (Real.exp (μ * t)) (ψ p.l_s), ← mul_assoc, div_mul_cancel₀ _ hψL_ne]
    simp [dotProduct, Fin.sum_univ_two]
    ring
  · intro t _
    have he : HasDerivAt (fun s : ℝ ↦ Real.exp (μ * s)) (μ * Real.exp (μ * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul μ).exp
    have hX_d : HasDerivWithinAt X_tilde ((μ * Real.exp (μ * t)) • v) (Set.Ici 0) t :=
      (he.smul_const v).hasDerivWithinAt
    have hAX : observerErrorMat p l₁ l₂ *ᵥ X_tilde t = (μ * Real.exp (μ * t)) • v := by
      have hAv : observerErrorMat p l₁ l₂ *ᵥ v = μ • v := by
        ext i
        fin_cases i
        · rw [observerErrorMat_def]
          dsimp only [v, l₁, l₂, μ₂]
          simp [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct]
          field_simp [p.hr_g.ne']
          ring
        · rw [observerErrorMat_def]
          dsimp only [v, l₂]
          simp [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct]
          ring
      dsimp [X_tilde]
      rw [Matrix.mulVec_smul, hAv, smul_smul, mul_comm]
    exact hX_d.congr_deriv hAX.symm

/-- Explicit steady-state non-vacuity witness `(c_eq, c_c ≡ c_inf, l ≡ l_s, q_s ≡ -c_eq'(0))`
for the nonlinear coupled moving-boundary PDE-ODE plant `IsNonlinearPlantSol`
(`\eqref{sys1}`–`\eqref{sys5}`). -/
theorem stationary_nonlinearPlantSol_witness (p : AxonParams) :
    ∃ (c : ℝ → ℝ → ℝ) (c_c l q_s : ℝ → ℝ),
      IsNonlinearPlantSol p c c_c l q_s ∧
      (∀ t : ℝ, c_c t = p.c_inf) ∧
      (∀ t : ℝ, l t = p.l_s) ∧
      0 < c p.l_s 0 := by
  let disc : ℝ := p.a ^ 2 + 4 * p.D * p.g
  have hdisc_pos : 0 < disc := by
    dsimp [disc]
    have ha2 : 0 ≤ p.a ^ 2 := sq_nonneg _
    have h4Dg : 0 < 4 * p.D * p.g := mul_pos (mul_pos (by norm_num) p.hD) p.hg
    linarith
  let r₁ : ℝ := (p.a + Real.sqrt disc) / (2 * p.D)
  let r₂ : ℝ := (p.a - Real.sqrt disc) / (2 * p.D)
  have hD_ne : p.D ≠ 0 := p.hD.ne'
  have hr_diff : r₁ - r₂ = Real.sqrt disc / p.D := by
    dsimp [r₁, r₂]; field_simp [hD_ne]; ring
  have hr_ne : r₁ - r₂ ≠ 0 := by
    rw [hr_diff]
    exact div_ne_zero (Real.sqrt_pos.mpr hdisc_pos).ne' hD_ne
  have hsqrt_sq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt hdisc_pos.le
  have hr₁_root : p.D * r₁ ^ 2 - p.a * r₁ - p.g = 0 := by
    dsimp [r₁]
    field_simp [hD_ne]
    nlinarith [hsqrt_sq, show disc = p.a ^ 2 + 4 * p.D * p.g from rfl]
  have hr₂_root : p.D * r₂ ^ 2 - p.a * r₂ - p.g = 0 := by
    dsimp [r₂]
    field_simp [hD_ne]
    nlinarith [hsqrt_sq, show disc = p.a ^ 2 + 4 * p.D * p.g from rfl]
  let k₀ : ℝ := (p.a - p.g * p.l_c) * p.c_inf / p.D
  let α₁ : ℝ := (k₀ - r₂ * p.c_inf) / (r₁ - r₂)
  let α₂ : ℝ := (r₁ * p.c_inf - k₀) / (r₁ - r₂)
  have hα_sum : α₁ + α₂ = p.c_inf := by
    dsimp [α₁, α₂]
    rw [← add_div]
    have hnum : (k₀ - r₂ * p.c_inf) + (r₁ * p.c_inf - k₀) = p.c_inf * (r₁ - r₂) := by ring
    rw [hnum, mul_div_cancel_right₀ _ hr_ne]
  have hα_deriv : α₁ * r₁ + α₂ * r₂ = k₀ := by
    dsimp [α₁, α₂]
    field_simp [hr_ne]
    ring
  let c_eq : ℝ → ℝ := fun x ↦
    α₁ * Real.exp (r₁ * (x - p.l_s)) + α₂ * Real.exp (r₂ * (x - p.l_s))
  let c_eq' : ℝ → ℝ := fun x ↦
    α₁ * r₁ * Real.exp (r₁ * (x - p.l_s)) + α₂ * r₂ * Real.exp (r₂ * (x - p.l_s))
  let c_eq'' : ℝ → ℝ := fun x ↦
    α₁ * r₁ ^ 2 * Real.exp (r₁ * (x - p.l_s)) + α₂ * r₂ ^ 2 * Real.exp (r₂ * (x - p.l_s))
  have hceq_cd : ContDiff ℝ 2 c_eq :=
    (contDiff_const.mul (Real.contDiff_exp.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const)))).add
      (contDiff_const.mul (Real.contDiff_exp.comp
        (contDiff_const.mul (contDiff_id.sub contDiff_const))))
  have hceq_d1 : ∀ x : ℝ, HasDerivAt c_eq (c_eq' x) x := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp (r₁ * (y - p.l_s)))
        (r₁ * Real.exp (r₁ * (x - p.l_s))) x := by
      simpa [mul_comm] using (((hasDerivAt_id x).sub_const p.l_s).const_mul r₁).exp
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (r₂ * (y - p.l_s)))
        (r₂ * Real.exp (r₂ * (x - p.l_s))) x := by
      simpa [mul_comm] using (((hasDerivAt_id x).sub_const p.l_s).const_mul r₂).exp
    exact ((h1.const_mul α₁).add (h2.const_mul α₂)).congr_deriv (by dsimp [c_eq']; ring)
  have hceq_d2 : ∀ x : ℝ, HasDerivAt c_eq' (c_eq'' x) x := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp (r₁ * (y - p.l_s)))
        (r₁ * Real.exp (r₁ * (x - p.l_s))) x := by
      simpa [mul_comm] using (((hasDerivAt_id x).sub_const p.l_s).const_mul r₁).exp
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (r₂ * (y - p.l_s)))
        (r₂ * Real.exp (r₂ * (x - p.l_s))) x := by
      simpa [mul_comm] using (((hasDerivAt_id x).sub_const p.l_s).const_mul r₂).exp
    exact ((h1.const_mul (α₁ * r₁)).add (h2.const_mul (α₂ * r₂))).congr_deriv
      (by dsimp [c_eq'']; ring)
  have hceq_ode : ∀ x : ℝ, p.D * c_eq'' x - p.a * c_eq' x - p.g * c_eq x = 0 := fun x ↦ by
    calc p.D * c_eq'' x - p.a * c_eq' x - p.g * c_eq x
        = α₁ * Real.exp (r₁ * (x - p.l_s)) * (p.D * r₁ ^ 2 - p.a * r₁ - p.g) +
            α₂ * Real.exp (r₂ * (x - p.l_s)) * (p.D * r₂ ^ 2 - p.a * r₂ - p.g) := by
          dsimp only [c_eq, c_eq', c_eq'']; ring
      _ = 0 := by rw [hr₁_root, hr₂_root]; ring
  let c : ℝ → ℝ → ℝ := fun x _ ↦ c_eq x
  let c_c : ℝ → ℝ := fun _ ↦ p.c_inf
  let l : ℝ → ℝ := fun _ ↦ p.l_s
  let q_s : ℝ → ℝ := fun _ ↦ -c_eq' 0
  have hsd_c : ∀ x t : ℝ, spaceDeriv c x t = c_eq' x := fun x t ↦ by
    have hfst : HasDerivAt (fun y ↦ Function.uncurry c (y, t)) (c_eq' x) x := hceq_d1 x
    rw [spaceDeriv_eq_partialFst, partialFst_def]
    exact hfst.deriv
  have hsd2_c : ∀ x t : ℝ, spaceDeriv2 c x t = c_eq'' x := fun x t ↦ by
    have hfst : HasDerivAt (fun y ↦ partialFst (Function.uncurry c) (y, t)) (c_eq'' x) x := by
      have heq : (fun y : ℝ ↦ partialFst (Function.uncurry c) (y, t)) = c_eq' := by
        ext y; exact hsd_c y t
      rw [heq]
      exact hceq_d2 x
    rw [spaceDeriv2_eq_partialFst, partialFst_def]
    exact hfst.deriv
  have hcd_c : ContDiffOn ℝ 1 (Function.uncurry c) Set.univ :=
    ((hceq_cd.of_le (by norm_num)).comp contDiff_fst).contDiffOn
  have hc_reg : IsMovingDomainReg c l := by
    have hpf : partialFst (Function.uncurry c) = fun q : ℝ × ℝ ↦ c_eq' q.1 := by
      ext q; exact hsd_c q.1 q.2
    refine ⟨Set.univ, isOpen_univ, subset_univ _, hcd_c.mono inter_subset_left, ?_⟩
    rw [hpf]
    have hceq'_cd : ContDiff ℝ 1 c_eq' := by
      have hderiv : c_eq' = deriv c_eq := funext fun x ↦ (hceq_d1 x).deriv.symm
      rw [hderiv]
      exact (show ContDiff ℝ ((1 : WithTop ℕ∞) + 1) c_eq from hceq_cd).deriv'
    exact ((hceq'_cd.comp contDiff_fst).contDiffOn).mono inter_subset_left
  have htd_c : ∀ x t : ℝ, 0 ≤ t → timeDeriv c x t = 0 := fun x t ht ↦ by
    have hd : HasDerivWithinAt (fun s ↦ c x s) (timeDeriv c x t) (Set.Ici 0) t :=
      hasDerivWithinAt_timeDeriv isOpen_univ (hcd_c.mono inter_subset_left) ⟨trivial, trivial, ht⟩
    have hc0 :=
      (hasDerivWithinAt_const t (Set.Ici 0) (c_eq x)).derivWithin (uniqueDiffOn_Ici 0 t ht)
    exact (hd.derivWithin (uniqueDiffOn_Ici 0 t ht)).symm.trans hc0
  have hc_tip : c p.l_s 0 = p.c_inf := by
    dsimp only [c, c_eq]
    rw [sub_self, mul_zero, mul_zero, Real.exp_zero, mul_one, mul_one]
    exact hα_sum
  refine ⟨c, c_c, l, q_s, ⟨hc_reg, ?_, ?_, ?_, ?_, ?_⟩, fun _ ↦ rfl, fun _ ↦ rfl,
    hc_tip.symm ▸ p.hc_inf⟩
  · intro p₀ hp₀
    rw [htd_c p₀.1 p₀.2 hp₀.1, hsd_c, hsd2_c, hceq_ode]
  · intro t _
    rw [hsd_c 0 t]
    simp [q_s]
  · intro t _
    exact hc_tip
  · intro t _
    have hD_deriv : p.D * spaceDeriv c p.l_s t = (p.a - p.g * p.l_c) * p.c_inf := by
      rw [hsd_c p.l_s t]
      dsimp only [c_eq']
      rw [sub_self, mul_zero, mul_zero, Real.exp_zero, mul_one, mul_one, hα_deriv]
      dsimp only [k₀]
      exact mul_div_cancel₀ _ hD_ne
    have hzero : (((p.a - p.g * p.l_c) * c_c t - p.D * spaceDeriv c (l t) t -
        (p.r_g * c_c t + p.r_g_tilde * p.l_c) * (c_c t - p.c_inf)) / p.l_c) = 0 := by
      dsimp only [c_c, l]
      rw [hD_deriv]
      ring
    rw [hzero]
    exact hasDerivWithinAt_const t (Set.Ici 0) p.c_inf
  · intro t _
    have hzero : p.r_g * (c_c t - p.c_inf) = 0 := by dsimp only [c_c]; ring
    rw [hzero]
    exact hasDerivWithinAt_const t (Set.Ici 0) p.l_s

end NontrivialModes

end Papers.arxiv_2203_16733

end
