module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longfei Gao, "Strongly Imposing the Free
   Surface Boundary Condition for Wave Equations with Finite Difference Operators",
   arXiv:2209.00713, https://arxiv.org/abs/2209.00713, DOI: https://doi.org/10.1137/22m1519572.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousOn
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous 2D Acoustic and Elastic Wave Systems and Free-Surface Energy Conservation

This module formalizes in Lean under standard Lean axioms the continuous two-dimensional acoustic
and isotropic elastic wave systems in velocity-stress form on $[x_L, x_R] \times [y_L, y_R]$, their
energy functionals, boundary traction flux identities, free-surface energy conservation,
positive-definite fourth-order compliance tensors, and explicit smooth standing-wave and
manufactured solutions.

## Main declarations

* `Papers.arxiv_2209_00713.acousticCompressibility`,
  `Papers.arxiv_2209_00713.IsTwoDimAcousticSolution`,
  `Papers.arxiv_2209_00713.continuousAcousticEnergy2D`: compressibility
  $\beta = 1 / (\rho c^2)$, velocity-stress solution predicate, and mechanical energy for the 2D
  acoustic wave equation.
* `Papers.arxiv_2209_00713.hasDerivAt_continuousAcousticEnergy2D`,
  `Papers.arxiv_2209_00713.continuousAcousticEnergy2D_conserved_of_freeSurface`: boundary flux
  identity and free-surface energy conservation, instantiated on `standingAcousticVx`,
  `standingAcousticVy`, and `standingAcousticSigma` (`continuousAcousticEnergy2D_standingAcoustic`).
* `Papers.arxiv_2209_00713.Compliance2D`, `Papers.arxiv_2209_00713.isotropicCompliance2D`,
  `Papers.arxiv_2209_00713.isotropicCompliance2D_isPosDef`: symmetric fourth-order 2D compliance
  tensor, quadratic form `Compliance2D.quadForm`, positive-definiteness `Compliance2D.IsPosDef`,
  and the 2D isotropic plane-strain compliance tensor for $\mu > 0$, $\lambda + \mu > 0$.
* `Papers.arxiv_2209_00713.stressMat`, `Papers.arxiv_2209_00713.IsTwoDimElasticSolution`,
  `Papers.arxiv_2209_00713.continuousElasticEnergy2D`,
  `Papers.arxiv_2209_00713.hasDerivAt_continuousElasticEnergy2D`,
  `Papers.arxiv_2209_00713.continuousElasticEnergy2D_conserved_of_freeSurface`: 2D elastic wave
  system, boundary traction work integral, and free-surface energy conservation.
* `Papers.arxiv_2209_00713.manufacturedElasticVx`,
  `Papers.arxiv_2209_00713.manufacturedElasticVy`,
  `Papers.arxiv_2209_00713.manufacturedElasticSxx`,
  `Papers.arxiv_2209_00713.manufacturedElasticSxy`,
  `Papers.arxiv_2209_00713.manufacturedElasticSyy`,
  `Papers.arxiv_2209_00713.isTwoDimElasticSolution_manufacturedElastic`,
  `Papers.arxiv_2209_00713.continuousElasticEnergy2D_manufacturedElastic`: smooth 2D elastic
  manufactured solution on $[0, 1]^2$ with conserved energy $2\pi^2 > 0$ for every $\lambda > -1$.

## Source correspondence

* Supplementary Material Section S5: `acousticCompressibility`,
  `IsTwoDimAcousticSolution`, `continuousAcousticEnergy2D`,
  `hasDerivAt_continuousAcousticEnergy2D`, `continuousAcousticEnergy2D_conserved_of_freeSurface`.
* Main text Section 4.1: `Compliance2D`, `isotropicCompliance2D`,
  `isotropicCompliance2D_isPosDef`, `stressMat`, `IsTwoDimElasticSolution`,
  `continuousElasticEnergy2D`, `hasDerivAt_continuousElasticEnergy2D`,
  `continuousElasticEnergy2D_conserved_of_freeSurface`.
* Supplementary Material Section S11:
  `manufacturedElasticK`, `manufacturedElasticW`, `manufacturedElasticSxx`,
  `manufacturedElasticSxy`, `manufacturedElasticSyy`, `manufacturedElasticVx`,
  `manufacturedElasticVy`, `isTwoDimElasticSolution_manufacturedElastic`,
  `manufacturedElastic_freeSurface`, `continuousElasticEnergy2D_manufacturedElastic`.

## Formalization Notes

None in the continuous two-dimensional acoustic and elastic wave systems formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2209_00713

/-! ### Internal Calculus and Parametric Integration Helpers -/

private lemma clamp_mem_Icc {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    max a (min b x) ∈ Set.Icc a b :=
  ⟨le_max_left a (min b x), max_le hab (min_le_left b x)⟩

private lemma clamp_eq_self {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    max a (min b x) = x := by
  rw [min_eq_right hx.2, max_eq_right hx.1]

private lemma hasDerivAt_sq_fun {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (f s) ^ 2) (2 * f t * f') t := by
  convert hf.mul hf using 1
  · ext s; exact sq (f s)
  · ring

private lemma hasDerivAt_sin_mul (a x : ℝ) :
    HasDerivAt (fun ξ ↦ Real.sin (a * ξ)) (a * Real.cos (a * x)) x := by
  convert (Real.hasDerivAt_sin (a * x)).comp x ((hasDerivAt_id x).const_mul a) using 1
  · rfl
  · ring

private lemma hasDerivAt_cos_mul (a x : ℝ) :
    HasDerivAt (fun ξ ↦ Real.cos (a * ξ)) (-a * Real.sin (a * x)) x := by
  convert (Real.hasDerivAt_cos (a * x)).comp x ((hasDerivAt_id x).const_mul a) using 1
  · rfl
  · ring

private lemma hasDerivAt_fin2_sum {f : Fin 2 → ℝ → ℝ} {f' : Fin 2 → ℝ} {t : ℝ}
    (hf : ∀ i, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun s ↦ ∑ i : Fin 2, f i s) (∑ i : Fin 2, f' i) t := by
  simp only [Fin.sum_univ_two]
  exact (hf 0).add (hf 1)

private lemma continuousOn_fin2_sum {α : Type*} [TopologicalSpace α]
    {f : Fin 2 → α → ℝ} {s : Set α} (hf : ∀ i, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i : Fin 2, f i x) s := by
  simp only [Fin.sum_univ_two]
  exact (hf 0).add (hf 1)

private lemma intervalIntegral_eq_zero_of_forall_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Set.Icc a b, f x = 0) : (∫ x in a..b, f x) = 0 := by
  have hcongr : Set.EqOn f (fun _ ↦ 0) (Set.uIcc a b) := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact hf x hx
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]

private lemma hasDerivAt_intervalIntegral_of_continuous
    {g g' : ℝ → ℝ → ℝ} {a b t₀ : ℝ}
    (hg : Continuous g.uncurry) (hg' : Continuous g'.uncurry)
    (hderiv : ∀ τ x, HasDerivAt (fun s ↦ g s x) (g' τ x) τ) :
    HasDerivAt (fun τ ↦ ∫ x in a..b, g τ x) (∫ x in a..b, g' t₀ x) t₀ := by
  let s : Set ℝ := Set.Icc (t₀ - 1) (t₀ + 1)
  have hs_nhds : s ∈ nhds t₀ := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_uIcc (a := a) (b := b)))
    |>.exists_bound_of_continuousOn hg'.continuousOn
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ ↦ M) hs_nhds
    (Filter.Eventually.of_forall fun τ ↦
      (hg.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b)
    ((hg'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (MeasureTheory.ae_of_all _ fun x hx τ hτ ↦
      hM (τ, x) ⟨hτ, Set.uIoc_subset_uIcc hx⟩)
    intervalIntegrable_const
    (MeasureTheory.ae_of_all _ fun x _ τ _ ↦ hderiv τ x)).2

private lemma double_integral_clamp_eq {H : ℝ → ℝ → ℝ} {xL xR yL yR : ℝ}
    (hx : xL ≤ xR) (hy : yL ≤ yR) :
    (∫ x in xL..xR, ∫ y in yL..yR, H (max xL (min xR x)) (max yL (min yR y))) =
      (∫ x in xL..xR, ∫ y in yL..yR, H x y) := by
  refine intervalIntegral.integral_congr fun x hx_mem ↦ ?_
  rw [Set.uIcc_of_le hx] at hx_mem
  refine intervalIntegral.integral_congr fun y hy_mem ↦ ?_
  rw [Set.uIcc_of_le hy] at hy_mem
  rw [clamp_eq_self hx_mem, clamp_eq_self hy_mem]

private lemma hasDerivAt_double_intervalIntegral
    {F F' : ℝ → ℝ → ℝ → ℝ} {xL xR yL yR t₀ : ℝ}
    (hx : xL ≤ xR) (hy : yL ≤ yR)
    (hF : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2)
      (Set.univ ×ˢ (Set.Icc xL xR ×ˢ Set.Icc yL yR)))
    (hF' : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ F' p.1 p.2.1 p.2.2)
      (Set.univ ×ˢ (Set.Icc xL xR ×ˢ Set.Icc yL yR)))
    (hderiv : ∀ τ, ∀ x ∈ Set.Icc xL xR, ∀ y ∈ Set.Icc yL yR,
      HasDerivAt (fun s ↦ F s x y) (F' τ x y) τ) :
    HasDerivAt (fun τ ↦ ∫ x in xL..xR, ∫ y in yL..yR, F τ x y)
      (∫ x in xL..xR, ∫ y in yL..yR, F' t₀ x y) t₀ := by
  let cX : ℝ → ℝ := fun x ↦ max xL (min xR x)
  let cY : ℝ → ℝ := fun y ↦ max yL (min yR y)
  have hcX : Continuous cX := continuous_const.max (continuous_const.min continuous_id)
  have hcY : Continuous cY := continuous_const.max (continuous_const.min continuous_id)
  let Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p ↦ (p.1, cX p.2.1, cY p.2.2)
  have hΦ : Continuous Φ :=
    continuous_fst.prodMk ((hcX.comp (continuous_fst.comp continuous_snd)).prodMk
      (hcY.comp (continuous_snd.comp continuous_snd)))
  have hΦ_maps : Set.MapsTo Φ Set.univ (Set.univ ×ˢ (Set.Icc xL xR ×ˢ Set.Icc yL yR)) :=
    fun p _ ↦ ⟨trivial, clamp_mem_Icc hx p.2.1, clamp_mem_Icc hy p.2.2⟩
  let Fe : ℝ → ℝ → ℝ → ℝ := fun τ x y ↦ F τ (cX x) (cY y)
  let F'e : ℝ → ℝ → ℝ → ℝ := fun τ x y ↦ F' τ (cX x) (cY y)
  have hFe : Continuous (fun p : ℝ × ℝ × ℝ ↦ Fe p.1 p.2.1 p.2.2) :=
    continuousOn_univ.mp (hF.comp hΦ.continuousOn hΦ_maps)
  have hF'e : Continuous (fun p : ℝ × ℝ × ℝ ↦ F'e p.1 p.2.1 p.2.2) :=
    continuousOn_univ.mp (hF'.comp hΦ.continuousOn hΦ_maps)
  let G : ℝ → ℝ → ℝ := fun τ x ↦ ∫ y in yL..yR, Fe τ x y
  let G' : ℝ → ℝ → ℝ := fun τ x ↦ ∫ y in yL..yR, F'e τ x y
  have hG : Continuous G.uncurry := by
    have h1 : Continuous (Function.uncurry fun (p : ℝ × ℝ) (y : ℝ) ↦ Fe p.1 p.2 y) :=
      hFe.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h1 yL yR
  have hG' : Continuous G'.uncurry := by
    have h1 : Continuous (Function.uncurry fun (p : ℝ × ℝ) (y : ℝ) ↦ F'e p.1 p.2 y) :=
      hF'e.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h1 yL yR
  have hG_deriv : ∀ τ x, HasDerivAt (fun s ↦ G s x) (G' τ x) τ := by
    intro τ x
    have hFe_x : Continuous (Function.uncurry fun s y ↦ Fe s x y) :=
      hFe.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
    have hF'e_x : Continuous (Function.uncurry fun s y ↦ F'e s x y) :=
      hF'e.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
    exact hasDerivAt_intervalIntegral_of_continuous hFe_x hF'e_x
      (fun s y ↦ hderiv s (cX x) (clamp_mem_Icc hx x) (cY y) (clamp_mem_Icc hy y))
  have h_outer := hasDerivAt_intervalIntegral_of_continuous hG hG' hG_deriv (a := xL) (b := xR)
    (t₀ := t₀)
  have h1 : (fun τ ↦ ∫ x in xL..xR, G τ x) =
      (fun τ ↦ ∫ x in xL..xR, ∫ y in yL..yR, F τ x y) :=
    funext fun τ ↦ double_integral_clamp_eq (H := F τ) hx hy
  have h2 : (∫ x in xL..xR, G' t₀ x) = (∫ x in xL..xR, ∫ y in yL..yR, F' t₀ x y) :=
    double_integral_clamp_eq (H := F' t₀) hx hy
  rwa [h1, h2] at h_outer

private noncomputable def pderivX (u : ℝ → ℝ → ℝ → ℝ) (t x y : ℝ) : ℝ :=
  fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ u p.1 p.2.1 p.2.2) (t, x, y) (0, 1, 0)

private noncomputable def pderivY (u : ℝ → ℝ → ℝ → ℝ) (t x y : ℝ) : ℝ :=
  fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ u p.1 p.2.1 p.2.2) (t, x, y) (0, 0, 1)

private lemma hasDerivAt_pderivX {u : ℝ → ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ u p.1 p.2.1 p.2.2)) (t x y : ℝ) :
    HasDerivAt (fun ξ ↦ u t ξ y) (pderivX u t x y) x := by
  have h2 : HasDerivAt (fun ξ : ℝ ↦ (t, ξ, y)) (0, 1, 0) x :=
    (hasDerivAt_const x t).prodMk ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
  exact ((hu.differentiable one_ne_zero (t, x, y)).hasFDerivAt).comp_hasDerivAt x h2

private lemma hasDerivAt_pderivY {u : ℝ → ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ u p.1 p.2.1 p.2.2)) (t x y : ℝ) :
    HasDerivAt (fun η ↦ u t x η) (pderivY u t x y) y := by
  have h2 : HasDerivAt (fun η : ℝ ↦ (t, x, η)) (0, 0, 1) y :=
    (hasDerivAt_const y t).prodMk ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
  exact ((hu.differentiable one_ne_zero (t, x, y)).hasFDerivAt).comp_hasDerivAt y h2

private lemma continuous_pderivX {u : ℝ → ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ u p.1 p.2.1 p.2.2)) :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ pderivX u p.1 p.2.1 p.2.2) :=
  (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ), (0 : ℝ))).continuous.comp
    (hu.continuous_fderiv one_ne_zero)

private lemma continuous_pderivY {u : ℝ → ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ u p.1 p.2.1 p.2.2)) :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ pderivY u p.1 p.2.1 p.2.2) :=
  (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (0 : ℝ), (1 : ℝ))).continuous.comp
    (hu.continuous_fderiv one_ne_zero)

private lemma double_integral_div2D
    {P Q Px Qy : ℝ → ℝ → ℝ} {xL xR yL yR : ℝ}
    (hPx_cont : Continuous Px.uncurry) (hQy_cont : Continuous Qy.uncurry)
    (hP_deriv : ∀ x y, HasDerivAt (fun ξ ↦ P ξ y) (Px x y) x)
    (hQ_deriv : ∀ x y, HasDerivAt (fun η ↦ Q x η) (Qy x y) y) :
    (∫ x in xL..xR, ∫ y in yL..yR, (Px x y + Qy x y)) =
      (∫ y in yL..yR, (P xR y - P xL y)) + (∫ x in xL..xR, (Q x yR - Q x yL)) := by
  have hPx_int_y : ∀ x, IntervalIntegrable (fun y ↦ Px x y) MeasureTheory.volume yL yR :=
    fun x ↦ (hPx_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable yL yR
  have hQy_int_y : ∀ x, IntervalIntegrable (fun y ↦ Qy x y) MeasureTheory.volume yL yR :=
    fun x ↦ (hQy_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable yL yR
  simp_rw [fun x ↦ intervalIntegral.integral_add (hPx_int_y x) (hQy_int_y x)]
  have h_int1 : IntervalIntegrable (fun x ↦ ∫ y in yL..yR, Px x y) MeasureTheory.volume xL xR :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hPx_cont yL yR).intervalIntegrable xL xR
  have h_int2 : IntervalIntegrable (fun x ↦ ∫ y in yL..yR, Qy x y) MeasureTheory.volume xL xR :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hQy_cont yL yR).intervalIntegrable xL xR
  rw [intervalIntegral.integral_add h_int1 h_int2]
  have hPx_prod : MeasureTheory.IntegrableOn Px.uncurry (Set.uIoc xL xR ×ˢ Set.uIoc yL yR) :=
    (hPx_cont.continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  rw [MeasureTheory.intervalIntegral_intervalIntegral_swap hPx_prod]
  have h_ftc_x : ∀ y, (∫ x in xL..xR, Px x y) = P xR y - P xL y := fun y ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hP_deriv x y)
      ((hPx_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable xL xR)
  have h_ftc_y : ∀ x, (∫ y in yL..yR, Qy x y) = Q x yR - Q x yL := fun x ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hQ_deriv x y) (hQy_int_y x)
  simp_rw [h_ftc_x, h_ftc_y]

private lemma integral_sin_sq_two_pi :
    (∫ x in (0 : ℝ)..1, (Real.sin (2 * Real.pi * x)) ^ 2) = 1 / 2 := by
  let F : ℝ → ℝ := fun x ↦ x / 2 - Real.sin (4 * Real.pi * x) / (8 * Real.pi)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((Real.sin (2 * Real.pi * x)) ^ 2) x := by
    intro x _
    have hsub := ((hasDerivAt_id x).div_const 2).sub
      ((hasDerivAt_sin_mul (4 * Real.pi) x).div_const (8 * Real.pi))
    have hval : (1 : ℝ) / 2 - 4 * Real.pi * Real.cos (4 * Real.pi * x) / (8 * Real.pi) =
        (Real.sin (2 * Real.pi * x)) ^ 2 := by
      have hcos : Real.cos (4 * Real.pi * x) = 1 - 2 * (Real.sin (2 * Real.pi * x)) ^ 2 := by
        have h2 : (4 * Real.pi * x : ℝ) = 2 * (2 * Real.pi * x) := by ring
        rw [h2, Real.cos_two_mul, Real.cos_sq']; ring
      rw [hcos]; field_simp [Real.pi_ne_zero]; ring
    rwa [hval] at hsub
  have hint : IntervalIntegrable (fun x ↦ (Real.sin (2 * Real.pi * x)) ^ 2)
      MeasureTheory.volume 0 1 :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hsin4 : Real.sin (4 * Real.pi) = 0 := by
    convert Real.sin_nat_mul_pi 4 using 2
  simp [F, hsin4]

private lemma integral_cos_sq_two_pi :
    (∫ x in (0 : ℝ)..1, (Real.cos (2 * Real.pi * x)) ^ 2) = 1 / 2 := by
  have hcongr : (fun x : ℝ ↦ (Real.cos (2 * Real.pi * x)) ^ 2) =
      (fun x : ℝ ↦ 1 - (Real.sin (2 * Real.pi * x)) ^ 2) :=
    funext fun x ↦ Real.cos_sq' (2 * Real.pi * x)
  have hint : IntervalIntegrable (fun x ↦ (Real.sin (2 * Real.pi * x)) ^ 2)
      MeasureTheory.volume 0 1 :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable 0 1
  rw [hcongr, intervalIntegral.integral_sub intervalIntegrable_const hint,
    intervalIntegral.integral_const, integral_sin_sq_two_pi]
  norm_num

private lemma integral_standing_kinetic_slice (C x : ℝ) :
    (∫ y in (0 : ℝ)..1,
      (C * (Real.cos (2 * Real.pi * x)) ^ 2 * (Real.sin (2 * Real.pi * y)) ^ 2 +
        C * (Real.sin (2 * Real.pi * x)) ^ 2 * (Real.cos (2 * Real.pi * y)) ^ 2)) = C / 2 := by
  have hs : IntervalIntegrable (fun y : ℝ ↦ (Real.sin (2 * Real.pi * y)) ^ 2)
      MeasureTheory.volume 0 1 :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable 0 1
  have hc : IntervalIntegrable (fun y : ℝ ↦ (Real.cos (2 * Real.pi * y)) ^ 2)
      MeasureTheory.volume 0 1 :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (hs.const_mul _) (hc.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sin_sq_two_pi, integral_cos_sq_two_pi]
  have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * x)
  calc C * (Real.cos (2 * Real.pi * x)) ^ 2 * (1 / 2) +
        C * (Real.sin (2 * Real.pi * x)) ^ 2 * (1 / 2)
      = (C / 2) * ((Real.sin (2 * Real.pi * x)) ^ 2 + (Real.cos (2 * Real.pi * x)) ^ 2) := by ring
    _ = C / 2 := by rw [hsc, mul_one]

/-! ### Continuous 2D Acoustic Wave System and Energy Conservation -/

/-- Compressibility $\beta(x, y) = 1 / (\rho(x, y) c(x, y)^2)$ of a two-dimensional acoustic
medium with density $\rho$ and wave speed $c$. -/
noncomputable def acousticCompressibility (ρ c : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  1 / (ρ x y * (c x y) ^ 2)

/-- Definitional unfolding of `acousticCompressibility`. -/
theorem acousticCompressibility_def (ρ c : ℝ → ℝ → ℝ) :
    acousticCompressibility ρ c = fun x y ↦ 1 / (ρ x y * (c x y) ^ 2) :=
  rfl

/-- Pointwise evaluation of `acousticCompressibility`. -/
@[simp, grind =]
theorem acousticCompressibility_apply (ρ c : ℝ → ℝ → ℝ) (x y : ℝ) :
    acousticCompressibility ρ c x y = 1 / (ρ x y * (c x y) ^ 2) :=
  rfl

/-- Physical positivity of `acousticCompressibility` when density is positive and wave speed is
nonzero. -/
theorem acousticCompressibility_pos {ρ c : ℝ → ℝ → ℝ} {x y : ℝ}
    (hρ : 0 < ρ x y) (hc : c x y ≠ 0) :
    0 < acousticCompressibility ρ c x y := by
  rw [acousticCompressibility_apply]
  have hc2 : 0 < (c x y) ^ 2 := sq_pos_of_ne_zero hc
  positivity

/-- Classical velocity-stress solution predicate for the two-dimensional acoustic wave system
$\rho \partial_t v_x = \partial_x \sigma$, $\rho \partial_t v_y = \partial_y \sigma$, and
$\beta \partial_t \sigma = \partial_x v_x + \partial_y v_y$ on $[x_L, x_R] \times [y_L, y_R]$,
where $\sigma$ denotes the negative of acoustic pressure. -/
def IsTwoDimAcousticSolution (ρ β : ℝ → ℝ → ℝ) (vx vy σ : ℝ → ℝ → ℝ → ℝ)
    (xL xR yL yR : ℝ) : Prop :=
  ∀ t : ℝ, ∀ x ∈ Set.Icc xL xR, ∀ y ∈ Set.Icc yL yR,
    0 < ρ x y ∧ 0 < β x y ∧
      ∃ vxt vyt σt σx σy vxx vyy : ℝ,
        (HasDerivAt (fun τ ↦ vx τ x y) vxt t ∧
          HasDerivAt (fun ξ ↦ σ t ξ y) σx x ∧ ρ x y * vxt = σx) ∧
        (HasDerivAt (fun τ ↦ vy τ x y) vyt t ∧
          HasDerivAt (fun η ↦ σ t x η) σy y ∧ ρ x y * vyt = σy) ∧
        (HasDerivAt (fun τ ↦ σ τ x y) σt t ∧
          HasDerivAt (fun ξ ↦ vx t ξ y) vxx x ∧
          HasDerivAt (fun η ↦ vy t x η) vyy y ∧ β x y * σt = vxx + vyy)

/-- Definitional unfolding of `IsTwoDimAcousticSolution`. -/
@[grind =]
theorem isTwoDimAcousticSolution_iff (ρ β : ℝ → ℝ → ℝ) (vx vy σ : ℝ → ℝ → ℝ → ℝ)
    (xL xR yL yR : ℝ) :
    IsTwoDimAcousticSolution ρ β vx vy σ xL xR yL yR ↔
      ∀ t : ℝ, ∀ x ∈ Set.Icc xL xR, ∀ y ∈ Set.Icc yL yR,
        0 < ρ x y ∧ 0 < β x y ∧
          ∃ vxt vyt σt σx σy vxx vyy : ℝ,
            (HasDerivAt (fun τ ↦ vx τ x y) vxt t ∧
              HasDerivAt (fun ξ ↦ σ t ξ y) σx x ∧ ρ x y * vxt = σx) ∧
            (HasDerivAt (fun τ ↦ vy τ x y) vyt t ∧
              HasDerivAt (fun η ↦ σ t x η) σy y ∧ ρ x y * vyt = σy) ∧
            (HasDerivAt (fun τ ↦ σ τ x y) σt t ∧
              HasDerivAt (fun ξ ↦ vx t ξ y) vxx x ∧
              HasDerivAt (fun η ↦ vy t x η) vyy y ∧ β x y * σt = vxx + vyy) :=
  Iff.rfl

/-- Continuous mechanical energy of a two-dimensional acoustic wave field $(v_x, v_y, \sigma)$ on
$[x_L, x_R] \times [y_L, y_R]$. -/
noncomputable def continuousAcousticEnergy2D (ρ β : ℝ → ℝ → ℝ) (xL xR yL yR : ℝ)
    (vx vy σ : ℝ → ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (∫ x in xL..xR, ∫ y in yL..yR,
      (ρ x y * ((vx x y) ^ 2 + (vy x y) ^ 2) + β x y * (σ x y) ^ 2))

/-- Definitional unfolding of `continuousAcousticEnergy2D`. -/
theorem continuousAcousticEnergy2D_def (ρ β : ℝ → ℝ → ℝ) (xL xR yL yR : ℝ)
    (vx vy σ : ℝ → ℝ → ℝ) :
    continuousAcousticEnergy2D ρ β xL xR yL yR vx vy σ =
      (1 / 2 : ℝ) *
        (∫ x in xL..xR, ∫ y in yL..yR,
          (ρ x y * ((vx x y) ^ 2 + (vy x y) ^ 2) + β x y * (σ x y) ^ 2)) :=
  rfl

/-- Nonnegativity of `continuousAcousticEnergy2D` when $x_L \le x_R$, $y_L \le y_R$, and the
medium parameters $\rho, \beta$ are nonnegative on $[x_L, x_R] \times [y_L, y_R]$. -/
theorem continuousAcousticEnergy2D_nonneg {ρ β : ℝ → ℝ → ℝ} {xL xR yL yR : ℝ}
    (hx : xL ≤ xR) (hy : yL ≤ yR)
    (hρ : ∀ x ∈ Set.Icc xL xR, ∀ y ∈ Set.Icc yL yR, 0 ≤ ρ x y)
    (hβ : ∀ x ∈ Set.Icc xL xR, ∀ y ∈ Set.Icc yL yR, 0 ≤ β x y)
    (vx vy σ : ℝ → ℝ → ℝ) :
    0 ≤ continuousAcousticEnergy2D ρ β xL xR yL yR vx vy σ := by
  rw [continuousAcousticEnergy2D_def]
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hx fun x hx_mem ↦
    intervalIntegral.integral_nonneg hy fun y hy_mem ↦ ?_)
  have h1 := hρ x hx_mem y hy_mem
  have h2 := hβ x hx_mem y hy_mem
  positivity

/-- Boundary-flux time-derivative identity for the continuous two-dimensional acoustic energy:
differentiating `continuousAcousticEnergy2D` along a classical $C^1$ solution yields the boundary
normal-flux integral across the four edges of $[x_L, x_R] \times [y_L, y_R]$. -/
theorem hasDerivAt_continuousAcousticEnergy2D
    {ρ β : ℝ → ℝ → ℝ} {vx vy σ : ℝ → ℝ → ℝ → ℝ} {xL xR yL yR : ℝ}
    (hx : xL ≤ xR) (hy : yL ≤ yR)
    (hρ : ContinuousOn (Function.uncurry ρ) (Set.Icc xL xR ×ˢ Set.Icc yL yR))
    (hβ : ContinuousOn (Function.uncurry β) (Set.Icc xL xR ×ˢ Set.Icc yL yR))
    (hvx : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ vx p.1 p.2.1 p.2.2))
    (hvy : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ vy p.1 p.2.1 p.2.2))
    (hσ : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ σ p.1 p.2.1 p.2.2))
    (hsol : IsTwoDimAcousticSolution ρ β vx vy σ xL xR yL yR) (t : ℝ) :
    HasDerivAt
      (fun τ ↦ continuousAcousticEnergy2D ρ β xL xR yL yR (vx τ) (vy τ) (σ τ))
      ((∫ y in yL..yR, (σ t xR y * vx t xR y - σ t xL y * vx t xL y)) +
        (∫ x in xL..xR, (σ t x yR * vy t x yR - σ t x yL * vy t x yL))) t := by
  let F : ℝ → ℝ → ℝ → ℝ := fun τ x y ↦
    ρ x y * ((vx τ x y) ^ 2 + (vy τ x y) ^ 2) + β x y * (σ τ x y) ^ 2
  let Px : ℝ → ℝ → ℝ → ℝ := fun τ x y ↦
    pderivX σ τ x y * vx τ x y + σ τ x y * pderivX vx τ x y
  let Qy : ℝ → ℝ → ℝ → ℝ := fun τ x y ↦
    pderivY σ τ x y * vy τ x y + σ τ x y * pderivY vy τ x y
  let F' : ℝ → ℝ → ℝ → ℝ := fun τ x y ↦ 2 * (Px τ x y + Qy τ x y)
  have hρ_3d : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ ρ p.2.1 p.2.2)
      (Set.univ ×ˢ (Set.Icc xL xR ×ˢ Set.Icc yL yR)) :=
    hρ.comp continuous_snd.continuousOn (fun _ hp ↦ hp.2)
  have hβ_3d : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ β p.2.1 p.2.2)
      (Set.univ ×ˢ (Set.Icc xL xR ×ˢ Set.Icc yL yR)) :=
    hβ.comp continuous_snd.continuousOn (fun _ hp ↦ hp.2)
  have hF_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2)
      (Set.univ ×ˢ (Set.Icc xL xR ×ˢ Set.Icc yL yR)) :=
    (hρ_3d.mul (((hvx.continuous.pow 2).add (hvy.continuous.pow 2)).continuousOn)).add
      (hβ_3d.mul ((hσ.continuous.pow 2).continuousOn))
  have hPx_cont : Continuous (fun p : ℝ × ℝ × ℝ ↦ Px p.1 p.2.1 p.2.2) :=
    ((continuous_pderivX hσ).mul hvx.continuous).add (hσ.continuous.mul (continuous_pderivX hvx))
  have hQy_cont : Continuous (fun p : ℝ × ℝ × ℝ ↦ Qy p.1 p.2.1 p.2.2) :=
    ((continuous_pderivY hσ).mul hvy.continuous).add (hσ.continuous.mul (continuous_pderivY hvy))
  have hF'_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ F' p.1 p.2.1 p.2.2)
      (Set.univ ×ˢ (Set.Icc xL xR ×ˢ Set.Icc yL yR)) :=
    (continuous_const.mul (hPx_cont.add hQy_cont)).continuousOn
  have hF_deriv : ∀ τ, ∀ x ∈ Set.Icc xL xR, ∀ y ∈ Set.Icc yL yR,
      HasDerivAt (fun s ↦ F s x y) (F' τ x y) τ := by
    intro τ x hx_mem y hy_mem
    obtain ⟨_, _, vxt, vyt, σt, σx, σy, vxx, vyy,
      ⟨hvxt, hσx, heq_vx⟩, ⟨hvyt, hσy, heq_vy⟩, ⟨hσt, hvxx, hvyy, heq_σ⟩⟩ :=
      hsol τ x hx_mem y hy_mem
    have hσx_eq := hσx.unique (hasDerivAt_pderivX hσ τ x y)
    have hσy_eq := hσy.unique (hasDerivAt_pderivY hσ τ x y)
    have hvxx_eq := hvxx.unique (hasDerivAt_pderivX hvx τ x y)
    have hvyy_eq := hvyy.unique (hasDerivAt_pderivY hvy τ x y)
    have hd := (((hasDerivAt_sq_fun hvxt).add (hasDerivAt_sq_fun hvyt)).const_mul (ρ x y)).add
      ((hasDerivAt_sq_fun hσt).const_mul (β x y))
    have hval : ρ x y * (2 * vx τ x y * vxt + 2 * vy τ x y * vyt) +
        β x y * (2 * σ τ x y * σt) = F' τ x y := by
      calc ρ x y * (2 * vx τ x y * vxt + 2 * vy τ x y * vyt) + β x y * (2 * σ τ x y * σt)
          = 2 * (vx τ x y * (ρ x y * vxt) + vy τ x y * (ρ x y * vyt) +
              σ τ x y * (β x y * σt)) := by ring
        _ = 2 * (vx τ x y * σx + vy τ x y * σy + σ τ x y * (vxx + vyy)) := by
            rw [heq_vx, heq_vy, heq_σ]
        _ = F' τ x y := by simp only [F', Px, Qy, hσx_eq, hσy_eq, hvxx_eq, hvyy_eq]; ring
    rwa [hval] at hd
  have h_leib := (hasDerivAt_double_intervalIntegral hx hy hF_cont hF'_cont hF_deriv
    (t₀ := t)).const_mul (1 / 2 : ℝ)
  have h_flux : (1 / 2 : ℝ) * (∫ x in xL..xR, ∫ y in yL..yR, F' t x y) =
      (∫ y in yL..yR, (σ t xR y * vx t xR y - σ t xL y * vx t xL y)) +
        (∫ x in xL..xR, (σ t x yR * vy t x yR - σ t x yL * vy t x yL)) := by
    simp only [F']
    simp_rw [intervalIntegral.integral_const_mul]
    rw [show (1 / 2 : ℝ) * (2 * ∫ x in xL..xR, ∫ y in yL..yR, (Px t x y + Qy t x y)) =
        ∫ x in xL..xR, ∫ y in yL..yR, (Px t x y + Qy t x y) by ring]
    have hPx_t : Continuous (Function.uncurry (Px t)) :=
      hPx_cont.comp (continuous_const.prodMk continuous_id)
    have hQy_t : Continuous (Function.uncurry (Qy t)) :=
      hQy_cont.comp (continuous_const.prodMk continuous_id)
    exact double_integral_div2D hPx_t hQy_t
      (fun x y ↦ (hasDerivAt_pderivX hσ t x y).mul (hasDerivAt_pderivX hvx t x y))
      (fun x y ↦ (hasDerivAt_pderivY hσ t x y).mul (hasDerivAt_pderivY hvy t x y))
  rwa [h_flux] at h_leib

/-- Exact conservation of the continuous two-dimensional acoustic energy under homogeneous
free-surface boundary conditions ($\sigma = 0$ on all four boundary sides $x = x_L$, $x = x_R$,
$y = y_L$, and $y = y_R$). -/
theorem continuousAcousticEnergy2D_conserved_of_freeSurface
    {ρ β : ℝ → ℝ → ℝ} {vx vy σ : ℝ → ℝ → ℝ → ℝ} {xL xR yL yR : ℝ}
    (hx : xL ≤ xR) (hy : yL ≤ yR)
    (hρ : ContinuousOn (Function.uncurry ρ) (Set.Icc xL xR ×ˢ Set.Icc yL yR))
    (hβ : ContinuousOn (Function.uncurry β) (Set.Icc xL xR ×ˢ Set.Icc yL yR))
    (hvx : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ vx p.1 p.2.1 p.2.2))
    (hvy : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ vy p.1 p.2.1 p.2.2))
    (hσ : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ σ p.1 p.2.1 p.2.2))
    (hsol : IsTwoDimAcousticSolution ρ β vx vy σ xL xR yL yR)
    (hbc_x : ∀ t : ℝ, ∀ y ∈ Set.Icc yL yR, σ t xL y = 0 ∧ σ t xR y = 0)
    (hbc_y : ∀ t : ℝ, ∀ x ∈ Set.Icc xL xR, σ t x yL = 0 ∧ σ t x yR = 0) :
    (∀ t : ℝ, HasDerivAt
      (fun τ ↦ continuousAcousticEnergy2D ρ β xL xR yL yR (vx τ) (vy τ) (σ τ)) 0 t) ∧
      ∀ t₁ t₂ : ℝ,
        continuousAcousticEnergy2D ρ β xL xR yL yR (vx t₁) (vy t₁) (σ t₁) =
          continuousAcousticEnergy2D ρ β xL xR yL yR (vx t₂) (vy t₂) (σ t₂) := by
  have hzero : ∀ t : ℝ, HasDerivAt
      (fun τ ↦ continuousAcousticEnergy2D ρ β xL xR yL yR (vx τ) (vy τ) (σ τ)) 0 t := by
    intro t
    have hd := hasDerivAt_continuousAcousticEnergy2D hx hy hρ hβ hvx hvy hσ hsol t
    have hy0 := intervalIntegral_eq_zero_of_forall_Icc hy
      (f := fun y ↦ σ t xR y * vx t xR y - σ t xL y * vx t xL y)
      (fun y hy_mem ↦ by obtain ⟨hL, hR⟩ := hbc_x t y hy_mem; simp [hL, hR])
    have hx0 := intervalIntegral_eq_zero_of_forall_Icc hx
      (f := fun x ↦ σ t x yR * vy t x yR - σ t x yL * vy t x yL)
      (fun x hx_mem ↦ by obtain ⟨hL, hR⟩ := hbc_y t x hx_mem; simp [hL, hR])
    rwa [hy0, hx0, add_zero] at hd
  exact ⟨hzero, fun t₁ t₂ ↦ is_const_of_deriv_eq_zero
    (fun τ ↦ (hzero τ).differentiableAt) (fun τ ↦ (hzero τ).deriv) t₁ t₂⟩

/-- Negative pressure field $\sigma(t, x, y) = \sin(2\pi x) \sin(2\pi y) \sin(2\sqrt{2}\pi t)$ of
the standing-wave solution for the 2D acoustic wave equation on $[0, 1]^2$. -/
noncomputable def standingAcousticSigma (t x y : ℝ) : ℝ :=
  Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * y) * Real.sin (2 * Real.sqrt 2 * Real.pi * t)

/-- Horizontal velocity $v_x(t, x, y)$ paired with `standingAcousticSigma` on $[0, 1]^2$. -/
noncomputable def standingAcousticVx (t x y : ℝ) : ℝ :=
  -(Real.sqrt 2 / 2) * Real.cos (2 * Real.pi * x) * Real.sin (2 * Real.pi * y) *
    Real.cos (2 * Real.sqrt 2 * Real.pi * t)

/-- Vertical velocity $v_y(t, x, y)$ paired with `standingAcousticSigma` on $[0, 1]^2$. -/
noncomputable def standingAcousticVy (t x y : ℝ) : ℝ :=
  -(Real.sqrt 2 / 2) * Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * y) *
    Real.cos (2 * Real.sqrt 2 * Real.pi * t)

/-- Pointwise unfolding of `standingAcousticSigma`. -/
@[simp, grind =]
theorem standingAcousticSigma_apply (t x y : ℝ) :
    standingAcousticSigma t x y = Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * y) *
      Real.sin (2 * Real.sqrt 2 * Real.pi * t) := rfl

/-- Pointwise unfolding of `standingAcousticVx`. -/
@[simp, grind =]
theorem standingAcousticVx_apply (t x y : ℝ) :
    standingAcousticVx t x y = -(Real.sqrt 2 / 2) * Real.cos (2 * Real.pi * x) *
      Real.sin (2 * Real.pi * y) * Real.cos (2 * Real.sqrt 2 * Real.pi * t) := rfl

/-- Pointwise unfolding of `standingAcousticVy`. -/
@[simp, grind =]
theorem standingAcousticVy_apply (t x y : ℝ) :
    standingAcousticVy t x y = -(Real.sqrt 2 / 2) * Real.sin (2 * Real.pi * x) *
      Real.cos (2 * Real.pi * y) * Real.cos (2 * Real.sqrt 2 * Real.pi * t) := rfl

/-- The standing-wave triple `(standingAcousticVx, standingAcousticVy, standingAcousticSigma)` is a
classical solution of the 2D acoustic wave equation on $[0, 1]^2$ with $\rho = 1$ and $c = 1$. -/
theorem isTwoDimAcousticSolution_standingAcoustic :
    IsTwoDimAcousticSolution (fun _ _ ↦ 1) (acousticCompressibility (fun _ _ ↦ 1) (fun _ _ ↦ 1))
      standingAcousticVx standingAcousticVy standingAcousticSigma 0 1 0 1 := by
  intro t x _ y _
  have hβ1 : acousticCompressibility (fun _ _ ↦ 1) (fun _ _ ↦ 1) x y = 1 := by norm_num
  rw [hβ1]
  refine ⟨zero_lt_one, zero_lt_one, ?_⟩
  let wt : ℝ := 2 * Real.sqrt 2 * Real.pi
  let kx : ℝ := 2 * Real.pi
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by positivity)
  have hvxt := (hasDerivAt_cos_mul wt t).const_mul
    (-(Real.sqrt 2 / 2) * Real.cos (kx * x) * Real.sin (kx * y))
  have hvyt := (hasDerivAt_cos_mul wt t).const_mul
    (-(Real.sqrt 2 / 2) * Real.sin (kx * x) * Real.cos (kx * y))
  have hσt := (hasDerivAt_sin_mul wt t).const_mul (Real.sin (kx * x) * Real.sin (kx * y))
  have hσx := ((hasDerivAt_sin_mul kx x).mul_const (Real.sin (kx * y))).mul_const
    (Real.sin (wt * t))
  have hσy := ((hasDerivAt_sin_mul kx y).const_mul (Real.sin (kx * x))).mul_const
    (Real.sin (wt * t))
  have hvxx := (((hasDerivAt_cos_mul kx x).const_mul (-(Real.sqrt 2 / 2))).mul_const
    (Real.sin (kx * y))).mul_const (Real.cos (wt * t))
  have hvyy := ((hasDerivAt_cos_mul kx y).const_mul
    (-(Real.sqrt 2 / 2) * Real.sin (kx * x))).mul_const (Real.cos (wt * t))
  refine ⟨_, _, _, _, _, _, _, ⟨hvxt, hσx, ?_⟩, ⟨hvyt, hσy, ?_⟩, ⟨hσt, hvxx, hvyy, ?_⟩⟩
  · dsimp only [wt, kx]
    calc 1 * (-(Real.sqrt 2 / 2) * Real.cos (2 * Real.pi * x) * Real.sin (2 * Real.pi * y) *
          (-(2 * Real.sqrt 2 * Real.pi) * Real.sin (2 * Real.sqrt 2 * Real.pi * t)))
        = (Real.sqrt 2 * Real.sqrt 2) * Real.pi * Real.cos (2 * Real.pi * x) *
            Real.sin (2 * Real.pi * y) * Real.sin (2 * Real.sqrt 2 * Real.pi * t) := by ring
      _ = 2 * Real.pi * Real.cos (2 * Real.pi * x) * Real.sin (2 * Real.pi * y) *
            Real.sin (2 * Real.sqrt 2 * Real.pi * t) := by rw [hsq2]
  · dsimp only [wt, kx]
    calc 1 * (-(Real.sqrt 2 / 2) * Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * y) *
          (-(2 * Real.sqrt 2 * Real.pi) * Real.sin (2 * Real.sqrt 2 * Real.pi * t)))
        = (Real.sqrt 2 * Real.sqrt 2) * Real.pi * Real.sin (2 * Real.pi * x) *
            Real.cos (2 * Real.pi * y) * Real.sin (2 * Real.sqrt 2 * Real.pi * t) := by ring
      _ = Real.sin (2 * Real.pi * x) * (2 * Real.pi * Real.cos (2 * Real.pi * y)) *
            Real.sin (2 * Real.sqrt 2 * Real.pi * t) := by rw [hsq2]; ring
  · dsimp only [wt, kx]; ring

/-- The acoustic standing wave `standingAcousticSigma` satisfies homogeneous free-surface boundary
conditions on all four sides of $[0, 1]^2$ and takes value $1 \ne 0$ at an interior point. -/
theorem standingAcousticSigma_freeSurface_and_nontrivial :
    (∀ t : ℝ, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      standingAcousticSigma t 0 y = 0 ∧ standingAcousticSigma t 1 y = 0) ∧
    (∀ t : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      standingAcousticSigma t x 0 = 0 ∧ standingAcousticSigma t x 1 = 0) ∧
    standingAcousticSigma (1 / (4 * Real.sqrt 2)) (1 / 4) (1 / 4) = 1 := by
  refine ⟨fun t y _ ↦ ⟨by simp [standingAcousticSigma], by simp [standingAcousticSigma]⟩,
    fun t x _ ↦ ⟨by simp [standingAcousticSigma], by simp [standingAcousticSigma]⟩, ?_⟩
  simp only [standingAcousticSigma]
  have h1 : (2 * Real.pi * (1 / 4 : ℝ)) = Real.pi / 2 := by ring
  have h2 : (2 * Real.sqrt 2 * Real.pi * (1 / (4 * Real.sqrt 2))) = Real.pi / 2 := by
    have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hsq2]; ring
  rw [h1, h2, Real.sin_pi_div_two]; norm_num

/-- Non-vacuity and exact energy evaluation for the 2D acoustic standing wave: all hypotheses of
`continuousAcousticEnergy2D_conserved_of_freeSurface` hold simultaneously, and the conserved
energy equals $1 / 8 > 0$ for all $t \in \mathbb{R}$. -/
theorem continuousAcousticEnergy2D_standingAcoustic (t : ℝ) :
    continuousAcousticEnergy2D (fun _ _ ↦ 1) (acousticCompressibility (fun _ _ ↦ 1) (fun _ _ ↦ 1))
      0 1 0 1 (standingAcousticVx t) (standingAcousticVy t) (standingAcousticSigma t) = 1 / 8 ∧
    0 < continuousAcousticEnergy2D (fun _ _ ↦ 1)
      (acousticCompressibility (fun _ _ ↦ 1) (fun _ _ ↦ 1))
      0 1 0 1 (standingAcousticVx t) (standingAcousticVy t) (standingAcousticSigma t) := by
  have hvx_s : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ standingAcousticVx p.1 p.2.1 p.2.2) := by
    dsimp only [standingAcousticVx]; fun_prop
  have hvy_s : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ standingAcousticVy p.1 p.2.1 p.2.2) := by
    dsimp only [standingAcousticVy]; fun_prop
  have hσ_s : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ standingAcousticSigma p.1 p.2.1 p.2.2) := by
    dsimp only [standingAcousticSigma]; fun_prop
  have hβ_cont : ContinuousOn
      (Function.uncurry (acousticCompressibility (fun _ _ ↦ 1) (fun _ _ ↦ 1)))
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
    have h_eq : Function.uncurry (acousticCompressibility (fun _ _ ↦ 1) (fun _ _ ↦ 1)) =
        fun _ ↦ (1 : ℝ) := by ext ⟨x, y⟩; norm_num [Function.uncurry, acousticCompressibility]
    rw [h_eq]; exact continuousOn_const
  obtain ⟨hbc_x, hbc_y, _⟩ := standingAcousticSigma_freeSurface_and_nontrivial
  have hcons := (continuousAcousticEnergy2D_conserved_of_freeSurface
    (by norm_num) (by norm_num) continuousOn_const hβ_cont
    hvx_s hvy_s hσ_s isTwoDimAcousticSolution_standingAcoustic hbc_x hbc_y).2 t 0
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have h0 : continuousAcousticEnergy2D (fun _ _ ↦ 1)
      (acousticCompressibility (fun _ _ ↦ 1) (fun _ _ ↦ 1))
      0 1 0 1 (standingAcousticVx 0) (standingAcousticVy 0) (standingAcousticSigma 0) = 1 / 8 := by
    rw [continuousAcousticEnergy2D_def]
    have hinner : ∀ x : ℝ, (∫ y in (0 : ℝ)..1,
        ((1 : ℝ) * ((standingAcousticVx 0 x y) ^ 2 + (standingAcousticVy 0 x y) ^ 2) +
          acousticCompressibility (fun _ _ ↦ 1) (fun _ _ ↦ 1) x y *
            (standingAcousticSigma 0 x y) ^ 2)) = 1 / 4 := by
      intro x
      have h_eq : (fun y : ℝ ↦
          (1 : ℝ) * ((standingAcousticVx 0 x y) ^ 2 + (standingAcousticVy 0 x y) ^ 2) +
            acousticCompressibility (fun _ _ ↦ 1) (fun _ _ ↦ 1) x y *
              (standingAcousticSigma 0 x y) ^ 2) =
          (fun y : ℝ ↦ (1 / 2 : ℝ) * (Real.cos (2 * Real.pi * x)) ^ 2 *
              (Real.sin (2 * Real.pi * y)) ^ 2 +
            (1 / 2 : ℝ) * (Real.sin (2 * Real.pi * x)) ^ 2 *
              (Real.cos (2 * Real.pi * y)) ^ 2) := by
        ext y; dsimp only [standingAcousticVx, standingAcousticVy, standingAcousticSigma,
          acousticCompressibility]; rw [mul_zero, Real.cos_zero, Real.sin_zero]
        linear_combination
          ((Real.cos (2 * Real.pi * x)) ^ 2 * (Real.sin (2 * Real.pi * y)) ^ 2 / 4 +
            (Real.sin (2 * Real.pi * x)) ^ 2 * (Real.cos (2 * Real.pi * y)) ^ 2 / 4) * hsq2
      rw [h_eq, integral_standing_kinetic_slice]; norm_num
    simp_rw [hinner, intervalIntegral.integral_const]; norm_num
  rw [hcons, h0]
  exact ⟨rfl, by norm_num⟩

/-! ### Continuous 2D Elastic Wave System and Fourth-Order Compliance Tensor -/

/-- Symmetric fourth-order two-dimensional compliance tensor $s_{ijkl}$ ($i, j, k, l \in \{0, 1\}$)
carrying left minor symmetry $s_{ijkl} = s_{jikl}$, right minor symmetry $s_{ijkl} = s_{ijlk}$,
and major symmetry $s_{ijkl} = s_{klij}$. -/
@[ext]
structure Compliance2D where
  /-- Component values $s_{ijkl}$ indexed over $\{0, 1\}^4$. -/
  val : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ
  /-- Left minor symmetry $s_{ijkl} = s_{jikl}$. -/
  symm_left : ∀ i j k l, val i j k l = val j i k l
  /-- Right minor symmetry $s_{ijkl} = s_{ijlk}$. -/
  symm_right : ∀ i j k l, val i j k l = val i j l k
  /-- Major symmetry $s_{ijkl} = s_{klij}$. -/
  symm_major : ∀ i j k l, val i j k l = val k l i j

/-- Function coercion evaluating a `Compliance2D` tensor on four spatial indices. -/
instance instCoeFunCompliance2D :
    CoeFun Compliance2D (fun _ ↦ Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ) :=
  ⟨Compliance2D.val⟩

/-- Quadratic strain-energy form $\sum_{i,j,k,l \in \{0,1\}} \sigma_{ij} s_{ijkl} \sigma_{kl}$
associated with a 2D compliance tensor `S` and a $2 \times 2$ stress tensor $\sigma$. -/
def Compliance2D.quadForm (S : Compliance2D) (σ : Fin 2 → Fin 2 → ℝ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2, σ i j * S.val i j k l * σ k l

/-- Definitional unfolding of `Compliance2D.quadForm`. -/
theorem Compliance2D.quadForm_def (S : Compliance2D) (σ : Fin 2 → Fin 2 → ℝ) :
    S.quadForm σ =
      ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2, σ i j * S.val i j k l * σ k l :=
  rfl

/-- Evaluating `Compliance2D.quadForm` at the zero stress tensor gives $0$. -/
@[simp, grind =]
theorem Compliance2D.quadForm_zero (S : Compliance2D) :
    S.quadForm (fun _ _ ↦ 0) = 0 := by
  simp [Compliance2D.quadForm]

/-- Positive definiteness of a 2D compliance tensor on the three-dimensional space of nonzero
symmetric $2 \times 2$ stress tensors. -/
def Compliance2D.IsPosDef (S : Compliance2D) : Prop :=
  ∀ σ : Fin 2 → Fin 2 → ℝ, (∀ i j, σ i j = σ j i) → (∃ i j, σ i j ≠ 0) → 0 < S.quadForm σ

/-- Definitional unfolding of `Compliance2D.IsPosDef`. -/
@[grind =]
theorem Compliance2D.isPosDef_iff (S : Compliance2D) :
    S.IsPosDef ↔
      ∀ σ : Fin 2 → Fin 2 → ℝ, (∀ i j, σ i j = σ j i) → (∃ i j, σ i j ≠ 0) →
        0 < S.quadForm σ :=
  Iff.rfl

/-- Nonnegativity of `Compliance2D.quadForm` on every symmetric $2 \times 2$ stress tensor when
`S.IsPosDef` holds. -/
theorem Compliance2D.quadForm_nonneg_of_isPosDef {S : Compliance2D} (hS : S.IsPosDef)
    {σ : Fin 2 → Fin 2 → ℝ} (hσ : ∀ i j, σ i j = σ j i) :
    0 ≤ S.quadForm σ := by
  by_cases hne : ∃ i j, σ i j ≠ 0
  · exact (hS σ hσ hne).le
  · push Not at hne
    have hzero : σ = fun _ _ ↦ 0 := funext fun i ↦ funext fun j ↦ hne i j
    rw [hzero, S.quadForm_zero]

/-- Two-dimensional isotropic plane-strain compliance tensor with Lamé parameters $\lambda, \mu$:
$$s_{0000} = s_{1111} = \frac{\lambda + 2\mu}{4\mu(\lambda + \mu)}, \quad
  s_{0011} = s_{1100} = \frac{-\lambda}{4\mu(\lambda + \mu)}, \quad
  s_{0101} = s_{0110} = s_{1001} = s_{1010} = \frac{1}{4\mu},$$
and $s_{ijkl} = 0$ whenever normal and shear index pairs are mixed. -/
noncomputable def isotropicCompliance2D (lam mu : ℝ) : Compliance2D where
  val i j k l :=
    if i = j then
      if k = l then
        if i = k then (lam + 2 * mu) / (4 * mu * (lam + mu))
        else -lam / (4 * mu * (lam + mu))
      else 0
    else
      if k = l then 0
      else 1 / (4 * mu)
  symm_left := by intro i j k l; fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> rfl
  symm_right := by
    intro i j k l; fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> rfl
  symm_major := by
    intro i j k l; fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> rfl

/-- Diagonal normal entry $s_{0000}$ of `isotropicCompliance2D`. -/
@[simp, grind =]
theorem isotropicCompliance2D_val_0000 (lam mu : ℝ) :
    (isotropicCompliance2D lam mu).val 0 0 0 0 = (lam + 2 * mu) / (4 * mu * (lam + mu)) :=
  rfl

/-- Diagonal normal entry $s_{1111}$ of `isotropicCompliance2D`. -/
@[simp, grind =]
theorem isotropicCompliance2D_val_1111 (lam mu : ℝ) :
    (isotropicCompliance2D lam mu).val 1 1 1 1 = (lam + 2 * mu) / (4 * mu * (lam + mu)) :=
  rfl

/-- Off-diagonal normal coupling entry $s_{0011}$ of `isotropicCompliance2D`. -/
@[simp, grind =]
theorem isotropicCompliance2D_val_0011 (lam mu : ℝ) :
    (isotropicCompliance2D lam mu).val 0 0 1 1 = -lam / (4 * mu * (lam + mu)) :=
  rfl

/-- Off-diagonal normal coupling entry $s_{1100}$ of `isotropicCompliance2D`. -/
@[simp, grind =]
theorem isotropicCompliance2D_val_1100 (lam mu : ℝ) :
    (isotropicCompliance2D lam mu).val 1 1 0 0 = -lam / (4 * mu * (lam + mu)) :=
  rfl

/-- Shear compliance entries $s_{0101}, s_{0110}, s_{1001}, s_{1010}$ of `isotropicCompliance2D`. -/
@[simp]
theorem isotropicCompliance2D_val_shear (lam mu : ℝ) :
    (isotropicCompliance2D lam mu).val 0 1 0 1 = 1 / (4 * mu) ∧
      (isotropicCompliance2D lam mu).val 0 1 1 0 = 1 / (4 * mu) ∧
      (isotropicCompliance2D lam mu).val 1 0 0 1 = 1 / (4 * mu) ∧
      (isotropicCompliance2D lam mu).val 1 0 1 0 = 1 / (4 * mu) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Mixed normal-shear entries of `isotropicCompliance2D` vanish identically. -/
@[simp]
theorem isotropicCompliance2D_val_mixed (lam mu : ℝ) :
    (isotropicCompliance2D lam mu).val 0 0 0 1 = 0 ∧
      (isotropicCompliance2D lam mu).val 0 0 1 0 = 0 ∧
      (isotropicCompliance2D lam mu).val 1 1 0 1 = 0 ∧
      (isotropicCompliance2D lam mu).val 1 1 1 0 = 0 ∧
      (isotropicCompliance2D lam mu).val 0 1 0 0 = 0 ∧
      (isotropicCompliance2D lam mu).val 0 1 1 1 = 0 ∧
      (isotropicCompliance2D lam mu).val 1 0 0 0 = 0 ∧
      (isotropicCompliance2D lam mu).val 1 0 1 1 = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Sum-of-squares decomposition of the quadratic strain-energy form of `isotropicCompliance2D`
for any symmetric $2 \times 2$ stress tensor $\sigma$ when $\mu \ne 0$ and $\lambda + \mu \ne 0$. -/
theorem isotropicCompliance2D_quadForm_eq {lam mu : ℝ} (hmu : mu ≠ 0) (hlam : lam + mu ≠ 0)
    {σ : Fin 2 → Fin 2 → ℝ} (hσ : ∀ i j, σ i j = σ j i) :
    (isotropicCompliance2D lam mu).quadForm σ =
      (σ 0 0 + σ 1 1) ^ 2 / (4 * (lam + mu)) +
        (σ 0 0 - σ 1 1) ^ 2 / (4 * mu) + (σ 0 1) ^ 2 / mu := by
  rw [Compliance2D.quadForm_def]
  simp only [Fin.sum_univ_two]
  rw [hσ 1 0]
  dsimp only [isotropicCompliance2D]
  simp only [reduceIte, Fin.isValue, zero_ne_one, one_ne_zero, mul_zero, zero_mul, add_zero,
    zero_add]
  field_simp [hmu, hlam]
  ring

/-- The 2D isotropic plane-strain compliance tensor `isotropicCompliance2D lam mu` is strictly
positive definite on symmetric $2 \times 2$ stress tensors whenever $\mu > 0$ and
$\lambda + \mu > 0$. -/
theorem isotropicCompliance2D_isPosDef {lam mu : ℝ} (hmu : 0 < mu) (hlam : 0 < lam + mu) :
    (isotropicCompliance2D lam mu).IsPosDef := by
  intro σ hσ hne
  rw [isotropicCompliance2D_quadForm_eq hmu.ne' hlam.ne' hσ]
  have h1 : 0 ≤ (σ 0 0 + σ 1 1) ^ 2 / (4 * (lam + mu)) := by positivity
  have h2 : 0 ≤ (σ 0 0 - σ 1 1) ^ 2 / (4 * mu) := by positivity
  have h3 : 0 ≤ (σ 0 1) ^ 2 / mu := by positivity
  by_contra hle
  push Not at hle
  have ht1 : (σ 0 0 + σ 1 1) ^ 2 / (4 * (lam + mu)) = 0 := by linarith
  have ht2 : (σ 0 0 - σ 1 1) ^ 2 / (4 * mu) = 0 := by linarith
  have ht3 : (σ 0 1) ^ 2 / mu = 0 := by linarith
  have h_plus : σ 0 0 + σ 1 1 = 0 :=
    pow_eq_zero_iff two_ne_zero |>.mp ((div_eq_zero_iff.mp ht1).resolve_right (by positivity))
  have h_minus : σ 0 0 - σ 1 1 = 0 :=
    pow_eq_zero_iff two_ne_zero |>.mp ((div_eq_zero_iff.mp ht2).resolve_right (by positivity))
  have h_01 : σ 0 1 = 0 :=
    pow_eq_zero_iff two_ne_zero |>.mp ((div_eq_zero_iff.mp ht3).resolve_right hmu.ne')
  have h_00 : σ 0 0 = 0 := by linarith
  have h_11 : σ 1 1 = 0 := by linarith
  have h_10 : σ 1 0 = 0 := (hσ 1 0).trans h_01
  obtain ⟨i, j, hij⟩ := hne
  fin_cases i <;> fin_cases j <;> simp_all

/-- Symmetric $2 \times 2$ stress matrix assembled from three scalar stress components
$(\sigma_{xx}, \sigma_{xy}, \sigma_{yy})$. -/
def stressTensor2D (sxx sxy syy : ℝ) (i j : Fin 2) : ℝ :=
  if i = 0 then (if j = 0 then sxx else sxy) else (if j = 0 then sxy else syy)

/-- Entry $(0, 0)$ of `stressTensor2D`. -/
@[simp, grind =]
theorem stressTensor2D_zero_zero (sxx sxy syy : ℝ) : stressTensor2D sxx sxy syy 0 0 = sxx := rfl

/-- Entry $(0, 1)$ of `stressTensor2D`. -/
@[simp, grind =]
theorem stressTensor2D_zero_one (sxx sxy syy : ℝ) : stressTensor2D sxx sxy syy 0 1 = sxy := rfl

/-- Entry $(1, 0)$ of `stressTensor2D`. -/
@[simp, grind =]
theorem stressTensor2D_one_zero (sxx sxy syy : ℝ) : stressTensor2D sxx sxy syy 1 0 = sxy := rfl

/-- Entry $(1, 1)$ of `stressTensor2D`. -/
@[simp, grind =]
theorem stressTensor2D_one_one (sxx sxy syy : ℝ) : stressTensor2D sxx sxy syy 1 1 = syy := rfl

/-- Symmetry of `stressTensor2D` across its two indices. -/
theorem stressTensor2D_symm (sxx sxy syy : ℝ) (i j : Fin 2) :
    stressTensor2D sxx sxy syy i j = stressTensor2D sxx sxy syy j i := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Time- and space-dependent $2 \times 2$ symmetric stress tensor field
$\sigma_{ij}(t, x, y)$ assembled from $(\sigma_{xx}, \sigma_{xy}, \sigma_{yy})$ with
$(0, 0) \mapsto \sigma_{xx}$, $(0, 1), (1, 0) \mapsto \sigma_{xy}$, and
$(1, 1) \mapsto \sigma_{yy}$. -/
def stressMat (σxx σxy σyy : ℝ → ℝ → ℝ → ℝ) (t x y : ℝ) : Fin 2 → Fin 2 → ℝ :=
  stressTensor2D (σxx t x y) (σxy t x y) (σyy t x y)

/-- Definitional unfolding of `stressMat`. -/
theorem stressMat_def (σxx σxy σyy : ℝ → ℝ → ℝ → ℝ) (t x y : ℝ) :
    stressMat σxx σxy σyy t x y = stressTensor2D (σxx t x y) (σxy t x y) (σyy t x y) :=
  rfl

/-- Entry $(0, 0)$ of `stressMat`. -/
@[simp, grind =]
theorem stressMat_zero_zero (σxx σxy σyy : ℝ → ℝ → ℝ → ℝ) (t x y : ℝ) :
    stressMat σxx σxy σyy t x y 0 0 = σxx t x y := rfl

/-- Entry $(0, 1)$ of `stressMat`. -/
@[simp, grind =]
theorem stressMat_zero_one (σxx σxy σyy : ℝ → ℝ → ℝ → ℝ) (t x y : ℝ) :
    stressMat σxx σxy σyy t x y 0 1 = σxy t x y := rfl

/-- Entry $(1, 0)$ of `stressMat`. -/
@[simp, grind =]
theorem stressMat_one_zero (σxx σxy σyy : ℝ → ℝ → ℝ → ℝ) (t x y : ℝ) :
    stressMat σxx σxy σyy t x y 1 0 = σxy t x y := rfl

/-- Entry $(1, 1)$ of `stressMat`. -/
@[simp, grind =]
theorem stressMat_one_one (σxx σxy σyy : ℝ → ℝ → ℝ → ℝ) (t x y : ℝ) :
    stressMat σxx σxy σyy t x y 1 1 = σyy t x y := rfl

/-- Symmetry of `stressMat` in its matrix indices. -/
theorem stressMat_symm (σxx σxy σyy : ℝ → ℝ → ℝ → ℝ) (t x y : ℝ) (i j : Fin 2) :
    stressMat σxx σxy σyy t x y i j = stressMat σxx σxy σyy t x y j i :=
  stressTensor2D_symm (σxx t x y) (σxy t x y) (σyy t x y) i j

/-- Classical velocity-stress solution predicate for the two-dimensional elastic wave system on
$[x_L, x_R] \times [y_L, y_R]$ with density $\rho(x, y)$ and positive-definite compliance tensor
$S(x, y)$, using Einstein summation over $k, l \in \{0, 1\}$. -/
def IsTwoDimElasticSolution (ρ : ℝ → ℝ → ℝ) (S : ℝ → ℝ → Compliance2D)
    (vx vy σxx σxy σyy : ℝ → ℝ → ℝ → ℝ) (xL xR yL yR : ℝ) : Prop :=
  ∀ t : ℝ, ∀ x ∈ Set.Icc xL xR, ∀ y ∈ Set.Icc yL yR,
    0 < ρ x y ∧ (S x y).IsPosDef ∧
      ∃ (vxt vyt σxx_x σxy_x σxy_y σyy_y vx_x vx_y vy_x vy_y : ℝ) (σt : Fin 2 → Fin 2 → ℝ),
        HasDerivAt (fun τ ↦ vx τ x y) vxt t ∧ HasDerivAt (fun τ ↦ vy τ x y) vyt t ∧
        (∀ k l : Fin 2, HasDerivAt (fun τ ↦ stressMat σxx σxy σyy τ x y k l) (σt k l) t) ∧
        HasDerivAt (fun ξ ↦ σxx t ξ y) σxx_x x ∧ HasDerivAt (fun η ↦ σxy t x η) σxy_y y ∧
        HasDerivAt (fun ξ ↦ σxy t ξ y) σxy_x x ∧ HasDerivAt (fun η ↦ σyy t x η) σyy_y y ∧
        HasDerivAt (fun ξ ↦ vx t ξ y) vx_x x ∧ HasDerivAt (fun η ↦ vx t x η) vx_y y ∧
        HasDerivAt (fun ξ ↦ vy t ξ y) vy_x x ∧ HasDerivAt (fun η ↦ vy t x η) vy_y y ∧
        ρ x y * vxt = σxx_x + σxy_y ∧ ρ x y * vyt = σxy_x + σyy_y ∧
        (∑ k : Fin 2, ∑ l : Fin 2, (S x y).val 0 0 k l * σt k l) = vx_x ∧
        (∑ k : Fin 2, ∑ l : Fin 2, (S x y).val 0 1 k l * σt k l) = (1 / 2 : ℝ) * (vy_x + vx_y) ∧
        (∑ k : Fin 2, ∑ l : Fin 2, (S x y).val 1 1 k l * σt k l) = vy_y

/-- Definitional unfolding of `IsTwoDimElasticSolution`. -/
@[grind =]
theorem isTwoDimElasticSolution_iff (ρ : ℝ → ℝ → ℝ) (S : ℝ → ℝ → Compliance2D)
    (vx vy σxx σxy σyy : ℝ → ℝ → ℝ → ℝ) (xL xR yL yR : ℝ) :
    IsTwoDimElasticSolution ρ S vx vy σxx σxy σyy xL xR yL yR ↔
      ∀ t : ℝ, ∀ x ∈ Set.Icc xL xR, ∀ y ∈ Set.Icc yL yR,
        0 < ρ x y ∧ (S x y).IsPosDef ∧
          ∃ (vxt vyt σxx_x σxy_x σxy_y σyy_y vx_x vx_y vy_x vy_y : ℝ) (σt : Fin 2 → Fin 2 → ℝ),
            HasDerivAt (fun τ ↦ vx τ x y) vxt t ∧ HasDerivAt (fun τ ↦ vy τ x y) vyt t ∧
            (∀ k l : Fin 2, HasDerivAt (fun τ ↦ stressMat σxx σxy σyy τ x y k l) (σt k l) t) ∧
            HasDerivAt (fun ξ ↦ σxx t ξ y) σxx_x x ∧ HasDerivAt (fun η ↦ σxy t x η) σxy_y y ∧
            HasDerivAt (fun ξ ↦ σxy t ξ y) σxy_x x ∧ HasDerivAt (fun η ↦ σyy t x η) σyy_y y ∧
            HasDerivAt (fun ξ ↦ vx t ξ y) vx_x x ∧ HasDerivAt (fun η ↦ vx t x η) vx_y y ∧
            HasDerivAt (fun ξ ↦ vy t ξ y) vy_x x ∧ HasDerivAt (fun η ↦ vy t x η) vy_y y ∧
            ρ x y * vxt = σxx_x + σxy_y ∧ ρ x y * vyt = σxy_x + σyy_y ∧
            (∑ k : Fin 2, ∑ l : Fin 2, (S x y).val 0 0 k l * σt k l) = vx_x ∧
            (∑ k : Fin 2, ∑ l : Fin 2, (S x y).val 0 1 k l * σt k l) =
              (1 / 2 : ℝ) * (vy_x + vx_y) ∧
            (∑ k : Fin 2, ∑ l : Fin 2, (S x y).val 1 1 k l * σt k l) = vy_y :=
  Iff.rfl

/-- Continuous mechanical energy of a two-dimensional elastic wave field
$(v_x, v_y, \sigma_{xx}, \sigma_{xy}, \sigma_{yy})$ on $[x_L, x_R] \times [y_L, y_R]$. -/
noncomputable def continuousElasticEnergy2D (ρ : ℝ → ℝ → ℝ) (S : ℝ → ℝ → Compliance2D)
    (xL xR yL yR : ℝ) (vx vy σxx σxy σyy : ℝ → ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (∫ x in xL..xR, ∫ y in yL..yR,
      (ρ x y * ((vx x y) ^ 2 + (vy x y) ^ 2) +
        (S x y).quadForm (stressTensor2D (σxx x y) (σxy x y) (σyy x y))))

/-- Definitional unfolding of `continuousElasticEnergy2D`. -/
theorem continuousElasticEnergy2D_def (ρ : ℝ → ℝ → ℝ) (S : ℝ → ℝ → Compliance2D)
    (xL xR yL yR : ℝ) (vx vy σxx σxy σyy : ℝ → ℝ → ℝ) :
    continuousElasticEnergy2D ρ S xL xR yL yR vx vy σxx σxy σyy =
      (1 / 2 : ℝ) *
        (∫ x in xL..xR, ∫ y in yL..yR,
          (ρ x y * ((vx x y) ^ 2 + (vy x y) ^ 2) +
            (S x y).quadForm (stressTensor2D (σxx x y) (σxy x y) (σyy x y)))) :=
  rfl

/-- Nonnegativity of `continuousElasticEnergy2D` when $x_L \le x_R$, $y_L \le y_R$, $\rho \ge 0$,
and $S(x, y)$ is positive definite on $[x_L, x_R] \times [y_L, y_R]$. -/
theorem continuousElasticEnergy2D_nonneg {ρ : ℝ → ℝ → ℝ} {S : ℝ → ℝ → Compliance2D}
    {xL xR yL yR : ℝ} (hx : xL ≤ xR) (hy : yL ≤ yR)
    (hρ : ∀ x ∈ Set.Icc xL xR, ∀ y ∈ Set.Icc yL yR, 0 ≤ ρ x y)
    (hS : ∀ x ∈ Set.Icc xL xR, ∀ y ∈ Set.Icc yL yR, (S x y).IsPosDef)
    (vx vy σxx σxy σyy : ℝ → ℝ → ℝ) :
    0 ≤ continuousElasticEnergy2D ρ S xL xR yL yR vx vy σxx σxy σyy := by
  rw [continuousElasticEnergy2D_def]
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hx fun x hx_mem ↦
    intervalIntegral.integral_nonneg hy fun y hy_mem ↦ ?_)
  have h1 : 0 ≤ ρ x y * ((vx x y) ^ 2 + (vy x y) ^ 2) :=
    mul_nonneg (hρ x hx_mem y hy_mem) (by positivity)
  have h2 : 0 ≤ (S x y).quadForm (stressTensor2D (σxx x y) (σxy x y) (σyy x y)) :=
    Compliance2D.quadForm_nonneg_of_isPosDef (hS x hx_mem y hy_mem)
      (stressTensor2D_symm (σxx x y) (σxy x y) (σyy x y))
  linarith

private lemma hasDerivAt_quadForm_stressMat {S : Compliance2D}
    {σxx σxy σyy : ℝ → ℝ → ℝ → ℝ} {σt : Fin 2 → Fin 2 → ℝ} {τ x y : ℝ}
    (hσt : ∀ k l : Fin 2, HasDerivAt (fun s ↦ stressMat σxx σxy σyy s x y k l) (σt k l) τ) :
    HasDerivAt
      (fun s ↦ S.quadForm (stressTensor2D (σxx s x y) (σxy s x y) (σyy s x y)))
      (2 * ∑ i : Fin 2, ∑ j : Fin 2,
        stressMat σxx σxy σyy τ x y i j *
          (∑ k : Fin 2, ∑ l : Fin 2, S.val i j k l * σt k l)) τ := by
  have hd : HasDerivAt
      (fun s ↦ ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
        stressMat σxx σxy σyy s x y i j * S.val i j k l * stressMat σxx σxy σyy s x y k l)
      (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
        ((σt i j * S.val i j k l) * stressMat σxx σxy σyy τ x y k l +
          (stressMat σxx σxy σyy τ x y i j * S.val i j k l) * σt k l)) τ :=
    hasDerivAt_fin2_sum fun i ↦ hasDerivAt_fin2_sum fun j ↦
      hasDerivAt_fin2_sum fun k ↦ hasDerivAt_fin2_sum fun l ↦
        ((hσt i j).mul_const (S.val i j k l)).mul (hσt k l)
  have hval : (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
      ((σt i j * S.val i j k l) * stressMat σxx σxy σyy τ x y k l +
        (stressMat σxx σxy σyy τ x y i j * S.val i j k l) * σt k l)) =
      2 * ∑ i : Fin 2, ∑ j : Fin 2,
        stressMat σxx σxy σyy τ x y i j *
          (∑ k : Fin 2, ∑ l : Fin 2, S.val i j k l * σt k l) := by
    simp only [Fin.sum_univ_two]
    rw [S.symm_major 0 1 0 0, S.symm_major 1 0 0 0, S.symm_major 1 1 0 0,
      S.symm_major 1 0 0 1, S.symm_major 1 1 0 1, S.symm_major 1 1 1 0]
    ring
  rwa [hval] at hd

/-- Boundary traction time-derivative identity for the continuous two-dimensional elastic energy:
differentiating `continuousElasticEnergy2D` along a classical $C^1$ solution yields the boundary
traction work integral across the vertical edges $x = x_L, x_R$ and horizontal edges
$y = y_L, y_R$. -/
theorem hasDerivAt_continuousElasticEnergy2D
    {ρ : ℝ → ℝ → ℝ} {S : ℝ → ℝ → Compliance2D}
    {vx vy σxx σxy σyy : ℝ → ℝ → ℝ → ℝ} {xL xR yL yR : ℝ}
    (hx : xL ≤ xR) (hy : yL ≤ yR)
    (hρ : ContinuousOn (Function.uncurry ρ) (Set.Icc xL xR ×ˢ Set.Icc yL yR))
    (hS : ∀ i j k l : Fin 2,
      ContinuousOn (fun p : ℝ × ℝ ↦ (S p.1 p.2).val i j k l)
        (Set.Icc xL xR ×ˢ Set.Icc yL yR))
    (hvx : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ vx p.1 p.2.1 p.2.2))
    (hvy : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ vy p.1 p.2.1 p.2.2))
    (hσxx : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ σxx p.1 p.2.1 p.2.2))
    (hσxy : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ σxy p.1 p.2.1 p.2.2))
    (hσyy : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ σyy p.1 p.2.1 p.2.2))
    (hsol : IsTwoDimElasticSolution ρ S vx vy σxx σxy σyy xL xR yL yR) (t : ℝ) :
    HasDerivAt
      (fun τ ↦ continuousElasticEnergy2D ρ S xL xR yL yR
        (vx τ) (vy τ) (σxx τ) (σxy τ) (σyy τ))
      ((∫ y in yL..yR,
          ((σxx t xR y * vx t xR y + σxy t xR y * vy t xR y) -
            (σxx t xL y * vx t xL y + σxy t xL y * vy t xL y))) +
        (∫ x in xL..xR,
          ((σxy t x yR * vx t x yR + σyy t x yR * vy t x yR) -
            (σxy t x yL * vx t x yL + σyy t x yL * vy t x yL)))) t := by
  let F : ℝ → ℝ → ℝ → ℝ := fun τ x y ↦
    ρ x y * ((vx τ x y) ^ 2 + (vy τ x y) ^ 2) +
      (S x y).quadForm (stressTensor2D (σxx τ x y) (σxy τ x y) (σyy τ x y))
  let Px : ℝ → ℝ → ℝ → ℝ := fun τ x y ↦
    (pderivX σxx τ x y * vx τ x y + σxx τ x y * pderivX vx τ x y) +
      (pderivX σxy τ x y * vy τ x y + σxy τ x y * pderivX vy τ x y)
  let Qy : ℝ → ℝ → ℝ → ℝ := fun τ x y ↦
    (pderivY σxy τ x y * vx τ x y + σxy τ x y * pderivY vx τ x y) +
      (pderivY σyy τ x y * vy τ x y + σyy τ x y * pderivY vy τ x y)
  let F' : ℝ → ℝ → ℝ → ℝ := fun τ x y ↦ 2 * (Px τ x y + Qy τ x y)
  have hρ_3d : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ ρ p.2.1 p.2.2)
      (Set.univ ×ˢ (Set.Icc xL xR ×ˢ Set.Icc yL yR)) :=
    hρ.comp continuous_snd.continuousOn (fun _ hp ↦ hp.2)
  have hσ_cont : ∀ i j : Fin 2,
      Continuous (fun p : ℝ × ℝ × ℝ ↦ stressMat σxx σxy σyy p.1 p.2.1 p.2.2 i j) := by
    intro i j; fin_cases i <;> fin_cases j
    · exact hσxx.continuous
    · exact hσxy.continuous
    · exact hσxy.continuous
    · exact hσyy.continuous
  have hS_3d : ∀ i j k l : Fin 2,
      ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ (S p.2.1 p.2.2).val i j k l)
        (Set.univ ×ˢ (Set.Icc xL xR ×ˢ Set.Icc yL yR)) :=
    fun i j k l ↦ (hS i j k l).comp continuous_snd.continuousOn (fun _ hp ↦ hp.2)
  have hquad_cont : ContinuousOn
      (fun p : ℝ × ℝ × ℝ ↦
        (S p.2.1 p.2.2).quadForm
          (stressTensor2D (σxx p.1 p.2.1 p.2.2) (σxy p.1 p.2.1 p.2.2) (σyy p.1 p.2.1 p.2.2)))
      (Set.univ ×ˢ (Set.Icc xL xR ×ˢ Set.Icc yL yR)) :=
    continuousOn_fin2_sum fun i ↦ continuousOn_fin2_sum fun j ↦
      continuousOn_fin2_sum fun k ↦ continuousOn_fin2_sum fun l ↦
        (((hσ_cont i j).continuousOn).mul (hS_3d i j k l)).mul (hσ_cont k l).continuousOn
  have hF_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2)
      (Set.univ ×ˢ (Set.Icc xL xR ×ˢ Set.Icc yL yR)) :=
    (hρ_3d.mul (((hvx.continuous.pow 2).add (hvy.continuous.pow 2)).continuousOn)).add hquad_cont
  have hPx_cont : Continuous (fun p : ℝ × ℝ × ℝ ↦ Px p.1 p.2.1 p.2.2) :=
    (((continuous_pderivX hσxx).mul hvx.continuous).add
      (hσxx.continuous.mul (continuous_pderivX hvx))).add
      (((continuous_pderivX hσxy).mul hvy.continuous).add
        (hσxy.continuous.mul (continuous_pderivX hvy)))
  have hQy_cont : Continuous (fun p : ℝ × ℝ × ℝ ↦ Qy p.1 p.2.1 p.2.2) :=
    (((continuous_pderivY hσxy).mul hvx.continuous).add
      (hσxy.continuous.mul (continuous_pderivY hvx))).add
      (((continuous_pderivY hσyy).mul hvy.continuous).add
        (hσyy.continuous.mul (continuous_pderivY hvy)))
  have hF'_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ F' p.1 p.2.1 p.2.2)
      (Set.univ ×ˢ (Set.Icc xL xR ×ˢ Set.Icc yL yR)) :=
    (continuous_const.mul (hPx_cont.add hQy_cont)).continuousOn
  have hF_deriv : ∀ τ, ∀ x ∈ Set.Icc xL xR, ∀ y ∈ Set.Icc yL yR,
      HasDerivAt (fun s ↦ F s x y) (F' τ x y) τ := by
    intro τ x hx_mem y hy_mem
    obtain ⟨_, _, vxt, vyt, σxx_x, σxy_x, σxy_y, σyy_y, vx_x, vx_y, vy_x, vy_y, σt,
      hvxt, hvyt, hσt, hσxx_x, hσxy_y, hσxy_x, hσyy_y, hvx_x, hvx_y, hvy_x, hvy_y,
      heq_vx, heq_vy, heq_sxx, heq_sxy, heq_syy⟩ := hsol τ x hx_mem y hy_mem
    have h1 := hσxx_x.unique (hasDerivAt_pderivX hσxx τ x y)
    have h2 := hσxy_y.unique (hasDerivAt_pderivY hσxy τ x y)
    have h3 := hσxy_x.unique (hasDerivAt_pderivX hσxy τ x y)
    have h4 := hσyy_y.unique (hasDerivAt_pderivY hσyy τ x y)
    have h5 := hvx_x.unique (hasDerivAt_pderivX hvx τ x y)
    have h6 := hvx_y.unique (hasDerivAt_pderivY hvx τ x y)
    have h7 := hvy_x.unique (hasDerivAt_pderivX hvy τ x y)
    have h8 := hvy_y.unique (hasDerivAt_pderivY hvy τ x y)
    have hd := (((hasDerivAt_sq_fun hvxt).add (hasDerivAt_sq_fun hvyt)).const_mul (ρ x y)).add
      (hasDerivAt_quadForm_stressMat (S := S x y) hσt)
    have heq_syx : (∑ k : Fin 2, ∑ l : Fin 2, (S x y).val 1 0 k l * σt k l) =
        (1 / 2 : ℝ) * (vy_x + vx_y) := by
      simp_rw [show ∀ k l : Fin 2, (S x y).val 1 0 k l * σt k l = (S x y).val 0 1 k l * σt k l
        from fun k l ↦ by rw [(S x y).symm_left 1 0 k l]]
      exact heq_sxy
    let g : Fin 2 → Fin 2 → ℝ := fun i j ↦
      ∑ k : Fin 2, ∑ l : Fin 2, (S x y).val i j k l * σt k l
    have hsum_ij : (∑ i : Fin 2, ∑ j : Fin 2,
        stressMat σxx σxy σyy τ x y i j * g i j) =
        σxx τ x y * vx_x + σxy τ x y * ((1 / 2 : ℝ) * (vy_x + vx_y)) +
          (σxy τ x y * ((1 / 2 : ℝ) * (vy_x + vx_y)) + σyy τ x y * vy_y) := by
      simp only [Fin.sum_univ_two, stressMat_zero_zero, stressMat_zero_one,
        stressMat_one_zero, stressMat_one_one]
      dsimp only [g]
      rw [heq_sxx, heq_sxy, heq_syx, heq_syy]
    have hval : ρ x y * (2 * vx τ x y * vxt + 2 * vy τ x y * vyt) +
        2 * ∑ i : Fin 2, ∑ j : Fin 2,
          stressMat σxx σxy σyy τ x y i j * g i j = F' τ x y := by
      rw [hsum_ij]
      calc ρ x y * (2 * vx τ x y * vxt + 2 * vy τ x y * vyt) +
            2 * (σxx τ x y * vx_x + σxy τ x y * (1 / 2 * (vy_x + vx_y)) +
              (σxy τ x y * (1 / 2 * (vy_x + vx_y)) + σyy τ x y * vy_y))
          = 2 * (vx τ x y * (ρ x y * vxt) + vy τ x y * (ρ x y * vyt) +
              σxx τ x y * vx_x + σxy τ x y * (vy_x + vx_y) + σyy τ x y * vy_y) := by ring
        _ = 2 * (vx τ x y * (σxx_x + σxy_y) + vy τ x y * (σxy_x + σyy_y) +
              σxx τ x y * vx_x + σxy τ x y * (vy_x + vx_y) + σyy τ x y * vy_y) := by
            rw [heq_vx, heq_vy]
        _ = F' τ x y := by simp only [F', Px, Qy, h1, h2, h3, h4, h5, h6, h7, h8]; ring
    rwa [hval] at hd
  have h_leib := (hasDerivAt_double_intervalIntegral hx hy hF_cont hF'_cont hF_deriv
    (t₀ := t)).const_mul (1 / 2 : ℝ)
  have h_flux : (1 / 2 : ℝ) * (∫ x in xL..xR, ∫ y in yL..yR, F' t x y) =
      (∫ y in yL..yR,
          ((σxx t xR y * vx t xR y + σxy t xR y * vy t xR y) -
            (σxx t xL y * vx t xL y + σxy t xL y * vy t xL y))) +
        (∫ x in xL..xR,
          ((σxy t x yR * vx t x yR + σyy t x yR * vy t x yR) -
            (σxy t x yL * vx t x yL + σyy t x yL * vy t x yL))) := by
    simp only [F']
    simp_rw [intervalIntegral.integral_const_mul]
    rw [show (1 / 2 : ℝ) * (2 * ∫ x in xL..xR, ∫ y in yL..yR, (Px t x y + Qy t x y)) =
        ∫ x in xL..xR, ∫ y in yL..yR, (Px t x y + Qy t x y) by ring]
    have hPx_t : Continuous (Function.uncurry (Px t)) :=
      hPx_cont.comp (continuous_const.prodMk continuous_id)
    have hQy_t : Continuous (Function.uncurry (Qy t)) :=
      hQy_cont.comp (continuous_const.prodMk continuous_id)
    exact double_integral_div2D hPx_t hQy_t
      (fun x y ↦ ((hasDerivAt_pderivX hσxx t x y).mul (hasDerivAt_pderivX hvx t x y)).add
        ((hasDerivAt_pderivX hσxy t x y).mul (hasDerivAt_pderivX hvy t x y)))
      (fun x y ↦ ((hasDerivAt_pderivY hσxy t x y).mul (hasDerivAt_pderivY hvx t x y)).add
        ((hasDerivAt_pderivY hσyy t x y).mul (hasDerivAt_pderivY hvy t x y)))
  rwa [h_flux] at h_leib

/-- Exact conservation of the continuous two-dimensional elastic energy under homogeneous
free-surface boundary conditions ($\sigma_{xx} = \sigma_{xy} = 0$ on the vertical edges
$x = x_L, x_R$ and $\sigma_{xy} = \sigma_{yy} = 0$ on the horizontal edges $y = y_L, y_R$). -/
theorem continuousElasticEnergy2D_conserved_of_freeSurface
    {ρ : ℝ → ℝ → ℝ} {S : ℝ → ℝ → Compliance2D}
    {vx vy σxx σxy σyy : ℝ → ℝ → ℝ → ℝ} {xL xR yL yR : ℝ}
    (hx : xL ≤ xR) (hy : yL ≤ yR)
    (hρ : ContinuousOn (Function.uncurry ρ) (Set.Icc xL xR ×ˢ Set.Icc yL yR))
    (hS : ∀ i j k l : Fin 2,
      ContinuousOn (fun p : ℝ × ℝ ↦ (S p.1 p.2).val i j k l)
        (Set.Icc xL xR ×ˢ Set.Icc yL yR))
    (hvx : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ vx p.1 p.2.1 p.2.2))
    (hvy : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ vy p.1 p.2.1 p.2.2))
    (hσxx : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ σxx p.1 p.2.1 p.2.2))
    (hσxy : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ σxy p.1 p.2.1 p.2.2))
    (hσyy : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ σyy p.1 p.2.1 p.2.2))
    (hsol : IsTwoDimElasticSolution ρ S vx vy σxx σxy σyy xL xR yL yR)
    (hbc_x : ∀ t : ℝ, ∀ y ∈ Set.Icc yL yR,
      σxx t xL y = 0 ∧ σxy t xL y = 0 ∧ σxx t xR y = 0 ∧ σxy t xR y = 0)
    (hbc_y : ∀ t : ℝ, ∀ x ∈ Set.Icc xL xR,
      σxy t x yL = 0 ∧ σyy t x yL = 0 ∧ σxy t x yR = 0 ∧ σyy t x yR = 0) :
    (∀ t : ℝ, HasDerivAt
      (fun τ ↦ continuousElasticEnergy2D ρ S xL xR yL yR
        (vx τ) (vy τ) (σxx τ) (σxy τ) (σyy τ)) 0 t) ∧
      ∀ t₁ t₂ : ℝ,
        continuousElasticEnergy2D ρ S xL xR yL yR (vx t₁) (vy t₁) (σxx t₁) (σxy t₁) (σyy t₁) =
          continuousElasticEnergy2D ρ S xL xR yL yR (vx t₂) (vy t₂) (σxx t₂) (σxy t₂) (σyy t₂) := by
  have hzero : ∀ t : ℝ, HasDerivAt
      (fun τ ↦ continuousElasticEnergy2D ρ S xL xR yL yR
        (vx τ) (vy τ) (σxx τ) (σxy τ) (σyy τ)) 0 t := by
    intro t
    have hd := hasDerivAt_continuousElasticEnergy2D
      hx hy hρ hS hvx hvy hσxx hσxy hσyy hsol t
    have hy0 := intervalIntegral_eq_zero_of_forall_Icc hy
      (f := fun y ↦ (σxx t xR y * vx t xR y + σxy t xR y * vy t xR y) -
        (σxx t xL y * vx t xL y + σxy t xL y * vy t xL y))
      (fun y hy_mem ↦ by obtain ⟨h1, h2, h3, h4⟩ := hbc_x t y hy_mem; simp [h1, h2, h3, h4])
    have hx0 := intervalIntegral_eq_zero_of_forall_Icc hx
      (f := fun x ↦ (σxy t x yR * vx t x yR + σyy t x yR * vy t x yR) -
        (σxy t x yL * vx t x yL + σyy t x yL * vy t x yL))
      (fun x hx_mem ↦ by obtain ⟨h1, h2, h3, h4⟩ := hbc_y t x hx_mem; simp [h1, h2, h3, h4])
    rwa [hy0, hx0, add_zero] at hd
  exact ⟨hzero, fun t₁ t₂ ↦ is_const_of_deriv_eq_zero
    (fun τ ↦ (hzero τ).differentiableAt) (fun τ ↦ (hzero τ).deriv) t₁ t₂⟩

/-! ### Exact 2D Elastic Smooth Manufactured Solution on $[0, 1]^2$ -/

/-- Spatial wavenumber $k = 2\pi$ of the smooth two-dimensional elastic manufactured solution on
$[0, 1]^2$. -/
noncomputable def manufacturedElasticK : ℝ := 2 * Real.pi

/-- Angular frequency $w = \sqrt{2}\, k$ of the smooth two-dimensional elastic manufactured
solution on $[0, 1]^2$. -/
noncomputable def manufacturedElasticW : ℝ := Real.sqrt 2 * manufacturedElasticK

/-- Horizontal normal stress component
$\sigma_{xx}(t, x, y) = 2 k \sin(w t) \sin(k x) \sin(k y)$ of the 2D elastic manufactured
solution. -/
noncomputable def manufacturedElasticSxx (t x y : ℝ) : ℝ :=
  2 * manufacturedElasticK * Real.sin (manufacturedElasticW * t) *
    Real.sin (manufacturedElasticK * x) * Real.sin (manufacturedElasticK * y)

/-- Shear stress component $\sigma_{xy}(t, x, y) = 0$ of the 2D elastic manufactured solution. -/
noncomputable def manufacturedElasticSxy (_ _ _ : ℝ) : ℝ := 0

/-- Vertical normal stress component
$\sigma_{yy}(t, x, y) = -2 k \sin(w t) \sin(k y) \sin(k x)$ of the 2D elastic manufactured
solution. -/
noncomputable def manufacturedElasticSyy (t x y : ℝ) : ℝ :=
  -2 * manufacturedElasticK * Real.sin (manufacturedElasticW * t) *
    Real.sin (manufacturedElasticK * y) * Real.sin (manufacturedElasticK * x)

/-- Horizontal velocity component $v_x(t, x, y) = -w \cos(w t) \sin(k y) \cos(k x)$ of the 2D
elastic manufactured solution. -/
noncomputable def manufacturedElasticVx (t x y : ℝ) : ℝ :=
  -manufacturedElasticW * Real.cos (manufacturedElasticW * t) *
    Real.sin (manufacturedElasticK * y) * Real.cos (manufacturedElasticK * x)

/-- Vertical velocity component $v_y(t, x, y) = w \cos(w t) \cos(k y) \sin(k x)$ of the 2D
elastic manufactured solution. -/
noncomputable def manufacturedElasticVy (t x y : ℝ) : ℝ :=
  manufacturedElasticW * Real.cos (manufacturedElasticW * t) *
    Real.cos (manufacturedElasticK * y) * Real.sin (manufacturedElasticK * x)

/-- Definitional unfolding of `manufacturedElasticK`. -/
@[simp, grind =]
theorem manufacturedElasticK_def : manufacturedElasticK = 2 * Real.pi := rfl

/-- Definitional unfolding of `manufacturedElasticW`. -/
@[simp, grind =]
theorem manufacturedElasticW_def :
    manufacturedElasticW = Real.sqrt 2 * manufacturedElasticK := rfl

/-- Pointwise evaluation of `manufacturedElasticSxy`. -/
@[simp, grind =]
theorem manufacturedElasticSxy_apply (t x y : ℝ) : manufacturedElasticSxy t x y = 0 := rfl

/-- Dispersion relation $w^2 = 2 k^2$ connecting `manufacturedElasticW` and
`manufacturedElasticK`. -/
theorem manufacturedElasticW_sq :
    manufacturedElasticW ^ 2 = 2 * manufacturedElasticK ^ 2 := by
  rw [manufacturedElasticW_def, mul_pow, Real.sq_sqrt (by positivity)]

/-- For any Lamé parameter $\lambda > -1$ (with unit density $\rho = 1$ and unit shear modulus
$\mu = 1$), the smooth manufactured fields satisfy `IsTwoDimElasticSolution` on $[0, 1]^2$. -/
theorem isTwoDimElasticSolution_manufacturedElastic {lam : ℝ} (hlam : -1 < lam) :
    IsTwoDimElasticSolution (fun _ _ ↦ 1) (fun _ _ ↦ isotropicCompliance2D lam 1)
      manufacturedElasticVx manufacturedElasticVy
      manufacturedElasticSxx manufacturedElasticSxy manufacturedElasticSyy 0 1 0 1 := by
  have hlam1 : 0 < lam + 1 := by linarith
  have hpos := isotropicCompliance2D_isPosDef zero_lt_one hlam1
  intro t x _ y _
  refine ⟨zero_lt_one, hpos, ?_⟩
  let k := manufacturedElasticK
  let w := manufacturedElasticW
  have hw2 : w ^ 2 = 2 * k ^ 2 := manufacturedElasticW_sq
  have hvxt := (((hasDerivAt_cos_mul w t).const_mul (-w)).mul_const
    (Real.sin (k * y))).mul_const (Real.cos (k * x))
  have hvyt := (((hasDerivAt_cos_mul w t).const_mul w).mul_const
    (Real.cos (k * y))).mul_const (Real.sin (k * x))
  let sxx_t : ℝ := (2 * k * (w * Real.cos (w * t))) * Real.sin (k * x) * Real.sin (k * y)
  let syy_t : ℝ := (-2 * k * (w * Real.cos (w * t))) * Real.sin (k * y) * Real.sin (k * x)
  have hsxx_t : HasDerivAt (fun τ ↦ manufacturedElasticSxx τ x y) sxx_t t :=
    (((hasDerivAt_sin_mul w t).const_mul (2 * k)).mul_const (Real.sin (k * x))).mul_const
      (Real.sin (k * y))
  have hsyy_t : HasDerivAt (fun τ ↦ manufacturedElasticSyy τ x y) syy_t t :=
    (((hasDerivAt_sin_mul w t).const_mul (-2 * k)).mul_const (Real.sin (k * y))).mul_const
      (Real.sin (k * x))
  have hσt : ∀ i j : Fin 2, HasDerivAt
      (fun τ ↦ stressMat manufacturedElasticSxx manufacturedElasticSxy manufacturedElasticSyy
        τ x y i j) (stressTensor2D sxx_t 0 syy_t i j) t := by
    intro i j; fin_cases i <;> fin_cases j
    · exact hsxx_t
    · exact hasDerivAt_const t 0
    · exact hasDerivAt_const t 0
    · exact hsyy_t
  have hsxx_x := ((hasDerivAt_sin_mul k x).const_mul
    (2 * k * Real.sin (w * t))).mul_const (Real.sin (k * y))
  have hsyy_y := ((hasDerivAt_sin_mul k y).const_mul
    (-2 * k * Real.sin (w * t))).mul_const (Real.sin (k * x))
  have hvx_x := (hasDerivAt_cos_mul k x).const_mul (-w * Real.cos (w * t) * Real.sin (k * y))
  have hvx_y := ((hasDerivAt_sin_mul k y).const_mul
    (-w * Real.cos (w * t))).mul_const (Real.cos (k * x))
  have hvy_x := (hasDerivAt_sin_mul k x).const_mul (w * Real.cos (w * t) * Real.cos (k * y))
  have hvy_y := ((hasDerivAt_cos_mul k y).const_mul
    (w * Real.cos (w * t))).mul_const (Real.sin (k * x))
  refine ⟨_, _, _, 0, 0, _, _, _, _, _, stressTensor2D sxx_t 0 syy_t,
    hvxt, hvyt, hσt, hsxx_x, hasDerivAt_const y 0, hasDerivAt_const x 0, hsyy_y,
    hvx_x, hvx_y, hvy_x, hvy_y, ?_, ?_, ?_, ?_, ?_⟩
  · calc 1 * ((-w * (-w * Real.sin (w * t))) * Real.sin (k * y) * Real.cos (k * x))
        = w ^ 2 * Real.sin (w * t) * Real.sin (k * y) * Real.cos (k * x) := by ring
      _ = _ := by rw [hw2]; ring
  · calc 1 * ((w * (-w * Real.sin (w * t))) * Real.cos (k * y) * Real.sin (k * x))
        = -(w ^ 2) * Real.sin (w * t) * Real.cos (k * y) * Real.sin (k * x) := by ring
      _ = _ := by rw [hw2]; ring
  · simp only [Fin.sum_univ_two, stressTensor2D_zero_zero, stressTensor2D_zero_one,
      stressTensor2D_one_zero, stressTensor2D_one_one, isotropicCompliance2D_val_0000,
      isotropicCompliance2D_val_0011, isotropicCompliance2D_val_mixed, sxx_t, syy_t]
    field_simp [hlam1.ne']; ring
  · simp only [Fin.sum_univ_two, stressTensor2D_zero_zero, stressTensor2D_zero_one,
      stressTensor2D_one_zero, stressTensor2D_one_one, isotropicCompliance2D_val_shear,
      isotropicCompliance2D_val_mixed]; ring
  · simp only [Fin.sum_univ_two, stressTensor2D_zero_zero, stressTensor2D_zero_one,
      stressTensor2D_one_zero, stressTensor2D_one_one, isotropicCompliance2D_val_1100,
      isotropicCompliance2D_val_1111, isotropicCompliance2D_val_mixed, sxx_t, syy_t]
    field_simp [hlam1.ne']; ring

/-- Exact satisfaction of all four homogeneous free-surface boundary conditions on $[0, 1]^2$ by
the 2D elastic manufactured stress fields: $\sigma_{xx} = \sigma_{xy} = 0$ at $x \in \{0, 1\}$
and $\sigma_{xy} = \sigma_{yy} = 0$ at $y \in \{0, 1\}$. -/
theorem manufacturedElastic_freeSurface :
    (∀ t : ℝ, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      manufacturedElasticSxx t 0 y = 0 ∧ manufacturedElasticSxy t 0 y = 0 ∧
        manufacturedElasticSxx t 1 y = 0 ∧ manufacturedElasticSxy t 1 y = 0) ∧
    (∀ t : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      manufacturedElasticSxy t x 0 = 0 ∧ manufacturedElasticSyy t x 0 = 0 ∧
        manufacturedElasticSxy t x 1 = 0 ∧ manufacturedElasticSyy t x 1 = 0) :=
  ⟨fun t y _ ↦ by simp [manufacturedElasticSxx, manufacturedElasticSxy, manufacturedElasticK],
   fun t x _ ↦ by simp [manufacturedElasticSyy, manufacturedElasticSxy, manufacturedElasticK]⟩

/-- Joint satisfaction of all hypotheses of `continuousElasticEnergy2D_conserved_of_freeSurface`,
exact constancy in time, and strict positivity ($= 2\pi^2 > 0$) of `continuousElasticEnergy2D`
for the 2D elastic smooth manufactured solution on $[0, 1]^2$ for every $\lambda > -1$. -/
theorem continuousElasticEnergy2D_manufacturedElastic {lam : ℝ} (hlam : -1 < lam) (t : ℝ) :
    HasDerivAt
      (fun τ ↦ continuousElasticEnergy2D (fun _ _ ↦ 1) (fun _ _ ↦ isotropicCompliance2D lam 1)
        0 1 0 1 (manufacturedElasticVx τ) (manufacturedElasticVy τ)
        (manufacturedElasticSxx τ) (manufacturedElasticSxy τ) (manufacturedElasticSyy τ)) 0 t ∧
    continuousElasticEnergy2D (fun _ _ ↦ 1) (fun _ _ ↦ isotropicCompliance2D lam 1)
      0 1 0 1 (manufacturedElasticVx t) (manufacturedElasticVy t)
      (manufacturedElasticSxx t) (manufacturedElasticSxy t) (manufacturedElasticSyy t) =
      2 * Real.pi ^ 2 ∧
    0 < continuousElasticEnergy2D (fun _ _ ↦ 1) (fun _ _ ↦ isotropicCompliance2D lam 1)
      0 1 0 1 (manufacturedElasticVx t) (manufacturedElasticVy t)
      (manufacturedElasticSxx t) (manufacturedElasticSxy t) (manufacturedElasticSyy t) := by
  have hvx_s : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ manufacturedElasticVx p.1 p.2.1 p.2.2) := by
    dsimp only [manufacturedElasticVx]; fun_prop
  have hvy_s : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ manufacturedElasticVy p.1 p.2.1 p.2.2) := by
    dsimp only [manufacturedElasticVy]; fun_prop
  have hsxx_s : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ manufacturedElasticSxx p.1 p.2.1 p.2.2) := by
    dsimp only [manufacturedElasticSxx]; fun_prop
  have hsxy_s : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ manufacturedElasticSxy p.1 p.2.1 p.2.2) := by
    dsimp only [manufacturedElasticSxy]; fun_prop
  have hsyy_s : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ manufacturedElasticSyy p.1 p.2.1 p.2.2) := by
    dsimp only [manufacturedElasticSyy]; fun_prop
  obtain ⟨hbc_x, hbc_y⟩ := manufacturedElastic_freeSurface
  obtain ⟨hderiv, hconst⟩ := continuousElasticEnergy2D_conserved_of_freeSurface
    (by norm_num) (by norm_num) continuousOn_const (fun _ _ _ _ ↦ continuousOn_const)
    hvx_s hvy_s hsxx_s hsxy_s hsyy_s
    (isTwoDimElasticSolution_manufacturedElastic hlam) hbc_x hbc_y
  have h0 : continuousElasticEnergy2D (fun _ _ ↦ 1) (fun _ _ ↦ isotropicCompliance2D lam 1)
      0 1 0 1 (manufacturedElasticVx 0) (manufacturedElasticVy 0)
      (manufacturedElasticSxx 0) (manufacturedElasticSxy 0) (manufacturedElasticSyy 0) =
      2 * Real.pi ^ 2 := by
    rw [continuousElasticEnergy2D_def]
    have hw2 : manufacturedElasticW ^ 2 = 8 * Real.pi ^ 2 := by
      rw [manufacturedElasticW_sq, manufacturedElasticK_def]; ring
    have hinner : ∀ x : ℝ, (∫ y in (0 : ℝ)..1,
        ((1 : ℝ) * ((manufacturedElasticVx 0 x y) ^ 2 + (manufacturedElasticVy 0 x y) ^ 2) +
          (isotropicCompliance2D lam 1).quadForm
            (stressTensor2D (manufacturedElasticSxx 0 x y) (manufacturedElasticSxy 0 x y)
              (manufacturedElasticSyy 0 x y)))) = 4 * Real.pi ^ 2 := by
      intro x
      have h_eq : (fun y : ℝ ↦
          (1 : ℝ) * ((manufacturedElasticVx 0 x y) ^ 2 + (manufacturedElasticVy 0 x y) ^ 2) +
            (isotropicCompliance2D lam 1).quadForm
              (stressTensor2D (manufacturedElasticSxx 0 x y) (manufacturedElasticSxy 0 x y)
                (manufacturedElasticSyy 0 x y))) =
          (fun y : ℝ ↦ 8 * Real.pi ^ 2 * (Real.cos (2 * Real.pi * x)) ^ 2 *
              (Real.sin (2 * Real.pi * y)) ^ 2 +
            8 * Real.pi ^ 2 * (Real.sin (2 * Real.pi * x)) ^ 2 *
              (Real.cos (2 * Real.pi * y)) ^ 2) := by
        ext y
        have hst0 : stressTensor2D (manufacturedElasticSxx 0 x y) (manufacturedElasticSxy 0 x y)
            (manufacturedElasticSyy 0 x y) = fun _ _ ↦ 0 := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [manufacturedElasticSxx, manufacturedElasticSxy, manufacturedElasticSyy]
        rw [hst0, Compliance2D.quadForm_zero, add_zero]
        dsimp only [manufacturedElasticVx, manufacturedElasticVy, manufacturedElasticK]
        rw [mul_zero, Real.cos_zero]
        linear_combination
          ((Real.cos (2 * Real.pi * x)) ^ 2 * (Real.sin (2 * Real.pi * y)) ^ 2 +
            (Real.sin (2 * Real.pi * x)) ^ 2 * (Real.cos (2 * Real.pi * y)) ^ 2) * hw2
      rw [h_eq, integral_standing_kinetic_slice]; ring
    simp_rw [hinner, intervalIntegral.integral_const]; ring
  have hval := (hconst t 0).trans h0
  exact ⟨hderiv t, hval, by rw [hval]; positivity⟩

end Papers.arxiv_2209_00713
