/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toru Kan, Rolando Magnanini, Michiaki
   Onodera, "The interior Backus problem: Local resolution in Hölder spaces", arXiv:2212.00413,
   https://arxiv.org/abs/2212.00413, DOI: https://doi.org/10.1016/j.jde.2023.10.050. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00413.ObliqueUniqueness
public import Papers.arxiv_2212_00413.PoissonKernelEstimates
public import Papers.arxiv_2212_00413.EquatorialGreenSolver
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Vertical Primitive, Decomposition Solver, and Alimov Integral Representation

This module constructs the vertical primitive `verticalPrimitive`
($W(x) = \int_0^{x_N} w(x', t)\,dt$), establishes its $C^1_N(\overline{B}) \cap C^\infty(B)$
regularity, equatorial multi-index derivative commutation, and Laplacian trace
$\Delta W(x) = \partial_{x_N} w(x', 0)$, and proves Propositions 2.6 and 2.7 of
Kan–Magnanini–Onodera (`arXiv:2212.00413`): existence, uniqueness, and explicit Alimov kernel
representation for the linearized oblique-derivative equator problem.

## Main declarations

* `Papers.arxiv_2212_00413.verticalPrimitive`,
  `Papers.arxiv_2212_00413.continuousOn_verticalPrimitive`,
  `Papers.arxiv_2212_00413.memC1LastClosedBall_verticalPrimitive`,
  `Papers.arxiv_2212_00413.contDiffOn_ball_verticalPrimitive`,
  `Papers.arxiv_2212_00413.multiDeriv_verticalPrimitive`,
  `Papers.arxiv_2212_00413.laplacian_verticalPrimitive_of_isBallDirichletSolution`.
* `Papers.arxiv_2212_00413.isObliqueEquatorSolution_verticalPrimitive_add_lift`,
  `Papers.arxiv_2212_00413.obliqueEquatorSol`,
  `Papers.arxiv_2212_00413.isObliqueEquatorSolution_obliqueEquatorSol`,
  `Papers.arxiv_2212_00413.existsUnique_isObliqueEquatorSolution`,
  `Papers.arxiv_2212_00413.eqOn_obliqueEquatorSol_of_isObliqueEquatorSolution`.
* `Papers.arxiv_2212_00413.alimovKernel`,
  `Papers.arxiv_2212_00413.obliqueEquatorSol_eq_alimovIntegral`,
  `Papers.arxiv_2212_00413.eq_alimovIntegral_of_isObliqueEquatorSolution`,
  `Papers.arxiv_2212_00413.alimov_integral_representation`,
  `Papers.arxiv_2212_00413.integral_alimovKernel_eq_lastCoord`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2212.00413`) Section 2.3,
equations , , ,
, , Proposition 2.6, and Proposition 2.7.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2212_00413

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff Interval Laplacian NNReal RealInnerProductSpace

variable {N : ℕ}
private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Vertical Primitive $W(x) = \int_0^{x_N} w(x', t)\,dt$ -/

/-- Vertical primitive $W(x) = \int_0^{x_N} w(x', t)\,dt$ integrating $w$ from the equatorial
hyperplane $\{x_N = 0\}$ to $x = (x', x_N)$. -/
def verticalPrimitive (hN : 1 ≤ N) (w : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∫ t in (0 : ℝ)..lastCoord hN x, w (equatorialJoin (equatorialProj x) t)

theorem verticalPrimitive_def (hN : 1 ≤ N) (w : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    verticalPrimitive hN w x =
      ∫ t in (0 : ℝ)..lastCoord hN x, w (equatorialJoin (equatorialProj x) t) := by rfl

@[simp] theorem verticalPrimitive_apply (hN : 1 ≤ N) (w : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    verticalPrimitive hN w x =
      ∫ t in (0 : ℝ)..lastCoord hN x, w (equatorialJoin (equatorialProj x) t) := by rfl

private lemma sq_le_of_mem_uIcc_zero {a t : ℝ} (ht : t ∈ Set.uIcc 0 a) : t ^ 2 ≤ a ^ 2 := by
  rcases le_total 0 a with ha | ha
  · rw [Set.uIcc_of_le ha] at ht; nlinarith [ht.1, ht.2]
  · rw [Set.uIcc_of_ge ha] at ht; nlinarith [ht.1, ht.2]

/-- Every point $(x', t)$ on the vertical segment between $(x', 0)$ and $x = (x', x_N)$ has
Euclidean norm at most $\|x\|$. -/
theorem norm_equatorialJoin_equatorialProj_le (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N))
    {t : ℝ} (ht : t ∈ Set.uIcc 0 (lastCoord hN x)) :
    ‖equatorialJoin (equatorialProj x) t‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_equatorialJoin hN,
    norm_sq_eq_equatorialProj_add_lastCoord hN x]
  linarith [sq_le_of_mem_uIcc_zero ht]

/-- Vertical segments from $\{x_N = 0\}$ to $x \in \overline{B}_R$ remain in $\overline{B}_R$. -/
theorem equatorialJoin_equatorialProj_mem_closedBall (hN : 1 ≤ N)
    {x : EuclideanSpace ℝ (Fin N)} {R : ℝ} (hx : x ∈ Metric.closedBall 0 R)
    {t : ℝ} (ht : t ∈ Set.uIcc 0 (lastCoord hN x)) :
    equatorialJoin (equatorialProj x) t ∈ Metric.closedBall 0 R :=
  mem_closedBall_zero_iff.mpr
    ((norm_equatorialJoin_equatorialProj_le hN x ht).trans (mem_closedBall_zero_iff.mp hx))

/-- Vertical segments from $\{x_N = 0\}$ to $x \in B_R$ remain in $B_R$. -/
theorem equatorialJoin_equatorialProj_mem_ball (hN : 1 ≤ N)
    {x : EuclideanSpace ℝ (Fin N)} {R : ℝ} (hx : x ∈ Metric.ball 0 R)
    {t : ℝ} (ht : t ∈ Set.uIcc 0 (lastCoord hN x)) :
    equatorialJoin (equatorialProj x) t ∈ Metric.ball 0 R :=
  mem_ball_zero_iff.mpr
    ((norm_equatorialJoin_equatorialProj_le hN x ht).trans_lt (mem_ball_zero_iff.mp hx))

/-- `verticalPrimitive` vanishes on the equatorial hyperplane $\{x_N = 0\}$. -/
theorem verticalPrimitive_eq_zero_of_lastCoord_eq_zero (hN : 1 ≤ N)
    (w : EuclideanSpace ℝ (Fin N) → ℝ) {x : EuclideanSpace ℝ (Fin N)}
    (hx : lastCoord hN x = 0) : verticalPrimitive hN w x = 0 := by simp [hx]

/-- `verticalPrimitive` vanishes on the unit equator $\mathcal{E}$. -/
theorem verticalPrimitive_eq_zero_of_mem_unitEquator (hN : 1 ≤ N)
    (w : EuclideanSpace ℝ (Fin N) → ℝ) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ unitEquator hN) : verticalPrimitive hN w x = 0 :=
  verticalPrimitive_eq_zero_of_lastCoord_eq_zero hN w ((mem_unitEquator_iff hN).mp hx).2

/-- Rescaled unit-interval representation $W(x) = x_N \int_0^1 w(x', s x_N)\,ds$. -/
theorem verticalPrimitive_eq_lastCoord_mul_integral (hN : 1 ≤ N)
    (w : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    verticalPrimitive hN w x =
      lastCoord hN x * ∫ s in (0 : ℝ)..1, w (shrinkLastCLM hN s x) := by
  set a := lastCoord hN x
  rcases eq_or_ne a 0 with ha | ha
  · simp [a, ha]
  · simp_rw [shrinkLastCLM_apply]
    rw [intervalIntegral.integral_comp_mul_right
      (fun t ↦ w (equatorialJoin (equatorialProj x) t)) ha,
      zero_mul, one_mul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ha, one_mul,
      verticalPrimitive_def]

private lemma integrable_one_comap_Icc :
    Integrable (fun _ : Set.Icc (0 : ℝ) 1 ↦ (1 : ℝ)) (Measure.comap Subtype.val volume) := by
  have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  rw [← map_comap_subtype_coe measurableSet_Icc] at h1
  exact (MeasurableEmbedding.subtype_coe measurableSet_Icc).integrable_map_iff.mp h1

private lemma contDiff_shrinkLast_uncurry (hN : 1 ≤ N) {n : ℕ∞ω} :
    ContDiff ℝ n (fun p : Euc N × ℝ ↦ shrinkLastCLM hN p.2 p.1) := by
  have hfun : (fun p : Euc N × ℝ ↦ shrinkLastCLM hN p.2 p.1) =
      fun p ↦ p.1 - ((1 - p.2) * lastCoordCLM hN p.1) • eLast hN := by
    ext p; simp [shrinkLastCLM_def, mul_smul]
  rw [hfun]
  exact contDiff_fst.sub (((contDiff_const.sub contDiff_snd).mul
    ((lastCoordCLM hN).contDiff.comp contDiff_fst)).smul contDiff_const)

private lemma mul_mem_uIcc_zero {a s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : s * a ∈ Set.uIcc 0 a := by
  rcases le_total 0 a with ha | ha
  · rw [Set.uIcc_of_le ha]; exact ⟨mul_nonneg hs.1 ha, mul_le_of_le_one_left ha hs.2⟩
  · rw [Set.uIcc_of_ge ha]
    exact ⟨by nlinarith [hs.1, hs.2], mul_nonpos_of_nonneg_of_nonpos hs.1 ha⟩

/-- If $w \in C(\overline{B})$, then `verticalPrimitive hN w` is continuous on $\overline{B}$. -/
theorem continuousOn_verticalPrimitive (hN : 1 ≤ N) {w : EuclideanSpace ℝ (Fin N) → ℝ}
    (hw : ContinuousOn w (Metric.closedBall 0 1)) :
    ContinuousOn (verticalPrimitive hN w) (Metric.closedBall 0 1) := by
  let S : Set (Euc N) := Metric.closedBall 0 1
  have hW : UniqueDiffOn ℝ (S ×ˢ Set.Icc (0 : ℝ) 1) :=
    (uniqueDiffOn_closedBall one_pos).prod (uniqueDiffOn_Icc zero_lt_one)
  have hF : ContDiffOn ℝ (0 : ℕ∞) (fun p : Euc N × ℝ ↦ w (shrinkLastCLM hN p.2 p.1))
      (S ×ˢ Set.Icc (0 : ℝ) 1) :=
    contDiffOn_zero.mpr (hw.comp (contDiff_shrinkLast_uncurry hN (n := 0)).continuous.continuousOn
      fun p hp ↦ by
        rw [shrinkLastCLM_apply]
        exact equatorialJoin_equatorialProj_mem_closedBall hN hp.1 (mul_mem_uIcc_zero hp.2))
  have hint_c : ContinuousOn (fun x ↦ ∫ s in (0 : ℝ)..1, w (shrinkLastCLM hN s x)) S := by
    have hsmul := (convex_closedBall (0 : Euc N) 1).contDiffOn_integral_smul_of_contDiffOn
      (μ := Measure.comap Subtype.val volume) (ι := (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ))
      (g := fun _ ↦ (1 : ℝ)) integrable_one_comap_Icc continuous_subtype_val
      (uniqueDiffOn_closedBall one_pos) hW hF (fun x hx t ↦ ⟨hx, t.2⟩)
    refine (contDiffOn_zero.mp hsmul).congr fun x _ ↦ ?_
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      ← integral_subtype_comap measurableSet_Icc]
    simp
  exact ((lastCoordCLM hN).continuous.continuousOn.mul hint_c).congr fun x _ ↦ by
    rw [Pi.mul_apply, lastCoordCLM_apply]
    exact verticalPrimitive_eq_lastCoord_mul_integral hN w x

private theorem hasDerivAt_verticalPrimitive_eLast_of_ball (hN : 1 ≤ N)
    {w : Euc N → ℝ} (hw : ContinuousOn w (Metric.ball 0 1)) {x : Euc N} (hx : x ∈ Metric.ball 0 1) :
    HasDerivAt (fun s : ℝ ↦ verticalPrimitive hN w (x + s • eLast hN)) (w x) 0 := by
  let γ : ℝ → Euc N := equatorialJoin (equatorialProj x)
  have hγ_cont : Continuous γ :=
    continuous_equatorialJoin.comp (continuous_const.prodMk continuous_id)
  let U : Set ℝ := γ ⁻¹' Metric.ball 0 1
  have hU_open : IsOpen U := isOpen_ball.preimage hγ_cont
  have ha_mem : lastCoord hN x ∈ U := by
    change equatorialJoin (equatorialProj x) (lastCoord hN x) ∈ Metric.ball 0 1
    rwa [equatorialJoin_equatorialProj_lastCoord]
  let g : ℝ → ℝ := w ∘ γ
  have hg_contU : ContinuousOn g U := hw.comp hγ_cont.continuousOn fun _ ht ↦ ht
  have hg_int : IntervalIntegrable g volume 0 (lastCoord hN x) :=
    (hg_contU.mono fun _ ht ↦ equatorialJoin_equatorialProj_mem_ball hN hx ht).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter g (𝓝 (lastCoord hN x)) volume :=
    ⟨U, hU_open.mem_nhds ha_mem, hg_contU.aestronglyMeasurable hU_open.measurableSet⟩
  have hftc := (intervalIntegral.integral_hasStrictDerivAt_right hg_int hmeas
    (hg_contU.continuousAt (hU_open.mem_nhds ha_mem))).hasDerivAt
  have hgx : g (lastCoord hN x) = w x := by
    dsimp only [g, γ, Function.comp_apply]; rw [equatorialJoin_equatorialProj_lastCoord]
  rw [hgx] at hftc
  have hshift : HasDerivAt (fun s : ℝ ↦ lastCoord hN x + s) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (lastCoord hN x)
  have hcomp := hftc.comp_of_eq 0 hshift (add_zero _).symm
  have hfun : (fun s : ℝ ↦ verticalPrimitive hN w (x + s • eLast hN)) =
      (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, g t) ∘ (fun s : ℝ ↦ lastCoord hN x + s) := by
    funext s; dsimp only [Function.comp_apply, verticalPrimitive, g, γ]
    have hp : equatorialProj (x + s • eLast hN) = equatorialProj x := by
      rw [← equatorialProjCLM_apply, map_add, map_smul, equatorialProjCLM_apply,
        equatorialProjCLM_apply, equatorialProj_eLast, smul_zero, add_zero]
    have hl : lastCoord hN (x + s • eLast hN) = lastCoord hN x + s := by
      rw [← lastCoordCLM_apply, map_add, map_smul, lastCoordCLM_apply, lastCoordCLM_apply,
        lastCoord_eLast, smul_eq_mul, mul_one]
    rw [hp, hl]
  rw [hfun]; simpa using hcomp

/-- Fundamental theorem of calculus in the vertical direction: for $w \in C(\overline{B})$ and
$x \in B$, $\left.\frac{d}{ds}\right|_{s=0} W(x + s e_N) = w(x)$. -/
theorem hasDerivAt_verticalPrimitive_eLast (hN : 1 ≤ N) {w : EuclideanSpace ℝ (Fin N) → ℝ}
    (hw : ContinuousOn w (Metric.closedBall 0 1)) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ Metric.ball 0 1) :
    HasDerivAt (fun s : ℝ ↦ verticalPrimitive hN w (x + s • eLast hN)) (w x) 0 :=
  hasDerivAt_verticalPrimitive_eLast_of_ball hN (hw.mono ball_subset_closedBall) hx

/-- For $w \in C(\overline{B})$, `verticalPrimitive hN w` belongs to $C^1_N(\overline{B})$ with
`partialLastClosedBall` equal to $w$ throughout $\overline{B}$. -/
theorem memC1LastClosedBall_verticalPrimitive (hN : 1 ≤ N) {w : EuclideanSpace ℝ (Fin N) → ℝ}
    (hw : ContinuousOn w (Metric.closedBall 0 1)) :
    MemC1LastClosedBall hN (verticalPrimitive hN w) ∧
      Set.EqOn (partialLastClosedBall hN (verticalPrimitive hN w)) w (Metric.closedBall 0 1) := by
  refine ⟨(memC1LastClosedBall_def hN _).mpr ⟨continuousOn_verticalPrimitive hN hw,
    fun x hx ↦ (hasDerivAt_verticalPrimitive_eLast hN hw hx).differentiableAt,
    w, hw, fun x hx ↦ (hasDerivAt_verticalPrimitive_eLast hN hw hx).deriv⟩, ?_⟩
  rw [partialLastClosedBall_def]
  exact eqOn_closedBallExt_of_continuousOn hw fun x hx ↦
    (hasDerivAt_verticalPrimitive_eLast hN hw hx).deriv.symm

/-- Interior $C^n$ regularity ($n \in \mathbb{N}_\infty$) of `verticalPrimitive`: if
$w \in C^n(B)$, then $W \in C^n(B)$. -/
theorem contDiffOn_ball_verticalPrimitive (hN : 1 ≤ N) {n : ℕ∞}
    {w : EuclideanSpace ℝ (Fin N) → ℝ} (hw : ContDiffOn ℝ n w (Metric.ball 0 1)) :
    ContDiffOn ℝ n (verticalPrimitive hN w) (Metric.ball 0 1) := by
  let Φ : Euc N × ℝ → Euc N := fun p ↦ shrinkLastCLM hN p.2 p.1
  let W_open : Set (Euc N × ℝ) := Φ ⁻¹' Metric.ball 0 1
  have hW_open : IsOpen W_open :=
    isOpen_ball.preimage (contDiff_shrinkLast_uncurry hN (n := 0)).continuous
  have hF : ContDiffOn ℝ n (w ∘ Φ) W_open :=
    hw.comp (contDiff_shrinkLast_uncurry hN).contDiffOn fun _ hp ↦ hp
  have hint_cd : ContDiffOn ℝ n (fun x ↦ ∫ s in (0 : ℝ)..1, w (shrinkLastCLM hN s x))
      (Metric.ball 0 1) := by
    refine (TauCeti.contDiffOn_integral_smul_of_contDiffOn (n := n)
      (μ := Measure.comap Subtype.val volume) (ι := (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ))
      (g := fun _ ↦ (1 : ℝ)) integrable_one_comap_Icc continuous_subtype_val hW_open hF
      (U := Metric.ball 0 1) (fun x hx t ↦ by
        dsimp only [W_open, Φ]; rw [mem_preimage, shrinkLastCLM_apply]
        exact equatorialJoin_equatorialProj_mem_ball hN hx (mul_mem_uIcc_zero t.2))).congr
      fun x _ ↦ ?_
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      ← integral_subtype_comap measurableSet_Icc]
    simp [Φ]
  have hlast_cd : ContDiffOn ℝ n (lastCoordCLM hN) (Metric.ball 0 1) :=
    (lastCoordCLM hN).contDiff.contDiffOn
  exact (hlast_cd.mul hint_cd).congr fun x _ ↦ by
    rw [lastCoordCLM_apply]; exact verticalPrimitive_eq_lastCoord_mul_integral hN w x

/-- Interior $C^\infty$ regularity of `verticalPrimitive` when $w \in C^\infty(B)$. -/
theorem contDiffOn_ball_verticalPrimitive_of_contDiffOn_top (hN : 1 ≤ N)
    {w : EuclideanSpace ℝ (Fin N) → ℝ} (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (Metric.ball 0 1)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (verticalPrimitive hN w) (Metric.ball 0 1) :=
  contDiffOn_ball_verticalPrimitive hN hw

/-! ### Equatorial Multi-Index Derivatives and Laplacian of `verticalPrimitive` -/

private lemma equatorialJoin_proj_add_single_of_ne (hN : 1 ≤ N) {i : Fin N}
    (hi : i ≠ lastIdx hN) (x : Euc N) (r t : ℝ) :
    equatorialJoin (equatorialProj (x + r • EuclideanSpace.single i 1)) t =
      equatorialJoin (equatorialProj x) t + r • EuclideanSpace.single i 1 := by
  let ei : Euc N := EuclideanSpace.single i 1
  have hp : equatorialProj (equatorialJoin (equatorialProj x) t + r • ei) =
      equatorialProj (x + r • ei) := by
    rw [← equatorialProjCLM_apply, map_add, equatorialProjCLM_apply, equatorialProjCLM_apply,
      equatorialProj_equatorialJoin, ← equatorialProjCLM_apply (x + r • ei), map_add,
      equatorialProjCLM_apply, equatorialProjCLM_apply]
  have hl : lastCoord hN (equatorialJoin (equatorialProj x) t + r • ei) = t := by
    rw [← lastCoordCLM_apply, map_add, map_smul, lastCoordCLM_apply, lastCoordCLM_apply,
      lastCoord_equatorialJoin, lastCoord_single_ne hN hi, smul_eq_mul, mul_zero, add_zero]
  conv_rhs => rw [← equatorialJoin_equatorialProj_lastCoord hN
    (equatorialJoin (equatorialProj x) t + r • ei), hp, hl]

private lemma fderiv_verticalPrimitive_single_of_ne (hN : 1 ≤ N) {i : Fin N}
    (hi : i ≠ lastIdx hN) {g : Euc N → ℝ} (hg : ContDiffOn ℝ (1 : ℕ∞) g (Metric.ball 0 1))
    {x : Euc N} (hx : x ∈ Metric.ball 0 1) :
    fderiv ℝ (verticalPrimitive hN g) x (EuclideanSpace.single i 1) =
      verticalPrimitive hN (fun z ↦ fderiv ℝ g z (EuclideanSpace.single i 1)) x := by
  let ei : Euc N := EuclideanSpace.single i 1
  have hW_diff : DifferentiableAt ℝ (verticalPrimitive hN g) x :=
    ((contDiffOn_ball_verticalPrimitive hN hg).differentiableOn one_ne_zero x hx).differentiableAt
      (isOpen_ball.mem_nhds hx)
  have hline : HasDerivAt (fun r : ℝ ↦ x + r • ei) ei (0 : ℝ) := by
    simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const ei).const_add x
  have h1 : HasDerivAt (fun r : ℝ ↦ verticalPrimitive hN g (x + r • ei))
      (fderiv ℝ (verticalPrimitive hN g) x ei) 0 := by
    have hW0 : DifferentiableAt ℝ (verticalPrimitive hN g) (x + (0 : ℝ) • ei) := by
      simpa using hW_diff
    simpa [Function.comp_def] using hW0.hasFDerivAt.comp_hasDerivAt 0 hline
  let Ψ : ℝ × ℝ → Euc N := fun p ↦ equatorialJoin (equatorialProj x) p.2 + p.1 • ei
  have hΨ_cd : ContDiff ℝ (1 : ℕ∞) Ψ :=
    (contDiff_equatorialJoin.comp (contDiff_const.prodMk contDiff_snd)).add
      (contDiff_fst.smul contDiff_const)
  let U : Set (ℝ × ℝ) := Ψ ⁻¹' Metric.ball 0 1
  have hU_open : IsOpen U := isOpen_ball.preimage hΨ_cd.continuous
  have hG_cd : ContDiffOn ℝ 1 (g ∘ Ψ) U := hg.comp hΨ_cd.contDiffOn fun _ hp ↦ hp
  have hsub : {(0 : ℝ)} ×ˢ Set.uIcc 0 (lastCoord hN x) ⊆ U := by
    rintro ⟨r, t⟩ ⟨hr, ht⟩; rw [mem_singleton_iff] at hr; subst hr
    change equatorialJoin (equatorialProj x) t + (0 : ℝ) • ei ∈ Metric.ball 0 1
    simpa using equatorialJoin_equatorialProj_mem_ball hN hx ht
  have h2 := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hU_open hG_cd hsub).2
  have hfun : (fun r : ℝ ↦ verticalPrimitive hN g (x + r • ei)) =
      fun r : ℝ ↦ ∫ t in (0 : ℝ)..lastCoord hN x, (g ∘ Ψ) (r, t) := by
    funext r
    have hl : lastCoord hN (x + r • ei) = lastCoord hN x := by
      rw [← lastCoordCLM_apply, map_add, map_smul, lastCoordCLM_apply, lastCoordCLM_apply,
        lastCoord_single_ne hN hi, smul_eq_mul, mul_zero, add_zero]
    rw [verticalPrimitive_def, hl]
    exact intervalIntegral.integral_congr fun t _ ↦
      congrArg g (equatorialJoin_proj_add_single_of_ne hN hi x r t)
  rw [← hfun] at h2
  refine (h1.unique h2).trans ?_
  rw [verticalPrimitive_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have ht0 : ((0 : ℝ), t) ∈ U := hsub ⟨mem_singleton 0, ht⟩
  have hzt : equatorialJoin (equatorialProj x) t ∈ Metric.ball 0 1 := by simpa [U, Ψ] using ht0
  have hg_diff : DifferentiableAt ℝ g (equatorialJoin (equatorialProj x) t) :=
    (hg.differentiableOn one_ne_zero _ hzt).differentiableAt (isOpen_ball.mem_nhds hzt)
  have hG_diff : DifferentiableAt ℝ (g ∘ Ψ) (0, t) :=
    (hG_cd.differentiableOn one_ne_zero _ ht0).differentiableAt (hU_open.mem_nhds ht0)
  have hd_left : HasDerivAt (fun r : ℝ ↦ (g ∘ Ψ) (r, t)) (fderiv ℝ (g ∘ Ψ) (0, t) (1, 0)) 0 :=
    hG_diff.hasFDerivAt.comp_hasDerivAt 0
      (HasDerivAt.prodMk (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const (0 : ℝ) t))
  have hΨ_line : HasDerivAt (fun r : ℝ ↦ Ψ (r, t)) ei 0 := by
    simpa [Ψ, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const ei).const_add (equatorialJoin (equatorialProj x) t)
  have hΨ0 : Ψ (0, t) = equatorialJoin (equatorialProj x) t := by simp [Ψ]
  have hg0 : HasFDerivAt g (fderiv ℝ g (equatorialJoin (equatorialProj x) t)) (Ψ (0, t)) := by
    rw [hΨ0]; exact hg_diff.hasFDerivAt
  exact hd_left.unique (hg0.comp_hasDerivAt 0 hΨ_line)

/-- **Equatorial multi-index derivative commutation for `verticalPrimitive`:** for any multi-index
$\beta$ with $\beta_N = 0$ and $w \in C^{|\beta|}(B)$,
$D^\beta W(x) = \int_0^{x_N} D^\beta w(x', t)\,dt$ for every $x \in B$. -/
theorem multiDeriv_verticalPrimitive (hN : 1 ≤ N) {β : Fin N → ℕ}
    (hβ : β (lastIdx hN) = 0) {w : EuclideanSpace ℝ (Fin N) → ℝ}
    (hw : ContDiffOn ℝ (multiOrder β : ℕ) w (Metric.ball 0 1))
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.ball 0 1) :
    multiDeriv β (verticalPrimitive hN w) x =
      ∫ t in (0 : ℝ)..lastCoord hN x, multiDeriv β w (equatorialJoin (equatorialProj x) t) := by
  have hind : ∀ (m : ℕ) (γ : Fin N → ℕ), multiOrder γ = m → γ (lastIdx hN) = 0 →
      ContDiffOn ℝ (m : ℕ) w (Metric.ball 0 1) → ∀ y ∈ Metric.ball 0 1,
        multiDeriv γ (verticalPrimitive hN w) y = verticalPrimitive hN (multiDeriv γ w) y := by
    intro m
    induction m with
    | zero =>
      intro γ hγ _ _ y _
      have hγ0 : γ = 0 := funext fun i ↦
        Finset.sum_eq_zero_iff.mp (by simpa [multiOrder_def] using hγ) i (Finset.mem_univ i)
      subst hγ0; simp
    | succ m ih =>
      intro γ hγ hγN hwm y hy
      have hex : ∃ i : Fin N, 0 < γ i := by
        by_contra! h0
        have hz : multiOrder γ = 0 := by
          rw [multiOrder_def]; exact Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (h0 i)
        omega
      obtain ⟨i, hi_pos⟩ := hex
      have hi_ne : i ≠ lastIdx hN := fun h ↦ by subst h; omega
      let γ₀ : Fin N → ℕ := Function.update γ i (γ i - 1)
      have hsplit : γ = γ₀ + Pi.single i 1 := by
        ext j; by_cases hj : j = i
        · subst hj; simp [γ₀]; omega
        · simp [γ₀, hj]
      have hord₀ : multiOrder γ₀ = m := by
        have := congrArg multiOrder hsplit
        rw [multiOrder_add, multiOrder_single, hγ] at this; omega
      have hW_cd : ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞) (verticalPrimitive hN w) (Metric.ball 0 1) :=
        contDiffOn_ball_verticalPrimitive hN hwm
      have hW_at : ContDiffAt ℝ (multiOrder γ₀ + 1) (verticalPrimitive hN w) y := by
        rw [hord₀]; exact hW_cd.contDiffAt (isOpen_ball.mem_nhds hy)
      have hg_cd : ContDiffOn ℝ (1 : ℕ∞) (multiDeriv γ₀ w) (Metric.ball 0 1) := by
        have hiter : ContDiffOn ℝ (1 : ℕ∞) (iteratedFDeriv ℝ (multiOrder γ₀) w)
            (Metric.ball 0 1) := fun z hz ↦
          ((hwm.contDiffAt (isOpen_ball.mem_nhds hz)).iteratedFDeriv_right
            (i := multiOrder γ₀) (m := (1 : ℕ∞))
            (by rw [hord₀]; exact_mod_cast le_of_eq (add_comm 1 m))).contDiffWithinAt
        exact ((ContinuousMultilinearMap.apply ℝ _ ℝ
          (multiIndexTuple γ₀)).contDiff.comp_contDiffOn hiter).congr
          fun z _ ↦ multiDeriv_def γ₀ w z
      have hev : multiDeriv γ₀ (verticalPrimitive hN w) =ᶠ[𝓝 y]
          verticalPrimitive hN (multiDeriv γ₀ w) :=
        Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy) fun z hz ↦
          ih γ₀ hord₀ (by simp [γ₀, hi_ne.symm, hγN])
            (hwm.of_le (by exact_mod_cast Nat.le_succ m)) z hz
      rw [hsplit, multiDeriv_add_single γ₀ i hW_at, hev.fderiv_eq,
        fderiv_verticalPrimitive_single_of_ne hN hi_ne hg_cd hy, verticalPrimitive_def,
        verticalPrimitive_def]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      have hzt := equatorialJoin_equatorialProj_mem_ball hN hy ht
      exact (multiDeriv_add_single γ₀ i
        (by rw [hord₀]; exact hwm.contDiffAt (isOpen_ball.mem_nhds hzt))).symm
  exact hind (multiOrder β) β rfl hβ hw x hx

private lemma multiDeriv_single_lastIdx_verticalPrimitive (hN : 1 ≤ N)
    {w : Euc N → ℝ} (hw : ContDiffOn ℝ (1 : ℕ∞) w (Metric.ball 0 1))
    {y : Euc N} (hy : y ∈ Metric.ball 0 1) :
    multiDeriv (Pi.single (lastIdx hN) 1) (verticalPrimitive hN w) y = w y := by
  have hW_diff : DifferentiableAt ℝ (verticalPrimitive hN w) y :=
    ((contDiffOn_ball_verticalPrimitive hN hw).differentiableOn one_ne_zero y hy).differentiableAt
      (isOpen_ball.mem_nhds hy)
  rw [multiDeriv_single, ← eLast_def, ← deriv_add_smul_eLast_eq_fderiv hN hW_diff,
    (hasDerivAt_verticalPrimitive_eLast_of_ball hN hw.continuousOn hy).deriv]

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b ∧
      (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert j s hj ih =>
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hj_int := hf j (Finset.mem_insert_self j s)
    simp_rw [Finset.sum_insert hj]
    exact ⟨hj_int.add hs_int, (intervalIntegral.integral_add hj_int hs_int).trans (by rw [hs_eq])⟩

/-- **Laplacian of `verticalPrimitive` for any $C^2$ harmonic function $w$ on $B$:**
$\Delta W(x) = \partial_{x_N} w(x', 0)$ for all $x \in B$. -/
theorem laplacian_verticalPrimitive_of_harmonic (hN : 1 ≤ N)
    {w : EuclideanSpace ℝ (Fin N) → ℝ} (hw_cd : ContDiffOn ℝ 2 w (Metric.ball 0 1))
    (hw_lap : ∀ z ∈ Metric.ball 0 1, Δ w z = 0)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.ball 0 1) :
    Δ (verticalPrimitive hN w) x =
      multiDeriv (Pi.single (lastIdx hN) 1) w (equatorialJoin (equatorialProj x) 0) := by
  let iN := lastIdx hN
  let βN : Fin N → ℕ := Pi.single iN 1
  have h2βN : (2 • βN : Fin N → ℕ) = βN + βN := two_smul _ _
  have hw_cd2 : ContDiffOn ℝ (2 : ℕ∞) w (Metric.ball 0 1) := hw_cd
  have hW_cd2 : ContDiffOn ℝ (2 : ℕ∞) (verticalPrimitive hN w) (Metric.ball 0 1) :=
    contDiffOn_ball_verticalPrimitive hN hw_cd2
  have hlast_term : multiDeriv (2 • βN) (verticalPrimitive hN w) x = multiDeriv βN w x := by
    have hW_at : ContDiffAt ℝ (multiOrder βN + 1) (verticalPrimitive hN w) x := by
      rw [multiOrder_single]; exact hW_cd2.contDiffAt (isOpen_ball.mem_nhds hx)
    have hev : multiDeriv βN (verticalPrimitive hN w) =ᶠ[𝓝 x] w :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx) fun y hy ↦
        multiDeriv_single_lastIdx_verticalPrimitive hN (hw_cd2.of_le one_le_two) hy
    rw [h2βN, multiDeriv_add_single βN iN hW_at, hev.fderiv_eq, ← multiDeriv_single]
  have heq_terms : ∀ i ∈ Finset.univ.erase iN,
      multiDeriv (2 • Pi.single i 1) (verticalPrimitive hN w) x =
        ∫ t in (0 : ℝ)..lastCoord hN x,
          multiDeriv (2 • Pi.single i 1) w (equatorialJoin (equatorialProj x) t) := fun i hi ↦ by
    have hne : i ≠ lastIdx hN := Finset.ne_of_mem_erase hi
    have hβ0 : (2 • Pi.single i 1 : Fin N → ℕ) (lastIdx hN) = 0 := by
      rw [Pi.smul_apply, Pi.single_eq_of_ne hne.symm, smul_zero]
    have hord : multiOrder (2 • Pi.single i 1) = 2 := by
      rw [two_smul, multiOrder_add, multiOrder_single]
    exact multiDeriv_verticalPrimitive hN hβ0 (by rw [hord]; exact hw_cd) hx
  have hmd2_cont : ∀ i : Fin N, ContinuousOn
      (fun t : ℝ ↦ multiDeriv (2 • Pi.single i 1) w (equatorialJoin (equatorialProj x) t))
      (Set.uIcc 0 (lastCoord hN x)) := fun i ↦ by
    have hord : (multiOrder (2 • Pi.single i 1) : ℕ∞ω) ≤ 2 := by
      rw [two_smul, multiOrder_add, multiOrder_single]; norm_num
    have hc_iter := (hw_cd.continuousOn_iteratedFDerivWithin hord isOpen_ball.uniqueDiffOn).congr
      fun z hz ↦ (iteratedFDerivWithin_of_isOpen _ isOpen_ball hz).symm
    have hc_md : ContinuousOn (multiDeriv (2 • Pi.single i 1) w) (Metric.ball 0 1) :=
      ((ContinuousMultilinearMap.apply ℝ _ ℝ
        (multiIndexTuple (2 • Pi.single i 1))).continuous.comp_continuousOn hc_iter).congr
        fun z _ ↦ multiDeriv_def _ w z
    exact hc_md.comp (continuous_equatorialJoin.comp
      (continuous_const.prodMk continuous_id)).continuousOn
      fun t ht ↦ equatorialJoin_equatorialProj_mem_ball hN hx ht
  have hsum_eq : ∑ i ∈ Finset.univ.erase iN,
        multiDeriv (2 • Pi.single i 1) (verticalPrimitive hN w) x =
      ∫ t in (0 : ℝ)..lastCoord hN x,
        -multiDeriv (2 • βN) w (equatorialJoin (equatorialProj x) t) := by
    rw [Finset.sum_congr rfl heq_terms,
      ← (intervalIntegral_finset_sum (Finset.univ.erase iN)
        fun i _ ↦ (hmd2_cont i).intervalIntegrable).2]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have hlap := (laplacian_eq_sum_multiDeriv w _).symm.trans
      (hw_lap _ (equatorialJoin_equatorialProj_mem_ball hN hx ht))
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iN)] at hlap
    linarith
  have hftc : (∫ t in (0 : ℝ)..lastCoord hN x,
        multiDeriv (2 • βN) w (equatorialJoin (equatorialProj x) t)) =
      multiDeriv βN w x - multiDeriv βN w (equatorialJoin (equatorialProj x) 0) := by
    have he1 : equatorialJoin (0 : Euc (N - 1)) (1 : ℝ) = eLast hN := by
      refine PiLp.ext fun j ↦ ?_
      rw [equatorialJoin_def]
      by_cases hj : j = iN
      · subst hj; have : ¬ iN.1 < N - 1 := by rw [lastIdx_val]; omega
        change (if h : iN.1 < N - 1 then (0 : Euc (N - 1)) ⟨_, h⟩ else (1 : ℝ)) = eLast hN iN
        split_ifs; exact (eLast_apply_lastIdx hN).symm
      · have : j.1 < N - 1 := by
          have : j.1 ≠ iN.1 := fun h ↦ hj (Fin.ext h)
          rw [lastIdx_val] at this; omega
        change (if h : j.1 < N - 1 then (0 : Euc (N - 1)) ⟨_, h⟩ else (1 : ℝ)) = eLast hN j
        split_ifs; exact (eLast_apply_ne hN hj).symm
    have hd : ∀ t ∈ Set.uIcc 0 (lastCoord hN x),
        HasDerivAt (fun s : ℝ ↦ multiDeriv βN w (equatorialJoin (equatorialProj x) s))
          (multiDeriv (2 • βN) w (equatorialJoin (equatorialProj x) t)) t := fun t ht ↦ by
      have hzt := equatorialJoin_equatorialProj_mem_ball hN hx ht
      have hiter := (hw_cd.contDiffAt (isOpen_ball.mem_nhds hzt)).iteratedFDeriv_right
        (i := multiOrder βN) (m := 1) (by rw [multiOrder_single]; norm_num)
      have hg_cd : ContDiffAt ℝ 1 (multiDeriv βN w) (equatorialJoin (equatorialProj x) t) :=
        ((ContinuousMultilinearMap.apply ℝ _ ℝ
          (multiIndexTuple βN)).contDiff.contDiffAt.comp _ hiter).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun z ↦ multiDeriv_def βN w z)
      have hline : HasDerivAt (equatorialJoin (equatorialProj x)) (eLast hN) t := by
        simpa [Function.comp_def, equatorialJoinCLM_apply, he1] using
          (equatorialJoinCLM (N := N)).hasFDerivAt.comp_hasDerivAt t
            (HasDerivAt.prodMk (hasDerivAt_const t (equatorialProj x)) (hasDerivAt_id t))
      have hcomp := (hg_cd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t hline
      have hw_at : ContDiffAt ℝ (multiOrder βN + 1) w (equatorialJoin (equatorialProj x) t) := by
        rw [multiOrder_single]; exact hw_cd.contDiffAt (isOpen_ball.mem_nhds hzt)
      rwa [eLast_def, ← multiDeriv_add_single βN iN hw_at, ← h2βN] at hcomp
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hmd2_cont iN).intervalIntegrable
    rwa [equatorialJoin_equatorialProj_lastCoord] at hsub
  rw [laplacian_eq_sum_multiDeriv, ← Finset.add_sum_erase _ _ (Finset.mem_univ iN), hlast_term,
    hsum_eq, intervalIntegral.integral_neg, hftc]
  ring

/-- **Laplacian of `verticalPrimitive` for a unit-ball Dirichlet solution $w$:**
$\Delta W(x) = \partial_{x_N} w(x', 0)$ for all $x \in B$, expressed both as `multiDeriv` and as a
vertical directional `deriv`. -/
theorem laplacian_verticalPrimitive_of_isBallDirichletSolution (hN : 1 ≤ N)
    {φ w : EuclideanSpace ℝ (Fin N) → ℝ} (hw : IsBallDirichletSolution φ w)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.ball 0 1) :
    Δ (verticalPrimitive hN w) x =
        multiDeriv (Pi.single (lastIdx hN) 1) w (equatorialJoin (equatorialProj x) 0) ∧
      Δ (verticalPrimitive hN w) x =
        deriv (fun t : ℝ ↦ w (equatorialJoin (equatorialProj x) 0 + t • eLast hN)) 0 := by
  obtain ⟨_, hw_cd, hw_lap, _⟩ := (isBallDirichletSolution_def φ w).mp hw
  have h1 := laplacian_verticalPrimitive_of_harmonic hN hw_cd hw_lap hx
  refine ⟨h1, h1.trans ?_⟩
  have hz₀ := equatorialJoin_equatorialProj_mem_ball hN hx Set.left_mem_uIcc
  have hw_diff : DifferentiableAt ℝ w (equatorialJoin (equatorialProj x) 0) :=
    ((hw_cd.of_le one_le_two).differentiableOn one_ne_zero _ hz₀).differentiableAt
      (isOpen_ball.mem_nhds hz₀)
  rw [multiDeriv_single, ← eLast_def, deriv_add_smul_eLast_eq_fderiv hN hw_diff]

/-! ### Equatorial Normal-Derivative Source Bounds and Proposition 2.6 -/

/-- For any solution $w$ of `IsBallDirichletSolution φ w`, the equatorial normal derivative
$x' \mapsto \partial_{x_N} w(x', 0)$ is $C^\infty$ on $D = B_1(0) \subset \mathbb{R}^{N-1}$. -/
theorem contDiffOn_equatorialNormalDeriv_of_isBallDirichletSolution (hN : 1 ≤ N)
    {φ w : EuclideanSpace ℝ (Fin N) → ℝ} (hw : IsBallDirichletSolution φ w) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x' : EuclideanSpace ℝ (Fin (N - 1)) ↦
        multiDeriv (Pi.single (lastIdx hN) 1) w (equatorialJoin x' 0))
      (Metric.ball 0 1) := by
  have hw_top := contDiffOn_ball_of_isBallDirichletSolution hN hw
  have hfderiv : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ w) (Metric.ball 0 1) := fun z hz ↦
    ((hw_top.contDiffAt (isOpen_ball.mem_nhds hz)).fderiv_right
      (m := (⊤ : ℕ∞)) (by exact_mod_cast (le_top : (⊤ : ℕ∞) + 1 ≤ ⊤))).contDiffWithinAt
  let ev : (Euc N →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (lastIdx hN) 1)
  have hmd : ContDiffOn ℝ (⊤ : ℕ∞) (multiDeriv (Pi.single (lastIdx hN) 1) w) (Metric.ball 0 1) :=
    (ev.contDiff.comp_contDiffOn hfderiv).congr fun z _ ↦ multiDeriv_single (lastIdx hN) w z
  have hjoin : ContDiff ℝ (⊤ : ℕ∞) (fun x' : Euc (N - 1) ↦ equatorialJoin x' 0) :=
    contDiff_equatorialJoin.comp (contDiff_id.prodMk contDiff_const)
  refine hmd.comp hjoin.contDiffOn fun x' hx' ↦ ?_
  rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), norm_sq_equatorialJoin hN]
  have hx1 : ‖x'‖ < 1 := mem_ball_zero_iff.mp hx'
  nlinarith [norm_nonneg x']

private lemma exists_integral_abs_poissonNormalDeriv_mul_le (hN : 2 ≤ N) :
    ∃ C > 0, ∀ {φ : Euc N → ℝ}, ContinuousOn φ (Metric.sphere 0 1) →
      ∀ z' ∈ Metric.ball (0 : Euc (N - 1)) 1,
        ∫ y : Metric.sphere (0 : Euc N) 1,
          |multiDeriv (Pi.single (lastIdx (by omega)) 1)
            (fun u ↦ TauCeti.ballPoissonKernel N u y) (equatorialJoin z' 0) * φ y|
          ∂volume.toSphere ≤ C * supNormOn (Metric.sphere 0 1) φ * (1 - ‖z'‖)⁻¹ := by
  let β : Fin N → ℕ := Pi.single (lastIdx (by omega)) 1
  have hord : (multiOrder β : ℝ) = 1 := by simp [β]
  obtain ⟨C, hC_pos, hC_ne, hC_zero⟩ :=
    exists_integral_abs_multiDeriv_ballPoissonKernel_le hN β (κ := 0) le_rfl (by simp [hord])
  refine ⟨C, hC_pos, fun {φ} hφ z' hz' ↦ ?_⟩
  have hφ_bdd := bddAbove_abs_image_of_continuousOn (isCompact_sphere 0 1) hφ
  set z : Euc N := equatorialJoin z' 0
  have hz_norm : ‖z‖ = ‖z'‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_equatorialJoin (by omega),
      zero_pow (by norm_num), add_zero]
  have hz_ball : z ∈ Metric.ball 0 1 := by
    rw [mem_ball_zero_iff, hz_norm]; exact mem_ball_zero_iff.mp hz'
  have hk_int : ∫ y : Metric.sphere (0 : Euc N) 1,
      |multiDeriv β (fun u ↦ TauCeti.ballPoissonKernel N u y) z| ∂volume.toSphere ≤
        C * (1 - ‖z'‖)⁻¹ := by
    rw [← hz_norm]
    rcases eq_or_ne z 0 with h0 | hne
    · rw [h0, norm_zero, sub_zero, inv_one, mul_one]
      have he0 : eLast (by omega) ∈ Metric.sphere (0 : Euc N) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_eLast]
      simpa using hC_zero (eLast (by omega)) he0
    · simpa [hord, Real.rpow_neg_one] using hC_ne z hz_ball hne
  have hmd_c : Continuous fun y : Metric.sphere (0 : Euc N) 1 ↦
      multiDeriv β (fun u ↦ TauCeti.ballPoissonKernel N u y) z := by
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin (multiOrder β) ↦ Euc N) ℝ
      (multiIndexTuple β)
    have hc := (continuousOn_iteratedFDeriv_ballPoissonKernel_left (multiOrder β)).comp_continuous
      (continuous_id.prodMk continuous_const) fun y ↦ ⟨mem_univ y, hz_ball⟩
    exact (ev.continuous.comp hc).congr fun y ↦ (multiDeriv_def _ _ _).symm
  have hφ_c : Continuous fun y : Metric.sphere (0 : Euc N) 1 ↦ φ y :=
    hφ.comp_continuous continuous_subtype_val fun y ↦ y.2
  calc ∫ y : Metric.sphere (0 : Euc N) 1,
        |multiDeriv β (fun u ↦ TauCeti.ballPoissonKernel N u y) z * φ y| ∂volume.toSphere
      ≤ ∫ y : Metric.sphere (0 : Euc N) 1,
          |multiDeriv β (fun u ↦ TauCeti.ballPoissonKernel N u y) z| *
            supNormOn (Metric.sphere 0 1) φ ∂volume.toSphere :=
        integral_mono ((hmd_c.mul hφ_c).abs.integrable_of_hasCompactSupport (.of_compactSpace _))
          ((hmd_c.abs.mul continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _))
          fun y ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (abs_le_supNormOn hφ_bdd y.2) (abs_nonneg _)
    _ = (∫ y : Metric.sphere (0 : Euc N) 1,
          |multiDeriv β (fun u ↦ TauCeti.ballPoissonKernel N u y) z| ∂volume.toSphere) *
          supNormOn (Metric.sphere 0 1) φ := integral_mul_const _ _
    _ ≤ (C * (1 - ‖z'‖)⁻¹) * supNormOn (Metric.sphere 0 1) φ :=
        mul_le_mul_of_nonneg_right hk_int (supNormOn_nonneg _ _)
    _ = C * supNormOn (Metric.sphere 0 1) φ * (1 - ‖z'‖)⁻¹ := by ring

/-- Boundary blow-up bound $|\partial_{x_N} w(x', 0)| \le C |\varphi|_{0,\mathcal{S}}
(1 - \|x'\|)^{-1}$ on $D$ ($N \ge 2$) for any solution $w$ of `IsBallDirichletSolution φ w`, with
$C > 0$ depending only on $N$. -/
theorem exists_abs_equatorialNormalDeriv_le_of_isBallDirichletSolution (hN : 2 ≤ N) :
    ∃ C > 0, ∀ {φ w : EuclideanSpace ℝ (Fin N) → ℝ},
      IsBallDirichletSolution φ w →
      ∀ x' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (N - 1))) 1,
        |multiDeriv (Pi.single (lastIdx (by omega)) 1) w (equatorialJoin x' 0)| ≤
          C * supNormOn (Metric.sphere 0 1) φ * (1 - ‖x'‖)⁻¹ := by
  obtain ⟨C, hC_pos, hker⟩ := exists_integral_abs_poissonNormalDeriv_mul_le hN
  refine ⟨C, hC_pos, fun {φ w} hw x' hx' ↦ ?_⟩
  obtain ⟨hw_cont, _, _, hw_bdry⟩ := (isBallDirichletSolution_def φ w).mp hw
  have hφ : ContinuousOn φ (Metric.sphere 0 1) :=
    (hw_cont.mono sphere_subset_closedBall).congr fun y hy ↦ (hw_bdry y hy).symm
  have hx_ball : equatorialJoin x' 0 ∈ Metric.ball (0 : Euc N) 1 := by
    rw [equatorialJoin_mem_ball_iff (by omega) zero_lt_one]
    have hx1 : ‖x'‖ < 1 := mem_ball_zero_iff.mp hx'
    simpa [sq_lt_one_iff₀ (norm_nonneg x')] using hx1
  rw [multiDeriv_of_isBallDirichletSolution (by omega) _ hw hx_ball]
  exact abs_integral_le_integral_abs.trans (hker hφ x' hx')

/-- Continuity on $\partial D$ of `restrictEquatorialFn ψ` when $\psi \in C(\mathcal{E})$. -/
theorem continuousOn_restrictEquatorialFn (hN : 1 ≤ N) {ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hψ : ContinuousOn ψ (unitEquator hN)) :
    ContinuousOn (restrictEquatorialFn ψ)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (N - 1))) 1) :=
  (hψ.comp (continuous_equatorialJoin.comp (continuous_id.prodMk continuous_const)).continuousOn
    fun x' hx' ↦ (equatorialJoin_zero_mem_unitEquator_iff hN x').mpr
      (mem_sphere_zero_iff_norm.mp hx')).congr fun x' _ ↦ restrictEquatorialFn_apply ψ x'

/-- Existence and uniqueness of the equatorial Poisson problem (2.5) for any
unit-ball Dirichlet solution $w$ and equatorial data $\psi \in C(\mathcal{E})$ ($N \ge 3$). -/
theorem existsUnique_equatorialPoissonSolution_of_isBallDirichletSolution (hN : 3 ≤ N)
    {φ ψ w : EuclideanSpace ℝ (Fin N) → ℝ} (hw : IsBallDirichletSolution φ w)
    (hψ : ContinuousOn ψ (unitEquator (by omega))) :
    ∃ Z : EuclideanSpace ℝ (Fin (N - 1)) → ℝ,
      IsEquatorialPoissonSolution
        (fun x' ↦ multiDeriv (Pi.single (lastIdx (by omega)) 1) w (equatorialJoin x' 0))
        (restrictEquatorialFn ψ) Z ∧
      ∀ Z', IsEquatorialPoissonSolution
        (fun x' ↦ multiDeriv (Pi.single (lastIdx (by omega)) 1) w (equatorialJoin x' 0))
        (restrictEquatorialFn ψ) Z' → Set.EqOn Z' Z (Metric.closedBall 0 1) := by
  obtain ⟨C, hC_pos, hbd⟩ := exists_abs_equatorialNormalDeriv_le_of_isBallDirichletSolution
    (N := N) (by omega)
  have hf_cd : ContDiffOn ℝ 2
      (fun x' : Euc (N - 1) ↦
        multiDeriv (Pi.single (lastIdx (by omega)) 1) w (equatorialJoin x' 0))
      (Metric.ball 0 1) :=
    (contDiffOn_equatorialNormalDeriv_of_isBallDirichletSolution (by omega) hw).of_le
      (by simp : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞))
  obtain ⟨Z, hZ_sol, _, hZ_uniq⟩ := existsUnique_equatorialPoissonSolution hN hf_cd
    (mul_nonneg hC_pos.le (supNormOn_nonneg _ _)) (hbd hw)
    (continuousOn_restrictEquatorialFn (by omega) hψ)
  exact ⟨Z, hZ_sol, hZ_uniq⟩

/-- Addition preserves `MemC1LastClosedBall` and adds `partialLastClosedBall` on $\overline{B}$. -/
theorem memC1LastClosedBall_add (hN : 1 ≤ N) {v₁ v₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv₁ : MemC1LastClosedBall hN v₁) (hv₂ : MemC1LastClosedBall hN v₂) :
    MemC1LastClosedBall hN (v₁ + v₂) ∧
      Set.EqOn (partialLastClosedBall hN (v₁ + v₂))
        (fun x ↦ partialLastClosedBall hN v₁ x + partialLastClosedBall hN v₂ x)
        (Metric.closedBall 0 1) := by
  have hc : ContinuousOn (v₁ + v₂) (Metric.closedBall 0 1) :=
    ((memC1LastClosedBall_def hN v₁).mp hv₁).1.add ((memC1LastClosedBall_def hN v₂).mp hv₂).1
  have hg : ContinuousOn (fun x ↦ partialLastClosedBall hN v₁ x + partialLastClosedBall hN v₂ x)
      (Metric.closedBall 0 1) :=
    (continuousOn_partialLastClosedBall hN hv₁).add (continuousOn_partialLastClosedBall hN hv₂)
  have hhd : ∀ x ∈ Metric.ball 0 1, HasDerivAt (fun t : ℝ ↦ (v₁ + v₂) (x + t • eLast hN))
      (partialLastClosedBall hN v₁ x + partialLastClosedBall hN v₂ x) 0 := fun x hx ↦
    (hasDerivAt_add_smul_eLast_zero hN hv₁ hx).add (hasDerivAt_add_smul_eLast_zero hN hv₂ hx)
  refine ⟨(memC1LastClosedBall_def hN _).mpr ⟨hc, fun x hx ↦ (hhd x hx).differentiableAt,
    _, hg, fun x hx ↦ (hhd x hx).deriv⟩, ?_⟩
  rw [partialLastClosedBall_def]
  exact eqOn_closedBallExt_of_continuousOn hg fun x hx ↦ (hhd x hx).deriv.symm

/-- Pulling back $Z \in C(\overline{D})$ via `liftEquatorialFn` produces a function in
$C^1_N(\overline{B})$ with identically zero normal-axis derivative on $\overline{B}$. -/
theorem memC1LastClosedBall_liftEquatorialFn (hN : 1 ≤ N)
    {Z : EuclideanSpace ℝ (Fin (N - 1)) → ℝ} (hZ : ContinuousOn Z (Metric.closedBall 0 1)) :
    MemC1LastClosedBall hN (liftEquatorialFn Z) ∧
      Set.EqOn (partialLastClosedBall hN (liftEquatorialFn Z)) (fun _ ↦ 0)
        (Metric.closedBall 0 1) := by
  have hc : ContinuousOn (liftEquatorialFn Z) (Metric.closedBall 0 1) :=
    (hZ.comp (equatorialProjCLM (N := N)).continuous.continuousOn fun x hx ↦ by
      rw [mem_closedBall_zero_iff, equatorialProjCLM_apply]
      exact (norm_equatorialProj_le x).trans (mem_closedBall_zero_iff.mp hx)).congr
      fun x _ ↦ by simp
  have hhd : ∀ x ∈ Metric.ball (0 : Euc N) 1,
      HasDerivAt (fun t : ℝ ↦ liftEquatorialFn Z (x + t • eLast hN)) 0 0 := fun x _ ↦ by
    have hconst : (fun t : ℝ ↦ liftEquatorialFn Z (x + t • eLast hN)) =
        fun _ ↦ Z (equatorialProj x) := funext fun t ↦ by
      simp only [liftEquatorialFn_apply]
      rw [← equatorialProjCLM_apply, map_add, map_smul, equatorialProjCLM_apply,
        equatorialProjCLM_apply, equatorialProj_eLast, smul_zero, add_zero]
    rw [hconst]; exact hasDerivAt_const 0 _
  refine ⟨(memC1LastClosedBall_def hN _).mpr ⟨hc, fun x hx ↦ (hhd x hx).differentiableAt,
    fun _ ↦ 0, continuousOn_const, fun x hx ↦ (hhd x hx).deriv⟩, ?_⟩
  rw [partialLastClosedBall_def]
  exact eqOn_closedBallExt_of_continuousOn continuousOn_const fun x hx ↦ (hhd x hx).deriv.symm

private lemma equatorialProj_single_cast (j : Fin (N - 1)) :
    equatorialProj (EuclideanSpace.single ⟨j.1, by omega⟩ (1 : ℝ)) =
      EuclideanSpace.single j (1 : ℝ) := by
  refine PiLp.ext fun k ↦ ?_
  rw [equatorialProj_apply]
  by_cases hkj : k = j
  · subst hkj; simp
  · have hne : (⟨k.1, by omega⟩ : Fin N) ≠ ⟨j.1, by omega⟩ := fun h ↦
      hkj (Fin.ext (by simpa using congrArg Fin.val h))
    simp [hne, hkj]

/-- The $N$-dimensional Laplacian of `liftEquatorialFn Z` at $x$ equals the $(N-1)$-dimensional
Laplacian $\Delta_{x'} Z(x')$ when $Z$ is $C^2$ at $x' = \mathrm{equatorialProj}\,x$. -/
theorem laplacian_liftEquatorialFn (hN : 1 ≤ N) {Z : EuclideanSpace ℝ (Fin (N - 1)) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hZ : ContDiffAt ℝ 2 Z (equatorialProj x)) :
    Δ (liftEquatorialFn Z) x = Δ Z (equatorialProj x) := by
  let P := equatorialProjCLM (N := N)
  have hZ_P : ContDiffAt ℝ (2 : ℕ) Z (P x) := by rwa [equatorialProjCLM_apply]
  have hlift_eq : liftEquatorialFn Z = Z ∘ P := funext fun y ↦ by simp [P]
  have hZ_at_near : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (2 : ℕ) Z (P y) :=
    P.continuous.continuousAt.eventually (hZ_P.eventually (by simp))
  have hfderiv_pull : ∀ {g : Euc (N - 1) → ℝ} {y : Euc N}, DifferentiableAt ℝ g (P y) →
      ∀ v : Euc N, fderiv ℝ (g ∘ P) y v = fderiv ℝ g (P y) (P v) := fun hg v ↦
    congrArg (fun L : Euc N →L[ℝ] ℝ ↦ L v) (hg.hasFDerivAt.comp _ P.hasFDerivAt).fderiv
  have hlast_zero : multiDeriv (2 • Pi.single (lastIdx hN) 1) (liftEquatorialFn Z) x = 0 := by
    let βN : Fin N → ℕ := Pi.single (lastIdx hN) 1
    have hlift_cd : ContDiffAt ℝ (multiOrder βN + 1) (liftEquatorialFn Z) x := by
      rw [multiOrder_single, hlift_eq]; exact hZ_P.comp x P.contDiff.contDiffAt
    have hev0 : multiDeriv βN (liftEquatorialFn Z) =ᶠ[𝓝 x] (fun _ ↦ 0) := by
      filter_upwards [hZ_at_near] with y hy
      rw [multiDeriv_single, hlift_eq,
        hfderiv_pull ((hy.of_le one_le_two).differentiableAt one_ne_zero), ← eLast_def]
      change fderiv ℝ Z (P y) (equatorialProjCLM (eLast hN)) = 0
      rw [equatorialProjCLM_apply (eLast hN), equatorialProj_eLast, map_zero]
    rw [two_smul, multiDeriv_add_single βN (lastIdx hN) hlift_cd, hev0.fderiv_eq,
      fderiv_const_apply, zero_apply]
  have heq_coord : ∀ j : Fin (N - 1),
      multiDeriv (2 • Pi.single ⟨j.1, by omega⟩ 1) (liftEquatorialFn Z) x =
        multiDeriv (2 • Pi.single j 1) Z (equatorialProj x) := fun j ↦ by
    let ij : Fin N := ⟨j.1, by omega⟩
    let βj : Fin N → ℕ := Pi.single ij 1
    let γj : Fin (N - 1) → ℕ := Pi.single j 1
    have hP_ij : P (EuclideanSpace.single ij 1) = EuclideanSpace.single j 1 := by
      change equatorialProjCLM (EuclideanSpace.single ⟨j.1, _⟩ 1) = _
      rw [equatorialProjCLM_apply, equatorialProj_single_cast]
    have hlift_cd : ContDiffAt ℝ (multiOrder βj + 1) (liftEquatorialFn Z) x := by
      rw [multiOrder_single, hlift_eq]; exact hZ_P.comp x P.contDiff.contDiffAt
    have hev1 : multiDeriv βj (liftEquatorialFn Z) =ᶠ[𝓝 x] (multiDeriv γj Z ∘ P) := by
      filter_upwards [hZ_at_near] with y hy
      rw [multiDeriv_single, Function.comp_apply, multiDeriv_single, hlift_eq,
        hfderiv_pull ((hy.of_le one_le_two).differentiableAt one_ne_zero), hP_ij]
    have hγj_diff : DifferentiableAt ℝ (multiDeriv γj Z) (P x) := by
      have hiter := hZ_P.iteratedFDeriv_right (i := multiOrder γj) (m := 1)
        (by rw [multiOrder_single]; norm_num)
      exact (((ContinuousMultilinearMap.apply ℝ _ ℝ
        (multiIndexTuple γj)).contDiff.contDiffAt.comp _ hiter).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z' ↦ multiDeriv_def γj Z z')).differentiableAt one_ne_zero
    have hZ_ord : ContDiffAt ℝ (multiOrder γj + 1) Z (equatorialProj x) := by
      rw [multiOrder_single]; exact hZ
    rw [two_smul, multiDeriv_add_single βj ij hlift_cd, hev1.fderiv_eq,
      hfderiv_pull hγj_diff, hP_ij]
    change fderiv ℝ (multiDeriv γj Z) (equatorialProjCLM x) (EuclideanSpace.single j 1) = _
    rw [equatorialProjCLM_apply, ← multiDeriv_add_single γj j hZ_ord, ← two_smul ℕ γj]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  rw [laplacian_eq_sum_multiDeriv, laplacian_eq_sum_multiDeriv, Fin.sum_univ_castSucc]
  have hlast_idx : Fin.last m = lastIdx hN := Fin.ext (by simp [lastIdx_val])
  rw [hlast_idx, hlast_zero, add_zero]
  exact Finset.sum_congr rfl fun j _ ↦ heq_coord j

/-- **Proposition 2.6 (representation formula, `prop:representation0`)**: if $w$ solves the
unit-ball Dirichlet problem (2.1) with boundary data $\varphi$ and $Z$ solves the equatorial
Poisson problem (2.5) with source $\partial_{x_N} w(\cdot, 0)$ and boundary data
`restrictEquatorialFn ψ`, then $v(x) = W(x) + Z(x')$ solves `IsObliqueEquatorSolution`. -/
theorem isObliqueEquatorSolution_verticalPrimitive_add_lift (hN : 1 ≤ N)
    {φ ψ w : EuclideanSpace ℝ (Fin N) → ℝ} {Z : EuclideanSpace ℝ (Fin (N - 1)) → ℝ}
    (hw : IsBallDirichletSolution φ w)
    (hZ : IsEquatorialPoissonSolution
      (fun x' ↦ multiDeriv (Pi.single (lastIdx hN) 1) w (equatorialJoin x' 0))
      (restrictEquatorialFn ψ) Z) :
    IsObliqueEquatorSolution hN φ ψ
      (fun x ↦ verticalPrimitive hN w x + liftEquatorialFn Z x) := by
  obtain ⟨hw_cont, hw_cd, hw_lap, hw_sph⟩ := (isBallDirichletSolution_def φ w).mp hw
  obtain ⟨hZ_cont, hZ_cd, hZ_lap, hZ_sph⟩ := (isEquatorialPoissonSolution_def _ _ Z).mp hZ
  obtain ⟨hW_c1, hW_p⟩ := memC1LastClosedBall_verticalPrimitive hN hw_cont
  obtain ⟨hL_c1, hL_p⟩ := memC1LastClosedBall_liftEquatorialFn hN hZ_cont
  obtain ⟨hv_c1, hv_p⟩ := memC1LastClosedBall_add hN hW_c1 hL_c1
  have hW_cd2 : ContDiffOn ℝ 2 (verticalPrimitive hN w) (Metric.ball 0 1) :=
    contDiffOn_ball_verticalPrimitive (n := 2) hN hw_cd
  have hL_cd2 : ContDiffOn ℝ 2 (liftEquatorialFn Z) (Metric.ball 0 1) :=
    (hZ_cd.comp (equatorialProjCLM (N := N)).contDiff.contDiffOn fun x hx ↦ by
      rw [mem_ball_zero_iff, equatorialProjCLM_apply]
      exact (norm_equatorialProj_le x).trans_lt (mem_ball_zero_iff.mp hx)).congr
      fun x _ ↦ by simp
  rw [isObliqueEquatorSolution_def]
  refine ⟨hv_c1, hW_cd2.add hL_cd2, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hx' : equatorialProj x ∈ Metric.ball 0 1 :=
      mem_ball_zero_iff.mpr ((norm_equatorialProj_le x).trans_lt (mem_ball_zero_iff.mp hx))
    change Δ (verticalPrimitive hN w + liftEquatorialFn Z) x = 0
    rw [(hW_cd2.contDiffAt (isOpen_ball.mem_nhds hx)).laplacian_add
      (hL_cd2.contDiffAt (isOpen_ball.mem_nhds hx)),
      laplacian_verticalPrimitive_of_harmonic hN hw_cd hw_lap hx,
      laplacian_liftEquatorialFn hN (hZ_cd.contDiffAt (isOpen_ball.mem_nhds hx'))]
    linarith [hZ_lap (equatorialProj x) hx']
  · change partialLastClosedBall hN (verticalPrimitive hN w + liftEquatorialFn Z) x = φ x
    rw [hv_p (sphere_subset_closedBall hx)]
    dsimp only
    rw [hW_p (sphere_subset_closedBall hx), hL_p (sphere_subset_closedBall hx), add_zero,
      hw_sph x hx]
  · obtain ⟨hx_sph, hx_last⟩ := (mem_unitEquator_iff hN).mp hx
    have hx'_sph : equatorialProj x ∈ Metric.sphere 0 1 := by
      rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow]
      have hsq := norm_sq_eq_equatorialProj_add_lastCoord hN x
      rw [mem_sphere_zero_iff_norm.mp hx_sph, hx_last] at hsq; linarith
    rw [verticalPrimitive_eq_zero_of_mem_unitEquator hN w hx, zero_add, liftEquatorialFn_apply,
      hZ_sph (equatorialProj x) hx'_sph, restrictEquatorialFn_apply, ← hx_last,
      equatorialJoin_equatorialProj_lastCoord hN x]

/-- Variant of Proposition 2.6 for equatorial boundary data given directly on $\mathbb{R}^{N-1}$
via `liftEquatorialFn ψ'`. -/
theorem isObliqueEquatorSolution_verticalPrimitive_add_lift' (hN : 1 ≤ N)
    {φ w : EuclideanSpace ℝ (Fin N) → ℝ} {ψ' Z : EuclideanSpace ℝ (Fin (N - 1)) → ℝ}
    (hw : IsBallDirichletSolution φ w)
    (hZ : IsEquatorialPoissonSolution
      (fun x' ↦ multiDeriv (Pi.single (lastIdx hN) 1) w (equatorialJoin x' 0)) ψ' Z) :
    IsObliqueEquatorSolution hN φ (liftEquatorialFn ψ')
      (fun x ↦ verticalPrimitive hN w x + liftEquatorialFn Z x) := by
  refine isObliqueEquatorSolution_verticalPrimitive_add_lift hN hw ?_
  rwa [funext (restrictEquatorialFn_liftEquatorialFn ψ')]

/-- **Proposition 2.6 (uniqueness of the $W + Z$ representation, `prop:representation0`)**: for
$N \ge 2$, every solution $v'$ of `IsObliqueEquatorSolution` agrees on $\overline{B}$ with
$W(x) + Z(x')$. -/
theorem eqOn_verticalPrimitive_add_lift_of_isObliqueEquatorSolution (hN : 2 ≤ N)
    {φ ψ w v' : EuclideanSpace ℝ (Fin N) → ℝ} {Z : EuclideanSpace ℝ (Fin (N - 1)) → ℝ}
    (hw : IsBallDirichletSolution φ w)
    (hZ : IsEquatorialPoissonSolution
      (fun x' ↦ multiDeriv (Pi.single (lastIdx (by omega)) 1) w (equatorialJoin x' 0))
      (restrictEquatorialFn ψ) Z)
    (hv' : IsObliqueEquatorSolution (by omega) φ ψ v') :
    Set.EqOn v' (fun x ↦ verticalPrimitive (by omega) w x + liftEquatorialFn Z x)
      (Metric.closedBall 0 1) :=
  oblique_equator_unique hN hv' (isObliqueEquatorSolution_verticalPrimitive_add_lift (by omega)
    hw hZ)

/-- Canonical solution operator $v = W + Z$ for the linearized oblique-derivative equator problem
(1.5)–(1.6) in dimensions $N \ge 3$. -/
def obliqueEquatorSol (hN : 3 ≤ N) (φ ψ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  verticalPrimitive (by omega) (ballPoissonExt φ) x +
    liftEquatorialFn
      (equatorialGreenPotential hN
          (fun x' ↦ multiDeriv (Pi.single (lastIdx (by omega)) 1) (ballPoissonExt φ)
            (equatorialJoin x' 0)) +
        ballPoissonExt (restrictEquatorialFn ψ)) x

theorem obliqueEquatorSol_def (hN : 3 ≤ N) (φ ψ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    obliqueEquatorSol hN φ ψ x =
      verticalPrimitive (by omega) (ballPoissonExt φ) x +
        liftEquatorialFn
          (equatorialGreenPotential hN
              (fun x' ↦ multiDeriv (Pi.single (lastIdx (by omega)) 1) (ballPoissonExt φ)
                (equatorialJoin x' 0)) +
            ballPoissonExt (restrictEquatorialFn ψ)) x := by rfl

@[simp] theorem obliqueEquatorSol_apply (hN : 3 ≤ N) (φ ψ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    obliqueEquatorSol hN φ ψ x =
      verticalPrimitive (by omega) (ballPoissonExt φ) x +
        liftEquatorialFn
          (equatorialGreenPotential hN
              (fun x' ↦ multiDeriv (Pi.single (lastIdx (by omega)) 1) (ballPoissonExt φ)
                (equatorialJoin x' 0)) +
            ballPoissonExt (restrictEquatorialFn ψ)) x := by rfl

/-- **Proposition 2.6 (canonical solvability)**: for $\varphi \in C(\mathcal{S})$ and
$\psi \in C(\mathcal{E})$ ($N \ge 3$), `obliqueEquatorSol hN φ ψ` solves
`IsObliqueEquatorSolution`. -/
theorem isObliqueEquatorSolution_obliqueEquatorSol (hN : 3 ≤ N)
    {φ ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContinuousOn φ (Metric.sphere 0 1))
    (hψ : ContinuousOn ψ (unitEquator (by omega))) :
    IsObliqueEquatorSolution (by omega) φ ψ (obliqueEquatorSol hN φ ψ) := by
  have hw := isBallDirichletSolution_ballPoissonExt hφ
  let f : Euc (N - 1) → ℝ :=
    fun x' ↦ multiDeriv (Pi.single (lastIdx (by omega)) 1) (ballPoissonExt φ) (equatorialJoin x' 0)
  have hf_cd : ContDiffOn ℝ 2 f (Metric.ball 0 1) :=
    (contDiffOn_equatorialNormalDeriv_of_isBallDirichletSolution (by omega) hw).of_le
      (by simp : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞))
  obtain ⟨C, hC_pos, hbd⟩ :=
    exists_abs_equatorialNormalDeriv_le_of_isBallDirichletSolution (N := N) (by omega)
  have hG := isEquatorialPoissonSolution_equatorialGreenPotential hN hf_cd
    (mul_nonneg hC_pos.le (supNormOn_nonneg _ _)) (hbd hw)
  have hP := isBallDirichletSolution_ballPoissonExt
    (continuousOn_restrictEquatorialFn (by omega) hψ)
  obtain ⟨hG_cont, hG_cd, hG_lap, hG_sph⟩ := (isEquatorialPoissonSolution_def _ _ _).mp hG
  obtain ⟨hP_cont, hP_cd, hP_lap, hP_sph⟩ := (isBallDirichletSolution_def _ _).mp hP
  refine isObliqueEquatorSolution_verticalPrimitive_add_lift (by omega) hw ?_
  rw [isEquatorialPoissonSolution_def]
  refine ⟨hG_cont.add hP_cont, hG_cd.add hP_cd, fun x' hx' ↦ ?_, fun x' hx' ↦ ?_⟩
  · rw [(hG_cd.contDiffAt (isOpen_ball.mem_nhds hx')).laplacian_add
      (hP_cd.contDiffAt (isOpen_ball.mem_nhds hx')), hP_lap x' hx', add_zero]
    exact hG_lap x' hx'
  · change equatorialGreenPotential hN f x' + ballPoissonExt (restrictEquatorialFn ψ) x' = _
    rw [hG_sph x' hx', zero_add, hP_sph x' hx']

/-- Every solution $v$ of `IsObliqueEquatorSolution` ($N \ge 3$) coincides on $\overline{B}$ with
`obliqueEquatorSol hN φ ψ`. -/
theorem eqOn_obliqueEquatorSol_of_isObliqueEquatorSolution (hN : 3 ≤ N)
    {φ ψ v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : IsObliqueEquatorSolution (by omega) φ ψ v) :
    Set.EqOn v (obliqueEquatorSol hN φ ψ) (Metric.closedBall 0 1) := by
  obtain ⟨hv_c1, _, _, hv_sph, hv_eq⟩ := (isObliqueEquatorSolution_def (by omega) φ ψ v).mp hv
  have hφ : ContinuousOn φ (Metric.sphere 0 1) :=
    ((continuousOn_partialLastClosedBall (by omega) hv_c1).mono sphere_subset_closedBall).congr
      fun x hx ↦ (hv_sph x hx).symm
  have hψ : ContinuousOn ψ (unitEquator (by omega)) :=
    (((memC1LastClosedBall_def (by omega) v).mp hv_c1).1.mono
      fun x hx ↦ sphere_subset_closedBall ((mem_unitEquator_iff (by omega)).mp hx).1).congr
      fun x hx ↦ (hv_eq x hx).symm
  exact oblique_equator_unique (by omega) hv (isObliqueEquatorSolution_obliqueEquatorSol hN hφ hψ)

/-- **Proposition 2.6 (existence and uniqueness on $\overline{B}$)**: for any $\varphi \in
C(\mathcal{S})$ and $\psi \in C(\mathcal{E})$ ($N \ge 3$), there exists a solution $v \in
C^1_N(\overline{B}) \cap C^2(B)$ of (1.5)–(1.6), unique on $\overline{B}$. -/
theorem existsUnique_isObliqueEquatorSolution (hN : 3 ≤ N)
    {φ ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContinuousOn φ (Metric.sphere 0 1))
    (hψ : ContinuousOn ψ (unitEquator (by omega))) :
    ∃ v : EuclideanSpace ℝ (Fin N) → ℝ,
      IsObliqueEquatorSolution (by omega) φ ψ v ∧
      ∀ v', IsObliqueEquatorSolution (by omega) φ ψ v' →
        Set.EqOn v' v (Metric.closedBall 0 1) :=
  ⟨obliqueEquatorSol hN φ ψ, isObliqueEquatorSolution_obliqueEquatorSol hN hφ hψ,
    fun _ hv' ↦ eqOn_obliqueEquatorSol_of_isObliqueEquatorSolution hN hv'⟩

/-! ### Alimov Kernel $K(x; y)$ and Proposition 2.7 -/

/-- Alimov's kernel $K(x; y) = \int_0^{x_N} P_B(x', t; y)\,dt +
\int_D G_D(x'; z')\,\partial_{x_N} P_B(z', 0; y)\,dz'$. -/
def alimovKernel (hN : 3 ≤ N) (x y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (∫ t in (0 : ℝ)..lastCoord (by omega) x,
      TauCeti.ballPoissonKernel N (equatorialJoin (equatorialProj x) t) y) +
    ∫ z' in Metric.ball (0 : EuclideanSpace ℝ (Fin (N - 1))) 1,
      equatorialGreenKernel hN (equatorialProj x) z' *
        multiDeriv (Pi.single (lastIdx (by omega)) 1)
          (fun u ↦ TauCeti.ballPoissonKernel N u y) (equatorialJoin z' 0)

theorem alimovKernel_def (hN : 3 ≤ N) (x y : EuclideanSpace ℝ (Fin N)) :
    alimovKernel hN x y =
      (∫ t in (0 : ℝ)..lastCoord (by omega) x,
          TauCeti.ballPoissonKernel N (equatorialJoin (equatorialProj x) t) y) +
        ∫ z' in Metric.ball (0 : EuclideanSpace ℝ (Fin (N - 1))) 1,
          equatorialGreenKernel hN (equatorialProj x) z' *
            multiDeriv (Pi.single (lastIdx (by omega)) 1)
              (fun u ↦ TauCeti.ballPoissonKernel N u y) (equatorialJoin z' 0) := by rfl

private lemma isFiniteMeasure_toSphere_unit :
    IsFiniteMeasure (volume.toSphere : Measure (Metric.sphere (0 : Euc N) 1)) where
  measure_univ_lt_top := by
    rw [Measure.toSphere_apply_univ]
    exact ENNReal.mul_lt_top (by simp) measure_ball_lt_top

private lemma integrable_verticalPoisson_prod (hN : 1 ≤ N)
    {φ : Euc N → ℝ} (hφ : ContinuousOn φ (Metric.sphere 0 1))
    {x : Euc N} (hx : x ∈ Metric.ball 0 1) :
    Integrable
      (Function.uncurry fun (t : ℝ) (y : Metric.sphere (0 : Euc N) 1) ↦
        TauCeti.ballPoissonKernel N (equatorialJoin (equatorialProj x) t) y * φ y)
      ((volume.restrict (Set.uIoc 0 (lastCoord hN x))).prod volume.toSphere) := by
  let Y := Metric.sphere (0 : Euc N) 1
  let μI := volume.restrict (Set.uIoc 0 (lastCoord hN x))
  let μS : Measure Y := volume.toSphere
  have : IsFiniteMeasure μI := ⟨by simp [μI, Set.uIoc]⟩
  have : IsFiniteMeasure μS := isFiniteMeasure_toSphere_unit
  let K : Set (ℝ × Y) := Set.uIcc 0 (lastCoord hN x) ×ˢ Set.univ
  let g : ℝ × Y → ℝ := fun p ↦
    TauCeti.ballPoissonKernel N (equatorialJoin (equatorialProj x) p.1) p.2 * φ p.2
  have hg_cont : ContinuousOn g K := by
    have hP_cont : ContinuousOn
        (fun p : ℝ × Y ↦ TauCeti.ballPoissonKernel N (equatorialJoin (equatorialProj x) p.1) p.2)
        K := by
      refine (TauCeti.contDiffOn_ballPoissonKernel (n := N) (k := 0)).continuousOn.comp
        ((continuous_equatorialJoin.comp (continuous_const.prodMk continuous_fst)).prodMk
          (continuous_subtype_val.comp continuous_snd)).continuousOn fun p hp h_eq ↦ ?_
      exact (mem_ball_zero_iff.mp (equatorialJoin_equatorialProj_mem_ball hN hx hp.1)).ne
        ((congrArg norm h_eq).trans (norm_eq_of_mem_sphere p.2))
    exact hP_cont.mul (((hφ.comp_continuous continuous_subtype_val fun y ↦ y.2).comp
      continuous_snd).continuousOn)
  obtain ⟨B, hB⟩ := (isCompact_uIcc.prod isCompact_univ).exists_bound_of_continuousOn hg_cont
  have hsub : Set.uIoc 0 (lastCoord hN x) ×ˢ (Set.univ : Set Y) ⊆ K :=
    prod_mono Set.uIoc_subset_uIcc Subset.rfl
  have hm_prod : MeasurableSet (Set.uIoc 0 (lastCoord hN x) ×ˢ (Set.univ : Set Y)) :=
    measurableSet_uIoc.prod MeasurableSet.univ
  have hprod_eq : μI.prod μS =
      (volume.prod μS).restrict (Set.uIoc 0 (lastCoord hN x) ×ˢ Set.univ) := by
    dsimp only [μI]; conv_lhs => rw [← Measure.restrict_univ (μ := μS)]
    exact Measure.prod_restrict _ _
  have hg_meas : AEStronglyMeasurable g (μI.prod μS) := by
    rw [hprod_eq]; exact (hg_cont.mono hsub).aestronglyMeasurable hm_prod
  refine (integrable_const (max B 0) (μ := μI.prod μS)).mono' hg_meas ?_
  rw [hprod_eq]
  filter_upwards [ae_restrict_mem hm_prod] with p hp
  exact (hB p (hsub hp)).trans (le_max_left B 0)

/-- Fubini representation $W(x) = \int_{\mathcal{S}} \left(\int_0^{x_N} P_B(x', t; y)\,dt\right)
\varphi(y)\,dS_y$ on $B$ (`main.tex` lines 786–790). -/
theorem verticalPrimitive_ballPoissonExt_eq_integral (hN : 1 ≤ N)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContinuousOn φ (Metric.sphere 0 1))
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.ball 0 1) :
    verticalPrimitive hN (ballPoissonExt φ) x =
      ∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        (∫ t in (0 : ℝ)..lastCoord hN x,
          TauCeti.ballPoissonKernel N (equatorialJoin (equatorialProj x) t) y) * φ y
        ∂volume.toSphere := by
  have : IsFiniteMeasure (volume.toSphere : Measure (Metric.sphere (0 : Euc N) 1)) :=
    isFiniteMeasure_toSphere_unit
  have hint := integrable_verticalPoisson_prod hN hφ hx
  have hcongr : verticalPrimitive hN (ballPoissonExt φ) x =
      ∫ t in (0 : ℝ)..lastCoord hN x, ∫ y : Metric.sphere (0 : Euc N) 1,
        TauCeti.ballPoissonKernel N (equatorialJoin (equatorialProj x) t) y * φ y
        ∂volume.toSphere := by
    rw [verticalPrimitive_def]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [ballPoissonExt_of_mem_ball φ (equatorialJoin_equatorialProj_mem_ball hN hx ht),
      TauCeti.ballPoissonIntegral_def]
  rw [hcongr, intervalIntegral_integral_swap hint]
  exact integral_congr_ae (ae_of_all _ fun y ↦ intervalIntegral.integral_mul_const _ _)

private lemma integrable_equatorialGreen_poissonDeriv_prod (hN : 3 ≤ N)
    {φ : Euc N → ℝ} (hφ : ContinuousOn φ (Metric.sphere 0 1))
    {x' : Euc (N - 1)} (hx' : x' ∈ Metric.ball 0 1) :
    Integrable
      (Function.uncurry fun (z' : Euc (N - 1)) (y : Metric.sphere (0 : Euc N) 1) ↦
        equatorialGreenKernel hN x' z' *
          (multiDeriv (Pi.single (lastIdx (by omega)) 1)
            (fun u ↦ TauCeti.ballPoissonKernel N u y) (equatorialJoin z' 0) * φ y))
      ((volume.restrict (Metric.ball (0 : Euc (N - 1)) 1)).prod volume.toSphere) := by
  let D := Metric.ball (0 : Euc (N - 1)) 1
  let Y := Metric.sphere (0 : Euc N) 1
  let μD := volume.restrict D
  let μS : Measure Y := volume.toSphere
  have : IsFiniteMeasure μS := isFiniteMeasure_toSphere_unit
  let β : Fin N → ℕ := Pi.single (lastIdx (by omega)) 1
  let P_md : Euc (N - 1) × Y → ℝ := fun p ↦
    multiDeriv β (fun u ↦ TauCeti.ballPoissonKernel N u p.2) (equatorialJoin p.1 0) * φ p.2
  have hP_cont : ContinuousOn P_md (D ×ˢ Set.univ) := by
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin (multiOrder β) ↦ Euc N) ℝ
      (multiIndexTuple β)
    have hmap : Continuous (fun p : Euc (N - 1) × Y ↦ (p.2, equatorialJoin p.1 0)) :=
      continuous_snd.prodMk (continuous_equatorialJoin.comp
        (continuous_fst.prodMk continuous_const))
    have hmem : ∀ p : Euc (N - 1) × Y, p ∈ D ×ˢ Set.univ →
        (p.2, equatorialJoin p.1 0) ∈ Set.univ ×ˢ Metric.ball 0 1 := fun p hp ↦ by
      refine ⟨mem_univ _, ?_⟩
      rw [equatorialJoin_mem_ball_iff (by omega) zero_lt_one]
      have hp1 : ‖p.1‖ < 1 := mem_ball_zero_iff.mp hp.1
      simpa [sq_lt_one_iff₀ (norm_nonneg p.1)] using hp1
    have hmd_c : ContinuousOn (fun p : Euc (N - 1) × Y ↦
        multiDeriv β (fun u ↦ TauCeti.ballPoissonKernel N u p.2) (equatorialJoin p.1 0))
        (D ×ˢ Set.univ) :=
      (ev.continuous.comp_continuousOn
        ((continuousOn_iteratedFDeriv_ballPoissonKernel_left (multiOrder β)).comp
          hmap.continuousOn hmem)).congr fun p _ ↦ multiDeriv_def _ _ _
    exact hmd_c.mul (((hφ.comp_continuous continuous_subtype_val fun y ↦ y.2).comp
      continuous_snd).continuousOn)
  have hG_meas : Measurable (fun p : Euc (N - 1) × Y ↦ equatorialGreenKernel hN x' p.1) :=
    (measurable_equatorialGreenKernel hN).comp (measurable_const.prodMk measurable_fst)
  let F : Euc (N - 1) × Y → ℝ := fun p ↦ equatorialGreenKernel hN x' p.1 * P_md p
  have hF_meas : AEStronglyMeasurable F (μD.prod μS) := by
    have hprod_eq : μD.prod μS = (volume.prod μS).restrict (D ×ˢ Set.univ) := by
      dsimp only [μD]; conv_lhs => rw [← Measure.restrict_univ (μ := μS)]
      exact Measure.prod_restrict _ _
    refine hG_meas.aestronglyMeasurable.mul ?_
    rw [hprod_eq]
    exact hP_cont.aestronglyMeasurable (isOpen_ball.measurableSet.prod MeasurableSet.univ)
  rw [show (Function.uncurry fun (z' : Euc (N - 1)) (y : Y) ↦
      equatorialGreenKernel hN x' z' *
        (multiDeriv β (fun u ↦ TauCeti.ballPoissonKernel N u y) (equatorialJoin z' 0) * φ y)) = F
      from rfl, integrable_prod_iff hF_meas]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_ball] with z' hz'
    have hP_z : Continuous fun y : Y ↦ P_md (z', y) :=
      hP_cont.comp_continuous (continuous_const.prodMk continuous_id) fun y ↦ ⟨hz', mem_univ y⟩
    exact ((continuous_const (y := equatorialGreenKernel hN x' z')).mul
      hP_z).integrable_of_hasCompactSupport (.of_compactSpace _)
  · obtain ⟨C, _, hker_bd⟩ := exists_integral_abs_poissonNormalDeriv_mul_le (N := N) (by omega)
    have hae_ne : ∀ᵐ z' ∂μD, x' ≠ z' := by
      have : Nonempty (Fin (N - 1)) := ⟨⟨0, by omega⟩⟩
      have h0 : volume ({x'} : Set (Euc (N - 1))) = 0 := by
        rw [← closedBall_zero, EuclideanSpace.volume_closedBall, ENNReal.ofReal_zero,
          Fintype.card_fin, zero_pow (by omega), zero_mul]
      filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr h0)] with z' hz' hxz
      exact hz' hxz.symm
    refine (((integrableOn_equatorialGreenKernel_inv_one_sub_norm hN hx').1).const_mul
      (C * supNormOn (Metric.sphere 0 1) φ)).mono' hF_meas.norm.integral_prod_right' ?_
    filter_upwards [hae_ne, ae_restrict_mem measurableSet_ball] with z' hne hz'
    have hG0 := equatorialGreenKernel_nonneg hN hx' hz' hne
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have heq_int : (∫ y : Y, ‖F (z', y)‖ ∂μS) =
        equatorialGreenKernel hN x' z' * ∫ y : Y, |P_md (z', y)| ∂μS := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by
        dsimp only [F]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hG0])
    rw [heq_int]
    exact (mul_le_mul_of_nonneg_left (hker_bd hφ z' hz') hG0).trans_eq (by ring)

/-- Tonelli/Fubini identity on $D \times \mathcal{S}$ (`main.tex` lines 776–785):
$\int_D G_D(x'; z')\,\partial_{x_N} w(z', 0)\,dz' =
\int_{\mathcal{S}} \left(\int_D G_D(x'; z')\,\partial_{x_N} P_B(z', 0; y)\,dz'\right)
\varphi(y)\,dS_y$. -/
theorem equatorialGreenPotential_ballPoissonExt_eq_integral (hN : 3 ≤ N)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContinuousOn φ (Metric.sphere 0 1))
    {x' : EuclideanSpace ℝ (Fin (N - 1))} (hx' : x' ∈ Metric.ball 0 1) :
    equatorialGreenPotential hN
        (fun z' ↦ multiDeriv (Pi.single (lastIdx (by omega)) 1) (ballPoissonExt φ)
          (equatorialJoin z' 0)) x' =
      ∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        (∫ z' in Metric.ball (0 : EuclideanSpace ℝ (Fin (N - 1))) 1,
          equatorialGreenKernel hN x' z' *
            multiDeriv (Pi.single (lastIdx (by omega)) 1)
              (fun u ↦ TauCeti.ballPoissonKernel N u y) (equatorialJoin z' 0)) * φ y
        ∂volume.toSphere := by
  have : IsFiniteMeasure (volume.toSphere : Measure (Metric.sphere (0 : Euc N) 1)) :=
    isFiniteMeasure_toSphere_unit
  let β : Fin N → ℕ := Pi.single (lastIdx (by omega)) 1
  have hw := isBallDirichletSolution_ballPoissonExt hφ
  rw [equatorialGreenPotential_of_mem_ball hN _ hx']
  have hcongr : (∫ z' in Metric.ball 0 1,
        equatorialGreenKernel hN x' z' * multiDeriv β (ballPoissonExt φ) (equatorialJoin z' 0)) =
      ∫ z' in Metric.ball 0 1, ∫ y : Metric.sphere (0 : Euc N) 1,
        equatorialGreenKernel hN x' z' *
          (multiDeriv β (fun u ↦ TauCeti.ballPoissonKernel N u y) (equatorialJoin z' 0) * φ y)
        ∂volume.toSphere := by
    refine setIntegral_congr_fun measurableSet_ball fun z' hz' ↦ ?_
    have hz_ball : equatorialJoin z' 0 ∈ Metric.ball (0 : Euc N) 1 := by
      rw [equatorialJoin_mem_ball_iff (by omega) zero_lt_one]
      have hz1 : ‖z'‖ < 1 := mem_ball_zero_iff.mp hz'
      simpa [sq_lt_one_iff₀ (norm_nonneg z')] using hz1
    rw [multiDeriv_of_isBallDirichletSolution (by omega) β hw hz_ball, ← integral_const_mul]
  rw [hcongr, integral_integral_swap (integrable_equatorialGreen_poissonDeriv_prod hN hφ hx')]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only; rw [← integral_mul_const]
  exact setIntegral_congr_fun measurableSet_ball fun z' _ ↦ (mul_assoc _ _ _).symm

private lemma integrable_alimov_parts (hN : 3 ≤ N)
    {φ : Euc N → ℝ} (hφ : ContinuousOn φ (Metric.sphere 0 1))
    {x : Euc N} (hx : x ∈ Metric.ball 0 1) :
    Integrable (fun y : Metric.sphere (0 : Euc N) 1 ↦
      (∫ t in (0 : ℝ)..lastCoord (by omega) x,
        TauCeti.ballPoissonKernel N (equatorialJoin (equatorialProj x) t) y) * φ y)
      volume.toSphere ∧
    Integrable (fun y : Metric.sphere (0 : Euc N) 1 ↦
      (∫ z' in Metric.ball (0 : Euc (N - 1)) 1,
        equatorialGreenKernel hN (equatorialProj x) z' *
          multiDeriv (Pi.single (lastIdx (by omega)) 1)
            (fun u ↦ TauCeti.ballPoissonKernel N u y) (equatorialJoin z' 0)) * φ y)
      volume.toSphere := by
  have : IsFiniteMeasure (volume.toSphere : Measure (Metric.sphere (0 : Euc N) 1)) :=
    isFiniteMeasure_toSphere_unit
  have hx' : equatorialProj x ∈ Metric.ball 0 1 :=
    mem_ball_zero_iff.mpr ((norm_equatorialProj_le x).trans_lt (mem_ball_zero_iff.mp hx))
  have h1_prod := (integrable_verticalPoisson_prod (by omega) hφ hx).swap.integral_prod_left
  refine ⟨?_, ((integrable_equatorialGreen_poissonDeriv_prod hN hφ hx').swap.integral_prod_left
    ).congr (ae_of_all _ fun y ↦ by
      dsimp only [Function.comp_apply, Prod.swap, Function.uncurry]
      rw [← integral_mul_const]
      exact setIntegral_congr_fun measurableSet_ball fun z' _ ↦ (mul_assoc _ _ _).symm)⟩
  rcases le_total 0 (lastCoord (by omega) x) with ha | ha
  · refine h1_prod.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only [Function.comp_apply, Prod.swap, Function.uncurry]
    rw [← intervalIntegral.integral_mul_const, intervalIntegral.integral_of_le ha,
      Set.uIoc_of_le ha]
  · refine h1_prod.neg.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only [Pi.neg_apply, Function.comp_apply, Prod.swap, Function.uncurry]
    rw [← intervalIntegral.integral_mul_const, intervalIntegral.integral_of_ge ha,
      Set.uIoc_of_ge ha]

/-- For every $x \in B$ and $\varphi \in C(\mathcal{S})$ ($N \ge 3$),
$y \mapsto K(x; y)\,\varphi(y)$ is integrable with respect to spherical surface measure on
$\mathcal{S}$. -/
theorem integrable_alimovKernel_mul_toSphere (hN : 3 ≤ N)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContinuousOn φ (Metric.sphere 0 1))
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.ball 0 1) :
    Integrable (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
      alimovKernel hN x y * φ y) volume.toSphere := by
  obtain ⟨h1, h2⟩ := integrable_alimov_parts hN hφ hx
  exact (h1.add h2).congr (ae_of_all _ fun y ↦ by dsimp only [Pi.add_apply, alimovKernel]; ring)

/-- For every $x \in B$ ($N \ge 3$), Alimov's kernel $y \mapsto K(x; y)$ is integrable on
$\mathcal{S}$. -/
theorem integrable_alimovKernel_toSphere (hN : 3 ≤ N)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.ball 0 1) :
    Integrable (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦ alimovKernel hN x y)
      volume.toSphere := by
  simpa using integrable_alimovKernel_mul_toSphere hN (φ := fun _ ↦ 1) continuousOn_const hx

/-- **Proposition 2.7 (Alimov integral representation of `obliqueEquatorSol`,
`th:representation`)**: for $\varphi \in C(\mathcal{S})$, $\psi \in C(\mathcal{E})$, and $x \in B$
($N \ge 3$), `obliqueEquatorSol hN φ ψ x` equals the Alimov–Poisson boundary integral (2.8). -/
theorem obliqueEquatorSol_eq_alimovIntegral (hN : 3 ≤ N)
    {φ ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContinuousOn φ (Metric.sphere 0 1))
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.ball 0 1) :
    obliqueEquatorSol hN φ ψ x =
      (∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
          alimovKernel hN x y * φ y ∂volume.toSphere) +
        TauCeti.ballPoissonIntegral
          (fun y' : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N - 1))) 1 ↦
            restrictEquatorialFn ψ y')
          (equatorialProj x) := by
  have hx' : equatorialProj x ∈ Metric.ball 0 1 :=
    mem_ball_zero_iff.mpr ((norm_equatorialProj_le x).trans_lt (mem_ball_zero_iff.mp hx))
  obtain ⟨h1_int, h2_int⟩ := integrable_alimov_parts hN hφ hx
  rw [obliqueEquatorSol_def, liftEquatorialFn_apply, Pi.add_apply, ← add_assoc,
    verticalPrimitive_ballPoissonExt_eq_integral (by omega) hφ hx,
    equatorialGreenPotential_ballPoissonExt_eq_integral hN hφ hx',
    ← integral_add h1_int h2_int, ballPoissonExt_of_mem_ball _ hx']
  congr 1
  exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only [alimovKernel]; ring)

/-- **Proposition 2.7 (representation of any oblique equator solution, `th:representation`)**:
every solution $v \in C^1_N(\overline{B}) \cap C^2(B)$ of `IsObliqueEquatorSolution` ($N \ge 3$)
satisfies Alimov's integral representation formula (2.8) throughout $B$. -/
theorem eq_alimovIntegral_of_isObliqueEquatorSolution (hN : 3 ≤ N)
    {φ ψ v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : IsObliqueEquatorSolution (by omega) φ ψ v)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.ball 0 1) :
    v x =
      (∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
          alimovKernel hN x y * φ y ∂volume.toSphere) +
        TauCeti.ballPoissonIntegral
          (fun y' : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N - 1))) 1 ↦
            restrictEquatorialFn ψ y')
          (equatorialProj x) := by
  obtain ⟨hv_c1, _, _, hv_sph, _⟩ := (isObliqueEquatorSolution_def (by omega) φ ψ v).mp hv
  have hφ : ContinuousOn φ (Metric.sphere 0 1) :=
    ((continuousOn_partialLastClosedBall (by omega) hv_c1).mono sphere_subset_closedBall).congr
      fun z hz ↦ (hv_sph z hz).symm
  rw [eqOn_obliqueEquatorSol_of_isObliqueEquatorSolution hN hv (ball_subset_closedBall hx)]
  exact obliqueEquatorSol_eq_alimovIntegral hN hφ hx

/-- **Proposition 2.7 (`th:representation`)**: for $\varphi \in C(\mathcal{S})$ and
$\psi \in C(\mathcal{E})$ ($N \ge 3$), the unique solution $v \in C^1_N(\overline{B}) \cap C^2(B)$
of (1.5)–(1.6) coincides on $B$ with the Alimov–Poisson integral (2.8). -/
theorem alimov_integral_representation (hN : 3 ≤ N)
    {φ ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContinuousOn φ (Metric.sphere 0 1))
    (hψ : ContinuousOn ψ (unitEquator (by omega))) :
    ∃ v : EuclideanSpace ℝ (Fin N) → ℝ,
      IsObliqueEquatorSolution (by omega) φ ψ v ∧
      (∀ v', IsObliqueEquatorSolution (by omega) φ ψ v' →
        Set.EqOn v' v (Metric.closedBall 0 1)) ∧
      Set.EqOn v
        (fun x ↦
          (∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
              alimovKernel hN x y * φ y ∂volume.toSphere) +
            TauCeti.ballPoissonIntegral
              (fun y' : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N - 1))) 1 ↦
                restrictEquatorialFn ψ y')
              (equatorialProj x))
        (Metric.ball 0 1) :=
  ⟨obliqueEquatorSol hN φ ψ, isObliqueEquatorSolution_obliqueEquatorSol hN hφ hψ,
    fun _ hv' ↦ eqOn_obliqueEquatorSol_of_isObliqueEquatorSolution hN hv',
    fun _ hx ↦ obliqueEquatorSol_eq_alimovIntegral hN hφ hx⟩

/-- Intended-domain witness and spherical moment identity: integrating Alimov's kernel $K(x; \cdot)$
over $\mathcal{S}$ recovers $x_N$ at every interior point $x \in B$ ($N \ge 3$). -/
theorem integral_alimovKernel_eq_lastCoord (hN : 3 ≤ N)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.ball 0 1) :
    (∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        alimovKernel hN x y ∂volume.toSphere) = lastCoord (by omega) x := by
  have hrep := eq_alimovIntegral_of_isObliqueEquatorSolution hN
    (isObliqueEquatorSolution_heightPotential (by omega)) hx
  simpa [heightPotential_apply, restrictEquatorialFn_apply] using hrep.symm

end Papers.arxiv_2212_00413
