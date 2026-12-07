module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei A. Avdonin, Kira V. Khmelnytskaya,
   Vladislav V. Kravchenko, "Recovery of a potential on a quantum star graph from Weyl's
   matrix", arXiv:2210.15536, https://arxiv.org/abs/2210.15536, DOI:
   https://doi.org/10.3934/ipi.2023034. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SturmLiouville.FundamentalSolutions
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.FieldSimp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Quantum Star Graph, Weyl Solutions, and Weyl Matrix

Formalization of Sections 2 and 3 of Avdonin, Khmelnytskaya, and Kravchenko,
*Recovery of a potential on a quantum star graph from Weyl's matrix* (`arXiv:2210.15536v1`),
carried out under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

A compact star graph $\Omega$ consists of $M$ edges $e_1, \dots, e_M$ connected at a single
central vertex $v$, where each edge $e_i$ is identified with $(0, L_i)$ so that $0$ corresponds to
the boundary vertex $\gamma_i$ and $L_i$ corresponds to $v$.

## Main declarations

* `Papers.arxiv_2210_15536.StarGraphData`: compact quantum star graph data $(L_i, q_i)_{i=1}^M$
  with $L_i > 0$ and real-valued $q_i \in L^2(0, L_i)$.
* `Papers.arxiv_2210_15536.IsGraphContinuous`,
  `Papers.arxiv_2210_15536.OutwardCentralDeriv`,
  `Papers.arxiv_2210_15536.SatisfiesKirchhoffNeumann`,
  `Papers.arxiv_2210_15536.IsGraphSolution`: continuity at $v$, Kirchhoff–Neumann vertex
  balance, and Carathéodory Sturm–Liouville solutions on $\Omega$.
* `Papers.arxiv_2210_15536.eq_zero_of_isGraphSolution_of_im_ne_zero`,
  `Papers.arxiv_2210_15536.eq_zero_deriv_of_isGraphSolution_of_im_ne_zero`,
  `Papers.arxiv_2210_15536.unique_dirichlet_isGraphSolution_of_im_ne_zero`: uniqueness of the
  Dirichlet boundary value problem on $\Omega$ for $\lambda \notin \mathbb{R}$.
* `Papers.arxiv_2210_15536.edgePhi`, `Papers.arxiv_2210_15536.edgePhiDeriv`,
  `Papers.arxiv_2210_15536.edgeSin`, `Papers.arxiv_2210_15536.edgeSinDeriv`: edge
  fundamental systems $(\varphi_i, S_i)$.
* `Papers.arxiv_2210_15536.IsWeylMatrixAt`,
  `Papers.arxiv_2210_15536.weylSolution`, `Papers.arxiv_2210_15536.weylSolutionDeriv`,
  `Papers.arxiv_2210_15536.isGraphSolution_weylSolution`,
  `Papers.arxiv_2210_15536.isSymm_of_isWeylMatrixAt`,
  `Papers.arxiv_2210_15536.dirichletToNeumann_weylMatrix`,
  `Papers.arxiv_2210_15536.dirichletToNeumann_weylMatrix_mulVec`,
  `Papers.arxiv_2210_15536.dirichletToNeumann_of_isGraphSolution`,
  `Papers.arxiv_2210_15536.unique_isWeylMatrixAt`: fundamental-system representation of the
  Weyl solutions $w_i$, Definition 2.1 Weyl matrix $\mathbf{M}(\lambda)$, symmetry,
  Dirichlet-to-Neumann property, and uniqueness for $\lambda \notin \mathbb{R}$.

## Source correspondence

* `Weyl3.tex` (`\section{Problem setting}`, Eqs. (2.1)–(2.3),
  Definition 2.1): `StarGraphData`, `IsGraphContinuous`, `OutwardCentralDeriv`,
  `SatisfiesKirchhoffNeumann`, `IsGraphSolution`, `eq_zero_of_isGraphSolution_of_im_ne_zero`,
  `eq_zero_deriv_of_isGraphSolution_of_im_ne_zero`,
  `unique_dirichlet_isGraphSolution_of_im_ne_zero`, `isSymm_of_isWeylMatrixAt`,
  `dirichletToNeumann_weylMatrix`, `dirichletToNeumann_weylMatrix_mulVec`,
  `dirichletToNeumann_of_isGraphSolution`, `unique_isWeylMatrixAt`.
* `Weyl3.tex` (`\section{Fundamental system of solutions and the Weyl matrix}`,
  Eqs. (3.1)–(3.3)): `edgePhi`, `edgePhiDeriv`,
  `edgeSin`, `edgeSinDeriv`, `IsWeylMatrixAt`, `weylSolution`, `weylSolutionDeriv`,
  `weylSolution_boundary_self`, `weylSolution_boundary_other`, `weylSolutionDeriv_boundary`,
  `isGraphSolution_weylSolution`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology Matrix

namespace Papers.arxiv_2210_15536

/-! ### Quantum star graph data and Carathéodory edge solutions -/

/-- A compact quantum star graph $\Omega$ consisting of $M$ edges $e_1, \dots, e_M$ meeting at a
central vertex $v$. Each edge $e_i$ is identified with $(0, L_i)$ where $0$ corresponds to the
boundary vertex $\gamma_i$ and $L_i$ corresponds to $v$. -/
structure StarGraphData (M : ℕ) where
  /-- Edge lengths $L_i > 0$. -/
  L : Fin M → ℝ
  /-- Strict positivity of every edge length. -/
  hL : ∀ i, 0 < L i
  /-- Real-valued edge potentials $q_i$ on $(0, L_i)$. -/
  q : Fin M → ℝ → ℝ
  /-- Square-integrability $q_i \in L^2(0, L_i)$ on every edge. -/
  hq : ∀ i, MemLp (q i) 2 (volume.restrict (Ioo 0 (L i)))

/-- A pair $(y, y')$ is a Carathéodory solution pair of $-y'' + q y = \lambda y$ on $[0, L]$ if
$y'$ is continuous on $[0, L]$ and $(y, y')$ satisfies the integrated first- and second-order
Cauchy equations on $[0, L]$. -/
def IsEdgeCaratheodorySol (q : ℝ → ℝ) (L : ℝ) (lam : ℂ) (y y' : ℝ → ℂ) : Prop :=
  ContinuousOn y' (Icc 0 L) ∧
    (∀ x ∈ Icc 0 L, y x = y 0 + ∫ t in (0 : ℝ)..x, y' t) ∧
    (∀ x ∈ Icc 0 L, y' x = y' 0 + ∫ t in (0 : ℝ)..x, ((q t : ℂ) - lam) * y t)

theorem isEdgeCaratheodorySol_def (q : ℝ → ℝ) (L : ℝ) (lam : ℂ) (y y' : ℝ → ℂ) :
    IsEdgeCaratheodorySol q L lam y y' ↔
      ContinuousOn y' (Icc 0 L) ∧
        (∀ x ∈ Icc 0 L, y x = y 0 + ∫ t in (0 : ℝ)..x, y' t) ∧
        (∀ x ∈ Icc 0 L, y' x = y' 0 + ∫ t in (0 : ℝ)..x, ((q t : ℂ) - lam) * y t) := by
  rfl

@[simp] theorem isEdgeCaratheodorySol_iff (q : ℝ → ℝ) (L : ℝ) (lam : ℂ) (y y' : ℝ → ℂ) :
    IsEdgeCaratheodorySol q L lam y y' ↔
      ContinuousOn y' (Icc 0 L) ∧
        (∀ x ∈ Icc 0 L, y x = y 0 + ∫ t in (0 : ℝ)..x, y' t) ∧
        (∀ x ∈ Icc 0 L, y' x = y' 0 + ∫ t in (0 : ℝ)..x, ((q t : ℂ) - lam) * y t) := by
  rfl

/-- An edge Carathéodory solution pair for $\lambda = \rho^2$ yields
`SturmLiouville.IsCaratheodorySol`. -/
theorem IsEdgeCaratheodorySol.isCaratheodorySol {q : ℝ → ℝ} {L : ℝ} {ρ : ℂ} {y y' : ℝ → ℂ}
    (h : IsEdgeCaratheodorySol q L (ρ ^ 2) y y') :
    SturmLiouville.IsCaratheodorySol q L ρ y :=
  ⟨y', h.1, h.2.1, h.2.2⟩

/-- Continuity of an edge Carathéodory solution $y$ on $[0, L]$. -/
theorem IsEdgeCaratheodorySol.continuousOn {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L) {lam : ℂ}
    {y y' : ℝ → ℂ} (h : IsEdgeCaratheodorySol q L lam y y') :
    ContinuousOn y (Icc 0 L) := by
  have h1 : IntervalIntegrable y' volume 0 L :=
    (h.1.mono (by rw [uIcc_of_le hL.le])).intervalIntegrable
  refine (continuousOn_const.add ?_).congr fun x hx ↦ h.2.1 x hx
  rw [← uIcc_of_le hL.le]
  exact (h1.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).continuousOn

private lemma integrableOn_Ioc_of_memLp_two {q : ℝ → ℝ} {L : ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) :
    IntegrableOn q (Ioc 0 L) volume := by
  have hfin : Fact (volume (Ioo 0 L) < ⊤) := ⟨by simp [Real.volume_Ioo]⟩
  have h1 : IntegrableOn q (Ioo 0 L) volume := hq.integrable one_le_two
  rwa [integrableOn_Ioc_iff_integrableOn_Ioo]

private lemma intervalIntegrable_q_complex {q : ℝ → ℝ} {L : ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {a b : ℝ} (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) :
    IntervalIntegrable (fun t ↦ (q t : ℂ)) volume a b := by
  have hIcc : IntegrableOn q (Icc 0 L) volume := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact integrableOn_Ioc_of_memLp_two hq
  have h : IntervalIntegrable q volume a b := by
    rw [intervalIntegrable_iff]
    exact hIcc.mono_set (uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb))
  exact ⟨Complex.ofRealCLM.integrable_comp h.1, Complex.ofRealCLM.integrable_comp h.2⟩

private lemma intervalIntegrable_ofReal {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t ↦ (f t : ℂ)) volume a b :=
  ⟨Complex.ofRealCLM.integrable_comp hf.1, Complex.ofRealCLM.integrable_comp hf.2⟩

private lemma nhdsWithin_Ioo_left_neBot {L : ℝ} (hL : 0 < L) :
    NeBot (nhdsWithin (0 : ℝ) (Ioo 0 L)) := by
  refine Filter.neBot_iff.mpr fun hempty ↦ ?_
  rcases mem_nhdsWithin.mp (Filter.empty_mem_iff_bot.mpr hempty) with ⟨U, hU_open, h0U, hdisj⟩
  rcases Metric.isOpen_iff.mp hU_open 0 h0U with ⟨r, hr, hball⟩
  let δ : ℝ := min (r / 2) (L / 2)
  have hδ0 : 0 < δ := lt_min (half_pos hr) (half_pos hL)
  have hmem : δ ∈ U ∩ Ioo 0 L := ⟨hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ0]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)),
    ⟨hδ0, lt_of_le_of_lt (min_le_right _ _) (half_lt_self hL)⟩⟩
  exact hdisj hmem

private lemma nhdsWithin_Ioo_right_neBot {L : ℝ} (hL : 0 < L) :
    NeBot (nhdsWithin L (Ioo 0 L)) := by
  refine Filter.neBot_iff.mpr fun hempty ↦ ?_
  rcases mem_nhdsWithin.mp (Filter.empty_mem_iff_bot.mpr hempty) with ⟨U, hU_open, hLU, hdisj⟩
  rcases Metric.isOpen_iff.mp hU_open L hLU with ⟨r, hr, hball⟩
  let δ : ℝ := min (r / 2) (L / 2)
  have hδ0 : 0 < δ := lt_min (half_pos hr) (half_pos hL)
  have hmem : L - δ ∈ U ∩ Ioo 0 L := ⟨hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ0]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)),
    ⟨by linarith [min_le_right (r / 2) (L / 2)], by linarith⟩⟩
  exact hdisj hmem

theorem IsEdgeCaratheodorySol.zero (q : ℝ → ℝ) (L : ℝ) (lam : ℂ) :
    IsEdgeCaratheodorySol q L lam 0 0 := by
  refine ⟨continuousOn_const, ?_, ?_⟩ <;> intro x _ <;> simp

theorem IsEdgeCaratheodorySol.add {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {lam : ℂ} {y₁ y'₁ y₂ y'₂ : ℝ → ℂ}
    (h₁ : IsEdgeCaratheodorySol q L lam y₁ y'₁)
    (h₂ : IsEdgeCaratheodorySol q L lam y₂ y'₂) :
    IsEdgeCaratheodorySol q L lam (y₁ + y₂) (y'₁ + y'₂) := by
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hy₁_cont := h₁.continuousOn hL
  have hy₂_cont := h₂.continuousOn hL
  refine ⟨h₁.1.add h₂.1, ?_, ?_⟩
  · intro x hx
    have hi1 : IntervalIntegrable y'₁ volume 0 x :=
      (h₁.1.mono (uIcc_subset_Icc h0L hx)).intervalIntegrable
    have hi2 : IntervalIntegrable y'₂ volume 0 x :=
      (h₂.1.mono (uIcc_subset_Icc h0L hx)).intervalIntegrable
    simp only [Pi.add_apply]
    rw [h₁.2.1 x hx, h₂.2.1 x hx, add_add_add_comm, intervalIntegral.integral_add hi1 hi2]
  · intro x hx
    have hq_sub : IntervalIntegrable (fun t ↦ (q t : ℂ) - lam) volume 0 x :=
      (intervalIntegrable_q_complex hq h0L hx).sub intervalIntegrable_const
    have hi1 : IntervalIntegrable (fun t ↦ ((q t : ℂ) - lam) * y₁ t) volume 0 x :=
      hq_sub.mul_continuousOn (hy₁_cont.mono (uIcc_subset_Icc h0L hx))
    have hi2 : IntervalIntegrable (fun t ↦ ((q t : ℂ) - lam) * y₂ t) volume 0 x :=
      hq_sub.mul_continuousOn (hy₂_cont.mono (uIcc_subset_Icc h0L hx))
    simp only [Pi.add_apply]
    rw [h₁.2.2 x hx, h₂.2.2 x hx, add_add_add_comm, ← intervalIntegral.integral_add hi1 hi2]
    have hcongr : (∫ t in (0 : ℝ)..x,
        (((q t : ℂ) - lam) * y₁ t + ((q t : ℂ) - lam) * y₂ t)) =
        ∫ t in (0 : ℝ)..x, ((q t : ℂ) - lam) * (y₁ t + y₂ t) :=
      intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hcongr]

theorem IsEdgeCaratheodorySol.smul {q : ℝ → ℝ} {L : ℝ} {lam : ℂ} (c : ℂ) {y y' : ℝ → ℂ}
    (h : IsEdgeCaratheodorySol q L lam y y') :
    IsEdgeCaratheodorySol q L lam (c • y) (c • y') := by
  refine ⟨h.1.const_smul c, ?_, ?_⟩
  · intro x hx
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [h.2.1 x hx, mul_add, intervalIntegral.integral_const_mul]
  · intro x hx
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [h.2.2 x hx, mul_add, ← intervalIntegral.integral_const_mul]
    have hcongr : (∫ t in (0 : ℝ)..x, c * (((q t : ℂ) - lam) * y t)) =
        ∫ t in (0 : ℝ)..x, ((q t : ℂ) - lam) * (c * y t) :=
      intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hcongr]

theorem IsEdgeCaratheodorySol.sub {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {lam : ℂ} {y₁ y'₁ y₂ y'₂ : ℝ → ℂ}
    (h₁ : IsEdgeCaratheodorySol q L lam y₁ y'₁)
    (h₂ : IsEdgeCaratheodorySol q L lam y₂ y'₂) :
    IsEdgeCaratheodorySol q L lam (y₁ - y₂) (y'₁ - y'₂) := by
  have hsub1 : y₁ - y₂ = y₁ + (-1 : ℂ) • y₂ := by ext x; simp [sub_eq_add_neg]
  have hsub2 : y'₁ - y'₂ = y'₁ + (-1 : ℂ) • y'₂ := by ext x; simp [sub_eq_add_neg]
  rw [hsub1, hsub2]
  exact h₁.add hL hq (h₂.smul (-1))

private lemma tendsto_integral_div_right {f : ℝ → ℂ} {L : ℝ} (hL : 0 < L)
    (hf : ContinuousOn f (Icc 0 L)) :
    Tendsto (fun x : ℝ ↦ (∫ t in (0 : ℝ)..x, f t) / (x : ℂ))
      (nhdsWithin 0 (Ioo 0 L)) (nhds (f 0)) := by
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousWithinAt_iff.mp (hf 0 h0L) (ε / 2) (half_pos hε)
  refine ⟨min δ L, lt_min hδ0 hL, fun x hx hdist ↦ ?_⟩
  have hx0 : 0 < x := hx.1
  have hxL : x ∈ Icc 0 L := ⟨hx.1.le, hx.2.le⟩
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx0)
  have hf_int : IntervalIntegrable f volume 0 x :=
    (hf.mono (uIcc_subset_Icc h0L hxL)).intervalIntegrable
  have hsub_eq : (∫ t in (0 : ℝ)..x, f t) / (x : ℂ) - f 0 =
      (∫ t in (0 : ℝ)..x, (f t - f 0)) / (x : ℂ) := by
    rw [intervalIntegral.integral_sub hf_int intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, sub_div,
      mul_div_cancel_left₀ _ hx_ne]
  have hbound : ‖∫ t in (0 : ℝ)..x, (f t - f 0)‖ ≤ (ε / 2) * |x - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    rw [uIoc_of_le hx0.le] at ht
    have htIcc : t ∈ Icc 0 L := ⟨ht.1.le, ht.2.trans hx.2.le⟩
    have htdist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      rw [Real.dist_eq, sub_zero, abs_of_pos hx0] at hdist
      exact ht.2.trans_lt (hdist.trans_le (min_le_left _ _))
    rw [← dist_eq_norm]
    exact (hδ htIcc htdist).le
  rw [dist_eq_norm, hsub_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg hx0.le]
  rw [sub_zero, abs_of_pos hx0] at hbound
  have hdiv : ‖∫ t in (0 : ℝ)..x, (f t - f 0)‖ / x ≤ ε / 2 :=
    (div_le_iff₀ hx0).mpr (by simpa [mul_comm] using hbound)
  exact hdiv.trans_lt (half_lt_self hε)

private lemma hasDerivAt_mul_sphericalBesselJ_zero_at_zero (ρ : ℂ) :
    HasDerivAt (fun x : ℝ ↦ (x : ℂ) * sphericalBesselJ 0 (ρ * x)) 1 0 := by
  by_cases hρ : ρ = 0
  · subst hρ
    have hfun : (fun x : ℝ ↦ (x : ℂ) * sphericalBesselJ 0 ((0 : ℂ) * x)) =
        fun x : ℝ ↦ (x : ℂ) := by
      ext x; simp
    rw [hfun]
    exact Complex.ofRealCLM.hasDerivAt
  · have hfun : (fun x : ℝ ↦ (x : ℂ) * sphericalBesselJ 0 (ρ * x)) =
        fun x : ℝ ↦ sin (ρ * x) / ρ := by
      ext x
      exact eq_div_of_mul_eq hρ (by
        calc ((x : ℂ) * sphericalBesselJ 0 (ρ * x)) * ρ
            = (ρ * (x : ℂ)) * sphericalBesselJ 0 (ρ * x) := by ring
          _ = sin (ρ * x) := mul_sphericalBesselJ_zero_eq_sin (ρ * x))
    rw [hfun]
    have h1 : HasDerivAt (fun x : ℝ ↦ ρ * (x : ℂ)) (ρ * 1) 0 :=
      (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul ρ
    have h2 := (Complex.hasDerivAt_sin (ρ * (0 : ℝ))).comp (0 : ℝ) h1
    convert h2.div_const ρ using 1
    · rfl
    · simp only [Complex.ofReal_zero, mul_zero, cos_zero, mul_one, one_mul, div_self hρ]

private lemma tendsto_duhamelStep_div_right {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ a b : ℂ) :
    Tendsto (fun x : ℝ ↦
        SturmLiouville.duhamelStep q ρ (SturmLiouville.cauchySol q ρ a b) x / (x : ℂ))
      (nhdsWithin 0 (Ioo 0 L)) (nhds 0) := by
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hLL : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
  let y : ℝ → ℂ := SturmLiouville.cauchySol q ρ a b
  have hy_cont : ContinuousOn y (Icc 0 L) := SturmLiouville.continuousOn_cauchySol hL hq ρ a b
  obtain ⟨M_y, hM_y⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_cont
  let C : ℝ := Real.exp (|ρ.im| * L) * max M_y 0
  have hint_abs : IntervalIntegrable (fun s ↦ |q s|) volume 0 L := by
    have h1 := (intervalIntegrable_q_complex hq h0L hLL).norm
    simpa [Complex.norm_real, Real.norm_eq_abs] using h1
  let Q : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, |q s|
  have hQ_cont : ContinuousOn Q (Icc 0 L) := by
    rw [← uIcc_of_le hL.le]
    exact (hint_abs.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).continuousOn
  have hQ_tendsto : Tendsto Q (nhdsWithin 0 (Ioo 0 L)) (nhds 0) := by
    have h1 : ContinuousWithinAt Q (Ioo 0 L) 0 := (hQ_cont 0 h0L).mono Ioo_subset_Icc_self
    have h0 : Q 0 = 0 := by simp [Q]
    rw [ContinuousWithinAt, h0] at h1
    exact h1
  have hC_tendsto : Tendsto (fun x : ℝ ↦ C * Q x) (nhdsWithin 0 (Ioo 0 L)) (nhds 0) := by
    simpa using tendsto_const_nhds.mul hQ_tendsto
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC_tendsto
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : 0 < x := hx.1
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hx0.le, SturmLiouville.duhamelStep_def]
  have hint_rhs : IntervalIntegrable (fun s ↦ (x * C) * |q s|) volume 0 x :=
    (hint_abs.mono_set (uIcc_subset_Icc left_mem_uIcc (mem_uIcc_of_le hx0.le hx.2.le))).const_mul _
  have hnorm_int : ‖∫ s in (0 : ℝ)..x, ((x - s : ℝ) : ℂ) *
      sphericalBesselJ 0 (ρ * (x - s)) * (q s : ℂ) * y s‖ ≤
      ∫ s in (0 : ℝ)..x, (x * C) * |q s| := by
    refine intervalIntegral.norm_integral_le_of_norm_le hx0.le ?_ hint_rhs
    filter_upwards with s hs
    have hsIcc : s ∈ Icc 0 x := Ioc_subset_Icc_self hs
    have hsL : s ∈ Icc 0 L := ⟨hsIcc.1, hsIcc.2.trans hx.2.le⟩
    set u : ℝ := (x - s) / x
    have hu : u ∈ Icc (-1 : ℝ) 1 := by
      refine ⟨?_, (div_le_one hx0).mpr (by linarith [hsIcc.1])⟩
      have : 0 ≤ u := div_nonneg (sub_nonneg.mpr hsIcc.2) hx0.le
      linarith
    have hxu : (x : ℂ) * (u : ℂ) = ((x - s : ℝ) : ℂ) := by
      dsimp [u]; push_cast; field_simp [hx0.ne']
    have hcast : ((x - s : ℝ) : ℂ) = (x : ℂ) - (s : ℂ) := Complex.ofReal_sub x s
    have hker : ‖((x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (x - s))‖ ≤
        x * Real.exp (|ρ.im| * L) := by
      have hrew : ((x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * ((x - s : ℝ) : ℂ)) =
          (x : ℂ) * ((u : ℂ) * sphericalBesselJ 0 ((ρ * x) * u)) := by
        rw [← mul_assoc, hxu, mul_assoc (ρ : ℂ), hxu]
      rw [← hcast, hrew, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0.le]
      have hb := Complex.norm_mul_sphericalBesselJ_zero_le_cosh (ρ * x) hu
      have him : |(ρ * x).im| ≤ |ρ.im| * L := by
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
          abs_mul, abs_of_pos hx0]
        exact mul_le_mul_of_nonneg_left hx.2.le (abs_nonneg _)
      have hcosh : Real.cosh (ρ * x).im ≤ Real.exp (|ρ.im| * L) := by
        rw [Real.cosh_eq]
        have h1 : Real.exp (ρ * x).im ≤ Real.exp (|ρ.im| * L) :=
          Real.exp_le_exp.mpr ((le_abs_self _).trans him)
        have h2 : Real.exp (-(ρ * x).im) ≤ Real.exp (|ρ.im| * L) :=
          Real.exp_le_exp.mpr ((neg_le_abs _).trans him)
        linarith
      exact mul_le_mul_of_nonneg_left (hb.trans hcosh) hx0.le
    have hy_s : ‖y s‖ ≤ max M_y 0 := (hM_y s hsL).trans (le_max_left M_y 0)
    calc ‖((x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (x - s)) * (q s : ℂ) * y s‖
        = ‖((x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (x - s))‖ *
            ‖(q s : ℂ)‖ * ‖y s‖ := by simp only [norm_mul]
      _ ≤ (x * Real.exp (|ρ.im| * L)) * |q s| * max M_y 0 := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hker (abs_nonneg _)) hy_s
            (norm_nonneg _) (mul_nonneg (by positivity) (abs_nonneg _))
      _ = (x * C) * |q s| := by dsimp [C]; ring
  rw [intervalIntegral.integral_const_mul] at hnorm_int
  calc ‖∫ s in (0 : ℝ)..x, ((x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (x - s)) *
          (q s : ℂ) * y s‖ / x
      ≤ (x * C * Q x) / x := div_le_div_of_nonneg_right hnorm_int hx0.le
    _ = C * Q x := by field_simp [hx0.ne']

/-- `cauchySol q ρ a b` and `cauchySolDeriv q ρ a b` form a Carathéodory solution pair on
$[0, L]$. -/
theorem isEdgeCaratheodorySol_cauchySol {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ a b : ℂ) :
    IsEdgeCaratheodorySol q L (ρ ^ 2)
      (SturmLiouville.cauchySol q ρ a b) (SturmLiouville.cauchySolDeriv q ρ a b) := by
  obtain ⟨y', hy'_cont, hy_int, hy'_int⟩ := SturmLiouville.isCaratheodorySol_cauchySol hL hq ρ a b
  have hy'0 : y' 0 = b := by
    have hlim1 : Tendsto (fun x : ℝ ↦ (SturmLiouville.cauchySol q ρ a b x - a) / (x : ℂ))
        (nhdsWithin 0 (Ioo 0 L)) (nhds (y' 0)) := by
      refine (tendsto_integral_div_right hL hy'_cont).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [hy_int x ⟨hx.1.le, hx.2.le⟩, SturmLiouville.cauchySol_zero_point]
      ring
    have hlim2 : Tendsto (fun x : ℝ ↦ (SturmLiouville.cauchySol q ρ a b x - a) / (x : ℂ))
        (nhdsWithin 0 (Ioo 0 L)) (nhds b) := by
      have hbase_deriv : HasDerivAt (SturmLiouville.cauchyBase ρ a b) b 0 := by
        have hd1 : HasDerivAt (fun x : ℝ ↦ a * cos (ρ * x)) 0 0 := by
          have hcos := (Complex.hasDerivAt_cos (ρ * (0 : ℝ))).comp (0 : ℝ)
            ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul ρ)
          convert hcos.const_mul a using 1
          · rfl
          · simp only [Complex.ofRealCLM_apply, Complex.ofReal_zero, mul_zero, sin_zero,
              neg_zero, zero_mul]
        have hd2 := (hasDerivAt_mul_sphericalBesselJ_zero_at_zero ρ).const_mul b
        convert hd1.add hd2 using 1
        · ext x; simp [SturmLiouville.cauchyBase_def, mul_assoc]
        · ring
      have hbase_lim : Tendsto (fun x : ℝ ↦ (SturmLiouville.cauchyBase ρ a b x - a) / (x : ℂ))
          (nhdsWithin 0 (Ioo 0 L)) (nhds b) := by
        have hsl := hbase_deriv.tendsto_slope_zero
        have hsub : nhdsWithin (0 : ℝ) (Ioo 0 L) ≤ nhdsWithin 0 {0}ᶜ :=
          nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx.1
        refine (hsl.mono_left hsub).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x _
        simp [SturmLiouville.cauchyBase_def, div_eq_inv_mul]
      have hduh_lim := tendsto_duhamelStep_div_right hL hq ρ a b
      have hsum := hbase_lim.add hduh_lim
      rw [add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [SturmLiouville.cauchySol_eq_duhamel hL hq ρ a b ⟨hx.1.le, hx.2.le⟩]
      ring
    have := nhdsWithin_Ioo_left_neBot hL
    exact tendsto_nhds_unique hlim1 hlim2
  have hy'_eq : ∀ x ∈ Icc 0 L, y' x = SturmLiouville.cauchySolDeriv q ρ a b x := by
    intro x hx
    rw [hy'_int x hx, hy'0, SturmLiouville.cauchySolDeriv_def]
  refine ⟨hy'_cont.congr fun x hx ↦ (hy'_eq x hx).symm, ?_, ?_⟩
  · intro x hx
    rw [hy_int x hx]
    congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hx.1] at ht
    exact hy'_eq t ⟨ht.1, ht.2.trans hx.2⟩
  · intro x hx
    simp [SturmLiouville.cauchySolDeriv_def]

theorem isEdgeCaratheodorySol_phiSol {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ : ℂ) :
    IsEdgeCaratheodorySol q L (ρ ^ 2)
      (SturmLiouville.phiSol q ρ) (SturmLiouville.phiDeriv q ρ) :=
  isEdgeCaratheodorySol_cauchySol hL hq ρ 1 0

theorem isEdgeCaratheodorySol_sinSol {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ : ℂ) :
    IsEdgeCaratheodorySol q L (ρ ^ 2)
      (SturmLiouville.sinSol q ρ) (SturmLiouville.sinDeriv q ρ) :=
  isEdgeCaratheodorySol_cauchySol hL hq ρ 0 1

/-! ### Graph continuity, Kirchhoff–Neumann vertex condition, and graph solutions -/

/-- Continuity of an $M$-tuple $u = (u_1, \dots, u_M)$ on the star graph $G$: each edge component
$u_i$ is continuous on $[0, L_i]$ and all components agree at the central vertex $v$ ($x = L_i$). -/
def IsGraphContinuous {M : ℕ} (G : StarGraphData M) (u : Fin M → ℝ → ℂ) : Prop :=
  (∀ i : Fin M, ContinuousOn (u i) (Icc 0 (G.L i))) ∧
    (∀ i j : Fin M, u i (G.L i) = u j (G.L j))

theorem isGraphContinuous_def {M : ℕ} (G : StarGraphData M) (u : Fin M → ℝ → ℂ) :
    IsGraphContinuous G u ↔
      (∀ i : Fin M, ContinuousOn (u i) (Icc 0 (G.L i))) ∧
        (∀ i j : Fin M, u i (G.L i) = u j (G.L j)) := by rfl

@[simp] theorem isGraphContinuous_iff {M : ℕ} (G : StarGraphData M) (u : Fin M → ℝ → ℂ) :
    IsGraphContinuous G u ↔
      (∀ i : Fin M, ContinuousOn (u i) (Icc 0 (G.L i))) ∧
        (∀ i j : Fin M, u i (G.L i) = u j (G.L j)) := by rfl

theorem IsGraphContinuous.zero {M : ℕ} (G : StarGraphData M) :
    IsGraphContinuous G 0 :=
  ⟨fun _ ↦ continuousOn_const, fun _ _ ↦ rfl⟩

theorem IsGraphContinuous.add {M : ℕ} {G : StarGraphData M} {u v : Fin M → ℝ → ℂ}
    (hu : IsGraphContinuous G u) (hv : IsGraphContinuous G v) :
    IsGraphContinuous G (u + v) :=
  ⟨fun i ↦ (hu.1 i).add (hv.1 i), fun i j ↦ by simp [hu.2 i j, hv.2 i j]⟩

theorem IsGraphContinuous.smul {M : ℕ} {G : StarGraphData M} (c : ℂ) {u : Fin M → ℝ → ℂ}
    (hu : IsGraphContinuous G u) :
    IsGraphContinuous G (c • u) :=
  ⟨fun i ↦ (hu.1 i).const_smul c, fun i j ↦ by simp [hu.2 i j]⟩

theorem IsGraphContinuous.sub {M : ℕ} {G : StarGraphData M} {u v : Fin M → ℝ → ℂ}
    (hu : IsGraphContinuous G u) (hv : IsGraphContinuous G v) :
    IsGraphContinuous G (u - v) :=
  ⟨fun i ↦ (hu.1 i).sub (hv.1 i), fun i j ↦ by simp [hu.2 i j, hv.2 i j]⟩

/-- Outward derivative $\partial u_j(v) = -u'_j(L_j)$ at the central vertex $v$ along edge $e_j$
(directed from $x = L_j$ toward the boundary vertex $\gamma_j$ at $x = 0$). -/
def OutwardCentralDeriv {M : ℕ} (G : StarGraphData M) (u' : Fin M → ℝ → ℂ) (j : Fin M) : ℂ :=
  -u' j (G.L j)

theorem outwardCentralDeriv_def {M : ℕ} (G : StarGraphData M) (u' : Fin M → ℝ → ℂ) (j : Fin M) :
    OutwardCentralDeriv G u' j = -u' j (G.L j) := by rfl

@[simp] theorem outwardCentralDeriv_apply {M : ℕ} (G : StarGraphData M) (u' : Fin M → ℝ → ℂ)
    (j : Fin M) :
    OutwardCentralDeriv G u' j = -u' j (G.L j) := by rfl

/-- The Kirchhoff–Neumann vertex condition $\sum_{j=1}^M \partial u_j(v) = 0$ at the central
vertex $v$. -/
def SatisfiesKirchhoffNeumann {M : ℕ} (G : StarGraphData M) (u' : Fin M → ℝ → ℂ) : Prop :=
  ∑ j : Fin M, OutwardCentralDeriv G u' j = 0

theorem satisfiesKirchhoffNeumann_def {M : ℕ} (G : StarGraphData M) (u' : Fin M → ℝ → ℂ) :
    SatisfiesKirchhoffNeumann G u' ↔ ∑ j : Fin M, OutwardCentralDeriv G u' j = 0 := by rfl

@[simp] theorem satisfiesKirchhoffNeumann_iff {M : ℕ} (G : StarGraphData M) (u' : Fin M → ℝ → ℂ) :
    SatisfiesKirchhoffNeumann G u' ↔ ∑ j : Fin M, OutwardCentralDeriv G u' j = 0 := by rfl

theorem satisfiesKirchhoffNeumann_iff_sum_eq_zero {M : ℕ} (G : StarGraphData M)
    (u' : Fin M → ℝ → ℂ) :
    SatisfiesKirchhoffNeumann G u' ↔ ∑ j : Fin M, u' j (G.L j) = 0 := by
  rw [satisfiesKirchhoffNeumann_iff G]; simp [Finset.sum_neg_distrib]

theorem SatisfiesKirchhoffNeumann.zero {M : ℕ} (G : StarGraphData M) :
    SatisfiesKirchhoffNeumann G 0 := by
  rw [satisfiesKirchhoffNeumann_iff G]; simp

theorem SatisfiesKirchhoffNeumann.add {M : ℕ} {G : StarGraphData M} {u' v' : Fin M → ℝ → ℂ}
    (hu' : SatisfiesKirchhoffNeumann G u') (hv' : SatisfiesKirchhoffNeumann G v') :
    SatisfiesKirchhoffNeumann G (u' + v') := by
  rw [satisfiesKirchhoffNeumann_iff_sum_eq_zero] at hu' hv' ⊢
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  rw [hu', hv', add_zero]

theorem SatisfiesKirchhoffNeumann.smul {M : ℕ} {G : StarGraphData M} (c : ℂ)
    {u' : Fin M → ℝ → ℂ} (hu' : SatisfiesKirchhoffNeumann G u') :
    SatisfiesKirchhoffNeumann G (c • u') := by
  rw [satisfiesKirchhoffNeumann_iff_sum_eq_zero] at hu' ⊢
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [hu', mul_zero]

theorem SatisfiesKirchhoffNeumann.sub {M : ℕ} {G : StarGraphData M} {u' v' : Fin M → ℝ → ℂ}
    (hu' : SatisfiesKirchhoffNeumann G u') (hv' : SatisfiesKirchhoffNeumann G v') :
    SatisfiesKirchhoffNeumann G (u' - v') := by
  have hsub : u' - v' = u' + (-1 : ℂ) • v' := by ext j x; simp [sub_eq_add_neg]
  rw [hsub]
  exact hu'.add (hv'.smul (-1))

/-- A pair $(u, u')$ is a Carathéodory solution of $-u'' + q u = \lambda u$ on the star graph $G$
if $(u_i, u'_i)$ solves the Sturm–Liouville equation on each edge $e_i$, $u$ is continuous on the
graph, and $u'$ satisfies the Kirchhoff–Neumann condition at $v$. -/
def IsGraphSolution {M : ℕ} (G : StarGraphData M) (lam : ℂ) (u u' : Fin M → ℝ → ℂ) : Prop :=
  (∀ i : Fin M, IsEdgeCaratheodorySol (G.q i) (G.L i) lam (u i) (u' i)) ∧
    IsGraphContinuous G u ∧
    SatisfiesKirchhoffNeumann G u'

theorem isGraphSolution_def {M : ℕ} (G : StarGraphData M) (lam : ℂ) (u u' : Fin M → ℝ → ℂ) :
    IsGraphSolution G lam u u' ↔
      (∀ i : Fin M, IsEdgeCaratheodorySol (G.q i) (G.L i) lam (u i) (u' i)) ∧
        IsGraphContinuous G u ∧
        SatisfiesKirchhoffNeumann G u' := by rfl

@[simp] theorem isGraphSolution_iff {M : ℕ} (G : StarGraphData M) (lam : ℂ) (u u' : Fin M → ℝ → ℂ) :
    IsGraphSolution G lam u u' ↔
      (∀ i : Fin M, IsEdgeCaratheodorySol (G.q i) (G.L i) lam (u i) (u' i)) ∧
        IsGraphContinuous G u ∧
        SatisfiesKirchhoffNeumann G u' := by rfl

theorem IsGraphSolution.isCaratheodorySol {M : ℕ} {G : StarGraphData M} {ρ : ℂ}
    {u u' : Fin M → ℝ → ℂ} (h : IsGraphSolution G (ρ ^ 2) u u') (i : Fin M) :
    SturmLiouville.IsCaratheodorySol (G.q i) (G.L i) ρ (u i) :=
  (h.1 i).isCaratheodorySol

theorem IsGraphSolution.zero {M : ℕ} (G : StarGraphData M) (lam : ℂ) :
    IsGraphSolution G lam 0 0 :=
  ⟨fun i ↦ IsEdgeCaratheodorySol.zero (G.q i) (G.L i) lam,
    IsGraphContinuous.zero G, SatisfiesKirchhoffNeumann.zero G⟩

theorem IsGraphSolution.add {M : ℕ} {G : StarGraphData M} {lam : ℂ}
    {u₁ u'₁ u₂ u'₂ : Fin M → ℝ → ℂ}
    (h₁ : IsGraphSolution G lam u₁ u'₁) (h₂ : IsGraphSolution G lam u₂ u'₂) :
    IsGraphSolution G lam (u₁ + u₂) (u'₁ + u'₂) :=
  ⟨fun i ↦ (h₁.1 i).add (G.hL i) (G.hq i) (h₂.1 i), h₁.2.1.add h₂.2.1, h₁.2.2.add h₂.2.2⟩

theorem IsGraphSolution.smul {M : ℕ} {G : StarGraphData M} {lam : ℂ} (c : ℂ)
    {u u' : Fin M → ℝ → ℂ} (h : IsGraphSolution G lam u u') :
    IsGraphSolution G lam (c • u) (c • u') :=
  ⟨fun i ↦ (h.1 i).smul c, h.2.1.smul c, h.2.2.smul c⟩

theorem IsGraphSolution.sub {M : ℕ} {G : StarGraphData M} {lam : ℂ}
    {u₁ u'₁ u₂ u'₂ : Fin M → ℝ → ℂ}
    (h₁ : IsGraphSolution G lam u₁ u'₁) (h₂ : IsGraphSolution G lam u₂ u'₂) :
    IsGraphSolution G lam (u₁ - u₂) (u'₁ - u'₂) :=
  ⟨fun i ↦ (h₁.1 i).sub (G.hL i) (G.hq i) (h₂.1 i), h₁.2.1.sub h₂.2.1, h₁.2.2.sub h₂.2.2⟩

theorem IsGraphSolution.sum {M : ℕ} {G : StarGraphData M} {lam : ℂ} {ι : Type*}
    (s : Finset ι) {u u' : ι → Fin M → ℝ → ℂ}
    (h : ∀ k ∈ s, IsGraphSolution G lam (u k) (u' k)) :
    IsGraphSolution G lam (∑ k ∈ s, u k) (∑ k ∈ s, u' k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsGraphSolution.zero G lam
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk))

/-! ### Lagrange identity and Dirichlet uniqueness for non-real spectral parameter -/

private lemma edge_lagrange_identity {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {lam : ℂ} {y y' : ℝ → ℂ}
    (hsol : IsEdgeCaratheodorySol q L lam y y') (hy0 : y 0 = 0) :
    lam * ∫ t in (0 : ℝ)..L, y t * star (y t) =
      (∫ t in (0 : ℝ)..L, (y' t * star (y' t) + (q t : ℂ) * (y t * star (y t)))) -
        y' L * star (y L) := by
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hLL : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
  have hy_cont : ContinuousOn y (Icc 0 L) := hsol.continuousOn hL
  have hy'_int_L : IntervalIntegrable y' volume 0 L :=
    (hsol.1.mono (by rw [uIcc_of_le hL.le])).intervalIntegrable
  have hz'_int_L : IntervalIntegrable (fun t ↦ star (y' t)) volume 0 L :=
    ((continuous_star.comp_continuousOn hsol.1).mono (by rw [uIcc_of_le hL.le])).intervalIntegrable
  have hqy_int_L : IntervalIntegrable (fun t ↦ ((q t : ℂ) - lam) * y t) volume 0 L :=
    ((intervalIntegrable_q_complex hq h0L hLL).sub intervalIntegrable_const).mul_continuousOn
      (hy_cont.mono (by rw [uIcc_of_le hL.le]))
  let Y'₀ : ℝ → ℂ := fun t ↦ ∫ s in (0 : ℝ)..t, ((q s : ℂ) - lam) * y s
  let Z₀ : ℝ → ℂ := fun t ↦ ∫ s in (0 : ℝ)..t, star (y' s)
  have hY'₀_ac : AbsolutelyContinuousOnInterval Y'₀ 0 L :=
    hqy_int_L.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hZ₀_ac : AbsolutelyContinuousOnInterval Z₀ 0 L :=
    hz'_int_L.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hY'₀_ae : ∀ᵐ t, t ∈ uIoc 0 L → HasDerivAt Y'₀ (((q t : ℂ) - lam) * y t) t :=
    hqy_int_L.ae_hasDerivAt_integral.mono fun _ ht hm ↦ ht (uIoc_subset_uIcc hm) 0 left_mem_uIcc
  have hZ₀_ae : ∀ᵐ t, t ∈ uIoc 0 L → HasDerivAt Z₀ (star (y' t)) t :=
    hz'_int_L.ae_hasDerivAt_integral.mono fun _ ht hm ↦ ht (uIoc_subset_uIcc hm) 0 left_mem_uIcc
  have hibp := hY'₀_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hZ₀_ac hY'₀_ae hZ₀_ae
  have hY'₀_eq : ∀ t ∈ Icc 0 L, Y'₀ t = y' t - y' 0 := fun t ht ↦
    (sub_eq_iff_eq_add'.mpr (hsol.2.2 t ht)).symm
  have hZ₀_eq : ∀ t ∈ Icc 0 L, Z₀ t = star (y t) := by
    intro t ht
    have h1 : IntervalIntegrable y' volume 0 t :=
      (hsol.1.mono (uIcc_subset_Icc h0L ht)).intervalIntegrable
    have hcomm : Z₀ t = starRingEnd ℂ (∫ s in (0 : ℝ)..t, y' s) :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).intervalIntegral_comp_comm h1
    have hint : (∫ s in (0 : ℝ)..t, y' s) = y t := by
      have h := hsol.2.1 t ht
      rw [hy0, zero_add] at h
      exact h.symm
    rw [hcomm, hint]
    rfl
  have hY'₀_0 : Y'₀ 0 = 0 := by simp [Y'₀]
  have hZ₀_0 : Z₀ 0 = 0 := by simp [Z₀]
  rw [hY'₀_eq L hLL, hZ₀_eq L hLL, hY'₀_0, hZ₀_0, zero_mul, sub_zero] at hibp
  have hlhs : (∫ t in (0 : ℝ)..L, Y'₀ t * star (y' t)) =
      (∫ t in (0 : ℝ)..L, y' t * star (y' t)) - y' 0 * star (y L) := by
    have hcongr : (∫ t in (0 : ℝ)..L, Y'₀ t * star (y' t)) =
        ∫ t in (0 : ℝ)..L, (y' t * star (y' t) - y' 0 * star (y' t)) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hL.le] at ht
      rw [hY'₀_eq t ht]; ring
    have hprod_int : IntervalIntegrable (fun t ↦ y' t * star (y' t)) volume 0 L :=
      hy'_int_L.mul_continuousOn
        ((continuous_star.comp_continuousOn hsol.1).mono (by rw [uIcc_of_le hL.le]))
    rw [hcongr, intervalIntegral.integral_sub hprod_int (hz'_int_L.const_mul _),
      intervalIntegral.integral_const_mul]
    change (∫ t in (0 : ℝ)..L, y' t * star (y' t)) - y' 0 * Z₀ L = _
    rw [hZ₀_eq L hLL]
  have hrhs : (∫ t in (0 : ℝ)..L, (((q t : ℂ) - lam) * y t) * Z₀ t) =
      (∫ t in (0 : ℝ)..L, (q t : ℂ) * (y t * star (y t))) -
        lam * ∫ t in (0 : ℝ)..L, y t * star (y t) := by
    have hys_cont : ContinuousOn (fun t ↦ y t * star (y t)) (Icc 0 L) :=
      hy_cont.mul (continuous_star.comp_continuousOn hy_cont)
    have hys_int : IntervalIntegrable (fun t ↦ y t * star (y t)) volume 0 L :=
      (hys_cont.mono (by rw [uIcc_of_le hL.le])).intervalIntegrable
    have hqys_int : IntervalIntegrable (fun t ↦ (q t : ℂ) * (y t * star (y t))) volume 0 L :=
      (intervalIntegrable_q_complex hq h0L hLL).mul_continuousOn
        (hys_cont.mono (by rw [uIcc_of_le hL.le]))
    have hcongr : (∫ t in (0 : ℝ)..L, (((q t : ℂ) - lam) * y t) * Z₀ t) =
        ∫ t in (0 : ℝ)..L, ((q t : ℂ) * (y t * star (y t)) - lam * (y t * star (y t))) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hL.le] at ht
      rw [hZ₀_eq t ht]; ring
    rw [hcongr, intervalIntegral.integral_sub hqys_int (hys_int.const_mul lam),
      intervalIntegral.integral_const_mul]
  have hadd_int : (∫ t in (0 : ℝ)..L, (y' t * star (y' t) + (q t : ℂ) * (y t * star (y t)))) =
      (∫ t in (0 : ℝ)..L, y' t * star (y' t)) +
        ∫ t in (0 : ℝ)..L, (q t : ℂ) * (y t * star (y t)) := by
    have hys_cont : ContinuousOn (fun t ↦ y t * star (y t)) (Icc 0 L) :=
      hy_cont.mul (continuous_star.comp_continuousOn hy_cont)
    have hprod_int : IntervalIntegrable (fun t ↦ y' t * star (y' t)) volume 0 L :=
      hy'_int_L.mul_continuousOn
        ((continuous_star.comp_continuousOn hsol.1).mono (by rw [uIcc_of_le hL.le]))
    have hqys_int : IntervalIntegrable (fun t ↦ (q t : ℂ) * (y t * star (y t))) volume 0 L :=
      (intervalIntegrable_q_complex hq h0L hLL).mul_continuousOn
        (hys_cont.mono (by rw [uIcc_of_le hL.le]))
    exact intervalIntegral.integral_add hprod_int hqys_int
  rw [hlhs, hrhs] at hibp
  rw [hadd_int]
  linear_combination -hibp

private lemma eq_zero_on_Icc_of_integral_normSq_eq_zero {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 L))
    (hint : (∫ t in (0 : ℝ)..L, Complex.normSq (f t)) = 0) :
    ∀ x ∈ Icc 0 L, f x = 0 := by
  have hns_cont : ContinuousOn (fun t ↦ Complex.normSq (f t)) (Icc 0 L) :=
    Complex.continuous_normSq.comp_continuousOn hf
  have hns_int : IntegrableOn (fun t ↦ Complex.normSq (f t)) (Ioc 0 L) volume :=
    ((hns_cont.mono (by rw [uIcc_of_le hL.le])).intervalIntegrable).1
  rw [intervalIntegral.integral_of_le hL.le] at hint
  have hae : (fun t ↦ Complex.normSq (f t)) =ᵐ[volume.restrict (Ioc 0 L)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ Complex.normSq_nonneg _) hns_int).mp hint
  have hopen : ∀ x ∈ Ioo 0 L, f x = 0 := by
    intro x hx
    by_contra hfx
    have hpos : 0 < Complex.normSq (f x) := Complex.normSq_pos.mpr hfx
    obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousWithinAt_iff.mp
      (hns_cont x ⟨hx.1.le, hx.2.le⟩) (Complex.normSq (f x) / 2) (half_pos hpos)
    let a : ℝ := max 0 (x - δ / 2)
    let b : ℝ := min L (x + δ / 2)
    have hab : a < b := by
      dsimp [a, b]
      refine max_lt (lt_min hL (by linarith [hx.1])) (lt_min (by linarith [hx.2]) (by linarith))
    have hsub : Ioo a b ⊆ Ioc 0 L := fun t ht ↦
      ⟨lt_of_le_of_lt (le_max_left _ _) ht.1, ht.2.le.trans (min_le_left _ _)⟩
    have hae_sub : ∀ᵐ t ∂(volume.restrict (Ioo a b)), Complex.normSq (f t) = 0 :=
      ae_mono (Measure.restrict_mono hsub le_rfl) hae
    have hfalse : ∀ᵐ t ∂(volume.restrict (Ioo a b)), False := by
      filter_upwards [hae_sub, ae_restrict_mem measurableSet_Ioo] with t h0 ht
      have htIcc : t ∈ Icc 0 L := Ioc_subset_Icc_self (hsub ht)
      have htdist : dist t x < δ := by
        rw [Real.dist_eq, abs_lt]
        constructor
        · have : x - δ / 2 < t := lt_of_le_of_lt (le_max_right _ _) ht.1
          linarith
        · have : t < x + δ / 2 := lt_of_lt_of_le ht.2 (min_le_right _ _)
          linarith
      have hclose := hδ htIcc htdist
      rw [Real.dist_eq, abs_lt] at hclose
      linarith
    have hvol0 : volume (Ioo a b) = 0 := by
      have h1 := ae_iff.mp hfalse
      simpa [Measure.restrict_apply_univ] using h1
    rw [Real.volume_Ioo] at hvol0
    exact (ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))) hvol0
  intro x hx
  by_cases hx0 : x = 0
  · subst hx0
    have hlim : Tendsto f (nhdsWithin 0 (Ioo 0 L)) (nhds (f 0)) :=
      (hf 0 ⟨le_rfl, hL.le⟩).mono Ioo_subset_Icc_self
    have hlim0 : Tendsto f (nhdsWithin 0 (Ioo 0 L)) (nhds 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact (hopen t ht).symm)
    have := nhdsWithin_Ioo_left_neBot hL
    exact tendsto_nhds_unique hlim hlim0
  · by_cases hxL : x = L
    · subst hxL
      have hlim : Tendsto f (nhdsWithin x (Ioo 0 x)) (nhds (f x)) :=
        (hf x ⟨hL.le, le_rfl⟩).mono Ioo_subset_Icc_self
      have hlim0 : Tendsto f (nhdsWithin x (Ioo 0 x)) (nhds 0) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [self_mem_nhdsWithin] with t ht
          exact (hopen t ht).symm)
      have := nhdsWithin_Ioo_right_neBot hL
      exact tendsto_nhds_unique hlim hlim0
    · exact hopen x ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), lt_of_le_of_ne hx.2 hxL⟩

/-- Global Lagrange identity on the star graph $G$ for a graph solution $(u, u')$ vanishing at
all boundary vertices $\gamma_1, \dots, \gamma_M$. -/
theorem graph_lagrange_identity {M : ℕ} {G : StarGraphData M} {lam : ℂ}
    {u u' : Fin M → ℝ → ℂ} (hsol : IsGraphSolution G lam u u') (h0 : ∀ i : Fin M, u i 0 = 0) :
    lam * ∑ i : Fin M, ∫ t in (0 : ℝ)..G.L i, u i t * star (u i t) =
      ∑ i : Fin M, ∫ t in (0 : ℝ)..G.L i,
        (u' i t * star (u' i t) + (G.q i t : ℂ) * (u i t * star (u i t))) := by
  by_cases hM : M = 0
  · subst hM; simp
  · have hpos : 0 < M := Nat.pos_of_ne_zero hM
    let i₀ : Fin M := ⟨0, hpos⟩
    let c : ℂ := star (u i₀ (G.L i₀))
    have hbdry_sum : ∑ i : Fin M, u' i (G.L i) * star (u i (G.L i)) = 0 := by
      have hcongr : (∑ i : Fin M, u' i (G.L i) * star (u i (G.L i))) =
          (∑ i : Fin M, u' i (G.L i)) * c := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [c]
        rw [hsol.2.1.2 i i₀]
      have hkn : ∑ i : Fin M, u' i (G.L i) = 0 :=
        (satisfiesKirchhoffNeumann_iff_sum_eq_zero G u').mp hsol.2.2
      rw [hcongr, hkn, zero_mul]
    rw [Finset.mul_sum]
    have hsum_eq : (∑ i : Fin M, lam * ∫ t in (0 : ℝ)..G.L i, u i t * star (u i t)) =
        (∑ i : Fin M, ∫ t in (0 : ℝ)..G.L i,
          (u' i t * star (u' i t) + (G.q i t : ℂ) * (u i t * star (u i t)))) -
          ∑ i : Fin M, u' i (G.L i) * star (u i (G.L i)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact edge_lagrange_identity (G.hL i) (G.hq i) (hsol.1 i) (h0 i)
    rw [hsum_eq, hbdry_sum, sub_zero]

/-- Uniqueness of the Dirichlet boundary value problem on $\Omega$ for $\lambda \notin \mathbb{R}$:
any graph solution of $-u'' + q u = \lambda u$ with $\mathrm{Im}\lambda \ne 0$ that vanishes
at every boundary vertex $\gamma_i$ ($x = 0$) vanishes identically on every edge $[0, L_i]$. -/
theorem eq_zero_of_isGraphSolution_of_im_ne_zero {M : ℕ} {G : StarGraphData M} {lam : ℂ}
    (hlam : lam.im ≠ 0) {u u' : Fin M → ℝ → ℂ} (hsol : IsGraphSolution G lam u u')
    (h0 : ∀ i : Fin M, u i 0 = 0) :
    ∀ i : Fin M, ∀ x ∈ Icc 0 (G.L i), u i x = 0 := by
  have hlag := graph_lagrange_identity hsol h0
  let normInt : Fin M → ℝ := fun i ↦ ∫ t in (0 : ℝ)..G.L i, Complex.normSq (u i t)
  have hlhs_eq : (∑ i : Fin M, ∫ t in (0 : ℝ)..G.L i, u i t * star (u i t)) =
      ((∑ i : Fin M, normInt i : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hL := G.hL i
    have hu_cont : ContinuousOn (u i) (Icc 0 (G.L i)) := (hsol.1 i).continuousOn hL
    have hns_cont : ContinuousOn (fun t ↦ Complex.normSq (u i t)) (Icc 0 (G.L i)) :=
      Complex.continuous_normSq.comp_continuousOn hu_cont
    have hns_int : IntervalIntegrable (fun t ↦ Complex.normSq (u i t)) volume 0 (G.L i) :=
      (hns_cont.mono (by rw [uIcc_of_le hL.le])).intervalIntegrable
    have hcongr : (∫ t in (0 : ℝ)..G.L i, u i t * star (u i t)) =
        ∫ t in (0 : ℝ)..G.L i, ((Complex.normSq (u i t) : ℝ) : ℂ) :=
      intervalIntegral.integral_congr fun t _ ↦ Complex.mul_conj (u i t)
    rw [hcongr]
    apply Complex.ext
    · have hre := (Complex.reCLM : ℂ →L[ℝ] ℝ).intervalIntegral_comp_comm
        (intervalIntegrable_ofReal hns_int)
      simpa [normInt] using hre.symm
    · have him := (Complex.imCLM : ℂ →L[ℝ] ℝ).intervalIntegral_comp_comm
        (intervalIntegrable_ofReal hns_int)
      simpa using him.symm
  have hrhs_im :
      (∑ i : Fin M, ∫ t in (0 : ℝ)..G.L i,
        (u' i t * star (u' i t) + (G.q i t : ℂ) * (u i t * star (u i t)))).im = 0 := by
    rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hL := G.hL i
    have h0L : (0 : ℝ) ∈ Icc 0 (G.L i) := ⟨le_rfl, hL.le⟩
    have hLL : G.L i ∈ Icc 0 (G.L i) := ⟨hL.le, le_rfl⟩
    have hu_cont : ContinuousOn (u i) (Icc 0 (G.L i)) := (hsol.1 i).continuousOn hL
    have hu'_cont : ContinuousOn (u' i) (Icc 0 (G.L i)) := (hsol.1 i).1
    have hns_u : ContinuousOn (fun t ↦ Complex.normSq (u i t)) (Icc 0 (G.L i)) :=
      Complex.continuous_normSq.comp_continuousOn hu_cont
    have hns_u' : ContinuousOn (fun t ↦ Complex.normSq (u' i t)) (Icc 0 (G.L i)) :=
      Complex.continuous_normSq.comp_continuousOn hu'_cont
    have hint_real : IntervalIntegrable
        (fun t ↦ Complex.normSq (u' i t) + G.q i t * Complex.normSq (u i t)) volume 0 (G.L i) := by
      have h1 : IntervalIntegrable (fun t ↦ Complex.normSq (u' i t)) volume 0 (G.L i) :=
        (hns_u'.mono (by rw [uIcc_of_le hL.le])).intervalIntegrable
      have hq_real : IntervalIntegrable (G.q i) volume 0 (G.L i) := by
        have hqc := intervalIntegrable_q_complex (G.hq i) h0L hLL
        exact ⟨Complex.reCLM.integrable_comp hqc.1, Complex.reCLM.integrable_comp hqc.2⟩
      have h2 : IntervalIntegrable (fun t ↦ G.q i t * Complex.normSq (u i t)) volume 0 (G.L i) :=
        hq_real.mul_continuousOn (hns_u.mono (by rw [uIcc_of_le hL.le]))
      exact h1.add h2
    have hcongr : (∫ t in (0 : ℝ)..G.L i,
        (u' i t * star (u' i t) + (G.q i t : ℂ) * (u i t * star (u i t)))) =
        ∫ t in (0 : ℝ)..G.L i,
          ((Complex.normSq (u' i t) + G.q i t * Complex.normSq (u i t) : ℝ) : ℂ) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      change u' i t * starRingEnd ℂ (u' i t) +
        (G.q i t : ℂ) * (u i t * starRingEnd ℂ (u i t)) = _
      rw [Complex.mul_conj, Complex.mul_conj]
      push_cast; ring
    rw [hcongr]
    have him := (Complex.imCLM : ℂ →L[ℝ] ℝ).intervalIntegral_comp_comm
      (intervalIntegrable_ofReal hint_real)
    simpa using him.symm
  rw [hlhs_eq] at hlag
  have him_eq : lam.im * (∑ i : Fin M, normInt i) = 0 := by
    have h := congrArg Complex.im hlag
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
      hrhs_im] at h
    exact h
  have hsum_zero : ∑ i : Fin M, normInt i = 0 :=
    (mul_eq_zero.mp him_eq).resolve_left hlam
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin M)), 0 ≤ normInt i := fun i _ ↦
    intervalIntegral.integral_nonneg (G.hL i).le fun _ _ ↦ Complex.normSq_nonneg _
  have hterm_zero : ∀ i : Fin M, normInt i = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero i (Finset.mem_univ i)
  intro i x hx
  exact eq_zero_on_Icc_of_integral_normSq_eq_zero (G.hL i) ((hsol.1 i).continuousOn (G.hL i))
    (hterm_zero i) x hx

/-! ### Edge fundamental system, Weyl matrix equations, and Weyl solutions -/

/-- Edge Neumann-normalized fundamental solution $\varphi_i(\rho, x)$ on edge $e_i$
satisfying $\varphi_i(\rho, 0) = 1$ and $\varphi'_i(\rho, 0) = 0$. -/
def edgePhi {M : ℕ} (G : StarGraphData M) (i : Fin M) (ρ : ℂ) (x : ℝ) : ℂ :=
  SturmLiouville.phiSol (G.q i) ρ x

theorem edgePhi_def {M : ℕ} (G : StarGraphData M) (i : Fin M) (ρ : ℂ) (x : ℝ) :
    edgePhi G i ρ x = SturmLiouville.phiSol (G.q i) ρ x := by rfl

@[simp] theorem edgePhi_apply {M : ℕ} (G : StarGraphData M) (i : Fin M) (ρ : ℂ) (x : ℝ) :
    edgePhi G i ρ x = SturmLiouville.phiSol (G.q i) ρ x := by rfl

/-- Spatial derivative $\varphi'_i(\rho, x)$ on edge $e_i$. -/
def edgePhiDeriv {M : ℕ} (G : StarGraphData M) (i : Fin M) (ρ : ℂ) (x : ℝ) : ℂ :=
  SturmLiouville.phiDeriv (G.q i) ρ x

theorem edgePhiDeriv_def {M : ℕ} (G : StarGraphData M) (i : Fin M) (ρ : ℂ) (x : ℝ) :
    edgePhiDeriv G i ρ x = SturmLiouville.phiDeriv (G.q i) ρ x := by rfl

@[simp] theorem edgePhiDeriv_apply {M : ℕ} (G : StarGraphData M) (i : Fin M) (ρ : ℂ) (x : ℝ) :
    edgePhiDeriv G i ρ x = SturmLiouville.phiDeriv (G.q i) ρ x := by rfl

/-- Edge Dirichlet-normalized fundamental solution $S_i(\rho, x)$ on edge $e_i$
satisfying $S_i(\rho, 0) = 0$ and $S'_i(\rho, 0) = 1$. -/
def edgeSin {M : ℕ} (G : StarGraphData M) (i : Fin M) (ρ : ℂ) (x : ℝ) : ℂ :=
  SturmLiouville.sinSol (G.q i) ρ x

theorem edgeSin_def {M : ℕ} (G : StarGraphData M) (i : Fin M) (ρ : ℂ) (x : ℝ) :
    edgeSin G i ρ x = SturmLiouville.sinSol (G.q i) ρ x := by rfl

@[simp] theorem edgeSin_apply {M : ℕ} (G : StarGraphData M) (i : Fin M) (ρ : ℂ) (x : ℝ) :
    edgeSin G i ρ x = SturmLiouville.sinSol (G.q i) ρ x := by rfl

/-- Spatial derivative $S'_i(\rho, x)$ on edge $e_i$. -/
def edgeSinDeriv {M : ℕ} (G : StarGraphData M) (i : Fin M) (ρ : ℂ) (x : ℝ) : ℂ :=
  SturmLiouville.sinDeriv (G.q i) ρ x

theorem edgeSinDeriv_def {M : ℕ} (G : StarGraphData M) (i : Fin M) (ρ : ℂ) (x : ℝ) :
    edgeSinDeriv G i ρ x = SturmLiouville.sinDeriv (G.q i) ρ x := by rfl

@[simp] theorem edgeSinDeriv_apply {M : ℕ} (G : StarGraphData M) (i : Fin M) (ρ : ℂ) (x : ℝ) :
    edgeSinDeriv G i ρ x = SturmLiouville.sinDeriv (G.q i) ρ x := by rfl

theorem edgePhi_zero {M : ℕ} (G : StarGraphData M) (i : Fin M) (ρ : ℂ) :
    edgePhi G i ρ 0 = 1 := by
  rw [edgePhi_apply G]; simp

theorem edgePhiDeriv_zero {M : ℕ} (G : StarGraphData M) (i : Fin M) (ρ : ℂ) :
    edgePhiDeriv G i ρ 0 = 0 := by
  rw [edgePhiDeriv_apply G]; simp

theorem edgeSin_zero {M : ℕ} (G : StarGraphData M) (i : Fin M) (ρ : ℂ) :
    edgeSin G i ρ 0 = 0 := by
  rw [edgeSin_apply G]; simp

theorem edgeSinDeriv_zero {M : ℕ} (G : StarGraphData M) (i : Fin M) (ρ : ℂ) :
    edgeSinDeriv G i ρ 0 = 1 := by
  rw [edgeSinDeriv_apply G]; simp

/-- Unit Wronskian $\varphi_i(\rho, x) S'_i(\rho, x) - \varphi'_i(\rho, x) S_i(\rho, x) = 1$
on edge $e_i$. -/
theorem edgePhi_mul_edgeSinDeriv_sub_edgePhiDeriv_mul_edgeSin {M : ℕ} (G : StarGraphData M)
    (i : Fin M) (ρ : ℂ) {x : ℝ} (hx : x ∈ Icc 0 (G.L i)) :
    edgePhi G i ρ x * edgeSinDeriv G i ρ x - edgePhiDeriv G i ρ x * edgeSin G i ρ x = 1 :=
  SturmLiouville.phiSol_mul_sinDeriv_sub_phiDeriv_mul_sinSol (G.hL i) (G.hq i) ρ hx

/-- Vertex continuity and Kirchhoff–Neumann system characterizing the Weyl matrix
$W = \mathbf{M}(\rho^2)$ at spectral parameter $\rho$:
$\varphi_i(\rho, L_i) + W_{ii} S_i(\rho, L_i) = W_{ij} S_j(\rho, L_j)$ for $j \ne i$, and
$\varphi'_i(\rho, L_i) + \sum_{j=1}^M W_{ij} S'_j(\rho, L_j) = 0$. -/
def IsWeylMatrixAt {M : ℕ} (G : StarGraphData M) (ρ : ℂ) (W : Matrix (Fin M) (Fin M) ℂ) : Prop :=
  (∀ i j : Fin M, j ≠ i →
      edgePhi G i ρ (G.L i) + W i i * edgeSin G i ρ (G.L i) =
        W i j * edgeSin G j ρ (G.L j)) ∧
    (∀ i : Fin M,
      edgePhiDeriv G i ρ (G.L i) + ∑ j : Fin M, W i j * edgeSinDeriv G j ρ (G.L j) = 0)

theorem isWeylMatrixAt_def {M : ℕ} (G : StarGraphData M) (ρ : ℂ) (W : Matrix (Fin M) (Fin M) ℂ) :
    IsWeylMatrixAt G ρ W ↔
      (∀ i j : Fin M, j ≠ i →
          edgePhi G i ρ (G.L i) + W i i * edgeSin G i ρ (G.L i) =
            W i j * edgeSin G j ρ (G.L j)) ∧
        (∀ i : Fin M,
          edgePhiDeriv G i ρ (G.L i) + ∑ j : Fin M, W i j * edgeSinDeriv G j ρ (G.L j) = 0) := by
  have _ := G.L; exact Iff.rfl

@[simp] theorem isWeylMatrixAt_iff {M : ℕ} (G : StarGraphData M) (ρ : ℂ)
    (W : Matrix (Fin M) (Fin M) ℂ) :
    IsWeylMatrixAt G ρ W ↔
      (∀ i j : Fin M, j ≠ i →
          edgePhi G i ρ (G.L i) + W i i * edgeSin G i ρ (G.L i) =
            W i j * edgeSin G j ρ (G.L j)) ∧
        (∀ i : Fin M,
          edgePhiDeriv G i ρ (G.L i) + ∑ j : Fin M, W i j * edgeSinDeriv G j ρ (G.L j) = 0) := by
  have _ := G.L; exact Iff.rfl

/-- Fundamental-system representation of the $i$-th Weyl solution $w_i(\rho, \cdot)$ on the star
graph $G$: $w_i(\rho, x) = \varphi_i(\rho, x) + W_{ii} S_i(\rho, x)$ on edge $e_i$, and
$w_i(\rho, x) = W_{ij} S_j(\rho, x)$ on edge $e_j$ for $j \ne i$. -/
def weylSolution {M : ℕ} (G : StarGraphData M) (ρ : ℂ) (W : Matrix (Fin M) (Fin M) ℂ)
    (i : Fin M) : Fin M → ℝ → ℂ :=
  fun j x ↦ (if j = i then edgePhi G i ρ x else 0) + W i j * edgeSin G j ρ x

theorem weylSolution_def {M : ℕ} (G : StarGraphData M) (ρ : ℂ) (W : Matrix (Fin M) (Fin M) ℂ)
    (i : Fin M) :
    weylSolution G ρ W i =
      fun j x ↦ (if j = i then edgePhi G i ρ x else 0) + W i j * edgeSin G j ρ x := by rfl

@[simp] theorem weylSolution_apply {M : ℕ} (G : StarGraphData M) (ρ : ℂ)
    (W : Matrix (Fin M) (Fin M) ℂ) (i j : Fin M) (x : ℝ) :
    weylSolution G ρ W i j x =
      (if j = i then edgePhi G i ρ x else 0) + W i j * edgeSin G j ρ x := by rfl

theorem weylSolution_apply_self {M : ℕ} (G : StarGraphData M) (ρ : ℂ)
    (W : Matrix (Fin M) (Fin M) ℂ) (i : Fin M) (x : ℝ) :
    weylSolution G ρ W i i x = edgePhi G i ρ x + W i i * edgeSin G i ρ x := by
  rw [weylSolution_apply G]; simp

theorem weylSolution_apply_of_ne {M : ℕ} (G : StarGraphData M) (ρ : ℂ)
    (W : Matrix (Fin M) (Fin M) ℂ) {i j : Fin M} (hji : j ≠ i) (x : ℝ) :
    weylSolution G ρ W i j x = W i j * edgeSin G j ρ x := by
  rw [weylSolution_apply G]; simp [hji]

/-- Spatial derivative $w'_i(\rho, \cdot)$ of the $i$-th Weyl solution on the star graph $G$. -/
def weylSolutionDeriv {M : ℕ} (G : StarGraphData M) (ρ : ℂ) (W : Matrix (Fin M) (Fin M) ℂ)
    (i : Fin M) : Fin M → ℝ → ℂ :=
  fun j x ↦ (if j = i then edgePhiDeriv G i ρ x else 0) + W i j * edgeSinDeriv G j ρ x

theorem weylSolutionDeriv_def {M : ℕ} (G : StarGraphData M) (ρ : ℂ)
    (W : Matrix (Fin M) (Fin M) ℂ) (i : Fin M) :
    weylSolutionDeriv G ρ W i =
      fun j x ↦ (if j = i then edgePhiDeriv G i ρ x else 0) + W i j * edgeSinDeriv G j ρ x := by
  have _ := G.L; rfl

@[simp] theorem weylSolutionDeriv_apply {M : ℕ} (G : StarGraphData M) (ρ : ℂ)
    (W : Matrix (Fin M) (Fin M) ℂ) (i j : Fin M) (x : ℝ) :
    weylSolutionDeriv G ρ W i j x =
      (if j = i then edgePhiDeriv G i ρ x else 0) + W i j * edgeSinDeriv G j ρ x := by rfl

theorem weylSolutionDeriv_apply_self {M : ℕ} (G : StarGraphData M) (ρ : ℂ)
    (W : Matrix (Fin M) (Fin M) ℂ) (i : Fin M) (x : ℝ) :
    weylSolutionDeriv G ρ W i i x = edgePhiDeriv G i ρ x + W i i * edgeSinDeriv G i ρ x := by
  rw [weylSolutionDeriv_apply G]; simp

theorem weylSolutionDeriv_apply_of_ne {M : ℕ} (G : StarGraphData M) (ρ : ℂ)
    (W : Matrix (Fin M) (Fin M) ℂ) {i j : Fin M} (hji : j ≠ i) (x : ℝ) :
    weylSolutionDeriv G ρ W i j x = W i j * edgeSinDeriv G j ρ x := by
  rw [weylSolutionDeriv_apply G]; simp [hji]

/-- Boundary value $w_i(\gamma_i) = 1$ at the $i$-th boundary vertex. -/
theorem weylSolution_boundary_self {M : ℕ} (G : StarGraphData M) (ρ : ℂ)
    (W : Matrix (Fin M) (Fin M) ℂ) (i : Fin M) :
    weylSolution G ρ W i i 0 = 1 := by
  rw [weylSolution_apply G]; simp

/-- Boundary value $w_i(\gamma_j) = 0$ at every boundary vertex $\gamma_j$ with $j \ne i$. -/
theorem weylSolution_boundary_other {M : ℕ} (G : StarGraphData M) (ρ : ℂ)
    (W : Matrix (Fin M) (Fin M) ℂ) {i j : Fin M} (hji : j ≠ i) :
    weylSolution G ρ W i j 0 = 0 := by
  rw [weylSolution_apply G]; simp [hji]

/-- Boundary derivative $\partial w_i(\gamma_j) = W_{ij}$ (Definition 2.1). -/
theorem weylSolutionDeriv_boundary {M : ℕ} (G : StarGraphData M) (ρ : ℂ)
    (W : Matrix (Fin M) (Fin M) ℂ) (i j : Fin M) :
    weylSolutionDeriv G ρ W i j 0 = W i j := by
  by_cases hji : j = i
  · subst hji; rw [weylSolutionDeriv_apply G]; simp
  · rw [weylSolutionDeriv_apply G]; simp [hji]

/-- When $W$ satisfies the Weyl matrix vertex system `IsWeylMatrixAt G ρ W`, each Weyl solution
pair `(weylSolution G ρ W i, weylSolutionDeriv G ρ W i)` is a Carathéodory graph solution on $G$
for $\lambda = \rho^2$. -/
theorem isGraphSolution_weylSolution {M : ℕ} {G : StarGraphData M} {ρ : ℂ}
    {W : Matrix (Fin M) (Fin M) ℂ} (hW : IsWeylMatrixAt G ρ W) (i : Fin M) :
    IsGraphSolution G (ρ ^ 2) (weylSolution G ρ W i) (weylSolutionDeriv G ρ W i) := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro j
    have hsin := (isEdgeCaratheodorySol_sinSol (G.hL j) (G.hq j) ρ).smul (W i j)
    by_cases hji : j = i
    · subst hji
      have hphi := isEdgeCaratheodorySol_phiSol (G.hL j) (G.hq j) ρ
      have hsum := hphi.add (G.hL j) (G.hq j) hsin
      have hy_eq : weylSolution G ρ W j j =
          SturmLiouville.phiSol (G.q j) ρ + W j j • SturmLiouville.sinSol (G.q j) ρ := by
        ext x; simp
      have hy'_eq : weylSolutionDeriv G ρ W j j =
          SturmLiouville.phiDeriv (G.q j) ρ + W j j • SturmLiouville.sinDeriv (G.q j) ρ := by
        ext x; simp
      rw [hy_eq, hy'_eq]
      exact hsum
    · have hy_eq : weylSolution G ρ W i j = W i j • SturmLiouville.sinSol (G.q j) ρ := by
        ext x; simp [hji]
      have hy'_eq : weylSolutionDeriv G ρ W i j =
          W i j • SturmLiouville.sinDeriv (G.q j) ρ := by
        ext x; simp [hji]
      rw [hy_eq, hy'_eq]
      exact hsin
  · intro j
    have hsin_cont : ContinuousOn (fun x ↦ W i j * edgeSin G j ρ x) (Icc 0 (G.L j)) :=
      continuousOn_const.mul (SturmLiouville.continuousOn_cauchySol (G.hL j) (G.hq j) ρ 0 1)
    by_cases hji : j = i
    · subst hji
      have hphi_cont : ContinuousOn (edgePhi G j ρ) (Icc 0 (G.L j)) :=
        SturmLiouville.continuousOn_cauchySol (G.hL j) (G.hq j) ρ 1 0
      exact (hphi_cont.add hsin_cont).congr fun x _ ↦ by simp
    · exact hsin_cont.congr fun x _ ↦ by simp [hji]
  · have hval : ∀ j : Fin M,
        weylSolution G ρ W i j (G.L j) =
          edgePhi G i ρ (G.L i) + W i i * edgeSin G i ρ (G.L i) := by
      intro j
      by_cases hji : j = i
      · subst hji; simp
      · simp only [weylSolution_apply, hji, ↓reduceIte, zero_add]
        exact (hW.1 i j hji).symm
    intro j₁ j₂
    rw [hval j₁, hval j₂]
  · rw [satisfiesKirchhoffNeumann_iff_sum_eq_zero]
    have hsum : (∑ j : Fin M, weylSolutionDeriv G ρ W i j (G.L j)) =
        edgePhiDeriv G i ρ (G.L i) + ∑ j : Fin M, W i j * edgeSinDeriv G j ρ (G.L j) := by
      simp only [weylSolutionDeriv_apply, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    rw [hsum, hW.2 i]

/-- Dirichlet-to-Neumann property of the Weyl matrix: for any boundary Dirichlet data
$f \in \mathbb{C}^M$, $u_f = \sum_{i=1}^M f_i w_i$ is a graph solution for $\lambda = \rho^2$
with boundary values $u_f(\gamma_j) = f_j$ and boundary derivatives
$\partial u_f(\gamma_j) = (\mathbf{M}(\rho^2)^T f)_j = \sum_{i=1}^M f_i W_{ij}$. -/
theorem dirichletToNeumann_weylMatrix {M : ℕ} {G : StarGraphData M} {ρ : ℂ}
    {W : Matrix (Fin M) (Fin M) ℂ} (hW : IsWeylMatrixAt G ρ W) (f : Fin M → ℂ) :
    let u := ∑ i : Fin M, f i • weylSolution G ρ W i
    let u' := ∑ i : Fin M, f i • weylSolutionDeriv G ρ W i
    IsGraphSolution G (ρ ^ 2) u u' ∧
      (∀ j : Fin M, u j 0 = f j) ∧
      (∀ j : Fin M, u' j 0 = (W.transpose.mulVec f) j) := by
  dsimp only
  refine ⟨IsGraphSolution.sum Finset.univ fun i _ ↦
    (isGraphSolution_weylSolution hW i).smul (f i), ?_, ?_⟩
  · intro j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      rw [weylSolution_boundary_other G ρ W (Ne.symm hij), mul_zero]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  · intro j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, weylSolutionDeriv_boundary,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- For $\lambda \notin \mathbb{R}$, any Carathéodory graph solution $(u, u')$ of
$-u'' + q u = \lambda u$ that vanishes at all boundary vertices has identically vanishing spatial
derivative $u'_j$ on every edge $[0, L_j]$. -/
theorem eq_zero_deriv_of_isGraphSolution_of_im_ne_zero {M : ℕ} {G : StarGraphData M} {lam : ℂ}
    (hlam : lam.im ≠ 0) {u u' : Fin M → ℝ → ℂ} (hsol : IsGraphSolution G lam u u')
    (h0 : ∀ i : Fin M, u i 0 = 0) :
    ∀ i : Fin M, ∀ x ∈ Icc 0 (G.L i), u' i x = 0 := by
  have hu_zero := eq_zero_of_isGraphSolution_of_im_ne_zero hlam hsol h0
  intro j x hx
  have hL := G.hL j
  have hlim1 := tendsto_integral_div_right hL (hsol.1 j).1
  have hlim2 : Tendsto (fun s : ℝ ↦ (∫ t in (0 : ℝ)..s, u' j t) / (s : ℂ))
      (nhdsWithin 0 (Ioo 0 (G.L j))) (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hsIcc : s ∈ Icc 0 (G.L j) := ⟨hs.1.le, hs.2.le⟩
    have huj_s := (hsol.1 j).2.1 s hsIcc
    rw [h0 j, zero_add] at huj_s
    rw [← huj_s, hu_zero j s hsIcc, zero_div]
  have := nhdsWithin_Ioo_left_neBot hL
  have hu'j0 : u' j 0 = 0 := tendsto_nhds_unique hlim1 hlim2
  rw [(hsol.1 j).2.2 x hx, hu'j0, zero_add]
  refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans intervalIntegral.integral_zero
  rw [uIcc_of_le hx.1] at ht
  rw [hu_zero j t ⟨ht.1, ht.2.trans hx.2⟩, mul_zero]

/-- Uniqueness of the non-homogeneous Dirichlet boundary value problem on $\Omega$ for
$\lambda \notin \mathbb{R}$: two Carathéodory graph solutions sharing the same boundary values at
$x = 0$ agree together with their spatial derivatives on every edge $[0, L_j]$. -/
theorem unique_dirichlet_isGraphSolution_of_im_ne_zero {M : ℕ} {G : StarGraphData M} {lam : ℂ}
    (hlam : lam.im ≠ 0) {u₁ u'₁ u₂ u'₂ : Fin M → ℝ → ℂ}
    (hsol₁ : IsGraphSolution G lam u₁ u'₁) (hsol₂ : IsGraphSolution G lam u₂ u'₂)
    (hbdry : ∀ j : Fin M, u₁ j 0 = u₂ j 0) :
    (∀ j : Fin M, ∀ x ∈ Icc 0 (G.L j), u₁ j x = u₂ j x) ∧
      (∀ j : Fin M, ∀ x ∈ Icc 0 (G.L j), u'₁ j x = u'₂ j x) := by
  have hd_sol : IsGraphSolution G lam (u₁ - u₂) (u'₁ - u'₂) := hsol₁.sub hsol₂
  have hd_bdry : ∀ j : Fin M, (u₁ - u₂) j 0 = 0 := fun j ↦ sub_eq_zero.mpr (hbdry j)
  refine ⟨fun j x hx ↦ sub_eq_zero.mp
    (eq_zero_of_isGraphSolution_of_im_ne_zero hlam hd_sol hd_bdry j x hx),
    fun j x hx ↦ sub_eq_zero.mp
    (eq_zero_deriv_of_isGraphSolution_of_im_ne_zero hlam hd_sol hd_bdry j x hx)⟩

/-- Uniqueness of the Weyl matrix for $\lambda = \rho^2 \notin \mathbb{R}$: if
$\mathrm{Im}(\rho^2) \ne 0$, then `IsWeylMatrixAt G ρ W` uniquely determines $W$. -/
theorem unique_isWeylMatrixAt {M : ℕ} {G : StarGraphData M} {ρ : ℂ}
    (hρ : (ρ ^ 2).im ≠ 0) {W₁ W₂ : Matrix (Fin M) (Fin M) ℂ}
    (hW₁ : IsWeylMatrixAt G ρ W₁) (hW₂ : IsWeylMatrixAt G ρ W₂) :
    W₁ = W₂ := by
  ext i j
  have huniq := unique_dirichlet_isGraphSolution_of_im_ne_zero hρ
    (isGraphSolution_weylSolution hW₁ i) (isGraphSolution_weylSolution hW₂ i)
    fun k ↦ by by_cases hki : k = i <;> simp [hki]
  simpa only [weylSolutionDeriv_boundary] using huniq.2 j 0 ⟨le_rfl, (G.hL j).le⟩

/-- Symmetry of the Weyl matrix: every matrix $W$ satisfying the vertex system
`IsWeylMatrixAt G ρ W` is symmetric ($W^T = W$, i.e., $W_{i k} = W_{k i}$). -/
theorem isSymm_of_isWeylMatrixAt {M : ℕ} {G : StarGraphData M} {ρ : ℂ}
    {W : Matrix (Fin M) (Fin M) ℂ} (hW : IsWeylMatrixAt G ρ W) :
    W.IsSymm := by
  refine Matrix.IsSymm.ext fun i k ↦ ?_
  let u := weylSolution G ρ W i; let u' := weylSolutionDeriv G ρ W i
  let v := weylSolution G ρ W k; let v' := weylSolutionDeriv G ρ W k
  have hu : IsGraphSolution G (ρ ^ 2) u u' := isGraphSolution_weylSolution hW i
  have hv : IsGraphSolution G (ρ ^ 2) v v' := isGraphSolution_weylSolution hW k
  have hsum_eq : (∑ j : Fin M, (u j (G.L j) * v' j (G.L j) - u' j (G.L j) * v j (G.L j))) =
      ∑ j : Fin M, (u j 0 * v' j 0 - u' j 0 * v j 0) :=
    Finset.sum_congr rfl fun j _ ↦ SturmLiouville.wronskian_isCaratheodorySol_const
      (G.hL j) (G.hq j) ρ (hu.1 j).1 (hu.1 j).2.1 (hu.1 j).2.2
      (hv.1 j).1 (hv.1 j).2.1 (hv.1 j).2.2 ⟨(G.hL j).le, le_rfl⟩
  have hlhs : (∑ j : Fin M, (u j (G.L j) * v' j (G.L j) - u' j (G.L j) * v j (G.L j))) = 0 := by
    rw [Finset.sum_sub_distrib]
    have h1 : ∑ j : Fin M, u j (G.L j) * v' j (G.L j) = 0 := by
      have hc : (∑ j : Fin M, u j (G.L j) * v' j (G.L j)) = u i (G.L i) * ∑ j, v' j (G.L j) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hu.2.1.2 j i]
      rw [hc, (satisfiesKirchhoffNeumann_iff_sum_eq_zero G v').mp hv.2.2, mul_zero]
    have h2 : ∑ j : Fin M, u' j (G.L j) * v j (G.L j) = 0 := by
      have hc : (∑ j : Fin M, u' j (G.L j) * v j (G.L j)) = (∑ j, u' j (G.L j)) * v i (G.L i) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hv.2.1.2 j i]
      rw [hc, (satisfiesKirchhoffNeumann_iff_sum_eq_zero G u').mp hu.2.2, zero_mul]
    rw [h1, h2, sub_self]
  have hrhs : (∑ j : Fin M, (u j 0 * v' j 0 - u' j 0 * v j 0)) = W k i - W i k := by
    rw [Finset.sum_sub_distrib]
    have h1 : ∑ j : Fin M, u j 0 * v' j 0 = W k i :=
      Finset.sum_eq_single i (fun j _ hji ↦ by simp [u, hji])
        (fun hi ↦ False.elim (hi (Finset.mem_univ i))) |>.trans (by simp [u, v'])
    have h2 : ∑ j : Fin M, u' j 0 * v j 0 = W i k :=
      Finset.sum_eq_single k (fun j _ hjk ↦ by simp [v, hjk])
        (fun hk ↦ False.elim (hk (Finset.mem_univ k))) |>.trans (by simp [u', v])
    rw [h1, h2]
  rw [hlhs, hrhs] at hsum_eq
  exact sub_eq_zero.mp hsum_eq.symm

/-- Symmetric Dirichlet-to-Neumann representation of the Weyl matrix: for any boundary Dirichlet
data $f \in \mathbb{C}^M$, $u_f = \sum_{i=1}^M f_i w_i$ is a graph solution for $\lambda = \rho^2$
with boundary values $u_f(\gamma_j) = f_j$ and boundary derivatives
$\partial u_f(\gamma_j) = (\mathbf{M}(\rho^2) f)_j$. -/
theorem dirichletToNeumann_weylMatrix_mulVec {M : ℕ} {G : StarGraphData M} {ρ : ℂ}
    {W : Matrix (Fin M) (Fin M) ℂ} (hW : IsWeylMatrixAt G ρ W) (f : Fin M → ℂ) :
    let u := ∑ i : Fin M, f i • weylSolution G ρ W i
    let u' := ∑ i : Fin M, f i • weylSolutionDeriv G ρ W i
    IsGraphSolution G (ρ ^ 2) u u' ∧
      (∀ j : Fin M, u j 0 = f j) ∧
      (∀ j : Fin M, u' j 0 = (W.mulVec f) j) := by
  have h := dirichletToNeumann_weylMatrix hW f
  have hsymm : W.transpose = W := isSymm_of_isWeylMatrixAt hW
  simpa only [hsymm] using h

/-- Dirichlet-to-Neumann map for arbitrary Carathéodory graph solutions at non-real spectral
parameter $\lambda = \rho^2 \notin \mathbb{R}$: if $W$ satisfies `IsWeylMatrixAt G ρ W` and
$(u, u')$ is any graph solution with boundary Dirichlet data $u_j(0) = f_j$, then
$u'_j(0) = (W f)_j$ at every boundary vertex $\gamma_j$. -/
theorem dirichletToNeumann_of_isGraphSolution {M : ℕ} {G : StarGraphData M} {ρ : ℂ}
    (hρ : (ρ ^ 2).im ≠ 0) {W : Matrix (Fin M) (Fin M) ℂ} (hW : IsWeylMatrixAt G ρ W)
    {u u' : Fin M → ℝ → ℂ} (hsol : IsGraphSolution G (ρ ^ 2) u u')
    {f : Fin M → ℂ} (hf : ∀ j : Fin M, u j 0 = f j) :
    ∀ j : Fin M, u' j 0 = (W.mulVec f) j := by
  obtain ⟨hw_sol, hw_bdry, hw_deriv⟩ := dirichletToNeumann_weylMatrix_mulVec hW f
  have huniq := unique_dirichlet_isGraphSolution_of_im_ne_zero hρ hsol hw_sol
    fun j ↦ (hf j).trans (hw_bdry j).symm
  intro j
  exact (huniq.2 j 0 ⟨le_rfl, (G.hL j).le⟩).trans (hw_deriv j)

end Papers.arxiv_2210_15536
