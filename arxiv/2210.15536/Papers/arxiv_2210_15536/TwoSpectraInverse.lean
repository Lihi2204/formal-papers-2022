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

public import PaperLib.Analysis.SturmLiouville.Spectra
public import Papers.arxiv_2210_15536.EdgeNSBF

import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Two-Spectra Inverse Problem on Quantum Star Graph Edges

Formalization of Subsection 6.3 (*Solution of two-spectra inverse problem*, Steps (3)–(6)) of
Avdonin, Khmelnytskaya, and Kravchenko, *Recovery of a potential on a quantum star graph from
Weyl's matrix* (`arXiv:2210.15536v1`), under standard Lean axioms: right-endpoint solution
$T_i(\rho, x)$ (Eqs. (6.1), (6.7)), DD linear system for $\{t_{i,n}(0)\}_{n=0}^N$
(Step (3)), ND multipliers $\beta_{i,k}$ (Eqs. (6.8)–(6.9), Step (4)), interior
$K_N \times 2(N_c+1)$ system (`card_interiorSystemUnknowns`, Step (5)), and recovery of $q_i(x)$
via Eq. (4.7) (Step (6)). Source: `Weyl3.tex`.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_15536

open Complex Filter MeasureTheory Set
open scoped Real Topology Matrix

/-! ### Private measure, supremum, and hyperbolic helpers -/

private lemma end_mem_Icc {M : ℕ} (G : StarGraphData M) (i : Fin M) : G.L i ∈ Icc 0 (G.L i) :=
  ⟨(G.hL i).le, le_rfl⟩

private lemma zero_mem_Icc {M : ℕ} (G : StarGraphData M) (i : Fin M) : (0 : ℝ) ∈ Icc 0 (G.L i) :=
  ⟨le_rfl, (G.hL i).le⟩

private lemma abs_im_le_sup {K : ℕ} (z : Fin K → ℂ) (k : Fin K) :
    |(z k).im| ≤ ↑(Finset.univ.sup fun j : Fin K ↦ ‖(z j).im‖₊) := by
  have hs := Finset.le_sup (f := fun j : Fin K ↦ ‖(z j).im‖₊) (Finset.mem_univ k)
  simpa [Real.norm_eq_abs] using (show (‖(z k).im‖ : ℝ) ≤ _ from by exact_mod_cast hs)

private lemma norm_le_sup {K : ℕ} (z : Fin K → ℂ) (k : Fin K) :
    ‖z k‖ ≤ ↑(Finset.univ.sup fun j : Fin K ↦ ‖z j‖₊) := by
  exact_mod_cast Finset.le_sup (f := fun j : Fin K ↦ ‖z j‖₊) (Finset.mem_univ k)

private lemma memLp_reflect_potential {q : ℝ → ℝ} {L : ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) :
    MemLp (fun u : ℝ ↦ q (L - u)) 2 (volume.restrict (Ioo 0 L)) := by
  have hpre : (fun u : ℝ ↦ L - u) ⁻¹' Ioo 0 L = Ioo 0 L := by ext u; simp [mem_Ioo]
  refine hq.comp_measurePreserving ⟨measurable_const.sub measurable_id, ?_⟩
  nth_rw 1 [← hpre]
  rw [← Measure.restrict_map (by fun_prop : Measurable fun u ↦ L - u) measurableSet_Ioo,
    (Measure.measurePreserving_sub_left volume L).map_eq]

private lemma memLp_kernel_unit {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {x : ℝ} (hx : x ∈ Icc 0 L) :
    MemLp (fun u ↦ SturmLiouville.povznerLevitanKernel q x (x * u)) 2
      (volume.restrict (Ioo (-1 : ℝ) 1)) := by
  have hcont : ContinuousOn (fun u ↦ SturmLiouville.povznerLevitanKernel q x (x * u))
      (Icc (-1 : ℝ) 1) := by
    refine (SturmLiouville.continuousOn_povznerLevitanKernel hL hq).comp
      (continuousOn_const.prodMk (continuousOn_const.mul continuousOn_id)) fun u hu ↦ ?_
    have hu0 : x * u ∈ Icc (-x) x := ⟨by nlinarith [hx.1, hu.1], by nlinarith [hx.1, hu.2]⟩
    exact ⟨hx, hu0⟩
  have hfin : IsFiniteMeasure (volume.restrict (Ioo (-1 : ℝ) 1)) := ⟨by simp [Real.volume_Ioo]⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine MemLp.of_bound ((hcont.mono Ioo_subset_Icc_self).aestronglyMeasurable
    measurableSet_Ioo) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact hC u (Ioo_subset_Icc_self hu)

private lemma tendsto_odd_tail_bound {M : ℕ} (G : StarGraphData M) (i : Fin M) {y : ℝ}
    (hy : y ∈ Icc 0 (G.L i)) (B : ℝ) :
    Tendsto (fun N : ℕ ↦ y * legendreOddTail N (fun u ↦ SturmLiouville.povznerLevitanKernel
        (fun v ↦ G.q i (G.L i - v)) y (y * u)) * Real.sqrt 2 * Real.cosh (B * y))
      atTop (nhds 0) := by
  have hmem := memLp_kernel_unit (G.hL i) (memLp_reflect_potential (G.hq i)) hy
  simpa [mul_assoc] using ((tendsto_legendreOddTail hmem).const_mul y).mul_const
    (Real.sqrt 2 * Real.cosh (B * y))

private lemma cosh_im_mul_le_cosh_of_abs_le {ρ : ℂ} {x B : ℝ} (hx : 0 ≤ x) (hB : |ρ.im| ≤ B) :
    Real.cosh (ρ * x).im ≤ Real.cosh (B * x) := by
  rw [show (ρ * (x : ℂ)).im = ρ.im * x by simp, ← Real.cosh_abs (ρ.im * x),
    ← Real.cosh_abs (B * x), abs_mul, abs_of_nonneg hx, abs_mul, abs_of_nonneg hx]
  have h0 : 0 ≤ (Real.exp (|B| * x) - Real.exp (|ρ.im| * x)) *
      (1 - Real.exp (-(|ρ.im| * x + |B| * x))) := mul_nonneg (sub_nonneg.mpr
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hB.trans (le_abs_self B)) hx)))
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
  have hexp (y : ℝ) : Real.exp y * Real.exp (-y) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : (Real.exp (|B| * x) - Real.exp (|ρ.im| * x)) *
      (1 - Real.exp (-(|ρ.im| * x + |B| * x))) = Real.exp (|B| * x) + Real.exp (-(|B| * x)) -
        (Real.exp (|ρ.im| * x) + Real.exp (-(|ρ.im| * x))) := by
    rw [neg_add, Real.exp_add]; linear_combination
      -Real.exp (-(|ρ.im| * x)) * hexp (|B| * x) + Real.exp (-(|B| * x)) * hexp (|ρ.im| * x)
  rw [Real.cosh_eq, Real.cosh_eq]; linarith

/-! ### Part 1: Right-endpoint solution $T_i(\rho, x)$, coefficients $t_{i,n}(x)$, and $T_{i,N}$ -/

/-- Right-endpoint Dirichlet fundamental solution $T_i(\rho, x)$ satisfying Eq. (6.1). -/
def edgeTerm {M : ℕ} (G : StarGraphData M) (i : Fin M) (ρ : ℂ) (x : ℝ) : ℂ :=
  SturmLiouville.termSol (G.q i) (G.L i) ρ x
theorem edgeTerm_def {M : ℕ} (G : StarGraphData M) (i : Fin M) :
    edgeTerm G i = SturmLiouville.termSol (G.q i) (G.L i) := by rfl
@[simp] theorem edgeTerm_apply {M : ℕ} (G : StarGraphData M) (i : Fin M) (ρ : ℂ) (x : ℝ) :
    edgeTerm G i ρ x = SturmLiouville.termSol (G.q i) (G.L i) ρ x := by rfl

/-- Spatial derivative $T'_i(\rho, x)$ of the right-endpoint fundamental solution on $e_i$. -/
def edgeTermDeriv {M : ℕ} (G : StarGraphData M) (i : Fin M) (ρ : ℂ) (x : ℝ) : ℂ :=
  SturmLiouville.termDeriv (G.q i) (G.L i) ρ x
theorem edgeTermDeriv_def {M : ℕ} (G : StarGraphData M) (i : Fin M) :
    edgeTermDeriv G i = SturmLiouville.termDeriv (G.q i) (G.L i) := by rfl
@[simp] theorem edgeTermDeriv_apply {M : ℕ} (G : StarGraphData M) (i : Fin M) (ρ : ℂ) (x : ℝ) :
    edgeTermDeriv G i ρ x = SturmLiouville.termDeriv (G.q i) (G.L i) ρ x := by rfl

/-- Right-endpoint NSBF coefficient $t_{i,n}(x)$ in Eq. (6.7) on edge $e_i$. -/
def edgeTermCoeff {M : ℕ} (G : StarGraphData M) (i : Fin M) (n : ℕ) (x : ℝ) : ℝ :=
  SturmLiouville.nsbfTermCoeff (G.q i) (G.L i) n x
theorem edgeTermCoeff_def {M : ℕ} (G : StarGraphData M) (i : Fin M) (n : ℕ) :
    edgeTermCoeff G i n = SturmLiouville.nsbfTermCoeff (G.q i) (G.L i) n := by rfl
@[simp] theorem edgeTermCoeff_apply {M : ℕ} (G : StarGraphData M) (i : Fin M) (n : ℕ) (x : ℝ) :
    edgeTermCoeff G i n x = SturmLiouville.nsbfTermCoeff (G.q i) (G.L i) n x := by rfl
theorem edgeTermCoeff_end {M : ℕ} (G : StarGraphData M) (i : Fin M) (n : ℕ) :
    edgeTermCoeff G i n (G.L i) = 0 := by rw [edgeTermCoeff_apply G]; simp

/-- Entire right-endpoint NSBF partial sum $T_{i,N}(\rho, x)$ on edge $e_i$. -/
def edgeTermPartial {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ) (ρ : ℂ) (x : ℝ) : ℂ :=
  SturmLiouville.nsbfTermPartial (G.q i) (G.L i) N ρ x
theorem edgeTermPartial_def {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ) :
    edgeTermPartial G i N = SturmLiouville.nsbfTermPartial (G.q i) (G.L i) N := by rfl
@[simp] theorem edgeTermPartial_apply {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ) (ρ : ℂ)
    (x : ℝ) : edgeTermPartial G i N ρ x = SturmLiouville.nsbfTermPartial (G.q i) (G.L i) N ρ x := by
  have _ := G.L; rfl

theorem edgeTermPartial_eq {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ) (ρ : ℂ) (x : ℝ) :
    edgeTermPartial G i N ρ x =
      ((x - G.L i : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * ((x - G.L i : ℝ) : ℂ)) +
        ((x - G.L i : ℝ) : ℂ) * ∑ n ∈ Finset.range (N + 1),
          (-1 : ℂ) ^ n * (edgeTermCoeff G i n x : ℂ) *
            dividedSphericalBesselJ (2 * n) (ρ * ((x - G.L i : ℝ) : ℂ)) := by
  rw [edgeTermPartial_apply, SturmLiouville.nsbfTermPartial_def]; simp only [edgeTermCoeff_apply]

theorem edgeTermPartial_end {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ) (ρ : ℂ) :
    edgeTermPartial G i N ρ (G.L i) = 0 := by rw [edgeTermPartial_apply G]; simp

/-- Right-endpoint initial conditions (Eq. (6.1)): $T_i(\rho, L_i) = 0$. -/
theorem edgeTerm_end {M : ℕ} (G : StarGraphData M) (i : Fin M) (ρ : ℂ) :
    edgeTerm G i ρ (G.L i) = 0 := by simp [SturmLiouville.termSol_right]

/-- Right-endpoint initial derivative (Eq. (6.1)): $T'_i(\rho, L_i) = 1$. -/
theorem edgeTermDeriv_end {M : ℕ} (G : StarGraphData M) (i : Fin M) (ρ : ℂ) :
    edgeTermDeriv G i ρ (G.L i) = 1 := by simp [SturmLiouville.termDeriv_right]

/-- Endpoint reflection identity $T_i(\rho, 0) = -S_i(\rho, L_i)$. -/
theorem edgeTerm_zero_eq_neg_edgeSin_end {M : ℕ} (G : StarGraphData M) (i : Fin M) (ρ : ℂ) :
    edgeTerm G i ρ 0 = -edgeSin G i ρ (G.L i) := by simpa only [edgeTerm_apply, edgeSin_apply]
  using SturmLiouville.termSol_zero_eq_neg_sinSol_right (G.hL i) (G.hq i) ρ

theorem mul_edgeTermPartial_eq {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ) (ρ : ℂ)
    (x : ℝ) :
    ρ * edgeTermPartial G i N ρ x = sin (ρ * ((x - G.L i : ℝ) : ℂ)) +
      ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * (edgeTermCoeff G i n x : ℂ) *
        sphericalBesselJ (2 * n + 1) (ρ * ((x - G.L i : ℝ) : ℂ)) := by
  rw [edgeTermPartial_eq, mul_add, ← mul_assoc ρ ((x - G.L i : ℝ) : ℂ),
    mul_sphericalBesselJ_zero_eq_sin, ← mul_assoc ρ ((x - G.L i : ℝ) : ℂ), Finset.mul_sum]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun n _ ↦ ?_)
  rw [show (ρ * ((x - G.L i : ℝ) : ℂ)) * ((-1 : ℂ) ^ n * (edgeTermCoeff G i n x : ℂ) *
      dividedSphericalBesselJ (2 * n) (ρ * ((x - G.L i : ℝ) : ℂ))) =
      (-1 : ℂ) ^ n * (edgeTermCoeff G i n x : ℂ) * ((ρ * ((x - G.L i : ℝ) : ℂ)) *
        dividedSphericalBesselJ (2 * n) (ρ * ((x - G.L i : ℝ) : ℂ))) by ring,
    mul_dividedSphericalBesselJ]

theorem mul_edgeTermPartial_zero_eq {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ) (ρ : ℂ) :
    ρ * edgeTermPartial G i N ρ 0 = -sin (ρ * G.L i) -
      ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * (edgeTermCoeff G i n 0 : ℂ) *
        sphericalBesselJ (2 * n + 1) (ρ * G.L i) := by
  rw [mul_edgeTermPartial_eq, show ρ * ((0 - G.L i : ℝ) : ℂ) = -(ρ * (G.L i : ℂ)) by
    push_cast; ring, Complex.sin_neg]
  simp_rw [sphericalBesselJ_two_mul_add_one_neg, mul_neg, Finset.sum_neg_distrib]; ring

/-- Odd-order sign identity (Eq. (6.9)) at $x = 0$ away from $\nu = 0$. -/
theorem edgeTermPartial_zero_eq_of_ne_zero {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ)
    {ν : ℂ} (hν : ν ≠ 0) :
    edgeTermPartial G i N ν 0 = -sin (ν * G.L i) / ν -
      (1 / ν) * ∑ n ∈ Finset.range (N + 1),
        (-1 : ℂ) ^ n * (edgeTermCoeff G i n 0 : ℂ) * sphericalBesselJ (2 * n + 1) (ν * G.L i) := by
  have h := congrArg (fun z : ℂ ↦ ν⁻¹ * z) (mul_edgeTermPartial_zero_eq G i N ν)
  rw [← mul_assoc, inv_mul_cancel₀ hν, one_mul] at h; rw [h]; ring

theorem differentiable_edgeTermPartial {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ) (x : ℝ) :
    Differentiable ℂ (fun ρ : ℂ ↦ edgeTermPartial G i N ρ x) := by
  simpa only [edgeTermPartial_apply] using
    SturmLiouville.differentiable_nsbfTermPartial (G.q i) (G.L i) N x

theorem hasSum_edgeTerm_nsbf_centered {M : ℕ} (G : StarGraphData M) (i : Fin M) (ρ : ℂ)
    {x : ℝ} (hx : x ∈ Icc 0 (G.L i)) :
    HasSum (fun n : ℕ ↦ ((x - G.L i : ℝ) : ℂ) * ((-1 : ℂ) ^ n * (edgeTermCoeff G i n x : ℂ) *
        dividedSphericalBesselJ (2 * n) (ρ * ((x - G.L i : ℝ) : ℂ))))
      (edgeTerm G i ρ x - ((x - G.L i : ℝ) : ℂ) *
        sphericalBesselJ 0 (ρ * ((x - G.L i : ℝ) : ℂ))) := by
  refine (eq_or_lt_of_le hx.2).elim (fun h ↦ by subst h; simp) fun hxL ↦ ?_
  simpa only [edgeTerm_apply, edgeTermCoeff_apply] using
    SturmLiouville.hasSum_termSol_nsbf_centered (G.hL i) (G.hq i) ρ ⟨hx.1, hxL⟩

/-- Centered divided NSBF representation (Eq. (6.7)) of $T_i(\rho, x)$ for $\rho \ne 0$. -/
theorem hasSum_edgeTerm_nsbf_centered_of_ne_zero {M : ℕ} (G : StarGraphData M) (i : Fin M)
    {ρ : ℂ} (hρ : ρ ≠ 0) {x : ℝ} (hx : x ∈ Icc 0 (G.L i)) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * (edgeTermCoeff G i n x : ℂ) *
        sphericalBesselJ (2 * n + 1) (ρ * ((x - G.L i : ℝ) : ℂ)) / ρ)
      (edgeTerm G i ρ x - sin (ρ * ((x - G.L i : ℝ) : ℂ)) / ρ) := by
  refine (eq_or_lt_of_le hx.2).elim (fun h ↦ by subst h; simp) fun hxL ↦ ?_
  simpa only [edgeTerm_apply, edgeTermCoeff_apply] using
    SturmLiouville.hasSum_termSol_nsbf_centered_of_ne_zero (G.hL i) (G.hq i) hρ ⟨hx.1, hxL⟩

theorem tsum_edgeTerm_nsbf_centered_of_ne_zero {M : ℕ} (G : StarGraphData M) (i : Fin M)
    {ρ : ℂ} (hρ : ρ ≠ 0) {x : ℝ} (hx : x ∈ Icc 0 (G.L i)) :
    edgeTerm G i ρ x = sin (ρ * ((x - G.L i : ℝ) : ℂ)) / ρ +
      (1 / ρ) * ∑' n : ℕ, (-1 : ℂ) ^ n * (edgeTermCoeff G i n x : ℂ) *
        sphericalBesselJ (2 * n + 1) (ρ * ((x - G.L i : ℝ) : ℂ)) := by
  refine (eq_or_lt_of_le hx.2).elim (fun h ↦ by subst h; simp) fun hxL ↦ ?_
  simpa only [edgeTerm_apply, edgeTermCoeff_apply] using
    SturmLiouville.tsum_termSol_nsbf_centered_of_ne_zero (G.hL i) (G.hq i) hρ ⟨hx.1, hxL⟩

theorem hasSum_mul_edgeTerm_nsbf_centered {M : ℕ} (G : StarGraphData M) (i : Fin M) (ρ : ℂ)
    {x : ℝ} (hx : x ∈ Icc 0 (G.L i)) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * (edgeTermCoeff G i n x : ℂ) *
        sphericalBesselJ (2 * n + 1) (ρ * ((x - G.L i : ℝ) : ℂ)))
      (ρ * edgeTerm G i ρ x - sin (ρ * ((x - G.L i : ℝ) : ℂ))) := by
  by_cases hρ : ρ = 0
  · subst hρ; simp only [zero_mul, Complex.sin_zero, sub_zero,
      Complex.sphericalBesselJ_succ_zero_arg, mul_zero]
    exact (hasSum_zero : HasSum (fun _ : ℕ ↦ (0 : ℂ)) 0)
  · have hs := (hasSum_edgeTerm_nsbf_centered_of_ne_zero G i hρ hx).mul_left ρ
    rw [show ρ * (edgeTerm G i ρ x - sin (ρ * ((x - G.L i : ℝ) : ℂ)) / ρ) =
        ρ * edgeTerm G i ρ x - sin (ρ * ((x - G.L i : ℝ) : ℂ)) by field_simp [hρ]] at hs
    exact hs.congr_fun fun n ↦ by field_simp [hρ]

/-- Horizontal-strip remainder bound for $T_{i,N}(\rho, x)$ on $x \in [0, L_i]$. -/
theorem norm_edgeTerm_sub_edgeTermPartial_le {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ)
    (ρ : ℂ) {x : ℝ} (hx : x ∈ Icc 0 (G.L i)) :
    ‖edgeTerm G i ρ x - edgeTermPartial G i N ρ x‖ ≤
      (G.L i - x) ^ 2 * legendreOddTail N (fun u ↦ SturmLiouville.povznerLevitanKernel
          (fun v ↦ G.q i (G.L i - v)) (G.L i - x) ((G.L i - x) * u)) *
        Real.sqrt 2 * Real.cosh (ρ * (G.L i - x)).im := by
  refine (eq_or_lt_of_le hx.2).elim (fun h ↦ by subst h; simp) fun hxL ↦ ?_
  simpa only [edgeTerm_apply, edgeTermPartial_apply] using
    SturmLiouville.norm_termSol_sub_nsbfTermPartial_le (G.hL i) (G.hq i) N ρ ⟨hx.1, hxL⟩

theorem norm_mul_edgeTerm_sub_edgeTermPartial_le {M : ℕ} (G : StarGraphData M) (i : Fin M)
    (N : ℕ) (ρ : ℂ) {x : ℝ} (hx : x ∈ Icc 0 (G.L i)) :
    ‖ρ * (edgeTerm G i ρ x - edgeTermPartial G i N ρ x)‖ ≤
      (G.L i - x) * legendreOddTail N (fun u ↦ SturmLiouville.povznerLevitanKernel
          (fun v ↦ G.q i (G.L i - v)) (G.L i - x) ((G.L i - x) * u)) *
        Real.sqrt 2 * Real.cosh (ρ * (G.L i - x)).im := by
  refine (eq_or_lt_of_le hx.2).elim (fun h ↦ by subst h; simp) fun hxL ↦ ?_
  simpa only [edgeTerm_apply, edgeTermPartial_apply] using
    SturmLiouville.norm_mul_termSol_sub_nsbfTermPartial_le (G.hL i) (G.hq i) N ρ ⟨hx.1, hxL⟩

theorem tendstoUniformlyOn_strip_edgeTermPartial {M : ℕ} (G : StarGraphData M) (i : Fin M)
    {x : ℝ} (hx : x ∈ Ico 0 (G.L i)) (B : ℝ) :
    TendstoUniformlyOn (fun N ρ ↦ edgeTermPartial G i N ρ x) (fun ρ ↦ edgeTerm G i ρ x)
      atTop {ρ : ℂ | |ρ.im| ≤ B} := by simpa only [edgeTermPartial_apply, edgeTerm_apply]
  using SturmLiouville.tendstoUniformlyOn_strip_nsbfTermPartial (G.hL i) (G.hq i) hx B

theorem tendstoUniformlyOn_isCompact_edgeTermPartial {M : ℕ} (G : StarGraphData M) (i : Fin M)
    {x : ℝ} (hx : x ∈ Ico 0 (G.L i)) {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun N ρ ↦ edgeTermPartial G i N ρ x) (fun ρ ↦ edgeTerm G i ρ x)
      atTop K := by simpa only [edgeTermPartial_apply, edgeTerm_apply] using
  SturmLiouville.tendstoUniformlyOn_isCompact_nsbfTermPartial (G.hL i) (G.hq i) hx hK

theorem exists_edgeTerm_real_remainder_bound {M : ℕ} (G : StarGraphData M) (i : Fin M)
    {x : ℝ} (hx : x ∈ Ico 0 (G.L i)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ ∀ (N : ℕ) (ρ : ℝ),
      ‖edgeTerm G i (ρ : ℂ) x - edgeTermPartial G i N (ρ : ℂ) x‖ ≤ ε N := by
  simpa only [edgeTerm_apply, edgeTermPartial_apply] using
    SturmLiouville.exists_nsbfTerm_real_remainder_bound (G.hL i) (G.hq i) hx

/-! ### Part 2: Step (3) linear system for $\{t_{i,n}(0)\}_{n=0}^N$ from DD singular numbers -/

theorem isDirichletDirichletEigenvalue_iff_edgeSin_end_eq_zero {M : ℕ} (G : StarGraphData M)
    (i : Fin M) (μ : ℂ) :
    SturmLiouville.IsDirichletDirichletEigenvalue (G.q i) (G.L i) (μ ^ 2) ↔
      edgeSin G i μ (G.L i) = 0 := by simpa only [edgeSin_apply] using
  SturmLiouville.isDirichletDirichletEigenvalue_iff_sinSol_eq_zero (G.hL i) (G.hq i) μ

theorem isDirichletDirichletEigenvalue_iff_edgeTerm_zero_eq_zero {M : ℕ} (G : StarGraphData M)
    (i : Fin M) (μ : ℂ) :
    SturmLiouville.IsDirichletDirichletEigenvalue (G.q i) (G.L i) (μ ^ 2) ↔
      edgeTerm G i μ 0 = 0 := by simpa only [edgeTerm_apply] using
  SturmLiouville.isDirichletDirichletEigenvalue_iff_termSol_zero_eq_zero (G.hL i) (G.hq i) μ

theorem edgeTerm_zero_eq_zero_of_edgeSin_end_eq_zero {M : ℕ} {G : StarGraphData M} {i : Fin M}
    {μ : ℂ} (hμ : edgeSin G i μ (G.L i) = 0) : edgeTerm G i μ 0 = 0 := by
  rw [edgeTerm_zero_eq_neg_edgeSin_end, hμ, neg_zero]

/-- Exact Step (3) infinite-series identity at a DD singular number $\mu$ (including $\mu = 0$). -/
theorem hasSum_ddTermCoeff {M : ℕ} (G : StarGraphData M) (i : Fin M) {μ : ℂ}
    (hμ : edgeSin G i μ (G.L i) = 0) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * (edgeTermCoeff G i n 0 : ℂ) *
        sphericalBesselJ (2 * n + 1) (μ * G.L i)) (-sin (μ * G.L i)) := by
  have hs := (hasSum_mul_edgeTerm_nsbf_centered G i μ (zero_mem_Icc G i)).neg
  rw [show μ * ((0 - G.L i : ℝ) : ℂ) = -(μ * (G.L i : ℂ)) by push_cast; ring,
    Complex.sin_neg, edgeTerm_zero_eq_zero_of_edgeSin_end_eq_zero hμ, mul_zero, zero_sub,
    neg_neg] at hs
  simp_rw [sphericalBesselJ_two_mul_add_one_neg, mul_neg, neg_neg] at hs; exact hs

theorem tsum_ddTermCoeff {M : ℕ} (G : StarGraphData M) (i : Fin M) {μ : ℂ}
    (hμ : edgeSin G i μ (G.L i) = 0) :
    ∑' n : ℕ, (-1 : ℂ) ^ n * (edgeTermCoeff G i n 0 : ℂ) *
        sphericalBesselJ (2 * n + 1) (μ * G.L i) = -sin (μ * G.L i) :=
  (hasSum_ddTermCoeff G i hμ).tsum_eq

/-- Truncated $K_D \times (N + 1)$ coefficient matrix for the Step (3) recovery system. -/
def ddTermCoeffMatrix {M K_D : ℕ} (G : StarGraphData M) (i : Fin M) (μs : Fin K_D → ℂ)
    (N : ℕ) : Matrix (Fin K_D) (Fin (N + 1)) ℂ :=
  Matrix.of fun k n ↦ (-1 : ℂ) ^ (n : ℕ) * sphericalBesselJ (2 * (n : ℕ) + 1) (μs k * G.L i)
theorem ddTermCoeffMatrix_def {M K_D : ℕ} (G : StarGraphData M) (i : Fin M) (μs : Fin K_D → ℂ)
    (N : ℕ) :
    ddTermCoeffMatrix G i μs N = Matrix.of fun (k : Fin K_D) (n : Fin (N + 1)) ↦
      (-1 : ℂ) ^ (n : ℕ) * sphericalBesselJ (2 * (n : ℕ) + 1) (μs k * G.L i) := by rfl
@[simp] theorem ddTermCoeffMatrix_apply {M K_D : ℕ} (G : StarGraphData M) (i : Fin M)
    (μs : Fin K_D → ℂ) (N : ℕ) (k : Fin K_D) (n : Fin (N + 1)) :
    ddTermCoeffMatrix G i μs N k n =
      (-1 : ℂ) ^ (n : ℕ) * sphericalBesselJ (2 * (n : ℕ) + 1) (μs k * G.L i) := by rfl

/-- Right-hand side vector $(-\sin(\mu_k L_i))_{k=1}^{K_D}$ of the Step (3) system. -/
def ddTermCoeffRhs {M K_D : ℕ} (G : StarGraphData M) (i : Fin M) (μs : Fin K_D → ℂ) :
    Fin K_D → ℂ := fun k ↦ -sin (μs k * G.L i)
theorem ddTermCoeffRhs_def {M K_D : ℕ} (G : StarGraphData M) (i : Fin M) (μs : Fin K_D → ℂ) :
    ddTermCoeffRhs G i μs = fun k ↦ -sin (μs k * G.L i) := by rfl
@[simp] theorem ddTermCoeffRhs_apply {M K_D : ℕ} (G : StarGraphData M) (i : Fin M)
    (μs : Fin K_D → ℂ) (k : Fin K_D) : ddTermCoeffRhs G i μs k = -sin (μs k * G.L i) := by rfl

/-- True coefficient vector $(t_{i,n}(0))_{n=0}^N$ for the Step (3) linear system. -/
def ddTermCoeffTrueVec {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ) : Fin (N + 1) → ℂ :=
  fun n ↦ (edgeTermCoeff G i n 0 : ℂ)
theorem ddTermCoeffTrueVec_def {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ) :
    ddTermCoeffTrueVec G i N = fun (n : Fin (N + 1)) ↦ (edgeTermCoeff G i n 0 : ℂ) := by rfl
@[simp] theorem ddTermCoeffTrueVec_apply {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ)
    (n : Fin (N + 1)) : ddTermCoeffTrueVec G i N n = (edgeTermCoeff G i n 0 : ℂ) := by rfl

theorem ddTermCoeffMatrix_mulVec_apply {M K_D : ℕ} (G : StarGraphData M) (i : Fin M)
    (μs : Fin K_D → ℂ) (N : ℕ) (v : Fin (N + 1) → ℂ) (k : Fin K_D) :
    ((ddTermCoeffMatrix G i μs N).mulVec v) k = ∑ n : Fin (N + 1),
      (-1 : ℂ) ^ (n : ℕ) * v n * sphericalBesselJ (2 * (n : ℕ) + 1) (μs k * G.L i) := by
  simp only [Matrix.mulVec, dotProduct, ddTermCoeffMatrix_apply G i]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem ddTermCoeff_mulVec_trueVec_sub_rhs_apply {M K_D : ℕ} (G : StarGraphData M) (i : Fin M)
    (μs : Fin K_D → ℂ) (N : ℕ) (k : Fin K_D) :
    ((ddTermCoeffMatrix G i μs N).mulVec (ddTermCoeffTrueVec G i N) -
        ddTermCoeffRhs G i μs) k = -(μs k * edgeTermPartial G i N (μs k) 0) := by
  rw [Pi.sub_apply, ddTermCoeffMatrix_mulVec_apply, ddTermCoeffRhs_apply]
  simp only [ddTermCoeffTrueVec_apply]
  rw [Fin.sum_univ_eq_sum_range (f := fun n ↦ (-1 : ℂ) ^ n * (edgeTermCoeff G i n 0 : ℂ) *
      sphericalBesselJ (2 * n + 1) (μs k * G.L i)), mul_edgeTermPartial_zero_eq]; ring

theorem norm_ddTermCoeff_mulVec_trueVec_sub_rhs_apply_le {M K_D : ℕ} (G : StarGraphData M)
    (i : Fin M) (μs : Fin K_D → ℂ) (hμ : ∀ k : Fin K_D, edgeSin G i (μs k) (G.L i) = 0)
    (N : ℕ) (k : Fin K_D) :
    ‖((ddTermCoeffMatrix G i μs N).mulVec (ddTermCoeffTrueVec G i N) -
        ddTermCoeffRhs G i μs) k‖ ≤
      G.L i * legendreOddTail N (fun u ↦ SturmLiouville.povznerLevitanKernel
          (fun v ↦ G.q i (G.L i - v)) (G.L i) (G.L i * u)) *
        Real.sqrt 2 * Real.cosh ((μs k * G.L i).im) := by
  rw [ddTermCoeff_mulVec_trueVec_sub_rhs_apply]
  rw [show -(μs k * edgeTermPartial G i N (μs k) 0) = μs k * (edgeTerm G i (μs k) 0 -
      edgeTermPartial G i N (μs k) 0) by
    rw [edgeTerm_zero_eq_zero_of_edgeSin_end_eq_zero (hμ k)]; ring]
  simpa only [Complex.ofReal_zero, sub_zero] using
    norm_mul_edgeTerm_sub_edgeTermPartial_le G i N (μs k) (zero_mem_Icc G i)

/-- Sup-norm residual bound for the Step (3) system when `|(μs k).im| ≤ B`. -/
theorem ddTermCoeff_mulVec_trueVec_sub_rhs_norm_le {M K_D : ℕ} (G : StarGraphData M)
    (i : Fin M) (μs : Fin K_D → ℂ) (hμ : ∀ k : Fin K_D, edgeSin G i (μs k) (G.L i) = 0)
    (N : ℕ) {B : ℝ} (hB : ∀ k : Fin K_D, |(μs k).im| ≤ B) :
    ‖(ddTermCoeffMatrix G i μs N).mulVec (ddTermCoeffTrueVec G i N) -
        ddTermCoeffRhs G i μs‖ ≤
      G.L i * legendreOddTail N (fun u ↦ SturmLiouville.povznerLevitanKernel
          (fun v ↦ G.q i (G.L i - v)) (G.L i) (G.L i * u)) *
        Real.sqrt 2 * Real.cosh (B * G.L i) := by
  have hL := (G.hL i).le; have hc := (Real.cosh_pos (B * G.L i)).le
  have ht := legendreOddTail_nonneg N (fun u ↦ SturmLiouville.povznerLevitanKernel
    (fun v ↦ G.q i (G.L i - v)) (G.L i) (G.L i * u))
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k ↦ ?_
  refine (norm_ddTermCoeff_mulVec_trueVec_sub_rhs_apply_le G i μs hμ N k).trans ?_
  have hcosh := cosh_im_mul_le_cosh_of_abs_le hL (hB k); gcongr

/-- Convergence to zero of the Step (3) residual vector as $N \to \infty$. -/
theorem tendsto_ddTermCoeff_residual_zero {M K_D : ℕ} (G : StarGraphData M) (i : Fin M)
    (μs : Fin K_D → ℂ) (hμ : ∀ k : Fin K_D, edgeSin G i (μs k) (G.L i) = 0) :
    Tendsto (fun N : ℕ ↦ ‖(ddTermCoeffMatrix G i μs N).mulVec (ddTermCoeffTrueVec G i N) -
        ddTermCoeffRhs G i μs‖) atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_odd_tail_bound G i (end_mem_Icc G i) _)
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Filter.Eventually.of_forall fun N ↦
      ddTermCoeff_mulVec_trueVec_sub_rhs_norm_le G i μs hμ N (abs_im_le_sup μs))

/-! ### Part 3: Step (4) multiplier constants $\beta_{i,k}$ (Eqs. (6.8)–(6.9)) -/

theorem isNeumannDirichletEigenvalue_iff_edgePhi_end_eq_zero {M : ℕ} (G : StarGraphData M)
    (i : Fin M) (ν : ℂ) :
    SturmLiouville.IsNeumannDirichletEigenvalue (G.q i) (G.L i) (ν ^ 2) ↔
      edgePhi G i ν (G.L i) = 0 := by simpa only [edgePhi_apply] using
  SturmLiouville.isNeumannDirichletEigenvalue_iff_phiSol_eq_zero (G.hL i) (G.hq i) ν

/-- Spectral multiplier constant $\beta_i(\nu) = \varphi'_i(\nu, L_i)$ in Eq. (6.8). -/
def edgeMultiplier {M : ℕ} (G : StarGraphData M) (i : Fin M) (ν : ℂ) : ℂ :=
  edgePhiDeriv G i ν (G.L i)
theorem edgeMultiplier_def {M : ℕ} (G : StarGraphData M) (i : Fin M) :
    edgeMultiplier G i = fun ν ↦ edgePhiDeriv G i ν (G.L i) := by rfl
@[simp] theorem edgeMultiplier_apply {M : ℕ} (G : StarGraphData M) (i : Fin M) (ν : ℂ) :
    edgeMultiplier G i ν = edgePhiDeriv G i ν (G.L i) := by rfl

/-- Non-vanishing $\beta_{i,k} \ne 0$ at a Neumann–Dirichlet singular number $\nu$. -/
theorem edgeMultiplier_ne_zero {M : ℕ} (G : StarGraphData M) (i : Fin M) {ν : ℂ}
    (hν : edgePhi G i ν (G.L i) = 0) : edgeMultiplier G i ν ≠ 0 := by
  rw [edgePhi_apply] at hν; simpa only [edgeMultiplier_apply, edgePhiDeriv_apply] using
    SturmLiouville.phiDeriv_end_ne_zero_of_phiSol_end_eq_zero (G.hL i) (G.hq i) hν

/-- Reality $\beta_{i,k} \in \mathbb{R}$ at a Neumann–Dirichlet singular number $\nu$. -/
theorem edgeMultiplier_im_eq_zero {M : ℕ} (G : StarGraphData M) (i : Fin M) {ν : ℂ}
    (hν : edgePhi G i ν (G.L i) = 0) : (edgeMultiplier G i ν).im = 0 := by
  rw [edgePhi_apply] at hν; simpa only [edgeMultiplier_apply, edgePhiDeriv_apply] using
    SturmLiouville.phiDeriv_end_im_eq_zero_of_phiSol_end_eq_zero (G.hL i) (G.hq i) hν

/-- Linear-dependence identity (Eq. (6.8)): $\varphi_i(\nu, x) = \beta_{i,k} T_i(\nu, x)$. -/
theorem edgePhi_eq_edgeMultiplier_mul_edgeTerm {M : ℕ} (G : StarGraphData M) (i : Fin M) {ν : ℂ}
    (hν : edgePhi G i ν (G.L i) = 0) {x : ℝ} (hx : x ∈ Icc 0 (G.L i)) :
    edgePhi G i ν x = edgeMultiplier G i ν * edgeTerm G i ν x := by
  rw [edgePhi_apply] at hν; simpa only [edgePhi_apply, edgeMultiplier_apply, edgePhiDeriv_apply,
    edgeTerm_apply] using SturmLiouville.phiSol_eq_phiDeriv_end_mul_termSol (G.hL i) (G.hq i) hν hx

theorem edgeTerm_zero_ne_zero_of_edgePhi_end_eq_zero {M : ℕ} (G : StarGraphData M) (i : Fin M)
    {ν : ℂ} (hν : edgePhi G i ν (G.L i) = 0) : edgeTerm G i ν 0 ≠ 0 := by
  rw [edgePhi_apply] at hν; simpa only [edgeTerm_apply] using
    SturmLiouville.termSol_zero_ne_zero_of_phiSol_end_eq_zero (G.hL i) (G.hq i) hν

/-- Exact reciprocal multiplier identity (Eq. (6.9)): $\beta_{i,k}^{-1} = T_i(\nu, 0)$. -/
theorem inv_edgeMultiplier_eq_edgeTerm_zero {M : ℕ} (G : StarGraphData M) (i : Fin M) {ν : ℂ}
    (hν : edgePhi G i ν (G.L i) = 0) : (edgeMultiplier G i ν)⁻¹ = edgeTerm G i ν 0 := by
  rw [edgePhi_apply] at hν; simpa only [edgeMultiplier_apply, edgePhiDeriv_apply, edgeTerm_apply]
    using SturmLiouville.inv_phiDeriv_end_eq_termSol_zero (G.hL i) (G.hq i) hν

/-- Explicit error bound for the Step (4) (Eq. (6.9)) approximation. -/
theorem norm_edgeTermPartial_zero_sub_inv_edgeMultiplier_le {M : ℕ} (G : StarGraphData M)
    (i : Fin M) (N : ℕ) {ν : ℂ} (hν : edgePhi G i ν (G.L i) = 0) :
    ‖edgeTermPartial G i N ν 0 - (edgeMultiplier G i ν)⁻¹‖ ≤
      G.L i ^ 2 * legendreOddTail N (fun u ↦ SturmLiouville.povznerLevitanKernel
          (fun v ↦ G.q i (G.L i - v)) (G.L i) (G.L i * u)) *
        Real.sqrt 2 * Real.cosh (ν * G.L i).im := by
  rw [inv_edgeMultiplier_eq_edgeTerm_zero G i hν, norm_sub_rev]
  simpa only [Complex.ofReal_zero, sub_zero] using
    norm_edgeTerm_sub_edgeTermPartial_le G i N ν (zero_mem_Icc G i)

/-- Convergence of the Step (4) (Eq. (6.9)) approximation $T_{i,N}(\nu, 0) \to \beta^{-1}$. -/
theorem tendsto_edgeTermPartial_zero_eq_inv_edgeMultiplier {M : ℕ} (G : StarGraphData M)
    (i : Fin M) {ν : ℂ} (hν : edgePhi G i ν (G.L i) = 0) :
    Tendsto (fun N : ℕ ↦ edgeTermPartial G i N ν 0) atTop (nhds (edgeMultiplier G i ν)⁻¹) := by
  rw [inv_edgeMultiplier_eq_edgeTerm_zero G i hν]
  exact (tendstoUniformlyOn_isCompact_edgeTermPartial G i ⟨le_rfl, G.hL i⟩
    isCompact_singleton).tendsto_at (Set.mem_singleton ν)

theorem tendsto_inv_edgeTermPartial_zero_eq_edgeMultiplier {M : ℕ} (G : StarGraphData M)
    (i : Fin M) {ν : ℂ} (hν : edgePhi G i ν (G.L i) = 0) :
    Tendsto (fun N : ℕ ↦ (edgeTermPartial G i N ν 0)⁻¹) atTop (nhds (edgeMultiplier G i ν)) := by
  simpa only [inv_inv] using (tendsto_edgeTermPartial_zero_eq_inv_edgeMultiplier G i hν).inv₀
    (inv_ne_zero (edgeMultiplier_ne_zero G i hν))

/-! ### Part 4: Steps (5)–(6) interior system and potential recovery -/

/-- Exact `HasSum` interior two-spectra identity at an ND singular number $\nu$. -/
theorem hasSum_interior_two_spectra {M : ℕ} (G : StarGraphData M) (i : Fin M) {ν : ℂ}
    (hν : edgePhi G i ν (G.L i) = 0) {x : ℝ} (hx : x ∈ Icc 0 (G.L i)) :
    HasSum (fun n : ℕ ↦
        ν * ((-1 : ℂ) ^ n * (edgePhiCoeff G i n x : ℂ) * sphericalBesselJ (2 * n) (ν * x)) -
        edgeMultiplier G i ν * ((-1 : ℂ) ^ n * (edgeTermCoeff G i n x : ℂ) *
          sphericalBesselJ (2 * n + 1) (ν * ((x - G.L i : ℝ) : ℂ))))
      (edgeMultiplier G i ν * sin (ν * ((x - G.L i : ℝ) : ℂ)) - ν * cos (ν * x)) := by
  have hcomb := ((hasSum_edgePhi_nsbf G i ν hx).mul_left ν).sub
    ((hasSum_mul_edgeTerm_nsbf_centered G i ν hx).mul_left (edgeMultiplier G i ν))
  rwa [show ν * (edgePhi G i ν x - cos (ν * x)) -
      edgeMultiplier G i ν * (ν * edgeTerm G i ν x - sin (ν * ((x - G.L i : ℝ) : ℂ))) =
      edgeMultiplier G i ν * sin (ν * ((x - G.L i : ℝ) : ℂ)) - ν * cos (ν * x) by
    linear_combination ν * edgePhi_eq_edgeMultiplier_mul_edgeTerm G i hν hx] at hcomb

theorem tsum_interior_two_spectra {M : ℕ} (G : StarGraphData M) (i : Fin M) {ν : ℂ}
    (hν : edgePhi G i ν (G.L i) = 0) {x : ℝ} (hx : x ∈ Icc 0 (G.L i)) :
    ν * (∑' n : ℕ, (-1 : ℂ) ^ n * (edgePhiCoeff G i n x : ℂ) *
        sphericalBesselJ (2 * n) (ν * x)) -
      edgeMultiplier G i ν * (∑' n : ℕ, (-1 : ℂ) ^ n * (edgeTermCoeff G i n x : ℂ) *
        sphericalBesselJ (2 * n + 1) (ν * ((x - G.L i : ℝ) : ℂ))) =
      edgeMultiplier G i ν * sin (ν * ((x - G.L i : ℝ) : ℂ)) - ν * cos (ν * x) := by
  rw [(hasSum_edgePhi_nsbf G i ν hx).tsum_eq, (hasSum_mul_edgeTerm_nsbf_centered G i ν hx).tsum_eq]
  linear_combination ν * edgePhi_eq_edgeMultiplier_mul_edgeTerm G i hν hx

/-- Divided interior two-spectra infinite-series identity for $\nu \ne 0$. -/
theorem tsum_interior_two_spectra_of_ne_zero {M : ℕ} (G : StarGraphData M) (i : Fin M) {ν : ℂ}
    (hν : edgePhi G i ν (G.L i) = 0) (hν_ne : ν ≠ 0) {x : ℝ} (hx : x ∈ Icc 0 (G.L i)) :
    (∑' n : ℕ, (-1 : ℂ) ^ n * (edgePhiCoeff G i n x : ℂ) * sphericalBesselJ (2 * n) (ν * x)) -
      (edgeMultiplier G i ν / ν) * (∑' n : ℕ, (-1 : ℂ) ^ n * (edgeTermCoeff G i n x : ℂ) *
        sphericalBesselJ (2 * n + 1) (ν * ((x - G.L i : ℝ) : ℂ))) =
      (edgeMultiplier G i ν / ν) * sin (ν * ((x - G.L i : ℝ) : ℂ)) - cos (ν * x) := by
  have htsum := congrArg (fun z : ℂ ↦ ν⁻¹ * z) (tsum_interior_two_spectra G i hν hx)
  field_simp [hν_ne] at htsum ⊢; exact htsum

/-- Truncated $K_N \times 2(N_c + 1)$ coefficient matrix for the Step (5) interior system. -/
def interiorSystemMatrix {M K_N : ℕ} (G : StarGraphData M) (i : Fin M) (νs βs : Fin K_N → ℂ)
    (x : ℝ) (N_c : ℕ) : Matrix (Fin K_N) (Fin (N_c + 1) ⊕ Fin (N_c + 1)) ℂ :=
  Matrix.of fun k col ↦ match col with
    | Sum.inl n => νs k * ((-1 : ℂ) ^ (n : ℕ) * sphericalBesselJ (2 * (n : ℕ)) (νs k * x))
    | Sum.inr n => -βs k * ((-1 : ℂ) ^ (n : ℕ) *
        sphericalBesselJ (2 * (n : ℕ) + 1) (νs k * ((x - G.L i : ℝ) : ℂ)))
theorem interiorSystemMatrix_def {M K_N : ℕ} (G : StarGraphData M) (i : Fin M)
    (νs βs : Fin K_N → ℂ) (x : ℝ) (N_c : ℕ) :
    interiorSystemMatrix G i νs βs x N_c =
      Matrix.of fun (k : Fin K_N) (col : Fin (N_c + 1) ⊕ Fin (N_c + 1)) ↦ match col with
        | Sum.inl n => νs k * ((-1 : ℂ) ^ (n : ℕ) * sphericalBesselJ (2 * (n : ℕ)) (νs k * x))
        | Sum.inr n => -βs k * ((-1 : ℂ) ^ (n : ℕ) *
            sphericalBesselJ (2 * (n : ℕ) + 1) (νs k * ((x - G.L i : ℝ) : ℂ))) := by rfl
@[simp] theorem interiorSystemMatrix_apply {M K_N : ℕ} (G : StarGraphData M) (i : Fin M)
    (νs βs : Fin K_N → ℂ) (x : ℝ) (N_c : ℕ) (k : Fin K_N)
    (col : Fin (N_c + 1) ⊕ Fin (N_c + 1)) :
    interiorSystemMatrix G i νs βs x N_c k col = match col with
      | Sum.inl n => νs k * ((-1 : ℂ) ^ (n : ℕ) * sphericalBesselJ (2 * (n : ℕ)) (νs k * x))
      | Sum.inr n => -βs k * ((-1 : ℂ) ^ (n : ℕ) *
          sphericalBesselJ (2 * (n : ℕ) + 1) (νs k * ((x - G.L i : ℝ) : ℂ))) := by rfl

/-- Right-hand side vector of the Step (5) interior two-spectra linear system. -/
def interiorSystemRhs {M K_N : ℕ} (G : StarGraphData M) (i : Fin M) (νs βs : Fin K_N → ℂ)
    (x : ℝ) : Fin K_N → ℂ :=
  fun k ↦ βs k * sin (νs k * ((x - G.L i : ℝ) : ℂ)) - νs k * cos (νs k * x)
theorem interiorSystemRhs_def {M K_N : ℕ} (G : StarGraphData M) (i : Fin M)
    (νs βs : Fin K_N → ℂ) (x : ℝ) : interiorSystemRhs G i νs βs x =
    fun k ↦ βs k * sin (νs k * ((x - G.L i : ℝ) : ℂ)) - νs k * cos (νs k * x) := by rfl
@[simp] theorem interiorSystemRhs_apply {M K_N : ℕ} (G : StarGraphData M) (i : Fin M)
    (νs βs : Fin K_N → ℂ) (x : ℝ) (k : Fin K_N) : interiorSystemRhs G i νs βs x k =
    βs k * sin (νs k * ((x - G.L i : ℝ) : ℂ)) - νs k * cos (νs k * x) := by rfl

/-- True interior NSBF coefficient vector `(g_{i,0..N_c}(x), t_{i,0..N_c}(x))`. -/
def interiorTrueVec {M : ℕ} (G : StarGraphData M) (i : Fin M) (x : ℝ) (N_c : ℕ) :
    Fin (N_c + 1) ⊕ Fin (N_c + 1) → ℂ
  | Sum.inl n => (edgePhiCoeff G i n x : ℂ)
  | Sum.inr n => (edgeTermCoeff G i n x : ℂ)
@[simp] theorem interiorTrueVec_inl {M : ℕ} (G : StarGraphData M) (i : Fin M) (x : ℝ) (N_c : ℕ)
    (n : Fin (N_c + 1)) :
    interiorTrueVec G i x N_c (Sum.inl n) = (edgePhiCoeff G i n x : ℂ) := by rfl
@[simp] theorem interiorTrueVec_inr {M : ℕ} (G : StarGraphData M) (i : Fin M) (x : ℝ) (N_c : ℕ)
    (n : Fin (N_c + 1)) :
    interiorTrueVec G i x N_c (Sum.inr n) = (edgeTermCoeff G i n x : ℂ) := by rfl
theorem interiorTrueVec_def {M : ℕ} (G : StarGraphData M) (i : Fin M) (x : ℝ) (N_c : ℕ) :
    interiorTrueVec G i x N_c = fun col ↦ match col with
      | Sum.inl n => (edgePhiCoeff G i n x : ℂ)
      | Sum.inr n => (edgeTermCoeff G i n x : ℂ) := by
  ext col; cases col with
  | inl n => exact interiorTrueVec_inl G i x N_c n
  | inr n => exact interiorTrueVec_inr G i x N_c n

/-- Unknown count of `interiorSystemMatrix` is $2(N_c + 1)$. -/
theorem card_interiorSystemUnknowns (N_c : ℕ) :
    Fintype.card (Fin (N_c + 1) ⊕ Fin (N_c + 1)) = 2 * (N_c + 1) := by
  simp [Fintype.card_sum]; ring

theorem interiorSystemMatrix_mulVec_apply {M K_N : ℕ} (G : StarGraphData M) (i : Fin M)
    (νs βs : Fin K_N → ℂ) (x : ℝ) (N_c : ℕ) (v : Fin (N_c + 1) ⊕ Fin (N_c + 1) → ℂ)
    (k : Fin K_N) :
    ((interiorSystemMatrix G i νs βs x N_c).mulVec v) k =
      νs k * ∑ n : Fin (N_c + 1),
          (-1 : ℂ) ^ (n : ℕ) * v (Sum.inl n) * sphericalBesselJ (2 * (n : ℕ)) (νs k * x) -
        βs k * ∑ n : Fin (N_c + 1), (-1 : ℂ) ^ (n : ℕ) * v (Sum.inr n) *
          sphericalBesselJ (2 * (n : ℕ) + 1) (νs k * ((x - G.L i : ℝ) : ℂ)) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, interiorSystemMatrix_apply,
    Finset.mul_sum]
  rw [show (∑ n : Fin (N_c + 1), νs k * ((-1 : ℂ) ^ (n : ℕ) * sphericalBesselJ (2 * (n : ℕ))
        (νs k * x)) * v (Sum.inl n)) = ∑ n : Fin (N_c + 1), νs k * ((-1 : ℂ) ^ (n : ℕ) *
        v (Sum.inl n) * sphericalBesselJ (2 * (n : ℕ)) (νs k * x)) from
      Finset.sum_congr rfl fun _ _ ↦ by ring,
    show (∑ n : Fin (N_c + 1), -βs k * ((-1 : ℂ) ^ (n : ℕ) * sphericalBesselJ (2 * (n : ℕ) + 1)
        (νs k * ((x - G.L i : ℝ) : ℂ))) * v (Sum.inr n)) = -(∑ n : Fin (N_c + 1), βs k *
        ((-1 : ℂ) ^ (n : ℕ) * v (Sum.inr n) * sphericalBesselJ (2 * (n : ℕ) + 1)
          (νs k * ((x - G.L i : ℝ) : ℂ)))) by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  ring

/-- Divided Step (5) equation for row $k$ away from $\nu_k = 0$. -/
theorem interiorSystem_divided_sub_rhs_of_ne_zero {M K_N : ℕ} (G : StarGraphData M) (i : Fin M)
    (νs βs : Fin K_N → ℂ) (x : ℝ) (N_c : ℕ) (v : Fin (N_c + 1) ⊕ Fin (N_c + 1) → ℂ)
    {k : Fin K_N} (hk : νs k ≠ 0) :
    ((interiorSystemMatrix G i νs βs x N_c).mulVec v - interiorSystemRhs G i νs βs x) k / νs k =
      (∑ n : Fin (N_c + 1), (-1 : ℂ) ^ (n : ℕ) * v (Sum.inl n) *
          sphericalBesselJ (2 * (n : ℕ)) (νs k * x)) -
        (βs k / νs k) * ∑ n : Fin (N_c + 1), (-1 : ℂ) ^ (n : ℕ) * v (Sum.inr n) *
          sphericalBesselJ (2 * (n : ℕ) + 1) (νs k * ((x - G.L i : ℝ) : ℂ)) -
        ((βs k / νs k) * sin (νs k * ((x - G.L i : ℝ) : ℂ)) - cos (νs k * x)) := by
  rw [Pi.sub_apply, interiorSystemMatrix_mulVec_apply G i, interiorSystemRhs_apply G i]
  field_simp [hk]

theorem interiorSystem_mulVec_trueVec_sub_rhs_apply {M K_N : ℕ} (G : StarGraphData M)
    (i : Fin M) (νs βs : Fin K_N → ℂ) (x : ℝ) (N_c : ℕ) (k : Fin K_N) :
    ((interiorSystemMatrix G i νs βs x N_c).mulVec (interiorTrueVec G i x N_c) -
        interiorSystemRhs G i νs βs x) k =
      νs k * edgePhiPartial G i N_c (νs k) x -
        βs k * (νs k * edgeTermPartial G i N_c (νs k) x) := by
  rw [Pi.sub_apply, interiorSystemMatrix_mulVec_apply, interiorSystemRhs_apply]
  simp only [interiorTrueVec_inl, interiorTrueVec_inr]
  rw [Fin.sum_univ_eq_sum_range (f := fun n ↦ (-1 : ℂ) ^ n * (edgePhiCoeff G i n x : ℂ) *
        sphericalBesselJ (2 * n) (νs k * x)),
    Fin.sum_univ_eq_sum_range (f := fun n ↦ (-1 : ℂ) ^ n * (edgeTermCoeff G i n x : ℂ) *
        sphericalBesselJ (2 * n + 1) (νs k * ((x - G.L i : ℝ) : ℂ))),
    edgePhiPartial_eq, mul_edgeTermPartial_eq]; ring

theorem norm_interiorSystem_mulVec_trueVec_sub_rhs_apply_le {M K_N : ℕ} (G : StarGraphData M)
    (i : Fin M) (νs βs : Fin K_N → ℂ) (hν : ∀ k : Fin K_N, edgePhi G i (νs k) (G.L i) = 0)
    (hβ : ∀ k : Fin K_N, βs k = edgeMultiplier G i (νs k)) {x : ℝ} (hx : x ∈ Icc 0 (G.L i))
    (N_c : ℕ) (k : Fin K_N) :
    ‖((interiorSystemMatrix G i νs βs x N_c).mulVec (interiorTrueVec G i x N_c) -
        interiorSystemRhs G i νs βs x) k‖ ≤
      ‖νs k‖ * (x * legendreEvenTail N_c (fun u ↦ SturmLiouville.povznerLevitanKernel
          (G.q i) x (x * u)) * Real.sqrt 2 * Real.cosh (νs k * x).im) +
        ‖βs k‖ * ((G.L i - x) * legendreOddTail N_c (fun u ↦ SturmLiouville.povznerLevitanKernel
            (fun v ↦ G.q i (G.L i - v)) (G.L i - x) ((G.L i - x) * u)) *
          Real.sqrt 2 * Real.cosh (νs k * (G.L i - x)).im) := by
  have hphi := edgePhi_eq_edgeMultiplier_mul_edgeTerm G i (hν k) hx
  rw [show ((interiorSystemMatrix G i νs βs x N_c).mulVec (interiorTrueVec G i x N_c) -
        interiorSystemRhs G i νs βs x) k = -(νs k * (edgePhi G i (νs k) x -
        edgePhiPartial G i N_c (νs k) x) - βs k * (νs k * (edgeTerm G i (νs k) x -
        edgeTermPartial G i N_c (νs k) x))) by
      rw [interiorSystem_mulVec_trueVec_sub_rhs_apply, hβ k]; linear_combination νs k * hphi,
    norm_neg]
  exact ((norm_sub_le _ _).trans_eq (by simp only [norm_mul])).trans (add_le_add
    (mul_le_mul_of_nonneg_left (norm_edgePhi_sub_edgePhiPartial_le G i N_c (νs k) hx)
      (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (norm_mul_edgeTerm_sub_edgeTermPartial_le G i N_c (νs k) hx)
      (norm_nonneg _)))

/-- Sup-norm residual bound for the Step (5) interior two-spectra system on $x \in [0, L_i]$. -/
theorem interiorSystem_mulVec_trueVec_sub_rhs_norm_le {M K_N : ℕ} (G : StarGraphData M)
    (i : Fin M) (νs βs : Fin K_N → ℂ) (hν : ∀ k : Fin K_N, edgePhi G i (νs k) (G.L i) = 0)
    (hβ : ∀ k : Fin K_N, βs k = edgeMultiplier G i (νs k)) {x : ℝ} (hx : x ∈ Icc 0 (G.L i))
    (N_c : ℕ) {B R Cβ : ℝ} (hB : ∀ k, |(νs k).im| ≤ B) (hR : ∀ k, ‖νs k‖ ≤ R) (hR0 : 0 ≤ R)
    (hCβ : ∀ k, ‖βs k‖ ≤ Cβ) (hCβ0 : 0 ≤ Cβ) :
    ‖(interiorSystemMatrix G i νs βs x N_c).mulVec (interiorTrueVec G i x N_c) -
        interiorSystemRhs G i νs βs x‖ ≤
      R * (x * legendreEvenTail N_c (fun u ↦ SturmLiouville.povznerLevitanKernel
          (G.q i) x (x * u)) * Real.sqrt 2 * Real.cosh (B * x)) +
        Cβ * ((G.L i - x) * legendreOddTail N_c (fun u ↦ SturmLiouville.povznerLevitanKernel
            (fun v ↦ G.q i (G.L i - v)) (G.L i - x) ((G.L i - x) * u)) *
          Real.sqrt 2 * Real.cosh (B * (G.L i - x))) := by
  have hx0 := hx.1; have hLx0 : 0 ≤ G.L i - x := sub_nonneg.mpr hx.2
  have he := legendreEvenTail_nonneg N_c
    (fun u ↦ SturmLiouville.povznerLevitanKernel (G.q i) x (x * u))
  have ho := legendreOddTail_nonneg N_c (fun u ↦ SturmLiouville.povznerLevitanKernel
    (fun v ↦ G.q i (G.L i - v)) (G.L i - x) ((G.L i - x) * u))
  have hce := (Real.cosh_pos (B * x)).le; have hco := (Real.cosh_pos (B * (G.L i - x))).le
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k ↦ ?_
  refine (norm_interiorSystem_mulVec_trueVec_sub_rhs_apply_le G i νs βs hν hβ hx N_c k).trans ?_
  have hc2 : Real.cosh (νs k * ((G.L i : ℂ) - (x : ℂ))).im ≤ Real.cosh (B * (G.L i - x)) := by
    simpa only [Complex.ofReal_sub] using cosh_im_mul_le_cosh_of_abs_le hLx0 (hB k)
  exact add_le_add (mul_le_mul (hR k) (mul_le_mul_of_nonneg_left
      (cosh_im_mul_le_cosh_of_abs_le hx0 (hB k)) (by positivity)) (by positivity) hR0)
    (mul_le_mul (hCβ k) (mul_le_mul_of_nonneg_left hc2 (by positivity)) (by positivity) hCβ0)

/-- Convergence to zero of the Step (5) interior two-spectra residual vector as $N_c \to \infty$. -/
theorem tendsto_interiorSystem_residual_zero {M K_N : ℕ} (G : StarGraphData M) (i : Fin M)
    (νs βs : Fin K_N → ℂ) (hν : ∀ k : Fin K_N, edgePhi G i (νs k) (G.L i) = 0)
    (hβ : ∀ k : Fin K_N, βs k = edgeMultiplier G i (νs k)) {x : ℝ} (hx : x ∈ Icc 0 (G.L i)) :
    Tendsto (fun N_c : ℕ ↦ ‖(interiorSystemMatrix G i νs βs x N_c).mulVec
        (interiorTrueVec G i x N_c) - interiorSystemRhs G i νs βs x‖) atTop (nhds 0) := by
  let R : ℝ := ↑(Finset.univ.sup fun k : Fin K_N ↦ ‖νs k‖₊)
  let Cβ : ℝ := ↑(Finset.univ.sup fun k : Fin K_N ↦ ‖βs k‖₊)
  let B : ℝ := ↑(Finset.univ.sup fun k : Fin K_N ↦ ‖(νs k).im‖₊)
  have hx' : G.L i - x ∈ Icc 0 (G.L i) := ⟨sub_nonneg.mpr hx.2, sub_le_self (G.L i) hx.1⟩
  have he : Tendsto (fun N_c : ℕ ↦ x * legendreEvenTail N_c (fun u ↦
      SturmLiouville.povznerLevitanKernel (G.q i) x (x * u)) * Real.sqrt 2 *
      Real.cosh (B * x)) atTop (nhds 0) := by
    simpa [mul_assoc] using ((tendsto_legendreEvenTail
      (memLp_kernel_unit (G.hL i) (G.hq i) hx)).const_mul x).mul_const
      (Real.sqrt 2 * Real.cosh (B * x))
  have hbd : Tendsto (fun N_c : ℕ ↦ R * (x * legendreEvenTail N_c (fun u ↦
      SturmLiouville.povznerLevitanKernel (G.q i) x (x * u)) * Real.sqrt 2 * Real.cosh (B * x)) +
      Cβ * ((G.L i - x) * legendreOddTail N_c (fun u ↦ SturmLiouville.povznerLevitanKernel
        (fun v ↦ G.q i (G.L i - v)) (G.L i - x) ((G.L i - x) * u)) * Real.sqrt 2 *
        Real.cosh (B * (G.L i - x)))) atTop (nhds 0) := by
    simpa only [mul_zero, add_zero] using
      (he.const_mul R).add ((tendsto_odd_tail_bound G i hx' B).const_mul Cβ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbd
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Filter.Eventually.of_forall fun N_c ↦ interiorSystem_mulVec_trueVec_sub_rhs_norm_le G i νs
      βs hν hβ hx N_c (abs_im_le_sup νs) (norm_le_sup νs) (NNReal.coe_nonneg _)
      (norm_le_sup βs) (NNReal.coe_nonneg _))

/-- Step (6) potential recovery from `(Sum.inl 0)` of `interiorTrueVec` via Eq. (4.7). -/
theorem twoSpectra_potential_recovery {M : ℕ} (G : StarGraphData M) (i : Fin M)
    (hq_cont : ContinuousOn (G.q i) (Icc 0 (G.L i))) {x : ℝ} (hx : x ∈ Ioo 0 (G.L i))
    (hphi0 : edgePhi G i 0 x ≠ 0) (N_c : ℕ) :
    (interiorTrueVec G i x N_c (Sum.inl 0)).re + 1 ≠ 0 ∧
      G.q i x = deriv (deriv (fun t ↦ (interiorTrueVec G i t N_c (Sum.inl 0)).re)) x /
        ((interiorTrueVec G i x N_c (Sum.inl 0)).re + 1) := by
  have hcomp : ∀ t : ℝ, (interiorTrueVec G i t N_c (Sum.inl 0)).re = edgePhiCoeff G i 0 t :=
    fun t ↦ by simp
  have hadd : (edgePhiCoeff G i 0 x + 1 : ℝ) ≠ 0 := fun h0 ↦ by
    have hc : (edgePhiCoeff G i 0 x : ℂ) + 1 = 0 := by exact_mod_cast h0
    rw [edgePhiCoeff_zero_eq G i ⟨hx.1.le, hx.2.le⟩, sub_add_cancel] at hc; exact hphi0 hc
  have hrec := eq_div_edgePhiCoeff_zero_add_one G i hq_cont hx hadd
  simp_rw [hcomp]; exact ⟨hadd, hrec⟩

/-- Combined Steps (3)–(6) theorem for the two-spectra inverse problem on edge $e_i$. -/
theorem twoSpectra_inverse_steps {M K_D K_N : ℕ} (G : StarGraphData M) (i : Fin M)
    (μs : Fin K_D → ℂ) (hμ : ∀ k : Fin K_D, edgeSin G i (μs k) (G.L i) = 0)
    (νs : Fin K_N → ℂ) (hν : ∀ k : Fin K_N, edgePhi G i (νs k) (G.L i) = 0)
    {x : ℝ} (hx : x ∈ Ioo 0 (G.L i)) :
    Tendsto (fun N : ℕ ↦ ‖(ddTermCoeffMatrix G i μs N).mulVec (ddTermCoeffTrueVec G i N) -
        ddTermCoeffRhs G i μs‖) atTop (nhds 0) ∧
      (∀ k : Fin K_N, edgeMultiplier G i (νs k) ≠ 0 ∧ (edgeMultiplier G i (νs k)).im = 0 ∧
        Tendsto (fun N : ℕ ↦ edgeTermPartial G i N (νs k) 0) atTop
          (nhds (edgeMultiplier G i (νs k))⁻¹)) ∧
      Tendsto (fun N_c : ℕ ↦
        ‖(interiorSystemMatrix G i νs (fun k ↦ edgeMultiplier G i (νs k)) x N_c).mulVec
            (interiorTrueVec G i x N_c) -
          interiorSystemRhs G i νs (fun k ↦ edgeMultiplier G i (νs k)) x‖) atTop (nhds 0) ∧
      (ContinuousOn (G.q i) (Icc 0 (G.L i)) → edgePhi G i 0 x ≠ 0 → ∀ N_c : ℕ,
        G.q i x = deriv (deriv (fun t ↦ (interiorTrueVec G i t N_c (Sum.inl 0)).re)) x /
          ((interiorTrueVec G i x N_c (Sum.inl 0)).re + 1)) :=
  ⟨tendsto_ddTermCoeff_residual_zero G i μs hμ,
    fun k ↦ ⟨edgeMultiplier_ne_zero G i (hν k), edgeMultiplier_im_eq_zero G i (hν k),
      tendsto_edgeTermPartial_zero_eq_inv_edgeMultiplier G i (hν k)⟩,
    tendsto_interiorSystem_residual_zero G i νs (fun k ↦ edgeMultiplier G i (νs k)) hν
      (fun _ ↦ rfl) ⟨hx.1.le, hx.2.le⟩,
    fun hq_cont hphi0 N_c ↦ (twoSpectra_potential_recovery G i hq_cont hx hphi0 N_c).2⟩

end Papers.arxiv_2210_15536

end
