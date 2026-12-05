module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vo Anh Khoa, Nguyen Dat Thuc, Ajith
   Gunaratne, "Analysis and simulation of a variational stabilization for the Helmholtz equation
   with noisy Cauchy data", arXiv:2206.11323 (v2), https://arxiv.org/abs/2206.11323, DOI:
   https://doi.org/10.1007/s10543-023-00978-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11323.CauchyProblem
public import Papers.arxiv_2206_11323.WeakSolutionUniqueness

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Classical Realizability, Non-Vacuity, and Refutations of Theorems 4--6

This module formalizes classical `C²` 2D Helmholtz realizability of the oscillating `A₃`
single-mode family, joint satisfiability of all standing and local hypotheses, and
standard-Lean-axioms refutations of Theorems 4--6 in `arXiv:2206.11323v2`.

## Main results

* `singleModeA3_classical2D`: classical `C²` 2D Helmholtz realizability of `singleModeA3U/Ux`.
* `standing_hypotheses_inhabited`: non-vacuity theorem proving joint satisfiability of all
  standing and local hypotheses of Theorems 4 and 5,
  including uniqueness.
* `not_theorem_4_mainest1`, `not_theorem_4_mainest2`, `not_theorem_4_mainest3`: refutations of
  the three mixed error estimates `\eqref{mainest1}`--`\eqref{mainest3}` of Theorem 4 (`L582--590`).
* `not_theorem_4_arbitrary_prefactor`: irreparability of Theorem 4 for every prefactor function
  `C : ℝ → ℝ → ℝ → ℝ` depending arbitrarily on `ρ`, `k`, and `M`.
* `not_theorem_5_interior_convergence`, `not_theorem_5_nextest2`, `not_theorem_5_nextest3`:
  refutations of `\eqref{nextest1}`--`\eqref{nextest3}` of Theorem 5 (`L695--703`).
* `not_theorem_6_boundary_convergence`, `not_theorem_6_lograte2`: refutations of the boundary
  logarithmic convergence estimates `\eqref{lograte1}` (`L714`) and `\eqref{lograte2}` (`L718`)
  of Theorem 6 (`\label{thm:6}`, `L711--721`).

## Source correspondence

`elsarticle-template.tex` (`arXiv:2206.11323v2`):
* Theorem 4 (`\label{thm:4-1}`, `L582--590`), `\eqref{mainest1}`--`\eqref{mainest3}`:
  `singleModeA3_classical2D`, `standing_hypotheses_inhabited`, `not_theorem_4_mainest1`,
  `not_theorem_4_mainest2`, `not_theorem_4_mainest3`, `not_theorem_4_arbitrary_prefactor`.
* Theorem 5 (`\label{thm:4}`, `L695--703`), `\eqref{nextest1}`--`\eqref{nextest3}`:
  `not_theorem_5_interior_convergence`, `not_theorem_5_nextest2`, `not_theorem_5_nextest3`.
* Theorem 6 (`\label{thm:6}`, `L711--721`), `\eqref{lograte1}`--`\eqref{lograte2}`:
  `not_theorem_6_boundary_convergence`, `not_theorem_6_lograte2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_11323

open MeasureTheory Set Filter TopologicalSpace
open scoped RealInnerProductSpace Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### Elementary Spectral and Mode Helpers -/

private lemma norm_dirichletSineL2 (j : ℕ) : ‖dirichletSineL2 j‖ = 1 := by
  have hsq : ‖dirichletSineL2 j‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_dirichletSineL2 j j]; simp
  nlinarith [norm_nonneg (dirichletSineL2 j)]

private lemma coeFn_dirichletSineL2 (j : ℕ) :
    (dirichletSineL2 j : ℝ → ℝ) =ᵐ[
      MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] dirichletSineFun j := by
  rw [dirichletSineL2_def]
  exact (memLp_dirichletSineFun j).coeFn_toLp

private lemma cosh_gt_half_exp_of_le {a b : ℝ} (hle : a ≤ b) : Real.exp a / 2 < Real.cosh b := by
  rw [Real.cosh_eq]; linarith [Real.exp_le_exp.mpr hle, Real.exp_pos (-b)]

private lemma mem_setA3_zero_of_four_le {k : ℝ} (hk : 4 ≤ k) : (0 : ℕ) ∈ setA3 k := by
  rw [mem_setA3_iff, eigenFreq_def, dirichletEigenvalue_def]
  have hpi_pos : 0 < Real.pi := Real.pi_pos; have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  push_cast; nlinarith

private lemma proj01_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : proj01 x = ⟨x, hx⟩ :=
  Set.projIcc_of_mem zero_le_one hx

private lemma proj01_val_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : (proj01 x).1 = x :=
  congrArg Subtype.val (proj01_of_mem hx)

private lemma hasDerivAt_mul_const (c t : ℝ) : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
  simpa using (hasDerivAt_id t).const_mul c

private lemma norm_h2ToH1L_le (u : H2Unit) : ‖h2ToH1L u‖ ≤ ‖u‖ := by
  have hsq : ‖h2ToH1L u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_h1Unit_sq_eq, h1ValL_h2ToH1L, norm_h2Unit_sq_eq]
    linarith [sq_nonneg ‖h2SecondDerivL u‖]
  nlinarith [norm_nonneg (h2ToH1L u), norm_nonneg u]

private lemma singleModeA3_hasDeriv_h1 (k : ℝ) (j : ℕ) (c : ℝ) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t ↦ h2ToH1L (singleModeA3U k j c (proj01 t)))
        (singleModeA3Ux k j c (proj01 x)) (Set.Icc 0 1) x := by
  let r : ℝ := Real.sqrt (-eigenFreq k j)
  have hr : ∀ t : ℝ,
      HasDerivAt (fun s ↦ c * Real.cos (r * s)) (-(c * r * Real.sin (r * t))) t :=
    fun t ↦ ((hasDerivAt_mul_const r t).cos.const_mul c).congr_deriv (by ring)
  intro x hx
  have hder := ((hr x).smul_const (h01InclL (dirichletSineH01 j))).hasDerivWithinAt
    (s := Set.Icc 0 1)
  rw [singleModeA3Ux_apply, ← h01InclL_apply, proj01_val_of_mem hx]
  refine (hder.congr_deriv (neg_smul _ _)).congr (fun t ht ↦ ?_) ?_
  · rw [singleModeA3U_apply, map_smul, h2ToH1L_dirichletSineH2, proj01_val_of_mem ht]
  · rw [singleModeA3U_apply, map_smul, h2ToH1L_dirichletSineH2, proj01_val_of_mem hx]

/-! ### Classical `C²` 2D Realizability, Non-Vacuity, and Refutations of Theorems 4--6 -/

/-- Classical `C²` 2D Helmholtz realizability of the oscillating `A₃` single-mode solution
`(singleModeA3U k j c, singleModeA3Ux k j c)`. -/
theorem singleModeA3_classical2D {k : ℝ} {j : ℕ} (hj : j ∈ setA3 k) (c : ℝ) :
    ∃ w : ℝ × ℝ → ℝ,
      IsClassical2DHelmholtzSol k (fun y ↦ c * dirichletSineFun j y)
        (fun _ ↦ 0) w ∧
      (∀ x : Set.Icc (0 : ℝ) 1,
        (h2ValL (singleModeA3U k j c x) : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 1)]
          fun y ↦ w (x.1, y)) ∧
      (∀ x : Set.Icc (0 : ℝ) 1,
        (h1ValL (singleModeA3Ux k j c x) : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 1)]
          fun y ↦ deriv (fun t ↦ w (t, y)) x.1) := by
  let r := Real.sqrt (-eigenFreq k j)
  have hr2 : r ^ 2 = -eigenFreq k j := Real.sq_sqrt (neg_pos.mpr ((mem_setA3_iff k j).mp hj)).le
  let ω : ℝ := ((j : ℝ) + 1) * Real.pi
  let w : ℝ × ℝ → ℝ := fun p ↦ c * Real.cos (r * p.1) * dirichletSineFun j p.2
  have hsin_fun : dirichletSineFun j = fun y ↦ Real.sqrt 2 * Real.sin (ω * y) :=
    funext (dirichletSineFun_def j)
  have hw_cd : ContDiff ℝ 2 w := by
    have hfun : w = fun p : ℝ × ℝ ↦
        c * Real.cos (r * p.1) * (Real.sqrt 2 * Real.sin (ω * p.2)) := by
      ext p; simp only [w, hsin_fun]
    rw [hfun]; fun_prop
  have hx_der : ∀ x y : ℝ, HasDerivAt (fun t ↦ w (t, y))
      (-(c * r * Real.sin (r * x)) * dirichletSineFun j y) x := fun x y ↦ by
    have ht : HasDerivAt (fun t : ℝ ↦ r * t) r x := by
      simpa using (hasDerivAt_id x).const_mul r
    exact ((ht.cos.const_mul c).mul_const (dirichletSineFun j y)).congr_deriv
      (by ring)
  have hxx_der : ∀ x y : ℝ, iteratedDeriv 2 (fun t ↦ w (t, y)) x =
      eigenFreq k j * w (x, y) := fun x y ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun t ↦ (hx_der t y).deriv]
    have ht : HasDerivAt (fun t : ℝ ↦ r * t) r x := by
      simpa using (hasDerivAt_id x).const_mul r
    have h2 : HasDerivAt
        (fun t ↦ -(c * r * Real.sin (r * t)) * dirichletSineFun j y)
        (-(c * r ^ 2 * Real.cos (r * x)) * dirichletSineFun j y) x :=
      (((ht.sin.const_mul (c * r)).neg).mul_const
        (dirichletSineFun j y)).congr_deriv (by ring)
    rw [h2.deriv, hr2]; dsimp only [w]; ring
  have hy_der : ∀ x y : ℝ, HasDerivAt (fun s ↦ w (x, s))
      (c * Real.cos (r * x) * (ω * Real.sqrt 2 * Real.cos (ω * y))) y := fun x y ↦ by
    have hs : HasDerivAt (fun s : ℝ ↦ ω * s) ω y := by
      simpa using (hasDerivAt_id y).const_mul ω
    have hd := (hs.sin.const_mul (Real.sqrt 2)).const_mul (c * Real.cos (r * x))
    convert hd using 1
    · ext s; simp only [w, hsin_fun, mul_assoc]
    · ring
  have hyy_der : ∀ x y : ℝ, iteratedDeriv 2 (fun s ↦ w (x, s)) y =
      -(dirichletEigenvalue j) * w (x, y) := fun x y ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun s ↦ (hy_der x s).deriv]
    have hs : HasDerivAt (fun s : ℝ ↦ ω * s) ω y := by
      simpa using (hasDerivAt_id y).const_mul ω
    have h2 := (hs.cos.const_mul (ω * Real.sqrt 2)).const_mul (c * Real.cos (r * x))
    rw [h2.deriv, dirichletEigenvalue_def]; dsimp only [w, ω]; rw [hsin_fun]; ring
  refine ⟨w,
    { contDiff := hw_cd
      pde := fun x _ y _ ↦ by rw [hxx_der x y, hyy_der x y, eigenFreq_def]; ring
      bc_zero := fun x _ ↦ by simp [w, dirichletSineFun_zero]
      bc_one := fun x _ ↦ by simp [w, dirichletSineFun_one]
      init_val := fun y _ ↦ by simp [w]
      init_deriv := fun y _ ↦ by simp [(hx_der 0 y).deriv] },
    fun x ↦ ?_, fun x ↦ ?_⟩
  · have hu : h2ValL (singleModeA3U k j c x) =
        (c * Real.cos (r * x.1)) • dirichletSineL2 j := by
      rw [singleModeA3U_apply, map_smul, h2ValL_dirichletSineH2]
    rw [hu]
    filter_upwards [Lp.coeFn_smul (c * Real.cos (r * x.1)) (dirichletSineL2 j),
      coeFn_dirichletSineL2 j] with y hy1 hy2
    rw [hy1, Pi.smul_apply, smul_eq_mul, hy2]
  · have hux : h1ValL (singleModeA3Ux k j c x) =
        (-(c * r * Real.sin (r * x.1))) • dirichletSineL2 j := by
      rw [singleModeA3Ux_apply, map_neg, map_smul, ← h01InclL_apply, h1ValL_h01InclL,
        h01ValL_dirichletSineH01, neg_smul]
    rw [hux]
    filter_upwards [Lp.coeFn_smul (-(c * r * Real.sin (r * x.1)))
        (dirichletSineL2 j), coeFn_dirichletSineL2 j] with y hy1 hy2
    rw [hy1, Pi.smul_apply, smul_eq_mul, hy2, (hx_der x.1 y).deriv]

private lemma norm_singleModeA3_le {k : ℝ} (hk : 4 ≤ k) (x : Set.Icc (0 : ℝ) 1) :
    ‖singleModeA3U k 0 (1 / k) x‖ + ‖h2ToH1L (singleModeA3U k 0 (1 / k) x)‖ +
        ‖singleModeA3Ux k 0 (1 / k) x‖ ≤ 20 ∧
      Real.sqrt (‖singleModeA3U k 0 (1 / k) x‖ ^ 2 +
        ‖singleModeA3Ux k 0 (1 / k) x‖ ^ 2) ≤ 20 := by
  have hk_pos : 0 < k := by linarith
  have hμ0 : dirichletEigenvalue 0 < 10 := by
    rw [dirichletEigenvalue_def]
    have hpi_pos : 0 < Real.pi := Real.pi_pos; have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    push_cast; nlinarith
  have hH2_le : ‖dirichletSineH2 0‖ ≤ 12 := by
    have hsq : ‖dirichletSineH2 0‖ ^ 2 < 12 ^ 2 := by
      rw [norm_dirichletSineH2_sq]; nlinarith [dirichletEigenvalue_pos 0]
    nlinarith [norm_nonneg (dirichletSineH2 0)]
  have hH1_le : ‖dirichletSineH01 0‖ ≤ 4 := by
    have hsq : ‖dirichletSineH01 0‖ ^ 2 < 4 ^ 2 := by rw [norm_dirichletSineH01_sq]; linarith
    nlinarith [norm_nonneg (dirichletSineH01 0)]
  have hu_le : ‖singleModeA3U k 0 (1 / k) x‖ ≤ 3 := by
    rw [singleModeA3U_apply, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (one_div_pos.mpr hk_pos)]
    have hcos := Real.abs_cos_le_one (Real.sqrt (-eigenFreq k 0) * x.1)
    have hk4 : 1 / k ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hk
    have hprod : 1 / k * |Real.cos (Real.sqrt (-eigenFreq k 0) * x.1)| ≤ 1 / 4 := by
      nlinarith [abs_nonneg (Real.cos (Real.sqrt (-eigenFreq k 0) * x.1))]
    nlinarith [norm_nonneg (dirichletSineH2 0)]
  have huh1_le : ‖h2ToH1L (singleModeA3U k 0 (1 / k) x)‖ ≤ 3 :=
    (norm_h2ToH1L_le _).trans hu_le
  have hux_le : ‖singleModeA3Ux k 0 (1 / k) x‖ ≤ 4 := by
    rw [singleModeA3Ux_apply, norm_neg, norm_smul, Real.norm_eq_abs, Submodule.norm_coe,
      abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hk_pos), abs_of_nonneg (Real.sqrt_nonneg _)]
    have hr_le : Real.sqrt (-eigenFreq k 0) ≤ k := by
      have hneg_le : -eigenFreq k 0 ≤ k ^ 2 := by
        rw [eigenFreq_def]; linarith [(dirichletEigenvalue_pos 0).le]
      simpa [Real.sqrt_sq hk_pos.le] using Real.sqrt_le_sqrt hneg_le
    have hkr_le : 1 / k * Real.sqrt (-eigenFreq k 0) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hr_le (one_div_nonneg.mpr hk_pos.le)).trans_eq
        (one_div_mul_cancel hk_pos.ne')
    have hsin := Real.abs_sin_le_one (Real.sqrt (-eigenFreq k 0) * x.1)
    have hprod : 1 / k * Real.sqrt (-eigenFreq k 0) *
        |Real.sin (Real.sqrt (-eigenFreq k 0) * x.1)| ≤ 1 := by
      nlinarith [Real.sqrt_nonneg (-eigenFreq k 0),
        abs_nonneg (Real.sin (Real.sqrt (-eigenFreq k 0) * x.1))]
    nlinarith [norm_nonneg (dirichletSineH01 0)]
  refine ⟨by linarith, ?_⟩
  rw [Real.sqrt_le_left (by norm_num)]
  nlinarith [norm_nonneg (singleModeA3U k 0 (1 / k) x),
    norm_nonneg (singleModeA3Ux k 0 (1 / k) x)]

private lemma norm_diff_singleModeA3 (k c : ℝ) (x : Set.Icc (0 : ℝ) 1) :
    ‖h01ValL (singleModeA3WeakU k 0 c x) - h2ValL (singleModeA3U k 0 c x)‖ ^ 2 =
      (c * (Real.cosh (Real.sqrt (-eigenFreq k 0) * x.1) -
        Real.cos (Real.sqrt (-eigenFreq k 0) * x.1))) ^ 2 := by
  rw [singleModeA3WeakU_apply, singleModeA3U_apply, map_smul, map_smul, h01ValL_dirichletSineH01,
    h2ValL_dirichletSineH2, ← sub_smul, norm_smul, Real.norm_eq_abs, norm_dirichletSineL2 0,
    mul_one, sq_abs]
  ring

private lemma singleModeA3_admissible {k γ ε : ℝ} (hk : 4 ≤ k) (hε : 0 ≤ ε) :
    let u0 : H1Unit := (1 / k) • h01InclL (dirichletSineH01 0)
    IsHelmholtzCauchySol k u0 0 (singleModeA3U k 0 (1 / k)) (singleModeA3Ux k 0 (1 / k)) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t ↦ h2ToH1L (singleModeA3U k 0 (1 / k) (proj01 t)))
        (singleModeA3Ux k 0 (1 / k) (proj01 x)) (Set.Icc 0 1) x) ∧
    (∀ x, ‖singleModeA3U k 0 (1 / k) x‖ + ‖h2ToH1L (singleModeA3U k 0 (1 / k) x)‖ +
        ‖singleModeA3Ux k 0 (1 / k) x‖ ≤ 20 ∧
      Real.sqrt (‖singleModeA3U k 0 (1 / k) x‖ ^ 2 +
        ‖singleModeA3Ux k 0 (1 / k) x‖ ^ 2) ≤ 20) ∧
    NoiseCondition ε u0 u0 ∧
    u0 ∈ TauCeti.w1p0Submodule MeasureTheory.volume unitIntervalOpen 2 ∧
    IsWeakSolution k γ u0 (singleModeA3WeakU k 0 (1 / k)) (singleModeA3WeakUx k 0 (1 / k))
      (singleModeA3WeakUxx k 0 (1 / k)) := by
  have hA3 : (0 : ℕ) ∈ setA3 k := mem_setA3_zero_of_four_le hk
  refine ⟨singleModeA3CauchySol hA3 (1 / k), singleModeA3_hasDeriv_h1 k 0 (1 / k),
    fun x ↦ norm_singleModeA3_le hk x, ?_,
    by rw [h01InclL_apply]; exact Submodule.smul_mem _ _ (dirichletSineH01 0).2,
    isWeakSolution_singleMode_A3 hA3 (1 / k)⟩
  rw [noiseCondition_def, sub_self, norm_zero]; exact hε

private lemma norm_grad_diff_singleModeA3 (k c : ℝ) (x : Set.Icc (0 : ℝ) 1) :
    ‖h01GradL (singleModeA3WeakU k 0 c x) - h1GradL (h2ToH1L (singleModeA3U k 0 c x))‖ ^ 2 =
      dirichletEigenvalue 0 *
        (c * (Real.cosh (Real.sqrt (-eigenFreq k 0) * x.1) -
          Real.cos (Real.sqrt (-eigenFreq k 0) * x.1))) ^ 2 := by
  have hcos : ‖dirichletCosineL2 0‖ = 1 := orthonormal_dirichletCosineL2.norm_eq_one 0
  have h1 : h1GradL (h2ToH1L (singleModeA3U k 0 c x)) =
      (c * Real.cos (Real.sqrt (-eigenFreq k 0) * x.1)) • h01GradL (dirichletSineH01 0) := by
    rw [singleModeA3U_apply, map_smul, map_smul, h2ToH1L_dirichletSineH2,
      h1GradL_apply, h01InclL_apply, h01GradL_apply]
  rw [singleModeA3WeakU_apply, map_smul, h1, ← sub_smul, h01GradL_dirichletSineH01, smul_smul,
    norm_smul, Real.norm_eq_abs, hcos, mul_one, sq_abs, mul_pow,
    Real.sq_sqrt (dirichletEigenvalue_pos 0).le]
  ring

private lemma norm_deriv_diff_singleModeA3 (k c : ℝ) (x : Set.Icc (0 : ℝ) 1) :
    ‖singleModeA3WeakUx k 0 c x - h1ValL (singleModeA3Ux k 0 c x)‖ ^ 2 =
      (c * Real.sqrt (-eigenFreq k 0) *
        (Real.sinh (Real.sqrt (-eigenFreq k 0) * x.1) +
          Real.sin (Real.sqrt (-eigenFreq k 0) * x.1))) ^ 2 := by
  have h1 : h1ValL (singleModeA3Ux k 0 c x) =
      (-(c * Real.sqrt (-eigenFreq k 0) * Real.sin (Real.sqrt (-eigenFreq k 0) * x.1))) •
        dirichletSineL2 0 := by
    rw [singleModeA3Ux_apply, map_neg, map_smul, ← h01InclL_apply, h1ValL_h01InclL,
      h01ValL_dirichletSineH01, neg_smul]
  rw [singleModeA3WeakUx_apply, h1, ← sub_smul, norm_smul, Real.norm_eq_abs,
    norm_dirichletSineL2 0, mul_one, sq_abs]
  ring

private lemma omega4_bounds :
    (12 / 5 : ℝ) < Real.sqrt (-eigenFreq 4 0) ∧ Real.sqrt (-eigenFreq 4 0) < 3 := by
  have hpi_gt := Real.pi_gt_three; have hpi_lt := Real.pi_lt_d2
  have hneg : (6 : ℝ) < -eigenFreq 4 0 ∧ -eigenFreq 4 0 < 7 := by
    rw [eigenFreq_def, dirichletEigenvalue_def]; push_cast; constructor <;> nlinarith
  have hnn : 0 ≤ -eigenFreq 4 0 := by linarith
  refine ⟨?_, ?_⟩
  · by_contra hle
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_of_not_gt hle) 2
    rw [Real.sq_sqrt hnn] at hsq; linarith
  · by_contra hle
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) (le_of_not_gt hle) 2
    rw [Real.sq_sqrt hnn] at hsq; linarith

private lemma singleModeA3_k4_half_pos :
    let xh : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
    (1 / 100 : ℝ) < ‖h01ValL (singleModeA3WeakU 4 0 (1 / 4) xh) -
        h2ValL (singleModeA3U 4 0 (1 / 4) xh)‖ ^ 2 ∧
    (1 / 100 : ℝ) < ‖h01GradL (singleModeA3WeakU 4 0 (1 / 4) xh) -
        h1GradL (h2ToH1L (singleModeA3U 4 0 (1 / 4) xh))‖ ^ 2 ∧
    (1 / 100 : ℝ) < ‖singleModeA3WeakUx 4 0 (1 / 4) xh -
        h1ValL (singleModeA3Ux 4 0 (1 / 4) xh)‖ ^ 2 := by
  let xh : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  let ω : ℝ := Real.sqrt (-eigenFreq 4 0)
  obtain ⟨hω_gt, hω_lt⟩ := omega4_bounds
  have harg_gt : (6 / 5 : ℝ) < ω * xh.1 := by dsimp only [ω, xh]; linarith
  have harg_lt : ω * xh.1 < 3 / 2 := by dsimp only [ω, xh]; linarith
  have hexp32 : (3.2 : ℝ) < Real.exp (ω * xh.1) := by
    have hq := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 6 / 5) 4
    simp [Finset.sum_range_succ, Nat.factorial] at hq
    exact lt_of_le_of_lt (by norm_num : (3.2 : ℝ) ≤ _) (hq.trans_lt (Real.exp_lt_exp.mpr harg_gt))
  have hmul1 : Real.exp (ω * xh.1) * Real.exp (-(ω * xh.1)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hcosh_gt : (3 / 2 : ℝ) < Real.cosh (ω * xh.1) := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-(ω * xh.1))]
  have hcos_le := Real.cos_le_one (ω * xh.1)
  have hval_gt : (1 / 100 : ℝ) <
      ‖h01ValL (singleModeA3WeakU 4 0 (1 / 4) xh) - h2ValL (singleModeA3U 4 0 (1 / 4) xh)‖ ^ 2 := by
    rw [norm_diff_singleModeA3]
    change (1 / 100 : ℝ) < ((1 / 4 : ℝ) * (Real.cosh (ω * xh.1) - Real.cos (ω * xh.1))) ^ 2
    nlinarith
  have hμ0 : (1 : ℝ) ≤ dirichletEigenvalue 0 := by
    rw [dirichletEigenvalue_def]; have := Real.pi_gt_three; push_cast; nlinarith
  have hgrad_gt : (1 / 100 : ℝ) <
      ‖h01GradL (singleModeA3WeakU 4 0 (1 / 4) xh) -
        h1GradL (h2ToH1L (singleModeA3U 4 0 (1 / 4) xh))‖ ^ 2 := by
    rw [norm_grad_diff_singleModeA3]; nlinarith
  have hsinh_gt : (1 : ℝ) < Real.sinh (ω * xh.1) := by
    have hinv_lt : Real.exp (-(ω * xh.1)) < 1 / 2 := by nlinarith [Real.exp_pos (-(ω * xh.1))]
    rw [Real.sinh_eq]; linarith
  have hsin_nn : 0 ≤ Real.sin (ω * xh.1) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt (lt_trans (by norm_num) harg_gt))
      (harg_lt.le.trans (by linarith [Real.pi_gt_three]))
  have hder_gt : (1 / 100 : ℝ) <
      ‖singleModeA3WeakUx 4 0 (1 / 4) xh - h1ValL (singleModeA3Ux 4 0 (1 / 4) xh)‖ ^ 2 := by
    rw [norm_deriv_diff_singleModeA3]
    change (1 / 100 : ℝ) < ((1 / 4 : ℝ) * ω * (Real.sinh (ω * xh.1) + Real.sin (ω * xh.1))) ^ 2
    have hprod : (1 / 2 : ℝ) < (1 / 4 : ℝ) * ω * (Real.sinh (ω * xh.1) + Real.sin (ω * xh.1)) := by
      nlinarith
    nlinarith
  exact ⟨hval_gt, hgrad_gt, hder_gt⟩

private lemma singleModeA3_k4_witness (N : ℕ) (hN : 4 ≤ N) :
    let γ : ℝ := Real.exp (N : ℝ); let ε : ℝ := Real.exp (-(N : ℝ))
    let u0 : H1Unit := (1 / 4 : ℝ) • h01InclL (dirichletSineH01 0)
    (0 < (4 : ℝ) ∧ 1 < γ ∧ 4 ≤ Real.log γ ∧ (4 : ℝ) < 5 ∧ 0 < (1 : ℝ) ∧ (1 : ℝ) ≤ 1 ∧
      0 < ε ∧ ε < 1 ∧ ε ≤ Real.exp (-4 / 1) ∧ γ = ε ^ (-(1 : ℝ)) ∧ 0 < (20 : ℝ)) ∧
    (IsHelmholtzCauchySol 4 u0 0 (singleModeA3U 4 0 (1 / 4)) (singleModeA3Ux 4 0 (1 / 4)) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun t ↦ h2ToH1L (singleModeA3U 4 0 (1 / 4) (proj01 t)))
          (singleModeA3Ux 4 0 (1 / 4) (proj01 x)) (Set.Icc 0 1) x) ∧
      (∀ u' ux', IsHelmholtzCauchySol 4 u0 0 u' ux' →
        u' = singleModeA3U 4 0 (1 / 4) ∧ ux' = singleModeA3Ux 4 0 (1 / 4)) ∧
      (∀ x, ‖singleModeA3U 4 0 (1 / 4) x‖ + ‖h2ToH1L (singleModeA3U 4 0 (1 / 4) x)‖ +
          ‖singleModeA3Ux 4 0 (1 / 4) x‖ ≤ 20 ∧
        Real.sqrt (‖singleModeA3U 4 0 (1 / 4) x‖ ^ 2 + ‖singleModeA3Ux 4 0 (1 / 4) x‖ ^ 2) ≤ 20) ∧
      NoiseCondition ε u0 u0 ∧
      u0 ∈ TauCeti.w1p0Submodule MeasureTheory.volume unitIntervalOpen 2 ∧
      IsWeakSolution 4 γ u0 (singleModeA3WeakU 4 0 (1 / 4)) (singleModeA3WeakUx 4 0 (1 / 4))
        (singleModeA3WeakUxx 4 0 (1 / 4)) ∧
      (∀ uε' uεx' uεxx', IsWeakSolution 4 γ u0 uε' uεx' uεxx' →
        uε' = singleModeA3WeakU 4 0 (1 / 4) ∧ uεx' = singleModeA3WeakUx 4 0 (1 / 4) ∧
        uεxx' = singleModeA3WeakUxx 4 0 (1 / 4))) := by
  have hNr : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hε0 : 0 < Real.exp (-(N : ℝ)) := Real.exp_pos _
  obtain ⟨hsol, hder, hm, hnoise, hu0mem, hwsol⟩ :=
    singleModeA3_admissible (k := 4) (γ := Real.exp (N : ℝ)) le_rfl hε0.le
  have hγ_eq : Real.exp (N : ℝ) = (Real.exp (-(N : ℝ))) ^ (-(1 : ℝ)) := by
    rw [Real.rpow_def_of_pos hε0, Real.log_exp]; ring_nf
  exact ⟨⟨by norm_num, Real.one_lt_exp_iff.mpr (by linarith), by rw [Real.log_exp]; linarith,
    by norm_num, zero_lt_one, le_rfl, hε0, Real.exp_lt_one_iff.mpr (by linarith),
    Real.exp_le_exp.mpr (by linarith), hγ_eq, by norm_num⟩,
    ⟨hsol, hder, fun _ _ h' ↦ unique_helmholtzCauchySol h' hsol, hm, hnoise, hu0mem, hwsol,
      fun _ _ _ h' ↦ weakSolution_unique h' hwsol⟩⟩

/-- Non-vacuity of Theorems 4 and 5 (`\label{thm:4-1}`, `L582--590`; `\label{thm:4}`,
`L695--703`): ALL standing and local hypotheses—parameter constraints, `C([0,1]; H²) ∩
C¹([0,1]; H¹)` unique Cauchy solution with `M`-bounded norm, `NoiseCondition` with
`u₀^ε ∈ H¹₀(0, 1)`, and unique weak solution—are jointly satisfiable. -/
theorem standing_hypotheses_inhabited :
    ∃ (k ρ α γ ε M : ℝ) (u0 u0ε : H1Unit)
      (u : C(Set.Icc (0 : ℝ) 1, H2Unit)) (ux : C(Set.Icc (0 : ℝ) 1, H1Unit))
      (uε : C(Set.Icc (0 : ℝ) 1, H01Unit)) (uεx : C(Set.Icc (0 : ℝ) 1, UnitIntervalL2))
      (uεxx : Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))),
      0 < k ∧ 1 < γ ∧ k ≤ Real.log γ ∧ k < ρ ∧ 0 < α ∧ α ≤ 1 ∧ 0 < ε ∧ ε < 1 ∧
      ε ≤ Real.exp (-k / α) ∧ γ = ε ^ (-α) ∧ 0 < M ∧
      IsHelmholtzCauchySol k u0 0 u ux ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun t ↦ h2ToH1L (u (proj01 t))) (ux (proj01 x)) (Set.Icc 0 1) x) ∧
      (∀ u' ux', IsHelmholtzCauchySol k u0 0 u' ux' → u' = u ∧ ux' = ux) ∧
      (∀ x, ‖u x‖ + ‖h2ToH1L (u x)‖ + ‖ux x‖ ≤ M ∧
        Real.sqrt (‖u x‖ ^ 2 + ‖ux x‖ ^ 2) ≤ M) ∧
      NoiseCondition ε u0 u0ε ∧
      u0ε ∈ TauCeti.w1p0Submodule MeasureTheory.volume unitIntervalOpen 2 ∧
      IsWeakSolution k γ u0ε uε uεx uεxx ∧
      (∀ uε' uεx' uεxx',
        IsWeakSolution k γ u0ε uε' uεx' uεxx' → uε' = uε ∧ uεx' = uεx ∧ uεxx' = uεxx) := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩, ⟨h12, h13, h14, h15, h16, h17, h18,
    h19⟩⟩ :=
    singleModeA3_k4_witness 4 le_rfl
  exact ⟨4, 5, 1, Real.exp (4 : ℕ), Real.exp (-(4 : ℕ)), 20, _, _, _, _, _, _, _,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩

private lemma exists_large_N (C : ℝ) :
    ∃ N : ℕ, 4 ≤ N ∧ C * Real.exp 5 * Real.exp (-(N : ℝ)) < 1 / 100 := by
  let N : ℕ := max 4 (Nat.ceil (100 * C * Real.exp 5) + 1)
  refine ⟨N, le_max_left _ _, ?_⟩
  have h1 := Nat.le_ceil (100 * C * Real.exp 5)
  have h2 : (Nat.ceil (100 * C * Real.exp 5) : ℝ) + 1 ≤ (N : ℝ) := by
    dsimp only [N]; exact_mod_cast le_max_right 4 (Nat.ceil (100 * C * Real.exp 5) + 1)
  have hN_gt : 100 * C * Real.exp 5 < Real.exp (N : ℝ) := by
    linarith [Real.add_one_lt_exp (by positivity : (N : ℝ) ≠ 0)]
  have hmul : C * Real.exp 5 * Real.exp (-(N : ℝ)) * Real.exp (N : ℝ) <
      (1 / 100 : ℝ) * Real.exp (N : ℝ) := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]; linarith
  exact lt_of_mul_lt_mul_right hmul (Real.exp_pos _).le

private lemma rpow_exp_half_identities (N : ℕ) :
    let γ : ℝ := Real.exp (N : ℝ); let ε : ℝ := Real.exp (-(N : ℝ))
    γ ^ (2 * (1 / 2 : ℝ)) = Real.exp (N : ℝ) ∧ γ ^ (-2 : ℝ) = ε ^ 2 ∧
    ε ^ 2 * Real.exp (N : ℝ) = Real.exp (-(N : ℝ)) ∧
    ε ^ (2 * (1 - (1 : ℝ) * (1 / 2 : ℝ))) = Real.exp (-(N : ℝ)) ∧
    ε ^ (2 * (1 : ℝ) * (1 - (1 / 2 : ℝ))) = Real.exp (-(N : ℝ)) := by
  have hp := Real.exp_pos (N : ℝ); have hm := Real.exp_pos (-(N : ℝ))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Real.rpow_def_of_pos hp, Real.log_exp]; ring_nf
  · rw [Real.rpow_def_of_pos hp, Real.log_exp, sq, ← Real.exp_add]; congr 1; ring
  · rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  · rw [Real.rpow_def_of_pos hm, Real.log_exp]; ring_nf
  · rw [Real.rpow_def_of_pos hm, Real.log_exp]; ring_nf

private lemma thm4_rhs_bound_a (N : ℕ) :
    let γ : ℝ := Real.exp (N : ℝ); let ε : ℝ := Real.exp (-(N : ℝ))
    ((5 ^ 2 + 1) * ε ^ 2 / (5 ^ 2 - 4 ^ 2) + ε ^ 2 +
      (1 - Real.exp (-2 * 5 * (1 / 2))) * (5 : ℝ)⁻¹ * 20 ^ 2 * γ ^ (-2 : ℝ) /
        (8 * 4 * (5 ^ 2 - 4 ^ 2))) * γ ^ (2 * (1 / 2 : ℝ)) * Real.exp (2 * 5 * (1 / 2)) ≤
      5 * Real.exp 5 * Real.exp (-(N : ℝ)) := by
  dsimp only; obtain ⟨hr1, hr2, he1, _, _⟩ := rpow_exp_half_identities N
  rw [hr1, hr2]
  have h1me : 1 - Real.exp (-2 * 5 * (1 / 2)) ≤ 1 := by linarith [Real.exp_pos (-2 * 5 * (1 / 2))]
  have hc : ((5 : ℝ) ^ 2 + 1) * Real.exp (-(N : ℝ)) ^ 2 / (5 ^ 2 - 4 ^ 2) +
      Real.exp (-(N : ℝ)) ^ 2 +
      (1 - Real.exp (-2 * 5 * (1 / 2))) * (5 : ℝ)⁻¹ * 20 ^ 2 * Real.exp (-(N : ℝ)) ^ 2 /
        (8 * 4 * (5 ^ 2 - 4 ^ 2)) ≤ 5 * Real.exp (-(N : ℝ)) ^ 2 := by
          nlinarith [sq_nonneg (Real.exp (-(N : ℝ)))]
  have hstep := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (Real.exp_pos (N : ℝ)).le) (Real.exp_pos (2 * 5 * (1 / 2))).le
  have hrew : 5 * Real.exp (-(N : ℝ)) ^ 2 * Real.exp (N : ℝ) * Real.exp (2 * 5 * (1 / 2)) =
      5 * Real.exp 5 * Real.exp (-(N : ℝ)) := by
    rw [show 5 * Real.exp (-(N : ℝ)) ^ 2 * Real.exp (N : ℝ) * Real.exp (2 * 5 * (1 / 2)) =
      5 * (Real.exp (-(N : ℝ)) ^ 2 * Real.exp (N : ℝ)) * Real.exp 5 by ring_nf, he1]; ring
  linarith

private lemma thm4_rhs_bound_b (N : ℕ) :
    let γ : ℝ := Real.exp (N : ℝ); let ε : ℝ := Real.exp (-(N : ℝ))
    ((5 ^ 2 + 1) * ε ^ 2 + ε ^ 2 * (5 ^ 2 - 4 ^ 2) +
      (1 - Real.exp (-2 * 5 * (1 / 2))) * (5 : ℝ)⁻¹ * 20 ^ 2 * γ ^ (-2 : ℝ) / (8 * 4)) *
      γ ^ (2 * (1 / 2 : ℝ)) * Real.exp (2 * 5 * (1 / 2)) ≤
      40 * Real.exp 5 * Real.exp (-(N : ℝ)) := by
  dsimp only; obtain ⟨hr1, hr2, he1, _, _⟩ := rpow_exp_half_identities N
  rw [hr1, hr2]
  have h1me : 1 - Real.exp (-2 * 5 * (1 / 2)) ≤ 1 := by linarith [Real.exp_pos (-2 * 5 * (1 / 2))]
  have hc : ((5 : ℝ) ^ 2 + 1) * Real.exp (-(N : ℝ)) ^ 2 +
      Real.exp (-(N : ℝ)) ^ 2 * (5 ^ 2 - 4 ^ 2) +
      (1 - Real.exp (-2 * 5 * (1 / 2))) * (5 : ℝ)⁻¹ * 20 ^ 2 * Real.exp (-(N : ℝ)) ^ 2 / (8 * 4) ≤
      40 * Real.exp (-(N : ℝ)) ^ 2 := by nlinarith [sq_nonneg (Real.exp (-(N : ℝ)))]
  have hstep := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (Real.exp_pos (N : ℝ)).le) (Real.exp_pos (2 * 5 * (1 / 2))).le
  have hrew : 40 * Real.exp (-(N : ℝ)) ^ 2 * Real.exp (N : ℝ) * Real.exp (2 * 5 * (1 / 2)) =
      40 * Real.exp 5 * Real.exp (-(N : ℝ)) := by
    rw [show 40 * Real.exp (-(N : ℝ)) ^ 2 * Real.exp (N : ℝ) * Real.exp (2 * 5 * (1 / 2)) =
      40 * (Real.exp (-(N : ℝ)) ^ 2 * Real.exp (N : ℝ)) * Real.exp 5 by ring_nf, he1]; ring
  linarith

private lemma thm5_rhs_eq_thm4_a (N : ℕ) :
    let γ : ℝ := Real.exp (N : ℝ); let ε : ℝ := Real.exp (-(N : ℝ))
    ((5 ^ 2 + 1) * ε ^ (2 * (1 - (1 : ℝ) * (1 / 2))) / (5 ^ 2 - 4 ^ 2) +
      ε ^ (2 * (1 - (1 : ℝ) * (1 / 2))) +
      (1 - Real.exp (-2 * 5 * (1 / 2))) * (5 : ℝ)⁻¹ * 20 ^ 2 * ε ^ (2 * (1 : ℝ) * (1 - 1 / 2)) /
        (8 * 4 * (5 ^ 2 - 4 ^ 2))) * Real.exp (2 * 5 * (1 / 2)) =
    ((5 ^ 2 + 1) * ε ^ 2 / (5 ^ 2 - 4 ^ 2) + ε ^ 2 +
      (1 - Real.exp (-2 * 5 * (1 / 2))) * (5 : ℝ)⁻¹ * 20 ^ 2 * γ ^ (-2 : ℝ) /
        (8 * 4 * (5 ^ 2 - 4 ^ 2))) * γ ^ (2 * (1 / 2 : ℝ)) * Real.exp (2 * 5 * (1 / 2)) := by
  dsimp only; obtain ⟨hr1, hr2, he1, he4, he5⟩ := rpow_exp_half_identities N
  rw [hr1, hr2, he4, he5]
  calc _ = ((5 ^ 2 + 1) / (5 ^ 2 - 4 ^ 2) + 1 +
            (1 - Real.exp (-2 * 5 * (1 / 2))) * (5 : ℝ)⁻¹ * 20 ^ 2 /
              (8 * 4 * (5 ^ 2 - 4 ^ 2))) *
            Real.exp (-(N : ℝ)) * Real.exp (2 * 5 * (1 / 2)) := by ring
    _ = ((5 ^ 2 + 1) / (5 ^ 2 - 4 ^ 2) + 1 +
            (1 - Real.exp (-2 * 5 * (1 / 2))) * (5 : ℝ)⁻¹ * 20 ^ 2 /
              (8 * 4 * (5 ^ 2 - 4 ^ 2))) *
            (Real.exp (-(N : ℝ)) ^ 2 * Real.exp (N : ℝ)) * Real.exp (2 * 5 * (1 / 2)) := by
          rw [he1]
    _ = _ := by ring

private lemma thm5_rhs_eq_thm4_b (N : ℕ) :
    let γ : ℝ := Real.exp (N : ℝ); let ε : ℝ := Real.exp (-(N : ℝ))
    ((5 ^ 2 + 1) * ε ^ (2 * (1 - (1 : ℝ) * (1 / 2))) +
      (5 ^ 2 - 4 ^ 2) * ε ^ (2 * (1 - (1 : ℝ) * (1 / 2))) +
      (1 - Real.exp (-2 * 5 * (1 / 2))) * (5 : ℝ)⁻¹ * 20 ^ 2 * ε ^ (2 * (1 : ℝ) * (1 - 1 / 2)) /
        (8 * 4)) * Real.exp (2 * 5 * (1 / 2)) =
    ((5 ^ 2 + 1) * ε ^ 2 + ε ^ 2 * (5 ^ 2 - 4 ^ 2) +
      (1 - Real.exp (-2 * 5 * (1 / 2))) * (5 : ℝ)⁻¹ * 20 ^ 2 * γ ^ (-2 : ℝ) / (8 * 4)) *
      γ ^ (2 * (1 / 2 : ℝ)) * Real.exp (2 * 5 * (1 / 2)) := by
  dsimp only; obtain ⟨hr1, hr2, he1, he4, he5⟩ := rpow_exp_half_identities N
  rw [hr1, hr2, he4, he5]
  calc _ = ((5 ^ 2 + 1) + (5 ^ 2 - 4 ^ 2) +
            (1 - Real.exp (-2 * 5 * (1 / 2))) * (5 : ℝ)⁻¹ * 20 ^ 2 / (8 * 4)) *
            Real.exp (-(N : ℝ)) * Real.exp (2 * 5 * (1 / 2)) := by ring
    _ = ((5 ^ 2 + 1) + (5 ^ 2 - 4 ^ 2) +
            (1 - Real.exp (-2 * 5 * (1 / 2))) * (5 : ℝ)⁻¹ * 20 ^ 2 / (8 * 4)) *
            (Real.exp (-(N : ℝ)) ^ 2 * Real.exp (N : ℝ)) * Real.exp (2 * 5 * (1 / 2)) := by
          rw [he1]
    _ = _ := by ring

/-- Standard-Lean-axioms disproof of `\eqref{mainest1}` in Theorem 4 (`\label{thm:4-1}`,
`L582--590`) under all standing and local hypotheses. -/
theorem not_theorem_4_mainest1 :
    ¬ ∀ (k ρ γ ε M : ℝ) (u0 u0ε : H1Unit)
        (u : C(Set.Icc (0 : ℝ) 1, H2Unit)) (ux : C(Set.Icc (0 : ℝ) 1, H1Unit))
        (uε : C(Set.Icc (0 : ℝ) 1, H01Unit)) (uεx : C(Set.Icc (0 : ℝ) 1, UnitIntervalL2))
        (uεxx : Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))),
      0 < k → 1 < γ → k ≤ Real.log γ → k < ρ → 0 < ε → ε < 1 → 0 < M →
      IsHelmholtzCauchySol k u0 0 u ux →
      (∀ x ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun t ↦ h2ToH1L (u (proj01 t))) (ux (proj01 x)) (Set.Icc 0 1) x) →
      (∀ u' ux', IsHelmholtzCauchySol k u0 0 u' ux' → u' = u ∧ ux' = ux) →
      (∀ x, ‖u x‖ + ‖h2ToH1L (u x)‖ + ‖ux x‖ ≤ M ∧
        Real.sqrt (‖u x‖ ^ 2 + ‖ux x‖ ^ 2) ≤ M) →
      NoiseCondition ε u0 u0ε →
      u0ε ∈ TauCeti.w1p0Submodule MeasureTheory.volume unitIntervalOpen 2 →
      IsWeakSolution k γ u0ε uε uεx uεxx →
      (∀ uε' uεx' uεxx',
        IsWeakSolution k γ u0ε uε' uεx' uεxx' → uε' = uε ∧ uεx' = uεx ∧ uεxx' = uεxx) →
      ∀ x : Set.Icc (0 : ℝ) 1,
        ‖h01ValL (uε x) - h2ValL (u x)‖ ^ 2 ≤
          ((ρ ^ 2 + 1) * ε ^ 2 / (ρ ^ 2 - k ^ 2) + ε ^ 2 +
            (1 - Real.exp (-2 * ρ * x.1)) * ρ⁻¹ * M ^ 2 * γ ^ (-2 : ℝ) /
              (8 * k * (ρ ^ 2 - k ^ 2))) *
            γ ^ (2 * x.1) * Real.exp (2 * ρ * x.1) := by
  intro hforall; obtain ⟨N, hN4, hN_lt⟩ := exists_large_N 5
  obtain ⟨⟨h1, h2, h3, h4, _, _, h7, h8, _, _, h11⟩, ⟨h12, h13, h14, h15, h16, h17, h18, h19⟩⟩ :=
    singleModeA3_k4_witness N hN4
  have hb := hforall 4 5 _ _ 20 _ _ _ _ _ _ _ h1 h2 h3 h4 h7 h8 h11 h12 h13 h14 h15 h16 h17 h18
    h19 ⟨1 / 2, by norm_num⟩
  linarith [singleModeA3_k4_half_pos.1, thm4_rhs_bound_a N]

/-- Standard-Lean-axioms disproof of `\eqref{mainest2}` in Theorem 4 (`\label{thm:4-1}`,
`L582--590`) under all standing and local hypotheses. -/
theorem not_theorem_4_mainest2 :
    ¬ ∀ (k ρ γ ε M : ℝ) (u0 u0ε : H1Unit)
        (u : C(Set.Icc (0 : ℝ) 1, H2Unit)) (ux : C(Set.Icc (0 : ℝ) 1, H1Unit))
        (uε : C(Set.Icc (0 : ℝ) 1, H01Unit)) (uεx : C(Set.Icc (0 : ℝ) 1, UnitIntervalL2))
        (uεxx : Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))),
      0 < k → 1 < γ → k ≤ Real.log γ → k < ρ → 0 < ε → ε < 1 → 0 < M →
      IsHelmholtzCauchySol k u0 0 u ux →
      (∀ x ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun t ↦ h2ToH1L (u (proj01 t))) (ux (proj01 x)) (Set.Icc 0 1) x) →
      (∀ u' ux', IsHelmholtzCauchySol k u0 0 u' ux' → u' = u ∧ ux' = ux) →
      (∀ x, ‖u x‖ + ‖h2ToH1L (u x)‖ + ‖ux x‖ ≤ M ∧
        Real.sqrt (‖u x‖ ^ 2 + ‖ux x‖ ^ 2) ≤ M) →
      NoiseCondition ε u0 u0ε →
      u0ε ∈ TauCeti.w1p0Submodule MeasureTheory.volume unitIntervalOpen 2 →
      IsWeakSolution k γ u0ε uε uεx uεxx →
      (∀ uε' uεx' uεxx',
        IsWeakSolution k γ u0ε uε' uεx' uεxx' → uε' = uε ∧ uεx' = uεx ∧ uεxx' = uεxx) →
      ∀ x : Set.Icc (0 : ℝ) 1,
        ‖h01GradL (uε x) - h1GradL (h2ToH1L (u x))‖ ^ 2 ≤
          ((ρ ^ 2 + 1) * ε ^ 2 + ε ^ 2 * (ρ ^ 2 - k ^ 2) +
            (1 - Real.exp (-2 * ρ * x.1)) * ρ⁻¹ * M ^ 2 * γ ^ (-2 : ℝ) / (8 * k)) *
            γ ^ (2 * x.1) * Real.exp (2 * ρ * x.1) := by
  intro hforall; obtain ⟨N, hN4, hN_lt⟩ := exists_large_N 40
  obtain ⟨⟨h1, h2, h3, h4, _, _, h7, h8, _, _, h11⟩, ⟨h12, h13, h14, h15, h16, h17, h18, h19⟩⟩ :=
    singleModeA3_k4_witness N hN4
  have hb := hforall 4 5 _ _ 20 _ _ _ _ _ _ _ h1 h2 h3 h4 h7 h8 h11 h12 h13 h14 h15 h16 h17 h18
    h19 ⟨1 / 2, by norm_num⟩
  linarith [singleModeA3_k4_half_pos.2.1, thm4_rhs_bound_b N]

/-- Standard-Lean-axioms disproof of `\eqref{mainest3}` in Theorem 4 (`\label{thm:4-1}`,
`L582--590`) under all standing and local hypotheses. -/
theorem not_theorem_4_mainest3 :
    ¬ ∀ (k ρ γ ε M : ℝ) (u0 u0ε : H1Unit)
        (u : C(Set.Icc (0 : ℝ) 1, H2Unit)) (ux : C(Set.Icc (0 : ℝ) 1, H1Unit))
        (uε : C(Set.Icc (0 : ℝ) 1, H01Unit)) (uεx : C(Set.Icc (0 : ℝ) 1, UnitIntervalL2))
        (uεxx : Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))),
      0 < k → 1 < γ → k ≤ Real.log γ → k < ρ → 0 < ε → ε < 1 → 0 < M →
      IsHelmholtzCauchySol k u0 0 u ux →
      (∀ x ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun t ↦ h2ToH1L (u (proj01 t))) (ux (proj01 x)) (Set.Icc 0 1) x) →
      (∀ u' ux', IsHelmholtzCauchySol k u0 0 u' ux' → u' = u ∧ ux' = ux) →
      (∀ x, ‖u x‖ + ‖h2ToH1L (u x)‖ + ‖ux x‖ ≤ M ∧
        Real.sqrt (‖u x‖ ^ 2 + ‖ux x‖ ^ 2) ≤ M) →
      NoiseCondition ε u0 u0ε →
      u0ε ∈ TauCeti.w1p0Submodule MeasureTheory.volume unitIntervalOpen 2 →
      IsWeakSolution k γ u0ε uε uεx uεxx →
      (∀ uε' uεx' uεxx',
        IsWeakSolution k γ u0ε uε' uεx' uεxx' → uε' = uε ∧ uεx' = uεx ∧ uεxx' = uεxx) →
      ∀ x : Set.Icc (0 : ℝ) 1,
        ‖uεx x - h1ValL (ux x)‖ ^ 2 ≤
          ((ρ ^ 2 + 1) * ε ^ 2 + ε ^ 2 * (ρ ^ 2 - k ^ 2) +
            (1 - Real.exp (-2 * ρ * x.1)) * ρ⁻¹ * M ^ 2 * γ ^ (-2 : ℝ) / (8 * k)) *
            γ ^ (2 * x.1) * Real.exp (2 * ρ * x.1) *
            (Real.exp (ρ * x.1) + ρ / (ρ ^ 2 - k ^ 2)) ^ 2 := by
  intro hforall
  let fac : ℝ := (Real.exp (5 * (1 / 2)) + 5 / (5 ^ 2 - 4 ^ 2)) ^ 2
  have hfac_pos : 0 < fac := sq_pos_of_pos (by positivity)
  obtain ⟨N, hN4, hN_lt⟩ := exists_large_N (40 * fac)
  obtain ⟨⟨h1, h2, h3, h4, _, _, h7, h8, _, _, h11⟩, ⟨h12, h13, h14, h15, h16, h17, h18, h19⟩⟩ :=
    singleModeA3_k4_witness N hN4
  have hb := hforall 4 5 _ _ 20 _ _ _ _ _ _ _ h1 h2 h3 h4 h7 h8 h11 h12 h13 h14 h15 h16 h17 h18
    h19 ⟨1 / 2, by norm_num⟩
  have hstep := mul_le_mul_of_nonneg_right (thm4_rhs_bound_b N) hfac_pos.le
  change _ ≤ _ * fac at hb
  have : 40 * Real.exp 5 * Real.exp (-(N : ℝ)) * fac =
      40 * fac * Real.exp 5 * Real.exp (-(N : ℝ)) := by ring
  linarith [singleModeA3_k4_half_pos.2.2]

/-- Irreparability of Theorem 4 (`\label{thm:4-1}`, `L582--590`): for every prefactor function
`C : ℝ → ℝ → ℝ → ℝ`, no estimate of the form
`‖u^ε(x) - u(x)‖² ≤ C ρ k M * (ε² + γ⁻²) * γ^{2x} * exp(2 ρ x)` holds over all admissible inputs.
-/
theorem not_theorem_4_arbitrary_prefactor :
    ∀ C : ℝ → ℝ → ℝ → ℝ,
      ¬ ∀ (k ρ γ ε M : ℝ) (u0 u0ε : H1Unit)
          (u : C(Set.Icc (0 : ℝ) 1, H2Unit)) (ux : C(Set.Icc (0 : ℝ) 1, H1Unit))
          (uε : C(Set.Icc (0 : ℝ) 1, H01Unit)) (uεx : C(Set.Icc (0 : ℝ) 1, UnitIntervalL2))
          (uεxx : Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))),
        0 < k → 1 < γ → k ≤ Real.log γ → k < ρ → 0 < ε → ε < 1 → 0 < M →
        IsHelmholtzCauchySol k u0 0 u ux →
        (∀ x ∈ Set.Icc (0 : ℝ) 1,
          HasDerivWithinAt (fun t ↦ h2ToH1L (u (proj01 t))) (ux (proj01 x)) (Set.Icc 0 1) x) →
        (∀ u' ux', IsHelmholtzCauchySol k u0 0 u' ux' → u' = u ∧ ux' = ux) →
        (∀ x, ‖u x‖ + ‖h2ToH1L (u x)‖ + ‖ux x‖ ≤ M ∧
          Real.sqrt (‖u x‖ ^ 2 + ‖ux x‖ ^ 2) ≤ M) →
        NoiseCondition ε u0 u0ε →
        u0ε ∈ TauCeti.w1p0Submodule MeasureTheory.volume unitIntervalOpen 2 →
        IsWeakSolution k γ u0ε uε uεx uεxx →
        (∀ uε' uεx' uεxx',
          IsWeakSolution k γ u0ε uε' uεx' uεxx' → uε' = uε ∧ uεx' = uεx ∧ uεxx' = uεxx) →
        ∀ x : Set.Icc (0 : ℝ) 1,
          ‖h01ValL (uε x) - h2ValL (u x)‖ ^ 2 ≤
            C ρ k M * (ε ^ 2 + γ ^ (-2 : ℝ)) * γ ^ (2 * x.1) * Real.exp (2 * ρ * x.1) := by
  intro C hforall
  let K : ℝ := max 1 (|C 5 4 20|)
  obtain ⟨N, hN4, hN_lt⟩ := exists_large_N (2 * K)
  obtain ⟨⟨h1, h2, h3, h4, _, _, h7, h8, _, _, h11⟩, ⟨h12, h13, h14, h15, h16, h17, h18, h19⟩⟩ :=
    singleModeA3_k4_witness N hN4
  have hb := hforall 4 5 _ _ 20 _ _ _ _ _ _ _ h1 h2 h3 h4 h7 h8 h11 h12 h13 h14 h15 h16 h17 h18
    h19 ⟨1 / 2, by norm_num⟩
  obtain ⟨hr1, hr2, he1, _, _⟩ := rpow_exp_half_identities N
  dsimp only at hb; rw [hr1, hr2] at hb
  have h1' : C 5 4 20 * (Real.exp (-(N : ℝ)) ^ 2 + Real.exp (-(N : ℝ)) ^ 2) ≤
      K * (Real.exp (-(N : ℝ)) ^ 2 + Real.exp (-(N : ℝ)) ^ 2) :=
    mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_max_right _ _)) (by positivity)
  have hstep := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h1' (Real.exp_pos (N : ℝ)).le) (Real.exp_pos (2 * 5 * (1 / 2))).le
  have hrew : K * (Real.exp (-(N : ℝ)) ^ 2 + Real.exp (-(N : ℝ)) ^ 2) * Real.exp (N : ℝ) *
      Real.exp (2 * 5 * (1 / 2)) = 2 * K * Real.exp 5 * Real.exp (-(N : ℝ)) := by
    rw [show K * (Real.exp (-(N : ℝ)) ^ 2 + Real.exp (-(N : ℝ)) ^ 2) * Real.exp (N : ℝ) *
        Real.exp (2 * 5 * (1 / 2)) =
      2 * K * (Real.exp (-(N : ℝ)) ^ 2 * Real.exp (N : ℝ)) * Real.exp 5 by ring_nf, he1]; ring
  linarith [singleModeA3_k4_half_pos.1]

/-- Standard-Lean-axioms disproof of Theorem 5 (`\label{thm:4}`, `\eqref{nextest1}`, `L695--703`)
under all standing and local hypotheses including `α ∈ (0, 1]`, `ε ≤ exp (-k / α)`, and
`γ = ε^(-α)`. -/
theorem not_theorem_5_interior_convergence :
    ¬ ∀ (k ρ α γ ε M : ℝ) (u0 u0ε : H1Unit)
        (u : C(Set.Icc (0 : ℝ) 1, H2Unit)) (ux : C(Set.Icc (0 : ℝ) 1, H1Unit))
        (uε : C(Set.Icc (0 : ℝ) 1, H01Unit)) (uεx : C(Set.Icc (0 : ℝ) 1, UnitIntervalL2))
        (uεxx : Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))),
      0 < k → 1 < γ → k ≤ Real.log γ → k < ρ → 0 < α → α ≤ 1 → 0 < ε → ε < 1 →
      ε ≤ Real.exp (-k / α) → γ = ε ^ (-α) → 0 < M →
      IsHelmholtzCauchySol k u0 0 u ux →
      (∀ x ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun t ↦ h2ToH1L (u (proj01 t))) (ux (proj01 x)) (Set.Icc 0 1) x) →
      (∀ u' ux', IsHelmholtzCauchySol k u0 0 u' ux' → u' = u ∧ ux' = ux) →
      (∀ x, ‖u x‖ + ‖h2ToH1L (u x)‖ + ‖ux x‖ ≤ M ∧
        Real.sqrt (‖u x‖ ^ 2 + ‖ux x‖ ^ 2) ≤ M) →
      NoiseCondition ε u0 u0ε →
      u0ε ∈ TauCeti.w1p0Submodule MeasureTheory.volume unitIntervalOpen 2 →
      IsWeakSolution k γ u0ε uε uεx uεxx →
      (∀ uε' uεx' uεxx',
        IsWeakSolution k γ u0ε uε' uεx' uεxx' → uε' = uε ∧ uεx' = uεx ∧ uεxx' = uεxx) →
      ∀ x : Set.Icc (0 : ℝ) 1,
        ‖h01ValL (uε x) - h2ValL (u x)‖ ^ 2 ≤
          ((ρ ^ 2 + 1) * ε ^ (2 * (1 - α * x.1)) / (ρ ^ 2 - k ^ 2) +
            ε ^ (2 * (1 - α * x.1)) +
            (1 - Real.exp (-2 * ρ * x.1)) * ρ⁻¹ * M ^ 2 * ε ^ (2 * α * (1 - x.1)) /
              (8 * k * (ρ ^ 2 - k ^ 2))) *
            Real.exp (2 * ρ * x.1) := by
  intro hforall; obtain ⟨N, hN4, hN_lt⟩ := exists_large_N 5
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩,
    ⟨h12, h13, h14, h15, h16, h17, h18, h19⟩⟩ := singleModeA3_k4_witness N hN4
  have hb := hforall 4 5 1 _ _ 20 _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    h16 h17 h18 h19 ⟨1 / 2, by norm_num⟩
  have heq := thm5_rhs_eq_thm4_a N
  linarith [singleModeA3_k4_half_pos.1, thm4_rhs_bound_a N]

/-- Standard-Lean-axioms disproof of `\eqref{nextest2}` in Theorem 5 (`\label{thm:4}`,
`L695--703`) under all standing and local hypotheses. -/
theorem not_theorem_5_nextest2 :
    ¬ ∀ (k ρ α γ ε M : ℝ) (u0 u0ε : H1Unit)
        (u : C(Set.Icc (0 : ℝ) 1, H2Unit)) (ux : C(Set.Icc (0 : ℝ) 1, H1Unit))
        (uε : C(Set.Icc (0 : ℝ) 1, H01Unit)) (uεx : C(Set.Icc (0 : ℝ) 1, UnitIntervalL2))
        (uεxx : Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))),
      0 < k → 1 < γ → k ≤ Real.log γ → k < ρ → 0 < α → α ≤ 1 → 0 < ε → ε < 1 →
      ε ≤ Real.exp (-k / α) → γ = ε ^ (-α) → 0 < M →
      IsHelmholtzCauchySol k u0 0 u ux →
      (∀ x ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun t ↦ h2ToH1L (u (proj01 t))) (ux (proj01 x)) (Set.Icc 0 1) x) →
      (∀ u' ux', IsHelmholtzCauchySol k u0 0 u' ux' → u' = u ∧ ux' = ux) →
      (∀ x, ‖u x‖ + ‖h2ToH1L (u x)‖ + ‖ux x‖ ≤ M ∧
        Real.sqrt (‖u x‖ ^ 2 + ‖ux x‖ ^ 2) ≤ M) →
      NoiseCondition ε u0 u0ε →
      u0ε ∈ TauCeti.w1p0Submodule MeasureTheory.volume unitIntervalOpen 2 →
      IsWeakSolution k γ u0ε uε uεx uεxx →
      (∀ uε' uεx' uεxx',
        IsWeakSolution k γ u0ε uε' uεx' uεxx' → uε' = uε ∧ uεx' = uεx ∧ uεxx' = uεxx) →
      ∀ x : Set.Icc (0 : ℝ) 1,
        ‖h01GradL (uε x) - h1GradL (h2ToH1L (u x))‖ ^ 2 ≤
          ((ρ ^ 2 + 1) * ε ^ (2 * (1 - α * x.1)) +
            (ρ ^ 2 - k ^ 2) * ε ^ (2 * (1 - α * x.1)) +
            (1 - Real.exp (-2 * ρ * x.1)) * ρ⁻¹ * M ^ 2 * ε ^ (2 * α * (1 - x.1)) / (8 * k)) *
            Real.exp (2 * ρ * x.1) := by
  intro hforall; obtain ⟨N, hN4, hN_lt⟩ := exists_large_N 40
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩,
    ⟨h12, h13, h14, h15, h16, h17, h18, h19⟩⟩ := singleModeA3_k4_witness N hN4
  have hb := hforall 4 5 1 _ _ 20 _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    h16 h17 h18 h19 ⟨1 / 2, by norm_num⟩
  have heq := thm5_rhs_eq_thm4_b N
  linarith [singleModeA3_k4_half_pos.2.1, thm4_rhs_bound_b N]

/-- Standard-Lean-axioms disproof of `\eqref{nextest3}` in Theorem 5 (`\label{thm:4}`,
`L695--703`) under all standing and local hypotheses. -/
theorem not_theorem_5_nextest3 :
    ¬ ∀ (k ρ α γ ε M : ℝ) (u0 u0ε : H1Unit)
        (u : C(Set.Icc (0 : ℝ) 1, H2Unit)) (ux : C(Set.Icc (0 : ℝ) 1, H1Unit))
        (uε : C(Set.Icc (0 : ℝ) 1, H01Unit)) (uεx : C(Set.Icc (0 : ℝ) 1, UnitIntervalL2))
        (uεxx : Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))),
      0 < k → 1 < γ → k ≤ Real.log γ → k < ρ → 0 < α → α ≤ 1 → 0 < ε → ε < 1 →
      ε ≤ Real.exp (-k / α) → γ = ε ^ (-α) → 0 < M →
      IsHelmholtzCauchySol k u0 0 u ux →
      (∀ x ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun t ↦ h2ToH1L (u (proj01 t))) (ux (proj01 x)) (Set.Icc 0 1) x) →
      (∀ u' ux', IsHelmholtzCauchySol k u0 0 u' ux' → u' = u ∧ ux' = ux) →
      (∀ x, ‖u x‖ + ‖h2ToH1L (u x)‖ + ‖ux x‖ ≤ M ∧
        Real.sqrt (‖u x‖ ^ 2 + ‖ux x‖ ^ 2) ≤ M) →
      NoiseCondition ε u0 u0ε →
      u0ε ∈ TauCeti.w1p0Submodule MeasureTheory.volume unitIntervalOpen 2 →
      IsWeakSolution k γ u0ε uε uεx uεxx →
      (∀ uε' uεx' uεxx',
        IsWeakSolution k γ u0ε uε' uεx' uεxx' → uε' = uε ∧ uεx' = uεx ∧ uεxx' = uεxx) →
      ∀ x : Set.Icc (0 : ℝ) 1,
        ‖uεx x - h1ValL (ux x)‖ ^ 2 ≤
          ((ρ ^ 2 + 1) * ε ^ (2 * (1 - α * x.1)) +
            (ρ ^ 2 - k ^ 2) * ε ^ (2 * (1 - α * x.1)) +
            (1 - Real.exp (-2 * ρ * x.1)) * ρ⁻¹ * M ^ 2 * ε ^ (2 * α * (1 - x.1)) / (8 * k)) *
            Real.exp (2 * ρ * x.1) *
            (Real.exp (ρ * x.1) + ρ / (ρ ^ 2 - k ^ 2)) ^ 2 := by
  intro hforall
  let fac : ℝ := (Real.exp (5 * (1 / 2)) + 5 / (5 ^ 2 - 4 ^ 2)) ^ 2
  have hfac_pos : 0 < fac := sq_pos_of_pos (by positivity)
  obtain ⟨N, hN4, hN_lt⟩ := exists_large_N (40 * fac)
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩,
    ⟨h12, h13, h14, h15, h16, h17, h18, h19⟩⟩ := singleModeA3_k4_witness N hN4
  have hb := hforall 4 5 1 _ _ 20 _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    h16 h17 h18 h19 ⟨1 / 2, by norm_num⟩
  change _ ≤ _ * fac at hb
  rw [thm5_rhs_eq_thm4_b N] at hb
  have hstep := mul_le_mul_of_nonneg_right (thm4_rhs_bound_b N) hfac_pos.le
  have : 40 * Real.exp 5 * Real.exp (-(N : ℝ)) * fac =
      40 * fac * Real.exp 5 * Real.exp (-(N : ℝ)) := by ring
  linarith [singleModeA3_k4_half_pos.2.2]

private lemma singleModeA3_k4_boundary_gap {x : ℝ} (hx_ge : 3 / 4 ≤ x) (hx_le : x ≤ 1) :
    (1 / 5 : ℝ) <
      ‖h01ValL (singleModeA3WeakU 4 0 (1 / 4) ⟨x, by linarith, by linarith⟩) -
        h2ValL (singleModeA3U 4 0 (1 / 4) ⟨1, right_mem_Icc.mpr zero_le_one⟩)‖ := by
  let ω : ℝ := Real.sqrt (-eigenFreq 4 0)
  obtain ⟨hω_gt, _⟩ := omega4_bounds
  have hexp32 : (4.3 : ℝ) < Real.exp (3 / 2) := by
    have hq := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) 5
    simp [Finset.sum_range_succ, Nat.factorial] at hq; norm_num at hq; linarith
  have hcosh_gt : (2 : ℝ) < Real.cosh (ω * x) := by
    linarith [cosh_gt_half_exp_of_le (show (3 / 2 : ℝ) ≤ ω * x by nlinarith)]
  have hnorm_eq :
      ‖h01ValL (singleModeA3WeakU 4 0 (1 / 4) ⟨x, by linarith, by linarith⟩) -
          h2ValL (singleModeA3U 4 0 (1 / 4) ⟨1, right_mem_Icc.mpr zero_le_one⟩)‖ =
        |(1 / 4 : ℝ) * Real.cosh (ω * x) - (1 / 4 : ℝ) * Real.cos (ω * 1)| := by
    rw [singleModeA3WeakU_apply, singleModeA3U_apply, map_smul, map_smul,
      h01ValL_dirichletSineH01, h2ValL_dirichletSineH2, ← sub_smul, norm_smul,
      Real.norm_eq_abs, norm_dirichletSineL2 0, mul_one]
  rw [hnorm_eq]
  have hsub : (1 / 5 : ℝ) < (1 / 4 : ℝ) * Real.cosh (ω * x) - (1 / 4 : ℝ) * Real.cos (ω * 1) := by
    linarith [Real.cos_le_one (ω * 1)]
  exact hsub.trans_le (le_abs_self _)

/-- Standard-Lean-axioms disproof of `\eqref{lograte1}` in Theorem 6 (`\label{thm:6}`,
`L711--721`) under all standing and local hypotheses of Theorems 4--6. -/
theorem not_theorem_6_boundary_convergence :
    ¬ ∀ (k ρ α M : ℝ) (u0 : H1Unit)
        (u : C(Set.Icc (0 : ℝ) 1, H2Unit)) (ux : C(Set.Icc (0 : ℝ) 1, H1Unit)),
      0 < k → k < ρ → 0 < α → α ≤ 1 → 0 < M →
      IsHelmholtzCauchySol k u0 0 u ux →
      (∀ x ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun t ↦ h2ToH1L (u (proj01 t))) (ux (proj01 x)) (Set.Icc 0 1) x) →
      (∀ u' ux', IsHelmholtzCauchySol k u0 0 u' ux' → u' = u ∧ ux' = ux) →
      (∀ x, ‖u x‖ + ‖h2ToH1L (u x)‖ + ‖ux x‖ ≤ M ∧
        Real.sqrt (‖u x‖ ^ 2 + ‖ux x‖ ^ 2) ≤ M) →
      ∃ (C : ℝ) (xε : ℝ → ℝ),
        0 < C ∧
        (∀ ε ∈ Set.Ioc (0 : ℝ) (Real.exp (-k / α)), xε ε ∈ Set.Ioo (0 : ℝ) 1) ∧
        Tendsto xε (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) ∧
        ∀ ε ∈ Set.Ioc (0 : ℝ) (Real.exp (-k / α)),
          ∀ (u0ε : H1Unit) (uε : C(Set.Icc (0 : ℝ) 1, H01Unit))
            (uεx : C(Set.Icc (0 : ℝ) 1, UnitIntervalL2))
            (uεxx : Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))),
            NoiseCondition ε u0 u0ε →
            u0ε ∈ TauCeti.w1p0Submodule MeasureTheory.volume unitIntervalOpen 2 →
            IsWeakSolution k (ε ^ (-α)) u0ε uε uεx uεxx →
            (∀ uε' uεx' uεxx',
              IsWeakSolution k (ε ^ (-α)) u0ε uε' uεx' uεxx' →
                uε' = uε ∧ uεx' = uεx ∧ uεxx' = uεxx) →
            ∀ hx : 1 - xε ε ∈ Set.Icc (0 : ℝ) 1,
              ‖h01ValL (uε ⟨1 - xε ε, hx⟩) -
                  h2ValL (u ⟨1, right_mem_Icc.mpr zero_le_one⟩)‖ ≤
                C / (1 + Real.sqrt (1 + 4 * Real.log (ε ^ (-α)))) := by
  intro hforall
  obtain ⟨⟨h1, _, _, h4, h5, h6, _, _, _, _, h11⟩, ⟨h12, h13, h14, h15, _, h17, _, _⟩⟩ :=
    singleModeA3_k4_witness 4 le_rfl
  obtain ⟨C, xε, hC, hx_mem, hx_lim, hbound⟩ :=
    hforall 4 5 1 20 _ _ _ h1 h4 h5 h6 h11 h12 h13 h14 h15
  have hev := hx_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  let T : ℝ := max 4 (max (25 * C ^ 2) (|Real.log δ| + 1))
  let ε : ℝ := Real.exp (-T)
  have hT4 : 4 ≤ T := le_max_left _ _
  have hTC : 25 * C ^ 2 ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hTδ : |Real.log δ| + 1 ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have hε_pos : 0 < ε := Real.exp_pos _
  have hε_lt_δ : ε < δ :=
    (Real.exp_lt_exp.mpr (by linarith [neg_le_abs (Real.log δ)])).trans_eq (Real.exp_log hδ_pos)
  have hx_lt : xε ε < 1 / 4 :=
    hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact hε_lt_δ) hε_pos
  have hε_mem : ε ∈ Set.Ioc (0 : ℝ) (Real.exp (-4 / 1)) :=
    ⟨hε_pos, Real.exp_le_exp.mpr (by linarith)⟩
  have hx01 := hx_mem ε hε_mem
  have hwsol : IsWeakSolution 4 (ε ^ (-(1 : ℝ))) ((1 / 4 : ℝ) • h01InclL (dirichletSineH01 0))
      (singleModeA3WeakU 4 0 (1 / 4)) (singleModeA3WeakUx 4 0 (1 / 4))
      (singleModeA3WeakUxx 4 0 (1 / 4)) :=
    isWeakSolution_singleMode_A3 (mem_setA3_zero_of_four_le le_rfl) (1 / 4)
  have hnoise : NoiseCondition ε ((1 / 4 : ℝ) • h01InclL (dirichletSineH01 0))
      ((1 / 4 : ℝ) • h01InclL (dirichletSineH01 0)) := by
    rw [noiseCondition_def, sub_self, norm_zero]; exact hε_pos.le
  have hb := hbound ε hε_mem _ _ _ _ hnoise h17 hwsol
    (fun _ _ _ h' ↦ weakSolution_unique h' hwsol) ⟨by linarith [hx01.2], by linarith [hx01.1]⟩
  have hgap := singleModeA3_k4_boundary_gap (x := 1 - xε ε) (by linarith) (by linarith [hx01.1])
  rw [show Real.log (ε ^ (-(1 : ℝ))) = T by
    rw [Real.rpow_def_of_pos hε_pos, Real.log_exp]; dsimp only [ε]; rw [Real.log_exp]; ring] at hb
  have hsqrt_gt : 5 * C < Real.sqrt (1 + 4 * T) := by
    by_contra hle
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_of_not_gt hle) 2
    rw [Real.sq_sqrt (by linarith)] at h1; nlinarith
  have hdiv_lt : C / (1 + Real.sqrt (1 + 4 * T)) < 1 / 5 := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  linarith

/-- Standard-Lean-axioms disproof of the uniform-in-`k` boundary convergence estimate
`\eqref{lograte2}` in Theorem 6 (`\label{thm:6}`, `L716--721`) under all standing and local
hypotheses of Theorems 4--6. -/
theorem not_theorem_6_lograte2 :
    ¬ ∀ (k α β M : ℝ) (u0 : H1Unit)
        (u : C(Set.Icc (0 : ℝ) 1, H2Unit)) (ux : C(Set.Icc (0 : ℝ) 1, H1Unit)),
      0 < k → 0 < α → α ≤ 1 → 0 < β → β < 1 → 0 < M →
      IsHelmholtzCauchySol k u0 0 u ux →
      (∀ x ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun t ↦ h2ToH1L (u (proj01 t))) (ux (proj01 x)) (Set.Icc 0 1) x) →
      (∀ u' ux', IsHelmholtzCauchySol k u0 0 u' ux' → u' = u ∧ ux' = ux) →
      (∀ x, ‖u x‖ + ‖h2ToH1L (u x)‖ + ‖ux x‖ ≤ M ∧
        Real.sqrt (‖u x‖ ^ 2 + ‖ux x‖ ^ 2) ≤ M) →
      ∃ (C ε₀ : ℝ) (xε : ℝ → ℝ),
        0 < C ∧ 0 < ε₀ ∧ ε₀ ≤ Real.exp (-k / α) ∧
        (∀ ε ∈ Set.Ioc (0 : ℝ) ε₀, xε ε ∈ Set.Ioo (0 : ℝ) 1) ∧
        Tendsto xε (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) ∧
        ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀,
          Real.sqrt 2 ≤ Real.log (Real.log (ε ^ (-β))) →
          ∀ (u0ε : H1Unit) (uε : C(Set.Icc (0 : ℝ) 1, H01Unit))
            (uεx : C(Set.Icc (0 : ℝ) 1, UnitIntervalL2))
            (uεxx : Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))),
            NoiseCondition ε u0 u0ε →
            u0ε ∈ TauCeti.w1p0Submodule MeasureTheory.volume unitIntervalOpen 2 →
            IsWeakSolution k (ε ^ (-α)) u0ε uε uεx uεxx →
            (∀ uε' uεx' uεxx',
              IsWeakSolution k (ε ^ (-α)) u0ε uε' uεx' uεxx' →
                uε' = uε ∧ uεx' = uεx ∧ uεxx' = uεxx) →
            ∀ hx : 1 - xε ε ∈ Set.Icc (0 : ℝ) 1,
              let L := Real.log (Real.log (ε ^ (-β)))
              ‖h01ValL (uε ⟨1 - xε ε, hx⟩) -
                  h2ValL (u ⟨1, right_mem_Icc.mpr zero_le_one⟩)‖ ≤
                C / (1 - k * L +
                  Real.sqrt ((1 - k * L) ^ 2 + 4 * k * L + 4 * Real.log (ε ^ (-α)))) := by
  intro hforall
  obtain ⟨⟨h1, _, _, _, h5, h6, _, _, _, _, h11⟩, ⟨h12, h13, h14, h15, _, h17, _, _⟩⟩ :=
    singleModeA3_k4_witness 4 le_rfl
  obtain ⟨C, ε₀, xε, hC, hε₀_pos, _hε₀_le, hdom, hx_lim, hbound⟩ :=
    hforall 4 1 (1 / 2) 20 _ _ _ h1 h5 h6 (by norm_num) (by norm_num) h11 h12 h13 h14 h15
  have hev := hx_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  let S : ℝ := max 30 (max (100 * C ^ 2) (max (|Real.log δ| + 1) (|Real.log ε₀| + 1)))
  let T : ℝ := 2 * Real.exp (2 * S); let ε : ℝ := Real.exp (-T)
  have hS30 : 30 ≤ S := le_max_left _ _
  have hSC : 100 * C ^ 2 ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have hSδ : |Real.log δ| + 1 ≤ S :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hSε₀ : |Real.log ε₀| + 1 ≤ S :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hS_lt_T : S < T := by
    have := Real.add_one_lt_exp (by linarith : 2 * S ≠ 0); dsimp only [T]; linarith
  have hε_pos : 0 < ε := Real.exp_pos _
  have hε_lt_δ : ε < δ :=
    (Real.exp_lt_exp.mpr (by linarith [neg_le_abs (Real.log δ)])).trans_eq (Real.exp_log hδ_pos)
  have hε_le_ε₀ : ε ≤ ε₀ :=
    (Real.exp_le_exp.mpr (by linarith [neg_le_abs (Real.log ε₀)])).trans_eq (Real.exp_log hε₀_pos)
  have hε_mem : ε ∈ Set.Ioc (0 : ℝ) ε₀ := ⟨hε_pos, hε_le_ε₀⟩
  have hx01 := hdom ε hε_mem
  have hx_lt : xε ε < 1 / 4 :=
    hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact hε_lt_δ) hε_pos
  have hlog1 : Real.log (ε ^ (-(1 : ℝ))) = T := by
    rw [Real.rpow_def_of_pos hε_pos, Real.log_exp]; dsimp only [ε]; rw [Real.log_exp]; ring
  have hL : Real.log (Real.log (ε ^ (-(1 / 2 : ℝ)))) = 2 * S := by
    rw [Real.rpow_def_of_pos hε_pos, Real.log_exp]; dsimp only [ε, T]
    rw [Real.log_exp, show -(2 * Real.exp (2 * S)) * -(1 / 2) = Real.exp (2 * S) by ring,
      Real.log_exp]
  have hL_ge : Real.sqrt 2 ≤ Real.log (Real.log (ε ^ (-(1 / 2 : ℝ)))) := by
    rw [hL]; exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hwsol : IsWeakSolution 4 (ε ^ (-(1 : ℝ))) ((1 / 4 : ℝ) • h01InclL (dirichletSineH01 0))
      (singleModeA3WeakU 4 0 (1 / 4)) (singleModeA3WeakUx 4 0 (1 / 4))
      (singleModeA3WeakUxx 4 0 (1 / 4)) :=
    isWeakSolution_singleMode_A3 (mem_setA3_zero_of_four_le le_rfl) (1 / 4)
  have hnoise : NoiseCondition ε ((1 / 4 : ℝ) • h01InclL (dirichletSineH01 0))
      ((1 / 4 : ℝ) • h01InclL (dirichletSineH01 0)) := by
    rw [noiseCondition_def, sub_self, norm_zero]; exact hε_pos.le
  have hb := hbound ε hε_mem hL_ge _ _ _ _ hnoise h17 hwsol
    (fun _ _ _ h' ↦ weakSolution_unique h' hwsol) ⟨by linarith [hx01.2], by linarith [hx01.1]⟩
  have hgap := singleModeA3_k4_boundary_gap (x := 1 - xε ε) (by linarith) (by linarith [hx01.1])
  dsimp only at hb
  rw [hlog1, hL] at hb
  have h4T_gt : (16 * S) ^ 2 < 4 * T := by
    have hcube := Real.pow_div_factorial_le_exp (2 * S) (by linarith) 3
    rw [show ((Nat.factorial 3 : ℕ) : ℝ) = 6 by norm_num] at hcube
    have hSsq : 256 * S ^ 2 < 8 * ((2 * S) ^ 3 / 6) := by nlinarith [sq_nonneg S]
    dsimp only [T]; nlinarith
  have hrad_gt : (8 * S - 1 + 5 * C) ^ 2 < (1 - 4 * (2 * S)) ^ 2 + 4 * 4 * (2 * S) + 4 * T := by
    have h5C : 5 * C ≤ S := by nlinarith
    nlinarith
  have hsqrt_gt : 8 * S - 1 + 5 * C <
      Real.sqrt ((1 - 4 * (2 * S)) ^ 2 + 4 * 4 * (2 * S) + 4 * T) := by
    by_contra hle
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_of_not_gt hle) 2
    rw [Real.sq_sqrt (by dsimp only [T]; positivity)] at h1; linarith
  have hdiv_lt :
      C / (1 - 4 * (2 * S) + Real.sqrt ((1 - 4 * (2 * S)) ^ 2 + 4 * 4 * (2 * S) + 4 * T)) <
        1 / 5 := by
    have hden : 5 * C <
        1 - 4 * (2 * S) + Real.sqrt ((1 - 4 * (2 * S)) ^ 2 + 4 * 4 * (2 * S) + 4 * T) := by
      linarith [hsqrt_gt]
    rw [div_lt_iff₀ (by linarith [hden, hC])]
    have := mul_lt_mul_of_pos_left hden (by norm_num : (0 : ℝ) < 1 / 5)
    linarith
  linarith

end Papers.arxiv_2206_11323
