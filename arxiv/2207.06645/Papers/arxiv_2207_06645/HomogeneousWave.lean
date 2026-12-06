module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arun Kumar Bhardwaj, Vishvesh Kumar, Shyam
   Swarup Mondal, "Estimates for the nonlinear viscoelastic damped wave equation on compact Lie
   groups", arXiv:2207.06645v2, https://arxiv.org/abs/2207.06645v2, DOI:
   https://doi.org/10.1017/prm.2023.38. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2207_06645.SpectralSobolev
public import Papers.arxiv_2207_06645.WaveKernels
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Homogeneous Viscoelastic Damped Wave Propagators and Global $C^1$ Solution

This module constructs the Fourier multiplier propagators $E_0(t), E_1(t)$ and their time
derivatives $\partial_t E_0(t), \partial_t E_1(t)$ on $L^2(G)$ and $H_{\mathcal{L}}^1(G)$ via
`TauCeti.peterWeylMultiplier`, proves uniform boundedness across all nonnegative frequencies, and
establishes global $C^1([0, \infty), H_{\mathcal{L}}^1(G))$ regularity, initial values, and
uniqueness of the homogeneous viscoelastic damped wave solution $u(t) = E_0(t) u_0 + E_1(t) u_1$
(`\eqref{eq1}` / `\eqref{eq111}`).

## Main declarations

* `abs_kernelZero_le_one`, `abs_derivKernelZero_le_two`, `abs_derivKernelOne_le_two`: uniform
  frequency bounds for the fundamental kernels.
* `wavePropZero`, `wavePropOne`, `derivWavePropZero`, `derivWavePropOne`,
  `liftScalarMultiplierSobolev`: Fourier multiplier propagators on $L^2(G)$ and
  $H_{\mathcal{L}}^1(G)$.
* `homogeneousWaveSol`, `homogeneousWaveDeriv`, `homogeneousWaveSol_zero`,
  `homogeneousWaveDeriv_zero`, `eq_homogeneousWaveSol_of_mode_ode`,
  `hasDerivWithinAt_homogeneousWaveSol`, `continuousWithinAt_homogeneousWaveDeriv`:
  global $C^1([0, \infty), H_{\mathcal{L}}^1(G))$ solution and uniqueness.

## Source correspondence

* Section 1.2 (`\eqref{eq1}`), Section 3 (`\label{sec4}`, `\eqref{eq111}`).
-/

@[expose] public section

open Bundle Filter Manifold MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold

namespace Papers.arxiv_2207_06645

/-! ### 1. Uniform Kernel Bounds Across All Nonnegative Frequencies -/

section UniformKernelBounds

/-- Uniform bound $|\mathcal{K}_0(t, \lambda^2)| \le 1$ for all $t \ge 0$ and $\lambda^2 \ge 0$. -/
theorem abs_kernelZero_le_one {t lamSq : ℝ} (ht : 0 ≤ t) (hlam : 0 ≤ lamSq) :
    |kernelZero t lamSq| ≤ 1 := by
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · exact abs_kernelZero_zero_freq_le t
  · rcases lt_trichotomy lamSq 1 with hlt | rfl | hgt
    · rw [kernelZero_of_ne_one t hlt.ne]
      have h1 : 0 < 1 - lamSq := sub_pos.mpr hlt
      have he : Real.exp (-t) ≤ Real.exp (-lamSq * t) := Real.exp_le_exp.mpr (by nlinarith)
      have hnonneg : 0 ≤ (Real.exp (-lamSq * t) - lamSq * Real.exp (-t)) / (1 - lamSq) :=
        div_nonneg (by nlinarith [Real.exp_pos (-t)]) h1.le
      rw [abs_of_nonneg hnonneg, div_le_one h1]
      have hgm := Real.geom_mean_le_arith_mean2_weighted hpos.le h1.le
        (Real.exp_pos (-t)).le zero_le_one (add_sub_cancel lamSq 1)
      rw [Real.one_rpow, mul_one, mul_one, ← Real.exp_mul, mul_comm (-t) lamSq] at hgm
      have hgm' : Real.exp (-lamSq * t) ≤ lamSq * Real.exp (-t) + (1 - lamSq) := by
        convert hgm using 2
        ring
      linarith
    · have h := abs_kernelZero_regionThree_le ht
      have h1t : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
      have hexp : (1 + t) * Real.exp (-t) ≤ 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos t)]
        exact h1t
      linarith
    · rw [kernelZero_of_ne_one t hgt.ne']
      have h1 : 0 < lamSq - 1 := sub_pos.mpr hgt
      have hrew : (Real.exp (-lamSq * t) - lamSq * Real.exp (-t)) / (1 - lamSq) =
          (lamSq * Real.exp (-t) - Real.exp (-lamSq * t)) / (lamSq - 1) := by
        have hne1 : lamSq - 1 ≠ 0 := by linarith
        have hne2 : 1 - lamSq ≠ 0 := by linarith
        field_simp [hne1, hne2]; ring
      rw [hrew]
      have he : Real.exp (-lamSq * t) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by nlinarith)
      have hnonneg : 0 ≤ (lamSq * Real.exp (-t) - Real.exp (-lamSq * t)) / (lamSq - 1) :=
        div_nonneg (by nlinarith [Real.exp_pos (-t)]) h1.le
      rw [abs_of_nonneg hnonneg, div_le_one h1]
      have hw1 : 0 ≤ 1 / lamSq := by positivity
      have hw2 : 0 ≤ 1 - 1 / lamSq := by
        rw [sub_nonneg, div_le_one hpos]
        exact hgt.le
      have hgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
        (Real.exp_pos (-lamSq * t)).le zero_le_one (add_sub_cancel (1 / lamSq) 1)
      rw [Real.one_rpow, mul_one, mul_one, ← Real.exp_mul] at hgm
      have hexp_eq : -lamSq * t * (1 / lamSq) = -t := by field_simp [hpos.ne']
      rw [hexp_eq] at hgm
      have hmul := mul_le_mul_of_nonneg_left hgm hpos.le
      have hsimpl : lamSq * (1 / lamSq * Real.exp (-lamSq * t) + (1 - 1 / lamSq)) =
          Real.exp (-lamSq * t) + (lamSq - 1) := by field_simp [hpos.ne']
      linarith

/-- Uniform bound $|\partial_t \mathcal{K}_0(t, \lambda^2)| \le 2$ for all $t \ge 0$ and
$\lambda^2 \ge 0$. -/
theorem abs_derivKernelZero_le_two {t lamSq : ℝ} (ht : 0 ≤ t) (hlam : 0 ≤ lamSq) :
    |derivKernelZero t lamSq| ≤ 2 := by
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · simp [derivKernelZero_def]
  · rcases lt_trichotomy lamSq 1 with hlt | rfl | hgt
    · rw [derivKernelZero_of_ne_one t hlt.ne]
      have h1 : 0 < 1 - lamSq := sub_pos.mpr hlt
      have he : Real.exp (-t) ≤ Real.exp (-lamSq * t) := Real.exp_le_exp.mpr (by nlinarith)
      have hnonpos : lamSq * (Real.exp (-t) - Real.exp (-lamSq * t)) / (1 - lamSq) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.mpr he)) h1.le
      have hrew : -(lamSq * (Real.exp (-t) - Real.exp (-lamSq * t)) / (1 - lamSq)) =
          lamSq * (Real.exp (-lamSq * t) - Real.exp (-t)) / (1 - lamSq) := by ring
      rw [abs_of_nonpos hnonpos, hrew, div_le_iff₀ h1]
      have hdiff : Real.exp (-lamSq * t) - Real.exp (-t) ≤
          (1 - lamSq) * t * Real.exp (-lamSq * t) := by
        have h1' : 1 - Real.exp (-((1 - lamSq) * t)) ≤ (1 - lamSq) * t := by
          linarith [Real.add_one_le_exp (-((1 - lamSq) * t))]
        have hfac : Real.exp (-lamSq * t) - Real.exp (-t) =
            (1 - Real.exp (-((1 - lamSq) * t))) * Real.exp (-lamSq * t) := by
          rw [sub_mul, one_mul, ← Real.exp_add]; congr 2; ring
        rw [hfac]
        exact mul_le_mul_of_nonneg_right h1' (Real.exp_pos (-lamSq * t)).le
      have hlt_exp : (lamSq * t) * Real.exp (-lamSq * t) ≤ 1 := by
        have h1' : lamSq * t ≤ Real.exp (lamSq * t) := by
          linarith [Real.add_one_le_exp (lamSq * t)]
        rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos (lamSq * t))]
        exact h1'
      have hmul : lamSq * (Real.exp (-lamSq * t) - Real.exp (-t)) ≤
          (1 - lamSq) * ((lamSq * t) * Real.exp (-lamSq * t)) := by
        nlinarith [hdiff, hpos.le]
      nlinarith [hmul, hlt_exp, h1]
    · have h := abs_derivKernelZero_regionThree_le ht
      have ht_exp : (1 + t) * Real.exp (-t) ≤ 1 := by
        have h1t : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos t)]
        exact h1t
      linarith
    · rw [derivKernelZero_of_ne_one t hgt.ne']
      have h1 : 0 < lamSq - 1 := sub_pos.mpr hgt
      have hrew : lamSq * (Real.exp (-t) - Real.exp (-lamSq * t)) / (1 - lamSq) =
          lamSq * (Real.exp (-lamSq * t) - Real.exp (-t)) / (lamSq - 1) := by
        have hne1 : lamSq - 1 ≠ 0 := by linarith
        have hne2 : 1 - lamSq ≠ 0 := by linarith
        field_simp [hne1, hne2]; ring
      rw [hrew]
      have he : Real.exp (-lamSq * t) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by nlinarith)
      rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.mpr he)) h1.le)]
      have hneg_rew : -(lamSq * (Real.exp (-lamSq * t) - Real.exp (-t)) / (lamSq - 1)) =
          lamSq * (Real.exp (-t) - Real.exp (-lamSq * t)) / (lamSq - 1) := by ring
      rw [hneg_rew, div_le_iff₀ h1]
      have hw1 : 0 ≤ 1 / lamSq := by positivity
      have hw2 : 0 ≤ 1 - 1 / lamSq := by
        rw [sub_nonneg, div_le_one hpos]
        exact hgt.le
      have hgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
        (Real.exp_pos (-lamSq * t)).le zero_le_one (add_sub_cancel (1 / lamSq) 1)
      rw [Real.one_rpow, mul_one, mul_one, ← Real.exp_mul] at hgm
      have hexp_eq : -lamSq * t * (1 / lamSq) = -t := by field_simp [hpos.ne']
      rw [hexp_eq] at hgm
      have hmul := mul_le_mul_of_nonneg_left hgm hpos.le
      have hsimpl : lamSq * (1 / lamSq * Real.exp (-lamSq * t) + (1 - 1 / lamSq)) =
          Real.exp (-lamSq * t) + (lamSq - 1) := by field_simp [hpos.ne']
      nlinarith [Real.exp_pos (-lamSq * t), h1]

/-- Uniform bound $|\partial_t \mathcal{K}_1(t, \lambda^2)| \le 2$ for all $t \ge 0$ and
$\lambda^2 \ge 0$. -/
theorem abs_derivKernelOne_le_two {t lamSq : ℝ} (ht : 0 ≤ t) (hlam : 0 ≤ lamSq) :
    |derivKernelOne t lamSq| ≤ 2 := by
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · have h := abs_derivKernelOne_zero_freq_le t
    have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  · rcases lt_trichotomy lamSq 1 with hlt | rfl | hgt
    · rw [derivKernelOne_of_ne_one t hlt.ne, abs_le]
      have h1 : 0 < 1 - lamSq := sub_pos.mpr hlt
      have he : Real.exp (-t) ≤ Real.exp (-lamSq * t) := Real.exp_le_exp.mpr (by nlinarith)
      have he1 : Real.exp (-lamSq * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hgm := Real.geom_mean_le_arith_mean2_weighted hpos.le h1.le
        (Real.exp_pos (-t)).le zero_le_one (add_sub_cancel lamSq 1)
      rw [Real.one_rpow, mul_one, mul_one, ← Real.exp_mul, mul_comm (-t) lamSq] at hgm
      have hgm' : Real.exp (-lamSq * t) ≤ lamSq * Real.exp (-t) + (1 - lamSq) := by
        convert hgm using 2
        ring
      have hmul_gm : lamSq * Real.exp (-lamSq * t) ≤ Real.exp (-t) + (1 - lamSq) := by
        nlinarith [hgm', hpos.le, hlt.le, Real.exp_pos (-t)]
      constructor
      · rw [le_div_iff₀ h1]
        linarith
      · rw [div_le_iff₀ h1]
        nlinarith [Real.exp_pos (-lamSq * t), Real.exp_pos (-t)]
    · have h := abs_derivKernelOne_regionThree_le ht
      have h1t : (1 + t) * Real.exp (-t) ≤ 1 := by
        have h1 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos t)]
        exact h1
      linarith
    · rw [derivKernelOne_of_ne_one t hgt.ne', abs_le]
      have h1 : 0 < lamSq - 1 := sub_pos.mpr hgt
      have hrew : (Real.exp (-t) - lamSq * Real.exp (-lamSq * t)) / (1 - lamSq) =
          (lamSq * Real.exp (-lamSq * t) - Real.exp (-t)) / (lamSq - 1) := by
        have hne1 : lamSq - 1 ≠ 0 := by linarith
        have hne2 : 1 - lamSq ≠ 0 := by linarith
        field_simp [hne1, hne2]; ring
      rw [hrew]
      have he : Real.exp (-lamSq * t) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by nlinarith)
      have he1 : Real.exp (-lamSq * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hdiff : Real.exp (-t) - Real.exp (-lamSq * t) ≤
          (lamSq - 1) * t * Real.exp (-t) := by
        have h1' : 1 - Real.exp (-((lamSq - 1) * t)) ≤ (lamSq - 1) * t := by
          linarith [Real.add_one_le_exp (-((lamSq - 1) * t))]
        have hfac : Real.exp (-t) - Real.exp (-lamSq * t) =
            (1 - Real.exp (-((lamSq - 1) * t))) * Real.exp (-t) := by
          rw [sub_mul, one_mul, ← Real.exp_add]; congr 2; ring
        rw [hfac]
        exact mul_le_mul_of_nonneg_right h1' (Real.exp_pos (-t)).le
      have hlt_exp : t * Real.exp (-t) ≤ 1 := by
        have h1' : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos t)]
        linarith
      have hbound : Real.exp (-t) - Real.exp (-lamSq * t) ≤ lamSq - 1 := by
        nlinarith [hdiff, hlt_exp, h1]
      constructor
      · rw [le_div_iff₀ h1]
        nlinarith [Real.exp_pos (-lamSq * t), Real.exp_pos (-t)]
      · rw [div_le_iff₀ h1]
        nlinarith [Real.exp_pos (-lamSq * t), Real.exp_pos (-t)]

end UniformKernelBounds

/-! ### 2. Wave Propagators $E_0(t), E_1(t)$ and Global $C^1([0, \infty), H_{\mathcal{L}}^1(G))$
Solution -/

section WavePropagators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [IsTopologicalGroup G]
  [LieGroup I ∞ G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : G ↦ TangentSpace I x)]

/-- Diagonal scalar Fourier multiplier symbol $w(i) I_{d_i}$. -/
noncomputable def scalarSymbol
    {ι : Type*} (models : ι → TauCeti.IrrepModel ℂ G) (w : ι → ℝ) (i : ι) :
    EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ] EuclideanSpace ℂ (Fin (models i).dim) :=
  (w i : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin (models i).dim))

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- Uniformly bounded scalar weights define a bounded Peter–Weyl multiplier. -/
lemma isBoundedMultiplier_scalarSymbol
    {ι : Type*} (models : ι → TauCeti.IrrepModel ℂ G) {w : ι → ℝ} {B : ℝ}
    (hw : ∀ i : ι, |w i| ≤ B) :
    TauCeti.IsBoundedMultiplier (models := models) (scalarSymbol models w) :=
  TauCeti.isBoundedMultiplier_iff.mpr ⟨max B 0, by
    rintro _ ⟨i, rfl⟩
    dsimp only [scalarSymbol]
    have : Nontrivial (EuclideanSpace ℂ (Fin (models i).dim)) :=
      (models i).isIrreducible.nontrivial
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, ContinuousLinearMap.norm_id, mul_one]
    exact (hw i).trans (le_max_left B 0)⟩

/-- Fundamental wave propagator $E_0(t) : L^2(G) \to L^2(G)$ with symbol
$\mathcal{K}_0(t, \lambda_i^2) I_{d_i}$. -/
noncomputable def wavePropZero (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models) (t : ℝ) (ht : 0 ≤ t) :
    Lp ℂ 2 (TauCeti.haarProb G) →L[ℂ] Lp ℂ 2 (TauCeti.haarProb G) :=
  TauCeti.peterWeylMultiplier h
    (isBoundedMultiplier_scalarSymbol models fun i ↦
      abs_kernelZero_le_one ht (laplaceEigenvalue_nonneg hbi (models i)))

/-- Fundamental wave propagator $E_1(t) : L^2(G) \to L^2(G)$ with symbol
$\mathcal{K}_1(t, \lambda_i^2) I_{d_i}$. -/
noncomputable def wavePropOne (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models) (t : ℝ) (ht : 0 ≤ t) :
    Lp ℂ 2 (TauCeti.haarProb G) →L[ℂ] Lp ℂ 2 (TauCeti.haarProb G) :=
  TauCeti.peterWeylMultiplier h
    (isBoundedMultiplier_scalarSymbol models
      (w := fun i ↦ kernelOne t (laplaceEigenvalue (I := I) (models i)))
      (B := t) fun i ↦ by
      have hk := kernelOne_nonneg_and_le (lamSq := laplaceEigenvalue (I := I) (models i)) ht
      have hmin : 0 ≤ min 1 (laplaceEigenvalue (I := I) (models i)) :=
        le_min zero_le_one (laplaceEigenvalue_nonneg hbi (models i))
      have hexp : Real.exp (-min 1 (laplaceEigenvalue (I := I) (models i)) * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      rw [abs_of_nonneg hk.1]
      nlinarith [hk.2])

/-- First time derivative $\partial_t E_0(t) : L^2(G) \to L^2(G)$ with symbol
$\partial_t \mathcal{K}_0(t, \lambda_i^2) I_{d_i}$. -/
noncomputable def derivWavePropZero (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models) (t : ℝ) (ht : 0 ≤ t) :
    Lp ℂ 2 (TauCeti.haarProb G) →L[ℂ] Lp ℂ 2 (TauCeti.haarProb G) :=
  TauCeti.peterWeylMultiplier h
    (isBoundedMultiplier_scalarSymbol models fun i ↦
      abs_derivKernelZero_le_two ht (laplaceEigenvalue_nonneg hbi (models i)))

/-- First time derivative $\partial_t E_1(t) : L^2(G) \to L^2(G)$ with symbol
$\partial_t \mathcal{K}_1(t, \lambda_i^2) I_{d_i}$. -/
noncomputable def derivWavePropOne (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models) (t : ℝ) (ht : 0 ≤ t) :
    Lp ℂ 2 (TauCeti.haarProb G) →L[ℂ] Lp ℂ 2 (TauCeti.haarProb G) :=
  TauCeti.peterWeylMultiplier h
    (isBoundedMultiplier_scalarSymbol models fun i ↦
      abs_derivKernelOne_le_two ht (laplaceEigenvalue_nonneg hbi (models i)))

theorem fourierOp_wavePropZero (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models) {t : ℝ} (ht : 0 ≤ t)
    (f : Lp ℂ 2 (TauCeti.haarProb G)) (i : ι) :
    (models i).fourierOp (wavePropZero hbi h t ht f) =
      (kernelZero t (laplaceEigenvalue (I := I) (models i)) : ℂ) • (models i).fourierOp f := by
  rw [wavePropZero, TauCeti.fourierOp_peterWeylMultiplier]
  rfl

theorem fourierOp_wavePropOne (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models) {t : ℝ} (ht : 0 ≤ t)
    (f : Lp ℂ 2 (TauCeti.haarProb G)) (i : ι) :
    (models i).fourierOp (wavePropOne hbi h t ht f) =
      (kernelOne t (laplaceEigenvalue (I := I) (models i)) : ℂ) • (models i).fourierOp f := by
  rw [wavePropOne, TauCeti.fourierOp_peterWeylMultiplier]
  rfl

theorem fourierOp_derivWavePropZero (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models) {t : ℝ} (ht : 0 ≤ t)
    (f : Lp ℂ 2 (TauCeti.haarProb G)) (i : ι) :
    (models i).fourierOp (derivWavePropZero hbi h t ht f) =
      (derivKernelZero t (laplaceEigenvalue (I := I) (models i)) : ℂ) • (models i).fourierOp f := by
  rw [derivWavePropZero, TauCeti.fourierOp_peterWeylMultiplier]
  rfl

theorem fourierOp_derivWavePropOne (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models) {t : ℝ} (ht : 0 ≤ t)
    (f : Lp ℂ 2 (TauCeti.haarProb G)) (i : ι) :
    (models i).fourierOp (derivWavePropOne hbi h t ht f) =
      (derivKernelOne t (laplaceEigenvalue (I := I) (models i)) : ℂ) • (models i).fourierOp f := by
  rw [derivWavePropOne, TauCeti.fourierOp_peterWeylMultiplier]
  rfl

/-- Lift of a uniformly bounded scalar Fourier multiplier `T` to `SpectralSobolevH hbi models s`. -/
noncomputable def liftScalarMultiplierSobolev (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models) (s : ℝ)
    {w : ι → ℝ} {B : ℝ} (hw : ∀ i : ι, |w i| ≤ B)
    (u : SpectralSobolevH hbi models s) : SpectralSobolevH hbi models s where
  val := TauCeti.peterWeylMultiplier h (isBoundedMultiplier_scalarSymbol models hw) u.val
  prop := by
    refine Summable.of_nonneg_of_le
      (fun i ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (Real.rpow_nonneg (laplaceEigenvalue_nonneg hbi _) _)) (sq_nonneg _))
      (fun i ↦ ?_) (u.prop.mul_left (max B 0 ^ 2))
    rw [TauCeti.fourierOp_peterWeylMultiplier]
    have hsmul : scalarSymbol models w i ∘L (models i).fourierOp u.val =
        (w i : ℂ) • (models i).fourierOp u.val := rfl
    rw [hsmul, ContinuousLinearMap.hilbertSchmidtNorm_smul, Complex.norm_real,
      Real.norm_eq_abs]
    have hsq : |w i| ^ 2 ≤ max B 0 ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) ((hw i).trans (le_max_left B 0)) 2
    calc ((models i).dim : ℝ) * (laplaceEigenvalue (I := I) (models i)) ^ s *
          (|w i| * ((models i).fourierOp u.val).hilbertSchmidtNorm) ^ 2
        = (|w i| ^ 2) * (((models i).dim : ℝ) * (laplaceEigenvalue (I := I) (models i)) ^ s *
            ((models i).fourierOp u.val).hilbertSchmidtNorm ^ 2) := by ring
      _ ≤ max B 0 ^ 2 * (((models i).dim : ℝ) * (laplaceEigenvalue (I := I) (models i)) ^ s *
            ((models i).fourierOp u.val).hilbertSchmidtNorm ^ 2) :=
          mul_le_mul_of_nonneg_right hsq (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
            (Real.rpow_nonneg (laplaceEigenvalue_nonneg hbi _) _)) (sq_nonneg _))

@[simp]
theorem val_liftScalarMultiplierSobolev (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models) (s : ℝ)
    {w : ι → ℝ} {B : ℝ} (hw : ∀ i : ι, |w i| ≤ B)
    (u : SpectralSobolevH hbi models s) :
    (liftScalarMultiplierSobolev hbi h s hw u).val =
      TauCeti.peterWeylMultiplier h (isBoundedMultiplier_scalarSymbol models hw) u.val := rfl

/-- Homogeneous viscoelastic damped wave solution $u(t) = E_0(t) u_0 + E_1(t) u_1 \in
H_{\mathcal{L}}^1(G)$ for $u_0, u_1 \in H_{\mathcal{L}}^1(G)$ and $t \ge 0$. -/
noncomputable def homogeneousWaveSol (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (u₀ u₁ : SpectralSobolevH hbi models 1) (t : ℝ) (ht : 0 ≤ t) :
    SpectralSobolevH hbi models 1 :=
  liftScalarMultiplierSobolev hbi h 1
    (w := fun i ↦ kernelZero t (laplaceEigenvalue (I := I) (models i)))
    (B := 1)
    (fun i ↦ abs_kernelZero_le_one ht (laplaceEigenvalue_nonneg hbi (models i))) u₀ +
  liftScalarMultiplierSobolev hbi h 1
    (w := fun i ↦ kernelOne t (laplaceEigenvalue (I := I) (models i)))
    (B := t)
    (fun i ↦ by
      have hk := kernelOne_nonneg_and_le (lamSq := laplaceEigenvalue (I := I) (models i)) ht
      have hmin : 0 ≤ min 1 (laplaceEigenvalue (I := I) (models i)) :=
        le_min zero_le_one (laplaceEigenvalue_nonneg hbi (models i))
      have hexp : Real.exp (-min 1 (laplaceEigenvalue (I := I) (models i)) * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      rw [abs_of_nonneg hk.1]
      nlinarith [hk.2]) u₁

theorem homogeneousWaveSol_def (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (u₀ u₁ : SpectralSobolevH hbi models 1) (t : ℝ) (ht : 0 ≤ t) :
    homogeneousWaveSol hbi h u₀ u₁ t ht =
      liftScalarMultiplierSobolev hbi h 1
        (w := fun i ↦ kernelZero t (laplaceEigenvalue (I := I) (models i)))
        (B := 1)
        (fun i ↦ abs_kernelZero_le_one ht (laplaceEigenvalue_nonneg hbi (models i))) u₀ +
      liftScalarMultiplierSobolev hbi h 1
        (w := fun i ↦ kernelOne t (laplaceEigenvalue (I := I) (models i)))
        (B := t)
        (fun i ↦ by
          have hk := kernelOne_nonneg_and_le (lamSq := laplaceEigenvalue (I := I) (models i)) ht
          have hmin : 0 ≤ min 1 (laplaceEigenvalue (I := I) (models i)) :=
            le_min zero_le_one (laplaceEigenvalue_nonneg hbi (models i))
          have hexp : Real.exp (-min 1 (laplaceEigenvalue (I := I) (models i)) * t) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith)
          rw [abs_of_nonneg hk.1]
          nlinarith [hk.2]) u₁ := rfl

/-- Time derivative $\partial_t u(t) = \partial_t E_0(t) u_0 + \partial_t E_1(t) u_1 \in
H_{\mathcal{L}}^1(G)$ of the homogeneous solution. -/
noncomputable def homogeneousWaveDeriv (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (u₀ u₁ : SpectralSobolevH hbi models 1) (t : ℝ) (ht : 0 ≤ t) :
    SpectralSobolevH hbi models 1 :=
  liftScalarMultiplierSobolev hbi h 1
    (w := fun i ↦ derivKernelZero t (laplaceEigenvalue (I := I) (models i)))
    (B := 2)
    (fun i ↦ abs_derivKernelZero_le_two ht (laplaceEigenvalue_nonneg hbi (models i))) u₀ +
  liftScalarMultiplierSobolev hbi h 1
    (w := fun i ↦ derivKernelOne t (laplaceEigenvalue (I := I) (models i)))
    (B := 2)
    (fun i ↦ abs_derivKernelOne_le_two ht (laplaceEigenvalue_nonneg hbi (models i))) u₁

theorem homogeneousWaveDeriv_def (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (u₀ u₁ : SpectralSobolevH hbi models 1) (t : ℝ) (ht : 0 ≤ t) :
    homogeneousWaveDeriv hbi h u₀ u₁ t ht =
      liftScalarMultiplierSobolev hbi h 1
        (w := fun i ↦ derivKernelZero t (laplaceEigenvalue (I := I) (models i)))
        (B := 2)
        (fun i ↦ abs_derivKernelZero_le_two ht (laplaceEigenvalue_nonneg hbi (models i))) u₀ +
      liftScalarMultiplierSobolev hbi h 1
        (w := fun i ↦ derivKernelOne t (laplaceEigenvalue (I := I) (models i)))
        (B := 2)
        (fun i ↦ abs_derivKernelOne_le_two ht (laplaceEigenvalue_nonneg hbi (models i))) u₁ := rfl

theorem fourierOp_homogeneousWaveSol (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (u₀ u₁ : SpectralSobolevH hbi models 1) {t : ℝ} (ht : 0 ≤ t) (i : ι) :
    (models i).fourierOp (homogeneousWaveSol hbi h u₀ u₁ t ht).val =
      (kernelZero t (laplaceEigenvalue (I := I) (models i)) : ℂ) • (models i).fourierOp u₀.val +
      (kernelOne t (laplaceEigenvalue (I := I) (models i)) : ℂ) • (models i).fourierOp u₁.val := by
  have hval : (homogeneousWaveSol hbi h u₀ u₁ t ht).val =
      wavePropZero hbi h t ht u₀.val + wavePropOne hbi h t ht u₁.val := rfl
  rw [hval, (models i).fourierOp_congr_ae (Lp.coeFn_add _ _),
    (models i).fourierOp_add ((Lp.memLp _).integrable one_le_two)
      ((Lp.memLp _).integrable one_le_two),
    fourierOp_wavePropZero, fourierOp_wavePropOne]

theorem fourierOp_homogeneousWaveDeriv (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (u₀ u₁ : SpectralSobolevH hbi models 1) {t : ℝ} (ht : 0 ≤ t) (i : ι) :
    (models i).fourierOp (homogeneousWaveDeriv hbi h u₀ u₁ t ht).val =
      (derivKernelZero t (laplaceEigenvalue (I := I) (models i)) : ℂ) •
        (models i).fourierOp u₀.val +
      (derivKernelOne t (laplaceEigenvalue (I := I) (models i)) : ℂ) •
        (models i).fourierOp u₁.val := by
  have hval : (homogeneousWaveDeriv hbi h u₀ u₁ t ht).val =
      derivWavePropZero hbi h t ht u₀.val + derivWavePropOne hbi h t ht u₁.val := rfl
  rw [hval, (models i).fourierOp_congr_ae (Lp.coeFn_add _ _),
    (models i).fourierOp_add ((Lp.memLp _).integrable one_le_two)
      ((Lp.memLp _).integrable one_le_two),
    fourierOp_derivWavePropZero, fourierOp_derivWavePropOne]

/-- Initial conditions $u(0) = u_0$ and $\partial_t u(0) = u_1$ in $H_{\mathcal{L}}^1(G)$. -/
theorem homogeneousWaveSol_zero (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (u₀ u₁ : SpectralSobolevH hbi models 1) :
    homogeneousWaveSol hbi h u₀ u₁ 0 le_rfl = u₀ := by
  apply SpectralSobolevH.ext
  refine TauCeti.eq_of_fourierOp_eq_l2 h fun i ↦ ?_
  rw [fourierOp_homogeneousWaveSol, kernelZero_zero, kernelOne_zero]
  simp

theorem homogeneousWaveDeriv_zero (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (u₀ u₁ : SpectralSobolevH hbi models 1) :
    homogeneousWaveDeriv hbi h u₀ u₁ 0 le_rfl = u₁ := by
  apply SpectralSobolevH.ext
  refine TauCeti.eq_of_fourierOp_eq_l2 h fun i ↦ ?_
  rw [fourierOp_homogeneousWaveDeriv, derivKernelZero_zero, derivKernelOne_zero]
  simp

/-- **Uniqueness of the homogeneous solution**: any trajectory $v : [0, \infty) \to
H_{\mathcal{L}}^1(G)$ whose Fourier modes solve the decoupled viscoelastic wave ODE (`\eqref{eq7}`)
with initial data $(u_0, u_1)$ coincides with `homogeneousWaveSol` for all $t \ge 0$. -/
theorem eq_homogeneousWaveSol_of_mode_ode (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (u₀ u₁ : SpectralSobolevH hbi models 1)
    (v : ∀ t : ℝ, 0 ≤ t → SpectralSobolevH hbi models 1)
    (hmode : ∀ (i : ι) (t : ℝ) (ht : 0 ≤ t),
      (models i).fourierOp (v t ht).val =
        (kernelZero t (laplaceEigenvalue (I := I) (models i)) : ℂ) • (models i).fourierOp u₀.val +
        (kernelOne t (laplaceEigenvalue (I := I) (models i)) : ℂ) • (models i).fourierOp u₁.val)
    (t : ℝ) (ht : 0 ≤ t) :
    v t ht = homogeneousWaveSol hbi h u₀ u₁ t ht := by
  apply SpectralSobolevH.ext
  refine TauCeti.eq_of_fourierOp_eq_l2 h fun i ↦ ?_
  rw [hmode i t ht, fourierOp_homogeneousWaveSol]

private lemma norm_sobolev1_scalar_multiplier_le (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (u : SpectralSobolevH hbi models 1)
    {w : ι → ℝ} {B : ℝ} (hB : 0 ≤ B) (hw : ∀ i : ι, |w i| ≤ B) :
    ‖liftScalarMultiplierSobolev hbi h 1 hw u‖ ≤ B * ‖u‖ := by
  rw [SpectralSobolevH.norm_def, spectralSobolevNorm_def,
    SpectralSobolevH.norm_def, spectralSobolevNorm_def, mul_add]
  refine add_le_add ?_ ?_
  · have hval_sq : ‖(liftScalarMultiplierSobolev hbi h 1 hw u).val‖ ^ 2 ≤ (B * ‖u.val‖) ^ 2 := by
      have h1 := TauCeti.tsum_hilbertSchmidtNorm_sq_fourierOp h
        (liftScalarMultiplierSobolev hbi h 1 hw u).val
      have h2 := TauCeti.tsum_hilbertSchmidtNorm_sq_fourierOp h u.val
      rw [mul_pow, ← h1, ← h2, ← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun i ↦ ?_)
        (TauCeti.summable_hilbertSchmidtNorm_sq_fourierOp h _)
        ((TauCeti.summable_hilbertSchmidtNorm_sq_fourierOp h u.val).mul_left (B ^ 2))
      change ((models i).dim : ℝ) *
          ((models i).fourierOp (TauCeti.peterWeylMultiplier h _ u.val)).hilbertSchmidtNorm ^ 2 ≤ _
      rw [TauCeti.fourierOp_peterWeylMultiplier]
      have hsmul : scalarSymbol models w i ∘L (models i).fourierOp u.val =
          (w i : ℂ) • (models i).fourierOp u.val := rfl
      rw [hsmul, ContinuousLinearMap.hilbertSchmidtNorm_smul, Complex.norm_real, Real.norm_eq_abs]
      have hsq : |w i| ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hw i) 2
      calc ((models i).dim : ℝ) *
            (|w i| * ((models i).fourierOp u.val).hilbertSchmidtNorm) ^ 2
          = |w i| ^ 2 * (((models i).dim : ℝ) *
              ((models i).fourierOp u.val).hilbertSchmidtNorm ^ 2) := by ring
        _ ≤ B ^ 2 * (((models i).dim : ℝ) *
              ((models i).fourierOp u.val).hilbertSchmidtNorm ^ 2) :=
            mul_le_mul_of_nonneg_right hsq (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg _))).mp hval_sq
  · have hhom_sq : spectralHomogeneousNorm hbi models 1
        (liftScalarMultiplierSobolev hbi h 1 hw u).val ^ 2 ≤
        (B * spectralHomogeneousNorm hbi models 1 u.val) ^ 2 := by
      have h1 := spectralHomogeneousNorm_sq hbi models 1
        (liftScalarMultiplierSobolev hbi h 1 hw u).val
      have h2 := spectralHomogeneousNorm_sq hbi models 1 u.val
      rw [mul_pow, h1, h2, ← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun i ↦ ?_)
        (liftScalarMultiplierSobolev hbi h 1 hw u).prop (u.prop.mul_left (B ^ 2))
      change ((models i).dim : ℝ) * (laplaceEigenvalue (I := I) (models i)) ^ (1 : ℝ) *
          ((models i).fourierOp (TauCeti.peterWeylMultiplier h _ u.val)).hilbertSchmidtNorm ^ 2 ≤ _
      rw [TauCeti.fourierOp_peterWeylMultiplier]
      have hsmul : scalarSymbol models w i ∘L (models i).fourierOp u.val =
          (w i : ℂ) • (models i).fourierOp u.val := rfl
      rw [hsmul, ContinuousLinearMap.hilbertSchmidtNorm_smul, Complex.norm_real, Real.norm_eq_abs]
      have hsq : |w i| ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hw i) 2
      calc ((models i).dim : ℝ) * (laplaceEigenvalue (I := I) (models i)) ^ (1 : ℝ) *
            (|w i| * ((models i).fourierOp u.val).hilbertSchmidtNorm) ^ 2
          = |w i| ^ 2 * (((models i).dim : ℝ) * (laplaceEigenvalue (I := I) (models i)) ^ (1 : ℝ) *
              ((models i).fourierOp u.val).hilbertSchmidtNorm ^ 2) := by ring
        _ ≤ B ^ 2 * (((models i).dim : ℝ) * (laplaceEigenvalue (I := I) (models i)) ^ (1 : ℝ) *
              ((models i).fourierOp u.val).hilbertSchmidtNorm ^ 2) :=
            mul_le_mul_of_nonneg_right hsq (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
              (Real.rpow_nonneg (laplaceEigenvalue_nonneg hbi _) _)) (sq_nonneg _))
    exact (sq_le_sq₀ (spectralHomogeneousNorm_nonneg _ _ _ _)
      (mul_nonneg hB (spectralHomogeneousNorm_nonneg _ _ _ _))).mp hhom_sq

private lemma tendsto_scalar_multiplier_sobolev1 (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (u : SpectralSobolevH hbi models 1)
    {α : Type*} {l : Filter α}
    (w : α → ι → ℝ) (w₀ : ι → ℝ) {B : ℝ} (_hB : 0 ≤ B)
    (hw : ∀ a i, |w a i| ≤ B) (hw₀ : ∀ i, |w₀ i| ≤ B)
    (hpt : ∀ i : ι, Tendsto (fun a ↦ w a i) l (𝓝 (w₀ i))) :
    Tendsto (fun a ↦ liftScalarMultiplierSobolev hbi h 1 (hw a) u) l
      (𝓝 (liftScalarMultiplierSobolev hbi h 1 hw₀ u)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let hw_sub : ∀ (a : α) (i : ι), |w a i - w₀ i| ≤ 2 * B := fun a i ↦
    (abs_sub (w a i) (w₀ i)).trans (by linarith [hw a i, hw₀ i])
  have hdiff_eq : ∀ a : α,
      liftScalarMultiplierSobolev hbi h 1 (hw a) u - liftScalarMultiplierSobolev hbi h 1 hw₀ u =
        liftScalarMultiplierSobolev hbi h 1
          (w := fun i ↦ w a i - w₀ i) (B := 2 * B) (hw_sub a) u := by
    intro a
    apply SpectralSobolevH.ext
    refine TauCeti.eq_of_fourierOp_eq_l2 h fun i ↦ ?_
    have hsub : (liftScalarMultiplierSobolev hbi h 1 (hw a) u -
        liftScalarMultiplierSobolev hbi h 1 hw₀ u).val =
      (liftScalarMultiplierSobolev hbi h 1 (hw a) u).val -
        (liftScalarMultiplierSobolev hbi h 1 hw₀ u).val := rfl
    rw [hsub, (models i).fourierOp_congr_ae (Lp.coeFn_sub _ _),
      (models i).fourierOp_sub ((Lp.memLp _).integrable one_le_two)
        ((Lp.memLp _).integrable one_le_two)]
    simp only [liftScalarMultiplierSobolev, TauCeti.fourierOp_peterWeylMultiplier]
    ext v
    simp only [scalarSymbol, sub_apply, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.id_apply, Complex.ofReal_sub, sub_smul]
  simp_rw [hdiff_eq]
  have h_dom₀ : Summable fun i : ι ↦ (2 * B) ^ 2 *
      (((models i).dim : ℝ) * ((models i).fourierOp u.val).hilbertSchmidtNorm ^ 2) :=
    (TauCeti.summable_hilbertSchmidtNorm_sq_fourierOp h u.val).mul_left ((2 * B) ^ 2)
  have h_dom₁ : Summable fun i : ι ↦ (2 * B) ^ 2 *
      (((models i).dim : ℝ) * (laplaceEigenvalue (I := I) (models i)) ^ (1 : ℝ) *
        ((models i).fourierOp u.val).hilbertSchmidtNorm ^ 2) :=
    u.prop.mul_left ((2 * B) ^ 2)
  have h_tend₀ : Tendsto (fun a : α ↦
      ∑' i : ι, ((models i).dim : ℝ) *
        ((models i).fourierOp (liftScalarMultiplierSobolev hbi h 1
          (w := fun j ↦ w a j - w₀ j) (B := 2 * B) (hw_sub a) u).val).hilbertSchmidtNorm ^ 2)
      l (𝓝 0) := by
    have hzero₀ : (0 : ℝ) = ∑' _ : ι, (0 : ℝ) := (tsum_zero (α := ℝ) (β := ι)).symm
    rw [hzero₀]
    refine tendsto_tsum_of_dominated_convergence h_dom₀
      (fun i ↦ ?_) (Eventually.of_forall fun a i ↦ ?_)
    · have hterm : (fun a : α ↦ ((models i).dim : ℝ) *
          ((models i).fourierOp (liftScalarMultiplierSobolev hbi h 1
            (w := fun j ↦ w a j - w₀ j) (B := 2 * B) (hw_sub a) u).val).hilbertSchmidtNorm ^ 2) =
          fun a : α ↦ |w a i - w₀ i| ^ 2 *
            (((models i).dim : ℝ) * ((models i).fourierOp u.val).hilbertSchmidtNorm ^ 2) := by
        ext a
        dsimp only [liftScalarMultiplierSobolev]
        rw [TauCeti.fourierOp_peterWeylMultiplier]
        have hsmul : scalarSymbol models (fun j ↦ w a j - w₀ j) i ∘L
            (models i).fourierOp u.val =
            ((w a i - w₀ i : ℝ) : ℂ) • (models i).fourierOp u.val := rfl
        rw [hsmul, ContinuousLinearMap.hilbertSchmidtNorm_smul, Complex.norm_real,
          Real.norm_eq_abs]
        ring
      rw [hterm, ← zero_mul (((models i).dim : ℝ) *
        ((models i).fourierOp u.val).hilbertSchmidtNorm ^ 2)]
      refine Tendsto.mul ?_ tendsto_const_nhds
      have hsub0 : Tendsto (fun a : α ↦ |w a i - w₀ i|) l (𝓝 0) := by
        simpa [Real.dist_eq] using (tendsto_iff_dist_tendsto_zero.mp (hpt i))
      simpa using hsub0.pow 2
    · rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))]
      dsimp only [liftScalarMultiplierSobolev]
      rw [TauCeti.fourierOp_peterWeylMultiplier]
      have hsmul : scalarSymbol models (fun j ↦ w a j - w₀ j) i ∘L
          (models i).fourierOp u.val =
          ((w a i - w₀ i : ℝ) : ℂ) • (models i).fourierOp u.val := rfl
      rw [hsmul, ContinuousLinearMap.hilbertSchmidtNorm_smul, Complex.norm_real,
        Real.norm_eq_abs]
      have hsq : |w a i - w₀ i| ^ 2 ≤ (2 * B) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hw_sub a i) 2
      calc ((models i).dim : ℝ) *
            (|w a i - w₀ i| * ((models i).fourierOp u.val).hilbertSchmidtNorm) ^ 2
          = |w a i - w₀ i| ^ 2 *
              (((models i).dim : ℝ) * ((models i).fourierOp u.val).hilbertSchmidtNorm ^ 2) := by
            ring
        _ ≤ (2 * B) ^ 2 *
              (((models i).dim : ℝ) * ((models i).fourierOp u.val).hilbertSchmidtNorm ^ 2) :=
            mul_le_mul_of_nonneg_right hsq (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  have h_tend₁ : Tendsto (fun a : α ↦
      ∑' i : ι, ((models i).dim : ℝ) * (laplaceEigenvalue (I := I) (models i)) ^ (1 : ℝ) *
        ((models i).fourierOp (liftScalarMultiplierSobolev hbi h 1
          (w := fun j ↦ w a j - w₀ j) (B := 2 * B) (hw_sub a) u).val).hilbertSchmidtNorm ^ 2)
      l (𝓝 0) := by
    have hzero₁ : (0 : ℝ) = ∑' _ : ι, (0 : ℝ) := (tsum_zero (α := ℝ) (β := ι)).symm
    rw [hzero₁]
    refine tendsto_tsum_of_dominated_convergence h_dom₁
      (fun i ↦ ?_) (Eventually.of_forall fun a i ↦ ?_)
    · have hterm : (fun a : α ↦ ((models i).dim : ℝ) *
          (laplaceEigenvalue (I := I) (models i)) ^ (1 : ℝ) *
          ((models i).fourierOp (liftScalarMultiplierSobolev hbi h 1
            (w := fun j ↦ w a j - w₀ j) (B := 2 * B) (hw_sub a) u).val).hilbertSchmidtNorm ^ 2) =
          fun a : α ↦ |w a i - w₀ i| ^ 2 *
            (((models i).dim : ℝ) * (laplaceEigenvalue (I := I) (models i)) ^ (1 : ℝ) *
              ((models i).fourierOp u.val).hilbertSchmidtNorm ^ 2) := by
        ext a
        dsimp only [liftScalarMultiplierSobolev]
        rw [TauCeti.fourierOp_peterWeylMultiplier]
        have hsmul : scalarSymbol models (fun j ↦ w a j - w₀ j) i ∘L
            (models i).fourierOp u.val =
            ((w a i - w₀ i : ℝ) : ℂ) • (models i).fourierOp u.val := rfl
        rw [hsmul, ContinuousLinearMap.hilbertSchmidtNorm_smul, Complex.norm_real,
          Real.norm_eq_abs]
        ring
      rw [hterm, ← zero_mul (((models i).dim : ℝ) *
        (laplaceEigenvalue (I := I) (models i)) ^ (1 : ℝ) *
        ((models i).fourierOp u.val).hilbertSchmidtNorm ^ 2)]
      refine Tendsto.mul ?_ tendsto_const_nhds
      have hsub0 : Tendsto (fun a : α ↦ |w a i - w₀ i|) l (𝓝 0) := by
        simpa [Real.dist_eq] using (tendsto_iff_dist_tendsto_zero.mp (hpt i))
      simpa using hsub0.pow 2
    · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (Real.rpow_nonneg (laplaceEigenvalue_nonneg hbi _) _)) (sq_nonneg _))]
      dsimp only [liftScalarMultiplierSobolev]
      rw [TauCeti.fourierOp_peterWeylMultiplier]
      have hsmul : scalarSymbol models (fun j ↦ w a j - w₀ j) i ∘L
          (models i).fourierOp u.val =
          ((w a i - w₀ i : ℝ) : ℂ) • (models i).fourierOp u.val := rfl
      rw [hsmul, ContinuousLinearMap.hilbertSchmidtNorm_smul, Complex.norm_real,
        Real.norm_eq_abs]
      have hsq : |w a i - w₀ i| ^ 2 ≤ (2 * B) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hw_sub a i) 2
      calc ((models i).dim : ℝ) * (laplaceEigenvalue (I := I) (models i)) ^ (1 : ℝ) *
            (|w a i - w₀ i| * ((models i).fourierOp u.val).hilbertSchmidtNorm) ^ 2
          = |w a i - w₀ i| ^ 2 *
              (((models i).dim : ℝ) * (laplaceEigenvalue (I := I) (models i)) ^ (1 : ℝ) *
                ((models i).fourierOp u.val).hilbertSchmidtNorm ^ 2) := by ring
        _ ≤ (2 * B) ^ 2 *
              (((models i).dim : ℝ) * (laplaceEigenvalue (I := I) (models i)) ^ (1 : ℝ) *
                ((models i).fourierOp u.val).hilbertSchmidtNorm ^ 2) :=
            mul_le_mul_of_nonneg_right hsq (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
              (Real.rpow_nonneg (laplaceEigenvalue_nonneg hbi _) _)) (sq_nonneg _))
  have hnorm_rw : ∀ a : α,
      ‖liftScalarMultiplierSobolev hbi h 1 (w := fun j ↦ w a j - w₀ j) (B := 2 * B) (hw_sub a) u‖ =
        Real.sqrt (∑' i : ι, ((models i).dim : ℝ) *
          ((models i).fourierOp (liftScalarMultiplierSobolev hbi h 1
            (w := fun j ↦ w a j - w₀ j) (B := 2 * B) (hw_sub a) u).val).hilbertSchmidtNorm ^ 2) +
        Real.sqrt (∑' i : ι, ((models i).dim : ℝ) *
          (laplaceEigenvalue (I := I) (models i)) ^ (1 : ℝ) *
          ((models i).fourierOp (liftScalarMultiplierSobolev hbi h 1
            (w := fun j ↦ w a j - w₀ j) (B := 2 * B)
            (hw_sub a) u).val).hilbertSchmidtNorm ^ 2) := by
    intro a
    rw [SpectralSobolevH.norm_def, spectralSobolevNorm_def, spectralHomogeneousNorm_def]
    congr 1
    rw [TauCeti.tsum_hilbertSchmidtNorm_sq_fourierOp h, Real.sqrt_sq (norm_nonneg _)]
  simp_rw [hnorm_rw]
  have hsqrt₀ : Tendsto (fun a : α ↦ Real.sqrt (∑' i : ι, ((models i).dim : ℝ) *
      ((models i).fourierOp (liftScalarMultiplierSobolev hbi h 1
        (w := fun j ↦ w a j - w₀ j) (B := 2 * B) (hw_sub a) u).val).hilbertSchmidtNorm ^ 2))
      l (𝓝 0) := by
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp h_tend₀
  have hsqrt₁ : Tendsto (fun a : α ↦ Real.sqrt (∑' i : ι, ((models i).dim : ℝ) *
      (laplaceEigenvalue (I := I) (models i)) ^ (1 : ℝ) *
      ((models i).fourierOp (liftScalarMultiplierSobolev hbi h 1
        (w := fun j ↦ w a j - w₀ j) (B := 2 * B) (hw_sub a) u).val).hilbertSchmidtNorm ^ 2))
      l (𝓝 0) := by
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp h_tend₁
  rw [← zero_add (0 : ℝ)]
  exact hsqrt₀.add hsqrt₁

private lemma slope_kernelZero_le {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hne : s ≠ t)
    (lamSq : ℝ) (hlam : 0 ≤ lamSq) :
    |(kernelZero s lamSq - kernelZero t lamSq) / (s - t)| ≤ 2 := by
  have hdiff : Differentiable ℝ (fun τ ↦ kernelZero τ lamSq) := fun τ ↦
    (hasDerivAt_kernelZero τ lamSq).differentiableAt
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope (fun τ ↦ kernelZero τ lamSq)
      (fun τ ↦ derivKernelZero τ lamSq) hlt hdiff.continuous.continuousOn
      (fun τ _ ↦ hasDerivAt_kernelZero τ lamSq)
    have hslope : (kernelZero s lamSq - kernelZero t lamSq) / (s - t) =
        (kernelZero t lamSq - kernelZero s lamSq) / (t - s) := by
      rw [← neg_sub t s, ← neg_sub (kernelZero t lamSq), neg_div_neg_eq]
    rw [hslope, ← hc]
    exact abs_derivKernelZero_le_two (le_trans hs hc_mem.1.le) hlam
  · exact absurd rfl hne
  · obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope (fun τ ↦ kernelZero τ lamSq)
      (fun τ ↦ derivKernelZero τ lamSq) hgt hdiff.continuous.continuousOn
      (fun τ _ ↦ hasDerivAt_kernelZero τ lamSq)
    rw [← hc]
    exact abs_derivKernelZero_le_two (le_trans ht hc_mem.1.le) hlam

private lemma slope_kernelOne_le {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hne : s ≠ t)
    (lamSq : ℝ) (hlam : 0 ≤ lamSq) :
    |(kernelOne s lamSq - kernelOne t lamSq) / (s - t)| ≤ 2 := by
  have hdiff : Differentiable ℝ (fun τ ↦ kernelOne τ lamSq) := fun τ ↦
    (hasDerivAt_kernelOne τ lamSq).differentiableAt
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope (fun τ ↦ kernelOne τ lamSq)
      (fun τ ↦ derivKernelOne τ lamSq) hlt hdiff.continuous.continuousOn
      (fun τ _ ↦ hasDerivAt_kernelOne τ lamSq)
    have hslope : (kernelOne s lamSq - kernelOne t lamSq) / (s - t) =
        (kernelOne t lamSq - kernelOne s lamSq) / (t - s) := by
      rw [← neg_sub t s, ← neg_sub (kernelOne t lamSq), neg_div_neg_eq]
    rw [hslope, ← hc]
    exact abs_derivKernelOne_le_two (le_trans hs hc_mem.1.le) hlam
  · exact absurd rfl hne
  · obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope (fun τ ↦ kernelOne τ lamSq)
      (fun τ ↦ derivKernelOne τ lamSq) hgt hdiff.continuous.continuousOn
      (fun τ _ ↦ hasDerivAt_kernelOne τ lamSq)
    rw [← hc]
    exact abs_derivKernelOne_le_two (le_trans ht hc_mem.1.le) hlam

/-- Time differentiability of `homogeneousWaveSol` on `[0, ∞)` in $H_{\mathcal{L}}^1(G)$:
for every $t \ge 0$, `s ↦ homogeneousWaveSol hbi h u₀ u₁ (max s 0)` has derivative
`homogeneousWaveDeriv hbi h u₀ u₁ t ht` within `[0, ∞)` at $t$. -/
theorem hasDerivWithinAt_homogeneousWaveSol (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (u₀ u₁ : SpectralSobolevH hbi models 1) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s : ℝ ↦ homogeneousWaveSol hbi h u₀ u₁ (max s 0) (le_max_right s 0))
      (homogeneousWaveDeriv hbi h u₀ u₁ t ht) (Set.Ici (0 : ℝ)) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have h0_eq : homogeneousWaveSol hbi h u₀ u₁ (max t 0) (le_max_right t 0) =
      homogeneousWaveSol hbi h u₀ u₁ t ht := by
    congr 1
    exact max_eq_left ht
  let domSet : Set ℝ := Set.Ici (0 : ℝ) \ ({t} : Set ℝ)
  let w₀_fn : domSet → ι → ℝ := fun s i ↦
    (kernelZero (max s.1 0) (laplaceEigenvalue (I := I) (models i)) -
      kernelZero t (laplaceEigenvalue (I := I) (models i))) / (s.1 - t)
  let w₁_fn : domSet → ι → ℝ := fun s i ↦
    (kernelOne (max s.1 0) (laplaceEigenvalue (I := I) (models i)) -
      kernelOne t (laplaceEigenvalue (I := I) (models i))) / (s.1 - t)
  have hw₀_bdd : ∀ s : domSet, ∀ i : ι, |w₀_fn s i| ≤ 2 := by
    intro s i
    have hs0 : 0 ≤ s.1 := s.2.1
    have hsne : s.1 ≠ t := s.2.2
    simpa [w₀_fn, max_eq_left hs0] using
      slope_kernelZero_le ht hs0 hsne (laplaceEigenvalue (I := I) (models i))
        (laplaceEigenvalue_nonneg hbi (models i))
  have hw₁_bdd : ∀ s : domSet, ∀ i : ι, |w₁_fn s i| ≤ 2 := by
    intro s i
    have hs0 : 0 ≤ s.1 := s.2.1
    have hsne : s.1 ≠ t := s.2.2
    simpa [w₁_fn, max_eq_left hs0] using
      slope_kernelOne_le ht hs0 hsne (laplaceEigenvalue (I := I) (models i))
        (laplaceEigenvalue_nonneg hbi (models i))
  have hslope_eq : slope (fun s : ℝ ↦
      homogeneousWaveSol hbi h u₀ u₁ (max s 0) (le_max_right s 0)) t ∘ Subtype.val =
      fun s : domSet ↦
        liftScalarMultiplierSobolev hbi h 1 (hw₀_bdd s) u₀ +
          liftScalarMultiplierSobolev hbi h 1 (hw₁_bdd s) u₁ := by
    funext s
    dsimp only [Function.comp_apply]
    rw [slope_def_module, h0_eq]
    apply SpectralSobolevH.ext
    refine TauCeti.eq_of_fourierOp_eq_l2 h fun i ↦ ?_
    have hval : (((s.1 - t)⁻¹ •
        (homogeneousWaveSol hbi h u₀ u₁ (max s.1 0) (le_max_right s.1 0) -
          homogeneousWaveSol hbi h u₀ u₁ t ht))).val =
        ((s.1 - t)⁻¹ : ℝ) •
          ((homogeneousWaveSol hbi h u₀ u₁ (max s.1 0) (le_max_right s.1 0)).val -
            (homogeneousWaveSol hbi h u₀ u₁ t ht).val) := rfl
    rw [hval, ← IsScalarTower.algebraMap_smul ℂ (s.1 - t)⁻¹,
      (models i).fourierOp_congr_ae (Lp.coeFn_smul _ _),
      (models i).fourierOp_smul, (models i).fourierOp_congr_ae (Lp.coeFn_sub _ _),
      (models i).fourierOp_sub ((Lp.memLp _).integrable one_le_two)
        ((Lp.memLp _).integrable one_le_two),
      fourierOp_homogeneousWaveSol, fourierOp_homogeneousWaveSol]
    have hrhs : (models i).fourierOp
        (liftScalarMultiplierSobolev hbi h 1 (hw₀_bdd s) u₀ +
          liftScalarMultiplierSobolev hbi h 1 (hw₁_bdd s) u₁).val =
        (w₀_fn s i : ℂ) • (models i).fourierOp u₀.val +
          (w₁_fn s i : ℂ) • (models i).fourierOp u₁.val := by
      have hrv : (liftScalarMultiplierSobolev hbi h 1 (hw₀_bdd s) u₀ +
          liftScalarMultiplierSobolev hbi h 1 (hw₁_bdd s) u₁).val =
          (liftScalarMultiplierSobolev hbi h 1 (hw₀_bdd s) u₀).val +
            (liftScalarMultiplierSobolev hbi h 1 (hw₁_bdd s) u₁).val := rfl
      rw [hrv, (models i).fourierOp_congr_ae (Lp.coeFn_add _ _),
        (models i).fourierOp_add ((Lp.memLp _).integrable one_le_two)
          ((Lp.memLp _).integrable one_le_two)]
      simp only [liftScalarMultiplierSobolev, TauCeti.fourierOp_peterWeylMultiplier]
      ext v
      simp only [scalarSymbol, add_apply, ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply]
    rw [hrhs]
    ext v
    dsimp only [w₀_fn, w₁_fn]
    simp only [smul_apply, neg_apply, add_apply, PiLp.smul_apply, PiLp.neg_apply,
      PiLp.add_apply, smul_eq_mul, sub_eq_add_neg, div_eq_mul_inv,
      Complex.coe_algebraMap, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul]
    ring
  have hsub_tend : Tendsto (slope (fun s : ℝ ↦
      homogeneousWaveSol hbi h u₀ u₁ (max s 0) (le_max_right s 0)) t ∘
        (Subtype.val : domSet → ℝ))
      (comap (Subtype.val : domSet → ℝ) (𝓝[domSet] t))
      (𝓝 (homogeneousWaveDeriv hbi h u₀ u₁ t ht)) := by
    rw [hslope_eq]
    have hpt₀ : ∀ i : ι, Tendsto (fun s : domSet ↦ w₀_fn s i)
        (comap Subtype.val (𝓝[domSet] t))
        (𝓝 (derivKernelZero t (laplaceEigenvalue (I := I) (models i)))) := by
      intro i
      have hdw : HasDerivWithinAt (fun τ : ℝ ↦ kernelZero (max τ 0)
          (laplaceEigenvalue (I := I) (models i)))
          (derivKernelZero t (laplaceEigenvalue (I := I) (models i))) (Set.Ici (0 : ℝ)) t := by
        refine (hasDerivAt_kernelZero t _).hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ ht
        filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 ≤ τ)
        rw [max_eq_left hτ]
      rw [hasDerivWithinAt_iff_tendsto_slope] at hdw
      have hdw' := hdw.comp (tendsto_comap (f := (Subtype.val : domSet → ℝ)))
      simpa [domSet, w₀_fn, Function.comp_def, slope_def_field, div_eq_inv_mul, mul_comm,
        max_eq_left ht] using hdw'
    have hpt₁ : ∀ i : ι, Tendsto (fun s : domSet ↦ w₁_fn s i)
        (comap Subtype.val (𝓝[domSet] t))
        (𝓝 (derivKernelOne t (laplaceEigenvalue (I := I) (models i)))) := by
      intro i
      have hdw : HasDerivWithinAt (fun τ : ℝ ↦ kernelOne (max τ 0)
          (laplaceEigenvalue (I := I) (models i)))
          (derivKernelOne t (laplaceEigenvalue (I := I) (models i))) (Set.Ici (0 : ℝ)) t := by
        refine (hasDerivAt_kernelOne t _).hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ ht
        filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 ≤ τ)
        rw [max_eq_left hτ]
      rw [hasDerivWithinAt_iff_tendsto_slope] at hdw
      have hdw' := hdw.comp (tendsto_comap (f := (Subtype.val : domSet → ℝ)))
      simpa [domSet, w₁_fn, Function.comp_def, slope_def_field, div_eq_inv_mul, mul_comm,
        max_eq_left ht] using hdw'
    exact (tendsto_scalar_multiplier_sobolev1 hbi h u₀ w₀_fn
        (fun i ↦ derivKernelZero t (laplaceEigenvalue (I := I) (models i)))
        (by norm_num) hw₀_bdd
        (fun i ↦ abs_derivKernelZero_le_two ht (laplaceEigenvalue_nonneg hbi _)) hpt₀).add
      (tendsto_scalar_multiplier_sobolev1 hbi h u₁ w₁_fn
        (fun i ↦ derivKernelOne t (laplaceEigenvalue (I := I) (models i)))
        (by norm_num) hw₁_bdd
        (fun i ↦ abs_derivKernelOne_le_two ht (laplaceEigenvalue_nonneg hbi _)) hpt₁)
  have hmap : Filter.map (Subtype.val : domSet → ℝ)
      (comap (Subtype.val : domSet → ℝ) (𝓝[domSet] t)) = 𝓝[domSet] t := by
    rw [Filter.map_comap, Subtype.range_val]
    exact inf_of_le_left (le_principal_iff.mpr self_mem_nhdsWithin)
  rw [← hmap]
  exact Filter.tendsto_map'_iff.mpr hsub_tend

/-- Continuity of `t ↦ homogeneousWaveDeriv hbi h u₀ u₁ (max t 0)` on `[0, ∞)` in
$H_{\mathcal{L}}^1(G)$. -/
theorem continuousWithinAt_homogeneousWaveDeriv (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (u₀ u₁ : SpectralSobolevH hbi models 1) (t : ℝ) (ht : 0 ≤ t) :
    ContinuousWithinAt (fun s : ℝ ↦ homogeneousWaveDeriv hbi h u₀ u₁ (max s 0) (le_max_right s 0))
      (Set.Ici 0) t := by
  have h0_eq : homogeneousWaveDeriv hbi h u₀ u₁ (max t 0) (le_max_right t 0) =
      homogeneousWaveDeriv hbi h u₀ u₁ t ht := by
    apply SpectralSobolevH.ext
    refine TauCeti.eq_of_fourierOp_eq_l2 h fun i ↦ ?_
    simp [homogeneousWaveDeriv, liftScalarMultiplierSobolev, max_eq_left ht]
  have hcont_unfolded : ContinuousWithinAt (fun s : ℝ ↦
      liftScalarMultiplierSobolev hbi h 1
        (fun i ↦ abs_derivKernelZero_le_two (le_max_right s 0)
          (laplaceEigenvalue_nonneg hbi (models i))) u₀ +
      liftScalarMultiplierSobolev hbi h 1
        (fun i ↦ abs_derivKernelOne_le_two (le_max_right s 0)
          (laplaceEigenvalue_nonneg hbi (models i))) u₁) (Set.Ici 0) t := by
    refine ContinuousWithinAt.add ?_ ?_
    · refine tendsto_scalar_multiplier_sobolev1 hbi h u₀
        (fun s i ↦ derivKernelZero (max s 0) (laplaceEigenvalue (I := I) (models i)))
        (fun i ↦ derivKernelZero (max t 0) (laplaceEigenvalue (I := I) (models i)))
        (by norm_num)
        (fun s i ↦ abs_derivKernelZero_le_two (le_max_right s 0) (laplaceEigenvalue_nonneg hbi _))
        (fun i ↦ abs_derivKernelZero_le_two (le_max_right t 0) (laplaceEigenvalue_nonneg hbi _))
        (fun i ↦ ?_)
      have hc : ContinuousWithinAt
          (fun s : ℝ ↦ derivKernelZero s (laplaceEigenvalue (I := I) (models i)))
          (Set.Ici 0) t :=
        (hasDerivAt_derivKernelZero t _).continuousAt.continuousWithinAt
      refine hc.congr_of_eventuallyEq_of_mem ?_ ht
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 ≤ s)
      rw [max_eq_left hs]
    · refine tendsto_scalar_multiplier_sobolev1 hbi h u₁
        (fun s i ↦ derivKernelOne (max s 0) (laplaceEigenvalue (I := I) (models i)))
        (fun i ↦ derivKernelOne (max t 0) (laplaceEigenvalue (I := I) (models i)))
        (by norm_num)
        (fun s i ↦ abs_derivKernelOne_le_two (le_max_right s 0) (laplaceEigenvalue_nonneg hbi _))
        (fun i ↦ abs_derivKernelOne_le_two (le_max_right t 0) (laplaceEigenvalue_nonneg hbi _))
        (fun i ↦ ?_)
      have hc : ContinuousWithinAt
          (fun s : ℝ ↦ derivKernelOne s (laplaceEigenvalue (I := I) (models i)))
          (Set.Ici 0) t :=
        (hasDerivAt_derivKernelOne t _).continuousAt.continuousWithinAt
      refine hc.congr_of_eventuallyEq_of_mem ?_ ht
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 ≤ s)
      rw [max_eq_left hs]
  exact hcont_unfolded

end WavePropagators


end Papers.arxiv_2207_06645
