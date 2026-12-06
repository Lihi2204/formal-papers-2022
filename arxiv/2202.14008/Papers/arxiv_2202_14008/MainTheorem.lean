module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Pinamonti, Simone Verzellesi, and Changyou Wang, "The Aronsson Equation for Absolute
Minimizers of Supremal Functionals in Carnot-Carathéodory Spaces", arXiv:2202.14008,
https://arxiv.org/abs/2202.14008 (DOI: https://doi.org/10.1112/blms.12773). Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2202_14008.Step4Transform

import PaperLib.Analysis.ODE.PeanoDissipative
import Papers.arxiv_2202_14008.HorizontalCurveDiff
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Derivation of the Aronsson Equation for Absolute Minimizers

Formalizes Step 5, Step 1, and Theorem 3.1 of Pinamonti, Verzellesi, and Wang
(`arXiv:2202.14008`, Section 3, lines 704–931): any absolute minimizer `u ∈ W^{1,∞}_X(U)` of the
supremal functional `F(u, V) = ‖f(x, u(x), Xu(x))‖_{L^∞(V)}` associated with a `C²` family of
vector fields `X = (X₁, ..., X_m)` satisfying `(X1)` and `(X2)` and a `C²` nonnegative Hamiltonian
`f(x, s, p)` quasiconvex in `p` (`(f1)` and `(f2)`) is a viscosity solution to the Aronsson
equation `A_f[u] = 0` on `U`.

## Main declarations

- **Cutoff extension on balls**: `exists_cutoff_extension_ball`.
- **Step 5 ODE trajectory contradiction**: `not_viscositySubsolution_at_zero`.
- **Translation and reflection reductions**: `isViscositySubsolution_of_isAbsoluteMinimizer`,
  `isViscositySupersolution_of_isAbsoluteMinimizer`.
- **Main theorem (Theorem 3.1)**: `main_theorem`.

## Source correspondence

- Section 3, Theorem 3.1 (lines 706–709): `main_theorem`.
- Section 3, Step 1 (lines 712–718): reduction to viscosity subsolution at `x₀ = 0` and
  reflection symmetry for supersolutions.
- Section 3, Step 5 (lines 863–930): ODE family `\eqref{ode}` via Peano's theorem, horizontal
  differentiation along `γ_ε`, exit-time contradiction `γ_ε(t₀) ∈ N_ε \ B_{\sqrt{ε/μ}}(0)`.

## Formalization notes

- In Section 3, Step 1 (line 713) and Section 2.4 (line 691), the viscosity supersolution half
  requires testing `-u` against the reflected Hamiltonian `reflectHamiltonian f`
  (`(x, s, p) ↦ f(x, -s, -p)`), proved via `IsAbsoluteMinimizer.neg_reflect` and
  `isViscositySupersolution_iff_neg_subsolution_reflect`.
-/

@[expose] public section

open scoped ContDiff ENNReal InnerProductSpace Matrix NNReal Topology
open MeasureTheory Metric Set Filter

namespace Papers.arxiv_2202_14008

/-! ### 1. Smooth Cutoff Extension of Local `W^{1,∞}_X` Functions -/

section CutoffExtension

variable {m n : ℕ} {X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
variable {U : Set (EuclideanSpace ℝ (Fin n))}

private lemma continuousOn_sum_univ {α E : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {ι : Type*} [Fintype ι]
    {f : ι → α → E} {s : Set α} (hf : ∀ i, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i : ι, f i x) s := by
  classical
  have hgen : ∀ S : Finset ι, ContinuousOn (fun x ↦ ∑ i ∈ S, f i x) s := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | @insert a S ha ih =>
      have heq : (fun x ↦ ∑ i ∈ insert a S, f i x) = fun x ↦ f a x + ∑ i ∈ S, f i x := by
        ext x; simp [Finset.sum_insert ha]
      rw [heq]
      exact (hf a).add ih
  exact hgen Finset.univ

private lemma horizDiv_smul_cutoff (hU : IsOpen U) (hX : ∀ j, ContDiffOn ℝ 1 (X j) U)
    {η : EuclideanSpace ℝ (Fin n) → ℝ} (hη : ContDiff ℝ 1 η)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hφ : ContDiff ℝ 1 φ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    horizDiv X (fun z ↦ η z • φ z) x =
      η x * horizDiv X φ x + ⟪classicalXGrad X η x, φ x⟫_ℝ := by
  have hη_at : DifferentiableAt ℝ η x := (hη.differentiable (by simp)) x
  have hφ_at : DifferentiableAt ℝ φ x := (hφ.differentiable (by simp)) x
  rw [horizDiv_def, horizDiv_def, PiLp.inner_apply]
  have hterm : ∀ i : Fin n,
      fderiv ℝ (fun y ↦ ∑ j : Fin m, (η y • φ y) j * X j y i) x (EuclideanSpace.single i 1) =
      η x * fderiv ℝ (fun y ↦ ∑ j : Fin m, φ y j * X j y i) x (EuclideanSpace.single i 1) +
        ∑ j : Fin m, fderiv ℝ η x (EuclideanSpace.single i 1) * (φ x j * X j x i) := fun i ↦ by
    have heq : (fun y ↦ ∑ j : Fin m, (η y • φ y) j * X j y i) =
        fun y ↦ η y * ∑ j : Fin m, φ y j * X j y i := by
      ext y; simp [Finset.mul_sum, mul_assoc]
    have hsum_d : DifferentiableAt ℝ (fun y ↦ ∑ j : Fin m, φ y j * X j y i) x := by
      refine DifferentiableAt.fun_sum fun j _ ↦ ?_
      have h1 : DifferentiableAt ℝ (fun y ↦ φ y j) x :=
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).differentiableAt.comp x hφ_at
      have h2 : DifferentiableAt ℝ (fun y ↦ X j y i) x :=
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).differentiableAt.comp x
          (((hX j).differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx))
      exact h1.mul h2
    rw [heq, fderiv_fun_mul hη_at hsum_d, add_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.mul_sum]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdecomp : X j x = ∑ i : Fin n, (X j x i) • EuclideanSpace.single i (1 : ℝ) := by
      ext k; simp [Pi.single_apply]
    rw [RCLike.inner_apply', conj_trivial, classicalXGrad_apply]
    conv_rhs => rw [hdecomp]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma integrableOn_ball_of_continuousOn_of_eq_zero_outside {r₀ : ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hKB : K ⊆ ball 0 r₀)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF_cont : ContinuousOn F (ball 0 r₀))
    (hF_zero : ∀ x ∉ K, F x = 0) :
    IntegrableOn F (ball 0 r₀) volume := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hF_cont.mono hKB)
  refine IntegrableOn.of_bound measure_ball_lt_top
    (hF_cont.aestronglyMeasurable measurableSet_ball) (max B 0) ?_
  rw [ae_restrict_iff' measurableSet_ball]
  refine Eventually.of_forall fun x _ ↦ ?_
  by_cases hxK : x ∈ K
  · exact (hB x hxK).trans (le_max_left _ _)
  · rw [hF_zero x hxK, norm_zero]; exact le_max_right _ _

/-- Extending a function `uBar ∈ C(ball 0 r₀) ∩ W^{1,∞}_X(ball 0 r₀)` to `U` by multiplying with
a smooth cutoff supported in `ball 0 r₀` and equal to `1` on `closedBall 0 (r₀ / 2)`. -/
theorem exists_cutoff_extension_ball (hU : IsOpen U) (hX1 : ∀ j, ContDiffOn ℝ 1 (X j) U)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hcl : closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀ ⊆ U)
    {uBar : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cont : ContinuousOn uBar (ball 0 r₀))
    {gBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hwg : HasWeakXGradOn X (ball 0 r₀) uBar gBar) (hmem : MemWX1p X (ball 0 r₀) ⊤ uBar) :
    ∃ (uExt : EuclideanSpace ℝ (Fin n) → ℝ)
      (gExt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)),
      ContinuousOn uExt U ∧
      HasWeakXGradOn X U uExt gExt ∧
      MemWX1pLoc X U ⊤ uExt ∧
      Set.EqOn uExt uBar (closedBall 0 (r₀ / 2)) ∧
      gExt =ᵐ[volume.restrict (ball 0 (r₀ / 2))] gBar := by
  classical
  have hB0_U : ball (0 : EuclideanSpace ℝ (Fin n)) r₀ ⊆ U := ball_subset_closedBall.trans hcl
  obtain ⟨χ, hχ_cd, _, hχ_one, hχ_cs, hχ_supp⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (r₀ / 2)).exists_contDiff_cutoff
      isOpen_ball (closedBall_subset_ball (half_lt_self hr₀))
  let uExt : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ if x ∈ ball 0 r₀ then χ x * uBar x else 0
  let gExt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) :=
    fun x ↦ if x ∈ ball 0 r₀ then χ x • gBar x + uBar x • classicalXGrad X χ x else 0
  have huExt_zero_out : ∀ x ∉ tsupport χ, uExt x = 0 := fun x hx ↦ by
    dsimp only [uExt]
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, ite_self]
  have hgExt_zero_out : ∀ x ∉ tsupport χ, gExt x = 0 := fun x hx ↦ by
    have hXχ0 : classicalXGrad X χ x = 0 := by
      have hev : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
      ext j; simp [classicalXGrad_apply, hev.fderiv_eq]
    dsimp only [gExt]
    rw [image_eq_zero_of_notMem_tsupport hx, zero_smul, hXχ0, smul_zero, add_zero, ite_self]
  have huExt_cont : ContinuousOn uExt U := by
    intro x hx
    by_cases hxB : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀
    · have hev : uExt =ᶠ[𝓝 x] fun y ↦ χ y * uBar y :=
        eventuallyEq_of_mem (isOpen_ball.mem_nhds hxB) fun y hy ↦ by
          dsimp only [uExt]; simp [hy]
      exact ((hχ_cd.continuous.continuousOn.mul hu_cont).continuousAt
        (isOpen_ball.mem_nhds hxB)).congr hev.symm |>.continuousWithinAt
    · have hx_supp : x ∉ tsupport χ := fun hm ↦ hxB (hχ_supp hm)
      have hev : uExt =ᶠ[𝓝 x] 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp hx_supp).mono fun y hy ↦ by
          dsimp only [uExt, Pi.zero_apply] at hy ⊢
          rw [hy, zero_mul, ite_self]
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
  have hχ_one_half : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (r₀ / 2), χ x = 1 :=
    fun x hx ↦ interior_subset (hχ_one hx)
  have huExt_eq_half : Set.EqOn uExt uBar (closedBall 0 (r₀ / 2)) := fun x hx ↦ by
    have hxB : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀ :=
      closedBall_subset_ball (half_lt_self hr₀) hx
    dsimp only [uExt]
    simp only [hxB, ↓reduceIte, hχ_one_half x hx, one_mul]
  have hXχ_cont : ContinuousOn (classicalXGrad X χ) (ball 0 r₀) := by
    have hcoord : ∀ j : Fin m, ContinuousOn (fun x ↦ classicalXGrad X χ x j) (ball 0 r₀) :=
      fun j ↦ by
        simpa [classicalXGrad_apply] using
          ((hχ_cd.continuous_fderiv (by simp)).continuousOn.clm_apply
            ((hX1 j).continuousOn.mono hB0_U))
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.continuous.comp_continuousOn
      (continuousOn_pi.mpr hcoord)
  obtain ⟨_, gBar', hw', hgBar'_top⟩ := hmem
  have hgBar_ae_eq : gBar' =ᵐ[volume.restrict (ball 0 r₀)] gBar :=
    hasWeakXGradOn_unique_ae isOpen_ball hw' hwg
  have hgBar_top : MemLp gBar ⊤ (volume.restrict (ball 0 r₀)) := hgBar'_top.ae_eq hgBar_ae_eq
  have htop_B : eLpNormEssSup gBar (volume.restrict (ball 0 r₀)) ≠ ⊤ := by
    rw [← eLpNorm_exponent_top hgBar_top.aestronglyMeasurable]; exact hgBar_top.eLpNorm_lt_top.ne
  let Lg : ℝ := (eLpNormEssSup gBar (volume.restrict (ball 0 r₀))).toReal
  have hLg0 : 0 ≤ Lg := ENNReal.toReal_nonneg
  have hgBar_ae_Lg : ∀ᵐ x ∂volume.restrict (ball 0 r₀), ‖gBar x‖ ≤ Lg := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup gBar (volume.restrict (ball 0 r₀))] with x hy
    rw [← ofReal_norm, ← ENNReal.ofReal_toReal htop_B] at hy
    exact (ENNReal.ofReal_le_ofReal_iff hLg0).mp hy
  obtain ⟨Bχ, hBχ⟩ := hχ_cs.exists_bound_of_continuousOn hχ_cd.continuous.continuousOn
  obtain ⟨Bu, hBu⟩ := hχ_cs.exists_bound_of_continuousOn (hu_cont.mono hχ_supp)
  obtain ⟨BXχ, hBXχ⟩ := hχ_cs.exists_bound_of_continuousOn (hXχ_cont.mono hχ_supp)
  let Mg : ℝ := max Bχ 0 * Lg + max Bu 0 * max BXχ 0
  have hgExt_top : MemLp gExt ⊤ (volume.restrict U) := by
    have hmeas : AEStronglyMeasurable gExt (volume.restrict U) := by
      have hind : gExt = (ball 0 r₀).indicator
          (fun x ↦ χ x • gBar x + uBar x • classicalXGrad X χ x) := by
        ext x; simp [gExt, Set.indicator]
      rw [hind, aestronglyMeasurable_indicator_iff measurableSet_ball,
        Measure.restrict_restrict measurableSet_ball, inter_eq_left.mpr hB0_U]
      exact (hχ_cd.continuous.aestronglyMeasurable.smul hwg.2.1.aestronglyMeasurable).add
        ((hu_cont.aestronglyMeasurable measurableSet_ball).smul
          (hXχ_cont.aestronglyMeasurable measurableSet_ball))
    refine memLp_top_of_bound hmeas Mg ?_
    rw [ae_restrict_iff' hU.measurableSet]
    have hae_B : ∀ᵐ x ∂volume, x ∈ ball 0 r₀ → ‖gBar x‖ ≤ Lg :=
      (ae_restrict_iff' measurableSet_ball).mp hgBar_ae_Lg
    filter_upwards [hae_B] with x hxB _
    by_cases hxK : x ∈ tsupport χ
    · have hx_ball : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀ := hχ_supp hxK
      dsimp only [gExt]
      simp only [hx_ball, ↓reduceIte]
      calc ‖χ x • gBar x + uBar x • classicalXGrad X χ x‖
          ≤ ‖χ x • gBar x‖ + ‖uBar x • classicalXGrad X χ x‖ := norm_add_le _ _
        _ = |χ x| * ‖gBar x‖ + |uBar x| * ‖classicalXGrad X χ x‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ max Bχ 0 * Lg + max Bu 0 * max BXχ 0 :=
            add_le_add
              (mul_le_mul ((hBχ x hxK).trans (le_max_left _ _)) (hxB hx_ball)
                (norm_nonneg _) (le_max_right _ _))
              (mul_le_mul ((hBu x hxK).trans (le_max_left _ _))
                ((hBXχ x hxK).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))
    · rw [hgExt_zero_out x hxK, norm_zero]
      dsimp [Mg]; positivity
  have hwg_ext : HasWeakXGradOn X U uExt gExt := by
    refine ⟨huExt_cont.locallyIntegrableOn hU.measurableSet, ?_, fun φ hφ_cd hφ_cs hφ_supp ↦ ?_⟩
    · rw [locallyIntegrableOn_iff hU.isLocallyClosed]
      intro K hKU hK_cpt
      have : IsFiniteMeasure (volume.restrict K) := ⟨by simp [hK_cpt.measure_lt_top]⟩
      exact ((hgExt_top.mono_measure (Measure.restrict_mono hKU le_rfl)).integrable le_top)
    · let ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) := fun z ↦ χ z • φ z
      have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := hχ_cd.smul hφ_cd
      have hψ_cs : HasCompactSupport ψ := hχ_cs.smul_right
      have hψ_supp : tsupport ψ ⊆ ball 0 r₀ := (tsupport_smul_subset_left _ _).trans hχ_supp
      have h_ibp := hwg.2.2 ψ hψ_cd hψ_cs hψ_supp
      have hdiv_cont : ∀ (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)),
          ContDiff ℝ 1 η → ContinuousOn (horizDiv X η) (ball 0 r₀) := fun η hη ↦ by
        have hdiv_fn : horizDiv X η = fun y ↦ ∑ i : Fin n,
            fderiv ℝ (fun z ↦ ∑ j : Fin m, η z j * X j z i) y (EuclideanSpace.single i 1) := by
          ext y; rw [horizDiv_def]
        rw [hdiv_fn]
        refine continuousOn_sum_univ fun i ↦ ?_
        have hsum_cd : ContDiffOn ℝ 1 (fun y ↦ ∑ j : Fin m, η y j * X j y i) (ball 0 r₀) := by
          refine ContDiffOn.sum fun j _ ↦ ?_
          have h1 : ContDiff ℝ 1 (fun y ↦ η y j) :=
            (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff.comp hη
          have h2 : ContDiffOn ℝ 1 (fun y ↦ X j y i) (ball 0 r₀) :=
            (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp_contDiffOn
              ((hX1 j).mono hB0_U)
          exact h1.contDiffOn.mul h2
        exact (hsum_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).clm_apply
          continuousOn_const
      have h_lhs_U : ∫ x in U, ⟪gExt x, φ x⟫_ℝ = ∫ x in ball 0 r₀, ⟪gExt x, φ x⟫_ℝ := by
        have h1 : ∫ x in U, ⟪gExt x, φ x⟫_ℝ = ∫ x, ⟪gExt x, φ x⟫_ℝ :=
          setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxU ↦ by
            have hxK : x ∉ tsupport χ := fun hm ↦ hxU (hB0_U (hχ_supp hm))
            simp [hgExt_zero_out x hxK]
        have h2 : ∫ x in ball 0 r₀, ⟪gExt x, φ x⟫_ℝ = ∫ x, ⟪gExt x, φ x⟫_ℝ :=
          setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxB ↦ by
            have hxK : x ∉ tsupport χ := fun hm ↦ hxB (hχ_supp hm)
            simp [hgExt_zero_out x hxK]
        rw [h1, h2]
      have h_rhs_U : ∫ x in U, uExt x * horizDiv X φ x =
          ∫ x in ball 0 r₀, uExt x * horizDiv X φ x := by
        have h1 : ∫ x in U, uExt x * horizDiv X φ x = ∫ x, uExt x * horizDiv X φ x :=
          setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxU ↦ by
            have hxK : x ∉ tsupport χ := fun hm ↦ hxU (hB0_U (hχ_supp hm))
            simp [huExt_zero_out x hxK]
        have h2 : ∫ x in ball 0 r₀, uExt x * horizDiv X φ x = ∫ x, uExt x * horizDiv X φ x :=
          setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxB ↦ by
            have hxK : x ∉ tsupport χ := fun hm ↦ hxB (hχ_supp hm)
            simp [huExt_zero_out x hxK]
        rw [h1, h2]
      obtain ⟨Bψ, hBψ⟩ := hψ_cs.exists_bound_of_continuous hψ_cd.continuous
      have hint_gψ : IntegrableOn (fun x ↦ ⟪gBar x, ψ x⟫_ℝ) (ball 0 r₀) volume := by
        refine IntegrableOn.of_bound measure_ball_lt_top
          (hwg.2.1.aestronglyMeasurable.inner hψ_cd.continuous.aestronglyMeasurable)
          (Lg * max Bψ 0) ?_
        filter_upwards [hgBar_ae_Lg] with x hxg
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul hxg ((hBψ x).trans (le_max_left _ _)) (norm_nonneg _) hLg0)
      have hint_uXχ : IntegrableOn (fun x ↦ uBar x * ⟪classicalXGrad X χ x, φ x⟫_ℝ)
          (ball 0 r₀) volume :=
        integrableOn_ball_of_continuousOn_of_eq_zero_outside hχ_cs hχ_supp
          (hu_cont.mul (hXχ_cont.inner hφ_cd.continuous.continuousOn))
          fun x hxK ↦ by
            have hev : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxK
            have hX0 : classicalXGrad X χ x = 0 := by
              ext j; simp [classicalXGrad_apply, hev.fderiv_eq]
            simp [hX0]
      have hint_χu_div : IntegrableOn (fun x ↦ (χ x * uBar x) * horizDiv X φ x)
          (ball 0 r₀) volume :=
        integrableOn_ball_of_continuousOn_of_eq_zero_outside hχ_cs hχ_supp
          ((hχ_cd.continuous.continuousOn.mul hu_cont).mul (hdiv_cont φ (hφ_cd.of_le (by simp))))
          fun x hxK ↦ by simp [image_eq_zero_of_notMem_tsupport hxK]
      have hint_u_divψ : IntegrableOn (fun x ↦ uBar x * horizDiv X ψ x) (ball 0 r₀) volume :=
        integrableOn_ball_of_continuousOn_of_eq_zero_outside hχ_cs hχ_supp
          (hu_cont.mul (hdiv_cont ψ (hψ_cd.of_le (by simp))))
          fun x hxK ↦ by
            have hxψ : x ∉ tsupport ψ := fun hm ↦ hxK ((tsupport_smul_subset_left _ _) hm)
            simp [horizDiv_eq_zero_of_notMem_tsupport X hxψ]
      have h_lhs_B : ∫ x in ball 0 r₀, ⟪gExt x, φ x⟫_ℝ =
          (∫ x in ball 0 r₀, ⟪gBar x, ψ x⟫_ℝ) +
            ∫ x in ball 0 r₀, uBar x * ⟪classicalXGrad X χ x, φ x⟫_ℝ := by
        rw [← integral_add hint_gψ hint_uXχ]
        refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
        dsimp only [gExt, ψ]
        simp only [hx, ↓reduceIte, inner_add_left, inner_smul_left, inner_smul_right,
          conj_trivial]
      have h_rhs_B : (∫ x in ball 0 r₀, uExt x * horizDiv X φ x) +
          ∫ x in ball 0 r₀, uBar x * ⟪classicalXGrad X χ x, φ x⟫_ℝ =
          ∫ x in ball 0 r₀, uBar x * horizDiv X ψ x := by
        have h_uExt_eq : ∫ x in ball 0 r₀, uExt x * horizDiv X φ x =
            ∫ x in ball 0 r₀, (χ x * uBar x) * horizDiv X φ x :=
          setIntegral_congr_fun measurableSet_ball fun x hx ↦ by
            dsimp only [uExt]; simp only [hx, ↓reduceIte]
        rw [h_uExt_eq, ← integral_add hint_χu_div hint_uXχ]
        refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
        have hdiv_eq := horizDiv_smul_cutoff hU hX1 (hχ_cd.of_le (by simp))
          (hφ_cd.of_le (by simp)) (hB0_U hx)
        change (χ x * uBar x) * horizDiv X φ x + uBar x * ⟪classicalXGrad X χ x, φ x⟫_ℝ =
          uBar x * horizDiv X (fun z ↦ χ z • φ z) x
        rw [hdiv_eq]
        ring
      linarith [h_lhs_U, h_rhs_U, h_lhs_B, h_rhs_B, h_ibp]
  have hloc_ext : MemWX1pLoc X U ⊤ uExt := fun V hV ↦ by
    obtain ⟨BuV, hBuV⟩ := hV.isCompact_closure.exists_bound_of_continuousOn
      (huExt_cont.mono hV.closure_subset)
    have huExt_V_top : MemLp uExt ⊤ (volume.restrict V) :=
      memLp_top_of_bound ((huExt_cont.mono hV.subset).aestronglyMeasurable hV.isOpen.measurableSet)
        (max BuV 0) ((ae_restrict_mem hV.isOpen.measurableSet).mono fun x hx ↦
          (hBuV x (subset_closure hx)).trans (le_max_left _ _))
    exact ⟨huExt_V_top, gExt, hwg_ext.mono hV.subset,
      hgExt_top.mono_measure (Measure.restrict_mono hV.subset le_rfl)⟩
  have hgExt_ae_half : gExt =ᵐ[volume.restrict (ball 0 (r₀ / 2))] gBar := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_ball]
    refine Eventually.of_forall fun x hx ↦ ?_
    have hx_cl : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (r₀ / 2) := ball_subset_closedBall hx
    have hxB : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀ :=
      closedBall_subset_ball (half_lt_self hr₀) hx_cl
    have hev : χ =ᶠ[𝓝 x] 1 := mem_nhds_iff.mpr
      ⟨interior (χ ⁻¹' {1}), fun y hy ↦ interior_subset hy, isOpen_interior, hχ_one hx_cl⟩
    have hX0 : classicalXGrad X χ x = 0 := by
      ext j; simp [classicalXGrad_apply, hev.fderiv_eq]
    dsimp only [gExt]
    simp only [hxB, ↓reduceIte, hχ_one_half x hx_cl, one_smul, hX0, smul_zero, add_zero]
  exact ⟨uExt, gExt, huExt_cont, hwg_ext, hloc_ext, huExt_eq_half, hgExt_ae_half⟩

end CutoffExtension

/-! ### 2. Step 5 ODE Trajectory Contradiction -/

section Step5Contradiction

variable {m n : ℕ} {X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
variable {U : Set (EuclideanSpace ℝ (Fin n))}
variable {f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ}
variable {u φ : EuclideanSpace ℝ (Fin n) → ℝ}

private noncomputable def step5Ctrl
    (X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (uBar : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ψ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  -partialP g (x, uBar x, classicalXGrad X (Ψ ε) x)

private noncomputable def step5Vec
    (X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (uBar : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ψ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ∑ j : Fin m, step5Ctrl X g uBar Ψ ε x j • X j x

private lemma exists_step5_ode_curve
    (hX2 : ConditionX2 X U)
    {r₀ R₃ ε₃ μ : ℝ} {g : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ}
    {uBar φBar : EuclideanSpace ℝ (Fin n) → ℝ} {Ψ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hr₀ : 0 < r₀) (hcl_U : closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀ ⊆ U)
    (hR₃ : 0 < R₃) (hBR₃_U₀ : closedBall (0 : EuclideanSpace ℝ (Fin n)) R₃ ⊆ ball 0 r₀)
    (hε₃ : 0 < ε₃) (hμ : 0 < μ)
    (hg_f1 : ConditionF1 (ball 0 r₀) g)
    (huBar_cont : ContinuousOn uBar (ball 0 r₀))
    (hφBar_cd : ContDiffOn ℝ 2 φBar (ball 0 r₀))
    (huBar0 : uBar 0 = 0) (hφBar0 : φBar 0 = 0)
    (hA_bar : 0 < aronssonEval X g φBar 0)
    (hΨ_C2 : ∀ ε ∈ Icc 0 ε₃, ContDiffOn ℝ 2 (Ψ ε) (ball 0 R₃))
    (hΨ_D1 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ fderiv ℝ (Ψ p.1) p.2)
      (Icc 0 ε₃ ×ˢ ball 0 R₃))
    (hΨ_X0 : ∀ ε ∈ Icc 0 ε₃, classicalXGrad X (Ψ ε) 0 = classicalXGrad X φBar 0) :
    ∃ (ε_bar t₀ β : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)),
      0 < ε_bar ∧ ε_bar ≤ ε₃ ∧ 0 < t₀ ∧ t₀ < β ∧
      Continuous γ ∧ γ 0 = 0 ∧
      (∀ t ∈ Icc (-β) β, γ t ∈ ball 0 R₃ ∧ γ t ∈ closedBall 0 (r₀ / 2)) ∧
      (∀ t ∈ Ioo (-β) β, HasDerivAt γ (step5Vec X g uBar Ψ ε_bar (γ t)) t) ∧
      IsHorizontalCurveOn X U (-β) β γ (fun t ↦ step5Ctrl X g uBar Ψ ε_bar (γ t)) ∧
      MemLp (fun t ↦ step5Ctrl X g uBar Ψ ε_bar (γ t)) ⊤ (volume.restrict (Ioo (-β) β)) ∧
      (∃ BA : ℝ, ∀ t ∈ Icc (-β) β, ‖step5Ctrl X g uBar Ψ ε_bar (γ t)‖ ≤ BA) ∧
      2 * Real.sqrt (ε_bar / μ) ≤ ‖γ t₀‖ ∧
      Real.sqrt (ε_bar / μ) < R₃ ∧ Real.sqrt (ε_bar / μ) ≤ r₀ / 2 := by
  let U₀ := ball (0 : EuclideanSpace ℝ (Fin n)) r₀
  have hU₀_U : U₀ ⊆ U := ball_subset_closedBall.trans hcl_U
  have hX_cd1 : ∀ j, ContDiffOn ℝ 1 (X j) U := fun j ↦ (hX2 j).of_le one_le_two
  let R₄ : ℝ := min (R₃ / 2) (r₀ / 2)
  have hR₄ : 0 < R₄ := lt_min (half_pos hR₃) (half_pos hr₀)
  have hBR₄_R₃ : closedBall (0 : EuclideanSpace ℝ (Fin n)) R₄ ⊆ ball 0 R₃ :=
    closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hR₃))
  have hBR₄_half : closedBall (0 : EuclideanSpace ℝ (Fin n)) R₄ ⊆ closedBall 0 (r₀ / 2) :=
    closedBall_subset_closedBall (min_le_right _ _)
  let v₀ : EuclideanSpace ℝ (Fin n) := step5Vec X g uBar Ψ 0 0
  have hv₀_ne : v₀ ≠ 0 := by
    intro hv₀
    have h_exp := aronssonEval_eq_neg_inner_classicalXGrad isOpen_ball
      (fun j ↦ (hX_cd1 j).mono hU₀_U) hg_f1.contDiffOn_one hφBar_cd (mem_ball_self hr₀)
    have hinn_zero :
        ⟪classicalXGrad X (fun y ↦ g (y, φBar y, classicalXGrad X φBar y)) 0,
          partialP g (0, φBar 0, classicalXGrad X φBar 0)⟫_ℝ = 0 := by
      rw [PiLp.inner_apply]
      have hsum_eq : ∑ j : Fin m,
          partialP g (0, φBar 0, classicalXGrad X φBar 0) j *
            classicalXGrad X (fun y ↦ g (y, φBar y, classicalXGrad X φBar y)) 0 j =
          fderiv ℝ (fun y ↦ g (y, φBar y, classicalXGrad X φBar y)) 0 (-v₀) := by
        simp only [classicalXGrad_apply, v₀, step5Vec, step5Ctrl, huBar0, hφBar0,
          hΨ_X0 0 ⟨le_rfl, hε₃.le⟩, PiLp.neg_apply, neg_smul, Finset.sum_neg_distrib,
          map_sum, map_smul, smul_eq_mul, neg_neg]
      change ∑ i : Fin m,
        partialP g (0, φBar 0, classicalXGrad X φBar 0) i *
          classicalXGrad X (fun y ↦ g (y, φBar y, classicalXGrad X φBar y)) 0 i = 0
      rw [hsum_eq, hv₀, neg_zero, map_zero]
    rw [h_exp, hinn_zero, neg_zero] at hA_bar
    exact lt_irrefl 0 hA_bar
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
  let K : ℝ := ‖v₀‖ / 2
  have hK : 0 < K := half_pos hv₀_pos
  let L_ode : ℝ := 3 * K
  have hL_ode : 0 < L_ode := by positivity
  have hV_cont : ContinuousOn (Function.uncurry (step5Vec X g uBar Ψ))
      (Icc 0 ε₃ ×ˢ ball 0 R₄) := by
    have hdP_cont : ContinuousOn (partialP g) (U₀ ×ˢ (Set.univ ×ˢ Set.univ)) :=
      (continuousOn_partials isOpen_ball hg_f1.contDiffOn_one).2.2
    have hXΨ_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        classicalXGrad X (Ψ p.1) p.2) (Icc 0 ε₃ ×ˢ ball 0 R₃) := by
      have hcoord : ∀ j : Fin m, ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
          classicalXGrad X (Ψ p.1) p.2 j) (Icc 0 ε₃ ×ˢ ball 0 R₃) := fun j ↦ by
        simpa [classicalXGrad_apply] using
          hΨ_D1.clm_apply ((hX_cd1 j).continuousOn.comp continuous_snd.continuousOn
            fun p hp ↦ hU₀_U (hBR₃_U₀ (ball_subset_closedBall (mem_prod.mp hp).2)))
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.continuous.comp_continuousOn
        (continuousOn_pi.mpr hcoord)
    have hmap_A : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        (p.2, uBar p.2, classicalXGrad X (Ψ p.1) p.2)) (Icc 0 ε₃ ×ˢ ball 0 R₄) :=
      continuous_snd.continuousOn.prodMk
        ((huBar_cont.comp continuous_snd.continuousOn
            fun p hp ↦ hBR₃_U₀ (ball_subset_closedBall
              (hBR₄_R₃ (ball_subset_closedBall (mem_prod.mp hp).2)))).prodMk
          (hXΨ_cont.mono (prod_mono Subset.rfl
            (ball_subset_closedBall.trans hBR₄_R₃))))
    have hA_cont : ContinuousOn (Function.uncurry (step5Ctrl X g uBar Ψ))
        (Icc 0 ε₃ ×ˢ ball 0 R₄) :=
      (hdP_cont.comp hmap_A fun p hp ↦
        ⟨hBR₃_U₀ (ball_subset_closedBall (hBR₄_R₃ (ball_subset_closedBall (mem_prod.mp hp).2))),
          mem_univ _, mem_univ _⟩).neg
    change ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        ∑ j : Fin m, step5Ctrl X g uBar Ψ p.1 p.2 j • X j p.2) (Icc 0 ε₃ ×ˢ ball 0 R₄)
    refine continuousOn_sum_univ fun j x hx ↦ ?_
    have hj_cont : ContinuousOn
        (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ step5Ctrl X g uBar Ψ q.1 q.2 j)
        (Icc 0 ε₃ ×ˢ ball 0 R₄) :=
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).continuous.comp_continuousOn
        hA_cont
    have hXj_cont : ContinuousOn
        (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ X j q.2)
        (Icc 0 ε₃ ×ˢ ball 0 R₄) :=
      (hX_cd1 j).continuousOn.comp continuous_snd.continuousOn
        fun q hq ↦ hU₀_U (hBR₃_U₀ (ball_subset_closedBall
          (hBR₄_R₃ (ball_subset_closedBall (mem_prod.mp hq).2))))
    exact (hj_cont x hx).smul (hXj_cont x hx)
  have hV_within : ContinuousWithinAt (Function.uncurry (step5Vec X g uBar Ψ))
      (Icc 0 ε₃ ×ˢ ball 0 R₄) (0, 0) :=
    hV_cont.continuousWithinAt ⟨⟨le_rfl, hε₃.le⟩, mem_ball_self hR₄⟩
  obtain ⟨δ_v, hδ_v, hδ_v_bound⟩ := Metric.mem_nhdsWithin_iff.mp
    (hV_within (Metric.ball_mem_nhds _ hK))
  let r_ode : ℝ := min (R₄ / 2) (δ_v / 2)
  have hr_ode : 0 < r_ode := lt_min (half_pos hR₄) (half_pos hδ_v)
  let T_ode : ℝ := min (min ε₃ (δ_v / 2)) (r_ode / L_ode)
  have hT_ode : 0 < T_ode :=
    lt_min (lt_min hε₃ (half_pos hδ_v)) (div_pos hr_ode hL_ode)
  let ε_bar : ℝ := min T_ode (μ * (K * T_ode / 8) ^ 2)
  have hε_bar : 0 < ε_bar := lt_min hT_ode (mul_pos hμ (sq_pos_of_pos (by positivity)))
  have hε_bar_T : ε_bar ≤ T_ode := min_le_left _ _
  have hε_bar_ε₃ : ε_bar ≤ ε₃ :=
    hε_bar_T.trans ((min_le_left _ _).trans (min_le_left _ _))
  let t₀ : ℝ := (2 / K) * Real.sqrt (ε_bar / μ)
  have ht₀_pos : 0 < t₀ := mul_pos (by positivity) (Real.sqrt_pos.mpr (div_pos hε_bar hμ))
  let β : ℝ := T_ode / 2
  have hβ_pos : 0 < β := half_pos hT_ode
  have hβ_lt_T : β < T_ode := half_lt_self hT_ode
  have hsqrt_le : Real.sqrt (ε_bar / μ) ≤ K * T_ode / 8 := by
    have h1 : ε_bar / μ ≤ (K * T_ode / 8) ^ 2 :=
      (div_le_iff₀ hμ).mpr (by linarith [min_le_right T_ode (μ * (K * T_ode / 8) ^ 2)])
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
  have ht₀_lt_β : t₀ < β := by
    calc t₀ = (2 / K) * Real.sqrt (ε_bar / μ) := rfl
      _ ≤ (2 / K) * (K * T_ode / 8) := by gcongr
      _ = T_ode / 4 := by field_simp [hK.ne']; ring
      _ < T_ode / 2 := by linarith
  have hV_close_ball : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_ode,
      ‖step5Vec X g uBar Ψ ε_bar x - v₀‖ < K := fun x hx ↦ by
    have hdist : dist (ε_bar, x) (0, 0) < δ_v := by
      rw [Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hε_bar, dist_zero_right]
      exact max_lt
        (hε_bar_T.trans_lt (((min_le_left _ _).trans (min_le_right _ _)).trans_lt
          (half_lt_self hδ_v)))
        ((mem_closedBall_zero_iff.mp hx).trans_lt
          ((min_le_right _ _).trans_lt (half_lt_self hδ_v)))
    have hx_R₄ : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R₄ :=
      mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hx).trans_lt
        ((min_le_left _ _).trans_lt (half_lt_self hR₄)))
    simpa [Function.uncurry, dist_eq_norm, v₀] using
      hδ_v_bound ⟨hdist, ⟨⟨hε_bar.le, hε_bar_ε₃⟩, hx_R₄⟩⟩
  have hV_norm_le : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_ode,
      ‖step5Vec X g uBar Ψ ε_bar x‖ ≤ L_ode := fun x hx ↦ by
    have h1 := (hV_close_ball x hx).le
    calc ‖step5Vec X g uBar Ψ ε_bar x‖ = ‖(step5Vec X g uBar Ψ ε_bar x - v₀) + v₀‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖step5Vec X g uBar Ψ ε_bar x - v₀‖ + ‖v₀‖ := norm_add_le _ _
      _ ≤ K + 2 * K := by dsimp only [K] at h1 ⊢; linarith
      _ = L_ode := by dsimp only [L_ode]; ring
  have hV_inner_ge : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_ode,
      2 * K ^ 2 ≤ ⟪step5Vec X g uBar Ψ ε_bar x, v₀⟫_ℝ := fun x hx ↦ by
    have h1 := (hV_close_ball x hx).le
    have hsub : ⟪step5Vec X g uBar Ψ ε_bar x - v₀, v₀⟫_ℝ ≥ -(K * ‖v₀‖) := by
      have habs := (abs_real_inner_le_norm (step5Vec X g uBar Ψ ε_bar x - v₀) v₀).trans
        (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
      linarith [(abs_le.mp habs).1]
    have hdecomp : ⟪step5Vec X g uBar Ψ ε_bar x, v₀⟫_ℝ =
        ⟪v₀, v₀⟫_ℝ + ⟪step5Vec X g uBar Ψ ε_bar x - v₀, v₀⟫_ℝ := by
      rw [← inner_add_left, add_sub_cancel]
    rw [hdecomp, real_inner_self_eq_norm_sq]
    have hv₀_eq : ‖v₀‖ = 2 * K := by dsimp only [K]; ring
    nlinarith
  have hV_slice : ContinuousOn (step5Vec X g uBar Ψ ε_bar) (closedBall 0 r_ode) := by
    have hsub_R₄ : closedBall (0 : EuclideanSpace ℝ (Fin n)) r_ode ⊆ ball 0 R₄ :=
      closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hR₄))
    change ContinuousOn ((Function.uncurry (step5Vec X g uBar Ψ)) ∘ fun x ↦ (ε_bar, x))
      (closedBall 0 r_ode)
    exact hV_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun x hx ↦ ⟨⟨hε_bar.le, hε_bar_ε₃⟩, hsub_R₄ hx⟩
  have hV_cont_box : ContinuousOn (Function.uncurry (fun _ : ℝ ↦ step5Vec X g uBar Ψ ε_bar))
      (Icc (-T_ode) T_ode ×ˢ closedBall 0 r_ode) :=
    hV_slice.comp continuous_snd.continuousOn fun _ hp ↦ (mem_prod.mp hp).2
  have hmul_ode : L_ode * max (T_ode - 0) (0 - (-T_ode)) ≤ r_ode := by
    have hmax : max (T_ode - 0) (0 - (-T_ode)) = T_ode := by
      simp only [sub_zero, zero_sub, neg_neg, max_self]
    rw [hmax]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hL_ode.le).trans_eq
      (mul_div_cancel₀ r_ode hL_ode.ne')
  obtain ⟨γ, hγ_cont, hγ_0, hγ_ball, hγ_deriv⟩ :=
    ODE.exists_eq_forall_mem_Ioo_hasDerivAt_of_continuousOn
      (f := fun _ : ℝ ↦ step5Vec X g uBar Ψ ε_bar)
      (tmin := -T_ode) (tmax := T_ode) (t₀ := 0) (a := r_ode) (L := L_ode) (x₀ := 0)
      ⟨by linarith, hT_ode.le⟩ hr_ode.le hL_ode.le hmul_ode
      hV_cont_box (fun _ _ x hx ↦ hV_norm_le x hx)
  have hγ_lower : K * t₀ ≤ ‖γ t₀‖ := by
    have h_mvt : ∃ c ∈ Ioo (0 : ℝ) t₀,
        ⟪step5Vec X g uBar Ψ ε_bar (γ c), v₀⟫_ℝ = (⟪γ t₀, v₀⟫_ℝ - ⟪γ 0, v₀⟫_ℝ) / (t₀ - 0) := by
      refine exists_hasDerivAt_eq_slope (fun s ↦ ⟪γ s, v₀⟫_ℝ)
        (fun s ↦ ⟪step5Vec X g uBar Ψ ε_bar (γ s), v₀⟫_ℝ) ht₀_pos
        (hγ_cont.inner continuous_const).continuousOn fun s hs ↦ ?_
      have hs_Ioo : s ∈ Ioo (-T_ode) T_ode :=
        ⟨by linarith [hs.1], hs.2.trans (ht₀_lt_β.trans hβ_lt_T)⟩
      simpa using (hγ_deriv s hs_Ioo).inner ℝ (hasDerivAt_const s v₀)
    obtain ⟨c, hc_mem, hc_eq⟩ := h_mvt
    have hc_Icc : c ∈ Icc (-T_ode) T_ode :=
      ⟨by linarith [hc_mem.1], hc_mem.2.le.trans (ht₀_lt_β.le.trans hβ_lt_T.le)⟩
    have hc_ge : 2 * K ^ 2 ≤ ⟪step5Vec X g uBar Ψ ε_bar (γ c), v₀⟫_ℝ :=
      hV_inner_ge (γ c) (hγ_ball c hc_Icc)
    have hinn_ge : 2 * K ^ 2 * t₀ ≤ ⟪γ t₀, v₀⟫_ℝ := by
      rw [hγ_0, inner_zero_left, sub_zero, sub_zero] at hc_eq
      have := (div_eq_iff ht₀_pos.ne').mp hc_eq.symm
      nlinarith
    have hinn_le : ⟪γ t₀, v₀⟫_ℝ ≤ ‖γ t₀‖ * (2 * K) := by
      calc ⟪γ t₀, v₀⟫_ℝ ≤ ‖γ t₀‖ * ‖v₀‖ := real_inner_le_norm _ _
        _ = ‖γ t₀‖ * (2 * K) := by congr 1; dsimp only [K]; ring
    nlinarith
  have hγ_R₄ : ∀ t ∈ Icc (-β) β, γ t ∈ ball 0 R₄ := fun t ht ↦ by
    have ht_T : t ∈ Icc (-T_ode) T_ode :=
      ⟨by linarith [ht.1, hβ_lt_T], ht.2.trans hβ_lt_T.le⟩
    exact mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp (hγ_ball t ht_T)).trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self hR₄)))
  have hγ_mem_U : ∀ t ∈ Icc (-β) β, γ t ∈ U := fun t ht ↦
    hU₀_U (hBR₃_U₀ (ball_subset_closedBall (hBR₄_R₃ (ball_subset_closedBall (hγ_R₄ t ht)))))
  have hγ_ac : AbsolutelyContinuousOnInterval γ (-β) β := by
    have hlip : LipschitzOnWith ⟨L_ode, hL_ode.le⟩ γ (Icc (-β) β) := by
      refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
      have hbnd := (convex_Icc (-β) β).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := γ) (f' := fun r ↦ step5Vec X g uBar Ψ ε_bar (γ r)) (C := L_ode)
        (fun r hr ↦ by
          have hr' := mem_Icc.mp hr
          exact (hγ_deriv r ⟨by linarith [hr'.1, hβ_lt_T],
            hr'.2.trans_lt hβ_lt_T⟩).hasDerivWithinAt)
        (fun r hr ↦ by
          have hr' := mem_Icc.mp hr
          exact hV_norm_le (γ r) (hγ_ball r
            ⟨by linarith [hr'.1, hβ_lt_T], hr'.2.trans hβ_lt_T.le⟩))
        ht hs
      rw [dist_eq_norm, Real.dist_eq]
      exact hbnd
    rw [← uIcc_of_le (by linarith : -β ≤ β)] at hlip
    exact hlip.absolutelyContinuousOnInterval
  have hA_cont_β : ContinuousOn (fun t ↦ step5Ctrl X g uBar Ψ ε_bar (γ t)) (Icc (-β) β) := by
    have hdP_cont : ContinuousOn (partialP g) (U₀ ×ˢ (Set.univ ×ˢ Set.univ)) :=
      (continuousOn_partials isOpen_ball hg_f1.contDiffOn_one).2.2
    have hXΨ_cont : ContinuousOn (classicalXGrad X (Ψ ε_bar)) (ball 0 R₃) := by
      have hcoord : ∀ j : Fin m, ContinuousOn (fun y ↦ classicalXGrad X (Ψ ε_bar) y j)
          (ball 0 R₃) := fun j ↦ by
        simpa [classicalXGrad_apply] using
          (((hΨ_C2 ε_bar ⟨hε_bar.le, hε_bar_ε₃⟩).of_le one_le_two).continuousOn_fderiv_of_isOpen
            isOpen_ball le_rfl).clm_apply
            ((hX_cd1 j).continuousOn.mono
              (fun y hy ↦ hU₀_U (hBR₃_U₀ (ball_subset_closedBall hy))))
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.continuous.comp_continuousOn
        (continuousOn_pi.mpr hcoord)
    have hmap_β : ContinuousOn (fun t ↦
        (γ t, uBar (γ t), classicalXGrad X (Ψ ε_bar) (γ t))) (Icc (-β) β) :=
      hγ_cont.continuousOn.prodMk
        ((huBar_cont.comp hγ_cont.continuousOn fun t ht ↦
            hBR₃_U₀ (ball_subset_closedBall (hBR₄_R₃ (ball_subset_closedBall (hγ_R₄ t ht))))).prodMk
          (hXΨ_cont.comp hγ_cont.continuousOn fun t ht ↦
            hBR₄_R₃ (ball_subset_closedBall (hγ_R₄ t ht))))
    exact (hdP_cont.comp hmap_β fun t ht ↦
      ⟨hBR₃_U₀ (ball_subset_closedBall (hBR₄_R₃ (ball_subset_closedBall (hγ_R₄ t ht)))),
        mem_univ _, mem_univ _⟩).neg
  have hA_meas : AEStronglyMeasurable (fun t ↦ step5Ctrl X g uBar Ψ ε_bar (γ t))
      (volume.restrict (Ioc (-β) β)) :=
    (hA_cont_β.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have hγ_ae : ∀ᵐ t ∂volume.restrict (Ioc (-β) β),
      HasDerivAt γ (∑ j : Fin m, step5Ctrl X g uBar Ψ ε_bar (γ t) j • X j (γ t)) t := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
      hγ_deriv t ⟨by linarith [ht.1, hβ_lt_T], ht.2.trans hβ_lt_T⟩
  obtain ⟨BA, hBA⟩ := isCompact_Icc.exists_bound_of_continuousOn hA_cont_β
  have hA_top : MemLp (fun t ↦ step5Ctrl X g uBar Ψ ε_bar (γ t)) ⊤
      (volume.restrict (Ioo (-β) β)) :=
    memLp_top_of_bound
      ((hA_cont_β.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
      BA ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ hBA t (Ioo_subset_Icc_self ht))
  have h_lower_sqrt : 2 * Real.sqrt (ε_bar / μ) ≤ ‖γ t₀‖ := by
    calc 2 * Real.sqrt (ε_bar / μ) = K * ((2 / K) * Real.sqrt (ε_bar / μ)) := by
          field_simp [hK.ne']
      _ = K * t₀ := rfl
      _ ≤ ‖γ t₀‖ := hγ_lower
  have h_kt8_lt : K * T_ode / 8 < r_ode / 2 := by
    have h1 : K * T_ode / 8 ≤ K * (r_ode / L_ode) / 8 := by gcongr; exact min_le_right _ _
    have h2 : K * (r_ode / L_ode) / 8 = r_ode / 24 := by
      dsimp only [L_ode]; field_simp [hK.ne']; ring
    linarith
  have hr_ode_R₃ : r_ode / 2 < R₃ := by
    have h1 : r_ode ≤ R₄ / 2 := min_le_left (R₄ / 2) (δ_v / 2)
    have h2 : R₄ ≤ R₃ / 2 := min_le_left (R₃ / 2) (r₀ / 2)
    linarith
  have hr_ode_half : r_ode / 2 ≤ r₀ / 2 := by
    have h1 : r_ode ≤ R₄ / 2 := min_le_left (R₄ / 2) (δ_v / 2)
    have h2 : R₄ ≤ r₀ / 2 := min_le_right (R₃ / 2) (r₀ / 2)
    linarith
  exact ⟨ε_bar, t₀, β, γ, hε_bar, hε_bar_ε₃, ht₀_pos, ht₀_lt_β, hγ_cont, hγ_0,
    fun t ht ↦ ⟨hBR₄_R₃ (ball_subset_closedBall (hγ_R₄ t ht)),
      hBR₄_half (ball_subset_closedBall (hγ_R₄ t ht))⟩,
    fun t ht ↦ hγ_deriv t ⟨by linarith [ht.1, hβ_lt_T], ht.2.trans hβ_lt_T⟩,
    ⟨hγ_ac, hγ_mem_U, hA_meas, hγ_ae⟩, hA_top, ⟨BA, hBA⟩, h_lower_sqrt,
    hsqrt_le.trans_lt (h_kt8_lt.trans hr_ode_R₃),
    hsqrt_le.trans (h_kt8_lt.le.trans hr_ode_half)⟩

private lemma subgradient_congr_on
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V)
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {N : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ V)
    (hcongr : ∀ y ∈ V \ N, g₁ y = g₂ y) :
    subgradient V g₁ N x = subgradient V g₂ N x := by
  have hlim : limitSetAvoid V g₁ N x = limitSetAvoid V g₂ N x := by
    ext w
    simp only [mem_limitSetAvoid_iff]
    constructor
    · rintro ⟨y, hyx, hyV, hyw⟩
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hyx.eventually (hV.mem_nhds hx))
      refine ⟨fun k ↦ y (k + K), hyx.comp (tendsto_add_atTop_nat K),
        fun k ↦ hyV (k + K), ?_⟩
      have heq : (fun k ↦ g₂ (y (k + K))) = fun k ↦ g₁ (y (k + K)) := funext fun k ↦
        (hcongr (y (k + K)) ⟨hK (k + K) (Nat.le_add_left K k), (hyV (k + K)).2⟩).symm
      rw [heq]
      exact hyw.comp (tendsto_add_atTop_nat K)
    · rintro ⟨y, hyx, hyV, hyw⟩
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hyx.eventually (hV.mem_nhds hx))
      refine ⟨fun k ↦ y (k + K), hyx.comp (tendsto_add_atTop_nat K),
        fun k ↦ hyV (k + K), ?_⟩
      have heq : (fun k ↦ g₁ (y (k + K))) = fun k ↦ g₂ (y (k + K)) := funext fun k ↦
        hcongr (y (k + K)) ⟨hK (k + K) (Nat.le_add_left K k), (hyV (k + K)).2⟩
      rw [heq]
      exact hyw.comp (tendsto_add_atTop_nat K)
  simp only [subgradient_def, hlim]

/-- **Step 5 (`arXiv:2202.14008`, lines 863–931)**: no `C²` test function `φ` touching an
absolute minimizer `u` from above at `0 ∈ U` can satisfy `A_f[φ](0) > 0`. -/
theorem not_viscositySubsolution_at_zero
    (hU : IsOpen U) (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ U)
    (hX1 : ConditionX1 X U) (hX2 : ConditionX2 X U)
    (hf1 : ConditionF1 U f) (hf2 : ConditionF2 U f)
    (hu : IsAbsoluteMinimizer X U f u)
    (hφ : ContDiffOn ℝ 2 φ U) (htouch : TouchesFromAboveAt U u φ 0)
    (hA : 0 < aronssonEval X f φ 0) : False := by
  obtain ⟨r₀, R₃, ε₃, μ, g, uBar, φBar, Ψ, hr₀, hcl_U, hR₃, hBR₃_U₀, hε₃, hμ,
    hg_f1, hg_f2, huBar_min, hφBar_cd, huBar0, hφBar0, _, hA_bar,
    _, hΨ_C2, hΨ_D1, hΨ_0, _, hΨ_X0, hN_sub, hdisug2⟩ :=
    exists_step4_competitor_ineq hU h0 hX2 hf1 hf2 hu hφ htouch hA
  let U₀ := ball (0 : EuclideanSpace ℝ (Fin n)) r₀
  have hU₀_U : U₀ ⊆ U := ball_subset_closedBall.trans hcl_U
  have hX_cd1 : ∀ j, ContDiffOn ℝ 1 (X j) U := fun j ↦ (hX2 j).of_le one_le_two
  obtain ⟨_, gBar, hwg_uBar, _⟩ := huBar_min.2.1
  obtain ⟨uExt, gExt, huExt_cont, hwg_ext, hloc_ext, huExt_eq_half, hgExt_ae_half⟩ :=
    exists_cutoff_extension_ball hU hX_cd1 hr₀ hcl_U huBar_min.1 hwg_uBar huBar_min.2.1
  obtain ⟨ε_bar, t₀, β, γ, hε_bar, hε_bar_ε₃, ht₀_pos, ht₀_lt_β, hγ_cont, hγ_0,
    hγ_bounds, hγ_deriv, hH, hA_top, ⟨BA, hBA⟩, hγ_lower, hsqrt_R₃, hsqrt_half⟩ :=
    exists_step5_ode_curve hX2 hr₀ hcl_U hR₃ hBR₃_U₀ hε₃ hμ hg_f1
      huBar_min.1 hφBar_cd huBar0 hφBar0 hA_bar hΨ_C2 hΨ_D1 hΨ_X0
  have hβ_pos : 0 < β := ht₀_pos.trans ht₀_lt_β
  let N_ε := competitorNbd uBar Ψ R₃ ε_bar
  have hN_open : IsOpen N_ε :=
    isOpen_competitorNbd ((hΨ_C2 ε_bar ⟨hε_bar.le, hε_bar_ε₃⟩).of_le one_le_two |>.continuousOn)
      (huBar_min.1.mono (ball_subset_closedBall.trans hBR₃_U₀))
  have hN_sub_half : N_ε ⊆ ball 0 (r₀ / 2) :=
    (hN_sub ε_bar ⟨hε_bar, hε_bar_ε₃⟩).trans (ball_subset_ball hsqrt_half)
  let E_avoid : Set (EuclideanSpace ℝ (Fin n)) :=
    {y ∈ ball 0 (r₀ / 2) | gExt y ≠ gBar y} ∪
      {y ∈ N_ε | ¬ g (y, uBar y, gBar y) ≤ g (y, uBar y, classicalXGrad X (Ψ ε_bar) y)}
  have hE_null : volume E_avoid = 0 := by
    refine measure_union_null ?_ ?_
    · have h1 := hgExt_ae_half
      rw [EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_ball] at h1
      simpa [Set.ofPred_inter_eq_sep] using h1
    · have h2 := hdisug2 ε_bar ⟨hε_bar, hε_bar_ε₃⟩ gBar hwg_uBar
      rw [ae_iff, Measure.restrict_apply' hN_open.measurableSet] at h2
      simpa [Set.ofPred_inter_eq_sep] using h2
  obtain ⟨N, hNU, hN_adm, hE_sub_N⟩ := exists_isAdmissibleNullSet_avoiding hU hwg_ext.2.1 hE_null
  have hX_lip : ∀ j, LocallyLipschitzOn U (X j) := fun j x hx ↦ by
    obtain ⟨r, hr, hball_U⟩ := Metric.isOpen_iff.mp hU x hx
    obtain ⟨K, t, ht, hK⟩ :=
      ((hX_cd1 j).mono hball_U).locallyLipschitzOn (convex_ball x r) (mem_ball_self hr)
    rw [isOpen_ball.nhdsWithin_eq (mem_ball_self hr)] at ht
    exact ⟨K, t, nhdsWithin_le_nhds ht, hK⟩
  have : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
  obtain ⟨_, _, _, gγ, hgγ_top, hgγ_sub, _, hint_uExt⟩ :=
    proposition_derivabilitaac hX1 hX_lip huExt_cont hwg_ext hloc_ext hN_adm hβ_pos hH hA_top
  have hXΨ_cont : ContinuousOn (classicalXGrad X (Ψ ε_bar)) (ball 0 R₃) := by
    have hcoord : ∀ j : Fin m, ContinuousOn (fun y ↦ classicalXGrad X (Ψ ε_bar) y j)
        (ball 0 R₃) := fun j ↦ by
      simpa [classicalXGrad_apply] using
        (((hΨ_C2 ε_bar ⟨hε_bar.le, hε_bar_ε₃⟩).of_le one_le_two).continuousOn_fderiv_of_isOpen
          isOpen_ball le_rfl).clm_apply
          ((hX_cd1 j).continuousOn.mono
            (fun y hy ↦ hU₀_U (hBR₃_U₀ (ball_subset_closedBall hy))))
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.continuous.comp_continuousOn
      (continuousOn_pi.mpr hcoord)
  have hA_cont_β : ContinuousOn (fun t ↦ step5Ctrl X g uBar Ψ ε_bar (γ t)) (Icc (-β) β) := by
    have hdP_cont : ContinuousOn (partialP g) (U₀ ×ˢ (Set.univ ×ˢ Set.univ)) :=
      (continuousOn_partials isOpen_ball hg_f1.contDiffOn_one).2.2
    have hmap_β : ContinuousOn (fun t ↦
        (γ t, uBar (γ t), classicalXGrad X (Ψ ε_bar) (γ t))) (Icc (-β) β) :=
      hγ_cont.continuousOn.prodMk
        ((huBar_min.1.comp hγ_cont.continuousOn fun t ht ↦
            hBR₃_U₀ (ball_subset_closedBall (hγ_bounds t ht).1)).prodMk
          (hXΨ_cont.comp hγ_cont.continuousOn fun t ht ↦ (hγ_bounds t ht).1))
    exact (hdP_cont.comp hmap_β fun t ht ↦
      ⟨hBR₃_U₀ (ball_subset_closedBall (hγ_bounds t ht).1), mem_univ _, mem_univ _⟩).neg
  have hΨγ_deriv : ∀ t ∈ Ioo (-β) β,
      HasDerivAt (fun s ↦ Ψ ε_bar (γ s))
        ⟪classicalXGrad X (Ψ ε_bar) (γ t), step5Ctrl X g uBar Ψ ε_bar (γ t)⟫_ℝ t := fun t ht ↦ by
    have hγt_R₃ : γ t ∈ ball 0 R₃ := (hγ_bounds t ⟨ht.1.le, ht.2.le⟩).1
    have hΨ_at : DifferentiableAt ℝ (Ψ ε_bar) (γ t) :=
      (((hΨ_C2 ε_bar ⟨hε_bar.le, hε_bar_ε₃⟩).of_le one_le_two).differentiableOn one_ne_zero
        (γ t) hγt_R₃).differentiableAt (isOpen_ball.mem_nhds hγt_R₃)
    have hc := hΨ_at.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t ht)
    refine hc.congr_deriv ?_
    change fderiv ℝ (Ψ ε_bar) (γ t)
      (∑ j : Fin m, step5Ctrl X g uBar Ψ ε_bar (γ t) j • X j (γ t)) = _
    rw [map_sum, PiLp.inner_apply]
    simp only [map_smul, smul_eq_mul, classicalXGrad_apply]
    rfl
  let h_diff : ℝ → ℝ := fun s ↦ Ψ ε_bar (γ s) - uBar (γ s)
  have hh0 : h_diff 0 < 0 := by
    simp only [h_diff, hγ_0, hΨ_0 ε_bar ⟨hε_bar.le, hε_bar_ε₃⟩, hφBar0, huBar0]
    linarith
  have hh_cont_β : ContinuousOn h_diff (Icc (-β) β) :=
    (((hΨ_C2 ε_bar ⟨hε_bar.le, hε_bar_ε₃⟩).of_le one_le_two).continuousOn.comp
      hγ_cont.continuousOn fun s hs ↦ (hγ_bounds s hs).1).sub
      (huBar_min.1.comp hγ_cont.continuousOn fun s hs ↦
        hBR₃_U₀ (ball_subset_closedBall (hγ_bounds s hs).1))
  have h_neg_Icc : ∀ t ∈ Icc 0 t₀, h_diff t < 0 := by
    by_contra hex
    push Not at hex
    obtain ⟨t_bad, ht_bad_Icc, ht_bad_ge⟩ := hex
    have hS_closed : IsClosed {s ∈ Icc (-β) β | 0 ≤ h_diff s} :=
      hh_cont_β.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let S : Set ℝ := Icc 0 t₀ ∩ {s ∈ Icc (-β) β | 0 ≤ h_diff s}
    have hS_cpt : IsCompact S := isCompact_Icc.inter_right hS_closed
    have ht_bad_β : t_bad ∈ Icc (-β) β :=
      ⟨by linarith [ht_bad_Icc.1], ht_bad_Icc.2.trans ht₀_lt_β.le⟩
    have ht_bad_S : t_bad ∈ S := ⟨ht_bad_Icc, ⟨ht_bad_β, ht_bad_ge⟩⟩
    obtain ⟨s_star, ⟨hs_Icc, hs_β, hs_ge⟩, hs_least⟩ := hS_cpt.exists_isLeast ⟨t_bad, ht_bad_S⟩
    have hs_pos : 0 < s_star := by
      refine lt_of_le_of_ne hs_Icc.1 ?_
      rintro rfl; linarith
    have h_neg_Ico : ∀ τ ∈ Ico 0 s_star, h_diff τ < 0 := fun τ hτ ↦ by
      by_contra hnot
      push Not at hnot
      have hτ_β : τ ∈ Icc (-β) β :=
        ⟨by linarith [hτ.1], (hτ.2.le.trans hs_Icc.2).trans ht₀_lt_β.le⟩
      have hτ_S : τ ∈ S := ⟨⟨hτ.1, hτ.2.le.trans hs_Icc.2⟩, ⟨hτ_β, hnot⟩⟩
      exact not_lt_of_ge (hs_least hτ_S) hτ.2
    have hγ_Ico_N : ∀ τ ∈ Ico 0 s_star, γ τ ∈ N_ε := fun τ hτ ↦ by
      have hsub : γ '' Ico 0 s_star ⊆ {x ∈ ball 0 R₃ | Ψ ε_bar x < uBar x} := by
        rintro _ ⟨r, hr, rfl⟩
        have hr_β : r ∈ Icc (-β) β :=
          ⟨by linarith [hr.1], (hr.2.le.trans hs_Icc.2).trans ht₀_lt_β.le⟩
        exact ⟨(hγ_bounds r hr_β).1, sub_lt_zero.mp (h_neg_Ico r hr)⟩
      have hpre := (convex_Ico 0 s_star).isPreconnected.image γ hγ_cont.continuousOn
      exact hpre.subset_connectedComponentIn
        ⟨0, left_mem_Ico.mpr hs_pos, hγ_0⟩ hsub (mem_image_of_mem γ hτ)
    have hIoo_sub_β : Ioo 0 s_star ⊆ Ioo (-β) β := fun τ hτ ↦
      ⟨by linarith [hτ.1], hτ.2.trans_le (hs_Icc.2.trans ht₀_lt_β.le)⟩
    have hae_ineq : ∀ᵐ τ ∂volume.restrict (Ioo 0 s_star),
        ⟪classicalXGrad X (Ψ ε_bar) (γ τ), step5Ctrl X g uBar Ψ ε_bar (γ τ)⟫_ℝ ≤
          ⟪gγ τ, step5Ctrl X g uBar Ψ ε_bar (γ τ)⟫_ℝ := by
      have hsub_ae := ae_restrict_of_ae_restrict_of_subset hIoo_sub_β hgγ_sub
      filter_upwards [hsub_ae, ae_restrict_mem measurableSet_Ioo] with τ _ hτ_Ioo
      let x := γ τ
      have hxN : x ∈ N_ε := hγ_Ico_N τ ⟨hτ_Ioo.1.le, hτ_Ioo.2⟩
      have hx_half : x ∈ ball 0 (r₀ / 2) := hN_sub_half hxN
      have h_val_le : g (x, uBar x, gγ τ) ≤ g (x, uBar x, classicalXGrad X (Ψ ε_bar) x) := by
        refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        have hcomp_on : ContinuousOn
            (fun y ↦ g (y, uBar y, classicalXGrad X (Ψ ε_bar) y)) N_ε :=
          hg_f1.continuousOn.comp
            (continuousOn_id.prodMk ((huBar_min.1.mono (hN_sub_half.trans
              (ball_subset_ball (half_lt_self hr₀).le))).prodMk
              (hXΨ_cont.mono competitorNbd_subset_ball)))
            fun y hy ↦ ⟨hBR₃_U₀ (ball_subset_closedBall (competitorNbd_subset_ball hy)),
              mem_univ _, mem_univ _⟩
        have hrhs_cont : ContinuousAt
            (fun y ↦ g (y, uBar y, classicalXGrad X (Ψ ε_bar) y)) x :=
          hcomp_on.continuousAt (hN_open.mem_nhds hxN)
        have hnhds_all :
            N_ε ∩ (ball 0 (r₀ / 2) ∩
              {y | g (y, uBar y, classicalXGrad X (Ψ ε_bar) y) <
                g (x, uBar x, classicalXGrad X (Ψ ε_bar) x) + δ}) ∈ 𝓝 x :=
          Filter.inter_mem (hN_open.mem_nhds hxN)
            (Filter.inter_mem (isOpen_ball.mem_nhds hx_half)
              (hrhs_cont.eventually (gt_mem_nhds (lt_add_of_pos_right _ hδ))))
        obtain ⟨r_b, hr_b, hball_props⟩ := Metric.mem_nhds_iff.mp hnhds_all
        have hball_N : ball x r_b ⊆ N_ε := fun y hy ↦ (hball_props hy).1
        have hball_half : ball x r_b ⊆ ball 0 (r₀ / 2) := fun y hy ↦ (hball_props hy).2.1
        have hball_U : ball x r_b ⊆ U :=
          hball_half.trans ((ball_subset_ball (half_lt_self hr₀).le).trans hU₀_U)
        have hsub_res : subgradient U gExt N x = subgradient (ball 0 (r₀ / 2)) gExt N x :=
          subgradient_eq_of_isOpen_subset isOpen_ball
            ((ball_subset_ball (half_lt_self hr₀).le).trans hU₀_U) gExt N hx_half
        have hsub_congr : subgradient (ball 0 (r₀ / 2)) gExt N x =
            subgradient (ball 0 (r₀ / 2)) gBar N x := by
          refine subgradient_congr_on isOpen_ball hx_half fun y ⟨hy_half, hyN⟩ ↦ ?_
          by_contra hne
          exact hyN (hE_sub_N ⟨Or.inl ⟨hy_half, hne⟩,
            (ball_subset_ball (half_lt_self hr₀).le).trans hU₀_U hy_half⟩)
        have hgt_in_sub : gγ τ ∈ subgradient (ball 0 (r₀ / 2)) gBar N x := by
          rwa [← hsub_congr, ← hsub_res]
        exact lemma_sublevel isOpen_ball hball_half
          (hg_f1.continuousOn.mono (prod_mono (ball_subset_ball (half_lt_self hr₀).le) Subset.rfl))
          (fun y hy _ ↦ hg_f2 y (ball_subset_ball (half_lt_self hr₀).le hy) _)
          (huBar_min.1.mono (ball_subset_ball (half_lt_self hr₀).le))
          (K := g (x, uBar x, classicalXGrad X (Ψ ε_bar) x) + δ)
          (fun y ⟨hy_ball, hnot⟩ ↦
            hE_sub_N ⟨Or.inr ⟨hball_N hy_ball,
              fun hle ↦ hnot (hle.trans (hball_props hy_ball).2.2.le)⟩,
              hball_U hy_ball⟩)
          (mem_ball_self hr_b) hgt_in_sub
      have hslice_cd : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin m) ↦ g (x, uBar x, p)) :=
        contDiffOn_univ.mp (hg_f1.contDiffOn_one.comp
          (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn
          fun _ _ ↦ ⟨hBR₃_U₀ (ball_subset_closedBall (competitorNbd_subset_ball hxN)),
            mem_univ _, mem_univ _⟩)
      have hqc_grad := quasiconvex_inner_gradient_nonpos_of_contDiff
        (hg_f2 x (hBR₃_U₀ (ball_subset_closedBall (competitorNbd_subset_ball hxN))) (uBar x))
        hslice_cd h_val_le
      change ⟪partialP g (x, uBar x, classicalXGrad X (Ψ ε_bar) x),
        gγ τ - classicalXGrad X (Ψ ε_bar) x⟫_ℝ ≤ 0 at hqc_grad
      have h_rew :
          ⟪partialP g (x, uBar x, classicalXGrad X (Ψ ε_bar) x),
            gγ τ - classicalXGrad X (Ψ ε_bar) x⟫_ℝ =
          ⟪classicalXGrad X (Ψ ε_bar) x, step5Ctrl X g uBar Ψ ε_bar x⟫_ℝ -
            ⟪gγ τ, step5Ctrl X g uBar Ψ ε_bar x⟫_ℝ := by
        simp only [step5Ctrl, inner_sub_right, inner_neg_right]
        rw [real_inner_comm (gγ τ), real_inner_comm (classicalXGrad X (Ψ ε_bar) x)]
        ring
      linarith
    have hsub_β : Icc 0 s_star ⊆ Icc (-β) β := fun τ hτ ↦
      ⟨by linarith [hτ.1], hτ.2.trans (hs_Icc.2.trans ht₀_lt_β.le)⟩
    have hint_lhs : IntegrableOn
        (fun τ ↦ ⟪classicalXGrad X (Ψ ε_bar) (γ τ), step5Ctrl X g uBar Ψ ε_bar (γ τ)⟫_ℝ)
        (Ioc 0 s_star) volume := by
      have hc : ContinuousOn
          (fun τ ↦ ⟪classicalXGrad X (Ψ ε_bar) (γ τ), step5Ctrl X g uBar Ψ ε_bar (γ τ)⟫_ℝ)
          (Icc 0 s_star) :=
        (hXΨ_cont.comp hγ_cont.continuousOn fun τ hτ ↦ (hγ_bounds τ (hsub_β hτ)).1).inner
          (hA_cont_β.mono hsub_β)
      exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have h_int_le :
        (∫ τ in (0 : ℝ)..s_star,
          ⟪classicalXGrad X (Ψ ε_bar) (γ τ), step5Ctrl X g uBar Ψ ε_bar (γ τ)⟫_ℝ) ≤
          ∫ τ in (0 : ℝ)..s_star, ⟪gγ τ, step5Ctrl X g uBar Ψ ε_bar (γ τ)⟫_ℝ := by
      rw [intervalIntegral.integral_of_le hs_pos.le, intervalIntegral.integral_of_le hs_pos.le]
      have hIoo_Ioc : volume.restrict (Ioo 0 s_star) = volume.restrict (Ioc 0 s_star) :=
        Measure.restrict_congr_set Ioo_ae_eq_Ioc
      have h_ae_Ioc : ∀ᵐ τ ∂volume.restrict (Ioc 0 s_star),
          ⟪classicalXGrad X (Ψ ε_bar) (γ τ), step5Ctrl X g uBar Ψ ε_bar (γ τ)⟫_ℝ ≤
            ⟪gγ τ, step5Ctrl X g uBar Ψ ε_bar (γ τ)⟫_ℝ := by rwa [← hIoo_Ioc]
      have hint_rhs : IntegrableOn (fun τ ↦ ⟪gγ τ, step5Ctrl X g uBar Ψ ε_bar (γ τ)⟫_ℝ)
          (Ioc 0 s_star) volume := by
        have hsub_Ioo : Ioc 0 s_star ⊆ Ioo (-β) β := fun τ hτ ↦
          ⟨by linarith [hτ.1], hτ.2.trans_lt (hs_Icc.2.trans_lt ht₀_lt_β)⟩
        have h_prod : MemLp (fun τ ↦ ⟪gγ τ, step5Ctrl X g uBar Ψ ε_bar (γ τ)⟫_ℝ) ⊤
            (volume.restrict (Ioo (-β) β)) := by
          have h_inner_m : AEStronglyMeasurable
              (fun τ ↦ ⟪gγ τ, step5Ctrl X g uBar Ψ ε_bar (γ τ)⟫_ℝ)
              (volume.restrict (Ioo (-β) β)) :=
            hgγ_top.aestronglyMeasurable.inner hA_top.aestronglyMeasurable
          have htop_g : eLpNormEssSup gγ (volume.restrict (Ioo (-β) β)) ≠ ⊤ := by
            rw [← eLpNorm_exponent_top hgγ_top.aestronglyMeasurable]
            exact hgγ_top.eLpNorm_lt_top.ne
          let Lgγ := (eLpNormEssSup gγ (volume.restrict (Ioo (-β) β))).toReal
          refine memLp_top_of_bound h_inner_m (Lgγ * max BA 0) ?_
          filter_upwards [eNorm_ae_le_eLpNormEssSup gγ (volume.restrict (Ioo (-β) β)),
            ae_restrict_mem measurableSet_Ioo] with τ hτ_g hτ_Ioo
          rw [← ofReal_norm, ← ENNReal.ofReal_toReal htop_g] at hτ_g
          have hng : ‖gγ τ‖ ≤ Lgγ := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hτ_g
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul hng ((hBA τ (Ioo_subset_Icc_self hτ_Ioo)).trans (le_max_left _ _))
              (norm_nonneg _) ENNReal.toReal_nonneg)
        have : IsFiniteMeasure (volume.restrict (Ioc 0 s_star)) := ⟨by simp⟩
        exact (h_prod.mono_measure (Measure.restrict_mono hsub_Ioo le_rfl)).integrable le_top
      exact setIntegral_mono_ae_restrict hint_lhs hint_rhs h_ae_Ioc
    have h_ftc_Ψ :
        (∫ τ in (0 : ℝ)..s_star,
          ⟪classicalXGrad X (Ψ ε_bar) (γ τ), step5Ctrl X g uBar Ψ ε_bar (γ τ)⟫_ℝ) =
          Ψ ε_bar (γ s_star) - Ψ ε_bar (γ 0) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun τ ↦ Ψ ε_bar (γ τ)) ?_ ?_
      · rw [uIcc_of_le hs_pos.le]
        exact fun τ hτ ↦ hΨγ_deriv τ ⟨by linarith [hτ.1],
          hτ.2.trans_lt (hs_Icc.2.trans_lt ht₀_lt_β)⟩
      · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs_pos.le]
        exact hint_lhs
    have h_ftc_u :
        (∫ τ in (0 : ℝ)..s_star, ⟪gγ τ, step5Ctrl X g uBar Ψ ε_bar (γ τ)⟫_ℝ) =
          uBar (γ s_star) - uBar (γ 0) := by
      have h0_β : (0 : ℝ) ∈ Icc (-β) β := ⟨by linarith, hβ_pos.le⟩
      have heq := hint_uExt 0 h0_β s_star hs_β
      change uExt (γ s_star) - uExt (γ 0) = _ at heq
      rw [huExt_eq_half (hγ_bounds s_star hs_β).2, huExt_eq_half (hγ_bounds 0 h0_β).2] at heq
      exact heq.symm
    rw [h_ftc_Ψ, h_ftc_u] at h_int_le
    have : h_diff s_star ≤ h_diff 0 := by dsimp [h_diff]; linarith
    linarith
  have hγ_mem_N_t₀ : γ t₀ ∈ N_ε := by
    have hsub_all : γ '' Icc 0 t₀ ⊆ {x ∈ ball 0 R₃ | Ψ ε_bar x < uBar x} := by
      rintro _ ⟨τ, hτ, rfl⟩
      have hτ_β : τ ∈ Icc (-β) β := ⟨by linarith [hτ.1], hτ.2.trans ht₀_lt_β.le⟩
      exact ⟨(hγ_bounds τ hτ_β).1, sub_lt_zero.mp (h_neg_Icc τ hτ)⟩
    have hpre := (convex_Icc 0 t₀).isPreconnected.image γ hγ_cont.continuousOn
    exact hpre.subset_connectedComponentIn
      ⟨0, left_mem_Icc.mpr ht₀_pos.le, hγ_0⟩ hsub_all
      (mem_image_of_mem γ (right_mem_Icc.mpr ht₀_pos.le))
  have h_upper : ‖γ t₀‖ < Real.sqrt (ε_bar / μ) := by
    simpa [Metric.mem_ball, dist_zero_right] using hN_sub ε_bar ⟨hε_bar, hε_bar_ε₃⟩ hγ_mem_N_t₀
  have h_sqrt_pos : 0 < Real.sqrt (ε_bar / μ) := Real.sqrt_pos.mpr (div_pos hε_bar hμ)
  linarith

end Step5Contradiction

/-! ### 3. Step 1 Reductions and Main Theorem (Theorem 3.1) -/

section MainTheorem

variable {m n : ℕ} {X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
variable {U : Set (EuclideanSpace ℝ (Fin n))}
variable {f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ}
variable {u : EuclideanSpace ℝ (Fin n) → ℝ}

private lemma hasWeakXGradOn_comp_add_right {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V)
    (x₀ : EuclideanSpace ℝ (Fin n)) {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} :
    HasWeakXGradOn (fun j y ↦ X j (y + x₀)) ((fun y ↦ y + x₀) ⁻¹' V)
        (fun y ↦ v (y + x₀)) (fun y ↦ g (y + x₀)) ↔
      HasWeakXGradOn X V v g := by
  let τ : EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n) :=
    MeasurableEquiv.addRight x₀
  have hmp : MeasurePreserving τ volume volume := measurePreserving_add_right volume x₀
  have hmp_res : MeasurePreserving τ (volume.restrict ((fun y ↦ y + x₀) ⁻¹' V))
      (volume.restrict V) :=
    hmp.restrict_preimage hV.measurableSet
  have hV_pre_open : IsOpen ((fun y ↦ y + x₀) ⁻¹' V) :=
    hV.preimage (continuous_id.add continuous_const)
  have hdiv_shift : ∀ (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
      (y : EuclideanSpace ℝ (Fin n)),
      horizDiv (fun j z ↦ X j (z + x₀)) ψ y =
        horizDiv X (fun z ↦ ψ (z - x₀)) (y + x₀) := fun ψ y ↦ by
    rw [horizDiv_def, horizDiv_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let G : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ ∑ j : Fin m, ψ (w - x₀) j * X j w i
    have hcomp : (fun z ↦ ∑ j : Fin m, ψ z j * X j (z + x₀) i) = fun z ↦ G (z + x₀) := by
      ext z; simp [G]
    rw [hcomp, fderiv_comp_add_right]
  constructor
  · rintro ⟨hv_loc, hg_loc, hibp⟩
    refine ⟨?_, ?_, fun φ hφ_cd hφ_cs hφ_supp ↦ ?_⟩
    · rw [locallyIntegrableOn_iff hV.isLocallyClosed]
      intro K hKV hK_cpt
      have hK_pre_cpt : IsCompact ((fun y ↦ y + x₀) ⁻¹' K) :=
        (Homeomorph.addRight x₀).isCompact_preimage.mpr hK_cpt
      have hK_pre_sub : (fun y ↦ y + x₀) ⁻¹' K ⊆ (fun y ↦ y + x₀) ⁻¹' V := preimage_mono hKV
      have hint := hv_loc.integrableOn_compact_subset hK_pre_sub hK_pre_cpt
      have hmp_K : MeasurePreserving τ (volume.restrict ((fun y ↦ y + x₀) ⁻¹' K))
          (volume.restrict K) :=
        hmp.restrict_preimage hK_cpt.measurableSet
      exact (hmp_K.integrable_comp_emb τ.measurableEmbedding).mp hint
    · rw [locallyIntegrableOn_iff hV.isLocallyClosed]
      intro K hKV hK_cpt
      have hK_pre_cpt : IsCompact ((fun y ↦ y + x₀) ⁻¹' K) :=
        (Homeomorph.addRight x₀).isCompact_preimage.mpr hK_cpt
      have hK_pre_sub : (fun y ↦ y + x₀) ⁻¹' K ⊆ (fun y ↦ y + x₀) ⁻¹' V := preimage_mono hKV
      have hint := hg_loc.integrableOn_compact_subset hK_pre_sub hK_pre_cpt
      have hmp_K : MeasurePreserving τ (volume.restrict ((fun y ↦ y + x₀) ⁻¹' K))
          (volume.restrict K) :=
        hmp.restrict_preimage hK_cpt.measurableSet
      exact (hmp_K.integrable_comp_emb τ.measurableEmbedding).mp hint
    · let ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) := fun y ↦ φ (y + x₀)
      have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ_cd.comp (contDiff_id.add contDiff_const)
      have hψ_cs : HasCompactSupport ψ := hφ_cs.comp_homeomorph (Homeomorph.addRight x₀)
      have hψ_supp : tsupport ψ ⊆ (fun y ↦ y + x₀) ⁻¹' V := by
        intro y hy
        exact hφ_supp (tsupport_comp_subset_preimage φ (f := fun z ↦ z + x₀) (by fun_prop) hy)
      have h1 := hibp ψ hψ_cd hψ_cs hψ_supp
      have h_lhs : ∫ y in (fun y ↦ y + x₀) ⁻¹' V, ⟪g (y + x₀), ψ y⟫_ℝ =
          ∫ z in V, ⟪g z, φ z⟫_ℝ :=
        hmp_res.integral_comp' (fun z ↦ ⟪g z, φ z⟫_ℝ)
      have h_rhs : ∫ y in (fun y ↦ y + x₀) ⁻¹' V,
          v (y + x₀) * horizDiv (fun j z ↦ X j (z + x₀)) ψ y =
          ∫ z in V, v z * horizDiv X φ z := by
        have heq : (fun y ↦ v (y + x₀) * horizDiv (fun j z ↦ X j (z + x₀)) ψ y) =
            (fun z ↦ v z * horizDiv X φ z) ∘ τ := by
          ext y; simp [τ, hdiv_shift, ψ]
        rw [heq]
        exact hmp_res.integral_comp' (fun z ↦ v z * horizDiv X φ z)
      rw [h_lhs, h_rhs] at h1
      exact h1
  · rintro ⟨hv_loc, hg_loc, hibp⟩
    refine ⟨?_, ?_, fun ψ hψ_cd hψ_cs hψ_supp ↦ ?_⟩
    · rw [locallyIntegrableOn_iff hV_pre_open.isLocallyClosed]
      intro K hKV hK_cpt
      have hK_im_cpt : IsCompact (τ '' K) := hK_cpt.image (Homeomorph.addRight x₀).continuous
      have hK_im_sub : τ '' K ⊆ V := by rintro _ ⟨y, hy, rfl⟩; exact hKV hy
      have hint := hv_loc.integrableOn_compact_subset hK_im_sub hK_im_cpt
      have hpre_eq : τ ⁻¹' (τ '' K) = K := τ.preimage_image K
      have hmp_K : MeasurePreserving τ (volume.restrict K) (volume.restrict (τ '' K)) := by
        have h1 := hmp.restrict_preimage hK_im_cpt.measurableSet
        rwa [hpre_eq] at h1
      exact (hmp_K.integrable_comp_emb τ.measurableEmbedding).mpr hint
    · rw [locallyIntegrableOn_iff hV_pre_open.isLocallyClosed]
      intro K hKV hK_cpt
      have hK_im_cpt : IsCompact (τ '' K) := hK_cpt.image (Homeomorph.addRight x₀).continuous
      have hK_im_sub : τ '' K ⊆ V := by rintro _ ⟨y, hy, rfl⟩; exact hKV hy
      have hint := hg_loc.integrableOn_compact_subset hK_im_sub hK_im_cpt
      have hpre_eq : τ ⁻¹' (τ '' K) = K := τ.preimage_image K
      have hmp_K : MeasurePreserving τ (volume.restrict K) (volume.restrict (τ '' K)) := by
        have h1 := hmp.restrict_preimage hK_im_cpt.measurableSet
        rwa [hpre_eq] at h1
      exact (hmp_K.integrable_comp_emb τ.measurableEmbedding).mpr hint
    · let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) := fun z ↦ ψ (z - x₀)
      have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := hψ_cd.comp (contDiff_id.sub contDiff_const)
      have hφ_cs : HasCompactSupport φ := hψ_cs.comp_homeomorph (Homeomorph.subRight x₀)
      have hφ_supp : tsupport φ ⊆ V := by
        intro z hz
        have hz' := tsupport_comp_subset_preimage ψ (f := fun w ↦ w - x₀) (by fun_prop) hz
        simpa [sub_add_cancel] using hψ_supp hz'
      have h1 := hibp φ hφ_cd hφ_cs hφ_supp
      have h_lhs : ∫ y in (fun y ↦ y + x₀) ⁻¹' V, ⟪g (y + x₀), ψ y⟫_ℝ =
          ∫ z in V, ⟪g z, φ z⟫_ℝ := by
        have heq : (fun y ↦ ⟪g (y + x₀), ψ y⟫_ℝ) = (fun z ↦ ⟪g z, φ z⟫_ℝ) ∘ τ := by
          ext y; simp [τ, φ]
        rw [heq]
        exact hmp_res.integral_comp' (fun z ↦ ⟪g z, φ z⟫_ℝ)
      have h_rhs : ∫ y in (fun y ↦ y + x₀) ⁻¹' V,
          v (y + x₀) * horizDiv (fun j z ↦ X j (z + x₀)) ψ y =
          ∫ z in V, v z * horizDiv X φ z := by
        have heq : (fun y ↦ v (y + x₀) * horizDiv (fun j z ↦ X j (z + x₀)) ψ y) =
            (fun z ↦ v z * horizDiv X φ z) ∘ τ := by
          ext y; simp [τ, hdiv_shift, φ]
        rw [heq]
        exact hmp_res.integral_comp' (fun z ↦ v z * horizDiv X φ z)
      rw [h_lhs, h_rhs]
      exact h1

/-- **Viscosity subsolution property (`arXiv:2202.14008`, Theorem 3.1, Step 1 + Step 5)**:
every absolute minimizer `u` of `f` on `U` is a viscosity subsolution to `A_f[u] = 0` on `U`. -/
theorem isViscositySubsolution_of_isAbsoluteMinimizer
    (hX1 : ConditionX1 X U) (hX2 : ConditionX2 X U)
    (hf1 : ConditionF1 U f) (hf2 : ConditionF2 U f)
    (hu : IsAbsoluteMinimizer X U f u) :
    IsViscositySubsolution X U f u := by
  have hU : IsOpen U := hX1.1.1
  refine ⟨hu.1, fun x₀ hx₀ φ hφ htouch ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  let τ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ y + x₀
  let U' : Set (EuclideanSpace ℝ (Fin n)) := τ ⁻¹' U
  let X' : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun j y ↦ X j (τ y)
  let f' : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ :=
    fun q ↦ f (τ q.1, q.2.1, q.2.2)
  let u' : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ u (τ y)
  let φ' : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ φ (τ y)
  have hU' : IsOpen U' := hU.preimage (continuous_id.add continuous_const)
  have h0' : (0 : EuclideanSpace ℝ (Fin n)) ∈ U' := by simpa [U', τ] using hx₀
  have hcc_edist_le : ∀ (V₁ V₂ : Set (EuclideanSpace ℝ (Fin n)))
      (Y₁ Y₂ : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (shift : EuclideanSpace ℝ (Fin n))
      (_ : ∀ x ∈ V₂, x - shift ∈ V₁)
      (_ : ∀ j x, Y₁ j x = Y₂ j (x + shift))
      (a b : EuclideanSpace ℝ (Fin n)),
      ccEDist Y₁ V₁ a b ≤ ccEDist Y₂ V₂ (a + shift) (b + shift) := by
    intro V₁ V₂ Y₁ Y₂ shift hV_sh hY_sh a b
    rw [ccEDist_def, ccEDist_def]
    refine le_iInf₂ fun δ ⟨γ, ⟨hδ0, A, hhoriz, hunit⟩, ha, hb⟩ ↦ ?_
    refine iInf₂_le_of_le δ ⟨fun t ↦ γ t - shift, ⟨hδ0, A, ?_, hunit⟩,
      by simp [ha], by simp [hb]⟩ le_rfl
    have hac : AbsolutelyContinuousOnInterval (fun t ↦ γ t - shift) 0 δ :=
      (((LipschitzWith.const (-shift)).lipschitzOnWith.absolutelyContinuousOnInterval
        (a := 0) (b := δ)).add hhoriz.1).congr fun t _ ↦ by
          simp [Pi.add_apply, sub_eq_neg_add]
    refine ⟨hac, fun t ht ↦ hV_sh (γ t) (hhoriz.2.1 t ht), hhoriz.2.2.1, ?_⟩
    filter_upwards [hhoriz.2.2.2] with t ht
    have hder := ht.sub_const shift
    simpa [hY_sh, sub_add_cancel] using hder
  have hcc_eq : ∀ y₁ ∈ U', ∀ y₂ ∈ U', ccEDist X' U' y₁ y₂ = ccEDist X U (τ y₁) (τ y₂) := by
    intro y₁ hy₁ y₂ hy₂
    refine le_antisymm
      (hcc_edist_le U' U X' X x₀ (fun z hz ↦ by simpa [U', τ] using hz)
        (fun _ _ ↦ rfl) y₁ y₂) ?_
    have hback := hcc_edist_le U U' X X' (-x₀)
      (fun z hz ↦ by simpa [U', τ, sub_neg_eq_add] using hz)
      (fun j z ↦ by simp [X', τ, neg_add_cancel_right]) (τ y₁) (τ y₂)
    simpa [τ, add_neg_cancel_right] using hback
  have hX1' : ConditionX1 X' U' := by
    refine ⟨⟨hU', ?_, fun j ↦ ?_, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩, ?_⟩
    · have himg : U' = (fun z ↦ z - x₀) '' U := by
        ext y
        simp only [U', τ, mem_preimage, mem_image]
        exact ⟨fun hy ↦ ⟨y + x₀, hy, add_sub_cancel_right y x₀⟩,
          by rintro ⟨x, hx, rfl⟩; simpa [sub_add_cancel] using hx⟩
      rw [himg]
      exact hX1.1.2.1.image _ (continuous_id.sub continuous_const).continuousOn
    · exact (hX1.1.2.2.1 j).comp (continuous_id.add continuous_const).continuousOn fun _ hy ↦ hy
    · rw [hcc_eq y₁ hy₁ y₂ hy₂]
      exact hX1.1.2.2.2 (τ y₁) hy₁ (τ y₂) hy₂
    · have hshift_cont : ContinuousOn
          (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ (p.1 + x₀, p.2 + x₀))
          (U' ×ˢ U') :=
        ((continuous_fst.add continuous_const).prodMk
          (continuous_snd.add continuous_const)).continuousOn
      exact (hX1.2.comp hshift_cont fun p hp ↦ ⟨hp.1, hp.2⟩).congr fun p hp ↦ by
        rw [Function.uncurry_apply_pair, Function.comp_apply, Function.uncurry_apply_pair,
          ccDist_def, ccDist_def, hcc_eq p.1 hp.1 p.2 hp.2]
  have hX2' : ConditionX2 X' U' := fun j ↦
    (hX2 j).comp (contDiff_id.add contDiff_const).contDiffOn fun _ hy ↦ hy
  have hf1' : ConditionF1 U' f' := by
    refine ⟨?_, fun y hy s p ↦ hf1.2 (τ y) hy s p⟩
    have hmap : ContDiff ℝ 2
        (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) ↦
          (τ q.1, q.2.1, q.2.2)) :=
      (contDiff_fst.add contDiff_const).prodMk contDiff_snd
    exact hf1.1.comp hmap.contDiffOn fun q hq ↦ ⟨hq.1, mem_univ _, mem_univ _⟩
  have hf2' : ConditionF2 U' f' := fun y hy s ↦ hf2 (τ y) hy s
  have hu' : IsAbsoluteMinimizer X' U' f' u' := by
    refine ⟨hu.1.comp (continuous_id.add continuous_const).continuousOn fun _ hy ↦ hy, ?_, ?_⟩
    · obtain ⟨hu_top, gu, hwgu, hgu_top⟩ := hu.2.1
      have hmp_U : MeasurePreserving (MeasurableEquiv.addRight x₀)
          (volume.restrict U') (volume.restrict U) :=
        (measurePreserving_add_right volume x₀).restrict_preimage hU.measurableSet
      exact ⟨hu_top.comp_measurePreserving hmp_U, fun y ↦ gu (τ y),
        (hasWeakXGradOn_comp_add_right hU x₀).mpr hwgu, hgu_top.comp_measurePreserving hmp_U⟩
    · intro V' hV' v' hv'_cont hv'_mem hbd'
      let V : Set (EuclideanSpace ℝ (Fin n)) := (Homeomorph.addRight x₀) '' V'
      have hV_pre : (fun y ↦ y + x₀) ⁻¹' V = V' :=
        (Homeomorph.addRight x₀).preimage_image V'
      have hV_cc : CompactlyContained V U := by
        refine ⟨(Homeomorph.addRight x₀).isOpen_image.mpr hV'.isOpen, ?_, ?_⟩
        · rw [← (Homeomorph.addRight x₀).image_closure]
          exact hV'.isCompact_closure.image (Homeomorph.addRight x₀).continuous
        · rw [← (Homeomorph.addRight x₀).image_closure]
          rintro _ ⟨y, hy, rfl⟩; exact hV'.closure_subset hy
      let v : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ v' (z - x₀)
      have hv_cont : ContinuousOn v (closure V) := by
        have hcl : closure V = (Homeomorph.addRight x₀) '' closure V' :=
          ((Homeomorph.addRight x₀).image_closure V').symm
        have hcont_sub : ContinuousOn v ((Homeomorph.addRight x₀) '' closure V') :=
          hv'_cont.comp (continuous_id.sub continuous_const).continuousOn
            fun z hz ↦ by
              rcases hz with ⟨w, hw, rfl⟩
              simpa using hw
        rwa [hcl]
      have hv_mem : MemWX1p X V ⊤ v := by
        obtain ⟨hv'_top, gv', hwgv', hgv'_top⟩ := hv'_mem
        have hwgv : HasWeakXGradOn X V v (fun z ↦ gv' (z - x₀)) := by
          have h1 : HasWeakXGradOn X' V' (fun y ↦ v (y + x₀)) (fun y ↦ gv' ((y + x₀) - x₀)) := by
            simpa [v] using hwgv'
          rw [← hV_pre] at h1
          exact (hasWeakXGradOn_comp_add_right hV_cc.isOpen x₀).mp h1
        have hmp_sub : MeasurePreserving (MeasurableEquiv.subRight x₀)
            (volume.restrict V) (volume.restrict V') := by
          have hpre_V' : (fun z ↦ z - x₀) ⁻¹' V' = V := by
            ext z
            simp only [V, Homeomorph.coe_addRight, mem_preimage, mem_image]
            exact ⟨fun hz ↦ ⟨z - x₀, hz, sub_add_cancel z x₀⟩,
              by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
          have := (measurePreserving_sub_right volume x₀).restrict_preimage hV'.isOpen.measurableSet
          rwa [hpre_V'] at this
        exact ⟨hv'_top.comp_measurePreserving hmp_sub, fun z ↦ gv' (z - x₀), hwgv,
          hgv'_top.comp_measurePreserving hmp_sub⟩
      have hbd : Set.EqOn v u (frontier V) := by
        have hfr : frontier V = (Homeomorph.addRight x₀) '' frontier V' :=
          ((Homeomorph.addRight x₀).image_frontier V').symm
        rw [hfr]
        rintro _ ⟨y, hy, rfl⟩
        simpa [v, u', τ] using hbd' hy
      have hmin := hu.2.2 V hV_cc v hv_cont hv_mem hbd
      have hmp_V : MeasurePreserving (MeasurableEquiv.addRight x₀)
          (volume.restrict V') (volume.restrict V) := by
        have := (measurePreserving_add_right volume x₀).restrict_preimage
          hV_cc.isOpen.measurableSet
        rwa [hV_pre] at this
      have heLpTop_comp : ∀ H : EuclideanSpace ℝ (Fin n) → ℝ,
          AEStronglyMeasurable H (volume.restrict V) →
          eLpNormEssSup (fun y ↦ H (y + x₀)) (volume.restrict V') =
            eLpNormEssSup H (volume.restrict V) := fun H hm ↦ by
        change eLpNormEssSup (H ∘ MeasurableEquiv.addRight x₀) (volume.restrict V') = _
        rw [← eLpNorm_exponent_top (hm.comp_measurePreserving hmp_V),
          eLpNorm_comp_measurePreserving (p := ⊤) hm hmp_V,
          eLpNorm_exponent_top hm]
      classical
      let O : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m)) :=
        U ×ˢ (Set.univ ×ˢ Set.univ)
      have hO : IsOpen O := hU.prod (isOpen_univ.prod isOpen_univ)
      let x₀_pt : O := ⟨(x₀, 0, 0), hx₀, mem_univ _, mem_univ _⟩
      let ψ_O : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → O :=
        fun q ↦ if hq : q ∈ O then ⟨q, hq⟩ else x₀_pt
      have hψ_O_meas : Measurable ψ_O :=
        Measurable.dite measurable_id measurable_const hO.measurableSet
      have hf_ext_meas : Measurable ((O.domRestrict f) ∘ ψ_O) :=
        (continuousOn_iff_continuous_domRestrict.mp hf1.continuousOn).measurable.comp hψ_O_meas
      have hf_comp_meas : ∀ {w : EuclideanSpace ℝ (Fin n) → ℝ}
          {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)},
          ContinuousOn w V → HasWeakXGradOn X V w g →
          AEStronglyMeasurable (fun z ↦ f (z, w z, g z)) (volume.restrict V) := by
        intro w g hw hg
        have hpair : AEMeasurable (fun z ↦ (z, w z, g z)) (volume.restrict V) :=
          aemeasurable_id.prodMk
            ((hw.aemeasurable hV_cc.isOpen.measurableSet).prodMk
              hg.2.1.aestronglyMeasurable.aemeasurable)
        refine (hf_ext_meas.comp_aemeasurable hpair).aestronglyMeasurable.congr ?_
        refine (ae_restrict_mem hV_cc.isOpen.measurableSet).mono fun z hz ↦ ?_
        have hmemO : (z, w z, g z) ∈ O := ⟨hV_cc.subset hz, mem_univ _, mem_univ _⟩
        simp [ψ_O, hmemO]
      have h_sup_u : supremalFunctional X' f' u' V' = supremalFunctional X f u V := by
        refine le_antisymm ?_ ?_
        · rw [supremalFunctional_def, supremalFunctional_def]
          refine le_iInf₂ fun g hg ↦ ?_
          have hg' : HasWeakXGradOn X' V' u' (fun y ↦ g (y + x₀)) := by
            rw [← hV_pre]; exact (hasWeakXGradOn_comp_add_right hV_cc.isOpen x₀).mpr hg
          refine iInf₂_le_of_le (fun y ↦ g (y + x₀)) hg' ?_
          exact le_of_eq (heLpTop_comp (fun z ↦ f (z, u z, g z))
            (hf_comp_meas (hu.1.mono hV_cc.subset) hg))
        · rw [supremalFunctional_def, supremalFunctional_def]
          refine le_iInf₂ fun g' hg' ↦ ?_
          have hg : HasWeakXGradOn X V u (fun z ↦ g' (z - x₀)) := by
            have h1 : HasWeakXGradOn X' V' (fun y ↦ u (y + x₀)) (fun y ↦ g' ((y + x₀) - x₀)) := by
              simpa using hg'
            rw [← hV_pre] at h1
            exact (hasWeakXGradOn_comp_add_right hV_cc.isOpen x₀).mp h1
          refine iInf₂_le_of_le (fun z ↦ g' (z - x₀)) hg ?_
          have heq := heLpTop_comp (fun z ↦ f (z, u z, g' (z - x₀)))
            (hf_comp_meas (hu.1.mono hV_cc.subset) hg)
          have hfun : (fun y ↦ f (y + x₀, u (y + x₀), g' ((y + x₀) - x₀))) =
              fun y ↦ f' (y, u' y, g' y) := by
            ext y; simp [f', u', τ]
          rw [hfun] at heq
          exact le_of_eq heq.symm
      have h_sup_v : supremalFunctional X' f' v' V' = supremalFunctional X f v V := by
        refine le_antisymm ?_ ?_
        · rw [supremalFunctional_def, supremalFunctional_def]
          refine le_iInf₂ fun g hg ↦ ?_
          have hg' : HasWeakXGradOn X' V' v' (fun y ↦ g (y + x₀)) := by
            have h1 : HasWeakXGradOn X' ((fun y ↦ y + x₀) ⁻¹' V)
                (fun y ↦ v (y + x₀)) (fun y ↦ g (y + x₀)) :=
              (hasWeakXGradOn_comp_add_right hV_cc.isOpen x₀).mpr hg
            simpa [hV_pre, v] using h1
          refine iInf₂_le_of_le (fun y ↦ g (y + x₀)) hg' ?_
          have heq := heLpTop_comp (fun z ↦ f (z, v z, g z))
            (hf_comp_meas (hv_cont.mono subset_closure) hg)
          have hfun : (fun y ↦ f (y + x₀, v (y + x₀), g (y + x₀))) =
              fun y ↦ f' (y, v' y, g (y + x₀)) := by
            ext y; simp [f', v, τ]
          rw [hfun] at heq
          exact le_of_eq heq
        · rw [supremalFunctional_def, supremalFunctional_def]
          refine le_iInf₂ fun g' hg' ↦ ?_
          have hg : HasWeakXGradOn X V v (fun z ↦ g' (z - x₀)) := by
            have h1 : HasWeakXGradOn X' V' (fun y ↦ v (y + x₀)) (fun y ↦ g' ((y + x₀) - x₀)) := by
              simpa [v] using hg'
            rw [← hV_pre] at h1
            exact (hasWeakXGradOn_comp_add_right hV_cc.isOpen x₀).mp h1
          refine iInf₂_le_of_le (fun z ↦ g' (z - x₀)) hg ?_
          have heq := heLpTop_comp (fun z ↦ f (z, v z, g' (z - x₀)))
            (hf_comp_meas (hv_cont.mono subset_closure) hg)
          have hfun : (fun y ↦ f (y + x₀, v (y + x₀), g' ((y + x₀) - x₀))) =
              fun y ↦ f' (y, v' y, g' y) := by
            ext y; simp [f', v, τ]
          rw [hfun] at heq
          exact le_of_eq heq.symm
      rw [h_sup_u, h_sup_v]
      exact hmin
  have hφ' : ContDiffOn ℝ 2 φ' U' :=
    hφ.comp (contDiff_id.add contDiff_const).contDiffOn fun _ hy ↦ hy
  have htouch' : TouchesFromAboveAt U' u' φ' 0 := by
    refine ⟨by simpa [φ', u', τ] using htouch.1, ?_⟩
    have h0_shift : ∀ᶠ x in 𝓝 ((0 : EuclideanSpace ℝ (Fin n)) + x₀), u x ≤ φ x := by
      simpa using htouch.2
    have hev := (continuousAt_id.add continuousAt_const).tendsto.eventually h0_shift
    simpa [u', φ', τ] using hev
  have hA' : 0 < aronssonEval X' f' φ' 0 := by
    have h1 := aronssonEval_eq_neg_inner_classicalXGrad hU'
      (fun j ↦ (hX2' j).of_le one_le_two) hf1'.contDiffOn_one hφ' h0'
    have h2 := aronssonEval_eq_neg_inner_classicalXGrad hU
      (fun j ↦ (hX2 j).of_le one_le_two) hf1.contDiffOn_one hφ hx₀
    have hXφ'_eq : ∀ y : EuclideanSpace ℝ (Fin n),
        classicalXGrad X' φ' y = classicalXGrad X φ (y + x₀) := fun y ↦ by
      ext j; simp [classicalXGrad_apply, X', φ', τ, fderiv_comp_add_right]
    have hdP'_eq : partialP f' (0, φ' 0, classicalXGrad X' φ' 0) =
        partialP f (x₀, φ x₀, classicalXGrad X φ x₀) := by
      simp [partialP_apply, f', φ', τ, hXφ'_eq 0]
    have hXh'_eq : classicalXGrad X' (fun y ↦ f' (y, φ' y, classicalXGrad X' φ' y)) 0 =
        classicalXGrad X (fun z ↦ f (z, φ z, classicalXGrad X φ z)) x₀ := by
      ext j
      let H : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ f (z, φ z, classicalXGrad X φ z)
      have hfun : (fun y ↦ f' (y, φ' y, classicalXGrad X' φ' y)) = fun y ↦ H (y + x₀) := by
        ext y; simp [H, f', φ', τ, hXφ'_eq y]
      rw [classicalXGrad_apply, classicalXGrad_apply, hfun, fderiv_comp_add_right, zero_add]
      dsimp only [H, X', τ]; rw [zero_add]
    rw [h1, hdP'_eq, hXh'_eq, ← h2]
    exact hnot
  exact not_viscositySubsolution_at_zero hU' h0' hX1' hX2' hf1' hf2' hu' hφ' htouch' hA'

/-- **Viscosity supersolution property (`arXiv:2202.14008`, Theorem 3.1, Step 1)**:
every absolute minimizer `u` of `f` on `U` is a viscosity supersolution to `A_f[u] = 0` on `U`,
obtained via reflection symmetry `-u` and `reflectHamiltonian f`. -/
theorem isViscositySupersolution_of_isAbsoluteMinimizer
    (hX1 : ConditionX1 X U) (hX2 : ConditionX2 X U)
    (hf1 : ConditionF1 U f) (hf2 : ConditionF2 U f)
    (hu : IsAbsoluteMinimizer X U f u) :
    IsViscositySupersolution X U f u := by
  rw [isViscositySupersolution_iff_neg_subsolution_reflect hX1.1.1
    (fun j ↦ (hX2 j).of_le one_le_two) hf1.contDiffOn_one]
  exact isViscositySubsolution_of_isAbsoluteMinimizer hX1 hX2 hf1.reflect hf2.reflect hu.neg_reflect

/-- **Theorem 3.1 (`arXiv:2202.14008`, line 706)**: let `U ⊆ ℝⁿ` be a domain, `X = (X₁, ..., X_m)`
be a family of `C²` vector fields satisfying `(X1)` and `(X2)`, and `f : U × ℝ × ℝᵐ → ℝ` satisfy
`(f1)` and `(f2)`. If `u ∈ W^{1,∞}_X(U)` is an absolute minimizer of the supremal functional
`F(u, V) = ‖f(x, u(x), Xu(x))‖_{L^∞(V)}`, then `u` is a viscosity solution to the Aronsson
equation `A_f[u] = 0` on `U`. -/
theorem main_theorem
    (hX1 : ConditionX1 X U) (hX2 : ConditionX2 X U)
    (hf1 : ConditionF1 U f) (hf2 : ConditionF2 U f)
    (hu : IsAbsoluteMinimizer X U f u) :
    IsViscositySolution X U f u :=
  ⟨isViscositySubsolution_of_isAbsoluteMinimizer hX1 hX2 hf1 hf2 hu,
   isViscositySupersolution_of_isAbsoluteMinimizer hX1 hX2 hf1 hf2 hu⟩

end MainTheorem

end Papers.arxiv_2202_14008
