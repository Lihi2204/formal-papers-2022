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

public import Papers.arxiv_2202_14008.HorizontalSobolev

import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Weak Horizontal Chain Rule for Smooth Postcompositions

Establishes the weak horizontal chain rule `hasWeakXGradOn_comp_contDiffOn` for functions
`u ∈ C(U) ∩ W^{1,∞}_{X,loc}(U)` postcomposed with `F ∈ C^∞(I)` via smooth Friedrichs mollification,
used in Step 4 of Pinamonti, Verzellesi, and Wang (`arXiv:2202.14008`, Section 3, lines 802–816).

## Main declarations

- `hasWeakXGradOn_comp_contDiffOn`: `HasWeakXGradOn X U (F ∘ u) (fun x ↦ deriv F (u x) • g x)`.

## Source correspondence

- Section 3, Step 4 (lines 808–816): invariance of `W^{1,∞}_X` under smooth nonlinear
  change of dependent variable `u(x) = θ(x) + G(ū(x))`.

## Formalization notes

None.
-/

@[expose] public section

open scoped ContDiff ENNReal InnerProductSpace Matrix NNReal Topology
open MeasureTheory Metric Set Filter

namespace Papers.arxiv_2202_14008

section WeakChainRule

variable {m n : ℕ} {X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
variable {U V W : Set (EuclideanSpace ℝ (Fin n))}

private lemma contDiff_of_contDiffOn_of_tsupport_subset {α : Type*} [NormedAddCommGroup α]
    [NormedSpace ℝ α] {f : EuclideanSpace ℝ (Fin n) → α} {s : Set (EuclideanSpace ℝ (Fin n))}
    (hs : IsOpen s) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f s) (hsupp : tsupport f ⊆ s) :
    ContDiff ℝ (⊤ : ℕ∞) f := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ s
  · exact hf.contDiffAt (hs.mem_nhds hx)
  · have hnot : x ∉ tsupport f := fun hm ↦ hx (hsupp hm)
    exact contDiffAt_const (c := 0).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hnot)

private lemma norm_mollifyVec_le_of_ae_norm_le (hWU : CompactlyContained W U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hg : LocallyIntegrableOn g U volume) {δ : ℝ} (hδ : 0 < δ)
    {x : EuclideanSpace ℝ (Fin n)} (hcl_W : Metric.closedBall x δ ⊆ W)
    {Lg : ℝ} (hg_ae : ∀ᵐ y ∂volume.restrict W, ‖g y‖ ≤ Lg) :
    ‖mollifyVec W δ g x‖ ≤ Lg := by
  rw [mollifyVec_eq_integral_ball hWU hg hδ hcl_W]
  have hint_g : IntegrableOn g (Metric.closedBall x δ) volume :=
    (hg.mono_set (hcl_W.trans hWU.subset)).integrableOn_isCompact (isCompact_closedBall x δ)
  have hρ_cd : Continuous (fun y ↦ rescaledMollifier
      (normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) δ (x - y)) :=
    ((contDiff_rescaledMollifier δ (contDiff_normalizedRadialBump (n := 0))).continuous).comp
      (continuous_const.sub continuous_id)
  have hρ_cs : HasCompactSupport (fun y ↦ rescaledMollifier
      (normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) δ (x - y)) :=
    (hasCompactSupport_rescaledMollifier hδ
      (fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm)).comp_homeomorph (Homeomorph.subLeft x)
  obtain ⟨M, hM⟩ := hρ_cs.exists_bound_of_continuous hρ_cd
  have hint_lhs : Integrable (fun y ↦ rescaledMollifier normalizedRadialBump δ (x - y) • g y)
      volume := by
    have hball : IntegrableOn (fun y ↦ rescaledMollifier normalizedRadialBump δ (x - y) • g y)
        (Metric.closedBall x δ) volume := by
      refine Integrable.mono' (hint_g.norm.const_mul M)
        (hρ_cd.aestronglyMeasurable.smul hint_g.aestronglyMeasurable) ?_
      filter_upwards with y
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hM y) (norm_nonneg _)
    refine (hball.integrable_indicator isClosed_closedBall.measurableSet).congr
      (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    by_cases hy : y ∈ Metric.closedBall x δ
    · simp [hy]
    · rw [Set.indicator_of_notMem hy]
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hy
      push Not at hy
      have h0 : rescaledMollifier normalizedRadialBump δ (x - y) = 0 :=
        rescaledMollifier_eq_zero_of_le_norm hδ
          (fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm) hy.le
      rw [h0, zero_smul]
  have hint_rhs : Integrable (fun y ↦ rescaledMollifier normalizedRadialBump δ (x - y) * Lg)
      volume :=
    ((integrable_rescaledMollifier hδ integrable_normalizedRadialBump).comp_sub_left x).mul_const Lg
  have h_ae_W : ∀ᵐ y ∂volume, y ∈ W → ‖g y‖ ≤ Lg :=
    (ae_restrict_iff' hWU.isOpen.measurableSet).mp hg_ae
  have hmono : ∫ y, ‖rescaledMollifier normalizedRadialBump δ (x - y) • g y‖ ≤
      ∫ y, rescaledMollifier normalizedRadialBump δ (x - y) * Lg := by
    refine integral_mono_ae hint_lhs.norm hint_rhs ?_
    filter_upwards [h_ae_W] with y hyW
    have hρ_nn : 0 ≤ rescaledMollifier normalizedRadialBump δ (x - y) :=
      rescaledMollifier_nonneg hδ.le normalizedRadialBump_nonneg (x - y)
    rw [norm_smul, Real.norm_of_nonneg hρ_nn]
    by_cases hy : y ∈ Metric.closedBall x δ
    · exact mul_le_mul_of_nonneg_left (hyW (hcl_W hy)) hρ_nn
    · rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hy
      push Not at hy
      have h0 : rescaledMollifier normalizedRadialBump δ (x - y) = 0 :=
        rescaledMollifier_eq_zero_of_le_norm hδ
          (fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm) hy.le
      rw [h0, zero_mul, zero_mul]
  have hval : ∫ y, rescaledMollifier normalizedRadialBump δ (x - y) * Lg = Lg := by
    rw [integral_mul_const, MeasureTheory.integral_sub_left_eq_self
      (rescaledMollifier normalizedRadialBump δ) volume x,
      (integral_rescaledMollifier hδ).trans integral_normalizedRadialBump, one_mul]
  exact (norm_integral_le_integral_norm _).trans (hmono.trans_eq hval)

private lemma horizDiv_smul_test (hU : IsOpen U) (hX : ∀ j, ContDiffOn ℝ 1 (X j) U)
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

private lemma exists_compactlyContained_pair_of_compact (hU : IsOpen U)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ V W : Set (EuclideanSpace ℝ (Fin n)),
      K ⊆ V ∧ CompactlyContained V W ∧ CompactlyContained W U := by
  by_cases hKne : K = ∅
  · subst hKne
    by_cases hUne : U = ∅
    · subst hUne
      exact ⟨∅, ∅, Subset.rfl, ⟨isOpen_empty, by simp, by simp⟩, ⟨isOpen_empty, by simp, by simp⟩⟩
    · obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hUne
      obtain ⟨r, hr, hW⟩ := exists_ball_compactlyContained hU hx₀
      refine ⟨Metric.ball x₀ (r / 2), Metric.ball x₀ r, empty_subset _, ?_, hW⟩
      exact CompactlyContained.ball_of_closedBall_subset
        (Metric.closedBall_subset_ball (half_lt_self hr))
  · obtain ⟨r₁, hr₁, hW_sub⟩ := hK.exists_thickening_subset_open hU hKU
    let W := Metric.thickening (r₁ / 2) K
    have hWU : CompactlyContained W U := by
      have hcl : closure W ⊆ Metric.cthickening (r₁ / 2) K :=
        Metric.closure_thickening_subset_cthickening (r₁ / 2) K
      have hcth : Metric.cthickening (r₁ / 2) K ⊆ U :=
        (Metric.cthickening_subset_thickening' hr₁ (half_lt_self hr₁) K).trans hW_sub
      exact ⟨Metric.isOpen_thickening,
        hK.cthickening.of_isClosed_subset isClosed_closure hcl, hcl.trans hcth⟩
    obtain ⟨r₂, hr₂, hV_sub⟩ := hK.exists_thickening_subset_open hWU.isOpen
      (Metric.self_subset_thickening (half_pos hr₁) K)
    let V := Metric.thickening (r₂ / 2) K
    have hKV : K ⊆ V := Metric.self_subset_thickening (half_pos hr₂) K
    have hVW : CompactlyContained V W := by
      have hcl : closure V ⊆ Metric.cthickening (r₂ / 2) K :=
        Metric.closure_thickening_subset_cthickening (r₂ / 2) K
      have hcth : Metric.cthickening (r₂ / 2) K ⊆ W :=
        (Metric.cthickening_subset_thickening' hr₂ (half_lt_self hr₂) K).trans hV_sub
      exact ⟨Metric.isOpen_thickening,
        hK.cthickening.of_isClosed_subset isClosed_closure hcl, hcl.trans hcth⟩
    exact ⟨V, W, hKV, hVW, hWU⟩

private lemma horizDiv_mul_deriv_comp (hU : IsOpen U) (hX : ∀ j, ContDiffOn ℝ 1 (X j) U)
    (hVW : CompactlyContained V W) (hWU : CompactlyContained W U)
    {I : Set ℝ} (hI : IsOpen I) {F : ℝ → ℝ} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F I)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ)
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ_one : tsupport φ ⊆ interior (χ ⁻¹' {1})) (hχ_supp : tsupport χ ⊆ V)
    {uk : EuclideanSpace ℝ (Fin n) → ℝ} (huk_cd : ContDiff ℝ (⊤ : ℕ∞) uk)
    (huk_I : ∀ x ∈ V, uk x ∈ I) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ deriv F (uk z) • φ z) ∧
      ∀ x ∈ V, horizDiv X (fun z ↦ deriv F (uk z) • φ z) x =
        deriv F (uk x) * horizDiv X φ x +
          deriv (deriv F) (uk x) * ⟪classicalXGrad X uk x, φ x⟫_ℝ := by
  have hVU : V ⊆ U := hVW.subset.trans hWU.subset
  have hF_deriv_top : ContDiffOn ℝ (⊤ : ℕ∞) (deriv F) I := hF.deriv_of_isOpen hI le_rfl
  have hF_deriv_cd : ContDiffOn ℝ 1 (deriv F) I := hF_deriv_top.of_le (by simp)
  let ηk : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ χ z * deriv F (uk z)
  have hηk_top : ContDiff ℝ (⊤ : ℕ∞) ηk := by
    have hdF_on : ContDiffOn ℝ (⊤ : ℕ∞) (deriv F ∘ uk) V :=
      hF_deriv_top.comp huk_cd.contDiffOn huk_I
    exact contDiff_of_contDiffOn_of_tsupport_subset hVW.isOpen
      (hχ_cd.contDiffOn.mul hdF_on) fun z hz ↦ hχ_supp (tsupport_mul_subset_left hz)
  have hχ_one_K : ∀ z ∈ tsupport φ, χ z = 1 := fun z hz ↦ interior_subset (hχ_one hz)
  have hψ_eq : (fun z ↦ ηk z • φ z) = fun z ↦ deriv F (uk z) • φ z := by
    ext z
    by_cases hzK : z ∈ tsupport φ
    · simp [ηk, hχ_one_K z hzK]
    · simp [image_eq_zero_of_notMem_tsupport hzK]
  refine ⟨by rw [← hψ_eq]; exact hηk_top.smul hφ_cd, fun x hx ↦ ?_⟩
  rw [← hψ_eq, horizDiv_smul_test hU hX (hηk_top.of_le (by simp))
    (hφ_cd.of_le (by simp)) (hVU hx)]
  by_cases hzK : x ∈ tsupport φ
  · have hdF_at : DifferentiableAt ℝ (deriv F) (uk x) :=
      (hF_deriv_cd.differentiableOn one_ne_zero (uk x) (huk_I x hx)).differentiableAt
        (hI.mem_nhds (huk_I x hx))
    have huk_at : DifferentiableAt ℝ uk x := (huk_cd.differentiable (by simp)) x
    have hXη_eq : classicalXGrad X ηk x = deriv (deriv F) (uk x) • classicalXGrad X uk x := by
      have hev : ηk =ᶠ[𝓝 x] deriv F ∘ uk := mem_nhds_iff.mpr
        ⟨interior (χ ⁻¹' {1}), fun y hy ↦ by simp [ηk, show χ y = 1 from interior_subset hy],
          isOpen_interior, hχ_one hzK⟩
      ext j
      rw [classicalXGrad_apply, hev.fderiv_eq, ← classicalXGrad_apply,
        classicalXGrad_comp_real X hdF_at huk_at, PiLp.smul_apply, smul_eq_mul]
    dsimp only [ηk]
    rw [hχ_one_K x hzK, one_mul, hXη_eq, inner_smul_left, conj_trivial]
  · simp [image_eq_zero_of_notMem_tsupport hzK,
      horizDiv_eq_zero_of_notMem_tsupport X hzK]

private lemma weakChainRule_smooth_diff (hX : ∀ j, ContDiffOn ℝ 1 (X j) U)
    (hVW : CompactlyContained V W) (hWU : CompactlyContained W U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u U)
    {F : ℝ → ℝ} {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hKV : tsupport φ ⊆ V)
    {uk : EuclideanSpace ℝ (Fin n) → ℝ} (huk_cd : ContDiff ℝ (⊤ : ℕ∞) uk)
    (hψk_cd : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ deriv F (uk z) • φ z))
    (hdiv_ψk_eq : ∀ x ∈ V, horizDiv X (fun z ↦ deriv F (uk z) • φ z) x =
      deriv F (uk x) * horizDiv X φ x +
        deriv (deriv F) (uk x) * ⟪classicalXGrad X uk x, φ x⟫_ℝ) :
    ∫ x in V, (uk x - u x) * (deriv F (uk x) * horizDiv X φ x +
      deriv (deriv F) (uk x) * ⟪classicalXGrad X uk x, φ x⟫_ℝ) =
    (∫ x in V, uk x * (deriv F (uk x) * horizDiv X φ x +
      deriv (deriv F) (uk x) * ⟪classicalXGrad X uk x, φ x⟫_ℝ)) -
    ∫ x in V, u x * (deriv F (uk x) * horizDiv X φ x +
      deriv (deriv F) (uk x) * ⟪classicalXGrad X uk x, φ x⟫_ℝ) := by
  have hVU : V ⊆ U := hVW.subset.trans hWU.subset
  let ψk : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) := fun z ↦ deriv F (uk z) • φ z
  have hd_cont : Continuous (horizDiv X ψk) := by
    have hdiv_eq : horizDiv X ψk = fun x ↦ ∑ i : Fin n,
        fderiv ℝ (fun y ↦ ∑ j : Fin m, ψk y j * X j y i) x (EuclideanSpace.single i 1) :=
      funext fun x ↦ horizDiv_def X ψk x
    have hterm_cont : ∀ i : Fin n, Continuous
        (fun x ↦ fderiv ℝ (fun y ↦ ∑ j : Fin m, ψk y j * X j y i) x
          (EuclideanSpace.single i 1)) := fun i ↦ by
      have hsum_cd : ContDiff ℝ 1 (fun y ↦ ∑ j : Fin m, ψk y j * X j y i) := by
        have hmul_on : ContDiffOn ℝ 1 (fun y ↦ ∑ j : Fin m, ψk y j * X j y i) V := by
          refine ContDiffOn.sum fun j _ ↦ ?_
          have h1' : ContDiff ℝ 1 (fun y ↦ ψk y j) :=
            (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff.comp
              (hψk_cd.of_le (by simp))
          have h2' : ContDiffOn ℝ 1 (fun y ↦ X j y i) V :=
            (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp_contDiffOn
              ((hX j).mono hVU)
          exact h1'.contDiffOn.mul h2'
        rw [contDiff_iff_contDiffAt]
        intro x
        by_cases hxV : x ∈ V
        · exact hmul_on.contDiffAt (hVW.isOpen.mem_nhds hxV)
        · have hxK : x ∉ tsupport φ := fun hm ↦ hxV (hKV hm)
          have hev : (fun y ↦ ∑ j : Fin m, ψk y j * X j y i) =ᶠ[𝓝 x] 0 :=
            (notMem_tsupport_iff_eventuallyEq.mp hxK).mono fun y hy ↦ by
              simp [ψk, hy]
          exact contDiffAt_const (c := 0).congr_of_eventuallyEq hev
      exact (hsum_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hsum_cont : ∀ s : Finset (Fin n), Continuous
        (fun x ↦ ∑ i ∈ s, fderiv ℝ (fun y ↦ ∑ j : Fin m, ψk y j * X j y i) x
          (EuclideanSpace.single i 1)) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hterm_cont a).add ih
    rw [hdiv_eq]
    exact hsum_cont Finset.univ
  have hint1 : IntegrableOn (fun x ↦ uk x * horizDiv X ψk x) V :=
    (ContinuousOn.integrableOn_compact hVW.isCompact_closure
      (huk_cd.continuous.mul hd_cont).continuousOn).mono_set subset_closure
  have hint2 : IntegrableOn (fun x ↦ u x * horizDiv X ψk x) V :=
    (ContinuousOn.integrableOn_compact hVW.isCompact_closure
      ((hu.mono (hVW.closure_subset.trans hWU.subset)).mul hd_cont.continuousOn)).mono_set
      subset_closure
  have hint1' : IntegrableOn (fun x ↦ uk x * (deriv F (uk x) * horizDiv X φ x +
      deriv (deriv F) (uk x) * ⟪classicalXGrad X uk x, φ x⟫_ℝ)) V :=
    hint1.congr_fun (fun x hx ↦ by dsimp only [ψk]; rw [hdiv_ψk_eq x hx])
      hVW.isOpen.measurableSet
  have hint2' : IntegrableOn (fun x ↦ u x * (deriv F (uk x) * horizDiv X φ x +
      deriv (deriv F) (uk x) * ⟪classicalXGrad X uk x, φ x⟫_ℝ)) V :=
    hint2.congr_fun (fun x hx ↦ by dsimp only [ψk]; rw [hdiv_ψk_eq x hx])
      hVW.isOpen.measurableSet
  rw [← integral_sub hint1' hint2']
  refine setIntegral_congr_fun hVW.isOpen.measurableSet fun x _ ↦ by ring

private lemma hasCompactSupport_smul_fun {α β : Type*} [TopologicalSpace α] [Zero β]
    [SMulWithZero ℝ β] {c : α → ℝ} {φ : α → β} (hφ : HasCompactSupport φ) :
    HasCompactSupport (fun z ↦ c z • φ z) :=
  hφ.mono' ((subset_tsupport φ).trans' fun _ hz ↦ Function.support_smul_subset_right c φ hz)

private lemma weakChainRule_smooth_h2 (hVW : CompactlyContained V W) (hWU : CompactlyContained W U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hwg : HasWeakXGradOn X U u g)
    {F : ℝ → ℝ} {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hφ_cs : HasCompactSupport φ) (hKV : tsupport φ ⊆ V)
    {uk : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψk_cd : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ deriv F (uk z) • φ z))
    (hdiv_ψk_eq : ∀ x ∈ V, horizDiv X (fun z ↦ deriv F (uk z) • φ z) x =
      deriv F (uk x) * horizDiv X φ x +
        deriv (deriv F) (uk x) * ⟪classicalXGrad X uk x, φ x⟫_ℝ) :
    ∫ x in V, deriv F (uk x) * ⟪g x, φ x⟫_ℝ =
      -(∫ x in V, u x * (deriv F (uk x) * horizDiv X φ x +
        deriv (deriv F) (uk x) * ⟪classicalXGrad X uk x, φ x⟫_ℝ)) := by
  have hVU : V ⊆ U := hVW.subset.trans hWU.subset
  have hψk_cs : HasCompactSupport (fun z ↦ deriv F (uk z) • φ z) :=
    hasCompactSupport_smul_fun hφ_cs
  have hψk_suppV : tsupport (fun z ↦ deriv F (uk z) • φ z) ⊆ V :=
    (tsupport_smul_subset_right _ _).trans hKV
  have h2 := hwg.2.2 (fun z ↦ deriv F (uk z) • φ z) hψk_cd hψk_cs (hψk_suppV.trans hVU)
  have h2_lhs : ∫ x in U, u x * horizDiv X (fun z ↦ deriv F (uk z) • φ z) x =
      ∫ x in V, u x * (deriv F (uk x) * horizDiv X φ x +
        deriv (deriv F) (uk x) * ⟪classicalXGrad X uk x, φ x⟫_ℝ) := by
    have hU0 : ∫ x in U, u x * horizDiv X (fun z ↦ deriv F (uk z) • φ z) x =
        ∫ x, u x * horizDiv X (fun z ↦ deriv F (uk z) • φ z) x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxU ↦ by
        have hxK : x ∉ tsupport φ := fun hm ↦ hxU (hVU (hKV hm))
        have hxK' : x ∉ tsupport (fun z ↦ deriv F (uk z) • φ z) :=
          fun hm ↦ hxK (tsupport_smul_subset_right _ _ hm)
        simp [horizDiv_eq_zero_of_notMem_tsupport X hxK']
    have hV0 : ∫ x in V, u x * (deriv F (uk x) * horizDiv X φ x +
          deriv (deriv F) (uk x) * ⟪classicalXGrad X uk x, φ x⟫_ℝ) =
        ∫ x, u x * (deriv F (uk x) * horizDiv X φ x +
          deriv (deriv F) (uk x) * ⟪classicalXGrad X uk x, φ x⟫_ℝ) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxV ↦ by
        have hxK : x ∉ tsupport φ := fun hm ↦ hxV (hKV hm)
        simp [horizDiv_eq_zero_of_notMem_tsupport X hxK, image_eq_zero_of_notMem_tsupport hxK]
    rw [hU0, hV0]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only
      by_cases hx : x ∈ V
      · rw [hdiv_ψk_eq x hx]
      · have hxK : x ∉ tsupport φ := fun hm ↦ hx (hKV hm)
        have hxK' : x ∉ tsupport (fun z ↦ deriv F (uk z) • φ z) :=
          fun hm ↦ hxK (tsupport_smul_subset_right _ _ hm)
        simp [horizDiv_eq_zero_of_notMem_tsupport X hxK',
          horizDiv_eq_zero_of_notMem_tsupport X hxK,
          image_eq_zero_of_notMem_tsupport hxK])
  have h2_rhs : ∫ x in U, ⟪g x, deriv F (uk x) • φ x⟫_ℝ =
      ∫ x in V, deriv F (uk x) * ⟪g x, φ x⟫_ℝ := by
    have hU0 : ∫ x in U, ⟪g x, deriv F (uk x) • φ x⟫_ℝ =
        ∫ x, ⟪g x, deriv F (uk x) • φ x⟫_ℝ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxU ↦ by
        have hxK : x ∉ tsupport φ := fun hm ↦ hxU (hVU (hKV hm))
        simp [image_eq_zero_of_notMem_tsupport hxK]
    have hV0 : ∫ x in V, deriv F (uk x) * ⟪g x, φ x⟫_ℝ =
        ∫ x, deriv F (uk x) * ⟪g x, φ x⟫_ℝ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxV ↦ by
        have hxK : x ∉ tsupport φ := fun hm ↦ hxV (hKV hm)
        simp [image_eq_zero_of_notMem_tsupport hxK]
    rw [hU0, hV0]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_smul_right _ _ _)
  calc ∫ x in V, deriv F (uk x) * ⟪g x, φ x⟫_ℝ
      = ∫ x in U, ⟪g x, deriv F (uk x) • φ x⟫_ℝ := h2_rhs.symm
    _ = -(∫ x in U, u x * horizDiv X (fun z ↦ deriv F (uk z) • φ z) x) := h2
    _ = -(∫ x in V, u x * (deriv F (uk x) * horizDiv X φ x +
          deriv (deriv F) (uk x) * ⟪classicalXGrad X uk x, φ x⟫_ℝ)) :=
        congrArg Neg.neg h2_lhs

private lemma weakChainRule_smooth_ibp (hU : IsOpen U) (hX : ∀ j, ContDiffOn ℝ 1 (X j) U)
    (hVW : CompactlyContained V W) (hWU : CompactlyContained W U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hwg : HasWeakXGradOn X U u g)
    {I : Set ℝ} (hI : IsOpen I) {F : ℝ → ℝ} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F I)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cs : HasCompactSupport φ) (hKV : tsupport φ ⊆ V)
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ_one : tsupport φ ⊆ interior (χ ⁻¹' {1})) (hχ_supp : tsupport χ ⊆ V)
    {uk : EuclideanSpace ℝ (Fin n) → ℝ} (huk_cd : ContDiff ℝ (⊤ : ℕ∞) uk)
    (huk_I : ∀ x ∈ V, uk x ∈ I) :
    ∫ x in V, F (uk x) * horizDiv X φ x =
      (∫ x in V, (uk x - u x) *
        (deriv F (uk x) * horizDiv X φ x +
          deriv (deriv F) (uk x) *
            ⟪classicalXGrad X uk x, φ x⟫_ℝ)) -
      ∫ x in V, deriv F (uk x) * ⟪g x, φ x⟫_ℝ := by
  have hVU : V ⊆ U := hVW.subset.trans hWU.subset
  have hF1 : ContDiffOn ℝ 1 F I := hF.of_le (by simp)
  have hFuk_cd : ContDiffOn ℝ 1 (F ∘ uk) V :=
    hF1.comp (huk_cd.of_le (by simp)).contDiffOn huk_I
  have hweak_Fuk := hasWeakXGradOn_of_contDiffOn hVW.isOpen (fun j ↦ (hX j).mono hVU) hFuk_cd
  have h1 := hweak_Fuk.2.2 φ hφ_cd hφ_cs hKV
  have h1_rhs : ∫ x in V, ⟪classicalXGrad X (F ∘ uk) x, φ x⟫_ℝ =
      ∫ x in V, deriv F (uk x) * ⟪classicalXGrad X uk x, φ x⟫_ℝ := by
    refine setIntegral_congr_fun hVW.isOpen.measurableSet fun x hx ↦ ?_
    have hF_at : DifferentiableAt ℝ F (uk x) :=
      (hF1.differentiableOn one_ne_zero (uk x) (huk_I x hx)).differentiableAt
        (hI.mem_nhds (huk_I x hx))
    have huk_at : DifferentiableAt ℝ uk x := (huk_cd.differentiable (by simp)) x
    rw [classicalXGrad_comp_real X hF_at huk_at, inner_smul_left, conj_trivial]
  obtain ⟨hψk_cd, hdiv_ψk_eq⟩ := horizDiv_mul_deriv_comp hU hX hVW hWU hI hF
    hφ_cd hχ_cd hχ_one hχ_supp huk_cd huk_I
  have h3_uk := hasWeakXGradOn_of_contDiffOn hVW.isOpen (fun j ↦ (hX j).mono hVU)
    ((huk_cd.of_le (by simp)).contDiffOn (s := V))
  have h3 := h3_uk.2.2 (fun z ↦ deriv F (uk z) • φ z) hψk_cd
    (hasCompactSupport_smul_fun hφ_cs) ((tsupport_smul_subset_right _ _).trans hKV)
  have h3_lhs : ∫ x in V, uk x * horizDiv X (fun z ↦ deriv F (uk z) • φ z) x =
      ∫ x in V, uk x * (deriv F (uk x) * horizDiv X φ x +
        deriv (deriv F) (uk x) * ⟪classicalXGrad X uk x, φ x⟫_ℝ) :=
    setIntegral_congr_fun hVW.isOpen.measurableSet fun x hx ↦ by rw [hdiv_ψk_eq x hx]
  have h3_rhs : ∫ x in V, ⟪classicalXGrad X uk x, deriv F (uk x) • φ x⟫_ℝ =
      ∫ x in V, deriv F (uk x) * ⟪classicalXGrad X uk x, φ x⟫_ℝ :=
    setIntegral_congr_fun hVW.isOpen.measurableSet fun x _ ↦ real_inner_smul_right _ _ _
  have hint_diff := weakChainRule_smooth_diff hX hVW hWU hu hKV huk_cd hψk_cd hdiv_ψk_eq
  have h2' := weakChainRule_smooth_h2 hVW hWU hwg hφ_cs hKV hψk_cd hdiv_ψk_eq
  dsimp only [Function.comp_apply] at h1
  have h1' : ∫ x in V, F (uk x) * horizDiv X φ x =
      -(∫ x in V, deriv F (uk x) * ⟪classicalXGrad X uk x, φ x⟫_ℝ) := by
    calc ∫ x in V, F (uk x) * horizDiv X φ x
        = -(∫ x in V, ⟪classicalXGrad X (F ∘ uk) x, φ x⟫_ℝ) := neg_eq_iff_eq_neg.mp h1.symm
      _ = -(∫ x in V, deriv F (uk x) * ⟪classicalXGrad X uk x, φ x⟫_ℝ) :=
          congrArg Neg.neg h1_rhs
  have h3' : -(∫ x in V, deriv F (uk x) * ⟪classicalXGrad X uk x, φ x⟫_ℝ) =
      ∫ x in V, uk x * (deriv F (uk x) * horizDiv X φ x +
        deriv (deriv F) (uk x) * ⟪classicalXGrad X uk x, φ x⟫_ℝ) := by
    calc -(∫ x in V, deriv F (uk x) * ⟪classicalXGrad X uk x, φ x⟫_ℝ)
        = -(∫ x in V, ⟪classicalXGrad X uk x, deriv F (uk x) • φ x⟫_ℝ) :=
            congrArg Neg.neg h3_rhs.symm
      _ = ∫ x in V, uk x * horizDiv X (fun z ↦ deriv F (uk z) • φ z) x :=
            (neg_eq_iff_eq_neg.mp h3.symm).symm
      _ = ∫ x in V, uk x * (deriv F (uk x) * horizDiv X φ x +
            deriv (deriv F) (uk x) * ⟪classicalXGrad X uk x, φ x⟫_ℝ) := h3_lhs
  calc ∫ x in V, F (uk x) * horizDiv X φ x
      = -(∫ x in V, deriv F (uk x) * ⟪classicalXGrad X uk x, φ x⟫_ℝ) := h1'
    _ = (∫ x in V, uk x * (deriv F (uk x) * horizDiv X φ x +
          deriv (deriv F) (uk x) * ⟪classicalXGrad X uk x, φ x⟫_ℝ)) -
        (∫ x in V, u x * (deriv F (uk x) * horizDiv X φ x +
          deriv (deriv F) (uk x) * ⟪classicalXGrad X uk x, φ x⟫_ℝ)) -
        ∫ x in V, deriv F (uk x) * ⟪g x, φ x⟫_ℝ := by
        rw [h3', h2']; ring
    _ = (∫ x in V, (uk x - u x) * (deriv F (uk x) * horizDiv X φ x +
          deriv (deriv F) (uk x) * ⟪classicalXGrad X uk x, φ x⟫_ℝ)) -
        ∫ x in V, deriv F (uk x) * ⟪g x, φ x⟫_ℝ :=
        congrArg (· - ∫ x in V, deriv F (uk x) * ⟪g x, φ x⟫_ℝ) hint_diff.symm

private lemma weakChainRule_mollified_ibp (hU : IsOpen U) (hX : ∀ j, ContDiffOn ℝ 1 (X j) U)
    (hVW : CompactlyContained V W) (hWU : CompactlyContained W U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hwg : HasWeakXGradOn X U u g)
    {I : Set ℝ} (hI : IsOpen I) {F : ℝ → ℝ} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F I)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cs : HasCompactSupport φ) (hKV : tsupport φ ⊆ V)
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ_one : tsupport φ ⊆ interior (χ ⁻¹' {1})) (hχ_supp : tsupport χ ⊆ V)
    {δ : ℝ} (hδ : 0 < δ) (huk_I : ∀ x ∈ V, mollifyScalar W δ u x ∈ I) :
    ∫ x in V, F (mollifyScalar W δ u x) * horizDiv X φ x =
      (∫ x in V, (mollifyScalar W δ u x - u x) *
        (deriv F (mollifyScalar W δ u x) * horizDiv X φ x +
          deriv (deriv F) (mollifyScalar W δ u x) *
            ⟪classicalXGrad X (mollifyScalar W δ u) x, φ x⟫_ℝ)) -
      ∫ x in V, deriv F (mollifyScalar W δ u x) * ⟪g x, φ x⟫_ℝ :=
  weakChainRule_smooth_ibp hU hX hVW hWU hu hwg hI hF hφ_cd hφ_cs hKV hχ_cd hχ_one hχ_supp
    (contDiff_mollifyScalar_of_continuousOn hWU hu hδ) huk_I

/-- **Weak horizontal chain rule**: if `U` is open, `X_j ∈ C¹(U)`, `u ∈ C(U) ∩ W^{1,∞}_{X,loc}(U)`
with weak horizontal gradient `g`, `u(U) ⊆ I` for an open set `I ⊆ ℝ`, and `F ∈ C^∞(I)`, then
`F ∘ u` has weak horizontal gradient `x ↦ deriv F (u x) • g x` on `U`. -/
theorem hasWeakXGradOn_comp_contDiffOn (hU : IsOpen U) (hX : ∀ j, ContDiffOn ℝ 1 (X j) U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hwg : HasWeakXGradOn X U u g) (hloc : MemWX1pLoc X U ⊤ u)
    {I : Set ℝ} (hI : IsOpen I) (huI : ∀ x ∈ U, u x ∈ I)
    {F : ℝ → ℝ} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F I) :
    HasWeakXGradOn X U (F ∘ u) (fun x ↦ deriv F (u x) • g x) := by
  have hF1 : ContDiffOn ℝ 1 F I := hF.of_le (by simp)
  have hF_deriv_top : ContDiffOn ℝ (⊤ : ℕ∞) (deriv F) I := hF.deriv_of_isOpen hI le_rfl
  have hF_deriv_cd : ContDiffOn ℝ 1 (deriv F) I := hF_deriv_top.of_le (by simp)
  have hF_deriv2_cont : ContinuousOn (deriv (deriv F)) I :=
    (hF_deriv_cd.continuousOn_derivWithin hI.uniqueDiffOn le_rfl).congr
      fun y hy ↦ (derivWithin_of_isOpen hI hy).symm
  have hdFu_cont : ContinuousOn (fun x ↦ deriv F (u x)) U :=
    hF_deriv_cd.continuousOn.comp hu huI
  have hloc_smul : LocallyIntegrableOn (fun x ↦ deriv F (u x) • g x) U := by
    rw [locallyIntegrableOn_iff hU.isLocallyClosed]
    intro K hKU hK_cpt
    obtain ⟨B, hB⟩ := hK_cpt.exists_bound_of_continuousOn (hdFu_cont.mono hKU)
    have hgK := hwg.2.1.integrableOn_compact_subset hKU hK_cpt
    refine (hgK.norm.const_mul (max B 0)).mono'
      (((hdFu_cont.mono hKU).aestronglyMeasurable hK_cpt.measurableSet).smul
        hgK.aestronglyMeasurable) ?_
    rw [ae_restrict_iff' hK_cpt.measurableSet]
    exact Eventually.of_forall fun x hx ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((hB x hx).trans (le_max_left _ _)) (norm_nonneg _)
  refine ⟨(hF1.continuousOn.comp hu huI).locallyIntegrableOn hU.measurableSet,
    hloc_smul, fun φ hφ_cd hφ_cs hφ_supp ↦ ?_⟩
  let K := tsupport φ
  have hK_cpt : IsCompact K := hφ_cs
  obtain ⟨V, W, hKV, hVW, hWU⟩ := exists_compactlyContained_pair_of_compact hU hK_cpt hφ_supp
  have hVU : V ⊆ U := hVW.subset.trans hWU.subset
  obtain ⟨χ, hχ_cd, _, hχ_one, _, hχ_supp⟩ := hK_cpt.exists_contDiff_cutoff hVW.isOpen hKV
  obtain ⟨δ_comm, hδ_comm, w, hw_nonneg, hw_mono, _, hcomm⟩ :=
    exists_friedrichs_commutator_modulus hU hX hVW hWU hu hwg
  obtain ⟨δ_th, hδ_th, hδ_thW⟩ := hVW.isCompact_closure.exists_cthickening_subset_open
    hWU.isOpen hVW.closure_subset
  have hW_img_cpt : IsCompact (u '' closure W) :=
    hWU.isCompact_closure.image_of_continuousOn (hu.mono hWU.closure_subset)
  obtain ⟨η, hη_pos, hηI⟩ := hW_img_cpt.exists_cthickening_subset_open hI
    (image_subset_iff.mpr fun x hx ↦ huI x (hWU.closure_subset hx))
  let J : Set ℝ := Metric.cthickening η (u '' closure W)
  have hJ_cpt : IsCompact J := hW_img_cpt.cthickening
  obtain ⟨B_F, hB_F⟩ := hJ_cpt.exists_bound_of_continuousOn (hF1.continuousOn.mono hηI)
  obtain ⟨B_dF, hB_dF⟩ := hJ_cpt.exists_bound_of_continuousOn (hF_deriv_cd.continuousOn.mono hηI)
  obtain ⟨B_ddF, hB_ddF⟩ := hJ_cpt.exists_bound_of_continuousOn (hF_deriv2_cont.mono hηI)
  have hunif := tendstoUniformlyOn_mollifyScalar hVW hWU hu
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  have hunif_η := hunif η hη_pos
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hunif_η
  obtain ⟨δ_unif, hδ_unif, hδ_unif_bound⟩ := hunif_η
  let δ₀ : ℝ := min (min δ_comm δ_th) δ_unif
  have hδ₀ : 0 < δ₀ := lt_min (lt_min hδ_comm hδ_th) hδ_unif
  let δ : ℕ → ℝ := fun k ↦ δ₀ / ((k : ℝ) + 2)
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by dsimp [δ]; positivity
  have hδ_lt_δ₀ : ∀ k, δ k < δ₀ := fun k ↦ by
    dsimp [δ]; exact div_lt_self hδ₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hδ_tend : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have huk_close : ∀ k, ∀ x ∈ closure V, dist (u x) (mollifyScalar W (δ k) u x) < η :=
    fun k x hx ↦ hδ_unif_bound
      (by
        rw [Real.dist_eq, sub_zero, abs_of_pos (hδ_pos k)]
        exact (hδ_lt_δ₀ k).trans_le (min_le_right _ _))
      (hδ_pos k) x hx
  have huk_memJ : ∀ k, ∀ x ∈ closure V, mollifyScalar W (δ k) u x ∈ J := fun k x hx ↦ by
    refine Metric.mem_cthickening_of_dist_le _ (u x) η (u '' closure W)
      (mem_image_of_mem u (subset_closure (hVW.closure_subset hx))) ?_
    rw [dist_comm]; exact (huk_close k x hx).le
  have huk_tend_V : TendstoUniformlyOn (fun k ↦ mollifyScalar W (δ k) u) u atTop (closure V) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within δ hδ_tend
      (Eventually.of_forall fun k ↦ hδ_pos k)).eventually (hunif ε hε)
  obtain ⟨_, gW, hwgW, hgW_top⟩ := hloc W hWU
  have hgW_ae_eq : gW =ᵐ[volume.restrict W] g :=
    hasWeakXGradOn_unique_ae hWU.isOpen hwgW (hwg.mono hWU.subset)
  have hg_top_W : MemLp g ⊤ (volume.restrict W) := hgW_top.ae_eq hgW_ae_eq
  have htop_W : eLpNormEssSup g (volume.restrict W) ≠ ⊤ := by
    rw [← eLpNorm_exponent_top hg_top_W.aestronglyMeasurable]; exact hg_top_W.eLpNorm_lt_top.ne
  let Lg : ℝ := (eLpNormEssSup g (volume.restrict W)).toReal
  have hLg0 : 0 ≤ Lg := ENNReal.toReal_nonneg
  have hg_ae_Lg : ∀ᵐ y ∂volume.restrict W, ‖g y‖ ≤ Lg := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup g (volume.restrict W)] with y hy
    rw [← ofReal_norm, ← ENNReal.ofReal_toReal htop_W] at hy
    exact (ENNReal.ofReal_le_ofReal_iff hLg0).mp hy
  have hg_ae_V : ∀ᵐ x ∂volume.restrict V, ‖g x‖ ≤ Lg :=
    ae_restrict_of_ae_restrict_of_subset hVW.subset hg_ae_Lg
  have hw0_nn : 0 ≤ w (δ 0) := hw_nonneg (δ 0) (hδ_pos 0)
  have hXuk_bdd : ∀ k, ∀ x ∈ V,
      ‖classicalXGrad X (mollifyScalar W (δ k) u) x‖ ≤ Lg + w (δ 0) := fun k x hx ↦ by
    have hcl_W : Metric.closedBall x (δ k) ⊆ W := fun z hz ↦ hδ_thW <|
      Metric.mem_cthickening_of_dist_le z x δ_th (closure V) (subset_closure hx)
        ((Metric.mem_closedBall.mp hz).trans ((hδ_lt_δ₀ k).le.trans
          ((min_le_left _ _).trans (min_le_right _ _))))
    have hm_le := norm_mollifyVec_le_of_ae_norm_le hWU hwg.2.1 (hδ_pos k) hcl_W hg_ae_Lg
    have hc_le := hcomm (δ k) ⟨hδ_pos k, (hδ_lt_δ₀ k).trans_le
      ((min_le_left _ _).trans (min_le_left _ _))⟩ x hx
    have hw_le : w (δ k) ≤ w (δ 0) := hw_mono (hδ_pos k) (hδ_pos 0) (by
      dsimp [δ]; gcongr; linarith [Nat.cast_nonneg (α := ℝ) k])
    calc ‖classicalXGrad X (mollifyScalar W (δ k) u) x‖
        = ‖(classicalXGrad X (mollifyScalar W (δ k) u) x - mollifyVec W (δ k) g x) +
            mollifyVec W (δ k) g x‖ := by rw [sub_add_cancel]
      _ ≤ ‖classicalXGrad X (mollifyScalar W (δ k) u) x - mollifyVec W (δ k) g x‖ +
            ‖mollifyVec W (δ k) g x‖ := norm_add_le _ _
      _ ≤ w (δ k) + Lg := add_le_add hc_le hm_le
      _ ≤ w (δ 0) + Lg := by gcongr
      _ = Lg + w (δ 0) := add_comm _ _
  have hV_fin : volume V < ⊤ :=
    (measure_mono subset_closure).trans_lt hVW.isCompact_closure.measure_lt_top
  have : IsFiniteMeasure (volume.restrict V) := ⟨by simp [hV_fin]⟩
  obtain ⟨B_φ, hB_φ⟩ := hK_cpt.exists_bound_of_continuousOn hφ_cd.continuous.continuousOn
  have hφ_bdd : ∀ x : EuclideanSpace ℝ (Fin n), ‖φ x‖ ≤ max B_φ 0 := fun x ↦ by
    by_cases hxK : x ∈ K
    · exact (hB_φ x hxK).trans (le_max_left _ _)
    · simp [image_eq_zero_of_notMem_tsupport hxK]
  have hdiv_cont_U : ContinuousOn (horizDiv X φ) U := by
    have hdiv_eq : horizDiv X φ = fun x ↦ ∑ i : Fin n,
        fderiv ℝ (fun y ↦ ∑ j : Fin m, φ y j * X j y i) x (EuclideanSpace.single i 1) :=
      funext fun x ↦ horizDiv_def X φ x
    have hterm_on : ∀ i : Fin n, ContinuousOn
        (fun x ↦ fderiv ℝ (fun y ↦ ∑ j : Fin m, φ y j * X j y i) x
          (EuclideanSpace.single i 1)) U := fun i ↦ by
      have hsum_cd : ContDiffOn ℝ 1 (fun y ↦ ∑ j : Fin m, φ y j * X j y i) U := by
        refine ContDiffOn.sum fun j _ ↦ ?_
        have h1 : ContDiff ℝ 1 (fun y ↦ φ y j) :=
          (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff.comp
            (hφ_cd.of_le (by simp))
        have h2 : ContDiffOn ℝ 1 (fun y ↦ X j y i) U :=
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp_contDiffOn (hX j)
        exact h1.contDiffOn.mul h2
      exact (hsum_cd.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
    have hsum_on : ∀ s : Finset (Fin n), ContinuousOn
        (fun x ↦ ∑ i ∈ s, fderiv ℝ (fun y ↦ ∑ j : Fin m, φ y j * X j y i) x
          (EuclideanSpace.single i 1)) U := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hterm_on a).add ih
    rw [hdiv_eq]
    exact hsum_on Finset.univ
  obtain ⟨B_div0, hB_div0⟩ := hVW.isCompact_closure.exists_bound_of_continuousOn
    (hdiv_cont_U.mono (hVW.closure_subset.trans hWU.subset))
  let B_div : ℝ := max B_div0 0
  have hB_div : ∀ x ∈ V, |horizDiv X φ x| ≤ B_div := fun x hx ↦
    (hB_div0 x (subset_closure hx)).trans (le_max_left _ _)
  have hlim1 : Tendsto (fun k ↦ ∫ x in V, F (mollifyScalar W (δ k) u x) * horizDiv X φ x)
      atTop (𝓝 (∫ x in V, F (u x) * horizDiv X φ x)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ ↦ max B_F 0 * B_div)
      (fun k ↦ ?_) (integrable_const _) (fun k ↦ ?_) ?_
    · have huk_cd : ContDiff ℝ (⊤ : ℕ∞) (mollifyScalar W (δ k) u) :=
        contDiff_mollifyScalar_of_continuousOn hWU hu (hδ_pos k)
      have hFuk_cd : ContDiffOn ℝ 1 (F ∘ mollifyScalar W (δ k) u) V :=
        hF1.comp (huk_cd.of_le (by simp)).contDiffOn
          fun x hx ↦ hηI (huk_memJ k x (subset_closure hx))
      exact (hFuk_cd.continuousOn.aestronglyMeasurable hVW.isOpen.measurableSet).mul
        ((hdiv_cont_U.mono hVU).aestronglyMeasurable hVW.isOpen.measurableSet)
    · rw [ae_restrict_iff' hVW.isOpen.measurableSet]
      refine Eventually.of_forall fun x hx ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((hB_F _ (huk_memJ k x (subset_closure hx))).trans (le_max_left _ _))
        (hB_div x hx) (abs_nonneg _) (le_max_right _ _)
    · rw [ae_restrict_iff' hVW.isOpen.measurableSet]
      refine Eventually.of_forall fun x hx ↦ ?_
      have hpt : Tendsto (fun k ↦ mollifyScalar W (δ k) u x) atTop (𝓝 (u x)) :=
        huk_tend_V.tendsto_at (subset_closure hx)
      have hF_at : ContinuousAt F (u x) :=
        hF1.continuousOn.continuousAt (hI.mem_nhds (huI x (hVU hx)))
      exact (hF_at.tendsto.comp hpt).mul_const _
  have hlim2 : Tendsto (fun k ↦
      ∫ x in V, (mollifyScalar W (δ k) u x - u x) *
        (deriv F (mollifyScalar W (δ k) u x) * horizDiv X φ x +
          deriv (deriv F) (mollifyScalar W (δ k) u x) *
            ⟪classicalXGrad X (mollifyScalar W (δ k) u) x, φ x⟫_ℝ))
      atTop (𝓝 0) := by
    let C_err : ℝ := η * (max B_dF 0 * B_div + max B_ddF 0 * ((Lg + w (δ 0)) * max B_φ 0))
    rw [← integral_zero (EuclideanSpace ℝ (Fin n)) ℝ (μ := volume.restrict V)]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C_err)
      (fun k ↦ ?_) (integrable_const _) (fun k ↦ ?_) ?_
    · have huk_cd : ContDiff ℝ (⊤ : ℕ∞) (mollifyScalar W (δ k) u) :=
        contDiff_mollifyScalar_of_continuousOn hWU hu (hδ_pos k)
      have hm1 : AEStronglyMeasurable (fun x ↦ mollifyScalar W (δ k) u x - u x)
          (volume.restrict V) :=
        (huk_cd.continuous.continuousOn.sub (hu.mono hVU)).aestronglyMeasurable
          hVW.isOpen.measurableSet
      have hm2 : AEStronglyMeasurable (deriv F ∘ mollifyScalar W (δ k) u) (volume.restrict V) :=
        (hF_deriv_cd.continuousOn.comp huk_cd.continuous.continuousOn
          fun x hx ↦ hηI (huk_memJ k x (subset_closure hx))).aestronglyMeasurable
          hVW.isOpen.measurableSet
      have hm3 : AEStronglyMeasurable (horizDiv X φ) (volume.restrict V) :=
        (hdiv_cont_U.mono hVU).aestronglyMeasurable hVW.isOpen.measurableSet
      have hm4 : AEStronglyMeasurable (deriv (deriv F) ∘ mollifyScalar W (δ k) u)
          (volume.restrict V) :=
        (hF_deriv2_cont.comp huk_cd.continuous.continuousOn
          fun x hx ↦ hηI (huk_memJ k x (subset_closure hx))).aestronglyMeasurable
          hVW.isOpen.measurableSet
      have hm5 : AEStronglyMeasurable
          (fun x ↦ ⟪classicalXGrad X (mollifyScalar W (δ k) u) x, φ x⟫_ℝ) (volume.restrict V) := by
        have hXcd : ContinuousOn (classicalXGrad X (mollifyScalar W (δ k) u)) V := by
          have hcoord : ∀ j : Fin m, ContinuousOn
              (fun x ↦ classicalXGrad X (mollifyScalar W (δ k) u) x j) V := fun j ↦ by
            simpa [classicalXGrad_apply] using
              ((huk_cd.continuous_fderiv (by simp)).continuousOn.clm_apply
                ((hX j).continuousOn.mono hVU))
          exact (PiLp.continuousLinearEquiv 2 ℝ
            (fun _ : Fin m ↦ ℝ)).symm.continuous.comp_continuousOn (continuousOn_pi.mpr hcoord)
        exact (hXcd.inner hφ_cd.continuous.continuousOn).aestronglyMeasurable
          hVW.isOpen.measurableSet
      exact hm1.mul ((hm2.mul hm3).add (hm4.mul hm5))
    · rw [ae_restrict_iff' hVW.isOpen.measurableSet]
      refine Eventually.of_forall fun x hx ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      have hdiff_le : |mollifyScalar W (δ k) u x - u x| ≤ η := by
        rw [← Real.dist_eq, dist_comm]; exact (huk_close k x (subset_closure hx)).le
      have hdF_le : |deriv F (mollifyScalar W (δ k) u x)| ≤ max B_dF 0 :=
        (hB_dF _ (huk_memJ k x (subset_closure hx))).trans (le_max_left _ _)
      have hddF_le : |deriv (deriv F) (mollifyScalar W (δ k) u x)| ≤ max B_ddF 0 :=
        (hB_ddF _ (huk_memJ k x (subset_closure hx))).trans (le_max_left _ _)
      have hinn_le : |⟪classicalXGrad X (mollifyScalar W (δ k) u) x, φ x⟫_ℝ| ≤
          (Lg + w (δ 0)) * max B_φ 0 :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hXuk_bdd k x hx) (hφ_bdd x) (norm_nonneg _) (by positivity))
      have hbracket : |deriv F (mollifyScalar W (δ k) u x) * horizDiv X φ x +
          deriv (deriv F) (mollifyScalar W (δ k) u x) *
            ⟪classicalXGrad X (mollifyScalar W (δ k) u) x, φ x⟫_ℝ| ≤
          max B_dF 0 * B_div + max B_ddF 0 * ((Lg + w (δ 0)) * max B_φ 0) :=
        (abs_add_le _ _).trans (add_le_add
          (by rw [abs_mul]; exact mul_le_mul hdF_le (hB_div x hx) (abs_nonneg _) (le_max_right _ _))
          (by rw [abs_mul]; exact mul_le_mul hddF_le hinn_le (abs_nonneg _) (le_max_right _ _)))
      exact mul_le_mul hdiff_le hbracket (abs_nonneg _) hη_pos.le
    · rw [ae_restrict_iff' hVW.isOpen.measurableSet]
      refine Eventually.of_forall fun x hx ↦ ?_
      have hpt : Tendsto (fun k ↦ mollifyScalar W (δ k) u x - u x) atTop (𝓝 0) := by
        simpa using (huk_tend_V.tendsto_at (subset_closure hx)).sub_const (u x)
      have hF_at : ContinuousAt (deriv F) (u x) :=
        hF_deriv_cd.continuousOn.continuousAt (hI.mem_nhds (huI x (hVU hx)))
      have hdF_pt : Tendsto (fun k ↦ deriv F (mollifyScalar W (δ k) u x))
          atTop (𝓝 (deriv F (u x))) :=
        hF_at.tendsto.comp (huk_tend_V.tendsto_at (subset_closure hx))
      have hddF_at : ContinuousAt (deriv (deriv F)) (u x) :=
        hF_deriv2_cont.continuousAt (hI.mem_nhds (huI x (hVU hx)))
      have hddF_pt : Tendsto (fun k ↦ deriv (deriv F) (mollifyScalar W (δ k) u x))
          atTop (𝓝 (deriv (deriv F) (u x))) :=
        hddF_at.tendsto.comp (huk_tend_V.tendsto_at (subset_closure hx))
      have hbnd : ∀ k, ‖deriv (deriv F) (mollifyScalar W (δ k) u x) *
          ⟪classicalXGrad X (mollifyScalar W (δ k) u) x, φ x⟫_ℝ‖ ≤
          max B_ddF 0 * ((Lg + w (δ 0)) * max B_φ 0) := fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul
          ((hB_ddF _ (huk_memJ k x (subset_closure hx))).trans (le_max_left _ _))
          ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul (hXuk_bdd k x hx) (hφ_bdd x) (norm_nonneg _) (by positivity)))
          (abs_nonneg _) (le_max_right _ _)
      have hzero2 : Tendsto (fun k ↦ (mollifyScalar W (δ k) u x - u x) *
          (deriv (deriv F) (mollifyScalar W (δ k) u x) *
            ⟪classicalXGrad X (mollifyScalar W (δ k) u) x, φ x⟫_ℝ)) atTop (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
          squeeze_zero (g := fun k ↦ ‖mollifyScalar W (δ k) u x - u x‖ *
            (max B_ddF 0 * ((Lg + w (δ 0)) * max B_φ 0)))
          (fun _ ↦ norm_nonneg _)
          (fun k ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hbnd k) (norm_nonneg _)) ?_
        have h0 := hpt.norm.mul_const (max B_ddF 0 * ((Lg + w (δ 0)) * max B_φ 0))
        rwa [norm_zero, zero_mul] at h0
      have hzero1 : Tendsto (fun k ↦ (mollifyScalar W (δ k) u x - u x) *
          (deriv F (mollifyScalar W (δ k) u x) * horizDiv X φ x)) atTop (𝓝 0) := by
        simpa using hpt.mul (hdF_pt.mul_const _)
      simpa [mul_add] using hzero1.add hzero2
  have hlim3 : Tendsto (fun k ↦ ∫ x in V, deriv F (mollifyScalar W (δ k) u x) * ⟪g x, φ x⟫_ℝ)
      atTop (𝓝 (∫ x in V, deriv F (u x) * ⟪g x, φ x⟫_ℝ)) := by
    have hgV_int : IntegrableOn g V volume :=
      (hwg.2.1.integrableOn_compact_subset (hVW.closure_subset.trans hWU.subset)
        hVW.isCompact_closure).mono_set subset_closure
    refine tendsto_integral_of_dominated_convergence
      (fun _ ↦ max B_dF 0 * (Lg * max B_φ 0))
      (fun k ↦ ?_) (integrable_const _) (fun k ↦ ?_) ?_
    · have huk_cd : ContDiff ℝ (⊤ : ℕ∞) (mollifyScalar W (δ k) u) :=
        contDiff_mollifyScalar_of_continuousOn hWU hu (hδ_pos k)
      have hm1 : AEStronglyMeasurable (deriv F ∘ mollifyScalar W (δ k) u) (volume.restrict V) :=
        (hF_deriv_cd.continuousOn.comp huk_cd.continuous.continuousOn
          fun x hx ↦ hηI (huk_memJ k x (subset_closure hx))).aestronglyMeasurable
          hVW.isOpen.measurableSet
      have hm2 : AEStronglyMeasurable (fun x ↦ ⟪g x, φ x⟫_ℝ) (volume.restrict V) :=
        AEStronglyMeasurable.inner hgV_int.aestronglyMeasurable
          hφ_cd.continuous.aestronglyMeasurable
      exact hm1.mul hm2
    · filter_upwards [hg_ae_V, ae_restrict_mem hVW.isOpen.measurableSet] with x hxg hxV
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((hB_dF _ (huk_memJ k x (subset_closure hxV))).trans (le_max_left _ _))
        ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul hxg (hφ_bdd x) (norm_nonneg _) (by positivity)))
        (abs_nonneg _) (le_max_right _ _)
    · rw [ae_restrict_iff' hVW.isOpen.measurableSet]
      refine Eventually.of_forall fun x hx ↦ ?_
      have hF_at : ContinuousAt (deriv F) (u x) :=
        hF_deriv_cd.continuousOn.continuousAt (hI.mem_nhds (huI x (hVU hx)))
      exact (hF_at.tendsto.comp (huk_tend_V.tendsto_at (subset_closure hx))).mul_const _
  have hV_eq : ∫ x in V, F (u x) * horizDiv X φ x = -∫ x in V, deriv F (u x) * ⟪g x, φ x⟫_ℝ := by
    have hlim_rhs := hlim2.sub hlim3
    rw [zero_sub] at hlim_rhs
    exact tendsto_nhds_unique hlim1 (hlim_rhs.congr fun k ↦
      (weakChainRule_mollified_ibp hU hX hVW hWU hu hwg hI hF hφ_cd hφ_cs hKV
        hχ_cd hχ_one hχ_supp (hδ_pos k)
        (fun x hx ↦ hηI (huk_memJ k x (subset_closure hx)))).symm)
  have hU_lhs : ∫ x in U, (F ∘ u) x * horizDiv X φ x = ∫ x in V, F (u x) * horizDiv X φ x := by
    have h1 : ∫ x in U, (F ∘ u) x * horizDiv X φ x = ∫ x, (F ∘ u) x * horizDiv X φ x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxU ↦ by
        have hxK : x ∉ K := fun hm ↦ hxU (hVU (hKV hm))
        simp [horizDiv_eq_zero_of_notMem_tsupport X hxK]
    have h2 : ∫ x in V, F (u x) * horizDiv X φ x = ∫ x, F (u x) * horizDiv X φ x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxV ↦ by
        have hxK : x ∉ K := fun hm ↦ hxV (hKV hm)
        simp [horizDiv_eq_zero_of_notMem_tsupport X hxK]
    rw [h1, h2]; rfl
  have hU_rhs : ∫ x in U, ⟪deriv F (u x) • g x, φ x⟫_ℝ =
      ∫ x in V, deriv F (u x) * ⟪g x, φ x⟫_ℝ := by
    have h1 : ∫ x in U, ⟪deriv F (u x) • g x, φ x⟫_ℝ = ∫ x, ⟪deriv F (u x) • g x, φ x⟫_ℝ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxU ↦ by
        have hxK : x ∉ K := fun hm ↦ hxU (hVU (hKV hm))
        simp [image_eq_zero_of_notMem_tsupport hxK]
    have h2 : ∫ x in V, deriv F (u x) * ⟪g x, φ x⟫_ℝ = ∫ x, deriv F (u x) * ⟪g x, φ x⟫_ℝ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxV ↦ by
        have hxK : x ∉ K := fun hm ↦ hxV (hKV hm)
        simp [image_eq_zero_of_notMem_tsupport hxK]
    rw [h1, h2]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [inner_smul_left, conj_trivial]
  rw [hU_lhs, hU_rhs, hV_eq, neg_neg]

end WeakChainRule

end Papers.arxiv_2202_14008
