/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Taghvaei, Bamdad Hosseini, "An
   Optimal Transport Formulation of Bayes' Law for Nonlinear Filtering Algorithms",
   arXiv:2203.11869, https://arxiv.org/abs/2203.11869. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.HasCondDistrib
public import Papers.arxiv_2203_11869.Defs
public import Papers.arxiv_2203_11869.MeasurableSelection

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.Subdifferential
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference

/-!
# Variational Bayes Formulation via Optimal Transport and KL Divergence

This module formalizes Section 2 of Taghvaei and Hosseini (`arXiv:2203.11869v2`, `main.tex`
lines 238–335), proving:

1. **Conditioning and partial conjugate measurability**:
   `hasLaw_swap_compProd`, `integrable_secondMoment_kernel`, and
   `measurable_realPartialFenchelConjugate`.
2. **Monge–Kantorovich duality and optimality (`eq:OT-f`, `eq:OT-S`, `main.tex` lines 292–311;
   proof sketch lines 314–324)**:
   `isDualIntegrable_normalized_brenier`, `mkDualObj_lower_bound`,
   `mkDualObj_normalized_brenier_eq`, `mkDualObj_eq_monge_duality`,
   `isMKDualMinimizer_normalized_brenier`, `isTriangularMongeMinimizer_normalized_brenier`,
   `gradient_ae_eq_of_isMKDualMinimizer`, `eq_of_isMKDualMinimizer_of_integral_eq_zero`,
   `variationalBayes_optimalTransport_theorem`, and `variationalBayes_optimalTransport_theorem_ae`
   (matching `arXiv:2203.11869v2`, which drops per-`y` bounded variance and `P_{X|Y=y} ≪ Leb`,
   assuming only `𝔼[‖X‖^2] < ∞` and `P_X ≪ Leb`, and drops the uniqueness claim).
3. **KL divergence variational Bayes characterization (Remark 1, `main.tex` lines 326–335)**:
   `klDiv_posterior_min`, `klDiv_posterior_eq_zero_iff`, `klDiv_bayes_decomp` (lines 328–332),
   `klDiv_bayes_minimizer` (lines 328–332), and `empirical_prior_klDiv_support` (line 333).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Gradient

namespace Papers.arxiv_2203_11869

/-! ### 1. Conditioning Identity, Moment Integrability, and Measurability -/

section ConditioningAndConjugate

/-- Under `HasLaw Prod.snd P_Y P_XY` and `HasCondDistrib Prod.fst Prod.snd κ P_XY`, swapping the
coordinates pushes `P_XY` forward to `P_Y ⊗ₘ κ`. -/
theorem hasLaw_swap_compProd {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {P_Y : Measure F} {P_XY : Measure (E × F)} {κ : Kernel F E}
    (hY_law : HasLaw Prod.snd P_Y P_XY) (hcond : HasCondDistrib Prod.fst Prod.snd κ P_XY) :
    HasLaw Prod.swap (P_Y ⊗ₘ κ) P_XY :=
  hY_law.prodMk_of_hasCondDistrib hcond

private lemma hasLaw_swap_compProd_symm {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {P_Y : Measure F} {P_XY : Measure (E × F)} {κ : Kernel F E}
    (hY_law : HasLaw Prod.snd P_Y P_XY) (hcond : HasCondDistrib Prod.fst Prod.snd κ P_XY) :
    HasLaw Prod.swap P_XY (P_Y ⊗ₘ κ) := by
  have hswap := hasLaw_swap_compProd hY_law hcond
  refine ⟨measurable_swap.aemeasurable, ?_⟩
  rw [← hswap.map_eq, AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable
    hswap.aemeasurable]
  simp

private lemma integrable_compProd_swap_iff {E F G : Type*} [MeasurableSpace E] [MeasurableSpace F]
    [NormedAddCommGroup G] {P_Y : Measure F} {P_XY : Measure (E × F)} {κ : Kernel F E}
    (hY_law : HasLaw Prod.snd P_Y P_XY) (hcond : HasCondDistrib Prod.fst Prod.snd κ P_XY)
    {g : E × F → G} (hg : AEStronglyMeasurable g P_XY) :
    Integrable (fun q : F × E ↦ g q.swap) (P_Y ⊗ₘ κ) ↔ Integrable g P_XY := by
  have hsymm := hasLaw_swap_compProd_symm hY_law hcond
  have hg' : AEStronglyMeasurable g (Measure.map Prod.swap (P_Y ⊗ₘ κ)) := hsymm.map_eq.symm ▸ hg
  have h := (integrable_map_measure hg' hsymm.aemeasurable).symm
  rwa [hsymm.map_eq] at h

/-- The conditional second moment `y ↦ ∫ x, ‖x‖ ^ 2 ∂(κ y)` is `P_Y`-integrable and its
integral against `P_Y` equals `∫ x, ‖x‖ ^ 2 ∂P_X`. -/
theorem integrable_secondMoment_kernel {E F : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F]
    {P_X : Measure E} {P_Y : Measure F} {P_XY : Measure (E × F)} {κ : Kernel F E}
    [IsProbabilityMeasure P_Y] [IsMarkovKernel κ]
    (hPX2 : MemLp id 2 P_X) (hX_law : HasLaw Prod.fst P_X P_XY)
    (hY_law : HasLaw Prod.snd P_Y P_XY) (hcond : HasCondDistrib Prod.fst Prod.snd κ P_XY) :
    Integrable (fun y ↦ ∫ x, ‖x‖ ^ 2 ∂(κ y)) P_Y ∧
      ∫ y, (∫ x, ‖x‖ ^ 2 ∂(κ y)) ∂P_Y = ∫ x, ‖x‖ ^ 2 ∂P_X := by
  have hPX_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) P_X := by
    simpa using hPX2.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hXY_sq : Integrable (fun p : E × F ↦ ‖p.1‖ ^ 2) P_XY := hX_law.integrable_comp hPX_sq
  have hcomp_sq : Integrable (fun q : F × E ↦ ‖q.2‖ ^ 2) (P_Y ⊗ₘ κ) :=
    (integrable_compProd_swap_iff hY_law hcond hXY_sq.aestronglyMeasurable).2 hXY_sq
  have hcomp_iff := (Measure.integrable_compProd_iff hcomp_sq.aestronglyMeasurable).1 hcomp_sq
  have hnorm : (fun y ↦ ∫ x, ‖‖x‖ ^ 2‖ ∂(κ y)) = fun y ↦ ∫ x, ‖x‖ ^ 2 ∂(κ y) := by
    ext y; exact integral_congr_ae (.of_forall fun x ↦ Real.norm_of_nonneg (sq_nonneg _))
  refine ⟨hnorm ▸ hcomp_iff.2, ?_⟩
  rw [← Measure.integral_compProd hcomp_sq]
  have hsymm := hasLaw_swap_compProd_symm hY_law hcond
  have hm1 : AEStronglyMeasurable (fun p : E × F ↦ ‖p.1‖ ^ 2) P_XY :=
    ((continuous_norm.pow 2).measurable.comp measurable_fst).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (fun x : E ↦ ‖x‖ ^ 2) P_X :=
    (continuous_norm.pow 2).measurable.aestronglyMeasurable
  rw [show (∫ q : F × E, ‖q.2‖ ^ 2 ∂(P_Y ⊗ₘ κ)) = ∫ p : E × F, ‖p.1‖ ^ 2 ∂P_XY from
    hsymm.integral_comp hm1]
  exact hX_law.integral_comp hm2

/-- The partial Fenchel conjugate of a jointly measurable, `x`-convex potential
`f : E → F → ℝ` is jointly measurable on `E × F`. -/
theorem measurable_realPartialFenchelConjugate {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F]
    {f : E → F → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_conv : ∀ y : F, ConvexOn ℝ Set.univ (fun x ↦ f x y)) :
    Measurable (Function.uncurry (realPartialFenchelConjugate f)) := by
  obtain ⟨s, hs_cnt, hs_dense⟩ := TopologicalSpace.SeparableSpace.exists_countable_dense (α := E)
  have : Countable s := hs_cnt.to_subtype
  have heq : Function.uncurry (realPartialFenchelConjugate f) =
      fun p : E × F ↦ ⨆ z : s, ((⟪(z : E), p.1⟫ - f z p.2 : ℝ) : EReal) := by
    ext ⟨x, y⟩
    simp only [Function.uncurry_apply_pair, realPartialFenchelConjugate_def,
      TauCeti.fenchelConjugate_apply, innerₗ_apply_apply]
    refine le_antisymm (iSup_le fun z ↦ ?_) (iSup_le fun z ↦ le_iSup (fun w : E ↦
      (⟪w, x⟫ : EReal) - (f w y : EReal)) z.1)
    have hfx : Continuous fun w : E ↦ f w y :=
      continuousOn_univ.1 ((hf_conv y).continuousOn isOpen_univ)
    have hg : Continuous fun w : E ↦ ((⟪w, x⟫ - f w y : ℝ) : EReal) :=
      continuous_coe_real_ereal.comp ((continuous_id.inner continuous_const).sub hfx)
    have : (𝓝[(s : Set E)] z).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (hs_dense.closure_eq ▸ Set.mem_univ z)
    have ht : Tendsto (fun w : E ↦ ((⟪w, x⟫ - f w y : ℝ) : EReal))
        (𝓝[(s : Set E)] z) (𝓝 ((⟪z, x⟫ - f z y : ℝ) : EReal)) :=
      hg.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := (s : Set E)))
    refine le_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin (s := (s : Set E))] with w hw
    exact le_iSup (fun v : s ↦ ((⟪(v : E), x⟫ - f v y : ℝ) : EReal)) ⟨w, hw⟩
  rw [heq]
  refine Measurable.iSup fun z ↦ continuous_coe_real_ereal.measurable.comp ?_
  exact ((continuous_const.inner continuous_id).measurable.comp measurable_fst).sub
    (hf_meas.comp (measurable_const.prodMk measurable_snd))

end ConditioningAndConjugate

/-! ### 2. Dual Integrability and Lower Bound (`eq:OT-f`) -/

private lemma ae_prod_of_forall_ae {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {P_X : Measure E} {P_Y : Measure F} [SFinite P_X] [SFinite P_Y]
    {P : E × F → Prop} (hp : MeasurableSet {p | P p})
    (h : ∀ y : F, ∀ᵐ x ∂P_X, P (x, y)) : ∀ᵐ p ∂(P_X.prod P_Y), P p := by
  have h1 : ∀ᵐ q ∂(P_Y ⊗ₘ Kernel.const F P_X), P q.swap :=
    Measure.ae_compProd_of_ae_ae (measurable_swap hp)
      (.of_forall fun y ↦ by rw [Kernel.const_apply]; exact h y)
  rw [Measure.compProd_const] at h1
  rw [← Measure.prod_swap (μ := P_Y) (ν := P_X)]
  exact (ae_map_iff measurable_swap.aemeasurable hp).2 h1

private lemma integrable_inner_id_slice {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P_X κy : Measure E} (hPX_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) P_X)
    (hκ2 : MemLp id 2 κy) {Ty : E → E} (hTy_meas : Measurable Ty)
    (hTy_law : HasLaw Ty κy P_X) :
    Integrable (fun x : E ↦ ⟪x, Ty x⟫) P_X := by
  have hT2 : MemLp Ty 2 P_X := hTy_law.memLp hκ2
  have hTsq : Integrable (fun x ↦ ‖Ty x‖ ^ 2) P_X := by
    simpa using hT2.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  refine ((hPX_sq.add hTsq).div_const 2).mono'
    (measurable_id.aestronglyMeasurable.inner hTy_meas.aestronglyMeasurable)
    (.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs]
  have hcs := abs_real_inner_le_norm x (Ty x)
  nlinarith [norm_nonneg x, norm_nonneg (Ty x), sq_nonneg (‖x‖ - ‖Ty x‖)]

private lemma integrable_inner_fst_slice {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace F] {P_X : Measure E} {P_Y : Measure F}
    (hp1_sq : Integrable (fun p : E × F ↦ ‖p.1‖ ^ 2) (P_X.prod P_Y))
    {S : E → F → E} (hS_meas : Measurable (Function.uncurry S))
    (hS_sq : Integrable (fun p : E × F ↦ ‖S p.1 p.2‖ ^ 2) (P_X.prod P_Y)) :
    Integrable (fun p : E × F ↦ ⟪p.1, S p.1 p.2⟫) (P_X.prod P_Y) := by
  have hS' : AEStronglyMeasurable (fun p : E × F ↦ S p.1 p.2) (P_X.prod P_Y) :=
    hS_meas.aestronglyMeasurable
  refine ((hp1_sq.add hS_sq).div_const 2).mono'
    (measurable_fst.aestronglyMeasurable.inner hS') (.of_forall fun p ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs]
  have hcs := abs_real_inner_le_norm p.1 (S p.1 p.2)
  nlinarith [norm_nonneg p.1, norm_nonneg (S p.1 p.2), sq_nonneg (‖p.1‖ - ‖S p.1 p.2‖)]

section DualProblem

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F]

private lemma mem_subdifferential_of_isBrenierPotentialFor {P_X : Measure E}
    (hPX : P_X ≪ (volume : Measure E)) {fBar : E → F → ℝ} {T : E → F → E} {κ : Kernel F E}
    (hbren : ∀ y : F, IsBrenierPotentialFor P_X (κ y) (fun x ↦ fBar x y))
    (hT : ∀ x : E, ∀ y : F, T x y = ∇ (fun z ↦ fBar z y) x) (y : F) :
    ∀ᵐ x ∂P_X, T x y ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (fBar z y : EReal)) x ∧
      realPartialFenchelConjugate fBar (T x y) y = ((⟪x, T x y⟫ - fBar x y : ℝ) : EReal) := by
  filter_upwards [ae_differentiableAt_of_convexOn hPX (hbren y).1.1] with x hx
  have hsub : T x y ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (fBar z y : EReal)) x := by
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro x'
    have hineq := (hbren y).1.1.inner_gradient_sub_le hx x'
    rw [← hT x y, real_inner_comm] at hineq
    simp only [innerₗ_apply_apply]
    linarith
  refine ⟨hsub, ?_⟩
  rw [realPartialFenchelConjugate_def, TauCeti.fenchelConjugate_eq_of_mem_subdifferential _ hsub,
    innerₗ_apply_apply, EReal.coe_sub]

private lemma integrable_prod_norm_sq_and_inner {P_X : Measure E} {P_Y : Measure F}
    {P_XY : Measure (E × F)} {κ : Kernel F E}
    [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Y] [IsMarkovKernel κ]
    (hPX2 : MemLp id 2 P_X) (hX_law : HasLaw Prod.fst P_X P_XY)
    (hY_law : HasLaw Prod.snd P_Y P_XY) (hcond : HasCondDistrib Prod.fst Prod.snd κ P_XY)
    {T : E → F → E} (hT_meas : Measurable (Function.uncurry T))
    (hT_law : ∀ y : F, HasLaw (fun x ↦ T x y) (κ y) P_X) :
    Integrable (fun p : E × F ↦ ‖T p.1 p.2‖ ^ 2) (P_X.prod P_Y) ∧
      Integrable (fun p : E × F ↦ ⟪p.1, T p.1 p.2⟫) (P_X.prod P_Y) ∧
      Integrable (fun y : F ↦ ∫ x, ⟪x, T x y⟫ ∂P_X) P_Y := by
  have hsec := integrable_secondMoment_kernel hPX2 hX_law hY_law hcond
  have hPX_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) P_X := by
    simpa using hPX2.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hXY_sq : Integrable (fun p : E × F ↦ ‖p.1‖ ^ 2) P_XY := hX_law.integrable_comp hPX_sq
  have hcomp_sq : Integrable (fun q : F × E ↦ ‖q.2‖ ^ 2) (P_Y ⊗ₘ κ) :=
    (integrable_compProd_swap_iff hY_law hcond hXY_sq.aestronglyMeasurable).2 hXY_sq
  have hκ_ae : ∀ᵐ y ∂P_Y, Integrable (fun z : E ↦ ‖z‖ ^ 2) (κ y) :=
    ((Measure.integrable_compProd_iff hcomp_sq.aestronglyMeasurable).1 hcomp_sq).1
  have hT_swap_meas : Measurable (fun q : F × E ↦ ‖T q.2 q.1‖ ^ 2) :=
    (hT_meas.comp measurable_swap).norm.pow_const 2
  have hT_swap : Integrable (fun q : F × E ↦ ‖T q.2 q.1‖ ^ 2) (P_Y.prod P_X) := by
    refine (integrable_prod_iff hT_swap_meas.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [hκ_ae] with y hy
      simpa [Function.comp_def] using (hT_law y).integrable_comp hy
    · have heq : (fun y : F ↦ ∫ x, ‖‖T x y‖ ^ 2‖ ∂P_X) = fun y ↦ ∫ z, ‖z‖ ^ 2 ∂(κ y) := by
        ext y
        simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact (hT_law y).integral_comp (continuous_norm.pow 2).measurable.aestronglyMeasurable
      exact heq ▸ hsec.1
  have hT_sq : Integrable (fun p : E × F ↦ ‖T p.1 p.2‖ ^ 2) (P_X.prod P_Y) :=
    (Measure.measurePreserving_swap (μ := P_X) (ν := P_Y)).integrable_comp_of_integrable hT_swap
  have hp1_sq : Integrable (fun p : E × F ↦ ‖p.1‖ ^ 2) (P_X.prod P_Y) :=
    (measurePreserving_fst (μ := P_X) (ν := P_Y)).integrable_comp_of_integrable hPX_sq
  have hinner : Integrable (fun p : E × F ↦ ⟪p.1, T p.1 p.2⟫) (P_X.prod P_Y) :=
    integrable_inner_fst_slice hp1_sq hT_meas hT_sq
  have hinner_swap : Integrable (fun q : F × E ↦ ⟪q.2, T q.2 q.1⟫) (P_Y.prod P_X) :=
    (Measure.measurePreserving_swap (μ := P_Y) (ν := P_X)).integrable_comp_of_integrable hinner
  exact ⟨hT_sq, hinner, hinner_swap.integral_prod_left⟩

/-- A measurable selection of normalized convex Brenier potentials `(fBar, T)` for the
conditional kernel `κ` satisfies `IsDualIntegrable P_X P_Y P_XY fBar`. -/
theorem isDualIntegrable_normalized_brenier {P_X : Measure E} [IsProbabilityMeasure P_X]
    {P_Y : Measure F} [IsProbabilityMeasure P_Y] {P_XY : Measure (E × F)}
    {κ : Kernel F E} [IsMarkovKernel κ]
    (hPX : P_X ≪ (volume : Measure E)) (hPX2 : MemLp id 2 P_X)
    (hX_law : HasLaw Prod.fst P_X P_XY) (hY_law : HasLaw Prod.snd P_Y P_XY)
    (hκ2 : ∀ y : F, MemLp id 2 (κ y)) (hcond : HasCondDistrib Prod.fst Prod.snd κ P_XY)
    {fBar : E → F → ℝ} (hf_meas : Measurable (Function.uncurry fBar))
    (hgrad_meas : Measurable (Function.uncurry fun x y ↦ gradient (fun z ↦ fBar z y) x))
    (hbren : ∀ y : F, IsBrenierPotentialFor P_X (κ y) (fun x ↦ fBar x y)) :
    IsDualIntegrable P_X P_Y P_XY fBar := by
  let T : E → F → E := fun x y ↦ gradient (fun z ↦ fBar z y) x
  have hT_law : ∀ y : F, HasLaw (fun x ↦ T x y) (κ y) P_X := fun y ↦ (hbren y).2.1
  have hsec := integrable_secondMoment_kernel hPX2 hX_law hY_law hcond
  obtain ⟨hT_sq, -, -⟩ :=
    integrable_prod_norm_sq_and_inner hPX2 hX_law hY_law hcond hgrad_meas hT_law
  have hPX_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) P_X := by
    simpa using hPX2.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hp1_sq : Integrable (fun p : E × F ↦ ‖p.1‖ ^ 2) (P_X.prod P_Y) :=
    (measurePreserving_fst (μ := P_X) (ν := P_Y)).integrable_comp_of_integrable hPX_sq
  have hf_int : Integrable (fun p : E × F ↦ fBar p.1 p.2) (P_X.prod P_Y) := by
    let M₂ : F → ℝ := fun y ↦ ∫ z, ‖z‖ ^ 2 ∂(κ y)
    let M_X : ℝ := ∫ x, ‖x‖ ^ 2 ∂P_X
    let C : ℝ := ∫ z, ‖z‖ ∂P_X
    have hsec_prod : Integrable (fun p : E × F ↦ M₂ p.2) (P_X.prod P_Y) :=
      (measurePreserving_snd (μ := P_X) (ν := P_Y)).integrable_comp_of_integrable hsec.1
    have hlow_int : Integrable (fun p : E × F ↦ -(M₂ p.2 / 2 + M_X + ‖p.1‖ ^ 2)) (P_X.prod P_Y) :=
      (((hsec_prod.div_const 2).add (integrable_const _)).add hp1_sq).neg
    have hhigh_int : Integrable (fun p : E × F ↦
        (‖T p.1 p.2‖ ^ 2 + 2 * ‖p.1‖ ^ 2 + 2 * C ^ 2) / 2) (P_X.prod P_Y) :=
      ((hT_sq.add (hp1_sq.const_mul 2)).add (integrable_const _)).div_const 2
    have hlow_ae : ∀ᵐ p ∂(P_X.prod P_Y), -(M₂ p.2 / 2 + M_X + ‖p.1‖ ^ 2) ≤ fBar p.1 p.2 :=
      .of_forall fun p ↦
        lower_bound_of_isBrenierPotentialFor hPX hPX2 (hκ2 p.2) (hbren p.2) le_rfl p.1
    have hC_int : Integrable (fun z : E ↦ ‖z‖) P_X := (hPX2.integrable one_le_two).norm
    have hhigh_meas : MeasurableSet
        {p : E × F | fBar p.1 p.2 ≤ (‖T p.1 p.2‖ ^ 2 + 2 * ‖p.1‖ ^ 2 + 2 * C ^ 2) / 2} :=
      measurableSet_le hf_meas
        (((hgrad_meas.norm.pow_const 2).add
          ((measurable_fst.norm.pow_const 2).const_mul 2)).add measurable_const |>.div_const 2)
    have hhigh_ae : ∀ᵐ p ∂(P_X.prod P_Y),
        fBar p.1 p.2 ≤ (‖T p.1 p.2‖ ^ 2 + 2 * ‖p.1‖ ^ 2 + 2 * C ^ 2) / 2 := by
      refine ae_prod_of_forall_ae hhigh_meas fun y ↦ ?_
      filter_upwards [ae_differentiableAt_of_convexOn hPX (hbren y).1.1] with x hx
      have hbd : ∀ z : E, fBar x y - fBar z y ≤ ‖T x y‖ * (‖x‖ + ‖z‖) := fun z ↦ by
        have hsub := (hbren y).1.1.inner_gradient_sub_le hx z
        have hneg : ⟪T x y, x - z⟫ = -⟪T x y, z - x⟫ := by rw [← inner_neg_right, neg_sub]
        have hcs : ⟪T x y, x - z⟫ ≤ ‖T x y‖ * ‖x - z‖ := real_inner_le_norm _ _
        have htri : ‖x - z‖ ≤ ‖x‖ + ‖z‖ := norm_sub_le x z
        have hle : fBar x y - fBar z y ≤ ⟪T x y, x - z⟫ := by
          change fBar x y - fBar z y ≤ ⟪gradient (fun w ↦ fBar w y) x, x - z⟫
          linarith
        exact hle.trans (hcs.trans (mul_le_mul_of_nonneg_left htri (norm_nonneg _)))
      have hint_lhs : ∫ z, (fBar x y - fBar z y) ∂P_X = fBar x y := by
        rw [integral_sub (integrable_const _) (hbren y).1.2.1, integral_const, probReal_univ,
          one_smul, (hbren y).1.2.2, sub_zero]
      have hint_rhs : ∫ z, ‖T x y‖ * (‖x‖ + ‖z‖) ∂P_X = ‖T x y‖ * (‖x‖ + C) := by
        rw [integral_const_mul, integral_add (integrable_const _) hC_int, integral_const,
          probReal_univ, one_smul]
      have h1 : fBar x y ≤ ‖T x y‖ * (‖x‖ + C) := by
        rw [← hint_lhs, ← hint_rhs]
        exact integral_mono ((integrable_const _).sub (hbren y).1.2.1)
          (((integrable_const _).add hC_int).const_mul _) hbd
      nlinarith [sq_nonneg (‖T x y‖ - (‖x‖ + C)), sq_nonneg (‖x‖ - C)]
    exact integrable_of_le_of_le hf_meas.aestronglyMeasurable hlow_ae hhigh_ae hlow_int hhigh_int
  have hconj_meas : Measurable (Function.uncurry (realPartialFenchelConjugate fBar)) :=
    measurable_realPartialFenchelConjugate hf_meas fun y ↦ (hbren y).1.1
  have hsub_ae : ∀ y : F, ∀ᵐ x ∂P_X,
      T x y ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (fBar z y : EReal)) x ∧
        realPartialFenchelConjugate fBar (T x y) y = ((⟪x, T x y⟫ - fBar x y : ℝ) : EReal) :=
    mem_subdifferential_of_isBrenierPotentialFor hPX hbren (fun _ _ ↦ rfl)
  have hfin_comp : ∀ᵐ q ∂(P_Y ⊗ₘ κ), realPartialFenchelConjugate fBar q.2 q.1 ≠ ⊤ ∧
      realPartialFenchelConjugate fBar q.2 q.1 ≠ ⊥ := by
    have hm_swap : Measurable fun q : F × E ↦ realPartialFenchelConjugate fBar q.2 q.1 :=
      hconj_meas.comp measurable_swap
    have hset : MeasurableSet {q : F × E |
        realPartialFenchelConjugate fBar q.2 q.1 ≠ ⊤ ∧
        realPartialFenchelConjugate fBar q.2 q.1 ≠ ⊥} :=
      measurableSet_setOfPred.2 ((hm_swap.eq_const ⊤).not.and (hm_swap.eq_const ⊥).not)
    refine Measure.ae_compProd_of_ae_ae hset (.of_forall fun y ↦ ?_)
    have hm : Measurable (fun z : E ↦ realPartialFenchelConjugate fBar z y) :=
      hconj_meas.comp (measurable_id.prodMk measurable_const)
    have hpred : Measurable (fun z : E ↦
        realPartialFenchelConjugate fBar z y ≠ ⊤ ∧ realPartialFenchelConjugate fBar z y ≠ ⊥) :=
      (hm.eq_const ⊤).not.and (hm.eq_const ⊥).not
    refine ((hT_law y).ae_iff hpred).1 ?_
    filter_upwards [hsub_ae y] with x hx
    rw [hx.2]
    exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  have hfin_XY : ∀ᵐ p ∂P_XY, realPartialFenchelConjugate fBar p.1 p.2 ≠ ⊤ ∧
      realPartialFenchelConjugate fBar p.1 p.2 ≠ ⊥ := by
    have hsymm := hasLaw_swap_compProd_symm hY_law hcond
    have hpred : Measurable (fun p : E × F ↦
        realPartialFenchelConjugate fBar p.1 p.2 ≠ ⊤ ∧
          realPartialFenchelConjugate fBar p.1 p.2 ≠ ⊥) :=
      (hconj_meas.eq_const ⊤).not.and (hconj_meas.eq_const ⊥).not
    exact (hsymm.ae_iff hpred).1 hfin_comp
  have hg_meas : Measurable (fun q : F × E ↦ (realPartialFenchelConjugate fBar q.2 q.1).toReal) :=
    (hconj_meas.comp measurable_swap).ereal_toReal
  have hg_comp_int : Integrable
      (fun q : F × E ↦ (realPartialFenchelConjugate fBar q.2 q.1).toReal) (P_Y ⊗ₘ κ) := by
    refine (Measure.integrable_compProd_iff hg_meas.aestronglyMeasurable).2 ⟨.of_forall ?_, ?_⟩
    · intro y
      have hTy_meas : Measurable (fun x : E ↦ T x y) :=
        hgrad_meas.comp (measurable_id.prodMk measurable_const)
      have hin := integrable_inner_id_slice hPX_sq (hκ2 y) hTy_meas (hT_law y)
      have hT_int_y : Integrable (fun x ↦ ⟪x, T x y⟫ - fBar x y) P_X :=
        hin.sub (hbren y).1.2.1
      have hT_conj_int : Integrable
          (fun x ↦ (realPartialFenchelConjugate fBar (T x y) y).toReal) P_X :=
        hT_int_y.congr (by
          filter_upwards [hsub_ae y] with x hx
          rw [hx.2, EReal.toReal_coe])
      have hm_z : AEStronglyMeasurable (fun z ↦ (realPartialFenchelConjugate fBar z y).toReal)
          (Measure.map (fun x ↦ T x y) P_X) :=
        (hconj_meas.comp (measurable_id.prodMk measurable_const)).ereal_toReal.aestronglyMeasurable
      exact (hT_law y).map_eq ▸ (integrable_map_measure hm_z (hT_law y).aemeasurable).2 hT_conj_int
    · have hf_swap_int : Integrable (fun q : F × E ↦ fBar q.2 q.1) (P_Y.prod P_X) :=
        (Measure.measurePreserving_swap (μ := P_Y) (ν := P_X)).integrable_comp_of_integrable hf_int
      have hf_norm_int : Integrable (fun y : F ↦ ∫ x, ‖fBar x y‖ ∂P_X) P_Y :=
        ((integrable_prod_iff hf_swap_int.aestronglyMeasurable).1 hf_swap_int).2
      have hdom : Integrable (fun y : F ↦
          ((∫ x, ‖x‖ ^ 2 ∂P_X) + ∫ z, ‖z‖ ^ 2 ∂(κ y)) / 2 + ∫ x, ‖fBar x y‖ ∂P_X) P_Y :=
        (((integrable_const _).add hsec.1).div_const 2).add hf_norm_int
      refine hdom.mono'
        (hg_meas.norm.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).aestronglyMeasurable
        (.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hm_z : AEStronglyMeasurable (fun z ↦ ‖(realPartialFenchelConjugate fBar z y).toReal‖)
          (κ y) :=
        (hconj_meas.comp (measurable_id.prodMk measurable_const)).ereal_toReal.norm
          |>.aestronglyMeasurable
      rw [← (hT_law y).integral_comp hm_z]
      dsimp only [Function.comp_def]
      have hconj_eq : ∫ x, ‖(realPartialFenchelConjugate fBar (T x y) y).toReal‖ ∂P_X =
          ∫ x, |⟪x, T x y⟫ - fBar x y| ∂P_X := by
        refine integral_congr_ae ?_
        filter_upwards [hsub_ae y] with x hx
        rw [hx.2, EReal.toReal_coe, Real.norm_eq_abs]
      rw [hconj_eq]
      have hTsq : Integrable (fun x ↦ ‖T x y‖ ^ 2) P_X := by
        simpa using ((hT_law y).memLp (hκ2 y)).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
      have hTsq_eq : ∫ x, ‖T x y‖ ^ 2 ∂P_X = ∫ z, ‖z‖ ^ 2 ∂(κ y) :=
        (hT_law y).integral_comp (continuous_norm.pow 2).measurable.aestronglyMeasurable
      have hhalf_int : Integrable (fun x : E ↦ (‖x‖ ^ 2 + ‖T x y‖ ^ 2) / 2) P_X :=
        (hPX_sq.add hTsq).div_const 2
      have hbound_int : Integrable (fun x : E ↦ (‖x‖ ^ 2 + ‖T x y‖ ^ 2) / 2 + ‖fBar x y‖) P_X :=
        hhalf_int.add (hbren y).1.2.1.norm
      have hin_meas : AEStronglyMeasurable (fun x : E ↦ ⟪x, T x y⟫) P_X :=
        measurable_id.aestronglyMeasurable.inner
          (hgrad_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      have hf_y_meas : AEStronglyMeasurable (fun x : E ↦ fBar x y) P_X :=
        (hf_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      have hle_abs : Integrable (fun x : E ↦ |⟪x, T x y⟫ - fBar x y|) P_X :=
        hbound_int.mono' (continuous_abs.comp_aestronglyMeasurable (hin_meas.sub hf_y_meas))
          (.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (abs_nonneg _)]
            have hcs := abs_real_inner_le_norm x (T x y)
            have hab := abs_sub ⟪x, T x y⟫ (fBar x y)
            rw [← Real.norm_eq_abs (fBar x y)] at hab
            nlinarith [norm_nonneg x, norm_nonneg (T x y), sq_nonneg (‖x‖ - ‖T x y‖)])
      have hcalc := integral_mono hle_abs hbound_int fun x ↦ by
        have hcs := abs_real_inner_le_norm x (T x y)
        have hab := abs_sub ⟪x, T x y⟫ (fBar x y)
        rw [← Real.norm_eq_abs (fBar x y)] at hab
        nlinarith [norm_nonneg x, norm_nonneg (T x y), sq_nonneg (‖x‖ - ‖T x y‖)]
      rw [integral_add hhalf_int (hbren y).1.2.1.norm, integral_div,
        integral_add hPX_sq hTsq, hTsq_eq] at hcalc
      exact hcalc
  have hg_XY_int : Integrable (fun p : E × F ↦ (realPartialFenchelConjugate fBar p.1 p.2).toReal)
      P_XY :=
    (integrable_compProd_swap_iff hY_law hcond hconj_meas.ereal_toReal.aestronglyMeasurable).1
      hg_comp_int
  exact ⟨hf_int, hfin_XY, hg_XY_int⟩

private lemma mkDualObj_eq_iterated_integrals {P_X : Measure E} {P_Y : Measure F}
    {P_XY : Measure (E × F)} {κ : Kernel F E}
    [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Y] [IsMarkovKernel κ]
    (hY_law : HasLaw Prod.snd P_Y P_XY) (hcond : HasCondDistrib Prod.fst Prod.snd κ P_XY)
    {g : E → F → ℝ} (hg_pot : IsDualPotential P_X g) (hg_int : IsDualIntegrable P_X P_Y P_XY g) :
    mkDualObj P_X P_Y P_XY g =
      (∫ y, (∫ x, g x y ∂P_X) ∂P_Y) +
        (∫ y, (∫ z, (realPartialFenchelConjugate g z y).toReal ∂(κ y)) ∂P_Y) ∧
      (∀ᵐ y ∂P_Y, Integrable (fun z ↦ (realPartialFenchelConjugate g z y).toReal) (κ y) ∧
        ∀ᵐ z ∂(κ y), realPartialFenchelConjugate g z y ≠ ⊤) ∧
      Integrable (fun y ↦ ∫ z, (realPartialFenchelConjugate g z y).toReal ∂(κ y)) P_Y ∧
      Integrable (fun y ↦ ∫ x, g x y ∂P_X) P_Y := by
  have hgconj_meas : Measurable (Function.uncurry (realPartialFenchelConjugate g)) :=
    measurable_realPartialFenchelConjugate hg_pot.1 hg_pot.2.1
  have h1 : ∫ p : E × F, g p.1 p.2 ∂(P_X.prod P_Y) = ∫ y, (∫ x, g x y ∂P_X) ∂P_Y :=
    integral_prod_symm _ hg_int.1
  have hg_comp : Integrable (fun q : F × E ↦ (realPartialFenchelConjugate g q.2 q.1).toReal)
      (P_Y ⊗ₘ κ) :=
    (integrable_compProd_swap_iff hY_law hcond
      hgconj_meas.ereal_toReal.aestronglyMeasurable).2 hg_int.2.2
  have hsymm := hasLaw_swap_compProd_symm hY_law hcond
  have h2meas : AEStronglyMeasurable
      (fun p : E × F ↦ (realPartialFenchelConjugate g p.1 p.2).toReal) P_XY :=
    hgconj_meas.ereal_toReal.aestronglyMeasurable
  have h2 : ∫ p : E × F, (realPartialFenchelConjugate g p.1 p.2).toReal ∂P_XY =
      ∫ y, (∫ z, (realPartialFenchelConjugate g z y).toReal ∂(κ y)) ∂P_Y := by
    rw [← hsymm.integral_comp h2meas]
    dsimp only [Function.comp_def]
    exact Measure.integral_compProd hg_comp
  have hfin_comp : ∀ᵐ q ∂(P_Y ⊗ₘ κ), realPartialFenchelConjugate g q.2 q.1 ≠ ⊤ := by
    have hm : Measurable (fun p : E × F ↦ realPartialFenchelConjugate g p.1 p.2 ≠ ⊤) :=
      (hgconj_meas.eq_const ⊤).not
    exact (hsymm.ae_iff hm).2 (hg_int.2.1.mono fun _ h ↦ h.1)
  have hprod_g_int : Integrable (fun y : F ↦ ∫ x, g x y ∂P_X) P_Y :=
    ((Measure.measurePreserving_swap (μ := P_Y) (ν := P_X)).integrable_comp_of_integrable
      hg_int.1).integral_prod_left
  refine ⟨by rw [mkDualObj_def, h1, h2], ?_, hg_comp.integral_compProd, hprod_g_int⟩
  filter_upwards [hg_comp.ae_of_compProd, Measure.ae_ae_of_ae_compProd hfin_comp] with y hy1 hy2
  exact ⟨hy1, hy2⟩

/-- **Dual lower bound (`eq:OT-f`)**: for any admissible dual potential `g` and any measurable
map `T` pushing `P_X` to `κ y` for all `y`, the dual objective is bounded below by
`∫ y, ∫ x, ⟪x, T x y⟫ ∂P_X ∂P_Y`. -/
theorem mkDualObj_lower_bound {P_X : Measure E} [IsProbabilityMeasure P_X]
    {P_Y : Measure F} [IsProbabilityMeasure P_Y] {P_XY : Measure (E × F)}
    {κ : Kernel F E} [IsMarkovKernel κ]
    (hPX2 : MemLp id 2 P_X) (hX_law : HasLaw Prod.fst P_X P_XY)
    (hY_law : HasLaw Prod.snd P_Y P_XY) (hκ2 : ∀ y : F, MemLp id 2 (κ y))
    (hcond : HasCondDistrib Prod.fst Prod.snd κ P_XY)
    {T : E → F → E} (hT_meas : Measurable (Function.uncurry T))
    (hT_law : ∀ y : F, HasLaw (fun x ↦ T x y) (κ y) P_X)
    {g : E → F → ℝ} (hg_pot : IsDualPotential P_X g) (hg_int : IsDualIntegrable P_X P_Y P_XY g) :
    ∫ y, (∫ x, ⟪x, T x y⟫ ∂P_X) ∂P_Y ≤ mkDualObj P_X P_Y P_XY g := by
  obtain ⟨hobj, hae, hk_int, hg_y_int⟩ :=
    mkDualObj_eq_iterated_integrals hY_law hcond hg_pot hg_int
  obtain ⟨-, -, hinner_y_int⟩ :=
    integrable_prod_norm_sq_and_inner hPX2 hX_law hY_law hcond hT_meas hT_law
  have hgconj_meas : Measurable (Function.uncurry (realPartialFenchelConjugate g)) :=
    measurable_realPartialFenchelConjugate hg_pot.1 hg_pot.2.1
  have hPX_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) P_X := by
    simpa using hPX2.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hmono_y : ∀ᵐ y ∂P_Y, ∫ x, ⟪x, T x y⟫ ∂P_X ≤
      (∫ x, g x y ∂P_X) + ∫ z, (realPartialFenchelConjugate g z y).toReal ∂(κ y) := by
    filter_upwards [hae] with y ⟨hy_int, hy_fin⟩
    have hm_z : Measurable (fun z : E ↦ realPartialFenchelConjugate g z y) :=
      hgconj_meas.comp (measurable_id.prodMk measurable_const)
    have hm_conj : Measurable (fun z : E ↦ (realPartialFenchelConjugate g z y).toReal) :=
      hm_z.ereal_toReal
    have hm_fin : Measurable (fun z : E ↦ realPartialFenchelConjugate g z y ≠ ⊤) :=
      (hm_z.eq_const ⊤).not
    have hT_fin : ∀ᵐ x ∂P_X, realPartialFenchelConjugate g (T x y) y ≠ ⊤ :=
      ((hT_law y).ae_iff hm_fin).2 hy_fin
    have hT_int : Integrable (fun x ↦ (realPartialFenchelConjugate g (T x y) y).toReal) P_X :=
      (hT_law y).integrable_comp hy_int
    have hT_eq : ∫ z, (realPartialFenchelConjugate g z y).toReal ∂(κ y) =
        ∫ x, (realPartialFenchelConjugate g (T x y) y).toReal ∂P_X :=
      ((hT_law y).integral_comp hm_conj.aestronglyMeasurable).symm
    have hin_y : Integrable (fun x ↦ ⟪x, T x y⟫) P_X :=
      integrable_inner_id_slice hPX_sq (hκ2 y)
        (hT_meas.comp (measurable_id.prodMk measurable_const)) (hT_law y)
    rw [hT_eq, ← integral_add (hg_pot.2.2 y) hT_int]
    refine integral_mono_ae hin_y ((hg_pot.2.2 y).add hT_int) ?_
    filter_upwards [hT_fin] with x hx
    simpa [realPartialFenchelConjugate_def, innerₗ_apply_apply] using
      TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ E) (EReal.coe_ne_top (g x y)) hx
  rw [hobj, ← integral_add hg_y_int hk_int]
  exact integral_mono_ae hinner_y_int (hg_y_int.add hk_int) hmono_y

/-- Exact evaluation of `mkDualObj` at a measurable selection of normalized convex Brenier
potentials `(fBar, T)`. -/
theorem mkDualObj_normalized_brenier_eq {P_X : Measure E} [IsProbabilityMeasure P_X]
    {P_Y : Measure F} [IsProbabilityMeasure P_Y] {P_XY : Measure (E × F)}
    {κ : Kernel F E} [IsMarkovKernel κ]
    (hPX : P_X ≪ (volume : Measure E)) (hPX2 : MemLp id 2 P_X)
    (hX_law : HasLaw Prod.fst P_X P_XY) (hY_law : HasLaw Prod.snd P_Y P_XY)
    (hκ2 : ∀ y : F, MemLp id 2 (κ y)) (hcond : HasCondDistrib Prod.fst Prod.snd κ P_XY)
    {fBar : E → F → ℝ} {T : E → F → E} (hf_meas : Measurable (Function.uncurry fBar))
    (hT_meas : Measurable (Function.uncurry T))
    (hbren : ∀ y : F, IsBrenierPotentialFor P_X (κ y) (fun x ↦ fBar x y))
    (hT : ∀ x : E, ∀ y : F, T x y = ∇ (fun z ↦ fBar z y) x) :
    mkDualObj P_X P_Y P_XY fBar = ∫ y, (∫ x, ⟪x, T x y⟫ ∂P_X) ∂P_Y := by
  have hgrad_meas : Measurable (Function.uncurry fun x y ↦ gradient (fun z ↦ fBar z y) x) := by
    convert hT_meas using 2; ext x y; exact (hT x y).symm
  have hf_pot : IsDualPotential P_X fBar :=
    ⟨hf_meas, fun y ↦ (hbren y).1.1, fun y ↦ (hbren y).1.2.1⟩
  have hf_int := isDualIntegrable_normalized_brenier hPX hPX2 hX_law hY_law hκ2 hcond
    hf_meas hgrad_meas hbren
  obtain ⟨hobj, -, -, -⟩ := mkDualObj_eq_iterated_integrals hY_law hcond hf_pot hf_int
  have hT_law : ∀ y : F, HasLaw (fun x ↦ T x y) (κ y) P_X := fun y ↦ by
    convert (hbren y).2.1 using 1; ext x; exact hT x y
  have hf_zero : ∫ y, (∫ x, fBar x y ∂P_X) ∂P_Y = 0 := by
    simp_rw [fun y ↦ (hbren y).1.2.2, integral_zero]
  have hconj_meas : Measurable (Function.uncurry (realPartialFenchelConjugate fBar)) :=
    measurable_realPartialFenchelConjugate hf_meas fun y ↦ (hbren y).1.1
  have hPX_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) P_X := by
    simpa using hPX2.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hconj_y : ∀ y : F, ∫ z, (realPartialFenchelConjugate fBar z y).toReal ∂(κ y) =
      ∫ x, ⟪x, T x y⟫ ∂P_X := fun y ↦ by
    have hm : AEStronglyMeasurable (fun z : E ↦ (realPartialFenchelConjugate fBar z y).toReal)
        (κ y) :=
      (hconj_meas.comp (measurable_id.prodMk measurable_const)).ereal_toReal.aestronglyMeasurable
    rw [← (hT_law y).integral_comp hm]
    dsimp only [Function.comp_def]
    have hsub := mem_subdifferential_of_isBrenierPotentialFor hPX hbren hT y
    have heq_ae : (fun x ↦ (realPartialFenchelConjugate fBar (T x y) y).toReal) =ᵐ[P_X]
        fun x ↦ ⟪x, T x y⟫ - fBar x y :=
      hsub.mono fun x hx ↦ by dsimp only; rw [hx.2, EReal.toReal_coe]
    have hin : Integrable (fun x ↦ ⟪x, T x y⟫) P_X :=
      integrable_inner_id_slice hPX_sq (hκ2 y)
        (hT_meas.comp (measurable_id.prodMk measurable_const)) (hT_law y)
    rw [integral_congr_ae heq_ae, integral_sub hin (hbren y).1.2.1, (hbren y).1.2.2, sub_zero]
  rw [hobj, hf_zero, zero_add]
  exact integral_congr_ae (.of_forall hconj_y)

end DualProblem

private lemma memLp_id_two_iff_lintegral_lt_top {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} :
    MemLp (id : E → E) 2 μ ↔ ∫⁻ x : E, ‖x‖ₑ ^ 2 ∂μ < ⊤ := by
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    aestronglyMeasurable_id]
  simp only [ENNReal.toReal_ofNat, id_eq, ENNReal.rpow_two]

/-! ### 3. Monge–Kantorovich Duality, Optimality, and Uniqueness -/

section OptimalityAndUniqueness

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F]

/-- Monge–Kantorovich duality identity connecting the optimal dual value `mkDualObj` and the
triangular quadratic transport cost `triangularQuadCost`. -/
theorem mkDualObj_eq_monge_duality {P_X : Measure E} [IsProbabilityMeasure P_X]
    {P_Y : Measure F} [IsProbabilityMeasure P_Y] {P_XY : Measure (E × F)}
    {κ : Kernel F E} [IsMarkovKernel κ]
    (hPX : P_X ≪ (volume : Measure E)) (hPX2 : MemLp id 2 P_X)
    (hX_law : HasLaw Prod.fst P_X P_XY) (hY_law : HasLaw Prod.snd P_Y P_XY)
    (hκ2 : ∀ y : F, MemLp id 2 (κ y)) (hcond : HasCondDistrib Prod.fst Prod.snd κ P_XY)
    {fBar : E → F → ℝ} {T : E → F → E} (hf_meas : Measurable (Function.uncurry fBar))
    (hT_meas : Measurable (Function.uncurry T))
    (hbren : ∀ y : F, IsBrenierPotentialFor P_X (κ y) (fun x ↦ fBar x y))
    (hT : ∀ x : E, ∀ y : F, T x y = ∇ (fun z ↦ fBar z y) x) :
    triangularQuadCost P_X P_Y T ≠ ⊤ ∧
      mkDualObj P_X P_Y P_XY fBar =
        (∫ x, ‖x‖ ^ 2 ∂P_X) - (1 / 2 : ℝ) * (triangularQuadCost P_X P_Y T).toReal := by
  have hT_law : ∀ y : F, HasLaw (fun x ↦ T x y) (κ y) P_X := fun y ↦ by
    convert (hbren y).2.1 using 1; ext x; exact hT x y
  obtain ⟨hT_sq, hinner, -⟩ :=
    integrable_prod_norm_sq_and_inner hPX2 hX_law hY_law hcond hT_meas hT_law
  have hPX_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) P_X := by
    simpa using hPX2.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hp1_sq : Integrable (fun p : E × F ↦ ‖p.1‖ ^ 2) (P_X.prod P_Y) :=
    (measurePreserving_fst (μ := P_X) (ν := P_Y)).integrable_comp_of_integrable hPX_sq
  have hdiff_sq : Integrable (fun p : E × F ↦ ‖T p.1 p.2 - p.1‖ ^ 2) (P_X.prod P_Y) := by
    have heq : (fun p : E × F ↦ ‖T p.1 p.2 - p.1‖ ^ 2) =
        fun p ↦ ‖T p.1 p.2‖ ^ 2 - 2 * ⟪p.1, T p.1 p.2⟫ + ‖p.1‖ ^ 2 := by
      ext p; rw [norm_sub_sq_real, real_inner_comm]
    rw [heq]
    exact (hT_sq.sub (hinner.const_mul 2)).add hp1_sq
  have hcost_eq : triangularQuadCost P_X P_Y T =
      ENNReal.ofReal (∫ p : E × F, ‖T p.1 p.2 - p.1‖ ^ 2 ∂(P_X.prod P_Y)) := by
    rw [triangularQuadCost_def,
      ofReal_integral_eq_lintegral_ofReal hdiff_sq (.of_forall fun _ ↦ sq_nonneg _)]
  have hne_top : triangularQuadCost P_X P_Y T ≠ ⊤ := by rw [hcost_eq]; exact ENNReal.ofReal_ne_top
  have hsec := integrable_secondMoment_kernel hPX2 hX_law hY_law hcond
  have hTsq_eq : ∫ p : E × F, ‖T p.1 p.2‖ ^ 2 ∂(P_X.prod P_Y) = ∫ x, ‖x‖ ^ 2 ∂P_X := by
    rw [integral_prod_symm _ hT_sq]
    have h1 : ∀ y : F, ∫ x, ‖T x y‖ ^ 2 ∂P_X = ∫ z, ‖z‖ ^ 2 ∂(κ y) := fun y ↦
      (hT_law y).integral_comp (continuous_norm.pow 2).measurable.aestronglyMeasurable
    simp_rw [h1]
    exact hsec.2
  have hp1_eq : ∫ p : E × F, ‖p.1‖ ^ 2 ∂(P_X.prod P_Y) = ∫ x, ‖x‖ ^ 2 ∂P_X := by
    have hm : AEStronglyMeasurable (fun x : E ↦ ‖x‖ ^ 2) P_X :=
      (continuous_norm.pow 2).measurable.aestronglyMeasurable
    simpa only [Function.comp_def] using
      ((measurePreserving_fst (μ := P_X) (ν := P_Y)).hasLaw.integral_comp hm)
  have hmk_eq := mkDualObj_normalized_brenier_eq hPX hPX2 hX_law hY_law hκ2 hcond hf_meas hT_meas
    hbren hT
  have hinner_eq : ∫ p : E × F, ⟪p.1, T p.1 p.2⟫ ∂(P_X.prod P_Y) = mkDualObj P_X P_Y P_XY fBar := by
    rw [integral_prod_symm _ hinner, hmk_eq]
  have hcost_real : (triangularQuadCost P_X P_Y T).toReal =
      2 * (∫ x, ‖x‖ ^ 2 ∂P_X) - 2 * mkDualObj P_X P_Y P_XY fBar := by
    rw [hcost_eq, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
    have heq : (fun p : E × F ↦ ‖T p.1 p.2 - p.1‖ ^ 2) =
        fun p ↦ ‖T p.1 p.2‖ ^ 2 - 2 * ⟪p.1, T p.1 p.2⟫ + ‖p.1‖ ^ 2 := by
      ext p; rw [norm_sub_sq_real, real_inner_comm]
    have hsub_int : Integrable (fun p : E × F ↦ ‖T p.1 p.2‖ ^ 2 - 2 * ⟪p.1, T p.1 p.2⟫)
        (P_X.prod P_Y) := hT_sq.sub (hinner.const_mul 2)
    have htwo_int : Integrable (fun p : E × F ↦ 2 * ⟪p.1, T p.1 p.2⟫) (P_X.prod P_Y) :=
      hinner.const_mul 2
    rw [heq, integral_add hsub_int hp1_sq, integral_sub hT_sq htwo_int, integral_const_mul,
      hTsq_eq, hinner_eq, hp1_eq]
    ring
  refine ⟨hne_top, ?_⟩
  linarith

/-- A measurable selection of normalized convex Brenier potentials `fBar` minimizes `mkDualObj`. -/
theorem isMKDualMinimizer_normalized_brenier {P_X : Measure E} [IsProbabilityMeasure P_X]
    {P_Y : Measure F} [IsProbabilityMeasure P_Y] {P_XY : Measure (E × F)}
    {κ : Kernel F E} [IsMarkovKernel κ]
    (hPX : P_X ≪ (volume : Measure E)) (hPX2 : MemLp id 2 P_X)
    (hX_law : HasLaw Prod.fst P_X P_XY) (hY_law : HasLaw Prod.snd P_Y P_XY)
    (hκ2 : ∀ y : F, MemLp id 2 (κ y)) (hcond : HasCondDistrib Prod.fst Prod.snd κ P_XY)
    {fBar : E → F → ℝ} (hf_meas : Measurable (Function.uncurry fBar))
    (hgrad_meas : Measurable (Function.uncurry fun x y ↦ gradient (fun z ↦ fBar z y) x))
    (hbren : ∀ y : F, IsBrenierPotentialFor P_X (κ y) (fun x ↦ fBar x y)) :
    IsMKDualMinimizer P_X P_Y P_XY fBar := by
  refine ⟨⟨hf_meas, fun y ↦ (hbren y).1.1, fun y ↦ (hbren y).1.2.1⟩,
    isDualIntegrable_normalized_brenier hPX hPX2 hX_law hY_law hκ2 hcond hf_meas hgrad_meas hbren,
    fun g hg_pot hg_int ↦ ?_⟩
  rw [mkDualObj_normalized_brenier_eq hPX hPX2 hX_law hY_law hκ2 hcond hf_meas hgrad_meas
    hbren (fun _ _ ↦ rfl)]
  exact mkDualObj_lower_bound hPX2 hX_law hY_law hκ2 hcond hgrad_meas
    (fun y ↦ (hbren y).2.1) hg_pot hg_int

/-- The gradient map `T(x, y) = ∇_x fBar(x, y)` induced by a measurable normalized Brenier
potential `fBar` is a triangular Monge minimizer (`eq:OT-S`). -/
theorem isTriangularMongeMinimizer_normalized_brenier {P_X : Measure E} [IsProbabilityMeasure P_X]
    {P_Y : Measure F} [IsProbabilityMeasure P_Y] {P_XY : Measure (E × F)}
    {κ : Kernel F E} [IsMarkovKernel κ]
    (hPX : P_X ≪ (volume : Measure E)) (hPX2 : MemLp id 2 P_X)
    (hX_law : HasLaw Prod.fst P_X P_XY) (hY_law : HasLaw Prod.snd P_Y P_XY)
    (hκ2 : ∀ y : F, MemLp id 2 (κ y)) (hcond : HasCondDistrib Prod.fst Prod.snd κ P_XY)
    {fBar : E → F → ℝ} {T : E → F → E} (hf_meas : Measurable (Function.uncurry fBar))
    (hT_meas : Measurable (Function.uncurry T))
    (hbren : ∀ y : F, IsBrenierPotentialFor P_X (κ y) (fun x ↦ fBar x y))
    (hT : ∀ x : E, ∀ y : F, T x y = ∇ (fun z ↦ fBar z y) x) :
    IsTriangularMongeMinimizer P_X P_Y P_XY T := by
  have hT_law : ∀ y : F, HasLaw (fun x ↦ T x y) (κ y) P_X := fun y ↦ by
    convert (hbren y).2.1 using 1; ext x; exact hT x y
  have htri_meas : Measurable (triangularMap T) := by
    rw [triangularMap_def]; exact hT_meas.prodMk measurable_snd
  have hT_adm : IsTriangularTransportMap P_X P_Y P_XY T := by
    refine ⟨hT_meas, ⟨htri_meas.aemeasurable, ?_⟩⟩
    ext s hs
    have h1 : (P_X.prod P_Y).map (triangularMap T) s =
        ∫⁻ p : E × F, s.indicator 1 (T p.1 p.2, p.2) ∂(P_X.prod P_Y) := by
      rw [Measure.map_apply htri_meas hs, ← lintegral_indicator_one (htri_meas hs)]
      rfl
    have hs_ind : Measurable (fun p : E × F ↦ s.indicator (1 : E × F → ℝ≥0∞) (T p.1 p.2, p.2)) :=
      (measurable_one.indicator hs).comp (hT_meas.prodMk measurable_snd)
    have h2 : ∫⁻ p : E × F, s.indicator 1 (T p.1 p.2, p.2) ∂(P_X.prod P_Y) =
        ∫⁻ y, ∫⁻ x, s.indicator 1 (T x y, y) ∂P_X ∂P_Y :=
      lintegral_prod_symm _ hs_ind.aemeasurable
    have h3 : ∫⁻ y, ∫⁻ x, s.indicator 1 (T x y, y) ∂P_X ∂P_Y =
        ∫⁻ y, ∫⁻ z, s.indicator 1 (z, y) ∂(κ y) ∂P_Y := by
      congr 1; ext y
      exact (hT_law y).lintegral_comp ((measurable_one.indicator hs).comp
        (measurable_id.prodMk measurable_const)).aemeasurable
    have h4 : ∫⁻ y, ∫⁻ z, s.indicator 1 (z, y) ∂(κ y) ∂P_Y =
        ∫⁻ q : F × E, s.indicator 1 q.swap ∂(P_Y ⊗ₘ κ) :=
      (Measure.lintegral_compProd ((measurable_one.indicator hs).comp measurable_swap)).symm
    have h5 : ∫⁻ q : F × E, s.indicator 1 q.swap ∂(P_Y ⊗ₘ κ) = P_XY s := by
      rw [(hasLaw_swap_compProd_symm hY_law hcond).lintegral_comp
        (measurable_one.indicator hs).aemeasurable]
      exact lintegral_indicator_one hs
    rw [h1, h2, h3, h4, h5]
  refine ⟨hT_adm, le_antisymm ?_ (triangularMongeCost_le_triangularQuadCost hT_adm)⟩
  refine le_triangularMongeCost fun S hS ↦ ?_
  have hgrad_meas : Measurable (Function.uncurry fun x y ↦ gradient (fun z ↦ fBar z y) x) := by
    convert hT_meas using 2; ext x y; exact (hT x y).symm
  have hf_int := isDualIntegrable_normalized_brenier hPX hPX2 hX_law hY_law hκ2 hcond
    hf_meas hgrad_meas hbren
  have hPX_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) P_X := by
    simpa using hPX2.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hp1_sq : Integrable (fun p : E × F ↦ ‖p.1‖ ^ 2) (P_X.prod P_Y) :=
    (measurePreserving_fst (μ := P_X) (ν := P_Y)).integrable_comp_of_integrable hPX_sq
  have hS_law_X : HasLaw (fun p : E × F ↦ S p.1 p.2) P_X (P_X.prod P_Y) :=
    hX_law.comp hS.2
  have hS_sq : Integrable (fun p : E × F ↦ ‖S p.1 p.2‖ ^ 2) (P_X.prod P_Y) :=
    hS_law_X.integrable_comp hPX_sq
  have hS_sq_eq : ∫ p : E × F, ‖S p.1 p.2‖ ^ 2 ∂(P_X.prod P_Y) = ∫ x, ‖x‖ ^ 2 ∂P_X :=
    hS_law_X.integral_comp (continuous_norm.pow 2).measurable.aestronglyMeasurable
  have hS_inner : Integrable (fun p : E × F ↦ ⟪p.1, S p.1 p.2⟫) (P_X.prod P_Y) :=
    integrable_inner_fst_slice hp1_sq hS.1 hS_sq
  have hconj_meas : Measurable (Function.uncurry (realPartialFenchelConjugate fBar)) :=
    measurable_realPartialFenchelConjugate hf_meas fun y ↦ (hbren y).1.1
  have hS_fin : ∀ᵐ p ∂(P_X.prod P_Y),
      realPartialFenchelConjugate fBar (S p.1 p.2) p.2 ≠ ⊤ := by
    have hm : Measurable (fun q : E × F ↦ realPartialFenchelConjugate fBar q.1 q.2 ≠ ⊤) :=
      (hconj_meas.eq_const ⊤).not
    exact (hS.2.ae_iff hm).2 (hf_int.2.1.mono fun _ h ↦ h.1)
  have hS_conj_int : Integrable
      (fun p : E × F ↦ (realPartialFenchelConjugate fBar (S p.1 p.2) p.2).toReal)
      (P_X.prod P_Y) :=
    hS.2.integrable_comp hf_int.2.2
  have hS_conj_eq : ∫ p : E × F, (realPartialFenchelConjugate fBar (S p.1 p.2) p.2).toReal
        ∂(P_X.prod P_Y) =
      ∫ q : E × F, (realPartialFenchelConjugate fBar q.1 q.2).toReal ∂P_XY :=
    hS.2.integral_comp hconj_meas.ereal_toReal.aestronglyMeasurable
  have hS_le_mk : ∫ p : E × F, ⟪p.1, S p.1 p.2⟫ ∂(P_X.prod P_Y) ≤
      mkDualObj P_X P_Y P_XY fBar := by
    calc ∫ p : E × F, ⟪p.1, S p.1 p.2⟫ ∂(P_X.prod P_Y)
        ≤ ∫ p : E × F,
            (fBar p.1 p.2 + (realPartialFenchelConjugate fBar (S p.1 p.2) p.2).toReal)
            ∂(P_X.prod P_Y) := by
          refine integral_mono_ae hS_inner (hf_int.1.add hS_conj_int) ?_
          filter_upwards [hS_fin] with p hp
          simpa [realPartialFenchelConjugate_def, innerₗ_apply_apply] using
            TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ E)
              (EReal.coe_ne_top (fBar p.1 p.2)) hp
      _ = (∫ p, fBar p.1 p.2 ∂(P_X.prod P_Y)) +
            ∫ p, (realPartialFenchelConjugate fBar (S p.1 p.2) p.2).toReal ∂(P_X.prod P_Y) :=
          integral_add hf_int.1 hS_conj_int
      _ = mkDualObj P_X P_Y P_XY fBar := by rw [hS_conj_eq, mkDualObj_def]
  have hS_diff_sq : Integrable (fun p : E × F ↦ ‖S p.1 p.2 - p.1‖ ^ 2) (P_X.prod P_Y) := by
    have heq : (fun p : E × F ↦ ‖S p.1 p.2 - p.1‖ ^ 2) =
        fun p ↦ ‖S p.1 p.2‖ ^ 2 - 2 * ⟪p.1, S p.1 p.2⟫ + ‖p.1‖ ^ 2 := by
      ext p; rw [norm_sub_sq_real, real_inner_comm]
    rw [heq]
    exact (hS_sq.sub (hS_inner.const_mul 2)).add hp1_sq
  have hp1_eq : ∫ p : E × F, ‖p.1‖ ^ 2 ∂(P_X.prod P_Y) = ∫ x, ‖x‖ ^ 2 ∂P_X := by
    have hm : AEStronglyMeasurable (fun x : E ↦ ‖x‖ ^ 2) P_X :=
      (continuous_norm.pow 2).measurable.aestronglyMeasurable
    simpa only [Function.comp_def] using
      ((measurePreserving_fst (μ := P_X) (ν := P_Y)).hasLaw.integral_comp hm)
  have hS_cost_real : 2 * (∫ x, ‖x‖ ^ 2 ∂P_X) - 2 * mkDualObj P_X P_Y P_XY fBar ≤
      ∫ p : E × F, ‖S p.1 p.2 - p.1‖ ^ 2 ∂(P_X.prod P_Y) := by
    have heq : (fun p : E × F ↦ ‖S p.1 p.2 - p.1‖ ^ 2) =
        fun p ↦ ‖S p.1 p.2‖ ^ 2 - 2 * ⟪p.1, S p.1 p.2⟫ + ‖p.1‖ ^ 2 := by
      ext p; rw [norm_sub_sq_real, real_inner_comm]
    have hS_sub_int : Integrable (fun p : E × F ↦ ‖S p.1 p.2‖ ^ 2 - 2 * ⟪p.1, S p.1 p.2⟫)
        (P_X.prod P_Y) := hS_sq.sub (hS_inner.const_mul 2)
    have hS_two_int : Integrable (fun p : E × F ↦ 2 * ⟪p.1, S p.1 p.2⟫) (P_X.prod P_Y) :=
      hS_inner.const_mul 2
    rw [heq, integral_add hS_sub_int hp1_sq, integral_sub hS_sq hS_two_int,
      integral_const_mul, hS_sq_eq, hp1_eq]
    linarith
  have ⟨hne_top, hdual⟩ := mkDualObj_eq_monge_duality hPX hPX2 hX_law hY_law hκ2 hcond
    hf_meas hT_meas hbren hT
  have hT_cost_le : (triangularQuadCost P_X P_Y T).toReal ≤
      ∫ p : E × F, ‖S p.1 p.2 - p.1‖ ^ 2 ∂(P_X.prod P_Y) := by linarith
  have hT_cost_eq : triangularQuadCost P_X P_Y T =
      ENNReal.ofReal (triangularQuadCost P_X P_Y T).toReal :=
    (ENNReal.ofReal_toReal hne_top).symm
  have hS_cost_eq : triangularQuadCost P_X P_Y S =
      ENNReal.ofReal (∫ p : E × F, ‖S p.1 p.2 - p.1‖ ^ 2 ∂(P_X.prod P_Y)) := by
    rw [triangularQuadCost_def,
      ofReal_integral_eq_lintegral_ofReal hS_diff_sq (.of_forall fun _ ↦ sq_nonneg _)]
  rw [hT_cost_eq, hS_cost_eq]
  exact ENNReal.ofReal_le_ofReal hT_cost_le

/-- Every minimizer `g` of `mkDualObj` satisfies `∇_x g(x, y) = T(x, y)` `P_X`-a.e. for
`P_Y`-a.e. `y`. -/
theorem gradient_ae_eq_of_isMKDualMinimizer {P_X : Measure E} [IsProbabilityMeasure P_X]
    {P_Y : Measure F} [IsProbabilityMeasure P_Y] {P_XY : Measure (E × F)}
    {κ : Kernel F E} [IsMarkovKernel κ]
    (hPX : P_X ≪ (volume : Measure E)) (hPX2 : MemLp id 2 P_X)
    (hX_law : HasLaw Prod.fst P_X P_XY) (hY_law : HasLaw Prod.snd P_Y P_XY)
    (hκ2 : ∀ y : F, MemLp id 2 (κ y)) (hcond : HasCondDistrib Prod.fst Prod.snd κ P_XY)
    {fBar : E → F → ℝ} {T : E → F → E} (hf_meas : Measurable (Function.uncurry fBar))
    (hT_meas : Measurable (Function.uncurry T))
    (hbren : ∀ y : F, IsBrenierPotentialFor P_X (κ y) (fun x ↦ fBar x y))
    (hT : ∀ x : E, ∀ y : F, T x y = ∇ (fun z ↦ fBar z y) x)
    {g : E → F → ℝ} (hg : IsMKDualMinimizer P_X P_Y P_XY g) :
    ∀ᵐ y ∂P_Y, (fun x ↦ gradient (fun z ↦ g z y) x) =ᵐ[P_X] (fun x ↦ T x y) := by
  have hT_law : ∀ y : F, HasLaw (fun x ↦ T x y) (κ y) P_X := fun y ↦ by
    convert (hbren y).2.1 using 1; ext x; exact hT x y
  have hgrad_meas : Measurable (Function.uncurry fun x y ↦ gradient (fun z ↦ fBar z y) x) := by
    convert hT_meas using 2; ext x y; exact (hT x y).symm
  have hf_min := isMKDualMinimizer_normalized_brenier hPX hPX2 hX_law hY_law hκ2 hcond
    hf_meas hgrad_meas hbren
  have hmk_eq : mkDualObj P_X P_Y P_XY g = ∫ y, (∫ x, ⟪x, T x y⟫ ∂P_X) ∂P_Y := by
    have hle := hf_min.2.2 g hg.1 hg.2.1
    have hge := hg.2.2 fBar hf_min.1 hf_min.2.1
    rw [← mkDualObj_normalized_brenier_eq hPX hPX2 hX_law hY_law hκ2 hcond hf_meas hT_meas
      hbren hT]
    exact le_antisymm hge hle
  obtain ⟨hobj, hae, hk_int, hg_y_int⟩ :=
    mkDualObj_eq_iterated_integrals hY_law hcond hg.1 hg.2.1
  obtain ⟨-, -, hinner_y_int⟩ :=
    integrable_prod_norm_sq_and_inner hPX2 hX_law hY_law hcond hT_meas hT_law
  have hgconj_meas : Measurable (Function.uncurry (realPartialFenchelConjugate g)) :=
    measurable_realPartialFenchelConjugate hg.1.1 hg.1.2.1
  have hPX_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) P_X := by
    simpa using hPX2.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  let gap : F → E → ℝ :=
    fun y x ↦ g x y + (realPartialFenchelConjugate g (T x y) y).toReal - ⟪x, T x y⟫
  have hsymm := hasLaw_swap_compProd_symm hY_law hcond
  have hbot_comp : ∀ᵐ q ∂(P_Y ⊗ₘ κ), realPartialFenchelConjugate g q.2 q.1 ≠ ⊥ := by
    have hm : Measurable (fun p : E × F ↦ realPartialFenchelConjugate g p.1 p.2 ≠ ⊥) :=
      (hgconj_meas.eq_const ⊥).not
    exact (hsymm.ae_iff hm).2 (hg.2.1.2.1.mono fun _ h ↦ h.2)
  have hgap_y_prop : ∀ᵐ y ∂P_Y, Integrable (gap y) P_X ∧ (0 ≤ᵐ[P_X] gap y) ∧
      (∀ᵐ x ∂P_X, realPartialFenchelConjugate g (T x y) y ≠ ⊤ ∧
        realPartialFenchelConjugate g (T x y) y ≠ ⊥) ∧
      ∫ x, gap y x ∂P_X =
        (∫ x, g x y ∂P_X) + (∫ z, (realPartialFenchelConjugate g z y).toReal ∂(κ y)) -
          ∫ x, ⟪x, T x y⟫ ∂P_X := by
    filter_upwards [hae, Measure.ae_ae_of_ae_compProd hbot_comp] with y ⟨hy_int, hy_fin⟩ hy_bot
    have hm_z : Measurable (fun z : E ↦ realPartialFenchelConjugate g z y) :=
      hgconj_meas.comp (measurable_id.prodMk measurable_const)
    have hm_conj : Measurable (fun z : E ↦ (realPartialFenchelConjugate g z y).toReal) :=
      hm_z.ereal_toReal
    have hm_fin : Measurable (fun z : E ↦ realPartialFenchelConjugate g z y ≠ ⊤) :=
      (hm_z.eq_const ⊤).not
    have hm_bot : Measurable (fun z : E ↦ realPartialFenchelConjugate g z y ≠ ⊥) :=
      (hm_z.eq_const ⊥).not
    have hT_fin : ∀ᵐ x ∂P_X, realPartialFenchelConjugate g (T x y) y ≠ ⊤ :=
      ((hT_law y).ae_iff hm_fin).2 hy_fin
    have hT_bot : ∀ᵐ x ∂P_X, realPartialFenchelConjugate g (T x y) y ≠ ⊥ :=
      ((hT_law y).ae_iff hm_bot).2 hy_bot
    have hT_int : Integrable (fun x ↦ (realPartialFenchelConjugate g (T x y) y).toReal) P_X :=
      (hT_law y).integrable_comp hy_int
    have hT_eq : ∫ z, (realPartialFenchelConjugate g z y).toReal ∂(κ y) =
        ∫ x, (realPartialFenchelConjugate g (T x y) y).toReal ∂P_X :=
      ((hT_law y).integral_comp hm_conj.aestronglyMeasurable).symm
    have hin_y : Integrable (fun x ↦ ⟪x, T x y⟫) P_X :=
      integrable_inner_id_slice hPX_sq (hκ2 y)
        (hT_meas.comp (measurable_id.prodMk measurable_const)) (hT_law y)
    refine ⟨((hg.1.2.2 y).add hT_int).sub hin_y, ?_, hT_fin.and hT_bot, ?_⟩
    · filter_upwards [hT_fin] with x hx
      have hfy := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ E)
        (EReal.coe_ne_top (g x y)) hx
      simp only [innerₗ_apply_apply, EReal.toReal_coe] at hfy
      dsimp only [gap, Pi.zero_apply]
      rw [realPartialFenchelConjugate_def]
      linarith
    · have hadd_y : Integrable
          (fun x : E ↦ g x y + (realPartialFenchelConjugate g (T x y) y).toReal) P_X :=
        (hg.1.2.2 y).add hT_int
      simp only [gap]
      rw [integral_sub hadd_y hin_y, integral_add (hg.1.2.2 y) hT_int, hT_eq]
  have hgap_Y_nn : 0 ≤ᵐ[P_Y] fun y ↦ ∫ x, gap y x ∂P_X :=
    hgap_y_prop.mono fun y hy ↦ integral_nonneg_of_ae hy.2.1
  have hgap_Y_int : Integrable (fun y ↦ ∫ x, gap y x ∂P_X) P_Y := by
    refine ((hg_y_int.add hk_int).sub hinner_y_int).congr ?_
    exact hgap_y_prop.mono fun y hy ↦ hy.2.2.2.symm
  have hgap_Y_zero : ∫ y, (∫ x, gap y x ∂P_X) ∂P_Y = 0 := by
    have hcalc : ∫ y, (∫ x, gap y x ∂P_X) ∂P_Y =
        ∫ y, ((∫ x, g x y ∂P_X) + (∫ z, (realPartialFenchelConjugate g z y).toReal ∂(κ y)) -
          ∫ x, ⟪x, T x y⟫ ∂P_X) ∂P_Y :=
      integral_congr_ae (hgap_y_prop.mono fun y hy ↦ hy.2.2.2)
    have hadd_Y : Integrable (fun y : F ↦ (∫ x, g x y ∂P_X) +
        ∫ z, (realPartialFenchelConjugate g z y).toReal ∂(κ y)) P_Y := hg_y_int.add hk_int
    rw [hcalc, integral_sub hadd_Y hinner_y_int, integral_add hg_y_int hk_int,
      ← hobj, hmk_eq, sub_self]
  have hgap_Y_ae_zero : ∀ᵐ y ∂P_Y, ∫ x, gap y x ∂P_X = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hgap_Y_nn hgap_Y_int).1 hgap_Y_zero
  filter_upwards [hgap_y_prop, hgap_Y_ae_zero] with y ⟨hy_int, hy_nn, hy_fin, _⟩ hy_zero
  have hgap_x_zero : ∀ᵐ x ∂P_X, gap y x = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hy_nn hy_int).1 hy_zero
  filter_upwards [hgap_x_zero, hy_fin, ae_differentiableAt_of_convexOn hPX (hg.1.2.1 y)] with
    x hx0 hx_fin hx_diff
  have hfy_er : ((g x y : EReal) + realPartialFenchelConjugate g (T x y) y) =
      (⟪x, T x y⟫ : EReal) := by
    have h1 : g x y + (realPartialFenchelConjugate g (T x y) y).toReal = ⟪x, T x y⟫ := by
      dsimp only [gap] at hx0; linarith
    rw [← EReal.coe_toReal hx_fin.1 hx_fin.2, ← EReal.coe_add, h1]
  have hmem : T x y ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (g z y : EReal)) x := by
    rw [TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq]
    simpa [realPartialFenchelConjugate_def, innerₗ_apply_apply] using hfy_er
  have hgrad_eq := TauCeti.gradient_toReal_eq_of_mem_subdifferential hmem
    (.of_forall fun _ ↦ EReal.coe_ne_top _) (by simpa only [EReal.toReal_coe] using hx_diff)
  simpa only [EReal.toReal_coe] using hgrad_eq

/-- Two mean-zero minimizers of `mkDualObj` coincide `P_Y`-almost everywhere whenever
Lebesgue measure is absolutely continuous with respect to `P_X`. -/
theorem eq_of_isMKDualMinimizer_of_integral_eq_zero {P_X : Measure E} [IsProbabilityMeasure P_X]
    {P_Y : Measure F} [IsProbabilityMeasure P_Y] {P_XY : Measure (E × F)}
    {κ : Kernel F E} [IsMarkovKernel κ]
    (hPX : P_X ≪ (volume : Measure E)) (hvol : (volume : Measure E) ≪ P_X)
    (hPX2 : MemLp id 2 P_X) (hX_law : HasLaw Prod.fst P_X P_XY)
    (hY_law : HasLaw Prod.snd P_Y P_XY) (hκ2 : ∀ y : F, MemLp id 2 (κ y))
    (hcond : HasCondDistrib Prod.fst Prod.snd κ P_XY)
    {fBar : E → F → ℝ} (hf_meas : Measurable (Function.uncurry fBar))
    (hgrad_meas : Measurable (Function.uncurry fun x y ↦ gradient (fun z ↦ fBar z y) x))
    (hbren : ∀ y : F, IsBrenierPotentialFor P_X (κ y) (fun x ↦ fBar x y))
    {g : E → F → ℝ} (hg : IsMKDualMinimizer P_X P_Y P_XY g)
    (hg0 : ∀ᵐ y ∂P_Y, ∫ x, g x y ∂P_X = 0) :
    ∀ᵐ y ∂P_Y, (fun x ↦ g x y) = fun x ↦ fBar x y := by
  have hgrad := gradient_ae_eq_of_isMKDualMinimizer hPX hPX2 hX_law hY_law hκ2 hcond
    hf_meas hgrad_meas hbren (fun _ _ ↦ rfl) hg
  filter_upwards [hgrad, hg0] with y hy_grad hy_zero
  exact eq_of_gradient_ae_eq_of_integral_eq hvol (hg.1.2.1 y) (hbren y).1.1
    (hbren y).1.2.1 (hy_zero.trans (hbren y).1.2.2.symm) hy_grad

/-- **Section 2 Theorem (`main.tex` lines 292–311; proof sketch lines 314–324)**: under mutual
absolute continuity of `P_X` with Lebesgue measure and finite second moments of `P_X` and all
posteriors `κ y`, there exist jointly measurable `(fBar, T)` such that `fBar` solves the
Monge–Kantorovich dual problem (`eq:OT-f`) uniquely (`P_Y`-a.e. once `y`-normalized to mean zero),
`T(x, y) = ∇_x fBar(x, y)` pushes `P_X` to `κ y` for every `y`, and `T` solves the triangular
Monge problem (`eq:OT-S`) with exact duality relation. (Note: `arXiv:2203.11869v2` drops per-`y`
bounded variance, `P_{X|Y=y} ≪ Leb`, and the uniqueness claim, assuming only `𝔼[‖X‖^2] < ∞` and
`P_X ≪ Leb`; see `variationalBayes_optimalTransport_theorem_ae` for the version without
`hκ2`.) -/
theorem variationalBayes_optimalTransport_theorem {P_X : Measure E} [IsProbabilityMeasure P_X]
    (hPX : P_X ≪ (volume : Measure E)) (hvol : (volume : Measure E) ≪ P_X)
    (hPX2 : MemLp id 2 P_X) {P_Y : Measure F} [IsProbabilityMeasure P_Y]
    {P_XY : Measure (E × F)} (hX_law : HasLaw Prod.fst P_X P_XY)
    (hY_law : HasLaw Prod.snd P_Y P_XY) {κ : Kernel F E} [IsMarkovKernel κ]
    (hκ2 : ∀ y : F, MemLp id 2 (κ y)) (hcond : HasCondDistrib Prod.fst Prod.snd κ P_XY) :
    ∃ (fBar : E → F → ℝ) (T : E → F → E),
      Measurable (Function.uncurry fBar) ∧
      Measurable (Function.uncurry T) ∧
      IsMKDualMinimizer P_X P_Y P_XY fBar ∧
      (∀ y : F, IsBrenierPotentialFor P_X (κ y) (fun x ↦ fBar x y)) ∧
      (∀ x : E, ∀ y : F, T x y = gradient (fun z ↦ fBar z y) x) ∧
      IsTriangularMongeMinimizer P_X P_Y P_XY T ∧
      mkDualObj P_X P_Y P_XY fBar =
        (∫ x, ‖x‖ ^ 2 ∂P_X) - (1 / 2 : ℝ) * (triangularQuadCost P_X P_Y T).toReal ∧
      (∀ g, IsMKDualMinimizer P_X P_Y P_XY g →
        ∀ᵐ y ∂P_Y, (fun x ↦ gradient (fun z ↦ g z y) x) =ᵐ[P_X] fun x ↦ T x y) ∧
      (∀ g, IsMKDualMinimizer P_X P_Y P_XY g → (∀ᵐ y ∂P_Y, ∫ x, g x y ∂P_X = 0) →
        ∀ᵐ y ∂P_Y, (fun x ↦ g x y) = fun x ↦ fBar x y) := by
  obtain ⟨fBar, T, hf_meas, hT_meas, _, hbren, hT⟩ :=
    exists_measurable_normalized_brenierPotential hPX hvol hPX2 κ hκ2
  have hgrad_meas : Measurable (Function.uncurry fun x y ↦ gradient (fun z ↦ fBar z y) x) := by
    convert hT_meas using 2; ext x y; exact (hT x y).symm
  refine ⟨fBar, T, hf_meas, hT_meas,
    isMKDualMinimizer_normalized_brenier hPX hPX2 hX_law hY_law hκ2 hcond
      hf_meas hgrad_meas hbren,
    hbren, hT,
    isTriangularMongeMinimizer_normalized_brenier hPX hPX2 hX_law hY_law hκ2 hcond
      hf_meas hT_meas hbren hT,
    (mkDualObj_eq_monge_duality hPX hPX2 hX_law hY_law hκ2 hcond hf_meas hT_meas hbren hT).2,
    fun g hg ↦ gradient_ae_eq_of_isMKDualMinimizer hPX hPX2 hX_law hY_law hκ2 hcond
      hf_meas hT_meas hbren hT hg,
    fun g hg hg0 ↦ eq_of_isMKDualMinimizer_of_integral_eq_zero hPX hvol hPX2 hX_law hY_law hκ2
      hcond hf_meas hgrad_meas hbren hg hg0⟩

/-- **Section 2 Theorem (`arXiv:2203.11869v2`, `main.tex` lines 292–311; proof sketch lines
314–324)**: version matching `arXiv:2203.11869v2`'s weakened moment assumption by dropping the
per-`y` bounded variance hypothesis `∀ y, MemLp id 2 (κ y)` (and `P_{X|Y=y} ≪ Leb`), assuming
only `𝔼[‖X‖^2] < ∞` (`hPX2 : MemLp id 2 P_X`) and mutual absolute continuity of `P_X` with
Lebesgue measure; yields `IsBrenierPotentialFor P_X (κ y)` for `P_Y`-a.e. `y`, dual and
triangular Monge optimality, exact duality relation, and `P_Y`-a.e. uniqueness (the uniqueness
claim was dropped in `v2`). -/
theorem variationalBayes_optimalTransport_theorem_ae {P_X : Measure E} [IsProbabilityMeasure P_X]
    (hPX : P_X ≪ (volume : Measure E)) (hvol : (volume : Measure E) ≪ P_X)
    (hPX2 : MemLp id 2 P_X) {P_Y : Measure F} [IsProbabilityMeasure P_Y]
    {P_XY : Measure (E × F)} (hX_law : HasLaw Prod.fst P_X P_XY)
    (hY_law : HasLaw Prod.snd P_Y P_XY) {κ : Kernel F E} [IsMarkovKernel κ]
    (hcond : HasCondDistrib Prod.fst Prod.snd κ P_XY) :
    ∃ (fBar : E → F → ℝ) (T : E → F → E),
      Measurable (Function.uncurry fBar) ∧
      Measurable (Function.uncurry T) ∧
      IsMKDualMinimizer P_X P_Y P_XY fBar ∧
      (∀ᵐ y ∂P_Y, IsBrenierPotentialFor P_X (κ y) (fun x ↦ fBar x y)) ∧
      (∀ x : E, ∀ y : F, T x y = gradient (fun z ↦ fBar z y) x) ∧
      IsTriangularMongeMinimizer P_X P_Y P_XY T ∧
      mkDualObj P_X P_Y P_XY fBar =
        (∫ x, ‖x‖ ^ 2 ∂P_X) - (1 / 2 : ℝ) * (triangularQuadCost P_X P_Y T).toReal ∧
      (∀ g, IsMKDualMinimizer P_X P_Y P_XY g →
        ∀ᵐ y ∂P_Y, (fun x ↦ gradient (fun z ↦ g z y) x) =ᵐ[P_X] fun x ↦ T x y) ∧
      (∀ g, IsMKDualMinimizer P_X P_Y P_XY g → (∀ᵐ y ∂P_Y, ∫ x, g x y ∂P_X = 0) →
        ∀ᵐ y ∂P_Y, (fun x ↦ g x y) = fun x ↦ fBar x y) := by
  classical
  let S : Set F := {y : F | ∫⁻ x : E, ‖x‖ₑ ^ 2 ∂(κ y) < ⊤}
  have hM_meas : Measurable fun y : F ↦ ∫⁻ x : E, ‖x‖ₑ ^ 2 ∂(κ y) :=
    Measurable.lintegral_kernel_prod_right (f := fun (_ : F) (x : E) ↦ ‖x‖ₑ ^ 2)
      ((measurable_eNorm.comp measurable_snd).pow_const 2)
  have hS_meas : MeasurableSet S := measurableSet_lt hM_meas measurable_const
  have h_eq_lintegral :
      ∫⁻ y : F, ∫⁻ x : E, ‖x‖ₑ ^ 2 ∂(κ y) ∂P_Y = ∫⁻ x : E, ‖x‖ₑ ^ 2 ∂P_X := by
    have hsymm := hasLaw_swap_compProd_symm hY_law hcond
    calc ∫⁻ y : F, ∫⁻ x : E, ‖x‖ₑ ^ 2 ∂(κ y) ∂P_Y
        = ∫⁻ q : F × E, ‖q.2‖ₑ ^ 2 ∂(P_Y ⊗ₘ κ) :=
          (Measure.lintegral_compProd ((measurable_eNorm.comp measurable_snd).pow_const 2)).symm
      _ = ∫⁻ p : E × F, ‖p.1‖ₑ ^ 2 ∂P_XY := by
          have hm : AEMeasurable (fun p : E × F ↦ ‖p.1‖ₑ ^ 2) P_XY :=
            ((measurable_eNorm.comp measurable_fst).pow_const 2).aemeasurable
          exact hsymm.lintegral_comp hm
      _ = ∫⁻ x : E, ‖x‖ₑ ^ 2 ∂P_X :=
          hX_law.lintegral_comp (measurable_eNorm.pow_const 2).aemeasurable
  have hS_ae : ∀ᵐ y ∂P_Y, y ∈ S := by
    have hne : ∫⁻ y : F, ∫⁻ x : E, ‖x‖ₑ ^ 2 ∂(κ y) ∂P_Y ≠ ⊤ := by
      rw [h_eq_lintegral]
      exact (memLp_id_two_iff_lintegral_lt_top.1 hPX2).ne
    exact ae_lt_top hM_meas hne
  let κ' : Kernel F E := Kernel.piecewise hS_meas κ (Kernel.const F P_X)
  have hκ'2 : ∀ y : F, MemLp id 2 (κ' y) := fun y ↦ by
    rw [Kernel.piecewise_apply]
    split_ifs with hy
    · exact memLp_id_two_iff_lintegral_lt_top.2 hy
    · simpa only [Kernel.const_apply] using hPX2
  have hκ'_ae : κ' =ᵐ[P_Y] κ := by
    filter_upwards [hS_ae] with y hy
    dsimp only [κ']
    rw [Kernel.piecewise_apply]
    split_ifs
    rfl
  have hcond' : HasCondDistrib Prod.fst Prod.snd κ' P_XY := by
    refine ⟨hcond.aemeasurable, ?_⟩
    rw [hcond.map_eq, hY_law.map_eq]
    exact (Measure.compProd_congr hκ'_ae).symm
  obtain ⟨fBar, T, hf_meas, hT_meas, hf_min, hbren', hT, hS_min, hdual, hgrad_uniq, hpot_uniq⟩ :=
    variationalBayes_optimalTransport_theorem hPX hvol hPX2 hX_law hY_law hκ'2 hcond'
  refine ⟨fBar, T, hf_meas, hT_meas, hf_min, ?_, hT, hS_min, hdual, hgrad_uniq, hpot_uniq⟩
  filter_upwards [hκ'_ae] with y hy
  exact hy ▸ hbren' y

end OptimalityAndUniqueness

/-! ### 4. KL-Divergence Characterization (`main.tex` Remark 1, lines 326–335) -/

section KLRemark

/-- The KL divergence `Q ↦ klDiv Q post` achieves its global minimum value `0` at `Q = post`. -/
theorem klDiv_posterior_min {E : Type*} [MeasurableSpace E] (Q post : Measure E)
    [SigmaFinite post] :
    InformationTheory.klDiv post post ≤ InformationTheory.klDiv Q post ∧
      InformationTheory.klDiv post post = 0 := by
  simp [InformationTheory.klDiv_self]

/-- For finite measures `Q` and `post`, `klDiv Q post = 0` holds if and only if `Q = post`. -/
theorem klDiv_posterior_eq_zero_iff {E : Type*} [MeasurableSpace E] (Q post : Measure E)
    [IsFiniteMeasure Q] [IsFiniteMeasure post] :
    InformationTheory.klDiv Q post = 0 ↔ Q = post :=
  InformationTheory.klDiv_eq_zero_iff

private lemma klDiv_bayes_ac_and_integrable {E : Type*} [MeasurableSpace E]
    (Q P_X post : Measure E) [IsProbabilityMeasure Q] [IsProbabilityMeasure P_X]
    [IsProbabilityMeasure post] {likelihood : E → ℝ} (hlik_meas : Measurable likelihood)
    (hlik_pos : ∀ x, 0 < likelihood x) {pY : ℝ} (hpY : 0 < pY)
    (hpost : post = P_X.withDensity (fun x ↦ ENNReal.ofReal (likelihood x / pY)))
    (hQP : Q ≪ P_X) (hlog_int : Integrable (fun x ↦ Real.log (likelihood x)) Q) :
    Q ≪ post ∧
      (llr Q post =ᵐ[Q] fun x ↦ llr Q P_X x - Real.log (likelihood x) + Real.log pY) ∧
      (Integrable (llr Q P_X) Q ↔ Integrable (llr Q post) Q) := by
  let g : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (likelihood x / pY)
  have hg_meas : Measurable g := ENNReal.continuous_ofReal.measurable.comp (hlik_meas.div_const pY)
  have hPX_post : P_X ≪ post := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_
    rw [hpost, withDensity_apply g hs, setLIntegral_eq_zero_iff hs hg_meas] at hs0
    simpa [ae_iff] using hs0.mono fun x hx hxs ↦
      (ENNReal.ofReal_pos.2 (div_pos (hlik_pos x) hpY)).ne' (hx hxs)
  have hQ_post : Q ≪ post := hQP.trans hPX_post
  have hllr_post_PX : llr post P_X =ᵐ[Q] fun x ↦ Real.log (likelihood x) - Real.log pY := by
    have hexp : post = P_X.withDensity fun x ↦
        ENNReal.ofReal (Real.exp (Real.log (likelihood x / pY))) := by
      rw [hpost]
      congr 1; ext x; rw [Real.exp_log (div_pos (hlik_pos x) hpY)]
    have h1 := TauCeti.llr_withDensity_exp (R := P_X)
      ((hlik_meas.div_const pY).log.aemeasurable)
    rw [← hexp] at h1
    filter_upwards [hQP.ae_le h1] with x hx
    rw [hx, Real.log_div (hlik_pos x).ne' hpY.ne']
  have hchain : llr Q post =ᵐ[Q] fun x ↦ llr Q P_X x - Real.log (likelihood x) + Real.log pY := by
    filter_upwards [TauCeti.llr_add_llr hQ_post hQP, hllr_post_PX] with x hadd hpost_x
    have h1 : llr Q post x + llr post P_X x = llr Q P_X x := hadd
    linarith
  have hint_iff : Integrable (llr Q P_X) Q ↔ Integrable (llr Q post) Q := by
    have hdiff_int : Integrable (fun x ↦ Real.log (likelihood x) - Real.log pY) Q :=
      hlog_int.sub (integrable_const _)
    rw [integrable_congr hchain]
    constructor <;> intro h
    · exact (h.sub hlog_int).add (integrable_const _)
    · have hback : llr Q P_X =
          fun x ↦ (llr Q P_X x - Real.log (likelihood x) + Real.log pY) +
            (Real.log (likelihood x) - Real.log pY) := by
        ext x; ring
      rw [hback]
      exact h.add hdiff_int
  exact ⟨hQ_post, hchain, hint_iff⟩

/-- **Bayes KL decomposition (`main.tex` lines 328–332)**: for a posterior
`post = P_X.withDensity (fun x ↦ ENNReal.ofReal (likelihood x / pY))` with `likelihood > 0`
and `pY > 0`, any `Q ≪ P_X` with `Q`-integrable `log ∘ likelihood` and `llr Q P_X` satisfies
`(klDiv Q post).toReal = (klDiv Q P_X).toReal - ∫ x, Real.log (likelihood x) ∂Q + Real.log pY`
and `klDiv Q post ≠ ⊤`. -/
theorem klDiv_bayes_decomp {E : Type*} [MeasurableSpace E] (Q P_X post : Measure E)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P_X] [IsProbabilityMeasure post]
    {likelihood : E → ℝ} (hlik_meas : Measurable likelihood) (hlik_pos : ∀ x, 0 < likelihood x)
    {pY : ℝ} (hpY : 0 < pY)
    (hpost : post = P_X.withDensity (fun x ↦ ENNReal.ofReal (likelihood x / pY)))
    (hQP : Q ≪ P_X) (hlog_int : Integrable (fun x ↦ Real.log (likelihood x)) Q)
    (hllr_int : Integrable (llr Q P_X) Q) :
    InformationTheory.klDiv Q post ≠ ⊤ ∧
      (InformationTheory.klDiv Q post).toReal =
        (InformationTheory.klDiv Q P_X).toReal -
          ∫ x, Real.log (likelihood x) ∂Q + Real.log pY := by
  obtain ⟨hQ_post, hchain, hint_iff⟩ :=
    klDiv_bayes_ac_and_integrable Q P_X post hlik_meas hlik_pos hpY hpost hQP hlog_int
  have hQ_post_int : Integrable (llr Q post) Q := hint_iff.1 hllr_int
  refine ⟨InformationTheory.klDiv_ne_top hQ_post hQ_post_int, ?_⟩
  have hsub_llr : Integrable (fun x : E ↦ llr Q P_X x - Real.log (likelihood x)) Q :=
    hllr_int.sub hlog_int
  rw [InformationTheory.toReal_klDiv_of_measure_eq hQ_post (by simp),
    InformationTheory.toReal_klDiv_of_measure_eq hQP (by simp),
    integral_congr_ae hchain, integral_add hsub_llr (integrable_const _),
    integral_sub hllr_int hlog_int, integral_const, probReal_univ, one_smul]

/-- **Variational Bayes KL minimizer (`main.tex` lines 328–332)**: among probability measures
`Q ≪ P_X` with `Q`-integrable `log ∘ likelihood` and `llr Q P_X`, the free-energy functional
`(klDiv Q P_X).toReal - ∫ x, Real.log (likelihood x) ∂Q` is uniquely minimized at `Q = post`
with minimum value `-Real.log pY`. -/
theorem klDiv_bayes_minimizer {E : Type*} [MeasurableSpace E] (P_X post : Measure E)
    [IsProbabilityMeasure P_X] [IsProbabilityMeasure post]
    {likelihood : E → ℝ} (hlik_meas : Measurable likelihood) (hlik_pos : ∀ x, 0 < likelihood x)
    {pY : ℝ} (hpY : 0 < pY)
    (hpost : post = P_X.withDensity (fun x ↦ ENNReal.ofReal (likelihood x / pY)))
    (hlog_post : Integrable (fun x ↦ Real.log (likelihood x)) post) :
    (InformationTheory.klDiv post P_X).toReal - ∫ x, Real.log (likelihood x) ∂post =
        -Real.log pY ∧
      ∀ Q : Measure E, [IsProbabilityMeasure Q] → Q ≪ P_X →
        Integrable (fun x ↦ Real.log (likelihood x)) Q → Integrable (llr Q P_X) Q →
        (InformationTheory.klDiv post P_X).toReal - ∫ x, Real.log (likelihood x) ∂post ≤
          (InformationTheory.klDiv Q P_X).toReal - ∫ x, Real.log (likelihood x) ∂Q ∧
        ((InformationTheory.klDiv post P_X).toReal - ∫ x, Real.log (likelihood x) ∂post =
          (InformationTheory.klDiv Q P_X).toReal - ∫ x, Real.log (likelihood x) ∂Q ↔ Q = post) := by
  have hpost_ac : post ≪ P_X := hpost ▸ withDensity_absolutelyContinuous _ _
  have hpost_llr : Integrable (llr post P_X) post := by
    obtain ⟨-, _, hint_iff⟩ :=
      klDiv_bayes_ac_and_integrable post P_X post hlik_meas hlik_pos hpY hpost hpost_ac hlog_post
    exact hint_iff.2 (by rw [integrable_congr (llr_self post)]; exact integrable_zero _ _ post)
  have hpost_eq : (InformationTheory.klDiv post P_X).toReal - ∫ x, Real.log (likelihood x) ∂post =
      -Real.log pY := by
    have hdec := (klDiv_bayes_decomp post P_X post hlik_meas hlik_pos hpY hpost hpost_ac
      hlog_post hpost_llr).2
    rw [InformationTheory.klDiv_self, ENNReal.toReal_zero] at hdec
    linarith
  refine ⟨hpost_eq, fun Q _ hQP hlog_int hllr_int ↦ ?_⟩
  obtain ⟨hne_top, hdec⟩ :=
    klDiv_bayes_decomp Q P_X post hlik_meas hlik_pos hpY hpost hQP hlog_int hllr_int
  have hnn : 0 ≤ (InformationTheory.klDiv Q post).toReal := ENNReal.toReal_nonneg
  refine ⟨by linarith, ?_⟩
  rw [hpost_eq]
  constructor <;> intro h
  · have hz_real : (InformationTheory.klDiv Q post).toReal = 0 := by linarith
    have hz : InformationTheory.klDiv Q post = 0 :=
      (ENNReal.toReal_eq_zero_iff _).1 hz_real |>.resolve_right hne_top
    exact InformationTheory.klDiv_eq_zero_iff.1 hz
  · subst h
    linarith

private lemma measure_finset_sum_apply {E ι : Type*} [MeasurableSpace E]
    (s : Finset ι) (μ : ι → Measure E) (A : Set E) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

/-- **Empirical-prior support collapse (`main.tex` line 333)**: if `P_emp` is the uniform
empirical measure on `N ≠ 0` particles `xs : Fin N → E` and `klDiv Q P_emp ≠ ⊤`, then
`Q ≪ P_emp`, `Q (Set.range xs)ᶜ = 0`, and `Q` collapses to a weighted sum of Dirac masses on the
particles `xs`. -/
theorem empirical_prior_klDiv_support {E : Type*} [DecidableEq E] [MeasurableSpace E]
    [MeasurableSingletonClass E] {N : ℕ} (hN : N ≠ 0) (xs : Fin N → E) (Q : Measure E)
    (hkl : InformationTheory.klDiv Q
      ((N⁻¹ : ℝ≥0∞) • ∑ i : Fin N, Measure.dirac (xs i)) ≠ ⊤) :
    let P_emp : Measure E := (N⁻¹ : ℝ≥0∞) • ∑ i : Fin N, Measure.dirac (xs i)
    P_emp Set.univ = 1 ∧ Q ≪ P_emp ∧ Q (Set.range xs)ᶜ = 0 ∧
      Q = ∑ x ∈ Finset.image xs Finset.univ, Q {x} • Measure.dirac x := by
  intro P_emp
  classical
  have hP_univ : P_emp Set.univ = 1 := by
    simp [P_emp, smul_apply,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 hN) (ENNReal.natCast_ne_top N)]
  have hQP : Q ≪ P_emp := (InformationTheory.klDiv_ne_top_iff.1 hkl).1
  have hP_compl : P_emp (Set.range xs)ᶜ = 0 := by
    have hs : MeasurableSet (Set.range xs)ᶜ := by
      have h1 : Set.range xs = ⋃ i : Fin N, {xs i} := Set.range_eq_iUnion xs
      rw [h1]
      exact (MeasurableSet.iUnion fun i ↦ measurableSet_singleton (xs i)).compl
    simp only [P_emp, smul_apply, measure_finset_sum_apply, smul_eq_mul]
    have hsum0 : ∑ i : Fin N, Measure.dirac (xs i) (Set.range xs)ᶜ = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [Measure.dirac_apply' _ hs]
        simp
    rw [hsum0, mul_zero]
  have hQ_compl : Q (Set.range xs)ᶜ = 0 := hQP hP_compl
  refine ⟨hP_univ, hQP, hQ_compl, ?_⟩
  ext s hs
  have hrange_meas : MeasurableSet (Set.range xs) := by
    rw [Set.range_eq_iUnion]
    exact MeasurableSet.iUnion fun i ↦ measurableSet_singleton (xs i)
  have hQs : Q s = Q (s ∩ Set.range xs) := by
    have hsplit := measure_inter_add_sdiff (μ := Q) s hrange_meas
    have hdiff0 : Q (s \ Set.range xs) = 0 :=
      measure_mono_null (fun _ hx ↦ hx.2) hQ_compl
    rw [hdiff0, add_zero] at hsplit
    exact hsplit.symm
  have hinter : s ∩ Set.range xs =
      ⋃ x ∈ (Finset.image xs Finset.univ).filter (· ∈ s), ({x} : Set E) := by
    ext x
    simp [and_comm]
  rw [hQs, hinter, measure_biUnion_finset]
  · simp only [measure_finset_sum_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hs, Set.indicator, Pi.one_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_filter]
  · exact fun x _ y _ hxy ↦ Set.disjoint_singleton.2 hxy
  · exact fun x _ ↦ measurableSet_singleton x

end KLRemark

end Papers.arxiv_2203_11869
