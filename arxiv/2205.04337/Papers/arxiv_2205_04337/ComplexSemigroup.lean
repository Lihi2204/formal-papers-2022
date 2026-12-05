module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamza Zougheib, Toufic El Arwadi, Mohammad
   El-Hindi, "Energy decay analysis for Porous elastic system with microtemperature : A second
   spectrum approach", arXiv:2205.04337, https://arxiv.org/abs/2205.04337. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_04337.Semigroup
public import TauCeti.Analysis.InnerProductSpace.Complexification
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Complexification
public import TauCeti.Analysis.Semigroups.Generator.ComplexLinear
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Compact
import PaperLib.Analysis.Sobolev.OneDimensionalHigher
import PaperLib.Analysis.Spectral.BirmanSchwinger.Basic
import TauCeti.Analysis.Semigroups.GrowthBound
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.RestrictScalars

/-!
# Hilbert Complexification and Compact Resolvent of the Porous Semigroup

This module lifts the real contraction semigroup `porousSemigroup P` on `EnergySpace P` to the
Hilbert-space complexification `ComplexEnergySpace P = WithLp 2 (TauCeti.Complexification
(EnergySpace P))` (`arXiv:2205.04337v1`, Section 3) under standard Lean axioms, identifies its
complex generator with `(porousGenerator P).complexifyL2`, proves the complex dissipation identity,
and establishes compact resolvent via one-dimensional Rellich–Kondrachov compactness and elliptic
`H²(0, l) ∩ H₀¹(0, l)` lifting.

## Main declarations

- `ComplexEnergySpace`, `porousComplexSemigroup`, `isComplexLinear_porousComplexSemigroup`,
  `porousComplexGenerator`, `porousComplexGenerator_eq`: complexified Hilbert state space,
  contraction semigroup, and complex generator identification.
- `re_inner_porousComplexGenerator_eq`: complex dissipation formula on
  `(porousComplexGenerator P).domain`.
- `isCompactOperator_porousGenerator_resolvent_one`,
  `isCompactOperator_porousComplexGenerator_resolvent_one`,
  `hasCompactResolvent_porousComplexGenerator`: compact resolvent at `λ = 1` and on `ρ(A_ℂ)`.
-/

public section
noncomputable section
namespace Papers.arxiv_2205_04337

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-- Hilbert-space complexification `WithLp 2 (TauCeti.Complexification (EnergySpace P))` carrying
the complex inner product inducing `‖X + i Y‖² = ‖X‖² + ‖Y‖²`. -/
abbrev ComplexEnergySpace (P : PorousCoefficients) : Type :=
  WithLp 2 (TauCeti.Complexification (EnergySpace P))

private def complexEnergyProdEquiv (P : PorousCoefficients) :
    ComplexEnergySpace P ≃L[ℝ] EnergySpace P × EnergySpace P :=
  (WithLp.complexificationEquivProd (EnergySpace P)).toContinuousLinearEquiv.trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EnergySpace P) (EnergySpace P))

private theorem complexEnergyProdEquiv_apply (P : PorousCoefficients) (z : ComplexEnergySpace P) :
    complexEnergyProdEquiv P z = (z.ofLp.re, z.ofLp.im) := by
  simp [complexEnergyProdEquiv]

private theorem complexEnergyProdEquiv_symm_re (P : PorousCoefficients)
    (p : EnergySpace P × EnergySpace P) :
    ((complexEnergyProdEquiv P).symm p).ofLp.re = p.1 := by
  have h := (complexEnergyProdEquiv P).apply_symm_apply p
  rw [complexEnergyProdEquiv_apply] at h
  exact congrArg Prod.fst h

private theorem complexEnergyProdEquiv_symm_im (P : PorousCoefficients)
    (p : EnergySpace P × EnergySpace P) :
    ((complexEnergyProdEquiv P).symm p).ofLp.im = p.2 := by
  have h := (complexEnergyProdEquiv P).apply_symm_apply p
  rw [complexEnergyProdEquiv_apply] at h
  exact congrArg Prod.snd h

/-- Complexified strongly continuous contraction semigroup on `ComplexEnergySpace P`. -/
@[expose] def porousComplexSemigroup (P : PorousCoefficients) :
    TauCeti.Semigroups.ContractionSemigroup (ComplexEnergySpace P) where
  toFun t := ((porousSemigroup P t).complexifyL2).restrictScalars ℝ
  map_zero' := by
    have hz : (porousSemigroup P 0 : EnergySpace P →L[ℝ] EnergySpace P) =
        ContinuousLinearMap.id ℝ (EnergySpace P) := by
      rw [← (porousSemigroup P).toStronglyContinuousSemigroup_apply 0,
        (porousSemigroup P).toStronglyContinuousSemigroup.map_zero]
    rw [hz, ContinuousLinearMap.complexifyL2_id]
    ext1 z; rfl
  map_add' s t := by
    have ha : (porousSemigroup P (s + t) : EnergySpace P →L[ℝ] EnergySpace P) =
        (porousSemigroup P s : EnergySpace P →L[ℝ] EnergySpace P).comp
          (porousSemigroup P t : EnergySpace P →L[ℝ] EnergySpace P) := by
      simp only [← (porousSemigroup P).toStronglyContinuousSemigroup_apply]
      exact (porousSemigroup P).toStronglyContinuousSemigroup.map_add s t
    rw [ha, ContinuousLinearMap.complexifyL2_comp]
    ext1 z; rfl
  continuousAt_zero' z := by
    have hre := (porousSemigroup P).toStronglyContinuousSemigroup.continuousAt_zero z.ofLp.re
    have him := (porousSemigroup P).toStronglyContinuousSemigroup.continuousAt_zero z.ofLp.im
    simp only [ContinuousAt, (porousSemigroup P).toStronglyContinuousSemigroup_apply] at hre him
    have ht := ((complexEnergyProdEquiv P).symm.continuous.continuousAt.tendsto).comp
      (hre.prodMk_nhds him)
    have heq : (fun t : ℝ≥0 ↦ ((porousSemigroup P t).complexifyL2).restrictScalars ℝ z) =
        (complexEnergyProdEquiv P).symm ∘ fun t : ℝ≥0 ↦
          (porousSemigroup P t z.ofLp.re, porousSemigroup P t z.ofLp.im) := by
      funext t; apply WithLp.ofLp_injective 2; apply TauCeti.Complexification.ext
      · simp [complexEnergyProdEquiv_symm_re]
      · simp [complexEnergyProdEquiv_symm_im]
    have h0 : (complexEnergyProdEquiv P).symm
        (porousSemigroup P 0 z.ofLp.re, porousSemigroup P 0 z.ofLp.im) =
        ((porousSemigroup P 0).complexifyL2).restrictScalars ℝ z := by
      apply WithLp.ofLp_injective 2; apply TauCeti.Complexification.ext
      · simp [complexEnergyProdEquiv_symm_re]
      · simp [complexEnergyProdEquiv_symm_im]
    change Tendsto (fun t : ℝ≥0 ↦ ((porousSemigroup P t).complexifyL2).restrictScalars ℝ z)
      (𝓝 0) (𝓝 (((porousSemigroup P 0).complexifyL2).restrictScalars ℝ z))
    rw [← h0, heq]
    exact ht
  contracting t := by
    rw [ContinuousLinearMap.norm_restrictScalars, ContinuousLinearMap.norm_complexifyL2]
    exact (porousSemigroup P).contracting t

@[simp] theorem porousComplexSemigroup_apply (P : PorousCoefficients) (t : ℝ≥0)
    (z : ComplexEnergySpace P) :
    porousComplexSemigroup P t z = (porousSemigroup P t).complexifyL2 z := rfl

theorem isComplexLinear_porousComplexSemigroup (P : PorousCoefficients) :
    (porousComplexSemigroup P).toStronglyContinuousSemigroup.IsComplexLinear := by
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.isComplexLinear_iff]
  intro t c z
  rw [(porousComplexSemigroup P).toStronglyContinuousSemigroup_apply t,
    porousComplexSemigroup_apply, porousComplexSemigroup_apply]
  exact ((porousSemigroup P t).complexifyL2).map_smul c z

/-- Infinitesimal complex-linear generator `A_ℂ` of `porousComplexSemigroup P`. -/
@[expose] def porousComplexGenerator (P : PorousCoefficients) :
    ComplexEnergySpace P →ₗ.[ℂ] ComplexEnergySpace P :=
  (porousComplexSemigroup P).toStronglyContinuousSemigroup.complexGenerator
    (isComplexLinear_porousComplexSemigroup P)

private theorem isResolventAt_complexifyL2_one (P : PorousCoefficients) :
    LinearPMap.IsResolventAt (porousGenerator P).complexifyL2 (1 : ℂ)
      ((porousGenerator P).resolvent (1 : ℝ)).complexifyL2 := by
  have h1 := (isMDissipative_porousGenerator P).mem_resolventSet one_pos
  refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun x ↦ ?_⟩
  · rw [LinearPMap.mem_complexifyL2_domain]
    simp only [ContinuousLinearMap.ofLp_complexifyL2_apply,
      ContinuousLinearMap.complexify_apply_re, ContinuousLinearMap.complexify_apply_im]
    exact ⟨LinearPMap.resolvent_mem_domain h1 _, LinearPMap.resolvent_mem_domain h1 _⟩
  · apply WithLp.ofLp_injective 2; apply TauCeti.Complexification.ext
    · have hs := LinearPMap.smul_sub_apply_resolvent h1 y.ofLp.re
      simpa only [one_smul, WithLp.ofLp_sub, TauCeti.Complexification.sub_re,
        ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_re,
        LinearPMap.complexifyL2_apply_re] using hs
    · have hs := LinearPMap.smul_sub_apply_resolvent h1 y.ofLp.im
      simpa only [one_smul, WithLp.ofLp_sub, TauCeti.Complexification.sub_im,
        ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_im,
        LinearPMap.complexifyL2_apply_im] using hs
  · apply WithLp.ofLp_injective 2; apply TauCeti.Complexification.ext
    · have hs := LinearPMap.resolvent_smul_sub_apply h1
        ⟨x.1.ofLp.re, ((porousGenerator P).mem_complexifyL2_domain _ |>.1 x.2).1⟩
      simpa only [WithLp.ofLp_sub, TauCeti.Complexification.sub_re, one_smul,
        ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_re,
        LinearPMap.complexifyL2_apply_re] using hs
    · have hs := LinearPMap.resolvent_smul_sub_apply h1
        ⟨x.1.ofLp.im, ((porousGenerator P).mem_complexifyL2_domain _ |>.1 x.2).2⟩
      simpa only [WithLp.ofLp_sub, TauCeti.Complexification.sub_im, one_smul,
        ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_im,
        LinearPMap.complexifyL2_apply_im] using hs

private lemma linearPMap_congr_apply {𝕜 X : Type*} [CommRing 𝕜] [AddCommGroup X] [Module 𝕜 X]
    {A B : X →ₗ.[𝕜] X} (h : A = B) {x : X} (hxA : x ∈ A.domain) (hxB : x ∈ B.domain) :
    A ⟨x, hxA⟩ = B ⟨x, hxB⟩ := by
  subst h; rfl

private theorem complexEnergy_real_smul_re (P : PorousCoefficients) (r : ℝ)
    (w : ComplexEnergySpace P) : (r • w).ofLp.re = r • w.ofLp.re := by
  have h := congrArg (fun p : WithLp 2 (EnergySpace P × EnergySpace P) ↦ p.ofLp.1)
    ((WithLp.complexificationEquivProd (EnergySpace P)).map_smul r w)
  simpa only [WithLp.complexificationEquivProd_apply, WithLp.ofLp_toLp,
    WithLp.ofLp_smul, Prod.smul_fst] using h

private theorem complexEnergy_real_smul_im (P : PorousCoefficients) (r : ℝ)
    (w : ComplexEnergySpace P) : (r • w).ofLp.im = r • w.ofLp.im := by
  have h := congrArg (fun p : WithLp 2 (EnergySpace P × EnergySpace P) ↦ p.ofLp.2)
    ((WithLp.complexificationEquivProd (EnergySpace P)).map_smul r w)
  simpa only [WithLp.complexificationEquivProd_apply, WithLp.ofLp_toLp,
    WithLp.ofLp_smul, Prod.smul_snd] using h

private theorem porousComplexSemigroup_generator_eq (P : PorousCoefficients) :
    (porousComplexSemigroup P).toStronglyContinuousSemigroup.generator =
      ((porousGenerator P).complexifyL2).restrictScalars ℝ := by
  let S := (porousSemigroup P).toStronglyContinuousSemigroup
  let S_c := (porousComplexSemigroup P).toStronglyContinuousSemigroup
  let A_c := (porousGenerator P).complexifyL2
  have hS_gen : S.generator = porousGenerator P := porousSemigroup_generator P
  have hdom : ∀ x ∈ (A_c.restrictScalars ℝ).domain,
      x.ofLp.re ∈ S.domain ∧ x.ofLp.im ∈ S.domain := fun x hx ↦ by
    rw [LinearPMap.mem_restrictScalars_domain, LinearPMap.mem_complexifyL2_domain,
      ← hS_gen, S.generator_domain] at hx
    exact hx
  have hle : A_c.restrictScalars ℝ ≤ S_c.generator := by
    refine S_c.le_generator_of_forall_tendsto fun x ↦ ?_
    obtain ⟨hre, him⟩ := hdom x.1 x.2
    have htre := S.generator_tendsto ⟨x.1.ofLp.re, hre⟩
    have htim := S.generator_tendsto ⟨x.1.ofLp.im, him⟩
    have hprod := htre.prodMk_nhds htim
    have ht := ((complexEnergyProdEquiv P).symm.continuous.continuousAt.tendsto).comp hprod
    have heq : (fun t : ℝ ↦ (complexEnergyProdEquiv P).symm
        ((1 / t) • (S.realOperator t x.1.ofLp.re - x.1.ofLp.re),
         (1 / t) • (S.realOperator t x.1.ofLp.im - x.1.ofLp.im))) =
        fun t : ℝ ↦ (1 / t) • (S_c.realOperator t x.1 - x.1) := by
      funext t; apply WithLp.ofLp_injective 2; apply TauCeti.Complexification.ext
      · rw [complexEnergyProdEquiv_symm_re,
          TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def,
          TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]
        dsimp only [S_c, S]
        rw [(porousComplexSemigroup P).toStronglyContinuousSemigroup_apply,
          (porousSemigroup P).toStronglyContinuousSemigroup_apply, porousComplexSemigroup_apply,
          complexEnergy_real_smul_re, WithLp.ofLp_sub, TauCeti.Complexification.sub_re,
          ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_re]
      · rw [complexEnergyProdEquiv_symm_im,
          TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def,
          TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]
        dsimp only [S_c, S]
        rw [(porousComplexSemigroup P).toStronglyContinuousSemigroup_apply,
          (porousSemigroup P).toStronglyContinuousSemigroup_apply, porousComplexSemigroup_apply,
          complexEnergy_real_smul_im, WithLp.ofLp_sub, TauCeti.Complexification.sub_im,
          ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_im]
    have hlim : (complexEnergyProdEquiv P).symm
        (S.generator ⟨x.1.ofLp.re, by rw [S.generator_domain]; exact hre⟩,
         S.generator ⟨x.1.ofLp.im, by rw [S.generator_domain]; exact him⟩) =
        (A_c.restrictScalars ℝ) x := by
      apply WithLp.ofLp_injective 2; apply TauCeti.Complexification.ext
      · rw [complexEnergyProdEquiv_symm_re, LinearPMap.restrictScalars_apply]
        simp only [A_c, LinearPMap.complexifyL2_apply_re]
        exact linearPMap_congr_apply hS_gen _ _
      · rw [complexEnergyProdEquiv_symm_im, LinearPMap.restrictScalars_apply]
        simp only [A_c, LinearPMap.complexifyL2_apply_im]
        exact linearPMap_congr_apply hS_gen _ _
    simpa only [Function.comp_def, heq, hlim] using ht
  have h1_c : (1 : ℝ) ∈ (A_c.restrictScalars ℝ).resolventSet :=
    LinearPMap.mem_resolventSet_restrictScalars_iff.mpr
      (isResolventAt_complexifyL2_one P).mem_resolventSet
  have h1_s : (1 : ℝ) ∈ S_c.generator.resolventSet :=
    (TauCeti.Semigroups.ContractionSemigroup.isMDissipative_generator
      (porousComplexSemigroup P)).mem_resolventSet one_pos
  exact (LinearPMap.eq_of_le_of_mem_resolventSet hle h1_c h1_s).symm

/-- Identification `porousComplexGenerator P = (porousGenerator P).complexifyL2`. -/
@[simp] theorem porousComplexGenerator_eq (P : PorousCoefficients) :
    porousComplexGenerator P = (porousGenerator P).complexifyL2 :=
  TauCeti.Semigroups.StronglyContinuousSemigroup.complexGenerator_eq_of_generator_eq_restrictScalars
    (porousComplexSemigroup P).toStronglyContinuousSemigroup
    (isComplexLinear_porousComplexSemigroup P) (porousComplexSemigroup_generator_eq P)

theorem mem_porousComplexGenerator_domain_iff (P : PorousCoefficients) (Z : ComplexEnergySpace P) :
    Z ∈ (porousComplexGenerator P).domain ↔
      Z.ofLp.re ∈ porousGeneratorDomain P ∧ Z.ofLp.im ∈ porousGeneratorDomain P := by
  rw [porousComplexGenerator_eq, LinearPMap.mem_complexifyL2_domain, porousGenerator_domain]

@[simp] theorem porousComplexGenerator_apply_re (P : PorousCoefficients)
    (Z : (porousComplexGenerator P).domain) :
    (porousComplexGenerator P Z).ofLp.re =
      porousGenerator P ⟨Z.1.ofLp.re, ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).1⟩ := by
  have hmem : Z.1 ∈ (porousGenerator P).complexifyL2.domain := by
    rw [← porousComplexGenerator_eq]; exact Z.2
  rw [linearPMap_congr_apply (porousComplexGenerator_eq P) Z.2 hmem,
    LinearPMap.complexifyL2_apply_re]

@[simp] theorem porousComplexGenerator_apply_im (P : PorousCoefficients)
    (Z : (porousComplexGenerator P).domain) :
    (porousComplexGenerator P Z).ofLp.im =
      porousGenerator P ⟨Z.1.ofLp.im, ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).2⟩ := by
  have hmem : Z.1 ∈ (porousGenerator P).complexifyL2.domain := by
    rw [← porousComplexGenerator_eq]; exact Z.2
  rw [linearPMap_congr_apply (porousComplexGenerator_eq P) Z.2 hmem,
    LinearPMap.complexifyL2_apply_im]

/-- Exact real-part inner-product dissipation formula for `porousComplexGenerator P`. -/
theorem re_inner_porousComplexGenerator_eq (P : PorousCoefficients)
    (Z : (porousComplexGenerator P).domain) :
    (⟪porousComplexGenerator P Z, (Z : ComplexEnergySpace P)⟫_ℂ).re =
      -P.κ * (‖h20GradL P.l (domainTempH20 P ⟨Z.1.ofLp.re,
          ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).1⟩)‖ ^ 2 +
        ‖h20GradL P.l (domainTempH20 P ⟨Z.1.ofLp.im,
          ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).2⟩)‖ ^ 2) -
      P.k * (‖Z.1.ofLp.re.w‖ ^ 2 + ‖Z.1.ofLp.im.w‖ ^ 2) := by
  let Zre : (porousGenerator P).domain :=
    ⟨Z.1.ofLp.re, ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).1⟩
  let Zim : (porousGenerator P).domain :=
    ⟨Z.1.ofLp.im, ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).2⟩
  have hre := inner_porousGenerator_eq P Zre
  have him := inner_porousGenerator_eq P Zim
  have hre_coe : (Zre : EnergySpace P) = Z.1.ofLp.re := rfl
  have him_coe : (Zim : EnergySpace P) = Z.1.ofLp.im := rfl
  have hreT : domainTempH20 P Zre =
      domainTempH20 P ⟨Z.1.ofLp.re, ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).1⟩ := rfl
  have himT : domainTempH20 P Zim =
      domainTempH20 P ⟨Z.1.ofLp.im, ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).2⟩ := rfl
  rw [hre_coe, hreT] at hre
  rw [him_coe, himT] at him
  rw [WithLp.complexification_re_inner, porousComplexGenerator_apply_re,
    porousComplexGenerator_apply_im, hre, him]
  ring

theorem re_inner_porousComplexGenerator_le_zero (P : PorousCoefficients)
    (Z : (porousComplexGenerator P).domain) :
    (⟪porousComplexGenerator P Z, (Z : ComplexEnergySpace P)⟫_ℂ).re ≤ 0 := by
  rw [re_inner_porousComplexGenerator_eq]
  nlinarith [P.κ_pos, P.k_pos,
    sq_nonneg ‖h20GradL P.l (domainTempH20 P ⟨Z.1.ofLp.re,
      ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).1⟩)‖,
    sq_nonneg ‖h20GradL P.l (domainTempH20 P ⟨Z.1.ofLp.im,
      ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).2⟩)‖,
    sq_nonneg ‖Z.1.ofLp.re.w‖, sq_nonneg ‖Z.1.ofLp.im.w‖]

/-! ### Compact Sobolev embeddings and compact resolvent at `λ = 1` -/

private theorem isCompactOperator_h10ValL (l : ℝ) (hl : 0 < l) :
    IsCompactOperator (h10ValL l) := by
  have heq : (h10ValL l : BeamH10 l → BeamL2 l) =
      (TauCeti.W1p.valueL (mu := volume) (Omega := beamInterval l) (p := 2)).comp
        (TauCeti.w1p0Submodule volume (beamInterval l) 2).toSubmodule.subtypeL := by
    funext u
    rw [h10ValL_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      TauCeti.W1p.valueL_apply]
  rw [heq]
  exact (TauCeti.W1p.isCompactOperator_valueL_interval (a := 0) (b := l) (by simp) hl).comp_clm _

private theorem isCompactOperator_h20GradL (l : ℝ) (hl : 0 < l) :
    IsCompactOperator (h20GradL l) := by
  have heq : (h20GradL l : BeamH20 l → BeamL2 l) =
      (TauCeti.W1p.valueL (mu := volume) (Omega := beamInterval l) (p := 2)).comp
        (h20DerivH1L l) := by
    funext u; rw [ContinuousLinearMap.comp_apply, TauCeti.W1p.valueL_apply, value_h20DerivH1L]
  rw [heq]
  exact (TauCeti.W1p.isCompactOperator_valueL_interval (a := 0) (b := l) (by simp) hl).comp_clm _

private theorem isCompactOperator_h20ToH10L (l : ℝ) (hl : 0 < l) :
    IsCompactOperator (h20ToH10L l) := by
  let S₀ := TauCeti.w1p0Submodule volume (beamInterval l) 2
  let cast1 : TauCeti.Wkp volume (beamInterval l) 2 1 →L[ℝ] BeamH1 l :=
    ⟨{ toFun := fun w ↦ w, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl },
      continuous_id⟩
  let j : BeamH20 l →L[ℝ] BeamH1 l :=
    cast1.comp ((TauCeti.Wkp.lowerOrderL (mu := volume) (Omega := beamInterval l) (p := 2) 1).comp
      (beamH20Submodule l).subtypeL)
  have hj_comp : IsCompactOperator j :=
    ((TauCeti.Wkp.isCompactOperator_lowerOrderL_interval (a := 0) (b := l)
      (by simp) hl 1).comp_clm _).clm_comp cast1
  have hj_mem : ∀ u : BeamH20 l, j u ∈ S₀.toSubmodule := fun u ↦ by
    change TauCeti.Wkp.lowerOrderL 1 (u : BeamH2 l) ∈ S₀.toSubmodule
    rw [TauCeti.Wkp.lowerOrderL_apply]
    exact (mem_beamH20Submodule_iff (u : BeamH2 l)).mp u.2
  have hcod : IsCompactOperator (Set.codRestrict j S₀.toSubmodule hj_mem) :=
    hj_comp.codRestrict hj_mem S₀.isClosed
  have heq : (h20ToH10L l : BeamH20 l → BeamH10 l) = Set.codRestrict j S₀.toSubmodule hj_mem := by
    funext u; apply Subtype.ext
    rw [coe_h20ToH10L_apply]
    change _ = cast1 (TauCeti.Wkp.lowerOrderL 1 (u : BeamH2 l))
    rw [TauCeti.Wkp.lowerOrderL_apply]; rfl
  rwa [heq]

private lemma norm_domainTempH10_sq_le_complex (P : PorousCoefficients)
    (X : porousGeneratorDomain P) :
    min P.κ P.k * ‖h20ToH10L P.l (domainTempH20 P X)‖ ^ 2 ≤
      ‖porousGenerator P ⟨X.1, X.2⟩‖ * ‖(X : EnergySpace P)‖ := by
  have h1 := inner_porousGenerator_eq P ⟨X.1, X.2⟩
  have hval : ‖(X : EnergySpace P).w‖ =
      ‖h10ValL P.l (h20ToH10L P.l (domainTempH20 P X))‖ := by
    rw [← h20ValL_apply, h20ValL_domainTempH20]
  have hgrad : ‖h20GradL P.l (domainTempH20 P X)‖ =
      ‖h10GradL P.l (h20ToH10L P.l (domainTempH20 P X))‖ := congrArg norm (h20GradL_apply _)
  have hle : P.k * ‖(X : EnergySpace P).w‖ ^ 2 +
      P.κ * ‖h20GradL P.l (domainTempH20 P X)‖ ^ 2 ≤
      ‖porousGenerator P ⟨X.1, X.2⟩‖ * ‖(X : EnergySpace P)‖ := by
    have hneg : -⟪porousGenerator P ⟨X.1, X.2⟩, (X : EnergySpace P)⟫_ℝ ≤
        ‖porousGenerator P ⟨X.1, X.2⟩‖ * ‖(X : EnergySpace P)‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    change _ = -P.κ * ‖h20GradL P.l (domainTempH20 P X)‖ ^ 2 -
      P.k * ‖(X : EnergySpace P).w‖ ^ 2 at h1
    linarith
  calc min P.κ P.k * ‖h20ToH10L P.l (domainTempH20 P X)‖ ^ 2
      = min P.κ P.k * ‖h10ValL P.l (h20ToH10L P.l (domainTempH20 P X))‖ ^ 2 +
          min P.κ P.k * ‖h10GradL P.l (h20ToH10L P.l (domainTempH20 P X))‖ ^ 2 := by
        rw [norm_h10_sq_eq]; ring
    _ ≤ P.k * ‖(X : EnergySpace P).w‖ ^ 2 + P.κ * ‖h20GradL P.l (domainTempH20 P X)‖ ^ 2 := by
        rw [hval, hgrad]
        exact add_le_add (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
    _ ≤ _ := hle

private theorem isCompactOperator_of_antilipschitz_comp {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {T : E →L[ℝ] F} {ι : F →L[ℝ] G} {C : ℝ≥0}
    (hι : AntilipschitzWith C ι) (hcomp : IsCompactOperator (ι.comp T)) :
    IsCompactOperator T := by
  obtain ⟨K, hK_comp, hK_sub⟩ := hcomp.image_closedBall_subset_compact 1
  refine (isCompactOperator_iff_image_closedBall_subset_compact T.toLinearMap zero_lt_one).mpr
    ⟨ι ⁻¹' K, (hι.isClosedEmbedding ι.uniformContinuous).isCompact_preimage hK_comp, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hK_sub ⟨x, hx, rfl⟩

private def resolventOneDom (P : PorousCoefficients) (Y : EnergySpace P) :
    porousGeneratorDomain P :=
  ⟨(porousGenerator P).resolvent (1 : ℝ) Y,
    LinearPMap.resolvent_mem_domain ((isMDissipative_porousGenerator P).mem_resolventSet one_pos) Y⟩

private theorem porousGenerator_resolventOneDom (P : PorousCoefficients) (Y : EnergySpace P) :
    porousGenerator P ⟨(resolventOneDom P Y).1, (resolventOneDom P Y).2⟩ =
      (porousGenerator P).resolvent (1 : ℝ) Y - Y := by
  have h1 := (isMDissipative_porousGenerator P).mem_resolventSet one_pos
  dsimp only [resolventOneDom]
  simpa only [one_smul] using LinearPMap.apply_resolvent h1 Y

private def resolventOneTempH10L (P : PorousCoefficients) : EnergySpace P →L[ℝ] BeamH10 P.l :=
  let R₁ := (porousGenerator P).resolvent (1 : ℝ)
  let cW := Real.sqrt (((‖R₁‖ + 1) * ‖R₁‖) / min P.κ P.k)
  LinearMap.mkContinuous
    { toFun := fun Y ↦ h20ToH10L P.l (domainTempH20 P (resolventOneDom P Y))
      map_add' := fun Y₁ Y₂ ↦ by
        have hadd : resolventOneDom P (Y₁ + Y₂) = resolventOneDom P Y₁ + resolventOneDom P Y₂ :=
          Subtype.ext (R₁.map_add Y₁ Y₂)
        rw [hadd, map_add, map_add]
      map_smul' := fun c Y ↦ by
        have hsmul : resolventOneDom P (c • Y) = c • resolventOneDom P Y :=
          Subtype.ext (R₁.map_smul c Y)
        rw [hsmul, map_smul, map_smul]; rfl } cW fun Y ↦ by
    have hmin : 0 < min P.κ P.k := lt_min P.κ_pos P.k_pos
    have hsq := norm_domainTempH10_sq_le_complex P (resolventOneDom P Y)
    rw [porousGenerator_resolventOneDom P Y] at hsq
    have h1Y : ‖R₁ Y - Y‖ ≤ (‖R₁‖ + 1) * ‖Y‖ :=
      (norm_sub_le (R₁ Y) Y).trans
        (by linarith [R₁.le_opNorm Y])
    have hprod : ‖R₁ Y - Y‖ * ‖R₁ Y‖ ≤ ((‖R₁‖ + 1) * ‖R₁‖) * ‖Y‖ ^ 2 := by
      calc ‖R₁ Y - Y‖ * ‖R₁ Y‖ ≤ ((‖R₁‖ + 1) * ‖Y‖) * (‖R₁‖ * ‖Y‖) :=
            mul_le_mul h1Y (R₁.le_opNorm Y) (norm_nonneg _) (by positivity)
        _ = ((‖R₁‖ + 1) * ‖R₁‖) * ‖Y‖ ^ 2 := by ring
    have hdiv : ‖h20ToH10L P.l (domainTempH20 P (resolventOneDom P Y))‖ ^ 2 ≤
        (((‖R₁‖ + 1) * ‖R₁‖) / min P.κ P.k) * ‖Y‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hmin, mul_comm]; exact hsq.trans hprod
    have hrt := Real.sqrt_le_sqrt hdiv
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (norm_nonneg Y)] at hrt

private theorem isCompactOperator_resolventOne_W (P : PorousCoefficients) :
    IsCompactOperator ((energySpaceWL P).comp ((porousGenerator P).resolvent (1 : ℝ))) := by
  have heq : ((energySpaceWL P).comp ((porousGenerator P).resolvent (1 : ℝ)) :
        EnergySpace P → BeamL2 P.l) =
      (h10ValL P.l).comp (resolventOneTempH10L P) := by
    funext Y
    rw [ContinuousLinearMap.comp_apply, energySpaceWL_apply, ContinuousLinearMap.comp_apply]
    change ((resolventOneDom P Y).1).w = h10ValL P.l (h20ToH10L P.l (domainTempH20 P _))
    rw [← h20ValL_apply, h20ValL_domainTempH20]
  rw [heq]
  exact (isCompactOperator_h10ValL P.l P.l_pos).comp_clm (resolventOneTempH10L P)

private theorem isCompactOperator_resolventOne_V (P : PorousCoefficients) :
    IsCompactOperator ((energySpaceVL P).comp ((porousGenerator P).resolvent (1 : ℝ))) := by
  let R₁ := (porousGenerator P).resolvent (1 : ℝ)
  have heq : ((energySpaceVL P).comp R₁ : EnergySpace P → BeamH10 P.l) =
      (h20ToH10L P.l).comp ((energySpaceUL P).comp (R₁ - ContinuousLinearMap.id ℝ _)) := by
    funext Y
    have hu : domainVelH20 P (resolventOneDom P Y) = (R₁ Y - Y).u := by
      have h := congrArg EnergySpace.u (porousGenerator_resolventOneDom P Y)
      rwa [porousGenerator_apply] at h
    calc ((energySpaceVL P).comp R₁) Y = (R₁ Y).v := by
            rw [ContinuousLinearMap.comp_apply, energySpaceVL_apply]
      _ = h20ToH10L P.l (domainVelH20 P (resolventOneDom P Y)) :=
            (h20ToH10L_domainVelH20 P (resolventOneDom P Y)).symm
      _ = h20ToH10L P.l (R₁ Y - Y).u := by rw [hu]
      _ = ((h20ToH10L P.l).comp ((energySpaceUL P).comp (R₁ - ContinuousLinearMap.id ℝ _))) Y := by
            rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, energySpaceUL_apply]
            rfl
  rw [heq]
  exact (isCompactOperator_h20ToH10L P.l P.l_pos).comp_clm _

private def resolventOnePhiL (P : PorousCoefficients) : EnergySpace P →L[ℝ] BeamH10 P.l :=
  (daePhiL P).comp (((energySpaceUL P).prod (energySpaceWL P)).comp
    ((porousGenerator P).resolvent (1 : ℝ)))

private def resolventOneGPhiL (P : PorousCoefficients) : EnergySpace P →L[ℝ] BeamL2 P.l :=
  let R₁ := (porousGenerator P).resolvent (1 : ℝ)
  let Rsub := R₁ - ContinuousLinearMap.id ℝ _
  (1 / P.δ) •
    (-P.J • ((h10GradL P.l).comp ((energySpaceVL P).comp Rsub)) +
     P.b • ((h20GradL P.l).comp ((energySpaceUL P).comp R₁)) +
     P.ξ • ((h10ValL P.l).comp (resolventOnePhiL P)) +
     P.d • ((h10GradL P.l).comp (resolventOneTempH10L P)))

private lemma resolventOnePhi_weak (P : PorousCoefficients) (Y : EnergySpace P)
    (φ_bar : BeamH10 P.l) :
    ⟪h10GradL P.l (resolventOnePhiL P Y), h10GradL P.l φ_bar⟫_ℝ =
      -⟪resolventOneGPhiL P Y, h10ValL P.l φ_bar⟫_ℝ := by
  let R₁ := (porousGenerator P).resolvent (1 : ℝ)
  have hZ : domainAccelH10 P (resolventOneDom P Y) = (R₁ Y - Y).v := by
    have h := congrArg EnergySpace.v (porousGenerator_resolventOneDom P Y)
    rwa [porousGenerator_apply] at h
  have hΦ_eq : resolventOnePhiL P Y = daePhiL P ((R₁ Y).u, (R₁ Y).w) := by
    dsimp only [resolventOnePhiL]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, energySpaceUL_apply, energySpaceWL_apply]
  have hW_eq : resolventOneTempH10L P Y = h20ToH10L P.l (domainTempH20 P (resolventOneDom P Y)) :=
    rfl
  have h2 := weakEq2_of_domain P (resolventOneDom P Y) φ_bar
  have hdom1 : (resolventOneDom P Y).1 = R₁ Y := rfl
  change P.J * ⟪h10ValL P.l (domainAccelH10 P _), _⟫_ℝ + _ +
      P.b * ⟪h10GradL P.l (h20ToH10L P.l (resolventOneDom P Y).1.u), _⟫_ℝ + _ +
      P.d * ⟪h10GradL P.l (h20ToH10L P.l (domainTempH20 P _)), _⟫_ℝ = 0 at h2
  rw [hZ, hdom1, inner_h10Val_h10Grad_eq_neg P.l_pos, ← hΦ_eq, ← h20GradL_apply, ← hW_eq] at h2
  have hg_eq : resolventOneGPhiL P Y = (1 / P.δ) •
      (-P.J • h10GradL P.l (R₁ Y - Y).v + P.b • h20GradL P.l (R₁ Y).u +
       P.ξ • h10ValL P.l (resolventOnePhiL P Y) +
       P.d • h10GradL P.l (resolventOneTempH10L P Y)) := by
    dsimp only [resolventOneGPhiL]
    simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, energySpaceVL_apply]
    rw [energySpaceUL_apply]
    rfl
  rw [hg_eq]
  simp only [inner_smul_left, inner_add_left, RCLike.conj_to_real]
  have hinv : P.δ⁻¹ * (P.δ * ⟪h10GradL P.l (resolventOnePhiL P Y), h10GradL P.l φ_bar⟫_ℝ) =
      ⟪h10GradL P.l (resolventOnePhiL P Y), h10GradL P.l φ_bar⟫_ℝ := by field_simp [P.δ_pos.ne']
  rw [← hinv]; linear_combination P.δ⁻¹ * h2

private def resolventOnePhiH20L (P : PorousCoefficients) : EnergySpace P →L[ℝ] BeamH20 P.l :=
  let ΦL := resolventOnePhiL P
  let gΦL := resolventOneGPhiL P
  let Φfun : EnergySpace P → BeamH20 P.l := fun Y ↦
    (exists_h20_of_weakLaplacian (ΦL Y) (gΦL Y) (resolventOnePhi_weak P Y)).choose
  have hΦ_to (Y : EnergySpace P) : h20ToH10L P.l (Φfun Y) = ΦL Y :=
    (exists_h20_of_weakLaplacian (ΦL Y) (gΦL Y) (resolventOnePhi_weak P Y)).choose_spec.1.1
  have hΦ_lap (Y : EnergySpace P) : h20LaplacianL P.l (Φfun Y) = gΦL Y :=
    (exists_h20_of_weakLaplacian (ΦL Y) (gΦL Y) (resolventOnePhi_weak P Y)).choose_spec.1.2
  let CΦ := ‖(h10ValL P.l).comp ΦL‖ + ‖(h10GradL P.l).comp ΦL‖ + ‖gΦL‖
  LinearMap.mkContinuous
    { toFun := Φfun
      map_add' := fun Y₁ Y₂ ↦ h20ToH10L_injective P.l
        (by rw [map_add, hΦ_to, hΦ_to, hΦ_to, map_add])
      map_smul' := fun c Y ↦ h20ToH10L_injective P.l
        (by rw [RingHom.id_apply, map_smul, hΦ_to, hΦ_to, map_smul]) } CΦ fun Y ↦ by
    have hb := norm_beamH20_le (Φfun Y)
    rw [h20ValL_apply, h20GradL_apply, hΦ_to, hΦ_lap] at hb
    calc ‖Φfun Y‖
        ≤ ‖((h10ValL P.l).comp ΦL) Y‖ + ‖((h10GradL P.l).comp ΦL) Y‖ + ‖gΦL Y‖ := hb
      _ ≤ ‖(h10ValL P.l).comp ΦL‖ * ‖Y‖ + ‖(h10GradL P.l).comp ΦL‖ * ‖Y‖ + ‖gΦL‖ * ‖Y‖ :=
          add_le_add (add_le_add (((h10ValL P.l).comp ΦL).le_opNorm Y)
            (((h10GradL P.l).comp ΦL).le_opNorm Y)) (gΦL.le_opNorm Y)
      _ = CΦ * ‖Y‖ := by dsimp [CΦ]; ring

private theorem h20ToH10L_resolventOnePhiH20L (P : PorousCoefficients) (Y : EnergySpace P) :
    h20ToH10L P.l (resolventOnePhiH20L P Y) =
      daePhiL P (((porousGenerator P).resolvent (1 : ℝ) Y).u,
        ((porousGenerator P).resolvent (1 : ℝ) Y).w) := by
  have h1 : h20ToH10L P.l (resolventOnePhiH20L P Y) = resolventOnePhiL P Y := by
    dsimp only [resolventOnePhiH20L]
    rw [LinearMap.mkContinuous_apply]
    exact (exists_h20_of_weakLaplacian (resolventOnePhiL P Y) (resolventOneGPhiL P Y)
      (resolventOnePhi_weak P Y)).choose_spec.1.1
  rw [h1]; dsimp only [resolventOnePhiL]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, energySpaceUL_apply, energySpaceWL_apply]

private theorem isCompactOperator_resolventOne_U (P : PorousCoefficients) :
    IsCompactOperator ((energySpaceUL P).comp ((porousGenerator P).resolvent (1 : ℝ))) := by
  let R₁ := (porousGenerator P).resolvent (1 : ℝ)
  let Rsub := R₁ - ContinuousLinearMap.id ℝ _
  let ι₂₀ : BeamH20 P.l →L[ℝ] BeamL2 P.l × BeamL2 P.l × BeamL2 P.l :=
    (h20ValL P.l).prod ((h20GradL P.l).prod (h20LaplacianL P.l))
  have hι₂₀ : AntilipschitzWith 3 ι₂₀ := by
    refine AntilipschitzWith.of_le_mul_dist fun u v ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    have hb := norm_beamH20_le (u - v)
    have h1 : ‖h20ValL P.l (u - v)‖ ≤ ‖ι₂₀ (u - v)‖ := le_max_left _ _
    have h2 : ‖h20GradL P.l (u - v)‖ ≤ ‖ι₂₀ (u - v)‖ := (le_max_left _ _).trans (le_max_right _ _)
    have h3 : ‖h20LaplacianL P.l (u - v)‖ ≤ ‖ι₂₀ (u - v)‖ :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hlin : ‖u - v‖ ≤ 3 * ‖ι₂₀ (u - v)‖ := by linarith
    simpa only [NNReal.coe_ofNat] using hlin
  have hcomp_val : IsCompactOperator ((h20ValL P.l).comp ((energySpaceUL P).comp R₁)) := by
    have heq : ((h20ValL P.l).comp ((energySpaceUL P).comp R₁) : EnergySpace P → BeamL2 P.l) =
        (h10ValL P.l).comp ((h20ToH10L P.l).comp ((energySpaceUL P).comp R₁)) := by
      funext Y
      simp only [ContinuousLinearMap.comp_apply]
      rw [h20ValL_apply]
    rw [heq]; exact (isCompactOperator_h10ValL P.l P.l_pos).comp_clm _
  have hcomp_grad : IsCompactOperator ((h20GradL P.l).comp ((energySpaceUL P).comp R₁)) :=
    (isCompactOperator_h20GradL P.l P.l_pos).comp_clm _
  have hcomp_lap : IsCompactOperator ((h20LaplacianL P.l).comp ((energySpaceUL P).comp R₁)) := by
    have heq : ((h20LaplacianL P.l).comp ((energySpaceUL P).comp R₁) :
          EnergySpace P → BeamL2 P.l) =
        (P.ρ / P.μ) • ((h10ValL P.l).comp ((energySpaceVL P).comp Rsub)) -
        (P.b / P.μ) • ((h20GradL P.l).comp (resolventOnePhiH20L P)) := by
      funext Y
      have hZ : domainAccelH10 P (resolventOneDom P Y) = (R₁ Y - Y).v := by
        have h := congrArg EnergySpace.v (porousGenerator_resolventOneDom P Y)
        rwa [porousGenerator_apply] at h
      have h1 := (weakEq1_h20_iff P (R₁ Y).u (h10ValL P.l (domainAccelH10 P (resolventOneDom P Y)))
        (daePhiL P ((R₁ Y).u, (R₁ Y).w))).mp (weakEq1_of_domain P (resolventOneDom P Y))
      have hlap := congrArg (fun f : BeamL2 P.l ↦ (P.ρ / P.μ) • f -
        (P.b / P.μ) • h10GradL P.l (daePhiL P ((R₁ Y).u, (R₁ Y).w))) h1
      have hμ : P.μ ≠ 0 := P.μ_pos.ne'; have hρ : P.ρ ≠ 0 := P.ρ_pos.ne'
      have hm1 : (P.ρ / P.μ) * (P.μ / P.ρ) = 1 := by field_simp [hμ, hρ]
      have hm2 : (P.ρ / P.μ) * (P.b / P.ρ) = P.b / P.μ := by field_simp [hμ, hρ]
      simp only [smul_add, smul_smul, hm1, hm2, one_smul, add_sub_cancel_right] at hlap
      rw [hZ] at hlap
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, energySpaceUL_apply,
        Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, energySpaceVL_apply,
        h20GradL_apply, h20ToH10L_resolventOnePhiH20L]
      exact hlap.symm
    rw [heq]
    exact (((isCompactOperator_h10ValL P.l P.l_pos).comp_clm _).smul (P.ρ / P.μ)).sub
      (((isCompactOperator_h20GradL P.l P.l_pos).comp_clm _).smul (P.b / P.μ))
  let j₁ := ContinuousLinearMap.inl ℝ (BeamL2 P.l) (BeamL2 P.l × BeamL2 P.l)
  let j₂ := (ContinuousLinearMap.inr ℝ (BeamL2 P.l) (BeamL2 P.l × BeamL2 P.l)).comp
    (ContinuousLinearMap.inl ℝ (BeamL2 P.l) (BeamL2 P.l))
  let j₃ := (ContinuousLinearMap.inr ℝ (BeamL2 P.l) (BeamL2 P.l × BeamL2 P.l)).comp
    (ContinuousLinearMap.inr ℝ (BeamL2 P.l) (BeamL2 P.l))
  have hcomp_ι : IsCompactOperator (ι₂₀.comp ((energySpaceUL P).comp R₁)) := by
    have heq : (ι₂₀.comp ((energySpaceUL P).comp R₁) :
          EnergySpace P → BeamL2 P.l × BeamL2 P.l × BeamL2 P.l) =
        j₁.comp ((h20ValL P.l).comp ((energySpaceUL P).comp R₁)) +
        j₂.comp ((h20GradL P.l).comp ((energySpaceUL P).comp R₁)) +
        j₃.comp ((h20LaplacianL P.l).comp ((energySpaceUL P).comp R₁)) := by
      funext Y; apply Prod.ext
      · change h20ValL P.l _ = h20ValL P.l _ + 0 + 0; rw [add_zero, add_zero]
      apply Prod.ext
      · change h20GradL P.l _ = 0 + h20GradL P.l _ + 0; rw [zero_add, add_zero]
      · change h20LaplacianL P.l _ = 0 + 0 + h20LaplacianL P.l _; rw [zero_add, zero_add]
    rw [heq]
    exact ((hcomp_val.clm_comp j₁).add (hcomp_grad.clm_comp j₂)).add (hcomp_lap.clm_comp j₃)
  exact isCompactOperator_of_antilipschitz_comp hι₂₀ hcomp_ι

/-- Compactness of the real resolvent `(porousGenerator P).resolvent 1` on `EnergySpace P`. -/
theorem isCompactOperator_porousGenerator_resolvent_one (P : PorousCoefficients) :
    IsCompactOperator ((porousGenerator P).resolvent (1 : ℝ)) := by
  let R₁ := (porousGenerator P).resolvent (1 : ℝ)
  let e := energySpaceProductEquiv P
  let iU := ContinuousLinearMap.inl ℝ (BeamH20 P.l) (BeamH10 P.l × BeamL2 P.l)
  let iV := (ContinuousLinearMap.inr ℝ (BeamH20 P.l) (BeamH10 P.l × BeamL2 P.l)).comp
    (ContinuousLinearMap.inl ℝ (BeamH10 P.l) (BeamL2 P.l))
  let iW := (ContinuousLinearMap.inr ℝ (BeamH20 P.l) (BeamH10 P.l × BeamL2 P.l)).comp
    (ContinuousLinearMap.inr ℝ (BeamH10 P.l) (BeamL2 P.l))
  have hR₁_eq : (R₁ : EnergySpace P → EnergySpace P) =
      e.symm.toContinuousLinearMap.comp
        (iU.comp ((energySpaceUL P).comp R₁) + iV.comp ((energySpaceVL P).comp R₁) +
          iW.comp ((energySpaceWL P).comp R₁)) := by
    funext Y
    have hprod : (iU.comp ((energySpaceUL P).comp R₁) + iV.comp ((energySpaceVL P).comp R₁) +
        iW.comp ((energySpaceWL P).comp R₁)) Y = e (R₁ Y) := by
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, iU, iV, iW, e]
      rw [energySpaceUL_apply, energySpaceVL_apply, energySpaceWL_apply,
        energySpaceProductEquiv_apply]
      refine Prod.ext (by simp) (Prod.ext (by simp) (by simp))
    change R₁ Y = e.symm ((iU.comp ((energySpaceUL P).comp R₁) +
      iV.comp ((energySpaceVL P).comp R₁) + iW.comp ((energySpaceWL P).comp R₁)) Y)
    rw [hprod, e.symm_apply_apply]
  rw [hR₁_eq]
  exact (((isCompactOperator_resolventOne_U P).clm_comp iU).add
    ((isCompactOperator_resolventOne_V P).clm_comp iV)).add
      ((isCompactOperator_resolventOne_W P).clm_comp iW) |>.clm_comp e.symm.toContinuousLinearMap

/-- `(1 : ℂ)` lies in the complex resolvent set of `porousComplexGenerator P` and its resolvent
is the complexification of `(porousGenerator P).resolvent 1`. -/
theorem one_mem_resolventSet_porousComplexGenerator (P : PorousCoefficients) :
    (1 : ℂ) ∈ (porousComplexGenerator P).resolventSet := by
  rw [porousComplexGenerator_eq]
  exact (isResolventAt_complexifyL2_one P).mem_resolventSet

/-- Compactness of the complex resolvent `(porousComplexGenerator P).resolvent (1 : ℂ)`. -/
theorem isCompactOperator_porousComplexGenerator_resolvent_one (P : PorousCoefficients) :
    IsCompactOperator ((porousComplexGenerator P).resolvent (1 : ℂ)) := by
  have hres : (porousComplexGenerator P).resolvent (1 : ℂ) =
      ((porousGenerator P).resolvent (1 : ℝ)).complexifyL2 := by
    rw [porousComplexGenerator_eq]
    exact LinearPMap.resolvent_eq_of_isResolventAt (isResolventAt_complexifyL2_one P)
  rw [hres]
  exact LinearPMap.isCompactOperator_complexifyL2
    (isCompactOperator_porousGenerator_resolvent_one P)

/-- `porousComplexGenerator P` has compact resolvent on `ComplexEnergySpace P`. -/
theorem hasCompactResolvent_porousComplexGenerator (P : PorousCoefficients) :
    (porousComplexGenerator P).HasCompactResolvent :=
  LinearPMap.HasCompactResolvent.of_isCompactOperator_resolvent
    (one_mem_resolventSet_porousComplexGenerator P)
    (isCompactOperator_porousComplexGenerator_resolvent_one P)

end Papers.arxiv_2205_04337
