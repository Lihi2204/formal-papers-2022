module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Urs Frauenfelder, "V-shaped action
   functional with delay", arXiv:2206.06735v1, https://arxiv.org/abs/2206.06735, DOI:
   https://doi.org/10.1134/s1560354723510020. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.CausalConvolutionLp
public import Papers.arxiv_2206_06735.TranslationCovariance

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Moduli Space Bijection (Theorem 3)

Section 1 (lines 204–206) and Section 4 (lines 453–546) of Urs Frauenfelder's *V-shaped action
functional with delay* (`arXiv:2206.06735v1`), proved under standard Lean axioms:

1. **Projection $\Pi_* : \mathcal{M}_1^{\mathrm{bdd}} \to \mathcal{M}_3$, causal lift
   $\mathcal{R} : \mathcal{M}_3 \to \mathcal{M}_1^{\mathrm{bdd}}$, and $W^{1, 2}(\mathbb{R})$
   Sobolev bridge**:
   `cylProj_mem_moduliSpaceThree_of_mem_moduliSpaceOneBounded`,
   `rabinowitzToDelayShift` ($\rho_v = -\mathcal{A}_3(v) - K(g_J(\partial_s v, \partial_s v))$),
   `hasDerivAt_rabinowitzToDelayShift` ($\partial_s \rho_v = -\rho_v - \mathcal{A}_3(v)$),
   `bdd_rabinowitzToDelayShift`, `memLp_sliceEnergy_of_bddAbove`,
   `h1ValueL_realLineAddDerivEquiv_symm_neg_sliceEnergy_ae`,
   `rabinowitzToDelayShift_sobolev_bridge_ae`,
   `rabinowitzToDelayLift`, and `rabinowitzToDelayLift_mem_moduliSpaceOneBounded`.
2. **Theorem 3 (`\label{l3}`, Steps 1–2)**:
   `cylProj_rabinowitzToDelayLift` ($\Pi_* \circ \mathcal{R} = \mathrm{id}$),
   `rabinowitzToDelayLift_cylProj` ($\mathcal{R} \circ \Pi_* = \mathrm{id}$ on
   `ModuliSpaceOneBounded`), `moduliSpaceOneBoundedEquivModuliSpaceThree`
   ($\mathcal{M}_1^{\mathrm{bdd}} \simeq \mathcal{M}_3$), and
   `surjective_cylProj_moduliSpaceOne`.

## Main declarations

- `Papers.arxiv_2206_06735.cylProj_mem_moduliSpaceThree_of_mem_moduliSpaceOneBounded`,
  `Papers.arxiv_2206_06735.rabinowitzToDelayShift`,
  `Papers.arxiv_2206_06735.hasDerivAt_rabinowitzToDelayShift`,
  `Papers.arxiv_2206_06735.bdd_rabinowitzToDelayShift`,
  `Papers.arxiv_2206_06735.memLp_sliceEnergy_of_bddAbove`,
  `Papers.arxiv_2206_06735.h1ValueL_realLineAddDerivEquiv_symm_neg_sliceEnergy_ae`,
  `Papers.arxiv_2206_06735.rabinowitzToDelayShift_sobolev_bridge_ae`,
  `Papers.arxiv_2206_06735.rabinowitzToDelayLift`,
  `Papers.arxiv_2206_06735.rabinowitzToDelayLift_mem_moduliSpaceOneBounded`.
- `Papers.arxiv_2206_06735.cylProj_rabinowitzToDelayLift`,
  `Papers.arxiv_2206_06735.rabinowitzToDelayLift_cylProj`,
  `Papers.arxiv_2206_06735.moduliSpaceOneBoundedEquivModuliSpaceThree`,
  `Papers.arxiv_2206_06735.surjective_cylProj_moduliSpaceOne`.

## Source correspondence

- `main.tex` (`arXiv:2206.06735v1`, Sections 1 & 4):
  - Lines 455–503 (`\eqref{req}`, `\eqref{seq}`): `rabinowitzToDelayShift`,
    `hasDerivAt_rabinowitzToDelayShift`, `bdd_rabinowitzToDelayShift`,
    `memLp_sliceEnergy_of_bddAbove`,
    `h1ValueL_realLineAddDerivEquiv_symm_neg_sliceEnergy_ae`,
    `rabinowitzToDelayShift_sobolev_bridge_ae`,
    `rabinowitzToDelayLift`, `rabinowitzToDelayLift_mem_moduliSpaceOneBounded`.
  - Lines 204–206, 506–546 (Theorem 3 `\label{l3}`, Steps 1–2):
    `cylProj_rabinowitzToDelayLift`, `rabinowitzToDelayLift_cylProj`,
    `moduliSpaceOneBoundedEquivModuliSpaceThree`, `surjective_cylProj_moduliSpaceOne`.

## Formalization Notes

Two refinements in Section 4 (`main.tex`, lines 204–206 and 462–500) are formalized explicitly:
1. On the unrestricted moduli space $\mathcal{M}_1$, $\Pi_*$ is surjective
   (`surjective_cylProj_moduliSpaceOne`) but not injective without bounding the delay factor
   $\tau(s)$ from below (`ModuliSpaceOneBounded`), because stationary solutions $(r_0, x_0)$
   and shifted copies $(r_0 + \ln(1 + c e^{-s}), x_0)$ share the same normalized projection.
2. In lines 462–500, matching $+\big(\mathcal{A}_3(v_s) + \partial_s \rho(s)\big) R(w)$ against
   the delay equation `\eqref{gradvd}` term $-\ln\!\left(\int_0^1 e^{r + \rho}\,dt\right) R(w)
   = -\rho(s) R(w)$ yields the damped ODE $\partial_s \rho(s) = -\rho(s) - \mathcal{A}_3(v_s)$
   and $(\partial_s + 1)\sigma_v = \partial_s \mathcal{A}_3(v_s)$ for
   $\sigma_v = \rho_v + \mathcal{A}_3(v)$, solved by the causal exponential convolution
   $\rho_v = -\mathcal{A}_3(v) - K(g_J(\partial_s v, \partial_s v))$.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace Papers.arxiv_2206_06735

section ModuliBijection

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

private lemma abs_le_of_hasDerivAt_integrable {g g' : ℝ → ℝ} (hg'cont : Continuous g')
    (hg'int : Integrable g' volume) (hd : ∀ s, HasDerivAt g (g' s) s) (s : ℝ) :
    |g s| ≤ |g 0| + ∫ u, |g' u| := by
  rcases le_total 0 s with hs | hs
  · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hd x) (hg'cont.intervalIntegrable 0 s)
    rw [intervalIntegral.integral_of_le hs] at hftc
    have hnorm : |g s - g 0| ≤ ∫ u, |g' u| := by
      rw [← hftc, ← Real.norm_eq_abs]
      exact (MeasureTheory.norm_integral_le_integral_norm _).trans
        (setIntegral_le_integral hg'int.abs (Eventually.of_forall fun _ ↦ abs_nonneg _))
    linarith [abs_sub_abs_le_abs_sub (g s) (g 0)]
  · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hd x) (hg'cont.intervalIntegrable s 0)
    rw [intervalIntegral.integral_of_le hs] at hftc
    have hnorm : |g 0 - g s| ≤ ∫ u, |g' u| := by
      rw [← hftc, ← Real.norm_eq_abs]
      exact (MeasureTheory.norm_integral_le_integral_norm _).trans
        (setIntegral_le_integral hg'int.abs (Eventually.of_forall fun _ ↦ abs_nonneg _))
    rw [abs_sub_comm] at hnorm
    linarith [abs_sub_abs_le_abs_sub (g s) (g 0)]

/-- The causal vertical shift
$\rho_v(s) = -\mathcal{A}_3(v_s) - \int_{-\infty}^s e^{u - s}
g_J(\partial_u v_u, \partial_u v_u)\,du$
used to construct the inverse map $\mathcal{R} : \mathcal{M}_3 \to \mathcal{M}_1^{\mathrm{bdd}}$. -/
def rabinowitzToDelayShift (α : SmoothForm I M ℝ 1)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤)
    (v : SymplectizationCylinder I M) (s : ℝ) : ℝ :=
  -actionThree α (cylSlice v s) - realLineDampedIntegral (sliceEnergy α J v) s

theorem rabinowitzToDelayShift_def (α : SmoothForm I M ℝ 1)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤)
    (v : SymplectizationCylinder I M) (s : ℝ) :
    rabinowitzToDelayShift α J v s =
      -actionThree α (cylSlice v s) - realLineDampedIntegral (sliceEnergy α J v) s := (rfl)

/-- Smoothness of `rabinowitzToDelayShift α J v` for any finite-energy cylinder `v`. -/
theorem contDiff_rabinowitzToDelayShift (α : SmoothForm I M ℝ 1)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤)
    {v : SymplectizationCylinder I M} (hfin : HasFiniteEnergy α J v) :
    ContDiff ℝ ∞ (rabinowitzToDelayShift α J v) :=
  (contDiff_actionThree_cylSlice α v).neg.sub
    (contDiff_realLineDampedIntegral_of_integrable (contDiff_sliceEnergy α J v)
      ((hasFiniteEnergy_iff α J v).mp hfin))

/-- The causal lift $\mathcal{R}(v) = (\rho_v)_* v$ from $\mathcal{M}_3$ to
$\mathcal{M}_1^{\mathrm{bdd}}$. -/
def rabinowitzToDelayLift {α : SmoothForm I M ℝ 1}
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    {v : SymplectizationCylinder I M} (hv : v ∈ ModuliSpaceThree α J) :
    SymplectizationCylinder I M :=
  translateCylinder v (rabinowitzToDelayShift α J v)
    (contDiff_rabinowitzToDelayShift α J ((mem_moduliSpaceThree_iff α J v).mp hv).1)

theorem rabinowitzToDelayLift_def {α : SmoothForm I M ℝ 1}
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    {v : SymplectizationCylinder I M} (hv : v ∈ ModuliSpaceThree α J) :
    rabinowitzToDelayLift hv =
      translateCylinder v (rabinowitzToDelayShift α J v)
        (contDiff_rabinowitzToDelayShift α J ((mem_moduliSpaceThree_iff α J v).mp hv).1) := (rfl)

@[simp, grind =]
theorem rabinowitzToDelayLift_apply {α : SmoothForm I M ℝ 1}
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    {v : SymplectizationCylinder I M} (hv : v ∈ ModuliSpaceThree α J)
    (p : ℝ × AddCircle (1 : ℝ)) :
    rabinowitzToDelayLift hv p =
      ((v p).1 + rabinowitzToDelayShift α J v p.1, (v p).2) := by
  rw [rabinowitzToDelayLift_def, translateCylinder_apply]

/-- Right inverse identity $\Pi_* \circ \mathcal{R} = \mathrm{id}$ on $\mathcal{M}_3$. -/
theorem cylProj_rabinowitzToDelayLift {α : SmoothForm I M ℝ 1}
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    {v : SymplectizationCylinder I M} (hv : v ∈ ModuliSpaceThree α J) :
    cylProj (rabinowitzToDelayLift hv) = v := by
  have hv_norm : ∀ s, IsNormalizedLoop (cylSlice v s) :=
    ((isRabinowitzTwoGradientFlow_def α J v).mp ((mem_moduliSpaceThree_iff α J v).mp hv).2).2
  rw [rabinowitzToDelayLift_def, cylProj_translateCylinder]
  exact cylProj_eq_self_of_forall_isNormalizedLoop hv_norm

/-- $W^{1, 2}(\mathbb{R})$ operator formula for the auxiliary shift
$\sigma_v(s) = \rho_v(s) + \mathcal{A}_3(v_s) = -K(\text{sliceEnergy}(v))(s)$ via the Hilbert-space
isomorphism `RealLineSobolev.realLineAddDerivEquiv` ($\partial_s + 1 : W^{1, 2}(\mathbb{R})
\simeq L^2(\mathbb{R})$). -/
theorem h1ValueL_realLineAddDerivEquiv_symm_neg_sliceEnergy_ae
    {α : SmoothForm I M ℝ 1}
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    {v : SymplectizationCylinder I M}
    (hL2 : MemLp (sliceEnergy α J v) 2 (volume : Measure ℝ)) :
    (h1ValueL
      (RealLineSobolev.realLineAddDerivEquiv.symm
        (MemLp.toLp (-sliceEnergy α J v) hL2.neg)) : ℝ → ℝ) =ᵐ[volume]
      fun s ↦ rabinowitzToDelayShift α J v s + actionThree α (cylSlice v s) := by
  filter_upwards [RealLineSobolev.h1ValueL_realLineAddDerivEquiv_symm_ae hL2.neg] with s hs
  rw [hs]
  have hneg : (-sliceEnergy α J v) = fun u ↦ (-1 : ℝ) * sliceEnergy α J v u :=
    funext fun u ↦ by simp
  rw [hneg, realLineDampedIntegral_const_mul, rabinowitzToDelayShift_def]
  ring

variable [FiniteDimensional ℝ E]

/-- Well-definedness of $\Pi_* : \mathcal{M}_1^{\mathrm{bdd}} \to \mathcal{M}_3$: if $v \in
\mathcal{M}_1$ has `cylTau v` bounded below on $\mathbb{R}$, then $\Pi_* v \in \mathcal{M}_3$. -/
theorem cylProj_mem_moduliSpaceThree_of_mem_moduliSpaceOneBounded {α : SmoothForm I M ℝ 1}
    (hα : α.IsContactForm)
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    (hJ : α.IsSFTLikeAlmostComplexFamily J) {v : SymplectizationCylinder I M}
    (hv : v ∈ ModuliSpaceOneBounded α J) :
    cylProj v ∈ ModuliSpaceThree α J := by
  obtain ⟨hfin_v, hflow, m, hm⟩ := (mem_moduliSpaceOneBounded_iff α J v).mp hv
  have hfin : Integrable (sliceEnergy α J v) volume := (hasFiniteEnergy_iff α J v).mp hfin_v
  refine (mem_moduliSpaceThree_iff α J (cylProj v)).mpr
    ⟨(hasFiniteEnergy_iff α J (cylProj v)).mpr ?_,
      isRabinowitzTwoGradientFlow_cylProj_of_isVShapedDelayGradientFlow hα hJ hflow⟩
  have hmeas : AEStronglyMeasurable (sliceEnergy α J (cylProj v)) volume :=
    (continuous_sliceEnergy α J (cylProj v)).stronglyMeasurable.aestronglyMeasurable
  refine (hfin.const_mul (Real.exp (-m))).mono' hmeas (Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sliceEnergy_nonneg hα hJ (cylProj v) s)]
  have hsq := sliceEnergy_cylProj_add_deriv_cylTau_sq hα hJ v s
  have hle : sliceEnergy α J (cylProj v) s ≤ Real.exp (-cylTau v s) * sliceEnergy α J v s := by
    linarith [sq_nonneg (deriv (cylTau v) s)]
  have hexp : Real.exp (-cylTau v s) ≤ Real.exp (-m) :=
    Real.exp_le_exp.mpr (neg_le_neg (hm ⟨s, rfl⟩))
  exact hle.trans (mul_le_mul_of_nonneg_right hexp (sliceEnergy_nonneg hα hJ v s))

/-- Linear damped differential equation satisfied by `rabinowitzToDelayShift`:
$\partial_s \rho_v(s) = -\rho_v(s) - \mathcal{A}_3(v_s)$. -/
theorem hasDerivAt_rabinowitzToDelayShift {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    {v : SymplectizationCylinder I M} (hv : v ∈ ModuliSpaceThree α J) (s : ℝ) :
    HasDerivAt (rabinowitzToDelayShift α J v)
      (-rabinowitzToDelayShift α J v s - actionThree α (cylSlice v s)) s := by
  obtain ⟨hfin_v, hflow⟩ := (mem_moduliSpaceThree_iff α J v).mp hv
  have hd1 := (hasDerivAt_actionThree_cylSlice_of_isRabinowitzTwoGradientFlow hα hflow s).neg
  have hd2 := hasDerivAt_realLineDampedIntegral_of_integrable
    (continuous_sliceEnergy α J v) ((hasFiniteEnergy_iff α J v).mp hfin_v) s
  refine (hd1.sub hd2).congr_deriv ?_
  rw [rabinowitzToDelayShift_def]
  ring

/-- Uniform boundedness of `rabinowitzToDelayShift α J v` on $\mathbb{R}$ for $v \in
\mathcal{M}_3$. -/
theorem bdd_rabinowitzToDelayShift {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    {v : SymplectizationCylinder I M} (hv : v ∈ ModuliSpaceThree α J) :
    ∃ C : ℝ, ∀ s : ℝ, |rabinowitzToDelayShift α J v s| ≤ C := by
  obtain ⟨hfin_v, hflow⟩ := (mem_moduliSpaceThree_iff α J v).mp hv
  have hfin : Integrable (sliceEnergy α J v) volume := (hasFiniteEnergy_iff α J v).mp hfin_v
  let C₁ := |actionThree α (cylSlice v 0)| + ∫ u, |-sliceEnergy α J v u|
  let C₂ := ∫ u, |sliceEnergy α J v u|
  refine ⟨C₁ + C₂, fun s ↦ ?_⟩
  have h1 : |actionThree α (cylSlice v s)| ≤ C₁ :=
    abs_le_of_hasDerivAt_integrable (continuous_sliceEnergy α J v).neg hfin.neg
      (hasDerivAt_actionThree_cylSlice_of_isRabinowitzTwoGradientFlow hα hflow) s
  have h2 : |realLineDampedIntegral (sliceEnergy α J v) s| ≤ C₂ :=
    abs_realLineDampedIntegral_le_integral_abs hfin s
  rw [rabinowitzToDelayShift_def]
  calc |-actionThree α (cylSlice v s) - realLineDampedIntegral (sliceEnergy α J v) s|
      ≤ |-actionThree α (cylSlice v s)| + |realLineDampedIntegral (sliceEnergy α J v) s| :=
        abs_sub _ _
    _ = |actionThree α (cylSlice v s)| + |realLineDampedIntegral (sliceEnergy α J v) s| := by
        rw [abs_neg]
    _ ≤ C₁ + C₂ := add_le_add h1 h2

/-- Any $v \in \mathcal{M}_3$ whose slice energy is bounded above on $\mathbb{R}$ satisfies
$\text{sliceEnergy}(v) \in L^2(\mathbb{R})$. -/
theorem memLp_sliceEnergy_of_bddAbove {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    (hJ : α.IsSFTLikeAlmostComplexFamily J) {v : SymplectizationCylinder I M}
    (hv : v ∈ ModuliSpaceThree α J) (hbdd : BddAbove (Set.range (sliceEnergy α J v))) :
    MemLp (sliceEnergy α J v) 2 (volume : Measure ℝ) := by
  have hfin : Integrable (sliceEnergy α J v) volume :=
    (hasFiniteEnergy_iff α J v).mp ((mem_moduliSpaceThree_iff α J v).mp hv).1
  obtain ⟨M, hM⟩ := hbdd
  let M' := max M 0
  rw [memLp_two_iff_integrable_sq
    (continuous_sliceEnergy α J v).stronglyMeasurable.aestronglyMeasurable]
  refine (hfin.const_mul M').mono'
    ((continuous_sliceEnergy α J v).pow 2).stronglyMeasurable.aestronglyMeasurable
    (Eventually.of_forall fun s ↦ ?_)
  have hnn : 0 ≤ sliceEnergy α J v s := sliceEnergy_nonneg hα hJ v s
  have hle : sliceEnergy α J v s ≤ M' := (hM ⟨s, rfl⟩).trans (le_max_left M 0)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right hle hnn

/-- Complete $W^{1, 2}(\mathbb{R})$ Sobolev bridge: for $v \in \mathcal{M}_3$ with
$\text{sliceEnergy}(v) \in L^2(\mathbb{R})$, both the value and weak derivative of
$(\partial_s + 1)^{-1}(\partial_s \mathcal{A}_3(v)) \in W^{1, 2}(\mathbb{R})$ agree almost
everywhere with $\sigma_v = \rho_v + \mathcal{A}_3(v)$ and $\partial_s \sigma_v$. -/
theorem rabinowitzToDelayShift_sobolev_bridge_ae {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    {v : SymplectizationCylinder I M} (hv : v ∈ ModuliSpaceThree α J)
    (hL2 : MemLp (sliceEnergy α J v) 2 (volume : Measure ℝ)) :
    let σ : W1p (volume : Measure ℝ) ⊤ 2 :=
      RealLineSobolev.realLineAddDerivEquiv.symm (MemLp.toLp (-sliceEnergy α J v) hL2.neg)
    ((h1ValueL σ : ℝ → ℝ) =ᵐ[volume]
        fun s ↦ rabinowitzToDelayShift α J v s + actionThree α (cylSlice v s)) ∧
      ((h1DerivL σ : ℝ → ℝ) =ᵐ[volume]
        deriv (fun s ↦ rabinowitzToDelayShift α J v s + actionThree α (cylSlice v s))) := by
  intro σ
  refine ⟨h1ValueL_realLineAddDerivEquiv_symm_neg_sliceEnergy_ae hL2, ?_⟩
  have hflow := ((mem_moduliSpaceThree_iff α J v).mp hv).2
  filter_upwards [RealLineSobolev.h1DerivL_realLineAddDerivEquiv_symm_ae hL2.neg] with s hs
  rw [hs]
  have hd_sum : HasDerivAt
      (fun u ↦ rabinowitzToDelayShift α J v u + actionThree α (cylSlice v u))
      ((-rabinowitzToDelayShift α J v s - actionThree α (cylSlice v s)) +
        (-sliceEnergy α J v s)) s :=
    (hasDerivAt_rabinowitzToDelayShift hα hv s).add
      (hasDerivAt_actionThree_cylSlice_of_isRabinowitzTwoGradientFlow hα hflow s)
  have hneg : (-sliceEnergy α J v) = fun u ↦ (-1 : ℝ) * sliceEnergy α J v u :=
    funext fun u ↦ by simp
  rw [hd_sum.deriv, hneg, realLineDampedIntegral_const_mul, rabinowitzToDelayShift_def]
  ring

/-- Well-definedness of $\mathcal{R} : \mathcal{M}_3 \to \mathcal{M}_1^{\mathrm{bdd}}$:
for every $v \in \mathcal{M}_3$, $\mathcal{R}(v) \in \mathcal{M}_1^{\mathrm{bdd}}$. -/
theorem rabinowitzToDelayLift_mem_moduliSpaceOneBounded {α : SmoothForm I M ℝ 1}
    (hα : α.IsContactForm)
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    (hJ : α.IsSFTLikeAlmostComplexFamily J) {v : SymplectizationCylinder I M}
    (hv : v ∈ ModuliSpaceThree α J) :
    rabinowitzToDelayLift hv ∈ ModuliSpaceOneBounded α J := by
  obtain ⟨hfin_v, hflow⟩ := (mem_moduliSpaceThree_iff α J v).mp hv
  have hfin : Integrable (sliceEnergy α J v) volume := (hasFiniteEnergy_iff α J v).mp hfin_v
  obtain ⟨hcr, hnorm⟩ := (isRabinowitzTwoGradientFlow_def α J v).mp hflow
  let ρ := rabinowitzToDelayShift α J v
  have htau_eq (s : ℝ) : cylTau (rabinowitzToDelayLift hv) s = ρ s := by
    rw [rabinowitzToDelayLift_def, cylTau_translateCylinder, cylTau_def,
      (isNormalizedLoop_iff _).mp (hnorm s), Real.log_one, zero_add]
  obtain ⟨C, hC⟩ := bdd_rabinowitzToDelayShift hα hv
  refine (mem_moduliSpaceOneBounded_iff α J (rabinowitzToDelayLift hv)).mpr
    ⟨(hasFiniteEnergy_iff α J (rabinowitzToDelayLift hv)).mpr ?_, ?_, ⟨-C, ?_⟩⟩
  · have hmeas : AEStronglyMeasurable (sliceEnergy α J (rabinowitzToDelayLift hv)) volume :=
      (continuous_sliceEnergy α J
        (rabinowitzToDelayLift hv)).stronglyMeasurable.aestronglyMeasurable
    have hL2 : MemLp (realLineDampedIntegral (sliceEnergy α J v)) 2 volume :=
      memLp_realLineDampedIntegral_of_integrable hfin
    have hsq_int :
        Integrable (fun s ↦ (realLineDampedIntegral (sliceEnergy α J v) s) ^ 2) volume :=
      hL2.integrable_sq
    have hsum_int : Integrable (fun s ↦
        Real.exp C * (sliceEnergy α J v s + (realLineDampedIntegral (sliceEnergy α J v) s) ^ 2))
        volume :=
      (hfin.add hsq_int).const_mul (Real.exp C)
    refine hsum_int.mono' hmeas (Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sliceEnergy_nonneg hα hJ (rabinowitzToDelayLift hv) s),
      rabinowitzToDelayLift_def,
      sliceEnergy_translateCylinder_of_forall_isNormalizedLoop hα hJ hnorm _ _ s]
    have hder_eq : deriv (rabinowitzToDelayShift α J v) s =
        realLineDampedIntegral (sliceEnergy α J v) s := by
      rw [(hasDerivAt_rabinowitzToDelayShift hα hv s).deriv, rabinowitzToDelayShift_def]
      ring
    rw [hder_eq]
    have hexp : Real.exp (rabinowitzToDelayShift α J v s) ≤ Real.exp C :=
      Real.exp_le_exp.mpr (le_trans (le_abs_self _) (hC s))
    have hnonneg : 0 ≤ sliceEnergy α J v s +
        (realLineDampedIntegral (sliceEnergy α J v) s) ^ 2 :=
      add_nonneg (sliceEnergy_nonneg hα hJ v s) (sq_nonneg _)
    exact mul_le_mul_of_nonneg_right hexp hnonneg
  · rw [isVShapedDelayGradientFlow_def, rabinowitzToDelayLift_def,
      isPerturbedCauchyRiemann_translateCylinder_iff hJ]
    have hcoeff : (fun s (_ : AddCircle (1 : ℝ)) ↦
        cylTau (translateCylinder v (rabinowitzToDelayShift α J v)
          (contDiff_rabinowitzToDelayShift α J hfin_v)) s +
          deriv (rabinowitzToDelayShift α J v) s) =
        fun s _ ↦ -actionThree α (cylSlice v s) := by
      funext s _
      rw [cylTau_translateCylinder, cylTau_def, (isNormalizedLoop_iff _).mp (hnorm s),
        Real.log_one, zero_add, (hasDerivAt_rabinowitzToDelayShift hα hv s).deriv]
      ring
    rwa [hcoeff]
  · rintro _ ⟨s, rfl⟩
    rw [htau_eq s]
    linarith [(abs_le.mp (hC s)).1]

/-- Left inverse identity $\mathcal{R} \circ \Pi_* = \mathrm{id}$ on
$\mathcal{M}_1^{\mathrm{bdd}}$. -/
theorem rabinowitzToDelayLift_cylProj {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    (hJ : α.IsSFTLikeAlmostComplexFamily J) {v : SymplectizationCylinder I M}
    (hv : v ∈ ModuliSpaceOneBounded α J) :
    rabinowitzToDelayLift (cylProj_mem_moduliSpaceThree_of_mem_moduliSpaceOneBounded hα hJ hv) =
      v := by
  obtain ⟨hfin_v, hflow_v, htau_bdd⟩ := (mem_moduliSpaceOneBounded_iff α J v).mp hv
  have hfin : Integrable (sliceEnergy α J v) volume := (hasFiniteEnergy_iff α J v).mp hfin_v
  let hu := cylProj_mem_moduliSpaceThree_of_mem_moduliSpaceOneBounded hα hJ hv
  have hu_fin : Integrable (sliceEnergy α J (cylProj v)) volume :=
    (hasFiniteEnergy_iff α J (cylProj v)).mp ((mem_moduliSpaceThree_iff α J (cylProj v)).mp hu).1
  let w := rabinowitzToDelayLift hu
  let δ : ℝ → ℝ := fun s ↦ -cylTau v s + rabinowitzToDelayShift α J (cylProj v) s
  have hδ : ContDiff ℝ ∞ δ :=
    (contDiff_cylTau v).neg.add
      (contDiff_rabinowitzToDelayShift α J ((mem_moduliSpaceThree_iff α J (cylProj v)).mp hu).1)
  have hw_eq : w = translateCylinder v δ hδ := by
    ext p <;> simp [w, δ, sub_eq_add_neg, add_assoc]
  have hw_bdd := rabinowitzToDelayLift_mem_moduliSpaceOneBounded hα hJ hu
  have htau_w (s : ℝ) : cylTau w s = cylTau v s + δ s := by
    rw [hw_eq, cylTau_translateCylinder]
  have hode : ∀ s : ℝ, deriv δ s + δ s = 0 := by
    intro s
    have hflow_w := ((mem_moduliSpaceOneBounded_iff α J w).mp hw_bdd).2.1
    rw [isVShapedDelayGradientFlow_def, hw_eq,
      isPerturbedCauchyRiemann_translateCylinder_iff hJ, isPerturbedCauchyRiemann_def] at hflow_w
    have hflow_v' := (isPerturbedCauchyRiemann_def α J _ v).mp
      ((isVShapedDelayGradientFlow_def α J v).mp hflow_v)
    have hdiff := sub_eq_zero.mpr ((hflow_w s 0).trans (hflow_v' s 0).symm)
    let J0 := (J.freezeSmooth (0 : AddCircle (1 : ℝ))).toEndomorphism (v (s, 0))
    change (cylPartialS v s 0 +
      J0 (cylPartialT v s 0 -
        (cylTau (translateCylinder v δ hδ) s + deriv δ s) •
          SmoothForm.symplectizationReebField α (v (s, 0)))) -
      (cylPartialS v s 0 +
        J0 (cylPartialT v s 0 -
          cylTau v s • SmoothForm.symplectizationReebField α (v (s, 0)))) = 0 at hdiff
    rw [add_sub_add_left_eq_sub, ← map_sub, sub_sub_sub_cancel_left, ← sub_smul] at hdiff
    have hJ_inj : Function.Injective J0 := by
      intro ξ₁ ξ₂ h
      have h2 := congrArg J0 h
      have hs1 : J0 (J0 ξ₁) = -ξ₁ :=
        (J.freezeSmooth (0 : AddCircle (1 : ℝ))).apply_apply (v (s, 0)) ξ₁
      have hs2 : J0 (J0 ξ₂) = -ξ₂ :=
        (J.freezeSmooth (0 : AddCircle (1 : ℝ))).apply_apply (v (s, 0)) ξ₂
      rwa [hs1, hs2, neg_inj] at h2
    have hsmul0 : ((cylTau v s - (cylTau (translateCylinder v δ hδ) s + deriv δ s)) •
        SmoothForm.symplectizationReebField α (v (s, 0))) = 0 :=
      hJ_inj (hdiff.trans (map_zero J0).symm)
    have hreeb_ne : SmoothForm.symplectizationReebField α (v (s, 0)) ≠ 0 := by
      intro h0
      have h1 := congrArg
        (fun ξ ↦ α.1 (v (s, 0)).2 ![(Manifold.tangentSpaceProdEquiv (v (s, 0)) ξ).2]) h0
      rw [SmoothForm.tangentSpaceProdEquiv_symplectizationReebField, hα.apply_reebVectorField,
        map_zero, Prod.snd_zero, (α.1 (v (s, 0)).2).map_coord_zero 0 rfl] at h1
      exact one_ne_zero h1
    have hsc0 : cylTau v s - (cylTau (translateCylinder v δ hδ) s + deriv δ s) = 0 :=
      (smul_eq_zero.mp hsmul0).resolve_right hreeb_ne
    rw [← hw_eq, htau_w s] at hsc0
    linarith
  obtain ⟨ρ₀, hρ₀⟩ := exists_const_mul_exp_neg_of_hasDerivAt_add_eq_zero
    (fun s ↦ (hδ.differentiable (by simp) s).hasDerivAt) hode
  have hρ₀_zero : ρ₀ = 0 := by
    rcases lt_trichotomy ρ₀ 0 with hneg | rfl | hpos
    · exfalso
      obtain ⟨C, hC⟩ := bdd_rabinowitzToDelayShift hα hu
      let D := ∫ u, |sliceEnergy α J (cylProj v) u|
      have hC_nn : 0 ≤ C := (abs_nonneg _).trans (hC 0)
      have hD_nn : 0 ≤ D := integral_nonneg fun _ ↦ abs_nonneg _
      let B := C + D + 1
      have hneg_pos : 0 < -ρ₀ := by linarith
      have hpos_ratio : 0 < B / (-ρ₀) := div_pos (by linarith) hneg_pos
      let S₁ := min 0 (-Real.log (B / (-ρ₀)))
      have hS₁ (s : ℝ) (hs : s ≤ S₁) : 1 ≤ cylTau v s ∧ deriv (cylTau v) s ≤ -1 := by
        have h1 : B / (-ρ₀) ≤ Real.exp (-s) := by
          rw [← Real.log_le_iff_le_exp hpos_ratio]
          have hle1 : s ≤ -Real.log (B / (-ρ₀)) := hs.trans (min_le_right _ _)
          linarith
        have h2 : B ≤ (-ρ₀) * Real.exp (-s) := by
          have := (div_le_iff₀ hneg_pos).mp h1
          linarith
        have htau_s : cylTau v s =
            rabinowitzToDelayShift α J (cylProj v) s - ρ₀ * Real.exp (-s) := by
          have := hρ₀ s; dsimp only [δ] at this; linarith
        have hder_exp : HasDerivAt (fun u ↦ ρ₀ * Real.exp (-u)) (-ρ₀ * Real.exp (-s)) s := by
          simpa [mul_neg] using ((hasDerivAt_neg s).exp).const_mul ρ₀
        have hd_tau : HasDerivAt (cylTau v)
            ((-rabinowitzToDelayShift α J (cylProj v) s -
              actionThree α (cylSlice (cylProj v) s)) - (-ρ₀ * Real.exp (-s))) s := by
          refine ((hasDerivAt_rabinowitzToDelayShift hα hu s).sub hder_exp).congr_of_eventuallyEq
            (Eventually.of_forall fun u ↦ ?_)
          dsimp only [Pi.sub_apply]
          have := hρ₀ u; dsimp only [δ] at this; linarith
        have hder_tau : deriv (cylTau v) s =
            realLineDampedIntegral (sliceEnergy α J (cylProj v)) s + ρ₀ * Real.exp (-s) := by
          rw [hd_tau.deriv, rabinowitzToDelayShift_def]
          ring
        have hshift_b := abs_le.mp (hC s)
        have hder_b : realLineDampedIntegral (sliceEnergy α J (cylProj v)) s ≤ D :=
          (le_abs_self _).trans (abs_realLineDampedIntegral_le_integral_abs hu_fin s)
        refine ⟨?_, ?_⟩
        · dsimp only [B] at h2; linarith [hshift_b.1]
        · dsimp only [B] at h2; linarith
      have hge_exp (s : ℝ) (hs : s ≤ S₁) : Real.exp 1 ≤ sliceEnergy α J v s := by
        obtain ⟨ht1, hd1⟩ := hS₁ s hs
        have hsq := sliceEnergy_cylProj_add_deriv_cylTau_sq hα hJ v s
        have h1 : 1 ≤ (deriv (cylTau v) s) ^ 2 := by nlinarith
        have h2 : 1 ≤ Real.exp (-cylTau v s) * sliceEnergy α J v s := by
          linarith [sliceEnergy_nonneg hα hJ (cylProj v) s]
        have hexp1 : Real.exp 1 ≤ Real.exp (cylTau v s) := Real.exp_le_exp.mpr ht1
        calc Real.exp 1 = Real.exp 1 * 1 := (mul_one _).symm
          _ ≤ Real.exp (cylTau v s) * (Real.exp (-cylTau v s) * sliceEnergy α J v s) :=
              mul_le_mul hexp1 h2 zero_le_one (Real.exp_pos _).le
          _ = sliceEnergy α J v s := by
              rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      have hint_Iic : IntegrableOn (sliceEnergy α J v) (Set.Iic S₁) volume := hfin.integrableOn
      have hconst_int : IntegrableOn (fun _ : ℝ ↦ Real.exp 1) (Set.Iic S₁) volume := by
        refine hint_Iic.mono' aestronglyMeasurable_const ?_
        filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos 1)]
        exact hge_exp s hs
      rw [integrableOn_const_iff (by simp), Real.volume_Iic] at hconst_int
      rcases hconst_int with h0 | hlt
      · exact (Real.exp_pos 1).ne' (eNorm_eq_zero.mp h0)
      · exact lt_irrefl _ hlt
    · rfl
    · exfalso
      obtain ⟨C, hC⟩ := bdd_rabinowitzToDelayShift hα hu
      obtain ⟨m, hm⟩ := htau_bdd
      have hbd (s : ℝ) : ρ₀ * Real.exp (-s) ≤ C - m := by
        have h1 : m ≤ cylTau v s := hm ⟨s, rfl⟩
        have h2 : rabinowitzToDelayShift α J (cylProj v) s ≤ C := (abs_le.mp (hC s)).2
        have := hρ₀ s
        dsimp only [δ] at this
        linarith
      obtain ⟨k, hk⟩ := exists_nat_gt (max ((C - m) / ρ₀) 0)
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hle := hbd (-Real.log ((k : ℝ) + 1))
      rw [neg_neg, Real.exp_log hk_pos] at hle
      have hk1 : (C - m) / ρ₀ < (k : ℝ) + 1 :=
        lt_of_le_of_lt (le_max_left _ _) (lt_trans hk (by linarith))
      have hk2 : C - m < ρ₀ * ((k : ℝ) + 1) := by
        have := (div_lt_iff₀ hpos).mp hk1
        linarith
      linarith
  have hδ_zero : δ = fun _ ↦ 0 := funext fun s ↦ by rw [hρ₀ s, hρ₀_zero, zero_mul]
  have hw_v : translateCylinder v δ hδ = v := by
    ext p <;> simp [hδ_zero]
  exact hw_eq.trans hw_v

/-- Natural bijection $\mathcal{M}_1^{\mathrm{bdd}} \simeq \mathcal{M}_3$ induced by the
projection $\Pi_*$ between finite-energy delay gradient flow lines of $\mathcal{A}_1$ with delay
parameter $\tau$ bounded below and finite-energy constrained Rabinowitz gradient flow lines of
$\mathcal{A}_3$. -/
def moduliSpaceOneBoundedEquivModuliSpaceThree {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    (hJ : α.IsSFTLikeAlmostComplexFamily J) :
    ModuliSpaceOneBounded α J ≃ ModuliSpaceThree α J where
  toFun v := ⟨cylProj v.1, cylProj_mem_moduliSpaceThree_of_mem_moduliSpaceOneBounded hα hJ v.2⟩
  invFun v := ⟨rabinowitzToDelayLift v.2, rabinowitzToDelayLift_mem_moduliSpaceOneBounded hα hJ v.2⟩
  left_inv v := Subtype.ext (rabinowitzToDelayLift_cylProj hα hJ v.2)
  right_inv v := Subtype.ext (cylProj_rabinowitzToDelayLift v.2)

@[simp, grind =]
theorem coe_moduliSpaceOneBoundedEquivModuliSpaceThree_apply {α : SmoothForm I M ℝ 1}
    (hα : α.IsContactForm)
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    (hJ : α.IsSFTLikeAlmostComplexFamily J) (v : ModuliSpaceOneBounded α J) :
    ((moduliSpaceOneBoundedEquivModuliSpaceThree hα hJ v : ModuliSpaceThree α J) :
      SymplectizationCylinder I M) = cylProj v.1 := (rfl)

@[simp, grind =]
theorem coe_moduliSpaceOneBoundedEquivModuliSpaceThree_symm_apply {α : SmoothForm I M ℝ 1}
    (hα : α.IsContactForm)
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    (hJ : α.IsSFTLikeAlmostComplexFamily J) (v : ModuliSpaceThree α J) :
    ((moduliSpaceOneBoundedEquivModuliSpaceThree hα hJ |>.symm v : ModuliSpaceOneBounded α J) :
      SymplectizationCylinder I M) = rabinowitzToDelayLift v.2 := (rfl)

/-- Surjectivity of $\Pi_*$ from the unrestricted moduli space $\mathcal{M}_1$ onto
$\mathcal{M}_3$. -/
theorem surjective_cylProj_moduliSpaceOne {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    (hJ : α.IsSFTLikeAlmostComplexFamily J) :
    ∀ w ∈ ModuliSpaceThree α J, ∃ v ∈ ModuliSpaceOne α J, cylProj v = w :=
  fun _ hw ↦ ⟨rabinowitzToDelayLift hw,
    moduliSpaceOneBounded_subset_moduliSpaceOne α J
      (rabinowitzToDelayLift_mem_moduliSpaceOneBounded hα hJ hw),
    cylProj_rabinowitzToDelayLift hw⟩

end ModuliBijection

end Papers.arxiv_2206_06735
