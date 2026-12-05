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

public import PaperLib.Geometry.Contact.SphereThreeSymplectization
public import Papers.arxiv_2206_06735.DelayBound
public import Papers.arxiv_2206_06735.SphereThreeWitnesses

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Three-Sphere Counterexamples for Literal Delay Action Formulas

Explicit counterexamples on the symplectization $\mathbb{R} \times S^3$ of the closed three-sphere
(equipped with its standard contact form $\alpha_{\mathrm{std}}$ and SFT-like almost complex
structure $J_{\mathrm{std}}$) to three literal formulas in Urs Frauenfelder's *V-shaped action
functional with delay* (`arXiv:2206.06735v1`):

1. **Unrestricted cylinder projection injectivity**: `hopfStationaryCyl` ($r_0(s) = 2\pi$) and
   `hopfDecayingShiftCyl` ($r_1(s) = 2\pi - e^{-s}$) both belong to `ModuliSpaceOne` with finite
   total energy and share `cylProj`, proving `not_injOn_cylProj_moduliSpaceOne` when no lower bound
   on the delay factor $\tau$ is imposed.
2. **Sign of the vertical shift ODE and formula**: on `hopfNormalizedCyl` in `ModuliSpaceThree`,
   `hopfLiteralShift` ($\equiv -2\pi$) solves $\partial_s \rho = \rho - \mathcal{A}_3(v)$ yet
   `translateCylinder hopfNormalizedCyl hopfLiteralShift` fails `IsVShapedDelayGradientFlow`,
   whereas `-hopfLiteralShift` ($\equiv 2\pi$) solves $\partial_s \rho = -\rho - \mathcal{A}_3(v)$
   and lands in `ModuliSpaceOneBounded`.
3. **Literal radial Laplacian lower bound**: on the non-constant heteroclinic delay trajectory
   `heteroclinicDelayCyl` connecting `constPointLoop` to `hopfCriticalLoop 2`, evaluating at
   $(s, t) = (1/2, 0)$ yields $\Delta r(1/2, 0) < -1 <
   -\frac{\mathcal{A}_1(v_-) - \mathcal{A}_1(v_+)}{1 - \mathcal{A}_1(v_+)}$.

## Main declarations

- `Papers.arxiv_2206_06735.hopfStationaryCyl`,
  `Papers.arxiv_2206_06735.hopfDecayingShiftCyl`,
  `Papers.arxiv_2206_06735.not_bddBelow_cylTau_hopfDecayingShiftCyl`,
  `Papers.arxiv_2206_06735.not_injOn_cylProj_moduliSpaceOne`.
- `Papers.arxiv_2206_06735.hopfNormalizedCyl`,
  `Papers.arxiv_2206_06735.hopfLiteralShift`,
  `Papers.arxiv_2206_06735.not_isVShapedDelayGradientFlow_translate_hopfLiteralShift`,
  `Papers.arxiv_2206_06735.translate_hopfLiteralShift_notMem_moduliSpaceOne`,
  `Papers.arxiv_2206_06735.translate_neg_hopfLiteralShift_mem_moduliSpaceOneBounded`.
- `Papers.arxiv_2206_06735.cylLaplacianR_heteroclinicDelayCyl_half_lt_neg_one`,
  `Papers.arxiv_2206_06735.cylLaplacianR_heteroclinicDelayCyl_lt_delay_lower_bound`.

## Source correspondence

- `main.tex` (`arXiv:2206.06735v1`): `\eqref{lapl}` (lines 128–130),
  Theorem 3 (`\label{l3}`, lines 204–206), `\eqref{req}`–`\eqref{seq}` and `\rho_v` (lines 474,
  484, 500), and Step 2 of Theorem 3 (lines 538–543).

## Formalization Notes

Documents three statement discrepancies in `arXiv:2206.06735v1` via concrete counterexamples on
$(S^3, \alpha_{\mathrm{std}}, J_{\mathrm{std}})$; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open ContactGeometry Filter MeasureTheory Metric Set TauCeti TauCeti.SmoothForm
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

namespace Papers.arxiv_2206_06735

attribute [local instance] ContactGeometry.fact_finrank_euclideanSpace_four

local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)
local notation "S³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-! ### 1. Non-Injectivity of `cylProj` on Unrestricted `ModuliSpaceOne` -/

section ModuliProjectionCounterexample

private lemma contDiff_hopfCylAmb : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ hopfAmb 1 p.2) :=
  (contDiff_hopfAmb 1).comp contDiff_snd

private abbrev mkHopfOneCyl (r : ℝ → ℝ) (hr : ContDiff ℝ ∞ r) : SymplectizationCylinder (𝓡 3) S³ :=
  mkSphereCylinder r hr (fun p ↦ hopfAmb 1 p.2) contDiff_hopfCylAmb
    (fun p ↦ mem_sphere_hopfAmb 1 p.2) (fun _ t ↦ periodic_hopfAmb 1 t)

private lemma mkHopfOneCyl_snd_coe (r : ℝ → ℝ) (hr : ContDiff ℝ ∞ r) (s t : ℝ) :
    ((mkHopfOneCyl r hr (s, (t : AddCircle (1 : ℝ)))).2 : ℝ⁴) = hopfAmb 1 t :=
  mkSphereCylinder_snd_coe r hr (fun p ↦ hopfAmb 1 p.2) contDiff_hopfCylAmb
    (fun p ↦ mem_sphere_hopfAmb 1 p.2) (fun _ v ↦ periodic_hopfAmb 1 v) s t

private lemma inner_stdFourComplexStructure_hopfAmb_one (t : ℝ) :
    inner ℝ (stdFourComplexStructure (hopfAmb 1 t)) (stdFourComplexStructure (hopfAmb 1 t)) = 1 :=
  by rw [stdFourComplexStructure.inner_map_map, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere ⟨hopfAmb 1 t, mem_sphere_hopfAmb 1 t⟩, one_pow]

private lemma isPerturbedCauchyRiemann_mkHopfOneCyl_const (c : ℝ) :
    IsPerturbedCauchyRiemann stdSphereThreeContactForm stdSphereThreeAlmostComplexFamily
      (fun _ _ ↦ 2 * Real.pi) (mkHopfOneCyl (fun _ ↦ c) contDiff_const) := by
  refine isPerturbedCauchyRiemann_mkSphereCylinder contDiff_const contDiff_hopfCylAmb
    (fun p ↦ mem_sphere_hopfAmb 1 p.2) (fun _ t ↦ periodic_hopfAmb 1 t) (fun s t ↦ ?_)
    (fun s t ↦ ?_)
  · have hd := (hasDerivAt_hopfAmb 1 t).deriv
    simp only [Int.cast_one, mul_one] at hd
    change deriv (fun _ : ℝ ↦ c) s =
      inner ℝ _ (deriv (hopfAmb 1) t - (2 * Real.pi) • stdFourComplexStructure (hopfAmb 1 t))
    rw [deriv_const, hd, sub_self, inner_zero_right]
  · have hd := (hasDerivAt_hopfAmb 1 t).deriv
    simp only [Int.cast_one, mul_one] at hd
    change deriv (fun _ : ℝ ↦ hopfAmb 1 t) s +
      stdFourComplexStructure
        (deriv (hopfAmb 1) t - (2 * Real.pi) • stdFourComplexStructure (hopfAmb 1 t)) +
      deriv (fun _ : ℝ ↦ c) s • hopfAmb 1 t = 0
    rw [deriv_const, deriv_const, hd, sub_self, map_zero, zero_smul, add_zero, add_zero]

/-- The stationary delay gradient flow cylinder $v_0(s, [t]) = (2\pi, \gamma_1([t]))$ at the
simple Hopf Reeb orbit on $\mathbb{R} \times S^3$. -/
def hopfStationaryCyl : SymplectizationCylinder (𝓡 3) S³ :=
  mkHopfOneCyl (fun _ ↦ 2 * Real.pi) contDiff_const

@[simp]
theorem cylSlice_hopfStationaryCyl (s : ℝ) :
    cylSlice hopfStationaryCyl s = hopfCriticalLoop 1 := by
  refine ContMDiffMap.ext fun z ↦ ?_
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [cylSlice_apply]
  refine Prod.ext (by simp [hopfStationaryCyl]) (Subtype.ext ?_)
  rw [hopfCriticalLoop_snd_coe, hopfStationaryCyl, mkHopfOneCyl_snd_coe, hopfAmb_def]

@[simp, grind =]
theorem cylTau_hopfStationaryCyl (s : ℝ) : cylTau hopfStationaryCyl s = 2 * Real.pi := by
  rw [hopfStationaryCyl]; exact cylTau_mkSphereCylinder _ _ _ _ _ _ s

/-- `hopfStationaryCyl` solves `IsVShapedDelayGradientFlow` with bounded delay and finite total
energy (`ModuliSpaceOneBounded`). -/
theorem hopfStationaryCyl_mem_moduliSpaceOneBounded :
    hopfStationaryCyl ∈
      ModuliSpaceOneBounded stdSphereThreeContactForm stdSphereThreeAlmostComplexFamily := by
  rw [mem_moduliSpaceOneBounded_iff]
  have hflow : IsVShapedDelayGradientFlow stdSphereThreeContactForm
      stdSphereThreeAlmostComplexFamily hopfStationaryCyl := by
    rw [isVShapedDelayGradientFlow_def,
      show (fun s (_ : AddCircle (1 : ℝ)) ↦ cylTau hopfStationaryCyl s) =
        fun _ _ ↦ 2 * Real.pi from funext fun s ↦ funext fun _ ↦ cylTau_hopfStationaryCyl s,
      hopfStationaryCyl]
    exact isPerturbedCauchyRiemann_mkHopfOneCyl_const (2 * Real.pi)
  refine ⟨hasFiniteEnergy_of_isVShapedDelayGradientFlow_of_bdd hflow
    (M := |1 - Real.exp (2 * Real.pi)|) fun s ↦ ?_, hflow,
    ⟨2 * Real.pi, by rintro _ ⟨s, rfl⟩; exact (cylTau_hopfStationaryCyl s).ge⟩⟩
  simp [cylSlice_hopfStationaryCyl]

/-- `hopfStationaryCyl` lies in `ModuliSpaceOne`. -/
theorem hopfStationaryCyl_mem_moduliSpaceOne :
    hopfStationaryCyl ∈
      ModuliSpaceOne stdSphereThreeContactForm stdSphereThreeAlmostComplexFamily :=
  moduliSpaceOneBounded_subset_moduliSpaceOne _ _ hopfStationaryCyl_mem_moduliSpaceOneBounded

/-- The non-stationary delay gradient flow cylinder $v_1(s, [t]) = (2\pi - e^{-s}, \gamma_1([t]))$
with unbounded negative delay shift $-e^{-s}$. -/
def hopfDecayingShiftCyl : SymplectizationCylinder (𝓡 3) S³ :=
  mkHopfOneCyl (fun s ↦ 2 * Real.pi - Real.exp (-s))
    (contDiff_const.sub (Real.contDiff_exp.comp contDiff_neg))

/-- `hopfDecayingShiftCyl` is the vertical translation of `hopfStationaryCyl` by
$s \mapsto -e^{-s}$. -/
theorem hopfDecayingShiftCyl_eq_translateCylinder :
    hopfDecayingShiftCyl =
      translateCylinder hopfStationaryCyl (fun s ↦ -Real.exp (-s))
        (Real.contDiff_exp.comp contDiff_neg).neg := by
  refine ContMDiffMap.ext fun ⟨s, z⟩ ↦ ?_
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [translateCylinder_apply]
  refine Prod.ext (by simp [hopfDecayingShiftCyl, hopfStationaryCyl, sub_eq_add_neg])
    (Subtype.ext ?_)
  dsimp only [hopfDecayingShiftCyl, hopfStationaryCyl]
  rw [mkHopfOneCyl_snd_coe, mkHopfOneCyl_snd_coe]

@[simp, grind =]
theorem cylTau_hopfDecayingShiftCyl (s : ℝ) :
    cylTau hopfDecayingShiftCyl s = 2 * Real.pi - Real.exp (-s) := by
  rw [hopfDecayingShiftCyl]; exact cylTau_mkSphereCylinder _ _ _ _ _ _ s

/-- `hopfDecayingShiftCyl` solves `IsVShapedDelayGradientFlow` and has finite total energy
($\int_{\mathbb{R}} e^{2\pi - e^{-s}} e^{-2s}\,ds = e^{2\pi} < \infty$), hence belongs to
`ModuliSpaceOne`. -/
theorem hopfDecayingShiftCyl_mem_moduliSpaceOne :
    hopfDecayingShiftCyl ∈
      ModuliSpaceOne stdSphereThreeContactForm stdSphereThreeAlmostComplexFamily := by
  rw [mem_moduliSpaceOne_iff]
  have hr_deriv (s : ℝ) :
      HasDerivAt (fun u ↦ 2 * Real.pi - Real.exp (-u)) (Real.exp (-s)) s :=
    ((hasDerivAt_neg s).exp.const_sub (2 * Real.pi)).congr_deriv (by ring)
  have hflow : IsVShapedDelayGradientFlow stdSphereThreeContactForm
      stdSphereThreeAlmostComplexFamily hopfDecayingShiftCyl := by
    rw [isVShapedDelayGradientFlow_def,
      show (fun s (_ : AddCircle (1 : ℝ)) ↦ cylTau hopfDecayingShiftCyl s) =
        fun s _ ↦ 2 * Real.pi - Real.exp (-s) from
        funext fun s ↦ funext fun _ ↦ cylTau_hopfDecayingShiftCyl s,
      hopfDecayingShiftCyl]
    refine isPerturbedCauchyRiemann_mkSphereCylinder _ contDiff_hopfCylAmb
      (fun p ↦ mem_sphere_hopfAmb 1 p.2) (fun _ t ↦ periodic_hopfAmb 1 t) (fun s t ↦ ?_)
      (fun s t ↦ ?_)
    · have hd := (hasDerivAt_hopfAmb 1 t).deriv
      simp only [Int.cast_one, mul_one] at hd
      have hsub : (2 * Real.pi) • stdFourComplexStructure (hopfAmb 1 t) -
          (2 * Real.pi - Real.exp (-s)) • stdFourComplexStructure (hopfAmb 1 t) =
          Real.exp (-s) • stdFourComplexStructure (hopfAmb 1 t) := by
        rw [← sub_smul]; ring_nf
      change deriv (fun u ↦ 2 * Real.pi - Real.exp (-u)) s =
        inner ℝ _ (deriv (hopfAmb 1) t -
          (2 * Real.pi - Real.exp (-s)) • stdFourComplexStructure (hopfAmb 1 t))
      rw [(hr_deriv s).deriv, hd, hsub, inner_smul_right, inner_stdFourComplexStructure_hopfAmb_one,
        mul_one]
    · have hd := (hasDerivAt_hopfAmb 1 t).deriv
      simp only [Int.cast_one, mul_one] at hd
      have hsub : (2 * Real.pi) • stdFourComplexStructure (hopfAmb 1 t) -
          (2 * Real.pi - Real.exp (-s)) • stdFourComplexStructure (hopfAmb 1 t) =
          Real.exp (-s) • stdFourComplexStructure (hopfAmb 1 t) := by
        rw [← sub_smul]; ring_nf
      change deriv (fun _ : ℝ ↦ hopfAmb 1 t) s +
        stdFourComplexStructure (deriv (hopfAmb 1) t -
          (2 * Real.pi - Real.exp (-s)) • stdFourComplexStructure (hopfAmb 1 t)) +
        deriv (fun u ↦ 2 * Real.pi - Real.exp (-u)) s • hopfAmb 1 t = 0
      rw [deriv_const, (hr_deriv s).deriv, hd, hsub, map_smul, stdFourComplexStructure_sq,
        smul_neg, zero_add, neg_add_cancel]
  refine ⟨hasFiniteEnergy_of_isVShapedDelayGradientFlow_of_bdd hflow
    (M := 1 + Real.exp (2 * Real.pi)) fun s ↦ ?_, hflow⟩
  have hslice : cylSlice hopfDecayingShiftCyl s =
      translateLoop (hopfCriticalLoop 1) (-Real.exp (-s)) := by
    rw [hopfDecayingShiftCyl_eq_translateCylinder, cylSlice_translateCylinder,
      cylSlice_hopfStationaryCyl]
  have harea1 : symplectizationAreaIntegral stdSphereThreeContactForm (hopfCriticalLoop 1) =
      2 * Real.pi * Real.exp (2 * Real.pi) := by
    have hact := actionOne_hopfCriticalLoop 1
    have hmean : loopExpMean (hopfCriticalLoop 1) = Real.exp (2 * Real.pi) := by
      simp [loopExpMean_def]
    rw [actionOne_eq, hmean, vShapedFunction_exp, Int.cast_one, mul_one] at hact
    linarith
  have hmean_s : loopExpMean (cylSlice hopfDecayingShiftCyl s) =
      Real.exp (2 * Real.pi - Real.exp (-s)) := by
    rw [hopfDecayingShiftCyl]; exact loopExpMean_cylSlice_mkSphereCylinder _ _ _ _ _ _ s
  have hact_s : actionOne stdSphereThreeContactForm (cylSlice hopfDecayingShiftCyl s) =
      1 - Real.exp (2 * Real.pi) * ((1 + Real.exp (-s)) * Real.exp (-Real.exp (-s))) := by
    rw [actionOne_eq, hmean_s, vShapedFunction_exp, hslice, symplectizationAreaIntegral_translate,
      harea1, sub_eq_add_neg (2 * Real.pi), Real.exp_add]
    ring
  have hprod_nonneg : 0 ≤ (1 + Real.exp (-s)) * Real.exp (-Real.exp (-s)) :=
    mul_nonneg (by positivity) (Real.exp_pos _).le
  have hprod_le_one : (1 + Real.exp (-s)) * Real.exp (-Real.exp (-s)) ≤ 1 := by
    rw [Real.exp_neg (Real.exp (-s)), ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (Real.exp (-s))]
  rw [hact_s, abs_le]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hprod_le_one (Real.exp_pos (2 * Real.pi)).le,
    Real.exp_pos (2 * Real.pi)],
    by linarith [mul_nonneg (Real.exp_pos (2 * Real.pi)).le hprod_nonneg,
      Real.exp_pos (2 * Real.pi)]⟩

/-- The delay factor of `hopfDecayingShiftCyl` is not bounded below on $\mathbb{R}$, so
`hopfDecayingShiftCyl` lies outside `ModuliSpaceOneBounded`. -/
theorem not_bddBelow_cylTau_hopfDecayingShiftCyl :
    ¬ BddBelow (Set.range (cylTau hopfDecayingShiftCyl)) := by
  rintro ⟨B, hB⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * Real.pi - B)
  have hle : B ≤ cylTau hopfDecayingShiftCyl (-(Real.log (n + 1))) := hB ⟨_, rfl⟩
  rw [cylTau_hopfDecayingShiftCyl, neg_neg, Real.exp_log (by positivity)] at hle
  linarith

/-- `hopfDecayingShiftCyl` and `hopfStationaryCyl` have the same normalized projection under
`cylProj`. -/
theorem cylProj_hopfDecayingShiftCyl_eq_cylProj_hopfStationaryCyl :
    cylProj hopfDecayingShiftCyl = cylProj hopfStationaryCyl := by
  rw [hopfDecayingShiftCyl_eq_translateCylinder, cylProj_translateCylinder]

/-- `hopfDecayingShiftCyl` and `hopfStationaryCyl` are distinct cylinders. -/
theorem hopfDecayingShiftCyl_ne_hopfStationaryCyl :
    hopfDecayingShiftCyl ≠ hopfStationaryCyl := by
  intro heq
  have h0 := congrArg (fun w : SymplectizationCylinder (𝓡 3) S³ ↦ (w (0, 0)).1) heq
  simp only [hopfDecayingShiftCyl, hopfStationaryCyl, mkSphereCylinder_fst, neg_zero,
    Real.exp_zero] at h0
  linarith

/-- The cylinder projection `cylProj` is not injective on the unrestricted delay gradient flow
moduli space `ModuliSpaceOne` on $\mathbb{R} \times S^3$ when no lower bound on the delay factor
$\tau$ is imposed. -/
theorem not_injOn_cylProj_moduliSpaceOne :
    ¬ Set.InjOn cylProj
        (ModuliSpaceOne stdSphereThreeContactForm stdSphereThreeAlmostComplexFamily) :=
  fun hinj ↦ hopfDecayingShiftCyl_ne_hopfStationaryCyl
    (hinj hopfDecayingShiftCyl_mem_moduliSpaceOne hopfStationaryCyl_mem_moduliSpaceOne
      cylProj_hopfDecayingShiftCyl_eq_cylProj_hopfStationaryCyl)

end ModuliProjectionCounterexample

/-! ### 2. Sign Reversal in the Vertical Shift Differential Equation -/

section VerticalShiftSignCounterexample

/-- The normalized stationary Hopf cylinder $v_{\mathrm{norm}}(s, [t]) = (0, \gamma_1([t]))$. -/
def hopfNormalizedCyl : SymplectizationCylinder (𝓡 3) S³ :=
  mkHopfOneCyl (fun _ ↦ 0) contDiff_const

/-- `hopfNormalizedCyl` equals `cylProj hopfStationaryCyl`. -/
theorem hopfNormalizedCyl_eq_cylProj_hopfStationaryCyl :
    hopfNormalizedCyl = cylProj hopfStationaryCyl := by
  refine ContMDiffMap.ext fun ⟨s, z⟩ ↦ ?_
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [cylProj_apply, cylTau_hopfStationaryCyl]
  refine Prod.ext (by simp [hopfNormalizedCyl, hopfStationaryCyl]) (Subtype.ext ?_)
  dsimp only [hopfNormalizedCyl, hopfStationaryCyl]
  rw [mkHopfOneCyl_snd_coe, mkHopfOneCyl_snd_coe]

/-- Constrained Rabinowitz action along `hopfNormalizedCyl`:
$\mathcal{A}_3(v_{\mathrm{norm}}(s)) = -2\pi$. -/
@[simp, grind =]
theorem actionThree_cylSlice_hopfNormalizedCyl (s : ℝ) :
    actionThree stdSphereThreeContactForm (cylSlice hopfNormalizedCyl s) = -2 * Real.pi := by
  have hproj : cylSlice hopfNormalizedCyl s = loopProj (hopfCriticalLoop 1) := by
    rw [hopfNormalizedCyl_eq_cylProj_hopfStationaryCyl, cylSlice_cylProj,
      cylSlice_hopfStationaryCyl]
  have hmean : loopExpMean (hopfCriticalLoop 1) = Real.exp (2 * Real.pi) := by
    simp [loopExpMean_def]
  have hact := actionOne_eq_expMean_mul_actionThree stdSphereThreeContactForm (hopfCriticalLoop 1)
  rw [actionOne_hopfCriticalLoop, Int.cast_one, mul_one, hmean, vShapedFunction_exp, ← hproj]
    at hact
  nlinarith [Real.exp_pos (2 * Real.pi)]

/-- The slicewise Rabinowitz action along `hopfNormalizedCyl` has derivative $0$ everywhere. -/
theorem hasDerivAt_actionThree_cylSlice_hopfNormalizedCyl (s : ℝ) :
    HasDerivAt (fun u ↦ actionThree stdSphereThreeContactForm (cylSlice hopfNormalizedCyl u))
      0 s := by
  simpa only [actionThree_cylSlice_hopfNormalizedCyl] using hasDerivAt_const s (-2 * Real.pi)

/-- `hopfNormalizedCyl` belongs to the constrained Rabinowitz moduli space `ModuliSpaceThree`. -/
theorem hopfNormalizedCyl_mem_moduliSpaceThree :
    hopfNormalizedCyl ∈
      ModuliSpaceThree stdSphereThreeContactForm stdSphereThreeAlmostComplexFamily := by
  rw [mem_moduliSpaceThree_iff, isRabinowitzTwoGradientFlow_def]
  have hzero_field (s : ℝ) : cylPartialSField hopfNormalizedCyl s = 0 := by
    refine LoopTangentVector.ext_apply fun z ↦ ?_
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective z
    have hconst : (fun u ↦ hopfNormalizedCyl (u, (t : AddCircle (1 : ℝ)))) =
        fun _ ↦ hopfNormalizedCyl (s, (t : AddCircle (1 : ℝ))) :=
      funext fun u ↦ Prod.ext (by simp [hopfNormalizedCyl])
        (Subtype.ext <| by
          dsimp only [hopfNormalizedCyl]
          rw [mkHopfOneCyl_snd_coe, mkHopfOneCyl_snd_coe])
    rw [cylPartialSField_apply, cylPartialS_eq_curveVelocity, hconst,
      TauCeti.Manifold.curveVelocity_const, LoopTangentVector.coe_zero]
    rfl
  have henergy : HasFiniteEnergy stdSphereThreeContactForm stdSphereThreeAlmostComplexFamily
      hopfNormalizedCyl := by
    rw [hasFiniteEnergy_iff]
    have hzero : sliceEnergy stdSphereThreeContactForm stdSphereThreeAlmostComplexFamily
        hopfNormalizedCyl = 0 := by
      ext s; rw [sliceEnergy_def, hzero_field s, l2Metric_zero_left, Pi.zero_apply]
    rw [hzero]
    exact integrable_zero _ _ _
  refine ⟨henergy, ?_, fun s ↦ ?_⟩
  · have htau : (fun s (_ : AddCircle (1 : ℝ)) ↦
        -actionThree stdSphereThreeContactForm (cylSlice hopfNormalizedCyl s)) =
        fun _ _ ↦ 2 * Real.pi := by
      ext s _; rw [actionThree_cylSlice_hopfNormalizedCyl]; ring
    rw [htau, hopfNormalizedCyl]
    exact isPerturbedCauchyRiemann_mkHopfOneCyl_const 0
  · rw [isNormalizedLoop_iff, hopfNormalizedCyl, loopExpMean_cylSlice_mkSphereCylinder,
      Real.exp_zero]

/-- The constant vertical shift $\rho_{\mathrm{lit}}(s) := \mathcal{A}_3(v_{\mathrm{norm}}(s))
= -2\pi$. -/
def hopfLiteralShift : ℝ → ℝ := fun _ ↦ -2 * Real.pi

@[simp, grind =]
theorem hopfLiteralShift_apply (s : ℝ) : hopfLiteralShift s = -2 * Real.pi := (rfl)

/-- Smoothness of `hopfLiteralShift`. -/
theorem contDiff_hopfLiteralShift : ContDiff ℝ ∞ hopfLiteralShift := contDiff_const

/-- Smoothness of `-hopfLiteralShift`. -/
theorem contDiff_neg_hopfLiteralShift : ContDiff ℝ ∞ (-hopfLiteralShift) := by
  rw [Pi.neg_def]; exact contDiff_hopfLiteralShift.neg

/-- `hopfLiteralShift` solves the unflipped ODE
$\partial_s \rho(s) = \rho(s) - \mathcal{A}_3(v_{\mathrm{norm}}(s))$. -/
theorem hasDerivAt_hopfLiteralShift_eq_sub_actionThree (s : ℝ) :
    HasDerivAt hopfLiteralShift
      (hopfLiteralShift s -
        actionThree stdSphereThreeContactForm (cylSlice hopfNormalizedCyl s)) s := by
  rw [actionThree_cylSlice_hopfNormalizedCyl, hopfLiteralShift_apply, sub_self]
  exact hasDerivAt_const s (-2 * Real.pi)

/-- Translating `hopfNormalizedCyl` by `hopfLiteralShift` fails the V-shaped delay gradient flow
equation on $\mathbb{R} \times S^3$. -/
theorem not_isVShapedDelayGradientFlow_translate_hopfLiteralShift :
    ¬ IsVShapedDelayGradientFlow stdSphereThreeContactForm stdSphereThreeAlmostComplexFamily
        (translateCylinder hopfNormalizedCyl hopfLiteralShift contDiff_hopfLiteralShift) := by
  intro hflow
  have hd1 := hasDerivAt_loopExpMean_cylSlice_of_isVShapedDelayGradientFlow
    isContactForm_stdSphereThreeContactForm
    isSFTLikeAlmostComplexFamily_const_stdSphereThreeSFTAlmostComplex hflow 0
  have hmean (s : ℝ) : loopExpMean (cylSlice
      (translateCylinder hopfNormalizedCyl hopfLiteralShift contDiff_hopfLiteralShift) s) =
      Real.exp (-2 * Real.pi) := by
    rw [cylSlice_translateCylinder, loopExpMean_translateLoop, hopfLiteralShift_apply,
      hopfNormalizedCyl, loopExpMean_cylSlice_mkSphereCylinder, Real.exp_zero, mul_one]
  have hd0 : HasDerivAt (fun s ↦ loopExpMean (cylSlice
      (translateCylinder hopfNormalizedCyl hopfLiteralShift contDiff_hopfLiteralShift) s)) 0 0 := by
    simpa only [hmean] using hasDerivAt_const (0 : ℝ) (Real.exp (-2 * Real.pi))
  have heq := hd0.unique hd1
  have hproj : loopProj (cylSlice
      (translateCylinder hopfNormalizedCyl hopfLiteralShift contDiff_hopfLiteralShift) 0) =
      cylSlice hopfNormalizedCyl 0 := by
    rw [← cylSlice_cylProj, cylProj_translateCylinder,
      cylProj_eq_self_of_forall_isNormalizedLoop fun s ↦ by
        rw [isNormalizedLoop_iff, hopfNormalizedCyl, loopExpMean_cylSlice_mkSphereCylinder,
          Real.exp_zero]]
  rw [actionOne_eq_expMean_mul_actionThree, hmean 0, hproj, actionThree_cylSlice_hopfNormalizedCyl,
    vShapedFunction_exp] at heq
  nlinarith [Real.exp_pos (-2 * Real.pi), Real.pi_pos]

/-- Translating `hopfNormalizedCyl` by `hopfLiteralShift` does not belong to `ModuliSpaceOne`. -/
theorem translate_hopfLiteralShift_notMem_moduliSpaceOne :
    translateCylinder hopfNormalizedCyl hopfLiteralShift contDiff_hopfLiteralShift ∉
      ModuliSpaceOne stdSphereThreeContactForm stdSphereThreeAlmostComplexFamily := by
  rw [mem_moduliSpaceOne_iff]
  exact fun h ↦ not_isVShapedDelayGradientFlow_translate_hopfLiteralShift h.2

/-- Conversely, `-hopfLiteralShift` solves the sign-repaired ODE
$\partial_s \rho(s) = -\rho(s) - \mathcal{A}_3(v_{\mathrm{norm}}(s))$. -/
theorem hasDerivAt_neg_hopfLiteralShift_eq_neg_sub_actionThree (s : ℝ) :
    HasDerivAt (-hopfLiteralShift)
      (-((-hopfLiteralShift) s) -
        actionThree stdSphereThreeContactForm (cylSlice hopfNormalizedCyl s)) s := by
  have heq : (-hopfLiteralShift : ℝ → ℝ) = fun _ ↦ 2 * Real.pi := by
    ext; simp [hopfLiteralShift_apply]
  rw [heq, actionThree_cylSlice_hopfNormalizedCyl]; ring_nf; exact hasDerivAt_const s (Real.pi * 2)

/-- Translating `hopfNormalizedCyl` by `-hopfLiteralShift` equals `hopfStationaryCyl` and lies in
`ModuliSpaceOneBounded`. -/
theorem translate_neg_hopfLiteralShift_mem_moduliSpaceOneBounded :
    translateCylinder hopfNormalizedCyl (-hopfLiteralShift) contDiff_neg_hopfLiteralShift ∈
      ModuliSpaceOneBounded stdSphereThreeContactForm stdSphereThreeAlmostComplexFamily := by
  have heq : translateCylinder hopfNormalizedCyl (-hopfLiteralShift)
      contDiff_neg_hopfLiteralShift = hopfStationaryCyl := by
    refine ContMDiffMap.ext fun ⟨s, z⟩ ↦ ?_
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [translateCylinder_apply]
    refine Prod.ext (by simp only [hopfNormalizedCyl, hopfStationaryCyl, mkSphereCylinder_fst,
      Pi.neg_apply, hopfLiteralShift_apply]; ring) (Subtype.ext ?_)
    dsimp only [hopfNormalizedCyl, hopfStationaryCyl]
    rw [mkHopfOneCyl_snd_coe, mkHopfOneCyl_snd_coe]
  rw [heq]; exact hopfStationaryCyl_mem_moduliSpaceOneBounded

end VerticalShiftSignCounterexample

/-! ### 3. Counterexample to the Unflipped Radial Laplacian Lower Bound -/

section RadialLaplacianCounterexample

private lemma cylLaplacianR_heteroclinicDelayCyl_eq (s t : ℝ) :
    cylLaplacianR heteroclinicDelayCyl s t =
      deriv heteroclinicForcingTwo s -
        realLineDampedIntegral (deriv heteroclinicForcingTwo) s := by
  rw [cylLaplacianR_def]
  have hfst (u v : ℝ) :
      (heteroclinicDelayCyl (u, (v : AddCircle (1 : ℝ)))).1 = heteroclinicRadiusTwo u :=
    heteroclinicDelayCyl_fst (u, (v : AddCircle (1 : ℝ)))
  simp_rw [hfst, deriv_const, add_zero]
  have hd1 : (fun u ↦ deriv heteroclinicRadiusTwo u) =
      fun u ↦ heteroclinicForcingTwo u - heteroclinicRadiusTwo u :=
    funext fun u ↦ (hasDerivAt_heteroclinicRadiusTwo u).deriv
  have hd2 : HasDerivAt (fun u ↦ heteroclinicForcingTwo u - heteroclinicRadiusTwo u)
      (deriv heteroclinicForcingTwo s - deriv heteroclinicRadiusTwo s) s :=
    (hasDerivAt_heteroclinicForcingTwo s).differentiableAt.hasDerivAt.sub
      (hasDerivAt_heteroclinicRadiusTwo s).differentiableAt.hasDerivAt
  have hc1 : ContDiff ℝ 1 heteroclinicForcingTwo :=
    contDiff_heteroclinicForcingTwo.of_le (by simp)
  rw [hd1, hd2.deriv, funext heteroclinicRadiusTwo_def,
    deriv_realLineDampedIntegral_eq_of_monotone hc1 abs_heteroclinicForcingTwo_le
      monotone_heteroclinicForcingTwo s]

/-- At $(s, t) = (1/2, 0)$, the radial cylinder Laplacian of `heteroclinicDelayCyl` satisfies
$\Delta r(1/2, 0) < -1$. -/
theorem cylLaplacianR_heteroclinicDelayCyl_half_lt_neg_one :
    cylLaplacianR heteroclinicDelayCyl (1 / 2) 0 < -1 := by
  rw [cylLaplacianR_heteroclinicDelayCyl_eq]
  have hexp12 : (4096 : ℝ) < Real.exp (4 * Real.pi) := by
    have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have hpow : (2 : ℝ) ^ 12 < Real.exp 1 ^ 12 := pow_lt_pow_left₀ h2 (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at hpow
    rw [show (4096 : ℝ) = (2 : ℝ) ^ 12 by norm_num]
    exact lt_trans hpow (Real.exp_lt_exp.mpr (by push_cast; linarith [Real.pi_gt_three]))
  have hg'_half : deriv heteroclinicForcingTwo (1 / 2) < 1 / 8 := by
    rw [(hasDerivAt_heteroclinicForcingTwo (1 / 2)).deriv,
      show 8 * Real.pi * (1 / 2 : ℝ) = 4 * Real.pi by ring, div_lt_iff₀ (by positivity)]
    have hpi_sq : 32 * Real.pi ^ 2 < 512 := by nlinarith [Real.pi_gt_three, Real.pi_lt_four]
    nlinarith [Real.exp_pos (4 * Real.pi), sq_nonneg (Real.exp (4 * Real.pi))]
  have hint_gt : 4 / 3 < realLineDampedIntegral (deriv heteroclinicForcingTwo) (1 / 2) := by
    rw [realLineDampedIntegral_def]
    have hc1 : ContDiff ℝ 1 heteroclinicForcingTwo :=
      contDiff_heteroclinicForcingTwo.of_le (by simp)
    have hf'_cont : Continuous (deriv heteroclinicForcingTwo) := hc1.continuous_deriv_one
    have hf'_bd (u : ℝ) : |deriv heteroclinicForcingTwo u| ≤ 32 * Real.pi ^ 2 := by
      rw [abs_of_nonneg monotone_heteroclinicForcingTwo.deriv_nonneg,
        (hasDerivAt_heteroclinicForcingTwo u).deriv, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (Real.pi), Real.exp_pos (8 * Real.pi * u),
        sq_nonneg (Real.exp (8 * Real.pi * u))]
    have hint_Iic := integrableOn_realLineDampedIntegral hf'_cont hf'_bd (1 / 2)
    have hsub_int : ∫ u in Set.Ioc (0 : ℝ) (1 / 2),
          Real.exp (u - 1 / 2) * deriv heteroclinicForcingTwo u ≤
        ∫ u in Set.Iic (1 / 2 : ℝ),
          Real.exp (u - 1 / 2) * deriv heteroclinicForcingTwo u :=
      setIntegral_mono_set hint_Iic
        (Eventually.of_forall fun u ↦
          mul_nonneg (Real.exp_pos _).le monotone_heteroclinicForcingTwo.deriv_nonneg)
        (Eventually.of_forall fun u (hu : u ∈ Set.Ioc (0 : ℝ) (1 / 2)) ↦ hu.2)
    have hexp_inv : (1 / 3 : ℝ) < Real.exp (-1) := by
      rw [Real.exp_neg, lt_inv_comm₀ (by positivity) (Real.exp_pos 1)]
      linarith [Real.exp_one_lt_d9]
    have hlow_Ioc : ∫ u in Set.Ioc (0 : ℝ) (1 / 2),
          (1 / 3 : ℝ) * deriv heteroclinicForcingTwo u ≤
        ∫ u in Set.Ioc (0 : ℝ) (1 / 2),
          Real.exp (u - 1 / 2) * deriv heteroclinicForcingTwo u := by
      refine setIntegral_mono_on (hf'_cont.integrableOn_Ioc.const_mul (1 / 3))
        (hint_Iic.mono_set fun u hu ↦ hu.2) measurableSet_Ioc fun u hu ↦ ?_
      exact mul_le_mul_of_nonneg_right
        (le_trans hexp_inv.le (Real.exp_le_exp.mpr (by linarith [hu.1])))
        monotone_heteroclinicForcingTwo.deriv_nonneg
    have hftc : ∫ u in Set.Ioc (0 : ℝ) (1 / 2),
          (1 / 3 : ℝ) * deriv heteroclinicForcingTwo u =
        (1 / 3) * (heteroclinicForcingTwo (1 / 2) - heteroclinicForcingTwo 0) := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x _ ↦ (hasDerivAt_heteroclinicForcingTwo x).differentiableAt.hasDerivAt)
          (hf'_cont.intervalIntegrable _ _)]
    have hdiff_gt : 4 < heteroclinicForcingTwo (1 / 2) - heteroclinicForcingTwo 0 := by
      rw [heteroclinicForcingTwo_def, heteroclinicForcingTwo_def,
        show 8 * Real.pi * (1 / 2 : ℝ) = 4 * Real.pi by ring, mul_zero, Real.exp_zero,
        show 4 * Real.pi * 1 / (1 + 1) = 2 * Real.pi by ring,
        lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]
      nlinarith [Real.pi_gt_three, hexp12]
    linarith
  linarith

/-- On the non-constant heteroclinic delay gradient flow trajectory `heteroclinicDelayCyl`
connecting `constPointLoop` to `hopfCriticalLoop 2` on $\mathbb{R} \times S^3$, the radial
Laplacian at $(s, t) = (1/2, 0)$ lies strictly below
$-\frac{\mathcal{A}_1(\mathrm{constPointLoop}) - \mathcal{A}_1(\mathrm{hopfCriticalLoop}\,2)}
{1 - \mathcal{A}_1(\mathrm{hopfCriticalLoop}\,2)}$. -/
theorem cylLaplacianR_heteroclinicDelayCyl_lt_delay_lower_bound :
    cylLaplacianR heteroclinicDelayCyl (1 / 2) 0 <
      -(actionOne stdSphereThreeContactForm constPointLoop -
          actionOne stdSphereThreeContactForm (hopfCriticalLoop 2)) /
        (1 - actionOne stdSphereThreeContactForm (hopfCriticalLoop 2)) :=
  lt_trans cylLaplacianR_heteroclinicDelayCyl_half_lt_neg_one
    (deriv_cylTau_ge_heteroclinicDelayCyl (1 / 2)).2

end RadialLaplacianCounterexample

end Papers.arxiv_2206_06735
