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

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.CompactOpen
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition

/-!
# Three-Sphere Reeb Critical Points and Heteroclinic Delay Flow Witness

Explicit Reeb critical points and a non-constant heteroclinic delay gradient flow trajectory on
the symplectization $\mathbb{R} \times S^3$ of the closed three-sphere equipped with its standard
contact form $\alpha_{\mathrm{std}}$ and SFT-like almost complex structure $J_{\mathrm{std}}$,
instantiating Urs Frauenfelder's *V-shaped action functional with delay* (`arXiv:2206.06735v1`):

1. **Smooth coordinate constructors on $\mathbb{R} \times S^3$**: `mkSphereCylinder`,
   `isPerturbedCauchyRiemann_mkSphereCylinder`, and
   `hasFiniteEnergy_of_isVShapedDelayGradientFlow_of_bdd`.
2. **Explicit Hopf Reeb critical points**: `constPointLoop` and `hopfCriticalLoop k`
   ($k \in \mathbb{Z}$) with critical values $0$ and $1 - e^{2\pi k}$.
3. **Non-constant heteroclinic delay flow trajectory**: `heteroclinicDelayCyl` connecting
   `constPointLoop` as $s \to -\infty$ to `hopfCriticalLoop 2` as $s \to +\infty$ in
   `ModuliSpaceOneBounded`, jointly instantiating the delay derivative lower bound on a genuinely
   non-stationary trajectory.

## Main declarations

- `Papers.arxiv_2206_06735.stdSphereThreeAlmostComplexFamily`,
  `Papers.arxiv_2206_06735.constPointLoop`, `Papers.arxiv_2206_06735.hopfCriticalLoop`,
  `Papers.arxiv_2206_06735.isCriticalPoint_constPointLoop`,
  `Papers.arxiv_2206_06735.isCriticalPoint_hopfCriticalLoop`.
- `Papers.arxiv_2206_06735.heteroclinicForcingTwo`,
  `Papers.arxiv_2206_06735.heteroclinicRadiusTwo`,
  `Papers.arxiv_2206_06735.heteroclinicDelayCyl`,
  `Papers.arxiv_2206_06735.isVShapedDelayGradientFlow_heteroclinicDelayCyl`,
  `Papers.arxiv_2206_06735.tendsto_heteroclinicDelayCyl_atBot`,
  `Papers.arxiv_2206_06735.tendsto_heteroclinicDelayCyl_atTop`,
  `Papers.arxiv_2206_06735.heteroclinicDelayCyl_mem_moduliSpaceOneBounded`,
  `Papers.arxiv_2206_06735.heteroclinicDelayCyl_nonconstant`,
  `Papers.arxiv_2206_06735.deriv_cylTau_ge_heteroclinicDelayCyl`.

## Source correspondence

- `main.tex` (`arXiv:2206.06735v1`): Lemma 1 (`\label{l1}`,
  lines 86–96), Lemma 2 (`\label{l2}`, lines 121–127), and Theorem 3 (`\label{l3}`, lines 204–206).

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle ContactGeometry Filter MeasureTheory Metric Set TauCeti TauCeti.SmoothForm
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

namespace Papers.arxiv_2206_06735

attribute [local instance] ContactGeometry.fact_finrank_euclideanSpace_four

local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)
local notation "S³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
local notation "dι₃" => mvfderiv (𝓡 3)
  ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))

/-- The constant $S^1$-family of standard SFT-like almost complex structures on
$\mathbb{R} \times S^3$. -/
abbrev stdSphereThreeAlmostComplexFamily :
    ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod (𝓡 3)) (ℝ × S³) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤ :=
  ContMDiffAlmostComplexStructureFamily.const (IP := 𝓘(ℝ)) (P := AddCircle (1 : ℝ))
    (stdSphereThreeSFTAlmostComplex.toContMDiff ⊤)

/-! ### 1. Smooth Coordinate Constructors on `ℝ × S³` -/

section SphereHelpers

private lemma actionOne_eq_actionTheta_one (v : SymplectizationLoop (𝓡 3) S³) :
    actionOne stdSphereThreeContactForm v = actionTheta stdSphereThreeContactForm 1 v := by
  rw [actionOne_eq, actionTheta_def]; simp

private lemma contDiff_toLp4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ f₁ f₂ f₃ : E → ℝ} (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁)
    (h₂ : ContDiff ℝ ∞ f₂) (h₃ : ContDiff ℝ ∞ f₃) :
    ContDiff ℝ ∞ (fun x ↦ WithLp.toLp 2 ![f₀ x, f₁ x, f₂ x, f₃ x]) :=
  PiLp.contDiff_toLp.comp <| contDiff_pi.mpr fun i ↦ by fin_cases i; exacts [h₀, h₁, h₂, h₃]

private lemma hasDerivAt_toLp4 {f₀ f₁ f₂ f₃ : ℝ → ℝ} {d₀ d₁ d₂ d₃ t : ℝ}
    (h₀ : HasDerivAt f₀ d₀ t) (h₁ : HasDerivAt f₁ d₁ t)
    (h₂ : HasDerivAt f₂ d₂ t) (h₃ : HasDerivAt f₃ d₃ t) :
    HasDerivAt (fun u ↦ WithLp.toLp 2 ![f₀ u, f₁ u, f₂ u, f₃ u])
      (WithLp.toLp 2 ![d₀, d₁, d₂, d₃]) t := by
  let L : (Fin 4 → ℝ) →L[ℝ] ℝ⁴ := (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap
  have hpi : HasDerivAt (fun u ↦ ![f₀ u, f₁ u, f₂ u, f₃ u]) ![d₀, d₁, d₂, d₃] t :=
    hasDerivAt_pi.mpr fun i ↦ by fin_cases i; exacts [h₀, h₁, h₂, h₃]
  exact L.hasFDerivAt.comp_hasDerivAt t hpi

private lemma mem_sphere_toLp4 {a b c d : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) :
    (WithLp.toLp 2 ![a, b, c, d] : ℝ⁴) ∈ S³ := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin 4, ‖(WithLp.toLp 2 ![a, b, c, d] : ℝ⁴) i‖ ^ 2 = 1 := by
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
    linarith
  rw [hsum, Real.sqrt_one]

private lemma ext_symplectization_sphereThree {p : ℝ × S³}
    {v w : TangentSpace (𝓘(ℝ).prod (𝓡 3)) p}
    (h₁ : NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1 (Manifold.tangentSpaceProdEquiv p v).1 =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1 (Manifold.tangentSpaceProdEquiv p w).1)
    (h₂ : dι₃ p.2 (Manifold.tangentSpaceProdEquiv p v).2 =
      dι₃ p.2 (Manifold.tangentSpaceProdEquiv p w).2) :
    v = w :=
  (Manifold.tangentSpaceProdEquiv p).injective <|
    Prod.ext ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).injective h₁)
      (injective_mvfderiv_subtypeVal_sphere p.2 h₂)

private lemma curveVelocity_sphere_codRestrict {γ : ℝ → ℝ⁴} (hγ : ContDiff ℝ ∞ γ)
    (hsph : ∀ t, γ t ∈ S³) (t : ℝ) :
    dι₃ (Set.codRestrict γ S³ hsph t)
        (Manifold.curveVelocity (𝓡 3) (Set.codRestrict γ S³ hsph) t) =
      deriv γ t := by
  have hγS : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (Set.codRestrict γ S³ hsph) :=
    hγ.contMDiff.codRestrict_sphere hsph
  have hsub : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ⁴) ((↑) : S³ → ℝ⁴) (Set.codRestrict γ S³ hsph t) :=
    ((contMDiff_coe_sphere (m := ∞)) _).mdifferentiableAt (by simp)
  rw [mvfderiv_apply_eq_mfderiv_apply]
  have hmap := TauCeti.Manifold.curveVelocityWithin_map hsub uniqueDiffWithinAt_univ
    ((hγS t).mdifferentiableAt (by simp)).mdifferentiableWithinAt
  rw [TauCeti.Manifold.curveVelocityWithin_univ, TauCeti.Manifold.curveVelocityWithin_univ] at hmap
  rw [← hmap]
  exact TauCeti.Manifold.curveVelocity_eq_deriv

private lemma curveVelocity_prod_sphere {r : ℝ → ℝ} {γ : ℝ → ℝ⁴} (hr : ContDiff ℝ ∞ r)
    (hγ : ContDiff ℝ ∞ γ) (hsph : ∀ t, γ t ∈ S³) (t : ℝ) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) (r t)
        (Manifold.tangentSpaceProdEquiv (r t, Set.codRestrict γ S³ hsph t)
          (Manifold.curveVelocity (𝓘(ℝ).prod (𝓡 3))
            (fun u ↦ (r u, Set.codRestrict γ S³ hsph u)) t)).1 = deriv r t ∧
      dι₃ (Set.codRestrict γ S³ hsph t)
        (Manifold.tangentSpaceProdEquiv (r t, Set.codRestrict γ S³ hsph t)
          (Manifold.curveVelocity (𝓘(ℝ).prod (𝓡 3))
            (fun u ↦ (r u, Set.codRestrict γ S³ hsph u)) t)).2 = deriv γ t := by
  have hc : MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ).prod (𝓡 3))
      (fun u ↦ (r u, Set.codRestrict γ S³ hsph u)) t :=
    ((hr.contMDiff.prodMk (hγ.contMDiff.codRestrict_sphere hsph)) t).mdifferentiableAt (by simp)
  constructor
  · rw [Manifold.tangentSpaceProdEquiv_apply, Manifold.curveVelocity_apply,
      ← hc.mfderiv_fst_apply (1 : ℝ), ← Manifold.curveVelocity_apply,
      TauCeti.Manifold.curveVelocity_eq_deriv]; rfl
  · rw [Manifold.tangentSpaceProdEquiv_apply, Manifold.curveVelocity_apply,
      ← hc.mfderiv_snd_apply (1 : ℝ), ← Manifold.curveVelocity_apply]
    exact curveVelocity_sphere_codRestrict hγ hsph t

private def mkSphereLoop (r₀ : ℝ) (γ : ℝ → ℝ⁴) (hγ : ContDiff ℝ ∞ γ)
    (hsph : ∀ t, γ t ∈ S³) (hper : Function.Periodic γ 1) : SymplectizationLoop (𝓡 3) S³ :=
  let hperS : Function.Periodic (Set.codRestrict γ S³ hsph) 1 := fun t ↦ Subtype.ext (hper t)
  ⟨fun t ↦ (r₀, hperS.lift t), contMDiff_const.prodMk <|
    ((AddCircle.isLocalDiffeomorph_coe (1 : ℝ) ∞).contMDiff_comp_iff
      QuotientAddGroup.mk_surjective le_rfl).mp <| by
        rw [show hperS.lift ∘ ((↑) : ℝ → AddCircle (1 : ℝ)) = Set.codRestrict γ S³ hsph from
          funext hperS.lift_coe]
        exact hγ.contMDiff.codRestrict_sphere hsph⟩

private lemma mkSphereLoop_snd_coe (r₀ : ℝ) (γ : ℝ → ℝ⁴) (hγ : ContDiff ℝ ∞ γ)
    (hsph : ∀ t, γ t ∈ S³) (hper : Function.Periodic γ 1) (t : ℝ) :
    ((mkSphereLoop r₀ γ hγ hsph hper (t : AddCircle (1 : ℝ))).2 : ℝ⁴) = γ t := by
  let hperS : Function.Periodic (Set.codRestrict γ S³ hsph) 1 := fun u ↦ Subtype.ext (hper u)
  exact congrArg Subtype.val (hperS.lift_coe t)

private lemma isCriticalPoint_mkSphereLoop {r₀ : ℝ} {γ : ℝ → ℝ⁴} (hγ : ContDiff ℝ ∞ γ)
    (hsph : ∀ t, γ t ∈ S³) (hper : Function.Periodic γ 1)
    (hreeb : ∀ t, HasDerivAt γ (r₀ • stdFourComplexStructure (γ t)) t) (θ : ℝ) :
    IsCriticalPoint stdSphereThreeContactForm θ (mkSphereLoop r₀ γ hγ hsph hper) := by
  rw [isCriticalPoint_actionTheta_iff isContactForm_stdSphereThreeContactForm]
  refine ⟨r₀, fun _ ↦ rfl, fun t ↦ ?_⟩
  let hperS : Function.Periodic (Set.codRestrict γ S³ hsph) 1 := fun u ↦ Subtype.ext (hper u)
  have hfun : (fun u : ℝ ↦ (mkSphereLoop r₀ γ hγ hsph hper (u : AddCircle (1 : ℝ))).2) =
      Set.codRestrict γ S³ hsph := funext hperS.lift_coe
  have hpt := congrFun hfun t
  apply injective_mvfderiv_subtypeVal_sphere
  rw [map_smul, mvfderiv_reebVectorField_stdSphereThreeContactForm, mkSphereLoop_snd_coe]
  revert hpt; generalize (mkSphereLoop r₀ γ hγ hsph hper (t : AddCircle (1 : ℝ))).2 = q
  rw [hfun]; rintro rfl; rw [curveVelocity_sphere_codRestrict hγ hsph t, (hreeb t).deriv]

/-- Smooth symplectization cylinder on $\mathbb{R} \times S^3$ built from a smooth radial profile
$r : \mathbb{R} \to \mathbb{R}$ and a $1$-periodic ambient map $X : \mathbb{R} \times \mathbb{R}
\to \mathbb{R}^4$ taking values in $S^3$. -/
def mkSphereCylinder (r : ℝ → ℝ) (hr : ContDiff ℝ ∞ r) (X : ℝ × ℝ → ℝ⁴)
    (hX : ContDiff ℝ ∞ X) (hsph : ∀ p, X p ∈ S³) (hper : ∀ s t, X (s, t + 1) = X (s, t)) :
    SymplectizationCylinder (𝓡 3) S³ :=
  let XS : ℝ → ℝ → S³ := fun s t ↦ Set.codRestrict (fun u ↦ X (s, u)) S³ (fun u ↦ hsph (s, u)) t
  let hperS : ∀ s, Function.Periodic (XS s) 1 := fun s t ↦ Subtype.ext (hper s t)
  ⟨fun p ↦ (r p.1, (hperS p.1).lift p.2), (hr.contMDiff.comp contMDiff_fst).prodMk <|
    ((AddCircle.isLocalDiffeomorph_coe (1 : ℝ) ∞).contMDiff_comp_prodMap_iff
      QuotientAddGroup.mk_surjective le_rfl).mp <| by
        rw [show (fun p : ℝ × AddCircle (1 : ℝ) ↦ (hperS p.1).lift p.2) ∘
            Prod.map id ((↑) : ℝ → AddCircle (1 : ℝ)) = Set.codRestrict X S³ hsph from
          funext fun ⟨s, t⟩ ↦ (hperS s).lift_coe t]
        exact (hX.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)).codRestrict_sphere
          hsph⟩

@[simp, grind =]
theorem mkSphereCylinder_fst (r : ℝ → ℝ) (hr : ContDiff ℝ ∞ r) (X : ℝ × ℝ → ℝ⁴)
    (hX : ContDiff ℝ ∞ X) (hsph : ∀ p, X p ∈ S³) (hper : ∀ s t, X (s, t + 1) = X (s, t))
    (p : ℝ × AddCircle (1 : ℝ)) : (mkSphereCylinder r hr X hX hsph hper p).1 = r p.1 := (rfl)

/-- Ambient $S^3$-coordinate of `mkSphereCylinder`. -/
theorem mkSphereCylinder_snd_coe (r : ℝ → ℝ) (hr : ContDiff ℝ ∞ r) (X : ℝ × ℝ → ℝ⁴)
    (hX : ContDiff ℝ ∞ X) (hsph : ∀ p, X p ∈ S³) (hper : ∀ s t, X (s, t + 1) = X (s, t))
    (s t : ℝ) :
    ((mkSphereCylinder r hr X hX hsph hper (s, (t : AddCircle (1 : ℝ)))).2 : ℝ⁴) = X (s, t) := by
  let hperS : Function.Periodic
      (Set.codRestrict (fun u ↦ X (s, u)) S³ (fun u ↦ hsph (s, u))) 1 :=
    fun t' ↦ Subtype.ext (hper s t')
  exact congrArg Subtype.val (hperS.lift_coe t)

/-- Slicewise exponential mean of `mkSphereCylinder`. -/
theorem loopExpMean_cylSlice_mkSphereCylinder (r : ℝ → ℝ) (hr : ContDiff ℝ ∞ r)
    (X : ℝ × ℝ → ℝ⁴) (hX : ContDiff ℝ ∞ X) (hsph : ∀ p, X p ∈ S³)
    (hper : ∀ s t, X (s, t + 1) = X (s, t)) (s : ℝ) :
    loopExpMean (cylSlice (mkSphereCylinder r hr X hX hsph hper) s) = Real.exp (r s) := by
  simp [loopExpMean_def]

/-- Delay parameter `cylTau` of `mkSphereCylinder`. -/
theorem cylTau_mkSphereCylinder (r : ℝ → ℝ) (hr : ContDiff ℝ ∞ r) (X : ℝ × ℝ → ℝ⁴)
    (hX : ContDiff ℝ ∞ X) (hsph : ∀ p, X p ∈ S³) (hper : ∀ s t, X (s, t + 1) = X (s, t))
    (s : ℝ) : cylTau (mkSphereCylinder r hr X hX hsph hper) s = r s := by
  rw [cylTau_def, loopExpMean_cylSlice_mkSphereCylinder, Real.log_exp]

/-- Ambient $\mathbb{R}^4$-coordinate criterion for `IsPerturbedCauchyRiemann` on a cylinder
`mkSphereCylinder` in $\mathbb{R} \times S^3$. -/
theorem isPerturbedCauchyRiemann_mkSphereCylinder {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r)
    {X : ℝ × ℝ → ℝ⁴} (hX : ContDiff ℝ ∞ X) (hsph : ∀ p, X p ∈ S³)
    (hper : ∀ s t, X (s, t + 1) = X (s, t)) {τ : ℝ → ℝ}
    (h₁ : ∀ s t, deriv r s = inner ℝ (stdFourComplexStructure (X (s, t)))
      (deriv (fun u ↦ X (s, u)) t - τ s • stdFourComplexStructure (X (s, t))))
    (h₂ : ∀ s t, deriv (fun u ↦ X (u, t)) s + stdFourComplexStructure
      (deriv (fun u ↦ X (s, u)) t - τ s • stdFourComplexStructure (X (s, t))) +
      (deriv r s) • X (s, t) = 0) :
    IsPerturbedCauchyRiemann stdSphereThreeContactForm stdSphereThreeAlmostComplexFamily
      (fun s _ ↦ τ s) (mkSphereCylinder r hr X hX hsph hper) := by
  rw [isPerturbedCauchyRiemann_def]; intro s z
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective z
  set w := mkSphereCylinder r hr X hX hsph hper
  set p := w (s, (t : AddCircle (1 : ℝ)))
  rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_const stdSphereThreeSFTAlmostComplex]
  have hX_s : ContDiff ℝ ∞ (fun u ↦ X (u, t)) := hX.comp (contDiff_id.prodMk contDiff_const)
  have hX_t : ContDiff ℝ ∞ (fun u ↦ X (s, u)) := hX.comp (contDiff_const.prodMk contDiff_id)
  let hperS : ∀ s', Function.Periodic
      (Set.codRestrict (fun u ↦ X (s', u)) S³ (fun u ↦ hsph (s', u))) 1 :=
    fun s' t' ↦ Subtype.ext (hper s' t')
  have hcs : (fun u ↦ w (u, (t : AddCircle (1 : ℝ)))) =
      fun u ↦ (r u, Set.codRestrict (fun v ↦ X (v, t)) S³ (fun v ↦ hsph (v, t)) u) :=
    funext fun u ↦ Prod.ext rfl ((hperS u).lift_coe t)
  have hct : loopLift (cylSlice w s) =
      fun u ↦ (r s, Set.codRestrict (fun v ↦ X (s, v)) S³ (fun v ↦ hsph (s, v)) u) :=
    funext fun u ↦ by
      rw [loopLift_apply, cylSlice_apply]; exact Prod.ext rfl ((hperS s).lift_coe u)
  have hds : NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1
        (Manifold.tangentSpaceProdEquiv p (cylPartialS w s (t : AddCircle (1 : ℝ)))).1 =
          deriv r s ∧
      dι₃ p.2 (Manifold.tangentSpaceProdEquiv p (cylPartialS w s (t : AddCircle (1 : ℝ)))).2 =
        deriv (fun u ↦ X (u, t)) s := by
    have hpt : p = (r s, Set.codRestrict (fun v ↦ X (v, t)) S³ (fun v ↦ hsph (v, t)) s) :=
      congrFun hcs s
    rw [cylPartialS_eq_curveVelocity]
    revert hpt; generalize p = q; rw [hcs]; rintro rfl
    exact curveVelocity_prod_sphere hr hX_s (fun v ↦ hsph (v, t)) s
  have hdt : NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1
        (Manifold.tangentSpaceProdEquiv p (cylPartialT w s (t : AddCircle (1 : ℝ)))).1 = 0 ∧
      dι₃ p.2 (Manifold.tangentSpaceProdEquiv p (cylPartialT w s (t : AddCircle (1 : ℝ)))).2 =
        deriv (fun u ↦ X (s, u)) t := by
    have hpt : p = (r s, Set.codRestrict (fun v ↦ X (s, v)) S³ (fun v ↦ hsph (s, v)) t) := by
      have ht := congrFun hct t; rwa [loopLift_apply, cylSlice_apply] at ht
    rw [cylPartialT_eq_loopVelocity, loopVelocity_coe_eq_curveVelocity]
    revert hpt; generalize p = q; rw [hct]; rintro rfl
    simpa using curveVelocity_prod_sphere contDiff_const hX_t (fun v ↦ hsph (s, v)) t
  have hp2 : (p.2 : ℝ⁴) = X (s, t) := mkSphereCylinder_snd_coe r hr X hX hsph hper s t
  set η := cylPartialT w s (t : AddCircle (1 : ℝ)) -
    τ s • symplectizationReebField stdSphereThreeContactForm p
  have hη_fst : NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1
      (Manifold.tangentSpaceProdEquiv p η).1 = 0 := by
    simp only [η, map_sub, map_smul, Prod.fst_sub, Prod.smul_fst,
      tangentSpaceProdEquiv_symplectizationReebField, smul_zero, sub_zero, hdt.1]
  have hη_snd : dι₃ p.2 (Manifold.tangentSpaceProdEquiv p η).2 =
      deriv (fun u ↦ X (s, u)) t - τ s • stdFourComplexStructure (X (s, t)) := by
    simp only [η, map_sub, map_smul, Prod.snd_sub, Prod.smul_snd,
      tangentSpaceProdEquiv_symplectizationReebField, hdt.2,
      mvfderiv_reebVectorField_stdSphereThreeContactForm, hp2]
  have hαη : stdSphereThreeContactForm.1 p.2 ![(Manifold.tangentSpaceProdEquiv p η).2] =
      deriv r s := by rw [stdSphereThreeContactForm_apply, hη_snd, hp2, ← h₁ s t]
  refine ext_symplectization_sphereThree ?_ ?_
  · simp only [map_add, map_zero, Prod.fst_add, Prod.fst_zero, hds.1,
      stdSphereThreeSFTAlmostComplex_fst, hαη, add_neg_cancel]
  · simp only [map_add, map_zero, Prod.snd_add, Prod.snd_zero, hds.2,
      mvfderiv_coe_snd_stdSphereThreeSFTAlmostComplex, hη_snd, hαη, hη_fst, zero_smul, add_zero,
      hp2, ← add_assoc, h₂ s t]

/-- Uniformly bounded delay action along a solution of `IsVShapedDelayGradientFlow` on
$\mathbb{R} \times S^3$ implies finite total gradient energy. -/
theorem hasFiniteEnergy_of_isVShapedDelayGradientFlow_of_bdd
    {w : SymplectizationCylinder (𝓡 3) S³}
    (hw : IsVShapedDelayGradientFlow stdSphereThreeContactForm stdSphereThreeAlmostComplexFamily w)
    {M : ℝ} (hbd : ∀ s, |actionOne stdSphereThreeContactForm (cylSlice w s)| ≤ M) :
    HasFiniteEnergy stdSphereThreeContactForm stdSphereThreeAlmostComplexFamily w := by
  rw [hasFiniteEnergy_iff]
  have hα := isContactForm_stdSphereThreeContactForm
  have hJ := isSFTLikeAlmostComplexFamily_const_stdSphereThreeSFTAlmostComplex
  refine integrable_of_intervalIntegral_norm_bounded (2 * M)
    (fun n : ℕ ↦ (continuous_sliceEnergy _ _ w).integrableOn_Ioc)
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    tendsto_natCast_atTop_atTop (Eventually.of_forall fun n ↦ ?_)
  dsimp only [Function.comp_apply]
  have heq : ∫ s in (-(n : ℝ))..(n : ℝ),
        ‖sliceEnergy stdSphereThreeContactForm stdSphereThreeAlmostComplexFamily w s‖ =
      ∫ s in (-(n : ℝ))..(n : ℝ),
        sliceEnergy stdSphereThreeContactForm stdSphereThreeAlmostComplexFamily w s :=
    intervalIntegral.integral_congr fun s _ ↦
      Real.norm_of_nonneg (sliceEnergy_nonneg hα hJ w s)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_actionOne_cylSlice_of_isVShapedDelayGradientFlow hα hJ hw s)
    ((continuous_sliceEnergy _ _ w).neg.intervalIntegrable (-(n : ℝ)) (n : ℝ))
  rw [intervalIntegral.integral_neg] at hint; rw [heq]
  linarith [(abs_le.mp (hbd (n : ℝ))).1, (abs_le.mp (hbd (-(n : ℝ)))).2]

end SphereHelpers

/-! ### 2. Explicit Hopf Reeb Critical Points on `ℝ × S³` -/

section HopfCriticalPoints

/-- The constant symplectization loop at $(0, (1, 0, 0, 0)) \in \mathbb{R} \times S^3$. -/
def constPointLoop : SymplectizationLoop (𝓡 3) S³ :=
  mkSphereLoop 0 (fun _ ↦ WithLp.toLp 2 ![1, 0, 0, 0]) contDiff_const
    (fun _ ↦ mem_sphere_toLp4 (by norm_num)) (fun _ ↦ rfl)

@[simp, grind =]
theorem constPointLoop_fst (t : AddCircle (1 : ℝ)) : (constPointLoop t).1 = 0 := (rfl)

@[simp]
theorem constPointLoop_snd_coe (t : ℝ) :
    ((constPointLoop (t : AddCircle (1 : ℝ))).2 : ℝ⁴) = WithLp.toLp 2 ![1, 0, 0, 0] :=
  mkSphereLoop_snd_coe 0 (fun _ ↦ WithLp.toLp 2 ![1, 0, 0, 0]) contDiff_const
    (fun _ ↦ mem_sphere_toLp4 (by norm_num)) (fun _ ↦ rfl) t

/-- `constPointLoop` is a critical point of $\mathcal{A}_\theta$ for every $\theta \in \mathbb{R}$.
-/
theorem isCriticalPoint_constPointLoop (θ : ℝ) :
    IsCriticalPoint stdSphereThreeContactForm θ constPointLoop :=
  isCriticalPoint_mkSphereLoop contDiff_const (fun _ ↦ mem_sphere_toLp4 (by norm_num))
    (fun _ ↦ rfl) (fun t ↦ by rw [zero_smul]; exact hasDerivAt_const t _) θ

/-- `constPointLoop` has critical value $\mathcal{A}_\theta(\mathrm{constPointLoop}) = 0$. -/
@[simp, grind =]
theorem actionTheta_constPointLoop (θ : ℝ) :
    actionTheta stdSphereThreeContactForm θ constPointLoop = 0 := by
  rw [actionTheta_eq_of_isCriticalPoint isContactForm_stdSphereThreeContactForm
    (isCriticalPoint_constPointLoop θ), constPointLoop_fst, Real.exp_zero, sub_self]

/-- `constPointLoop` has delay action $\mathcal{A}_1(\mathrm{constPointLoop}) = 0$. -/
@[simp, grind =]
theorem actionOne_constPointLoop : actionOne stdSphereThreeContactForm constPointLoop = 0 := by
  rw [actionOne_eq_actionTheta_one, actionTheta_constPointLoop]

/-- Ambient $k$-fold Hopf circle $t \mapsto (0, 0, \cos(2\pi k t), \sin(2\pi k t))$ in
$\mathbb{R}^4$. -/
def hopfAmb (k : ℤ) (t : ℝ) : ℝ⁴ :=
  WithLp.toLp 2 ![0, 0, Real.cos (2 * Real.pi * k * t), Real.sin (2 * Real.pi * k * t)]

/-- Pointwise coordinate expansion of `hopfAmb`. -/
theorem hopfAmb_def (k : ℤ) (t : ℝ) :
    hopfAmb k t =
      WithLp.toLp 2 ![0, 0, Real.cos (2 * Real.pi * k * t), Real.sin (2 * Real.pi * k * t)] :=
  (rfl)

/-- Smoothness of `hopfAmb k`. -/
theorem contDiff_hopfAmb (k : ℤ) : ContDiff ℝ ∞ (hopfAmb k) :=
  contDiff_toLp4 contDiff_const contDiff_const
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

/-- `hopfAmb k` takes values in the unit sphere $S^3$. -/
theorem mem_sphere_hopfAmb (k : ℤ) (t : ℝ) : hopfAmb k t ∈ S³ :=
  mem_sphere_toLp4 (by linarith [Real.cos_sq_add_sin_sq (2 * Real.pi * k * t)])

/-- `hopfAmb k` is $1$-periodic. -/
theorem periodic_hopfAmb (k : ℤ) : Function.Periodic (hopfAmb k) 1 := fun t ↦ by
  have harg : 2 * Real.pi * (k : ℝ) * (t + 1) = 2 * Real.pi * k * t + k * (2 * Real.pi) := by ring
  simp only [hopfAmb, harg, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- `hopfAmb k` solves the ambient Reeb ODE $\dot{\gamma}(t) = 2\pi k J_0(\gamma(t))$. -/
theorem hasDerivAt_hopfAmb (k : ℤ) (t : ℝ) :
    HasDerivAt (hopfAmb k)
      ((2 * Real.pi * (k : ℝ)) • stdFourComplexStructure (hopfAmb k t)) t := by
  have hlin : HasDerivAt (fun u : ℝ ↦ 2 * Real.pi * (k : ℝ) * u) (2 * Real.pi * (k : ℝ)) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * (k : ℝ))
  refine (hasDerivAt_toLp4 (hasDerivAt_const t 0) (hasDerivAt_const t 0)
    hlin.cos hlin.sin).congr_deriv ?_
  ext i; fin_cases i <;> simp [hopfAmb, stdFourComplexStructure_apply] <;> ring

/-- The $k$-fold Hopf Reeb critical loop $t \mapsto (2\pi k, (0, 0, \cos(2\pi k t),
\sin(2\pi k t)))$ in $\mathbb{R} \times S^3$ for $k \in \mathbb{Z}$. -/
def hopfCriticalLoop (k : ℤ) : SymplectizationLoop (𝓡 3) S³ :=
  mkSphereLoop (2 * Real.pi * k) (hopfAmb k) (contDiff_hopfAmb k) (mem_sphere_hopfAmb k)
    (periodic_hopfAmb k)

@[simp, grind =]
theorem hopfCriticalLoop_fst (k : ℤ) (t : AddCircle (1 : ℝ)) :
    (hopfCriticalLoop k t).1 = 2 * Real.pi * k := (rfl)

@[simp]
theorem hopfCriticalLoop_snd_coe (k : ℤ) (t : ℝ) :
    ((hopfCriticalLoop k (t : AddCircle (1 : ℝ))).2 : ℝ⁴) =
      WithLp.toLp 2 ![0, 0, Real.cos (2 * Real.pi * k * t), Real.sin (2 * Real.pi * k * t)] :=
  mkSphereLoop_snd_coe (2 * Real.pi * k) (hopfAmb k) (contDiff_hopfAmb k) (mem_sphere_hopfAmb k)
    (periodic_hopfAmb k) t

/-- Every `hopfCriticalLoop k` ($k \in \mathbb{Z}$) is a critical point of $\mathcal{A}_\theta$. -/
theorem isCriticalPoint_hopfCriticalLoop (k : ℤ) (θ : ℝ) :
    IsCriticalPoint stdSphereThreeContactForm θ (hopfCriticalLoop k) :=
  isCriticalPoint_mkSphereLoop (contDiff_hopfAmb k) (mem_sphere_hopfAmb k) (periodic_hopfAmb k)
    (hasDerivAt_hopfAmb k) θ

/-- Critical value $\mathcal{A}_\theta(\mathrm{hopfCriticalLoop}\,k) = 1 - e^{2\pi k}$. -/
@[simp, grind =]
theorem actionTheta_hopfCriticalLoop (k : ℤ) (θ : ℝ) :
    actionTheta stdSphereThreeContactForm θ (hopfCriticalLoop k) =
      1 - Real.exp (2 * Real.pi * k) := by
  rw [actionTheta_eq_of_isCriticalPoint isContactForm_stdSphereThreeContactForm
    (isCriticalPoint_hopfCriticalLoop k θ), hopfCriticalLoop_fst]

/-- Critical delay action $\mathcal{A}_1(\mathrm{hopfCriticalLoop}\,k) = 1 - e^{2\pi k}$. -/
@[simp, grind =]
theorem actionOne_hopfCriticalLoop (k : ℤ) :
    actionOne stdSphereThreeContactForm (hopfCriticalLoop k) = 1 - Real.exp (2 * Real.pi * k) := by
  rw [actionOne_eq_actionTheta_one, actionTheta_hopfCriticalLoop]

end HopfCriticalPoints

/-! ### 3. Non-Constant Heteroclinic Delay Flow Witness on `ℝ × S³` -/

section HeteroclinicDelayFlowWitness

/-- The monotone forcing profile $g_2(s) = \frac{4\pi e^{8\pi s}}{1 + e^{8\pi s}}$ driving the
$k = 2$ heteroclinic delay radius on $\mathbb{R} \times S^3$. -/
def heteroclinicForcingTwo (s : ℝ) : ℝ :=
  4 * Real.pi * Real.exp (8 * Real.pi * s) / (1 + Real.exp (8 * Real.pi * s))

/-- Explicit rational-exponential formula for `heteroclinicForcingTwo`. -/
theorem heteroclinicForcingTwo_def (s : ℝ) :
    heteroclinicForcingTwo s =
      4 * Real.pi * Real.exp (8 * Real.pi * s) / (1 + Real.exp (8 * Real.pi * s)) := (rfl)

/-- Smoothness of `heteroclinicForcingTwo`. -/
theorem contDiff_heteroclinicForcingTwo : ContDiff ℝ ∞ heteroclinicForcingTwo :=
  (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).div
    (contDiff_const.add (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))
    fun _ ↦ by positivity

private lemma heteroclinicForcingTwo_nonneg (s : ℝ) : 0 ≤ heteroclinicForcingTwo s := by
  rw [heteroclinicForcingTwo_def]; positivity

private lemma heteroclinicForcingTwo_le (s : ℝ) : heteroclinicForcingTwo s ≤ 4 * Real.pi := by
  rw [heteroclinicForcingTwo_def, div_le_iff₀ (by positivity)]
  nlinarith [Real.pi_pos, Real.exp_pos (8 * Real.pi * s)]

/-- Uniform bound $|g_2(s)| \le 4\pi$ on `heteroclinicForcingTwo`. -/
theorem abs_heteroclinicForcingTwo_le (s : ℝ) : |heteroclinicForcingTwo s| ≤ 4 * Real.pi := by
  rw [abs_of_nonneg (heteroclinicForcingTwo_nonneg s)]; exact heteroclinicForcingTwo_le s

/-- Explicit derivative formula $g_2'(s) = \frac{32\pi^2 e^{8\pi s}}{(1 + e^{8\pi s})^2}$. -/
theorem hasDerivAt_heteroclinicForcingTwo (s : ℝ) :
    HasDerivAt heteroclinicForcingTwo
      (32 * Real.pi ^ 2 * Real.exp (8 * Real.pi * s) / (1 + Real.exp (8 * Real.pi * s)) ^ 2) s := by
  have heq : heteroclinicForcingTwo =
      fun u ↦ 4 * Real.pi - 4 * Real.pi * (1 + Real.exp (8 * Real.pi * u))⁻¹ := by
    ext u; rw [heteroclinicForcingTwo_def]
    field_simp [(by positivity : 1 + Real.exp (8 * Real.pi * u) ≠ 0)]; ring
  rw [heq]
  have hlin : HasDerivAt (fun u : ℝ ↦ 8 * Real.pi * u) (8 * Real.pi) s := by
    simpa using (hasDerivAt_id s).const_mul (8 * Real.pi)
  have hexp : HasDerivAt (fun u : ℝ ↦ 1 + Real.exp (8 * Real.pi * u))
      (8 * Real.pi * Real.exp (8 * Real.pi * s)) s :=
    (hlin.exp.const_add 1).congr_deriv (by ring)
  refine ((hexp.inv (by positivity)).const_mul (4 * Real.pi)).const_sub (4 * Real.pi)
    |>.congr_deriv ?_
  field_simp [(by positivity : (1 + Real.exp (8 * Real.pi * s)) ≠ 0)]; ring

/-- `heteroclinicForcingTwo` is monotone on $\mathbb{R}$. -/
theorem monotone_heteroclinicForcingTwo : Monotone heteroclinicForcingTwo :=
  monotone_of_deriv_nonneg (fun s ↦ (hasDerivAt_heteroclinicForcingTwo s).differentiableAt)
    fun s ↦ by rw [(hasDerivAt_heteroclinicForcingTwo s).deriv]; positivity

/-- The causal convolution radius $r_2(s) = \int_{-\infty}^s e^{u - s} g_2(u)\,du$ solving
$r_2'(s) + r_2(s) = g_2(s)$. -/
def heteroclinicRadiusTwo (s : ℝ) : ℝ := realLineDampedIntegral heteroclinicForcingTwo s

/-- Representation of `heteroclinicRadiusTwo` via `realLineDampedIntegral`. -/
theorem heteroclinicRadiusTwo_def (s : ℝ) :
    heteroclinicRadiusTwo s = realLineDampedIntegral heteroclinicForcingTwo s := (rfl)

private lemma contDiff_heteroclinicRadiusTwo : ContDiff ℝ ∞ heteroclinicRadiusTwo :=
  contDiff_realLineDampedIntegral contDiff_heteroclinicForcingTwo abs_heteroclinicForcingTwo_le

private lemma heteroclinicRadiusTwo_nonneg (s : ℝ) : 0 ≤ heteroclinicRadiusTwo s := by
  rw [← realLineDampedIntegral_const 0 s, heteroclinicRadiusTwo_def]
  exact realLineDampedIntegral_mono continuous_const contDiff_heteroclinicForcingTwo.continuous
    (Mf := 0) (fun _ ↦ by simp) abs_heteroclinicForcingTwo_le heteroclinicForcingTwo_nonneg s

/-- `heteroclinicRadiusTwo` satisfies the causal ODE $r_2'(s) = g_2(s) - r_2(s)$. -/
theorem hasDerivAt_heteroclinicRadiusTwo (s : ℝ) :
    HasDerivAt heteroclinicRadiusTwo (heteroclinicForcingTwo s - heteroclinicRadiusTwo s) s :=
  hasDerivAt_realLineDampedIntegral contDiff_heteroclinicForcingTwo.continuous
    abs_heteroclinicForcingTwo_le s

private lemma tendsto_heteroclinicRadiusTwo_atBot : Tendsto heteroclinicRadiusTwo atBot (𝓝 0) := by
  have hg_bot : Tendsto heteroclinicForcingTwo atBot (𝓝 0) := by
    have hexp : Tendsto (fun s : ℝ ↦ Real.exp (8 * Real.pi * s)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((Filter.tendsto_const_mul_atBot_of_pos (by positivity)).mpr tendsto_id)
    have hnum : Tendsto (fun s : ℝ ↦ 4 * Real.pi * Real.exp (8 * Real.pi * s)) atBot (𝓝 0) := by
      simpa using hexp.const_mul (4 * Real.pi)
    have hden : Tendsto (fun s : ℝ ↦ 1 + Real.exp (8 * Real.pi * s)) atBot (𝓝 1) := by
      simpa using tendsto_const_nhds.add hexp
    have hdiv : Tendsto ((fun s ↦ 4 * Real.pi * Real.exp (8 * Real.pi * s)) /
        (fun s ↦ 1 + Real.exp (8 * Real.pi * s))) atBot (𝓝 0) := by
      simpa using hnum.div hden one_ne_zero
    exact hdiv.congr fun s ↦ by simp [heteroclinicForcingTwo_def]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg_bot
    heteroclinicRadiusTwo_nonneg fun s ↦ ?_
  have hc1 : ContDiff ℝ 1 heteroclinicForcingTwo := contDiff_heteroclinicForcingTwo.of_le (by simp)
  rw [heteroclinicRadiusTwo_def,
    realLineDampedIntegral_eq_sub_realLineDampedIntegral_deriv_of_monotone hc1
      abs_heteroclinicForcingTwo_le monotone_heteroclinicForcingTwo s]
  have hnonneg : 0 ≤ realLineDampedIntegral (deriv heteroclinicForcingTwo) s := by
    rw [realLineDampedIntegral_def]
    exact integral_nonneg fun _ ↦
      mul_nonneg (Real.exp_pos _).le monotone_heteroclinicForcingTwo.deriv_nonneg
  linarith

private lemma tendsto_heteroclinicRadiusTwo_atTop :
    Tendsto heteroclinicRadiusTwo atTop (𝓝 (4 * Real.pi)) := by
  rw [show heteroclinicRadiusTwo = fun s ↦
      ∫ t in Set.Ici (0 : ℝ), Real.exp (-t) * heteroclinicForcingTwo (s - t) from
    funext fun s ↦ realLineDampedIntegral_eq_integral_Ici heteroclinicForcingTwo s]
  rw [show 4 * Real.pi = ∫ t in Set.Ici (0 : ℝ), Real.exp (-t) * (4 * Real.pi) by
    rw [← realLineDampedIntegral_eq_integral_Ici (fun _ ↦ 4 * Real.pi) 0,
      realLineDampedIntegral_const]]
  have hbound :
      Integrable (fun t : ℝ ↦ 4 * Real.pi * Real.exp (-t)) (volume.restrict (Set.Ici 0)) :=
    ((integrableOn_exp_neg_Ioi (0 : ℝ)).congr_set_ae
      (Ioi_ae_eq_Ici (μ := (volume : Measure ℝ)) (a := (0 : ℝ))).symm).const_mul (4 * Real.pi)
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ 4 * Real.pi * Real.exp (-t))
    (Eventually.of_forall fun _ ↦ (((Real.continuous_exp.comp continuous_neg).mul
      (contDiff_heteroclinicForcingTwo.continuous.comp
        (continuous_const.sub continuous_id))).aestronglyMeasurable))
    (Eventually.of_forall fun _ ↦ ?_) hbound ?_
  · filter_upwards with t
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_heteroclinicForcingTwo_le _) (Real.exp_pos _).le
  · filter_upwards with t; refine tendsto_const_nhds.mul ?_
    have heq_f : (fun s : ℝ ↦ heteroclinicForcingTwo (s - t)) =
        fun s ↦ 4 * Real.pi / (Real.exp (-(8 * Real.pi * (s - t))) + 1) := by
      ext s; rw [heteroclinicForcingTwo_def, Real.exp_neg]
      field_simp [(Real.exp_pos (8 * Real.pi * (s - t))).ne']
    rw [heq_f]
    have harg : Tendsto (fun s : ℝ ↦ -(8 * Real.pi * (s - t))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp ((Filter.tendsto_const_mul_atTop_of_pos (by positivity)).mpr
        (tendsto_atTop_add_const_right _ _ tendsto_id))
    have hexp0 : Tendsto (fun s : ℝ ↦ Real.exp (-(8 * Real.pi * (s - t))) + 1) atTop (𝓝 1) := by
      simpa using (Real.tendsto_exp_atBot.comp harg).add tendsto_const_nhds
    have hdiv : Tendsto ((fun _ : ℝ ↦ 4 * Real.pi) /
        (fun s ↦ Real.exp (-(8 * Real.pi * (s - t))) + 1)) atTop (𝓝 (4 * Real.pi)) := by
      simpa using tendsto_const_nhds.div hexp0 one_ne_zero
    exact hdiv.congr fun _ ↦ by simp

private def heteroclinicAngle (s : ℝ) : ℝ := Real.arctan (Real.exp (4 * Real.pi * s))

private lemma contDiff_heteroclinicAngle : ContDiff ℝ ∞ heteroclinicAngle :=
  Real.contDiff_arctan.comp (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

private lemma exp_four_pi_sq (s : ℝ) :
    Real.exp (4 * Real.pi * s) ^ 2 = Real.exp (8 * Real.pi * s) := by
  rw [sq, ← Real.exp_add]; ring_nf

private lemma cos_heteroclinicAngle (s : ℝ) :
    Real.cos (heteroclinicAngle s) = 1 / Real.sqrt (1 + Real.exp (8 * Real.pi * s)) := by
  rw [heteroclinicAngle, Real.cos_arctan, exp_four_pi_sq]

private lemma sin_heteroclinicAngle (s : ℝ) :
    Real.sin (heteroclinicAngle s) =
      Real.exp (4 * Real.pi * s) / Real.sqrt (1 + Real.exp (8 * Real.pi * s)) := by
  rw [heteroclinicAngle, Real.sin_arctan, exp_four_pi_sq]

private lemma hasDerivAt_heteroclinicAngle (s : ℝ) :
    HasDerivAt heteroclinicAngle
      ((1 / (1 + Real.exp (8 * Real.pi * s))) * (4 * Real.pi * Real.exp (4 * Real.pi * s))) s := by
  have hlin : HasDerivAt (fun u : ℝ ↦ 4 * Real.pi * u) (4 * Real.pi) s := by
    simpa using (hasDerivAt_id s).const_mul (4 * Real.pi)
  exact hlin.exp.arctan.congr_deriv (by rw [exp_four_pi_sq]; ring)

private lemma hasDerivAt_cos_heteroclinicAngle (s : ℝ) :
    HasDerivAt (fun u ↦ Real.cos (heteroclinicAngle u))
      (-heteroclinicForcingTwo s * Real.cos (heteroclinicAngle s)) s := by
  refine (hasDerivAt_heteroclinicAngle s).cos.congr_deriv ?_
  rw [cos_heteroclinicAngle, sin_heteroclinicAngle, heteroclinicForcingTwo_def, ← exp_four_pi_sq]
  have hpos : 0 < 1 + Real.exp (4 * Real.pi * s) ^ 2 := by positivity
  field_simp [hpos.ne', (Real.sqrt_pos.mpr hpos).ne']

private lemma hasDerivAt_sin_heteroclinicAngle (s : ℝ) :
    HasDerivAt (fun u ↦ Real.sin (heteroclinicAngle u))
      ((4 * Real.pi - heteroclinicForcingTwo s) * Real.sin (heteroclinicAngle s)) s := by
  refine (hasDerivAt_heteroclinicAngle s).sin.congr_deriv ?_
  rw [cos_heteroclinicAngle, sin_heteroclinicAngle, heteroclinicForcingTwo_def, ← exp_four_pi_sq]
  have hpos : 0 < 1 + Real.exp (4 * Real.pi * s) ^ 2 := by positivity
  field_simp [hpos.ne', (Real.sqrt_pos.mpr hpos).ne']; ring

private def hopfInterpAmb (θ t : ℝ) : ℝ⁴ :=
  WithLp.toLp 2 ![Real.cos θ, 0, Real.sin θ * Real.cos (4 * Real.pi * t),
    Real.sin θ * Real.sin (4 * Real.pi * t)]

private lemma mem_sphere_hopfInterpAmb (θ t : ℝ) : hopfInterpAmb θ t ∈ S³ := by
  refine mem_sphere_toLp4 ?_
  have h1 := Real.cos_sq_add_sin_sq θ; have h2 := Real.cos_sq_add_sin_sq (4 * Real.pi * t)
  linear_combination h1 + Real.sin θ ^ 2 * h2

private lemma periodic_hopfInterpAmb (θ t : ℝ) : hopfInterpAmb θ (t + 1) = hopfInterpAmb θ t := by
  have harg : 4 * Real.pi * (t + 1) = 4 * Real.pi * t + (2 : ℤ) * (2 * Real.pi) := by
    push_cast; ring
  simp only [hopfInterpAmb, harg, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

private lemma hasDerivAt_hopfInterpAmb_t (θ t : ℝ) :
    HasDerivAt (hopfInterpAmb θ)
      (WithLp.toLp 2 ![0, 0, -4 * Real.pi * Real.sin θ * Real.sin (4 * Real.pi * t),
        4 * Real.pi * Real.sin θ * Real.cos (4 * Real.pi * t)]) t := by
  have hlin : HasDerivAt (fun u : ℝ ↦ 4 * Real.pi * u) (4 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (4 * Real.pi)
  exact hasDerivAt_toLp4 (hasDerivAt_const t _) (hasDerivAt_const t 0)
    ((hlin.cos.const_mul (Real.sin θ)).congr_deriv (by ring))
    ((hlin.sin.const_mul (Real.sin θ)).congr_deriv (by ring))

private abbrev heteroclinicSphereAmb (p : ℝ × ℝ) : ℝ⁴ := hopfInterpAmb (heteroclinicAngle p.1) p.2

private lemma contDiff_heteroclinicSphereAmb : ContDiff ℝ ∞ heteroclinicSphereAmb :=
  contDiff_toLp4 (Real.contDiff_cos.comp (contDiff_heteroclinicAngle.comp contDiff_fst))
    contDiff_const
    ((Real.contDiff_sin.comp (contDiff_heteroclinicAngle.comp contDiff_fst)).mul
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)))
    ((Real.contDiff_sin.comp (contDiff_heteroclinicAngle.comp contDiff_fst)).mul
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)))

private lemma mem_sphere_heteroclinicSphereAmb (p : ℝ × ℝ) : heteroclinicSphereAmb p ∈ S³ :=
  mem_sphere_hopfInterpAmb _ _

private lemma periodic_heteroclinicSphereAmb (s t : ℝ) :
    heteroclinicSphereAmb (s, t + 1) = heteroclinicSphereAmb (s, t) :=
  periodic_hopfInterpAmb _ _

/-- The explicit non-constant heteroclinic delay gradient flow cylinder
$w_2(s, [t]) = (r_2(s), \frac{1}{\sqrt{1 + e^{8\pi s}}}(1, 0, e^{4\pi s}\cos 4\pi t,
e^{4\pi s}\sin 4\pi t))$ on $\mathbb{R} \times S^3$. -/
def heteroclinicDelayCyl : SymplectizationCylinder (𝓡 3) S³ :=
  mkSphereCylinder heteroclinicRadiusTwo contDiff_heteroclinicRadiusTwo heteroclinicSphereAmb
    contDiff_heteroclinicSphereAmb mem_sphere_heteroclinicSphereAmb periodic_heteroclinicSphereAmb

@[simp, grind =]
theorem heteroclinicDelayCyl_fst (p : ℝ × AddCircle (1 : ℝ)) :
    (heteroclinicDelayCyl p).1 = heteroclinicRadiusTwo p.1 := (rfl)

@[simp]
theorem heteroclinicDelayCyl_snd_coe (s t : ℝ) :
    ((heteroclinicDelayCyl (s, (t : AddCircle (1 : ℝ)))).2 : ℝ⁴) =
      WithLp.toLp 2
        ![1 / Real.sqrt (1 + Real.exp (8 * Real.pi * s)), 0,
          (Real.exp (4 * Real.pi * s) / Real.sqrt (1 + Real.exp (8 * Real.pi * s))) *
            Real.cos (4 * Real.pi * t),
          (Real.exp (4 * Real.pi * s) / Real.sqrt (1 + Real.exp (8 * Real.pi * s))) *
            Real.sin (4 * Real.pi * t)] := by
  rw [heteroclinicDelayCyl, mkSphereCylinder_snd_coe]
  simp only [heteroclinicSphereAmb, hopfInterpAmb, cos_heteroclinicAngle, sin_heteroclinicAngle]

/-- Delay parameter of `heteroclinicDelayCyl`: $\tau(w_2)(s) = r_2(s)$. -/
@[simp, grind =]
theorem cylTau_heteroclinicDelayCyl (s : ℝ) :
    cylTau heteroclinicDelayCyl s = heteroclinicRadiusTwo s :=
  cylTau_mkSphereCylinder _ _ _ _ _ _ s

/-- `heteroclinicDelayCyl` solves the V-shaped delay gradient flow equation on
$\mathbb{R} \times S^3$. -/
theorem isVShapedDelayGradientFlow_heteroclinicDelayCyl :
    IsVShapedDelayGradientFlow stdSphereThreeContactForm stdSphereThreeAlmostComplexFamily
      heteroclinicDelayCyl := by
  rw [isVShapedDelayGradientFlow_def,
    show (fun s (_ : AddCircle (1 : ℝ)) ↦ cylTau heteroclinicDelayCyl s) =
      fun s _ ↦ heteroclinicRadiusTwo s from
      funext fun s ↦ funext fun _ ↦ cylTau_heteroclinicDelayCyl s]
  have hdt (s t : ℝ) : deriv (fun u ↦ heteroclinicSphereAmb (s, u)) t =
      WithLp.toLp 2 ![0, 0,
        -4 * Real.pi * Real.sin (heteroclinicAngle s) * Real.sin (4 * Real.pi * t),
        4 * Real.pi * Real.sin (heteroclinicAngle s) * Real.cos (4 * Real.pi * t)] :=
    (hasDerivAt_hopfInterpAmb_t (heteroclinicAngle s) t).deriv
  refine isPerturbedCauchyRiemann_mkSphereCylinder contDiff_heteroclinicRadiusTwo
    contDiff_heteroclinicSphereAmb mem_sphere_heteroclinicSphereAmb periodic_heteroclinicSphereAmb
    (fun s t ↦ ?_) (fun s t ↦ ?_)
  · rw [(hasDerivAt_heteroclinicRadiusTwo s).deriv, hdt s t,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [heteroclinicSphereAmb, hopfInterpAmb, dotProduct, Fin.sum_univ_four, star_trivial,
      stdFourComplexStructure_apply, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    have hsin_sq : 4 * Real.pi * Real.sin (heteroclinicAngle s) ^ 2 =
        heteroclinicForcingTwo s := by
      rw [sin_heteroclinicAngle, div_pow, Real.sq_sqrt (by positivity), exp_four_pi_sq,
        heteroclinicForcingTwo_def]; ring
    symm
    calc
      _ = (4 * Real.pi - heteroclinicRadiusTwo s) * Real.sin (heteroclinicAngle s) ^ 2 *
            (Real.cos (4 * Real.pi * t) ^ 2 + Real.sin (4 * Real.pi * t) ^ 2) -
          heteroclinicRadiusTwo s * Real.cos (heteroclinicAngle s) ^ 2 := by ring
      _ = 4 * Real.pi * Real.sin (heteroclinicAngle s) ^ 2 -
          heteroclinicRadiusTwo s *
            (Real.cos (heteroclinicAngle s) ^ 2 + Real.sin (heteroclinicAngle s) ^ 2) := by
        rw [Real.cos_sq_add_sin_sq]; ring
      _ = heteroclinicForcingTwo s - heteroclinicRadiusTwo s := by
        rw [Real.cos_sq_add_sin_sq, hsin_sq]; ring
  · have hds : HasDerivAt (fun u ↦ heteroclinicSphereAmb (u, t))
        (WithLp.toLp 2 ![-heteroclinicForcingTwo s * Real.cos (heteroclinicAngle s), 0,
          (4 * Real.pi - heteroclinicForcingTwo s) *
            Real.sin (heteroclinicAngle s) * Real.cos (4 * Real.pi * t),
          (4 * Real.pi - heteroclinicForcingTwo s) *
            Real.sin (heteroclinicAngle s) * Real.sin (4 * Real.pi * t)]) s :=
      hasDerivAt_toLp4 (hasDerivAt_cos_heteroclinicAngle s) (hasDerivAt_const s 0)
        ((hasDerivAt_sin_heteroclinicAngle s).mul_const (Real.cos (4 * Real.pi * t)))
        ((hasDerivAt_sin_heteroclinicAngle s).mul_const (Real.sin (4 * Real.pi * t)))
    rw [(hasDerivAt_heteroclinicRadiusTwo s).deriv, hds.deriv, hdt s t]
    ext i
    fin_cases i <;> simp [heteroclinicSphereAmb, hopfInterpAmb, stdFourComplexStructure_apply]
      <;> ring

private lemma contDiff_paramFamilyAmb :
    ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ hopfInterpAmb q.1.2 q.2) :=
  contDiff_toLp4 (Real.contDiff_cos.comp (contDiff_snd.comp contDiff_fst)) contDiff_const
    ((Real.contDiff_sin.comp (contDiff_snd.comp contDiff_fst)).mul
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)))
    ((Real.contDiff_sin.comp (contDiff_snd.comp contDiff_fst)).mul
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)))

private def paramFamilyMap :
    C^∞⟮𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ), (ℝ × ℝ) × AddCircle (1 : ℝ); 𝓘(ℝ).prod (𝓡 3), ℝ × S³⟯ :=
  let hperS : ∀ p : ℝ × ℝ, Function.Periodic
      (Set.codRestrict (hopfInterpAmb p.2) S³ (mem_sphere_hopfInterpAmb p.2)) 1 :=
    fun p t ↦ Subtype.ext (periodic_hopfInterpAmb p.2 t)
  ⟨fun q ↦ (q.1.1, (hperS q.1).lift q.2), (contDiff_fst.contMDiff.comp contMDiff_fst).prodMk <|
    ((AddCircle.isLocalDiffeomorph_coe (1 : ℝ) ∞).contMDiff_comp_prodMap_iff
      QuotientAddGroup.mk_surjective le_rfl).mp <| by
        rw [show (fun q : (ℝ × ℝ) × AddCircle (1 : ℝ) ↦ (hperS q.1).lift q.2) ∘
            Prod.map id ((↑) : ℝ → AddCircle (1 : ℝ)) =
            Set.codRestrict (fun q : (ℝ × ℝ) × ℝ ↦ hopfInterpAmb q.1.2 q.2) S³
              (fun q ↦ mem_sphere_hopfInterpAmb q.1.2 q.2) from
          funext fun ⟨p, t⟩ ↦ (hperS p).lift_coe t]
        exact (contDiff_paramFamilyAmb.contMDiff.comp
          (contMDiff_fst.prodMk_space contMDiff_snd)).codRestrict_sphere
            fun q ↦ mem_sphere_hopfInterpAmb q.1.2 q.2⟩

private def paramFamilyLoop (p : ℝ × ℝ) : SymplectizationLoop (𝓡 3) S³ :=
  ⟨fun t ↦ paramFamilyMap (p, t),
    paramFamilyMap.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)⟩

private lemma paramFamilyLoop_fst (p : ℝ × ℝ) (z : AddCircle (1 : ℝ)) :
    (paramFamilyLoop p z).1 = p.1 := rfl

private lemma paramFamilyLoop_snd_coe (p : ℝ × ℝ) (t : ℝ) :
    ((paramFamilyLoop p (t : AddCircle (1 : ℝ))).2 : ℝ⁴) = hopfInterpAmb p.2 t := by
  let hperS : Function.Periodic
      (Set.codRestrict (hopfInterpAmb p.2) S³ (mem_sphere_hopfInterpAmb p.2)) 1 :=
    fun u ↦ Subtype.ext (periodic_hopfInterpAmb p.2 u)
  exact congrArg Subtype.val (hperS.lift_coe t)

private lemma continuous_loopTangentLift_paramFamilyLoop :
    Continuous (fun p : ℝ × ℝ ↦ loopTangentLift (paramFamilyLoop p)) := by
  have hunit : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)).tangent ∞
      (fun q : (ℝ × ℝ) × AddCircle (1 : ℝ) ↦
        (TotalSpace.mk' ((ℝ × ℝ) × ℝ) q ((0 : ℝ × ℝ), (1 : ℝ)) :
          TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ((ℝ × ℝ) × AddCircle (1 : ℝ)))) := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℝ).tangent ∞
        (fun q : (ℝ × ℝ) × AddCircle (1 : ℝ) ↦
          (⟨q.1, (0 : ℝ × ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) :=
      (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) : (ℝ × ℝ) → Type _)).comp
        contMDiff_fst
    have h2 : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) 𝓘(ℝ).tangent ∞
        (fun q : (ℝ × ℝ) × AddCircle (1 : ℝ) ↦
          (⟨q.2, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ) (AddCircle (1 : ℝ)))) :=
      ((AddCircle.contMDiff_timeVectorField 1).comp contMDiff_snd).congr fun q ↦
        TotalSpace.ext rfl (heq_of_eq (by change (1 : ℝ) = AddCircle.timeVectorField 1 q.2; simp))
    exact (contMDiff_equivTangentBundleProd_symm.comp (h1.prodMk h2)).congr fun _ ↦ rfl
  have hΨ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod (𝓡 3)).tangent ∞
      (fun q : (ℝ × ℝ) × AddCircle (1 : ℝ) ↦
        TotalSpace.mk' (ℝ × EuclideanSpace ℝ (Fin 3)) (paramFamilyMap q)
          (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod (𝓡 3)) paramFamilyMap q
            ((0 : ℝ × ℝ), (1 : ℝ)))) :=
    ((paramFamilyMap.contMDiff.contMDiff_tangentMap le_rfl).comp hunit).congr fun _ ↦ rfl
  let Ψ : C((ℝ × ℝ) × AddCircle (1 : ℝ), TangentBundle (𝓘(ℝ).prod (𝓡 3)) (ℝ × S³)) :=
    ⟨_, hΨ.continuous⟩
  have hcurry (p : ℝ × ℝ) : Ψ.curry p = loopTangentLift (paramFamilyLoop p) := by
    refine ContinuousMap.ext fun t ↦ ?_
    rw [ContinuousMap.curry_apply, loopTangentLift_apply]
    have hinc : HasMFDerivAt 𝓘(ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (fun t' : AddCircle (1 : ℝ) ↦ (p, t')) t
        ((0 : ℝ →L[ℝ] ℝ × ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) :=
      (hasMFDerivAt_const p t).prodMk (hasMFDerivAt_id t)
    have hF : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod (𝓡 3)) paramFamilyMap (p, t) :=
      (paramFamilyMap.contMDiff (p, t)).mdifferentiableAt (by simp)
    refine congrArg (TotalSpace.mk' (ℝ × EuclideanSpace ℝ (Fin 3)) (paramFamilyMap (p, t))) ?_
    rw [loopVelocity_apply, show (paramFamilyLoop p : AddCircle (1 : ℝ) → ℝ × S³) =
        paramFamilyMap ∘ fun t' ↦ (p, t') from rfl,
      mfderiv_comp t hF hinc.mdifferentiableAt, hinc.mfderiv]; rfl
  rw [← funext hcurry]; exact map_continuous Ψ.curry

private lemma cylSlice_heteroclinicDelayCyl_eq_paramFamilyLoop (s : ℝ) :
    cylSlice heteroclinicDelayCyl s =
      paramFamilyLoop (heteroclinicRadiusTwo s, heteroclinicAngle s) := by
  refine ContMDiffMap.ext fun z ↦ ?_
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [cylSlice_apply]
  refine Prod.ext (by simp [paramFamilyLoop_fst]) (Subtype.ext ?_)
  rw [paramFamilyLoop_snd_coe]
  exact mkSphereCylinder_snd_coe _ _ _ _ _ _ s t

private lemma paramFamilyLoop_zero_zero : paramFamilyLoop (0, 0) = constPointLoop := by
  refine ContMDiffMap.ext fun z ↦ ?_; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective z
  refine Prod.ext (by simp [paramFamilyLoop_fst]) (Subtype.ext ?_)
  rw [paramFamilyLoop_snd_coe, constPointLoop_snd_coe]; ext i; fin_cases i <;> simp [hopfInterpAmb]

private lemma paramFamilyLoop_four_pi_half_pi :
    paramFamilyLoop (4 * Real.pi, Real.pi / 2) = hopfCriticalLoop 2 := by
  refine ContMDiffMap.ext fun z ↦ ?_; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective z
  refine Prod.ext (by simp [paramFamilyLoop_fst]; ring) (Subtype.ext ?_)
  rw [paramFamilyLoop_snd_coe, hopfCriticalLoop_snd_coe]
  ext i; fin_cases i <;> simp [hopfInterpAmb] <;> ring_nf

/-- As $s \to -\infty$, the $1$-jet slices of `heteroclinicDelayCyl` converge uniformly on $S^1$
to `constPointLoop`. -/
theorem tendsto_heteroclinicDelayCyl_atBot :
    Tendsto (fun s ↦ loopTangentLift (cylSlice heteroclinicDelayCyl s)) atBot
      (𝓝 (loopTangentLift constPointLoop)) := by
  simp_rw [cylSlice_heteroclinicDelayCyl_eq_paramFamilyLoop, ← paramFamilyLoop_zero_zero]
  refine (continuous_loopTangentLift_paramFamilyLoop.tendsto (0, 0)).comp
    (tendsto_heteroclinicRadiusTwo_atBot.prodMk_nhds ?_)
  have hexp : Tendsto (fun s : ℝ ↦ Real.exp (4 * Real.pi * s)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((Filter.tendsto_const_mul_atBot_of_pos (by positivity)).mpr tendsto_id)
  have htan : Tendsto Real.arctan (𝓝 0) (𝓝 0) := by simpa using Real.continuous_arctan.tendsto 0
  exact htan.comp hexp

/-- As $s \to +\infty$, the $1$-jet slices of `heteroclinicDelayCyl` converge uniformly on $S^1$
to `hopfCriticalLoop 2`. -/
theorem tendsto_heteroclinicDelayCyl_atTop :
    Tendsto (fun s ↦ loopTangentLift (cylSlice heteroclinicDelayCyl s)) atTop
      (𝓝 (loopTangentLift (hopfCriticalLoop 2))) := by
  simp_rw [cylSlice_heteroclinicDelayCyl_eq_paramFamilyLoop, ← paramFamilyLoop_four_pi_half_pi]
  refine (continuous_loopTangentLift_paramFamilyLoop.tendsto (4 * Real.pi, Real.pi / 2)).comp
    (tendsto_heteroclinicRadiusTwo_atTop.prodMk_nhds ?_)
  have hexp : Tendsto (fun s : ℝ ↦ Real.exp (4 * Real.pi * s)) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      ((Filter.tendsto_const_mul_atTop_of_pos (by positivity)).mpr tendsto_id)
  exact (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp hexp

/-- `heteroclinicDelayCyl` belongs to `ModuliSpaceOneBounded`, providing a genuine non-stationary
element of the bounded-delay gradient flow moduli space on $\mathbb{R} \times S^3$. -/
theorem heteroclinicDelayCyl_mem_moduliSpaceOneBounded :
    heteroclinicDelayCyl ∈
      ModuliSpaceOneBounded stdSphereThreeContactForm stdSphereThreeAlmostComplexFamily := by
  rw [mem_moduliSpaceOneBounded_iff]
  have hflow := isVShapedDelayGradientFlow_heteroclinicDelayCyl
  have hanti := antitone_actionOne_of_isVShapedDelayGradientFlow
    isContactForm_stdSphereThreeContactForm
    isSFTLikeAlmostComplexFamily_const_stdSphereThreeSFTAlmostComplex hflow
  have hlim_bot := tendsto_actionOne stdSphereThreeContactForm tendsto_heteroclinicDelayCyl_atBot
  have hlim_top := tendsto_actionOne stdSphereThreeContactForm tendsto_heteroclinicDelayCyl_atTop
  rw [actionOne_constPointLoop] at hlim_bot; rw [actionOne_hopfCriticalLoop 2] at hlim_top
  refine ⟨hasFiniteEnergy_of_isVShapedDelayGradientFlow_of_bdd hflow
    (M := Real.exp (4 * Real.pi)) fun s ↦ ?_, hflow, ⟨0, by
      rintro _ ⟨s, rfl⟩; rw [cylTau_heteroclinicDelayCyl]; exact heteroclinicRadiusTwo_nonneg s⟩⟩
  have hle_zero : actionOne stdSphereThreeContactForm (cylSlice heteroclinicDelayCyl s) ≤ 0 :=
    ge_of_tendsto hlim_bot (Eventually.mono (eventually_le_atBot s) fun _ hys ↦ hanti hys)
  have hge_top : 1 - Real.exp (2 * Real.pi * (2 : ℤ)) ≤
      actionOne stdSphereThreeContactForm (cylSlice heteroclinicDelayCyl s) :=
    le_of_tendsto hlim_top (Eventually.mono (eventually_ge_atTop s) fun _ hsy ↦ hanti hsy)
  rw [show 2 * Real.pi * (2 : ℤ) = 4 * Real.pi by push_cast; ring] at hge_top
  rw [abs_le]
  exact ⟨by linarith [Real.exp_pos (4 * Real.pi)], by linarith [Real.exp_pos (4 * Real.pi)]⟩

/-- `heteroclinicDelayCyl` is strictly non-constant across $s$, with strictly decreasing asymptotic
delay action $\mathcal{A}_1(\mathrm{hopfCriticalLoop}\,2) < \mathcal{A}_1(\mathrm{constPointLoop})$.
-/
theorem heteroclinicDelayCyl_nonconstant :
    heteroclinicDelayCyl (0, 0) ≠ heteroclinicDelayCyl (1, 0) ∧
      actionOne stdSphereThreeContactForm (hopfCriticalLoop 2) <
        actionOne stdSphereThreeContactForm constPointLoop := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have h2 := congrArg (fun p : ℝ × S³ ↦ (p.2 : ℝ⁴) 0) heq
    change ((heteroclinicDelayCyl (0, ((0 : ℝ) : AddCircle (1 : ℝ)))).2 : ℝ⁴) 0 =
      ((heteroclinicDelayCyl (1, ((0 : ℝ) : AddCircle (1 : ℝ)))).2 : ℝ⁴) 0 at h2
    simp only [heteroclinicDelayCyl_snd_coe, WithLp.ofLp_toLp, Matrix.cons_val_zero, mul_zero,
      Real.exp_zero, mul_one] at h2
    have hlt : (1 : ℝ) + 1 < 1 + Real.exp (8 * Real.pi) := by
      linarith [Real.one_lt_exp_iff.mpr (by positivity : (0 : ℝ) < 8 * Real.pi)]
    exact (one_div_lt_one_div_of_lt (by positivity)
      (Real.sqrt_lt_sqrt (by positivity) hlt)).ne' h2
  · rw [actionOne_hopfCriticalLoop, actionOne_constPointLoop]
    linarith [Real.one_lt_exp_iff.mpr (by push_cast; positivity : (0 : ℝ) < 2 * Real.pi * (2 : ℤ))]

/-- Uniform lower bound on the delay derivative $\partial_s \tau$ along the non-constant
heteroclinic trajectory `heteroclinicDelayCyl` in $\mathbb{R} \times S^3$. -/
theorem deriv_cylTau_ge_heteroclinicDelayCyl (s : ℝ) :
    -(actionOne stdSphereThreeContactForm constPointLoop -
        actionOne stdSphereThreeContactForm (hopfCriticalLoop 2)) /
        (1 - actionOne stdSphereThreeContactForm (hopfCriticalLoop 2)) ≤
      deriv (cylTau heteroclinicDelayCyl) s ∧
    -1 < -(actionOne stdSphereThreeContactForm constPointLoop -
        actionOne stdSphereThreeContactForm (hopfCriticalLoop 2)) /
        (1 - actionOne stdSphereThreeContactForm (hopfCriticalLoop 2)) :=
  deriv_cylTau_ge_of_isVShapedDelayGradientFlow isContactForm_stdSphereThreeContactForm
    isSFTLikeAlmostComplexFamily_const_stdSphereThreeSFTAlmostComplex
    isVShapedDelayGradientFlow_heteroclinicDelayCyl (isCriticalPoint_constPointLoop 1)
    (isCriticalPoint_hopfCriticalLoop 2 1) tendsto_heteroclinicDelayCyl_atBot
    tendsto_heteroclinicDelayCyl_atTop s

end HeteroclinicDelayFlowWitness

end Papers.arxiv_2206_06735
