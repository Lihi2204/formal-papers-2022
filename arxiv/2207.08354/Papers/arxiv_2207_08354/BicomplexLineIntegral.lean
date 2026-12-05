module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinmay Ghosh, Soumen Mondal, "Integration
   of Bicomplex Valued Function along Hyperbolic Curve", arXiv:2207.08354,
   https://arxiv.org/abs/2207.08354v1, DOI: https://doi.org/10.11568/kjm.2023.31.3.323. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08354.BicomplexStieltjes
public import Papers.arxiv_2207_08354.ComplexCurve
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Bicomplex Line Integrals along Hyperbolic Curves

This module formalizes bicomplex line integrals $\int_{\Gamma} f(z)\, dz$, arclength integrals
$\int_{\Gamma} f(z)\, |dz|_{\mathbb{D}}$, reparametrization invariance, orientation reversal,
modulus and $ML$-bounds, translation invariance, and the Fundamental Theorem of Calculus along
rectifiable $\mathbb{D}$-paths from Section 3 (Definitions 15–17, Remarks 3–7, Equations (3)–(5),
Propositions 6–7, Theorem 3, and Corollary 1) of Chinmay Ghosh and Soumen Mondal, *Integration of
Bicomplex Valued Function along Hyperbolic Curve* (`arXiv:2207.08354v1`), in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2207_08354.dPathTrace`, `Papers.arxiv_2207_08354.IsRectifiableDPath`,
  `Papers.arxiv_2207_08354.dPathLength`: trace $\{\Gamma\}$, rectifiability, and length
  $V(\Gamma)$ of a hyperbolic path (Remark 3).
* `Papers.arxiv_2207_08354.bicomplexLineIntegral`,
  `Papers.arxiv_2207_08354.bicomplexLineIntegral_mkProductHypFun`: bicomplex line integral along
  rectifiable $\mathbb{D}$-paths and its idempotent decomposition (Definition 15, Remark 4).
* `Papers.arxiv_2207_08354.IsDMonotoneIncreasingOn`,
  `Papers.arxiv_2207_08354.IsDMonotoneDecreasingOn`, `Papers.arxiv_2207_08354.IsDMonotoneOn`,
  `Papers.arxiv_2207_08354.bicomplexLineIntegral_comp_monotone`: $\mathbb{D}$-monotone
  reparametrizations and invariance of line integrals (Definition 16, Remarks 5–6, Proposition 6).
* `Papers.arxiv_2207_08354.dVariationFromTo`,
  `Papers.arxiv_2207_08354.bicomplexArclengthIntegral`,
  `Papers.arxiv_2207_08354.bicomplexArclengthIntegral_mkProductHypFun`: cumulative
  $\mathbb{D}$-variation $(\Gamma)_{\tau}$ and bicomplex arclength integral (Equations (3)–(5)).
* `Papers.arxiv_2207_08354.bicomplexLineIntegral_neg_param`,
  `Papers.arxiv_2207_08354.dModulus_bicomplexLineIntegral_le_dModulus_arclength`,
  `Papers.arxiv_2207_08354.dModulus_bicomplexLineIntegral_le_mul_dSup`,
  `Papers.arxiv_2207_08354.bicomplexLineIntegral_add_const`: orientation reversal, modulus and
  $ML$-bounds, and translation invariance (Proposition 7).
* `Papers.arxiv_2207_08354.IsProductTypePrimitiveOn`,
  `Papers.arxiv_2207_08354.bicomplexLineIntegral_eq_sub_of_primitive`,
  `Papers.arxiv_2207_08354.bicomplexLineIntegral_eq_zero_of_closed`: product-type primitives,
  Fundamental Theorem of Calculus along rectifiable $\mathbb{D}$-paths, and vanishing on closed
  curves (Definition 17, Remark 7, Theorem 3, Corollary 1).

## Source correspondence

* Section 3, Remark 3 & Definition 15 (`arXiv:2207.08354v1`, pp. 15–16):
  `dPathTrace`, `IsRectifiableDPath`, `dPathLength`, `dPathTrace_mkProductHypFun`,
  `bicomplexLineIntegral`, `bicomplexLineIntegral_mkProductHypFun`.
* Section 3, Definition 16, Remarks 5–6 & Proposition 6 (`arXiv:2207.08354v1`, pp. 16–18):
  `IsDMonotoneIncreasingOn`, `IsDMonotoneDecreasingOn`, `IsDMonotoneOn`,
  `bicomplexLineIntegral_comp_monotone`.
* Section 3, Equations (3)–(5) (`arXiv:2207.08354v1`, pp. 18–19):
  `dVariationFromTo`, `dVariationFromTo_mkProductHypFun`, `bicomplexArclengthIntegral`,
  `bicomplexArclengthIntegral_mkProductHypFun`.
* Section 3, Proposition 7 (`arXiv:2207.08354v1`, pp. 19–20):
  `bicomplexLineIntegral_neg_param`, `dModulus_bicomplexLineIntegral_le_dModulus_arclength`,
  `dModulus_bicomplexLineIntegral_le_mul_dSup`, `bicomplexLineIntegral_add_const`.
* Section 3, Definition 17, Remark 7, Theorem 3 & Corollary 1 (`arXiv:2207.08354v1`, pp. 20–21):
  `IsProductTypePrimitiveOn`, `bicomplexLineIntegral_eq_sub_of_primitive`,
  `bicomplexLineIntegral_eq_zero_of_closed`.

## Formalization Notes

None (all product-type and nondegeneracy hypotheses are stated explicitly).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2207_08354

open Filter MeasureTheory Set Topology
open scoped ENNReal ContDiff

private lemma hypCoord₁_smul_dE₁_add_smul_dE₂ (x y : ℝ) :
    hypCoord₁ (x • dE₁ + y • dE₂) = x := by simp

private lemma hypCoord₂_smul_dE₁_add_smul_dE₂ (x y : ℝ) :
    hypCoord₂ (x • dE₁ + y • dE₂) = y := by simp

private lemma bcCoord₁_smul_bcE₁_add_smul_bcE₂ (z₁ z₂ : ℂ) :
    bcCoord₁ (z₁ • bcE₁ + z₂ • bcE₂) = z₁ := by simp

private lemma bcCoord₂_smul_bcE₁_add_smul_bcE₂ (z₁ z₂ : ℂ) :
    bcCoord₂ (z₁ • bcE₁ + z₂ • bcE₂) = z₂ := by simp

private lemma continuousOn_fst_of_isDContinuousBCOn {f₁ f₂ : ℂ → ℂ} {S₁ S₂ : Set ℂ}
    (hne₂ : S₂.Nonempty) (hf : IsDContinuousBCOn (mkProductBCFun f₁ f₂) (bcProductSet S₁ S₂)) :
    ContinuousOn f₁ S₁ := by
  rw [isDContinuousBCOn_iff_continuousOn] at hf
  obtain ⟨y₀, hy₀⟩ := hne₂
  let ι₁ : ℂ → Bicomplex := fun z ↦ z • bcE₁ + y₀ • bcE₂
  have hι₁ : Continuous ι₁ :=
    homeomorph_bcIdempEquiv.symm.continuous.comp (Continuous.prodMk_left y₀)
  exact (continuous_bcCoord₁.comp_continuousOn
    (hf.comp hι₁.continuousOn fun z hz ↦ by
      simp only [ι₁, mem_bcProductSet_iff, bcCoord₁_smul_bcE₁_add_smul_bcE₂,
        bcCoord₂_smul_bcE₁_add_smul_bcE₂]
      exact ⟨hz, hy₀⟩)).congr fun z _ ↦ by simp [ι₁, Function.comp_apply]

private lemma continuousOn_snd_of_isDContinuousBCOn {f₁ f₂ : ℂ → ℂ} {S₁ S₂ : Set ℂ}
    (hne₁ : S₁.Nonempty) (hf : IsDContinuousBCOn (mkProductBCFun f₁ f₂) (bcProductSet S₁ S₂)) :
    ContinuousOn f₂ S₂ := by
  rw [isDContinuousBCOn_iff_continuousOn] at hf
  obtain ⟨x₀, hx₀⟩ := hne₁
  let ι₂ : ℂ → Bicomplex := fun z ↦ x₀ • bcE₁ + z • bcE₂
  have hι₂ : Continuous ι₂ :=
    homeomorph_bcIdempEquiv.symm.continuous.comp (Continuous.prodMk_right x₀)
  exact (continuous_bcCoord₂.comp_continuousOn
    (hf.comp hι₂.continuousOn fun z hz ↦ by
      simp only [ι₂, mem_bcProductSet_iff, bcCoord₁_smul_bcE₁_add_smul_bcE₂,
        bcCoord₂_smul_bcE₁_add_smul_bcE₂]
      exact ⟨hx₀, hz⟩)).congr fun z _ ↦ by simp [ι₂, Function.comp_apply]

/-! ### 1. Trace, rectifiable `𝔻`-paths, and bicomplex line integrals (Def 16, Rems 3–4) -/

/-- The trace
`{\Gamma} = {\Gamma(\tau) : \alpha \preceq_{\mathbb{D}} \tau \preceq_{\mathbb{D}} \beta}`
of a hyperbolic path `\Gamma` on `[\alpha, \beta]_{\mathbb{D}}`. -/
def dPathTrace (Γ : Hyperbolic → Bicomplex) (α β : Hyperbolic) : Set Bicomplex :=
  Γ '' dIcc α β

/-- A rectifiable `\mathbb{D}`-path on `[\alpha, \beta]_{\mathbb{D}}` is a `\mathbb{D}`-path of
`\mathbb{D}`-bounded variation. -/
def IsRectifiableDPath (Γ : Hyperbolic → Bicomplex) (α β : Hyperbolic) : Prop :=
  IsDPath Γ α β ∧ IsDBoundedVariation Γ α β

/-- The hyperbolic length `V(\Gamma)` of a rectifiable `\mathbb{D}`-path `\Gamma` on
`[\alpha, \beta]_{\mathbb{D}}`. -/
def dPathLength (Γ : Hyperbolic → Bicomplex) (α β : Hyperbolic) : Hyperbolic :=
  dTotalVariation Γ α β

/-- Every piecewise `\mathbb{D}`-smooth product-type path on nondegenerate
`[\alpha, \beta]_{\mathbb{D}}` is rectifiable. -/
theorem isRectifiableDPath_of_isPiecewiseDSmoothOn {γ₁ γ₂ : ℝ → ℂ} {α β : Hyperbolic}
    (hαβ : IsNondegenerateDInterval α β)
    (hΓ : IsPiecewiseDSmoothOn (mkProductHypFun γ₁ γ₂) α β) :
    IsRectifiableDPath (mkProductHypFun γ₁ γ₂) α β := by
  have hlt := (isNondegenerateDInterval_iff α β).mp hαβ
  obtain ⟨hc₁, hc₂⟩ := (isPiecewiseDSmoothOn_mkProductHypFun_iff hαβ).mp hΓ
  have hc₁' : ContinuousOn γ₁ (Set.Icc (hypCoord₁ α) (hypCoord₁ β)) := by
    simpa [Set.uIcc_of_le hlt.1.le] using hc₁.continuousOn
  have hc₂' : ContinuousOn γ₂ (Set.Icc (hypCoord₂ α) (hypCoord₂ β)) := by
    simpa [Set.uIcc_of_le hlt.2.le] using hc₂.continuousOn
  refine ⟨(isDPath_iff_exists_continuousOn hαβ.le).mpr
      ⟨γ₁, γ₂, hc₁', hc₂', Set.eqOn_refl _ _⟩,
    isDBoundedVariation_of_isPiecewiseDSmoothOn hαβ
      ⟨γ₁, γ₂, Set.eqOn_refl _ _⟩ hΓ⟩

/-- Integral formula for the length of a piecewise `\mathbb{D}`-smooth product-type path. -/
theorem dPathLength_eq_hypIntervalIntegral_dModulus_dDeriv {γ₁ γ₂ : ℝ → ℂ}
    {α β : Hyperbolic} (hαβ : IsNondegenerateDInterval α β)
    (hΓ : IsPiecewiseDSmoothOn (mkProductHypFun γ₁ γ₂) α β) :
    hypToBicomplex (dPathLength (mkProductHypFun γ₁ γ₂) α β) =
      hypIntervalIntegral
        (fun τ ↦ hypToBicomplex (dModulus (dDerivWithin (mkProductHypFun γ₁ γ₂) (dIcc α β) τ)))
        α β :=
  dTotalVariation_eq_hypIntervalIntegral_dModulus_dDeriv hαβ hΓ

/-- The trace of `\Gamma = \gamma_1 \mathbf{e}_1 + \gamma_2 \mathbf{e}_2` on
`[\alpha, \beta]_{\mathbb{D}}` is the product set
`\{\gamma_1\}\mathbf{e}_1 + \{\gamma_2\}\mathbf{e}_2`. -/
theorem dPathTrace_mkProductHypFun (γ₁ γ₂ : ℝ → ℂ) (α β : Hyperbolic) :
    dPathTrace (mkProductHypFun γ₁ γ₂) α β =
      bcProductSet (γ₁ '' Set.Icc (hypCoord₁ α) (hypCoord₁ β))
        (γ₂ '' Set.Icc (hypCoord₂ α) (hypCoord₂ β)) := by
  ext w
  simp only [dPathTrace, dIcc_eq_hypProductSet, mem_image, mem_hypProductSet_iff,
    mem_bcProductSet_iff]
  constructor
  · rintro ⟨τ, ⟨hτ₁, hτ₂⟩, rfl⟩
    exact ⟨⟨hypCoord₁ τ, hτ₁, by simp⟩, ⟨hypCoord₂ τ, hτ₂, by simp⟩⟩
  · rintro ⟨⟨t, ht, hw₁⟩, ⟨s, hs, hw₂⟩⟩
    refine ⟨t • dE₁ + s • dE₂, ⟨by simpa using ht, by simpa using hs⟩, ?_⟩
    apply ext_bcCoord
    · simp [hw₁]
    · simp [hw₂]

/-- Composition of a `\mathbb{D}`-continuous product-type function `f` on `E` with a
`\mathbb{D}`-path `\Gamma` whose trace lies in `E` is again a `\mathbb{D}`-path. -/
theorem isDPath_comp_of_isProductTypeBCFunOn {f : Bicomplex → Bicomplex}
    {Γ : Hyperbolic → Bicomplex} {α β : Hyperbolic} {E : Set Bicomplex}
    (hΓ : IsDPath Γ α β) (hsub : dPathTrace Γ α β ⊆ E)
    (hf_prod : IsProductTypeBCFunOn f E) (hf_cont : IsDContinuousBCOn f E) :
    IsDPath (f ∘ Γ) α β := by
  rcases hΓ.1 with ⟨γ₁, γ₂, hΓ_eq⟩
  rcases hf_prod with ⟨f₁, f₂, hf_eq⟩
  refine ⟨⟨f₁ ∘ γ₁, f₂ ∘ γ₂, fun τ hτ ↦ ?_⟩, ?_⟩
  · have hmem : Γ τ ∈ E := hsub (mem_image_of_mem Γ hτ)
    rw [Function.comp_apply, hf_eq hmem, hΓ_eq hτ]
    apply ext_bcCoord <;> simp
  · rw [isDContinuousHypOn_iff_continuousOn]
    rw [isDContinuousBCOn_iff_continuousOn] at hf_cont
    exact hf_cont.comp ((isDContinuousHypOn_iff_continuousOn _ _).mp hΓ.2)
      (fun τ hτ ↦ hsub (mem_image_of_mem Γ hτ))

/-- The bicomplex line integral
`\int_{\Gamma} f = \int_{\Gamma} f(z)\, dz =
\int_{[\alpha, \beta]_{\mathbb{D}}} f(\Gamma(\tau))\, d\Gamma(\tau)`
along a rectifiable `\mathbb{D}`-path `\Gamma` on `[\alpha, \beta]_{\mathbb{D}}`. -/
def bicomplexLineIntegral (f : Bicomplex → Bicomplex) (Γ : Hyperbolic → Bicomplex)
    (α β : Hyperbolic) : Bicomplex :=
  bicomplexStieltjesIntegral (f ∘ Γ) Γ α β

/-- Unfolding formula for `bicomplexLineIntegral`. -/
theorem bicomplexLineIntegral_def (f : Bicomplex → Bicomplex) (Γ : Hyperbolic → Bicomplex)
    (α β : Hyperbolic) :
    bicomplexLineIntegral f Γ α β = bicomplexStieltjesIntegral (f ∘ Γ) Γ α β := rfl

private lemma unpack_product_line_data {f₁ f₂ : ℂ → ℂ} {γ₁ γ₂ : ℝ → ℂ}
    {α β : Hyperbolic} (hαβ : IsNondegenerateDInterval α β)
    (hΓ : IsRectifiableDPath (mkProductHypFun γ₁ γ₂) α β)
    (hf : IsDContinuousBCOn (mkProductBCFun f₁ f₂)
      (dPathTrace (mkProductHypFun γ₁ γ₂) α β)) :
    (hypCoord₁ α < hypCoord₁ β ∧ hypCoord₂ α < hypCoord₂ β) ∧
      (ContinuousOn γ₁ (Set.Icc (hypCoord₁ α) (hypCoord₁ β)) ∧
        ContinuousOn γ₂ (Set.Icc (hypCoord₂ α) (hypCoord₂ β))) ∧
      (BoundedVariationOn γ₁ (Set.Icc (hypCoord₁ α) (hypCoord₁ β)) ∧
        BoundedVariationOn γ₂ (Set.Icc (hypCoord₂ α) (hypCoord₂ β))) ∧
      (ContinuousOn f₁ (γ₁ '' Set.Icc (hypCoord₁ α) (hypCoord₁ β)) ∧
        ContinuousOn f₂ (γ₂ '' Set.Icc (hypCoord₂ α) (hypCoord₂ β))) := by
  have hlt := (isNondegenerateDInterval_iff α β).mp hαβ
  have hne₁ := Set.nonempty_Icc.mpr hlt.1.le
  have hne₂ := Set.nonempty_Icc.mpr hlt.2.le
  have hΓ_cont := hΓ.1.2
  rw [dIcc_eq_hypProductSet, isDContinuousHypOn_mkProductHypFun_iff hne₁ hne₂] at hΓ_cont
  obtain ⟨hγ₁_bv, hγ₂_bv⟩ := (isDBoundedVariation_iff_components γ₁ γ₂ hαβ).mp hΓ.2
  have hf_cont : IsDContinuousBCOn (mkProductBCFun f₁ f₂)
      (bcProductSet (γ₁ '' Set.Icc (hypCoord₁ α) (hypCoord₁ β))
        (γ₂ '' Set.Icc (hypCoord₂ α) (hypCoord₂ β))) := by
    rwa [← dPathTrace_mkProductHypFun γ₁ γ₂ α β]
  exact ⟨hlt, hΓ_cont, ⟨hγ₁_bv, hγ₂_bv⟩,
    continuousOn_fst_of_isDContinuousBCOn (hne₂.image γ₂) hf_cont,
    continuousOn_snd_of_isDContinuousBCOn (hne₁.image γ₁) hf_cont⟩

/-- Idempotent decomposition of the bicomplex line integral: for a rectifiable `\mathbb{D}`-path
`\Gamma = \gamma_1 \mathbf{e}_1 + \gamma_2 \mathbf{e}_2` on nondegenerate
`[\alpha, \beta]_{\mathbb{D}}` and product-type `\mathbb{D}`-continuous
`f = f_1 \mathbf{e}_1 + f_2 \mathbf{e}_2` on `\{\Gamma\}`,
`\int_{\Gamma} f = (\int_{\gamma_1} f_1)\mathbf{e}_1 + (\int_{\gamma_2} f_2)\mathbf{e}_2`. -/
theorem bicomplexLineIntegral_mkProductHypFun {f₁ f₂ : ℂ → ℂ} {γ₁ γ₂ : ℝ → ℂ}
    {α β : Hyperbolic} (hαβ : IsNondegenerateDInterval α β)
    (hΓ : IsRectifiableDPath (mkProductHypFun γ₁ γ₂) α β)
    (hf : IsDContinuousBCOn (mkProductBCFun f₁ f₂)
      (dPathTrace (mkProductHypFun γ₁ γ₂) α β)) :
    bicomplexLineIntegral (mkProductBCFun f₁ f₂) (mkProductHypFun γ₁ γ₂) α β =
      complexLineIntegral f₁ γ₁ (hypCoord₁ α) (hypCoord₁ β) • bcE₁ +
        complexLineIntegral f₂ γ₂ (hypCoord₂ α) (hypCoord₂ β) • bcE₂ := by
  obtain ⟨_, hΓ_cont, ⟨hγ₁_bv, hγ₂_bv⟩, hf₁_cont, hf₂_cont⟩ :=
    unpack_product_line_data hαβ hΓ hf
  have hcomp_eq : mkProductBCFun f₁ f₂ ∘ mkProductHypFun γ₁ γ₂ =
      mkProductHypFun (f₁ ∘ γ₁) (f₂ ∘ γ₂) := by
    funext τ; apply ext_bcCoord <;> simp
  rw [bicomplexLineIntegral_def, hcomp_eq,
    bicomplexStieltjesIntegral_mkProductHypFun hαβ
      (hf₁_cont.comp hΓ_cont.1 (Set.mapsTo_image _ _))
      (hf₂_cont.comp hΓ_cont.2 (Set.mapsTo_image _ _)) hγ₁_bv hγ₂_bv,
    complexLineIntegral_def, complexLineIntegral_def]

/-! ### 2. `𝔻`-monotone reparametrizations (Definition 16, Remarks 5–6, Proposition 6) -/

/-- `\Phi : A \to \mathbb{D}` is `\mathbb{D}`-monotone increasing on `A` if
`\xi \preceq_{\mathbb{D}} \tau \implies \Phi(\xi) \preceq_{\mathbb{D}} \Phi(\tau)` for all
`\xi, \tau \in A`. -/
def IsDMonotoneIncreasingOn (Φ : Hyperbolic → Hyperbolic) (A : Set Hyperbolic) : Prop :=
  ∀ ⦃ξ τ : Hyperbolic⦄, ξ ∈ A → τ ∈ A → ξ ≤ τ → Φ ξ ≤ Φ τ

/-- `\Phi : A \to \mathbb{D}` is `\mathbb{D}`-monotone decreasing on `A` if
`\tau \preceq_{\mathbb{D}} \xi \implies \Phi(\xi) \preceq_{\mathbb{D}} \Phi(\tau)` for all
`\xi, \tau \in A`. -/
def IsDMonotoneDecreasingOn (Φ : Hyperbolic → Hyperbolic) (A : Set Hyperbolic) : Prop :=
  ∀ ⦃ξ τ : Hyperbolic⦄, ξ ∈ A → τ ∈ A → τ ≤ ξ → Φ ξ ≤ Φ τ

/-- `\Phi` is `\mathbb{D}`-monotone on `A` if it is either `\mathbb{D}`-monotone increasing or
`\mathbb{D}`-monotone decreasing on `A`. -/
def IsDMonotoneOn (Φ : Hyperbolic → Hyperbolic) (A : Set Hyperbolic) : Prop :=
  IsDMonotoneIncreasingOn Φ A ∨ IsDMonotoneDecreasingOn Φ A

/-- A product-type hyperbolic map
`\Phi(\tau) = \Phi_1(\tau_1)\mathbf{e}_1 + \Phi_2(\tau_2)\mathbf{e}_2` on
`[\lambda, \mu]_{\mathbb{D}}` (`\lambda \preceq_{\mathbb{D}} \mu`) is `\mathbb{D}`-monotone
increasing iff `\Phi_1, \Phi_2` are monotone increasing on `[\lambda_1, \mu_1], [\lambda_2, \mu_2]`.
-/
theorem isDMonotoneIncreasingOn_mkProduct_iff {Φ₁ Φ₂ : ℝ → ℝ} {lam μ : Hyperbolic}
    (hlamμ : lam ≤ μ) :
    IsDMonotoneIncreasingOn (fun τ ↦ Φ₁ (hypCoord₁ τ) • dE₁ + Φ₂ (hypCoord₂ τ) • dE₂)
        (dIcc lam μ) ↔
      MonotoneOn Φ₁ (Set.Icc (hypCoord₁ lam) (hypCoord₁ μ)) ∧
        MonotoneOn Φ₂ (Set.Icc (hypCoord₂ lam) (hypCoord₂ μ)) := by
  have hle := (le_iff_hypCoord _ _).mp hlamμ
  constructor
  · intro h
    refine ⟨fun x₁ hx₁ x₂ hx₂ hx ↦ ?_, fun y₁ hy₁ y₂ hy₂ hy ↦ ?_⟩
    · have hm₁ : x₁ • dE₁ + hypCoord₂ lam • dE₂ ∈ dIcc lam μ := by
        simp [hx₁.1, hx₁.2, hle.2]
      have hm₂ : x₂ • dE₁ + hypCoord₂ lam • dE₂ ∈ dIcc lam μ := by
        simp [hx₂.1, hx₂.2, hle.2]
      have hle' : x₁ • dE₁ + hypCoord₂ lam • dE₂ ≤ x₂ • dE₁ + hypCoord₂ lam • dE₂ := by
        simp [hx]
      have hout := ((le_iff_hypCoord _ _).mp (h hm₁ hm₂ hle')).1
      simpa using hout
    · have hm₁ : hypCoord₁ lam • dE₁ + y₁ • dE₂ ∈ dIcc lam μ := by
        simp [hy₁.1, hy₁.2, hle.1]
      have hm₂ : hypCoord₁ lam • dE₁ + y₂ • dE₂ ∈ dIcc lam μ := by
        simp [hy₂.1, hy₂.2, hle.1]
      have hle' : hypCoord₁ lam • dE₁ + y₁ • dE₂ ≤ hypCoord₁ lam • dE₁ + y₂ • dE₂ := by
        simp [hy]
      have hout := ((le_iff_hypCoord _ _).mp (h hm₁ hm₂ hle')).2
      simpa using hout
  · rintro ⟨hm₁, hm₂⟩ ξ τ hξ hτ hξτ
    rw [mem_dIcc_iff, le_iff_hypCoord, le_iff_hypCoord] at hξ hτ
    rw [le_iff_hypCoord] at hξτ ⊢
    simp only [hypCoord₁_smul_dE₁_add_smul_dE₂, hypCoord₂_smul_dE₁_add_smul_dE₂]
    exact ⟨hm₁ ⟨hξ.1.1, hξ.2.1⟩ ⟨hτ.1.1, hτ.2.1⟩ hξτ.1,
      hm₂ ⟨hξ.1.2, hξ.2.2⟩ ⟨hτ.1.2, hτ.2.2⟩ hξτ.2⟩

private lemma eVariationOn_comp_monotoneOn_le {α : Type*} [PseudoEMetricSpace α]
    {f : ℝ → α} {φ : ℝ → ℝ} {s t : Set ℝ}
    (hφ : MonotoneOn φ s) (hmaps : MapsTo φ s t) :
    eVariationOn (f ∘ φ) s ≤ eVariationOn f t := by
  refine iSup_le fun ⟨n, u, hu, hmem⟩ ↦ ?_
  exact le_iSup_of_le ⟨n, φ ∘ u, fun _ _ hab ↦ hφ (hmem _) (hmem _) (hu hab),
    fun i ↦ hmaps (hmem i)⟩ le_rfl

/-- Reparametrizing a rectifiable `\mathbb{D}`-path `\Gamma` by a continuous
`\mathbb{D}`-monotone increasing product-type map
`\Phi : [\lambda, \mu]_{\mathbb{D}} \to [\alpha, \beta]_{\mathbb{D}}`
with `\Phi(\lambda) = \alpha` and `\Phi(\mu) = \beta` yields a rectifiable `\mathbb{D}`-path
with the same trace and total variation bounded by `V(\Gamma)`. -/
theorem isRectifiableDPath_comp_of_isDMonotoneIncreasingOn {γ₁ γ₂ : ℝ → ℂ} {Φ₁ Φ₂ : ℝ → ℝ}
    {α β lam μ : Hyperbolic} (hαβ : IsNondegenerateDInterval α β)
    (hlamμ : IsNondegenerateDInterval lam μ)
    (hΓ : IsRectifiableDPath (mkProductHypFun γ₁ γ₂) α β)
    (hΦ₁_cont : ContinuousOn Φ₁ (Set.Icc (hypCoord₁ lam) (hypCoord₁ μ)))
    (hΦ₂_cont : ContinuousOn Φ₂ (Set.Icc (hypCoord₂ lam) (hypCoord₂ μ)))
    (hΦ_mono : IsDMonotoneIncreasingOn
      (fun τ ↦ Φ₁ (hypCoord₁ τ) • dE₁ + Φ₂ (hypCoord₂ τ) • dE₂) (dIcc lam μ))
    (hΦlam : Φ₁ (hypCoord₁ lam) • dE₁ + Φ₂ (hypCoord₂ lam) • dE₂ = α)
    (hΦμ : Φ₁ (hypCoord₁ μ) • dE₁ + Φ₂ (hypCoord₂ μ) • dE₂ = β) :
    let Φ : Hyperbolic → Hyperbolic := fun τ ↦ Φ₁ (hypCoord₁ τ) • dE₁ + Φ₂ (hypCoord₂ τ) • dE₂
    IsRectifiableDPath (mkProductHypFun γ₁ γ₂ ∘ Φ) lam μ ∧
      dPathTrace (mkProductHypFun γ₁ γ₂ ∘ Φ) lam μ = dPathTrace (mkProductHypFun γ₁ γ₂) α β ∧
      dPathLength (mkProductHypFun γ₁ γ₂ ∘ Φ) lam μ ≤ dPathLength (mkProductHypFun γ₁ γ₂) α β := by
  intro Φ
  have hlt_αβ := (isNondegenerateDInterval_iff α β).mp hαβ
  have hlt_lamμ := (isNondegenerateDInterval_iff lam μ).mp hlamμ
  have hne₁ := Set.nonempty_Icc.mpr hlt_αβ.1.le
  have hne₂ := Set.nonempty_Icc.mpr hlt_αβ.2.le
  have hΓ_cont := hΓ.1.2
  rw [dIcc_eq_hypProductSet, isDContinuousHypOn_mkProductHypFun_iff hne₁ hne₂] at hΓ_cont
  obtain ⟨hγ₁_bv, hγ₂_bv⟩ := (isDBoundedVariation_iff_components γ₁ γ₂ hαβ).mp hΓ.2
  obtain ⟨hm₁, hm₂⟩ := (isDMonotoneIncreasingOn_mkProduct_iff hlamμ.le).mp hΦ_mono
  have hΦ₁_0 : Φ₁ (hypCoord₁ lam) = hypCoord₁ α := by
    simpa [Φ] using congrArg hypCoord₁ hΦlam
  have hΦ₂_0 : Φ₂ (hypCoord₂ lam) = hypCoord₂ α := by
    simpa [Φ] using congrArg hypCoord₂ hΦlam
  have hΦ₁_1 : Φ₁ (hypCoord₁ μ) = hypCoord₁ β := by
    simpa [Φ] using congrArg hypCoord₁ hΦμ
  have hΦ₂_1 : Φ₂ (hypCoord₂ μ) = hypCoord₂ β := by
    simpa [Φ] using congrArg hypCoord₂ hΦμ
  have hcomp_eq : mkProductHypFun γ₁ γ₂ ∘ Φ = mkProductHypFun (γ₁ ∘ Φ₁) (γ₂ ∘ Φ₂) := by
    funext τ; apply ext_bcCoord <;> simp [Φ]
  have hmaps₁ : MapsTo Φ₁ (Set.Icc (hypCoord₁ lam) (hypCoord₁ μ))
      (Set.Icc (hypCoord₁ α) (hypCoord₁ β)) := fun t ht ↦
    ⟨hΦ₁_0 ▸ hm₁ (Set.left_mem_Icc.mpr hlt_lamμ.1.le) ht ht.1,
      hΦ₁_1 ▸ hm₁ ht (Set.right_mem_Icc.mpr hlt_lamμ.1.le) ht.2⟩
  have hmaps₂ : MapsTo Φ₂ (Set.Icc (hypCoord₂ lam) (hypCoord₂ μ))
      (Set.Icc (hypCoord₂ α) (hypCoord₂ β)) := fun s hs ↦
    ⟨hΦ₂_0 ▸ hm₂ (Set.left_mem_Icc.mpr hlt_lamμ.2.le) hs hs.1,
      hΦ₂_1 ▸ hm₂ hs (Set.right_mem_Icc.mpr hlt_lamμ.2.le) hs.2⟩
  have hsurj₁ : Φ₁ '' Set.Icc (hypCoord₁ lam) (hypCoord₁ μ) =
      Set.Icc (hypCoord₁ α) (hypCoord₁ β) := by
    refine Subset.antisymm (hmaps₁.image_subset) ?_
    rw [← hΦ₁_0, ← hΦ₁_1]
    exact intermediate_value_Icc hlt_lamμ.1.le hΦ₁_cont
  have hsurj₂ : Φ₂ '' Set.Icc (hypCoord₂ lam) (hypCoord₂ μ) =
      Set.Icc (hypCoord₂ α) (hypCoord₂ β) := by
    refine Subset.antisymm (hmaps₂.image_subset) ?_
    rw [← hΦ₂_0, ← hΦ₂_1]
    exact intermediate_value_Icc hlt_lamμ.2.le hΦ₂_cont
  have hbv₁ : BoundedVariationOn (γ₁ ∘ Φ₁) (Set.Icc (hypCoord₁ lam) (hypCoord₁ μ)) :=
    ne_top_of_le_ne_top hγ₁_bv (eVariationOn_comp_monotoneOn_le hm₁ hmaps₁)
  have hbv₂ : BoundedVariationOn (γ₂ ∘ Φ₂) (Set.Icc (hypCoord₂ lam) (hypCoord₂ μ)) :=
    ne_top_of_le_ne_top hγ₂_bv (eVariationOn_comp_monotoneOn_le hm₂ hmaps₂)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hcomp_eq]
    exact (isDPath_iff_exists_continuousOn hlamμ.le).mpr
      ⟨γ₁ ∘ Φ₁, γ₂ ∘ Φ₂, hΓ_cont.1.comp hΦ₁_cont hmaps₁, hΓ_cont.2.comp hΦ₂_cont hmaps₂,
        Set.eqOn_refl _ _⟩
  · rw [hcomp_eq]
    exact (isDBoundedVariation_iff_components _ _ hlamμ).mpr ⟨hbv₁, hbv₂⟩
  · rw [hcomp_eq, dPathTrace_mkProductHypFun, dPathTrace_mkProductHypFun,
      Set.image_comp, Set.image_comp, hsurj₁, hsurj₂]
  · rw [dPathLength, dPathLength, hcomp_eq,
      dTotalVariation_eq_components _ _ hlamμ hbv₁ hbv₂,
      dTotalVariation_eq_components _ _ hαβ hγ₁_bv hγ₂_bv, le_iff_hypCoord]
    simp only [hypCoord₁_smul_dE₁_add_smul_dE₂, hypCoord₂_smul_dE₁_add_smul_dE₂]
    refine ⟨ENNReal.toReal_mono hγ₁_bv (eVariationOn_comp_monotoneOn_le hm₁ hmaps₁),
      ENNReal.toReal_mono hγ₂_bv (eVariationOn_comp_monotoneOn_le hm₂ hmaps₂)⟩

/-- Invariance of bicomplex line integrals under continuous `\mathbb{D}`-monotone increasing
product-type reparametrizations: `\int_{\Gamma} f = \int_{\Gamma \circ \Phi} f`. -/
theorem bicomplexLineIntegral_comp_monotone {f₁ f₂ : ℂ → ℂ} {γ₁ γ₂ : ℝ → ℂ} {Φ₁ Φ₂ : ℝ → ℝ}
    {α β lam μ : Hyperbolic} (hαβ : IsNondegenerateDInterval α β)
    (hlamμ : IsNondegenerateDInterval lam μ)
    (hΓ : IsRectifiableDPath (mkProductHypFun γ₁ γ₂) α β)
    (hΦ₁_cont : ContinuousOn Φ₁ (Set.Icc (hypCoord₁ lam) (hypCoord₁ μ)))
    (hΦ₂_cont : ContinuousOn Φ₂ (Set.Icc (hypCoord₂ lam) (hypCoord₂ μ)))
    (hΦ_mono : IsDMonotoneIncreasingOn
      (fun τ ↦ Φ₁ (hypCoord₁ τ) • dE₁ + Φ₂ (hypCoord₂ τ) • dE₂) (dIcc lam μ))
    (hΦlam : Φ₁ (hypCoord₁ lam) • dE₁ + Φ₂ (hypCoord₂ lam) • dE₂ = α)
    (hΦμ : Φ₁ (hypCoord₁ μ) • dE₁ + Φ₂ (hypCoord₂ μ) • dE₂ = β)
    (hf : IsDContinuousBCOn (mkProductBCFun f₁ f₂)
      (dPathTrace (mkProductHypFun γ₁ γ₂) α β)) :
    bicomplexLineIntegral (mkProductBCFun f₁ f₂) (mkProductHypFun γ₁ γ₂) α β =
      bicomplexLineIntegral (mkProductBCFun f₁ f₂)
        (mkProductHypFun γ₁ γ₂ ∘ fun τ ↦ Φ₁ (hypCoord₁ τ) • dE₁ + Φ₂ (hypCoord₂ τ) • dE₂)
        lam μ := by
  let Φ : Hyperbolic → Hyperbolic := fun τ ↦ Φ₁ (hypCoord₁ τ) • dE₁ + Φ₂ (hypCoord₂ τ) • dE₂
  obtain ⟨hΓΦ, htrace, _⟩ :=
    isRectifiableDPath_comp_of_isDMonotoneIncreasingOn
      hαβ hlamμ hΓ hΦ₁_cont hΦ₂_cont hΦ_mono hΦlam hΦμ
  have hlt_αβ := (isNondegenerateDInterval_iff α β).mp hαβ
  have hlt_lamμ := (isNondegenerateDInterval_iff lam μ).mp hlamμ
  have hne₁ := Set.nonempty_Icc.mpr hlt_αβ.1.le
  have hne₂ := Set.nonempty_Icc.mpr hlt_αβ.2.le
  have hΓ_cont := hΓ.1.2
  rw [dIcc_eq_hypProductSet, isDContinuousHypOn_mkProductHypFun_iff hne₁ hne₂] at hΓ_cont
  obtain ⟨hγ₁_bv, hγ₂_bv⟩ := (isDBoundedVariation_iff_components γ₁ γ₂ hαβ).mp hΓ.2
  obtain ⟨hm₁, hm₂⟩ := (isDMonotoneIncreasingOn_mkProduct_iff hlamμ.le).mp hΦ_mono
  have hΦ₁_0 : Φ₁ (hypCoord₁ lam) = hypCoord₁ α := by
    simpa [Φ] using congrArg hypCoord₁ hΦlam
  have hΦ₂_0 : Φ₂ (hypCoord₂ lam) = hypCoord₂ α := by
    simpa [Φ] using congrArg hypCoord₂ hΦlam
  have hΦ₁_1 : Φ₁ (hypCoord₁ μ) = hypCoord₁ β := by
    simpa [Φ] using congrArg hypCoord₁ hΦμ
  have hΦ₂_1 : Φ₂ (hypCoord₂ μ) = hypCoord₂ β := by
    simpa [Φ] using congrArg hypCoord₂ hΦμ
  have hf_cont : IsDContinuousBCOn (mkProductBCFun f₁ f₂)
      (bcProductSet (γ₁ '' Set.Icc (hypCoord₁ α) (hypCoord₁ β))
        (γ₂ '' Set.Icc (hypCoord₂ α) (hypCoord₂ β))) := by
    rwa [← dPathTrace_mkProductHypFun γ₁ γ₂ α β]
  have hf₁_cont : ContinuousOn f₁ (γ₁ '' Set.Icc (hypCoord₁ α) (hypCoord₁ β)) :=
    continuousOn_fst_of_isDContinuousBCOn (hne₂.image γ₂) hf_cont
  have hf₂_cont : ContinuousOn f₂ (γ₂ '' Set.Icc (hypCoord₂ α) (hypCoord₂ β)) :=
    continuousOn_snd_of_isDContinuousBCOn (hne₁.image γ₁) hf_cont
  have hcomp_eq : mkProductHypFun γ₁ γ₂ ∘ Φ = mkProductHypFun (γ₁ ∘ Φ₁) (γ₂ ∘ Φ₂) := by
    funext τ; apply ext_bcCoord <;> simp [Φ]
  have hΓΦ' : IsRectifiableDPath (mkProductHypFun (γ₁ ∘ Φ₁) (γ₂ ∘ Φ₂)) lam μ := by
    rwa [← hcomp_eq]
  have hf' : IsDContinuousBCOn (mkProductBCFun f₁ f₂)
      (dPathTrace (mkProductHypFun (γ₁ ∘ Φ₁) (γ₂ ∘ Φ₂)) lam μ) := by
    rwa [← hcomp_eq, htrace]
  rw [bicomplexLineIntegral_mkProductHypFun hαβ hΓ hf, hcomp_eq,
    bicomplexLineIntegral_mkProductHypFun hlamμ hΓΦ' hf',
    (complexLineIntegral_comp_monotone hlt_lamμ.1.le hΦ₁_cont hm₁ hΦ₁_0 hΦ₁_1
      (hf₁_cont.comp hΓ_cont.1 (Set.mapsTo_image _ _)) hγ₁_bv).symm,
    (complexLineIntegral_comp_monotone hlt_lamμ.2.le hΦ₂_cont hm₂ hΦ₂_0 hΦ₂_1
      (hf₂_cont.comp hΓ_cont.2 (Set.mapsTo_image _ _)) hγ₂_bv).symm]

/-! ### 3. Cumulative `𝔻`-variation `(\Gamma)_{\tau}` and arclength integrals (Eqs. (3)–(5)) -/

/-- Total `𝔻`-variation on a degenerate point interval `[α, α]_𝔻` vanishes. -/
private lemma dTotalVariation_self (Γ : Hyperbolic → Bicomplex) (α : Hyperbolic) :
    dTotalVariation Γ α α = 0 := by
  have hemp : IsEmpty (DPartition α α) := ⟨fun P ↦ by
    have hne : Fin.last P.n ≠ 0 := fun h ↦ Nat.ne_of_gt P.hn (congrArg Fin.val h)
    have hlt := P.strictMono_coord₁ (Fin.pos_of_ne_zero hne)
    dsimp only at hlt
    rw [P.pts_zero, P.pts_last] at hlt
    exact lt_irrefl _ hlt⟩
  simp [dTotalVariation_def, dSup_def, hypSetProj₁_eq_image, hypSetProj₂_eq_image,
    Set.range_eq_empty]

/-- Cumulative `\mathbb{D}`-variation `(\Gamma)_{\tau} = V(\Gamma; [\alpha, \tau]_{\mathbb{D}})`
of `\Gamma` from `\alpha` to `\tau`. -/
def dVariationFromTo (Γ : Hyperbolic → Bicomplex) (α τ : Hyperbolic) : Hyperbolic :=
  dTotalVariation Γ α τ

/-- Idempotent decomposition of cumulative `\mathbb{D}`-variation: for
`\Gamma = \gamma_1\mathbf{e}_1 + \gamma_2\mathbf{e}_2` of `\mathbb{D}`-bounded variation on
nondegenerate `[\alpha, \beta]_{\mathbb{D}}` and
`\alpha \prec_{\mathbb{D}} \tau \preceq_{\mathbb{D}} \beta`,
`(\Gamma)_{\tau} = (\gamma_1)_{\tau_1}\mathbf{e}_1 + (\gamma_2)_{\tau_2}\mathbf{e}_2`. -/
theorem dVariationFromTo_mkProductHypFun {γ₁ γ₂ : ℝ → ℂ} {α β τ : Hyperbolic}
    (hαβ : IsNondegenerateDInterval α β) (hατ : IsNondegenerateDInterval α τ) (hτβ : τ ≤ β)
    (hΓ : IsDBoundedVariation (mkProductHypFun γ₁ γ₂) α β) :
    dVariationFromTo (mkProductHypFun γ₁ γ₂) α τ =
      variationOnFromTo γ₁ (Set.Icc (hypCoord₁ α) (hypCoord₁ β)) (hypCoord₁ α) (hypCoord₁ τ) • dE₁ +
        variationOnFromTo γ₂ (Set.Icc (hypCoord₂ α) (hypCoord₂ β))
          (hypCoord₂ α) (hypCoord₂ τ) • dE₂ := by
  have hlt := (isNondegenerateDInterval_iff α τ).mp hατ
  have hτβ_c := (le_iff_hypCoord _ _).mp hτβ
  obtain ⟨hγ₁_bv, hγ₂_bv⟩ := (isDBoundedVariation_iff_components γ₁ γ₂ hαβ).mp hΓ
  have hsub₁ : Set.Icc (hypCoord₁ α) (hypCoord₁ τ) ⊆ Set.Icc (hypCoord₁ α) (hypCoord₁ β) :=
    Set.Icc_subset_Icc_right hτβ_c.1
  have hsub₂ : Set.Icc (hypCoord₂ α) (hypCoord₂ τ) ⊆ Set.Icc (hypCoord₂ α) (hypCoord₂ β) :=
    Set.Icc_subset_Icc_right hτβ_c.2
  rw [dVariationFromTo,
    dTotalVariation_eq_components γ₁ γ₂ hατ (hγ₁_bv.mono hsub₁) (hγ₂_bv.mono hsub₂)]
  apply ext_hypCoord
  · simp only [hypCoord₁_smul_dE₁_add_smul_dE₂]
    rw [variationOnFromTo.eq_of_le _ _ hlt.1.le, Set.inter_eq_right.mpr hsub₁]
  · simp only [hypCoord₂_smul_dE₁_add_smul_dE₂]
    rw [variationOnFromTo.eq_of_le _ _ hlt.2.le, Set.inter_eq_right.mpr hsub₂]

/-- The bicomplex arclength integral
`\int_{\Gamma} f |dz|_{\mathbb{D}} =`
`\int_{[\alpha, \beta]_{\mathbb{D}}} f(\Gamma(\tau))\, d(\Gamma)_{\tau}`
with respect to the cumulative `\mathbb{D}`-variation `(\Gamma)_{\tau}`. -/
def bicomplexArclengthIntegral (f : Bicomplex → Bicomplex) (Γ : Hyperbolic → Bicomplex)
    (α β : Hyperbolic) : Bicomplex :=
  bicomplexStieltjesIntegral (f ∘ Γ) (fun τ ↦ hypToBicomplex (dVariationFromTo Γ α τ)) α β

/-- Unfolding formula for `bicomplexArclengthIntegral`. -/
theorem bicomplexArclengthIntegral_def (f : Bicomplex → Bicomplex) (Γ : Hyperbolic → Bicomplex)
    (α β : Hyperbolic) :
    bicomplexArclengthIntegral f Γ α β =
      bicomplexStieltjesIntegral (f ∘ Γ) (fun τ ↦ hypToBicomplex (dVariationFromTo Γ α τ)) α β :=
  rfl

/-- Idempotent decomposition of the bicomplex arclength integral:
`\int_{\Gamma} f |dz|_{\mathbb{D}} =`
`(\int_{\gamma_1} f_1 |dz_1|)\mathbf{e}_1 + (\int_{\gamma_2} f_2 |dz_2|)\mathbf{e}_2`. -/
theorem bicomplexArclengthIntegral_mkProductHypFun {f₁ f₂ : ℂ → ℂ} {γ₁ γ₂ : ℝ → ℂ}
    {α β : Hyperbolic} (hαβ : IsNondegenerateDInterval α β)
    (hΓ : IsRectifiableDPath (mkProductHypFun γ₁ γ₂) α β)
    (hf : IsDContinuousBCOn (mkProductBCFun f₁ f₂)
      (dPathTrace (mkProductHypFun γ₁ γ₂) α β)) :
    bicomplexArclengthIntegral (mkProductBCFun f₁ f₂) (mkProductHypFun γ₁ γ₂) α β =
      complexArclengthIntegral f₁ γ₁ (hypCoord₁ α) (hypCoord₁ β) • bcE₁ +
        complexArclengthIntegral f₂ γ₂ (hypCoord₂ α) (hypCoord₂ β) • bcE₂ := by
  obtain ⟨hlt, hΓ_cont, ⟨hγ₁_bv, hγ₂_bv⟩, hf₁_cont, hf₂_cont⟩ :=
    unpack_product_line_data hαβ hΓ hf
  let v₁ : ℝ → ℂ := fun t ↦ (variationOnFromTo γ₁ (Set.Icc (hypCoord₁ α) (hypCoord₁ β))
    (hypCoord₁ α) t : ℂ)
  let v₂ : ℝ → ℂ := fun s ↦ (variationOnFromTo γ₂ (Set.Icc (hypCoord₂ α) (hypCoord₂ β))
    (hypCoord₂ α) s : ℂ)
  have hbv_v₁ : BoundedVariationOn v₁ (Set.Icc (hypCoord₁ α) (hypCoord₁ β)) := by
    have hmono := variationOnFromTo.monotoneOn hγ₁_bv.locallyBoundedVariationOn
      (Set.left_mem_Icc.mpr hlt.1.le)
    have hbv_r : BoundedVariationOn
        (variationOnFromTo γ₁ (Set.Icc (hypCoord₁ α) (hypCoord₁ β)) (hypCoord₁ α))
        (Set.Icc (hypCoord₁ α) (hypCoord₁ β)) :=
      hmono.boundedVariationOn
        (C := variationOnFromTo γ₁ (Set.Icc (hypCoord₁ α) (hypCoord₁ β))
          (hypCoord₁ α) (hypCoord₁ β)) fun t ht ↦ by
        have h0 : 0 ≤ variationOnFromTo γ₁ (Set.Icc (hypCoord₁ α) (hypCoord₁ β))
            (hypCoord₁ α) t := by
          simpa [variationOnFromTo.self] using
            hmono (Set.left_mem_Icc.mpr hlt.1.le) ht ht.1
        rw [abs_of_nonneg h0]
        exact hmono ht (Set.right_mem_Icc.mpr hlt.1.le) ht.2
    have heq : eVariationOn v₁ (Set.Icc (hypCoord₁ α) (hypCoord₁ β)) =
        eVariationOn (variationOnFromTo γ₁ (Set.Icc (hypCoord₁ α) (hypCoord₁ β)) (hypCoord₁ α))
          (Set.Icc (hypCoord₁ α) (hypCoord₁ β)) := by
      unfold eVariationOn; congr 1; ext ⟨n, u, hu, hmem⟩
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [v₁]
      rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
    change eVariationOn v₁ _ ≠ ⊤; rw [heq]; exact hbv_r
  have hbv_v₂ : BoundedVariationOn v₂ (Set.Icc (hypCoord₂ α) (hypCoord₂ β)) := by
    have hmono := variationOnFromTo.monotoneOn hγ₂_bv.locallyBoundedVariationOn
      (Set.left_mem_Icc.mpr hlt.2.le)
    have hbv_r : BoundedVariationOn
        (variationOnFromTo γ₂ (Set.Icc (hypCoord₂ α) (hypCoord₂ β)) (hypCoord₂ α))
        (Set.Icc (hypCoord₂ α) (hypCoord₂ β)) :=
      hmono.boundedVariationOn
        (C := variationOnFromTo γ₂ (Set.Icc (hypCoord₂ α) (hypCoord₂ β))
          (hypCoord₂ α) (hypCoord₂ β)) fun s hs ↦ by
        have h0 : 0 ≤ variationOnFromTo γ₂ (Set.Icc (hypCoord₂ α) (hypCoord₂ β))
            (hypCoord₂ α) s := by
          simpa [variationOnFromTo.self] using
            hmono (Set.left_mem_Icc.mpr hlt.2.le) hs hs.1
        rw [abs_of_nonneg h0]
        exact hmono hs (Set.right_mem_Icc.mpr hlt.2.le) hs.2
    have heq : eVariationOn v₂ (Set.Icc (hypCoord₂ α) (hypCoord₂ β)) =
        eVariationOn (variationOnFromTo γ₂ (Set.Icc (hypCoord₂ α) (hypCoord₂ β)) (hypCoord₂ α))
          (Set.Icc (hypCoord₂ α) (hypCoord₂ β)) := by
      unfold eVariationOn; congr 1; ext ⟨n, u, hu, hmem⟩
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [v₂]
      rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
    change eVariationOn v₂ _ ≠ ⊤; rw [heq]; exact hbv_r
  have hcomp_f : mkProductBCFun f₁ f₂ ∘ mkProductHypFun γ₁ γ₂ =
      mkProductHypFun (f₁ ∘ γ₁) (f₂ ∘ γ₂) := by
    funext τ; apply ext_bcCoord <;> simp
  have hint_mk := hasBicomplexStieltjesIntegral_mkProductHypFun_of_components hαβ
    (hasComplexStieltjesIntegral_of_continuousOn_boundedVariationOn
      (hf₁_cont.comp hΓ_cont.1 (Set.mapsTo_image _ _)) hbv_v₁)
    (hasComplexStieltjesIntegral_of_continuousOn_boundedVariationOn
      (hf₂_cont.comp hΓ_cont.2 (Set.mapsTo_image _ _)) hbv_v₂)
  rw [bicomplexArclengthIntegral_def, hcomp_f, complexArclengthIntegral_def,
    complexArclengthIntegral_def]
  suffices HasBicomplexStieltjesIntegral (mkProductHypFun (f₁ ∘ γ₁) (f₂ ∘ γ₂))
      (fun τ ↦ hypToBicomplex (dVariationFromTo (mkProductHypFun γ₁ γ₂) α τ)) α β
      (complexStieltjesIntegral (f₁ ∘ γ₁) v₁ (hypCoord₁ α) (hypCoord₁ β) • bcE₁ +
        complexStieltjesIntegral (f₂ ∘ γ₂) v₂ (hypCoord₂ α) (hypCoord₂ β) • bcE₂) from
    this.bicomplexStieltjesIntegral_eq
  rw [hasBicomplexStieltjesIntegral_iff_of_nondegenerate hαβ] at hint_mk ⊢
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := hint_mk ε hε
  refine ⟨δ, hδ, fun P τ hP hτ ↦ ?_⟩
  have hsum_eq : bicomplexStieltjesSum (mkProductHypFun (f₁ ∘ γ₁) (f₂ ∘ γ₂))
      (fun τ ↦ hypToBicomplex (dVariationFromTo (mkProductHypFun γ₁ γ₂) α τ)) P τ =
      bicomplexStieltjesSum (mkProductHypFun (f₁ ∘ γ₁) (f₂ ∘ γ₂))
        (mkProductHypFun v₁ v₂) P τ := by
    rw [bicomplexStieltjesSum_def, bicomplexStieltjesSum_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    have hpt : ∀ i : Fin (P.n + 1),
        hypToBicomplex (dVariationFromTo (mkProductHypFun γ₁ γ₂) α (P.pts i)) =
          mkProductHypFun v₁ v₂ (P.pts i) := by
      intro i
      by_cases hi0 : i = 0
      · subst hi0
        rw [P.pts_zero]
        apply ext_bcCoord
        · simp only [bcCoord₁_hypToBicomplex, bcCoord₁_mkProductHypFun, dVariationFromTo, v₁,
            variationOnFromTo.self]
          rw [dTotalVariation_self]; simp
        · simp only [bcCoord₂_hypToBicomplex, bcCoord₂_mkProductHypFun, dVariationFromTo, v₂,
            variationOnFromTo.self]
          rw [dTotalVariation_self]; simp
      · have hipos : (0 : Fin (P.n + 1)) < i :=
          Fin.pos_iff_ne_zero.mpr hi0
        have hαi : IsNondegenerateDInterval α (P.pts i) := by
          rw [isNondegenerateDInterval_iff]
          refine ⟨?_, ?_⟩
          · have h1 := P.strictMono_coord₁ hipos; dsimp only at h1; rwa [P.pts_zero] at h1
          · have h2 := P.strictMono_coord₂ hipos; dsimp only at h2; rwa [P.pts_zero] at h2
        rw [dVariationFromTo_mkProductHypFun hαβ hαi (P.pts_mem_dIcc i).2 hΓ.2]
        apply ext_bcCoord <;> simp [v₁, v₂]
    rw [hpt k.succ, hpt k.castSucc]
  rw [hsum_eq]; exact H P τ hP hτ

/-! ### 4. Orientation reversal, modulus/ML bounds, and translation (Proposition 7) -/

/-- Reversed hyperbolic path `(-\Gamma)(\tau) = \Gamma(-\tau)` on `[-\beta, -\alpha]_{\mathbb{D}}`.
-/
def dReversePath (Γ : Hyperbolic → Bicomplex) (τ : Hyperbolic) : Bicomplex :=
  Γ (-τ)

/-- Translated hyperbolic path `(\Gamma + c)(\tau) = \Gamma(\tau) + c`. -/
def dTranslatePath (Γ : Hyperbolic → Bicomplex) (c : Bicomplex) (τ : Hyperbolic) : Bicomplex :=
  Γ τ + c

/-- Reversing path orientation negates the bicomplex line integral:
`\int_{\Gamma} f = -\int_{-\Gamma} f`. -/
theorem bicomplexLineIntegral_neg_param {f₁ f₂ : ℂ → ℂ} {γ₁ γ₂ : ℝ → ℂ}
    {α β : Hyperbolic} (hαβ : IsNondegenerateDInterval α β)
    (hΓ : IsRectifiableDPath (mkProductHypFun γ₁ γ₂) α β)
    (hf : IsDContinuousBCOn (mkProductBCFun f₁ f₂)
      (dPathTrace (mkProductHypFun γ₁ γ₂) α β)) :
    bicomplexLineIntegral (mkProductBCFun f₁ f₂) (mkProductHypFun γ₁ γ₂) α β =
      -bicomplexLineIntegral (mkProductBCFun f₁ f₂)
        (dReversePath (mkProductHypFun γ₁ γ₂)) (-β) (-α) := by
  obtain ⟨_, hΓ_cont, ⟨hγ₁_bv, hγ₂_bv⟩, hf₁_cont, hf₂_cont⟩ :=
    unpack_product_line_data hαβ hΓ hf
  have hrev_eq : dReversePath (mkProductHypFun γ₁ γ₂) =
      mkProductHypFun (fun t ↦ γ₁ (-t)) (fun s ↦ γ₂ (-s)) := by
    funext τ; apply ext_bcCoord <;> simp [dReversePath]
  have hneg_αβ : IsNondegenerateDInterval (-β) (-α) := by
    rw [isNondegenerateDInterval_iff] at hαβ ⊢
    simp [hαβ.1, hαβ.2]
  have hrev_bv : IsDBoundedVariation
      (mkProductHypFun (fun t ↦ γ₁ (-t)) (fun s ↦ γ₂ (-s))) (-β) (-α) := by
    rw [isDBoundedVariation_iff_components _ _ hneg_αβ]
    simp only [hypCoord₁_neg, hypCoord₂_neg]
    refine ⟨?_, ?_⟩
    · have himg : (fun t : ℝ ↦ -t) '' Set.Icc (-hypCoord₁ β) (-hypCoord₁ α) =
          Set.Icc (hypCoord₁ α) (hypCoord₁ β) := by simp
      have hanti : AntitoneOn (fun t : ℝ ↦ -t) (Set.Icc (-hypCoord₁ β) (-hypCoord₁ α)) :=
        fun _ _ _ _ h ↦ neg_le_neg h
      change eVariationOn (γ₁ ∘ fun t : ℝ ↦ -t) (Set.Icc (-hypCoord₁ β) (-hypCoord₁ α)) ≠ ⊤
      rw [eVariationOn.comp_eq_of_antitoneOn γ₁ _ hanti, himg]; exact hγ₁_bv
    · have himg : (fun s : ℝ ↦ -s) '' Set.Icc (-hypCoord₂ β) (-hypCoord₂ α) =
          Set.Icc (hypCoord₂ α) (hypCoord₂ β) := by simp
      have hanti : AntitoneOn (fun s : ℝ ↦ -s) (Set.Icc (-hypCoord₂ β) (-hypCoord₂ α)) :=
        fun _ _ _ _ h ↦ neg_le_neg h
      change eVariationOn (γ₂ ∘ fun s : ℝ ↦ -s) (Set.Icc (-hypCoord₂ β) (-hypCoord₂ α)) ≠ ⊤
      rw [eVariationOn.comp_eq_of_antitoneOn γ₂ _ hanti, himg]; exact hγ₂_bv
  have hrev_path : IsRectifiableDPath
      (mkProductHypFun (fun t ↦ γ₁ (-t)) (fun s ↦ γ₂ (-s))) (-β) (-α) := by
    refine ⟨(isDPath_iff_exists_continuousOn hneg_αβ.le).mpr
      ⟨fun t ↦ γ₁ (-t), fun s ↦ γ₂ (-s), ?_, ?_, Set.eqOn_refl _ _⟩, hrev_bv⟩
    · simp only [hypCoord₁_neg]
      exact hΓ_cont.1.comp continuous_neg.continuousOn
        (fun _ ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    · simp only [hypCoord₂_neg]
      exact hΓ_cont.2.comp continuous_neg.continuousOn
        (fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  have htrace_rev : dPathTrace (mkProductHypFun (fun t ↦ γ₁ (-t)) (fun s ↦ γ₂ (-s))) (-β) (-α) =
      dPathTrace (mkProductHypFun γ₁ γ₂) α β := by
    ext w
    simp only [dPathTrace, mem_image, mem_dIcc_iff, le_iff_hypCoord, hypCoord₁_neg, hypCoord₂_neg]
    constructor
    · rintro ⟨τ, ⟨h1, h2⟩, rfl⟩
      refine ⟨-τ, ⟨⟨by simp; linarith [h2.1], by simp; linarith [h2.2]⟩,
        ⟨by simp; linarith [h1.1], by simp; linarith [h1.2]⟩⟩, ?_⟩
      apply ext_bcCoord <;> simp
    · rintro ⟨τ, ⟨h1, h2⟩, rfl⟩
      refine ⟨-τ, ⟨⟨by simp; linarith [h2.1], by simp; linarith [h2.2]⟩,
        ⟨by simp; linarith [h1.1], by simp; linarith [h1.2]⟩⟩, ?_⟩
      apply ext_bcCoord <;> simp
  have hf_rev : IsDContinuousBCOn (mkProductBCFun f₁ f₂)
      (dPathTrace (mkProductHypFun (fun t ↦ γ₁ (-t)) (fun s ↦ γ₂ (-s))) (-β) (-α)) := by
    rwa [htrace_rev]
  rw [bicomplexLineIntegral_mkProductHypFun hαβ hΓ hf, hrev_eq,
    bicomplexLineIntegral_mkProductHypFun hneg_αβ hrev_path hf_rev]
  simp only [hypCoord₁_neg, hypCoord₂_neg,
    complexLineIntegral_neg_param (hf₁_cont.comp hΓ_cont.1 (Set.mapsTo_image _ _)) hγ₁_bv,
    complexLineIntegral_neg_param (hf₂_cont.comp hΓ_cont.2 (Set.mapsTo_image _ _)) hγ₂_bv]
  module

/-- Arclength modulus inequality for bicomplex line integrals:
`\left|\int_{\Gamma} f\right|_{\mathbb{D}} \preceq_{\mathbb{D}}
\left|\int_{\Gamma} |f|_{\mathbb{D}}\, |dz|_{\mathbb{D}}\right|_{\mathbb{D}}`. -/
theorem dModulus_bicomplexLineIntegral_le_dModulus_arclength {f₁ f₂ : ℂ → ℂ} {γ₁ γ₂ : ℝ → ℂ}
    {α β : Hyperbolic} (hαβ : IsNondegenerateDInterval α β)
    (hΓ : IsRectifiableDPath (mkProductHypFun γ₁ γ₂) α β)
    (hf : IsDContinuousBCOn (mkProductBCFun f₁ f₂)
      (dPathTrace (mkProductHypFun γ₁ γ₂) α β)) :
    dModulus (bicomplexLineIntegral (mkProductBCFun f₁ f₂) (mkProductHypFun γ₁ γ₂) α β) ≤
      dModulus (bicomplexArclengthIntegral
        (fun z ↦ hypToBicomplex (dModulus (mkProductBCFun f₁ f₂ z)))
        (mkProductHypFun γ₁ γ₂) α β) := by
  obtain ⟨hlt, hΓ_cont, ⟨hγ₁_bv, hγ₂_bv⟩, hf₁_cont, hf₂_cont⟩ :=
    unpack_product_line_data hαβ hΓ hf
  have hmod_eq : (fun z ↦ hypToBicomplex (dModulus (mkProductBCFun f₁ f₂ z))) =
      mkProductBCFun (fun z ↦ (‖f₁ z‖ : ℂ)) (fun z ↦ (‖f₂ z‖ : ℂ)) := by
    funext z; apply ext_bcCoord <;> simp
  have hmod_cont : IsDContinuousBCOn
      (mkProductBCFun (fun z ↦ (‖f₁ z‖ : ℂ)) (fun z ↦ (‖f₂ z‖ : ℂ)))
      (dPathTrace (mkProductHypFun γ₁ γ₂) α β) := by
    rw [← hmod_eq, isDContinuousBCOn_iff_continuousOn]
    rw [isDContinuousBCOn_iff_continuousOn] at hf
    have hcont_mod : Continuous (fun w : Bicomplex ↦ hypToBicomplex (dModulus w)) := by
      have h1 : Continuous (fun w : Bicomplex ↦ ((‖bcCoord₁ w‖ : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_norm.comp continuous_bcCoord₁)
      have h2 : Continuous (fun w : Bicomplex ↦ ((‖bcCoord₂ w‖ : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_norm.comp continuous_bcCoord₂)
      exact (homeomorph_bcIdempEquiv.symm.continuous.comp (h1.prodMk h2)).congr fun w ↦ by
        apply ext_bcCoord <;> simp [homeomorph_bcIdempEquiv_symm_apply]
    exact hcont_mod.comp_continuousOn hf
  rw [bicomplexLineIntegral_mkProductHypFun hαβ hΓ hf, hmod_eq,
    bicomplexArclengthIntegral_mkProductHypFun hαβ hΓ hmod_cont, le_iff_hypCoord]
  simp only [hypCoord₁_dModulus, hypCoord₂_dModulus, bcCoord₁_smul_bcE₁_add_smul_bcE₂,
    bcCoord₂_smul_bcE₁_add_smul_bcE₂]
  have hb₁ := norm_complexLineIntegral_le_re_complexArclengthIntegral hlt.1.le hΓ_cont.1 hγ₁_bv
    hf₁_cont
  have hb₂ := norm_complexLineIntegral_le_re_complexArclengthIntegral hlt.2.le hΓ_cont.2 hγ₂_bv
    hf₂_cont
  exact ⟨hb₁.trans (Complex.re_le_norm _), hb₂.trans (Complex.re_le_norm _)⟩

/-- Hyperbolic `ML`-bound for bicomplex line integrals:
`\left|\int_{\Gamma} f\right|_{\mathbb{D}} \preceq_{\mathbb{D}}
V(\Gamma) \sup_{\mathbb{D}} \{|f(z)|_{\mathbb{D}} : z \in \{\Gamma\}\}`. -/
theorem dModulus_bicomplexLineIntegral_le_mul_dSup {f₁ f₂ : ℂ → ℂ} {γ₁ γ₂ : ℝ → ℂ}
    {α β : Hyperbolic} (hαβ : IsNondegenerateDInterval α β)
    (hΓ : IsRectifiableDPath (mkProductHypFun γ₁ γ₂) α β)
    (hf : IsDContinuousBCOn (mkProductBCFun f₁ f₂)
      (dPathTrace (mkProductHypFun γ₁ γ₂) α β)) :
    dModulus (bicomplexLineIntegral (mkProductBCFun f₁ f₂) (mkProductHypFun γ₁ γ₂) α β) ≤
      dPathLength (mkProductHypFun γ₁ γ₂) α β *
        dSup (dModulus ∘ mkProductBCFun f₁ f₂ '' dPathTrace (mkProductHypFun γ₁ γ₂) α β) := by
  obtain ⟨hlt, hΓ_cont, ⟨hγ₁_bv, hγ₂_bv⟩, hf₁_cont, hf₂_cont⟩ :=
    unpack_product_line_data hαβ hΓ hf
  have hne₁ := Set.nonempty_Icc.mpr hlt.1.le
  have hne₂ := Set.nonempty_Icc.mpr hlt.2.le
  have hp₁ : hypSetProj₁
      (dModulus ∘ mkProductBCFun f₁ f₂ '' dPathTrace (mkProductHypFun γ₁ γ₂) α β) =
      (fun z ↦ ‖f₁ z‖) '' (γ₁ '' Set.Icc (hypCoord₁ α) (hypCoord₁ β)) := by
    rw [hypSetProj₁_eq_image, dPathTrace_mkProductHypFun γ₁ γ₂ α β]
    ext r
    simp only [mem_image, Function.comp_apply, mem_bcProductSet_iff]
    constructor
    · rintro ⟨_, ⟨w, ⟨hw₁, _⟩, rfl⟩, rfl⟩
      exact ⟨bcCoord₁ w, hw₁, by simp⟩
    · rintro ⟨z₁, hz₁, rfl⟩
      obtain ⟨z₂, hz₂⟩ := hne₂.image γ₂
      refine ⟨dModulus (mkProductBCFun f₁ f₂ (z₁ • bcE₁ + z₂ • bcE₂)),
        ⟨z₁ • bcE₁ + z₂ • bcE₂, ⟨by simpa using hz₁, by simpa using hz₂⟩, rfl⟩, ?_⟩
      simp
  have hp₂ : hypSetProj₂
      (dModulus ∘ mkProductBCFun f₁ f₂ '' dPathTrace (mkProductHypFun γ₁ γ₂) α β) =
      (fun z ↦ ‖f₂ z‖) '' (γ₂ '' Set.Icc (hypCoord₂ α) (hypCoord₂ β)) := by
    rw [hypSetProj₂_eq_image, dPathTrace_mkProductHypFun γ₁ γ₂ α β]
    ext r
    simp only [mem_image, Function.comp_apply, mem_bcProductSet_iff]
    constructor
    · rintro ⟨_, ⟨w, ⟨_, hw₂⟩, rfl⟩, rfl⟩
      exact ⟨bcCoord₂ w, hw₂, by simp⟩
    · rintro ⟨z₂, hz₂, rfl⟩
      obtain ⟨z₁, hz₁⟩ := hne₁.image γ₁
      refine ⟨dModulus (mkProductBCFun f₁ f₂ (z₁ • bcE₁ + z₂ • bcE₂)),
        ⟨z₁ • bcE₁ + z₂ • bcE₂, ⟨by simpa using hz₁, by simpa using hz₂⟩, rfl⟩, ?_⟩
      simp
  rw [bicomplexLineIntegral_mkProductHypFun hαβ hΓ hf, dPathLength,
    dTotalVariation_eq_components γ₁ γ₂ hαβ hγ₁_bv hγ₂_bv, le_iff_hypCoord]
  simp only [hypCoord₁_dModulus, hypCoord₂_dModulus, bcCoord₁_smul_bcE₁_add_smul_bcE₂,
    bcCoord₂_smul_bcE₁_add_smul_bcE₂, hypCoord₁_mul, hypCoord₂_mul,
    hypCoord₁_smul_dE₁_add_smul_dE₂, hypCoord₂_smul_dE₁_add_smul_dE₂,
    hypCoord₁_dSup, hypCoord₂_dSup, hp₁, hp₂]
  refine ⟨?_, ?_⟩
  · rw [mul_comm]
    exact norm_complexLineIntegral_le_mul_sSup hlt.1.le hΓ_cont.1 hγ₁_bv hf₁_cont
  · rw [mul_comm]
    exact norm_complexLineIntegral_le_mul_sSup hlt.2.le hΓ_cont.2 hγ₂_bv hf₂_cont

/-- Translation invariance of bicomplex line integrals:
`\int_{\Gamma} f(z)\, dz = \int_{\Gamma + c} f(z - c)\, dz`. -/
theorem bicomplexLineIntegral_add_const {f₁ f₂ : ℂ → ℂ} {γ₁ γ₂ : ℝ → ℂ}
    {α β : Hyperbolic} (hαβ : IsNondegenerateDInterval α β)
    (hΓ : IsRectifiableDPath (mkProductHypFun γ₁ γ₂) α β) (c : Bicomplex)
    (hf : IsDContinuousBCOn (mkProductBCFun f₁ f₂)
      (dPathTrace (mkProductHypFun γ₁ γ₂) α β)) :
    bicomplexLineIntegral (mkProductBCFun f₁ f₂) (mkProductHypFun γ₁ γ₂) α β =
      bicomplexLineIntegral (fun z ↦ mkProductBCFun f₁ f₂ (z - c))
        (dTranslatePath (mkProductHypFun γ₁ γ₂) c) α β := by
  obtain ⟨_, hΓ_cont, ⟨hγ₁_bv, hγ₂_bv⟩, _, _⟩ :=
    unpack_product_line_data hαβ hΓ hf
  have htr_path : dTranslatePath (mkProductHypFun γ₁ γ₂) c =
      mkProductHypFun (fun t ↦ γ₁ t + bcCoord₁ c) (fun s ↦ γ₂ s + bcCoord₂ c) := by
    funext τ; apply ext_bcCoord <;> simp [dTranslatePath]
  have htr_fun : (fun z ↦ mkProductBCFun f₁ f₂ (z - c)) =
      mkProductBCFun (fun z ↦ f₁ (z - bcCoord₁ c)) (fun z ↦ f₂ (z - bcCoord₂ c)) := by
    funext z; apply ext_bcCoord <;> simp
  have htr_bv : IsDBoundedVariation
      (mkProductHypFun (fun t ↦ γ₁ t + bcCoord₁ c) (fun s ↦ γ₂ s + bcCoord₂ c)) α β := by
    rw [isDBoundedVariation_iff_components _ _ hαβ]
    have hbv₁ : BoundedVariationOn (fun t ↦ γ₁ t + bcCoord₁ c)
        (Set.Icc (hypCoord₁ α) (hypCoord₁ β)) := by
      have heq : eVariationOn (fun t ↦ γ₁ t + bcCoord₁ c)
          (Set.Icc (hypCoord₁ α) (hypCoord₁ β)) =
          eVariationOn γ₁ (Set.Icc (hypCoord₁ α) (hypCoord₁ β)) := by
        unfold eVariationOn; congr 1; ext ⟨n, u, hu, hmem⟩
        exact Finset.sum_congr rfl fun i _ ↦ edist_add_right _ _ _
      change eVariationOn _ _ ≠ ⊤; rw [heq]; exact hγ₁_bv
    have hbv₂ : BoundedVariationOn (fun s ↦ γ₂ s + bcCoord₂ c)
        (Set.Icc (hypCoord₂ α) (hypCoord₂ β)) := by
      have heq : eVariationOn (fun s ↦ γ₂ s + bcCoord₂ c)
          (Set.Icc (hypCoord₂ α) (hypCoord₂ β)) =
          eVariationOn γ₂ (Set.Icc (hypCoord₂ α) (hypCoord₂ β)) := by
        unfold eVariationOn; congr 1; ext ⟨n, u, hu, hmem⟩
        exact Finset.sum_congr rfl fun i _ ↦ edist_add_right _ _ _
      change eVariationOn _ _ ≠ ⊤; rw [heq]; exact hγ₂_bv
    exact ⟨hbv₁, hbv₂⟩
  have htr_rect : IsRectifiableDPath
      (mkProductHypFun (fun t ↦ γ₁ t + bcCoord₁ c) (fun s ↦ γ₂ s + bcCoord₂ c)) α β :=
    ⟨(isDPath_iff_exists_continuousOn hαβ.le).mpr
      ⟨fun t ↦ γ₁ t + bcCoord₁ c, fun s ↦ γ₂ s + bcCoord₂ c,
        hΓ_cont.1.add continuousOn_const, hΓ_cont.2.add continuousOn_const,
        Set.eqOn_refl _ _⟩, htr_bv⟩
  have hsub_c : Continuous (fun z : Bicomplex ↦ z - c) := by
    refine (homeomorph_bcIdempEquiv.symm.continuous.comp
      ((continuous_bcCoord₁.sub (continuous_const (y := bcCoord₁ c))).prodMk
        (continuous_bcCoord₂.sub (continuous_const (y := bcCoord₂ c))))).congr fun z ↦ ?_
    apply ext_bcCoord <;> simp [homeomorph_bcIdempEquiv_symm_apply]
  have hf_tr_cont : IsDContinuousBCOn
      (mkProductBCFun (fun z ↦ f₁ (z - bcCoord₁ c)) (fun z ↦ f₂ (z - bcCoord₂ c)))
      (dPathTrace
        (mkProductHypFun (fun t ↦ γ₁ t + bcCoord₁ c) (fun s ↦ γ₂ s + bcCoord₂ c)) α β) := by
    rw [← htr_fun, ← htr_path, isDContinuousBCOn_iff_continuousOn]
    rw [isDContinuousBCOn_iff_continuousOn] at hf
    exact hf.comp hsub_c.continuousOn
      fun _ ⟨τ, hτ, hw⟩ ↦ hw ▸ by simp [dTranslatePath, dPathTrace, mem_image_of_mem _ hτ]
  rw [bicomplexLineIntegral_mkProductHypFun hαβ hΓ hf, htr_fun, htr_path,
    bicomplexLineIntegral_mkProductHypFun hαβ htr_rect hf_tr_cont]
  congr 1
  · congr 1
    rw [complexLineIntegral_add_const (bcCoord₁ c)]
    simp [complexLineIntegral_def]
  · congr 1
    rw [complexLineIntegral_add_const (bcCoord₂ c)]
    simp [complexLineIntegral_def]

/-! ### 5. Primitives and Fundamental Theorem of Calculus (Def 17, Rem 7, Thm 3, Cor 1) -/

/-- On a product-type open set `G = G_1 \mathbf{e}_1 + G_2 \mathbf{e}_2 \subseteq \mathbb{BC}`, a
product-type function `F = F_1 \mathbf{e}_1 + F_2 \mathbf{e}_2` is a product-type primitive of
`f = f_1 \mathbf{e}_1 + f_2 \mathbf{e}_2` on `G` if `F_1'(z_1) = f_1(z_1)` for all `z_1 \in G_1`
and `F_2'(z_2) = f_2(z_2)` for all `z_2 \in G_2`. -/
def IsProductTypePrimitiveOn (F₁ F₂ f₁ f₂ : ℂ → ℂ) (G₁ G₂ : Set ℂ) : Prop :=
  (∀ z₁ ∈ G₁, HasDerivAt F₁ (f₁ z₁) z₁) ∧ (∀ z₂ ∈ G₂, HasDerivAt F₂ (f₂ z₂) z₂)

/-- Fundamental Theorem of Calculus for bicomplex line integrals along arbitrary rectifiable
`\mathbb{D}`-paths in a product-type open set `G = G_1 \mathbf{e}_1 + G_2 \mathbf{e}_2`:
`\int_{\Gamma} f = F(\Gamma(\beta)) - F(\Gamma(\alpha))`. -/
theorem bicomplexLineIntegral_eq_sub_of_primitive {F₁ F₂ f₁ f₂ : ℂ → ℂ} {γ₁ γ₂ : ℝ → ℂ}
    {G₁ G₂ : Set ℂ} {α β : Hyperbolic} (hαβ : IsNondegenerateDInterval α β)
    (hG : IsDOpen (bcProductSet G₁ G₂))
    (hΓ : IsRectifiableDPath (mkProductHypFun γ₁ γ₂) α β)
    (hΓG : dPathTrace (mkProductHypFun γ₁ γ₂) α β ⊆ bcProductSet G₁ G₂)
    (hf : IsDContinuousBCOn (mkProductBCFun f₁ f₂) (bcProductSet G₁ G₂))
    (hF : IsProductTypePrimitiveOn F₁ F₂ f₁ f₂ G₁ G₂) :
    bicomplexLineIntegral (mkProductBCFun f₁ f₂) (mkProductHypFun γ₁ γ₂) α β =
      mkProductBCFun F₁ F₂ (mkProductHypFun γ₁ γ₂ β) -
        mkProductBCFun F₁ F₂ (mkProductHypFun γ₁ γ₂ α) := by
  have hlt := (isNondegenerateDInterval_iff α β).mp hαβ
  have hne₁ := Set.nonempty_Icc.mpr hlt.1.le
  have hne₂ := Set.nonempty_Icc.mpr hlt.2.le
  have hΓ_cont := hΓ.1.2
  rw [dIcc_eq_hypProductSet, isDContinuousHypOn_mkProductHypFun_iff hne₁ hne₂] at hΓ_cont
  obtain ⟨hγ₁_bv, hγ₂_bv⟩ := (isDBoundedVariation_iff_components γ₁ γ₂ hαβ).mp hΓ.2
  have hsub₁ : γ₁ '' Set.Icc (hypCoord₁ α) (hypCoord₁ β) ⊆ G₁ := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨s, hs⟩ := hne₂
    have hτ_mem : t • dE₁ + s • dE₂ ∈ dIcc α β := by
      rw [mem_dIcc_iff, le_iff_hypCoord, le_iff_hypCoord]
      simp [ht.1, ht.2, hs.1, hs.2]
    have hmem := hΓG (mem_image_of_mem (mkProductHypFun γ₁ γ₂) hτ_mem)
    simpa [mem_bcProductSet_iff] using hmem.1
  have hsub₂ : γ₂ '' Set.Icc (hypCoord₂ α) (hypCoord₂ β) ⊆ G₂ := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨t, ht⟩ := hne₁
    have hτ_mem : t • dE₁ + s • dE₂ ∈ dIcc α β := by
      rw [mem_dIcc_iff, le_iff_hypCoord, le_iff_hypCoord]
      simp [ht.1, ht.2, hs.1, hs.2]
    have hmem := hΓG (mem_image_of_mem (mkProductHypFun γ₁ γ₂) hτ_mem)
    simpa [mem_bcProductSet_iff] using hmem.2
  have hG₁_ne : G₁.Nonempty := (hne₁.image γ₁).mono hsub₁
  have hG₂_ne : G₂.Nonempty := (hne₂.image γ₂).mono hsub₂
  obtain ⟨hG₁_open, hG₂_open⟩ := (isDOpen_bcProductSet_iff hG₁_ne hG₂_ne).mp hG
  have hf₁_cont : ContinuousOn f₁ G₁ := continuousOn_fst_of_isDContinuousBCOn hG₂_ne hf
  have hf₂_cont : ContinuousOn f₂ G₂ := continuousOn_snd_of_isDContinuousBCOn hG₁_ne hf
  rw [isDContinuousBCOn_iff_continuousOn] at hf
  have hf_trace : IsDContinuousBCOn (mkProductBCFun f₁ f₂)
      (dPathTrace (mkProductHypFun γ₁ γ₂) α β) :=
    (isDContinuousBCOn_iff_continuousOn _ _).mpr (hf.mono hΓG)
  rw [bicomplexLineIntegral_mkProductHypFun hαβ hΓ hf_trace,
    complexLineIntegral_eq_sub_of_hasDerivAt hlt.1.le hG₁_open hF.1 hf₁_cont hΓ_cont.1
      hγ₁_bv hsub₁,
    complexLineIntegral_eq_sub_of_hasDerivAt hlt.2.le hG₂_open hF.2 hf₂_cont hΓ_cont.2
      hγ₂_bv hsub₂]
  apply ext_bcCoord <;> simp

/-- Along any closed rectifiable `\mathbb{D}`-path (`\Gamma(\alpha) = \Gamma(\beta)`) in a
product-type open set `G`, the bicomplex line integral of a product-type `\mathbb{D}`-continuous
function possessing a product-type primitive vanishes: `\int_{\Gamma} f = 0`. -/
theorem bicomplexLineIntegral_eq_zero_of_closed {F₁ F₂ f₁ f₂ : ℂ → ℂ} {γ₁ γ₂ : ℝ → ℂ}
    {G₁ G₂ : Set ℂ} {α β : Hyperbolic} (hαβ : IsNondegenerateDInterval α β)
    (hclosed : mkProductHypFun γ₁ γ₂ α = mkProductHypFun γ₁ γ₂ β)
    (hG : IsDOpen (bcProductSet G₁ G₂))
    (hΓ : IsRectifiableDPath (mkProductHypFun γ₁ γ₂) α β)
    (hΓG : dPathTrace (mkProductHypFun γ₁ γ₂) α β ⊆ bcProductSet G₁ G₂)
    (hf : IsDContinuousBCOn (mkProductBCFun f₁ f₂) (bcProductSet G₁ G₂))
    (hF : IsProductTypePrimitiveOn F₁ F₂ f₁ f₂ G₁ G₂) :
    bicomplexLineIntegral (mkProductBCFun f₁ f₂) (mkProductHypFun γ₁ γ₂) α β = 0 := by
  rw [bicomplexLineIntegral_eq_sub_of_primitive hαβ hG hΓ hΓG hf hF, hclosed, sub_self]

/-! ### 6. Intended-domain non-vacuity witnesses -/

/-- Concrete intended-domain evaluation on `[0, 1]_𝔻`: integrating `f(z) = z`
(primitive `F(z) = z^2 / 2`) along the nondegenerate hyperbolic path
`Γ(t e₁ + s e₂) = (t + i t^2) e₁ + (2s - s^2) e₂` yields `i e₁ + (1/2) e₂`. -/
theorem nonvacuity_bicomplexLineIntegral_sq :
    bicomplexLineIntegral (mkProductBCFun id id)
      (mkProductHypFun (fun t : ℝ ↦ (t : ℂ) + Complex.I * (t : ℂ) ^ 2)
        (fun s : ℝ ↦ (2 * s - s ^ 2 : ℝ))) 0 1 =
      Complex.I • bcE₁ + (1 / 2 : ℂ) • bcE₂ := by
  have h01 : IsNondegenerateDInterval (0 : Hyperbolic) 1 := by
    rw [isNondegenerateDInterval_iff]; simp
  have hG : IsDOpen (bcProductSet Set.univ Set.univ) :=
    (isDOpen_bcProductSet_iff Set.univ_nonempty Set.univ_nonempty).mpr ⟨isOpen_univ, isOpen_univ⟩
  let γ₁ : ℝ → ℂ := fun t ↦ (t : ℂ) + Complex.I * (t : ℂ) ^ 2
  let γ₂ : ℝ → ℂ := fun s ↦ (2 * s - s ^ 2 : ℝ)
  have hc_ofReal : ContDiff ℝ 1 (fun t : ℝ ↦ (t : ℂ)) := Complex.ofRealCLM.contDiff
  have hc₁ : ContDiff ℝ 1 γ₁ :=
    ContDiff.add hc_ofReal (ContDiff.mul contDiff_const (ContDiff.pow hc_ofReal 2))
  have hc₂ : ContDiff ℝ 1 γ₂ :=
    ContDiff.comp hc_ofReal
      (ContDiff.sub (ContDiff.mul contDiff_const contDiff_id) (ContDiff.pow contDiff_id 2))
  have hΓ_pw : IsPiecewiseDSmoothOn (mkProductHypFun γ₁ γ₂) 0 1 :=
    (isPiecewiseDSmoothOn_mkProductHypFun_iff h01).mpr
      ⟨TauCeti.IsPiecewiseC1On.of_contDiffOn (by simpa using hc₁.contDiffOn),
        TauCeti.IsPiecewiseC1On.of_contDiffOn (by simpa using hc₂.contDiffOn)⟩
  have hΓ : IsRectifiableDPath (mkProductHypFun γ₁ γ₂) 0 1 :=
    isRectifiableDPath_of_isPiecewiseDSmoothOn h01 hΓ_pw
  have hf : IsDContinuousBCOn (mkProductBCFun id id) (bcProductSet Set.univ Set.univ) := by
    rw [isDContinuousBCOn_iff_continuousOn]
    exact (homeomorph_bcIdempEquiv.symm.continuous.comp
      (continuous_bcCoord₁.prodMk continuous_bcCoord₂)).continuousOn
  have hF : IsProductTypePrimitiveOn (fun z : ℂ ↦ z ^ 2 / 2) (fun z : ℂ ↦ z ^ 2 / 2)
      id id Set.univ Set.univ := by
    refine ⟨fun z _ ↦ ?_, fun z _ ↦ ?_⟩ <;>
    · convert (hasDerivAt_pow 2 z).mul_const ((2 : ℂ)⁻¹) using 1
      · ext w; simp [div_eq_mul_inv]
      · simp; ring
  rw [bicomplexLineIntegral_eq_sub_of_primitive h01 hG hΓ
    (fun _ _ ↦ by simp) hf hF]
  apply ext_bcCoord
  · simp only [bcCoord₁_sub, bcCoord₁_mkProductBCFun, bcCoord₁_mkProductHypFun, hypCoord₁_one,
      hypCoord₁_zero, bcCoord₁_smul_bcE₁_add_smul_bcE₂, γ₁, Complex.ofReal_one,
      Complex.ofReal_zero]
    ring_nf
    rw [Complex.I_sq]
    ring
  · simp only [bcCoord₂_sub, bcCoord₂_mkProductBCFun, bcCoord₂_mkProductHypFun, hypCoord₂_one,
      hypCoord₂_zero, bcCoord₂_smul_bcE₁_add_smul_bcE₂, γ₂]
    norm_num

/-- Concrete intended-domain witness on `[0, 1]_𝔻`: integrating `f(z) = z` along the closed
nondegenerate hyperbolic path `Γ(t e₁ + s e₂) = (t * (1 - t)) e₁ + (s * (1 - s)) e₂` yields `0`.
-/
theorem nonvacuity_bicomplexLineIntegral_closed :
    bicomplexLineIntegral (mkProductBCFun id id)
      (mkProductHypFun (fun t : ℝ ↦ (t * (1 - t) : ℝ))
        (fun s : ℝ ↦ (s * (1 - s) : ℝ))) 0 1 = 0 := by
  have h01 : IsNondegenerateDInterval (0 : Hyperbolic) 1 := by
    rw [isNondegenerateDInterval_iff]; simp
  have hG : IsDOpen (bcProductSet Set.univ Set.univ) :=
    (isDOpen_bcProductSet_iff Set.univ_nonempty Set.univ_nonempty).mpr ⟨isOpen_univ, isOpen_univ⟩
  let γ₁ : ℝ → ℂ := fun t ↦ (t * (1 - t) : ℝ)
  let γ₂ : ℝ → ℂ := fun s ↦ (s * (1 - s) : ℝ)
  have hc_ofReal : ContDiff ℝ 1 (fun t : ℝ ↦ (t : ℂ)) := Complex.ofRealCLM.contDiff
  have hc₁ : ContDiff ℝ 1 γ₁ :=
    ContDiff.comp hc_ofReal (ContDiff.mul contDiff_id (ContDiff.sub contDiff_const contDiff_id))
  have hc₂ : ContDiff ℝ 1 γ₂ :=
    ContDiff.comp hc_ofReal (ContDiff.mul contDiff_id (ContDiff.sub contDiff_const contDiff_id))
  have hΓ_pw : IsPiecewiseDSmoothOn (mkProductHypFun γ₁ γ₂) 0 1 :=
    (isPiecewiseDSmoothOn_mkProductHypFun_iff h01).mpr
      ⟨TauCeti.IsPiecewiseC1On.of_contDiffOn (by simpa using hc₁.contDiffOn),
        TauCeti.IsPiecewiseC1On.of_contDiffOn (by simpa using hc₂.contDiffOn)⟩
  have hΓ : IsRectifiableDPath (mkProductHypFun γ₁ γ₂) 0 1 :=
    isRectifiableDPath_of_isPiecewiseDSmoothOn h01 hΓ_pw
  have hclosed : mkProductHypFun γ₁ γ₂ 0 = mkProductHypFun γ₁ γ₂ 1 := by
    apply ext_bcCoord <;> simp [γ₁, γ₂]
  have hf : IsDContinuousBCOn (mkProductBCFun id id) (bcProductSet Set.univ Set.univ) := by
    rw [isDContinuousBCOn_iff_continuousOn]
    exact (homeomorph_bcIdempEquiv.symm.continuous.comp
      (continuous_bcCoord₁.prodMk continuous_bcCoord₂)).continuousOn
  have hF : IsProductTypePrimitiveOn (fun z : ℂ ↦ z ^ 2 / 2) (fun z : ℂ ↦ z ^ 2 / 2)
      id id Set.univ Set.univ := by
    refine ⟨fun z _ ↦ ?_, fun z _ ↦ ?_⟩ <;>
    · convert (hasDerivAt_pow 2 z).mul_const ((2 : ℂ)⁻¹) using 1
      · ext w; simp [div_eq_mul_inv]
      · simp; ring
  exact bicomplexLineIntegral_eq_zero_of_closed h01 hclosed hG hΓ
    (fun _ _ ↦ by simp) hf hF

end Papers.arxiv_2207_08354

end
