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

public import PaperLib.Geometry.Lie.BiInvariantClassification
public import PaperLib.RepresentationTheory.Continuous.CompactMultiplier.FourierSynthesis
public import TauCeti.Geometry.Lie.Adjoint.InvariantForm
public import TauCeti.Geometry.Lie.AutomaticSmoothness
public import TauCeti.Geometry.Lie.Basic
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.LieGroup.AdjointInvariant
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.H1
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total
public import TauCeti.RepresentationTheory.Compact.MatrixCoefficient
public import TauCeti.RepresentationTheory.Continuous.Schur
import PaperLib.Analysis.Sobolev.SharpSobolev.ManifoldH1Ops
import PaperLib.Geometry.Riemannian.IsometryLaplacian
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Bi-Invariant Laplace–Beltrami Spectral Theory on Compact Lie Groups

This module develops the Riemannian and spectral foundations of the Laplace–Beltrami operator
$\mathcal{L}$ on a compact Lie group $G$ equipped with a bi-invariant Riemannian metric:

1. Existence of smooth bi-invariant Riemannian metrics on any compact finite-dimensional Lie group.
2. Identification of the normalized Haar measure `TauCeti.haarProb G` with normalized Riemannian
   volume `(riemannianTotalVolume I G)⁻¹ • riemannianVolume I G`.
3. Complexified Laplace–Beltrami operator $\mathcal{L} : (G \to \mathbb{C}) \to (G \to \mathbb{C})$,
   its left/right translation invariance, and Green's symmetry and Dirichlet energy identities.
4. Automatic smoothness of unitary irreducible representations `TauCeti.IrrepModel ℂ G` and Schur's
   lemma eigenfunction theorem $-\mathcal{L} \xi_{jk} = \lambda_\xi^2 \xi_{jk}$ with real
   nonnegative eigenvalue $\lambda_\xi^2 \ge 0$ and symbol $\sigma_{\mathcal{L}}(\xi) =
   -\lambda_\xi^2 I_{d_\xi}$.
5. Spectral discreteness $\{[\xi] \in \widehat{G} : \lambda_\xi^2 \le R\}$ finite via
   Rellich–Kondrachov compactness (`TauCeti.Manifold.SobolevH1.isCompactOperator_toLp`), yielding
   the spectral gap constants $\delta_1, \delta_2 \in (0, 1)$ on $\mathcal{R}_2$ (`\eqref{eqA}`)
   and $\delta_3 > 1$ on $\mathcal{R}_4$ (`\eqref{eqB}`), as well as uniqueness of the zero
   eigenvalue on connected $G$.

## Main declarations

* `IsBiInvariantMetric`, `exists_biInvariantMetric`: bi-invariant Riemannian metric predicate and
  universal existence on compact Lie groups.
* `haarProb_eq_inv_vol_smul_riemannianVolume`: exact coincidence between `TauCeti.haarProb G` and
  normalized Riemannian volume.
* `complexLaplaceBeltrami`, `complexLaplaceBeltrami_comp_mul_left`,
  `complexLaplaceBeltrami_comp_mul_right`, `integral_conj_mul_neg_complexLaplaceBeltrami`:
  complexified Laplace–Beltrami operator, translation invariance, and Dirichlet energy identity.
* `laplaceEigenvalue`, `laplaceEigenvalue_nonneg`, `complexLaplaceBeltrami_matrixCoeff`,
  `fourierOp_complexLaplaceBeltrami`: Schur eigenvalue
  $-\mathcal{L}\xi_{jk} = \lambda_\xi^2 \xi_{jk}$ and Fourier symbol
  $\sigma_{\mathcal{L}}(\xi) = -\lambda_\xi^2 I_{d_\xi}$.
* `finite_laplaceEigenvalue_le`, `exists_spectralGap_regionTwo`,
  `exists_spectralGap_regionFour`, `laplaceEigenvalue_eq_zero_iff_trivial`: discreteness of the
  Laplace–Beltrami spectrum, spectral gaps on $\mathcal{R}_2$ and $\mathcal{R}_4$, and
  trivial-representation characterization of $\mathcal{R}_1$.

## Source correspondence

* Section 1.2 & Section 2 (`\label{sec2}`): normalized Haar measure, Laplace–Beltrami operator
  $\mathcal{L}$, eigenfunction relation $-\mathcal{L}\xi_{ij} = \lambda_\xi^2 \xi_{ij}$, and
  symbol $\sigma_{\mathcal{L}}(\xi) = -\lambda_\xi^2 I_{d_\xi}$ (`\eqref{symbol}`).
* Section 3 (`\label{sec4}`): spectral regions $\mathcal{R}_1$–$\mathcal{R}_4$, discreteness of
  $\{\lambda_\xi^2\}_{[\xi] \in \widehat{G}}$, and spectral gap bounds
  (`\eqref{eqA}`, `\eqref{eqB}`).
-/

@[expose] public section

open Bundle Filter Manifold MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold

namespace Papers.arxiv_2207_06645

/-! ### 1. Bi-Invariant Riemannian Metrics and Haar–Riemannian Volume Identity -/

section BiInvariantSetup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [IsManifold I 1 G]
  [RiemannianBundle (fun x : G ↦ TangentSpace I x)]

/-- A Riemannian metric on a smooth Lie group `G` is *bi-invariant* if both left translations
`x ↦ a * x` and right translations `x ↦ x * a` preserve the Riemannian inner product on all
tangent spaces. -/
def IsBiInvariantMetric : Prop :=
  (∀ (a x : G) (v w : TangentSpace I x),
    inner ℝ (mfderiv I I (a * ·) x v) (mfderiv I I (a * ·) x w) = inner ℝ v w) ∧
  (∀ (a x : G) (v w : TangentSpace I x),
    inner ℝ (mfderiv I I (· * a) x v) (mfderiv I I (· * a) x w) = inner ℝ v w)

omit [IsManifold I 1 G] in
theorem isBiInvariantMetric_def :
    IsBiInvariantMetric I G =
      ((∀ (a x : G) (v w : TangentSpace I x),
        inner ℝ (mfderiv I I (a * ·) x v) (mfderiv I I (a * ·) x w) = inner ℝ v w) ∧
      (∀ (a x : G) (v w : TangentSpace I x),
        inner ℝ (mfderiv I I (· * a) x v) (mfderiv I I (· * a) x w) = inner ℝ v w)) := rfl

omit [IsManifold I 1 G] in
@[simp, grind =]
theorem isBiInvariantMetric_iff :
    IsBiInvariantMetric I G ↔
      (∀ (a x : G) (v w : TangentSpace I x),
        inner ℝ (mfderiv I I (a * ·) x v) (mfderiv I I (a * ·) x w) = inner ℝ v w) ∧
      (∀ (a x : G) (v w : TangentSpace I x),
        inner ℝ (mfderiv I I (· * a) x v) (mfderiv I I (· * a) x w) = inner ℝ v w) := Iff.rfl

end BiInvariantSetup

section BiInvariantExistence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- Every compact finite-dimensional smooth Lie group `G` admits a smooth bi-invariant
Riemannian metric `g`. -/
theorem exists_biInvariantMetric (I : ModelWithCorners ℝ E H)
    (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [CompactSpace G] :
    ∃ g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : G ↦ TangentSpace I x),
      TauCeti.IsBiInvariantRiemannianMetric g := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  obtain ⟨b, hbsymm, hbpos, had⟩ :=
    TauCeti.Lie.exists_isSymm_posDef_continuousBilinearMap_adjoint_invariant (I := I) (G := G)
  exact ⟨TauCeti.leftInvariantMetric (I := I) (G := G) (m := ∞) (n := ∞) (by simp) b hbsymm hbpos,
    (TauCeti.isBiInvariantRiemannianMetric_leftInvariantMetric_iff b hbsymm hbpos).mpr had⟩

end BiInvariantExistence

section ExistenceAndVolume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [IsTopologicalGroup G]
  [LieGroup I ∞ G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x)]

/-- Under a bi-invariant Riemannian metric on a compact Lie group `G`, left translations preserve
the Riemannian volume measure `TauCeti.riemannianVolume I G`. -/
theorem isMulLeftInvariant_riemannianVolume (hbi : IsBiInvariantMetric I G) :
    (TauCeti.riemannianVolume I G).IsMulLeftInvariant := by
  have : LindelofSpace G := inferInstance
  refine ⟨fun a ↦ ?_⟩
  have hmp := (Homeomorph.mulLeft a).measurePreserving_riemannianVolume
    (I := I) (I' := I) (M := G) (N := G)
    (fun x v w ↦ hbi.1 a x v w)
  exact hmp.map_eq

/-- On a compact Lie group `G` with a bi-invariant Riemannian metric, the normalized Haar measure
`TauCeti.haarProb G` coincides with normalized Riemannian volume
`(TauCeti.riemannianTotalVolume I G)⁻¹ • TauCeti.riemannianVolume I G`. -/
theorem haarProb_eq_inv_vol_smul_riemannianVolume (hbi : IsBiInvariantMetric I G) :
    TauCeti.haarProb G =
      ENNReal.ofReal (TauCeti.riemannianTotalVolume I G)⁻¹ • TauCeti.riemannianVolume I G := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : Nonempty G := ⟨1⟩
  have hleft_vol := isMulLeftInvariant_riemannianVolume hbi
  set V := TauCeti.riemannianTotalVolume I G
  have hV_pos : 0 < V := TauCeti.riemannianTotalVolume_pos
  let μ' : Measure G := ENNReal.ofReal V⁻¹ • TauCeti.riemannianVolume I G
  have hμ'_left : μ'.IsMulLeftInvariant := by
    refine ⟨fun a ↦ ?_⟩
    dsimp only [μ']
    have hmeas : AEMeasurable (fun x : G ↦ a * x) (TauCeti.riemannianVolume I G) :=
      (continuous_const.mul continuous_id).aemeasurable
    rw [Measure.map_smul (f := fun x ↦ a * x) (hf := hmeas),
      hleft_vol.map_mul_left_eq_self a]
  have hμ'_univ : μ' univ = 1 := by
    dsimp only [μ']
    rw [smul_apply, smul_eq_mul, ← TauCeti.ofReal_riemannianTotalVolume,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hV_pos.le), inv_mul_cancel₀ hV_pos.ne',
      ENNReal.ofReal_one]
  have : μ'.IsMulLeftInvariant := hμ'_left
  have : IsProbabilityMeasure μ' := ⟨hμ'_univ⟩
  exact (Measure.isMulLeftInvariant_eq_of_measure_univ_eq μ' (TauCeti.haarProb G) (by simp)).symm

/-- Integral conversion between normalized Haar measure `TauCeti.haarProb G` and
`TauCeti.riemannianVolume I G`. -/
theorem integral_haarProb_eq_inv_vol_mul_integral_riemannianVolume
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hbi : IsBiInvariantMetric I G) (f : G → F) :
    ∫ x, f x ∂TauCeti.haarProb G =
      (TauCeti.riemannianTotalVolume I G)⁻¹ • ∫ x, f x ∂TauCeti.riemannianVolume I G := by
  rw [haarProb_eq_inv_vol_smul_riemannianVolume hbi, integral_smul_measure]
  simp [ENNReal.toReal_ofReal (inv_nonneg.mpr TauCeti.riemannianTotalVolume_nonneg)]

end ExistenceAndVolume

/-! ### 2. Complexified Laplace–Beltrami Operator and Green's Identities -/

section ComplexLaplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : G ↦ TangentSpace I x)]

/-- Complexified Laplace–Beltrami operator
$\mathcal{L}(f)(x) = \mathcal{L}(\mathrm{Re} f)(x) + i\,\mathcal{L}(\mathrm{Im} f)(x)$
on $G \to \mathbb{C}$. -/
noncomputable def complexLaplaceBeltrami (f : G → ℂ) (x : G) : ℂ :=
  (TauCeti.Manifold.laplaceBeltrami I (fun y ↦ (f y).re) x : ℂ) +
    Complex.I * (TauCeti.Manifold.laplaceBeltrami I (fun y ↦ (f y).im) x : ℂ)

lemma complexLaplaceBeltrami_def (f : G → ℂ) (x : G) :
    complexLaplaceBeltrami I f x =
      (TauCeti.Manifold.laplaceBeltrami I (fun y ↦ (f y).re) x : ℂ) +
        Complex.I * (TauCeti.Manifold.laplaceBeltrami I (fun y ↦ (f y).im) x : ℂ) := rfl

lemma complexLaplaceBeltrami_ofReal (u : G → ℝ) (x : G) :
    complexLaplaceBeltrami I (fun y ↦ (u y : ℂ)) x =
      (TauCeti.Manifold.laplaceBeltrami I u x : ℂ) := by
  have him : TauCeti.Manifold.laplaceBeltrami I (fun _ : G ↦ (0 : ℝ)) x = 0 :=
    TauCeti.Manifold.laplaceBeltrami_const (I := I) (0 : ℝ) x
  simp [complexLaplaceBeltrami_def, him]

theorem complexLaplaceBeltrami_add {f g : G → ℂ}
    (hf : ContMDiff I 𝓘(ℝ, ℂ) 2 f) (hg : ContMDiff I 𝓘(ℝ, ℂ) 2 g) (x : G) :
    complexLaplaceBeltrami I (f + g) x =
      complexLaplaceBeltrami I f x + complexLaplaceBeltrami I g x := by
  have hfre : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ (f y).re) := Complex.reCLM.contDiff.contMDiff.comp hf
  have hfim : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ (f y).im) := Complex.imCLM.contDiff.contMDiff.comp hf
  have hgre : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ (g y).re) := Complex.reCLM.contDiff.contMDiff.comp hg
  have hgim : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ (g y).im) := Complex.imCLM.contDiff.contMDiff.comp hg
  simp only [complexLaplaceBeltrami_def, Pi.add_apply, Complex.add_re, Complex.add_im]
  change (TauCeti.Manifold.laplaceBeltrami I ((fun y ↦ (f y).re) + (fun y ↦ (g y).re)) x : ℂ) +
      Complex.I *
        (TauCeti.Manifold.laplaceBeltrami I ((fun y ↦ (f y).im) + (fun y ↦ (g y).im)) x : ℂ) = _
  rw [TauCeti.Manifold.laplaceBeltrami_add (I := I) hfre hgre x,
    TauCeti.Manifold.laplaceBeltrami_add (I := I) hfim hgim x]
  push_cast
  ring

theorem complexLaplaceBeltrami_smul (c : ℂ) {f : G → ℂ}
    (hf : ContMDiff I 𝓘(ℝ, ℂ) 2 f) (x : G) :
    complexLaplaceBeltrami I (c • f) x = c * complexLaplaceBeltrami I f x := by
  have hfre : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ (f y).re) := Complex.reCLM.contDiff.contMDiff.comp hf
  have hfim : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ (f y).im) := Complex.imCLM.contDiff.contMDiff.comp hf
  have hre_eq : (fun y ↦ ((c • f) y).re) =
      (c.re • fun y ↦ (f y).re) + (-c.im • fun y ↦ (f y).im) := by
    ext y; simp [sub_eq_add_neg]
  have him_eq : (fun y ↦ ((c • f) y).im) =
      (c.re • fun y ↦ (f y).im) + (c.im • fun y ↦ (f y).re) := by
    ext y; simp
  simp only [complexLaplaceBeltrami_def, hre_eq, him_eq]
  rw [TauCeti.Manifold.laplaceBeltrami_add (I := I)
      (hfre.const_smul c.re) (hfim.const_smul (-c.im)) x,
    TauCeti.Manifold.laplaceBeltrami_add (I := I)
      (hfim.const_smul c.re) (hfre.const_smul c.im) x,
    TauCeti.Manifold.laplaceBeltrami_smul (I := I) c.re hfre x,
    TauCeti.Manifold.laplaceBeltrami_smul (I := I) (-c.im) hfim x,
    TauCeti.Manifold.laplaceBeltrami_smul (I := I) c.re hfim x,
    TauCeti.Manifold.laplaceBeltrami_smul (I := I) c.im hfre x]
  apply Complex.ext <;> simp; ring

theorem complexLaplaceBeltrami_sub {f g : G → ℂ}
    (hf : ContMDiff I 𝓘(ℝ, ℂ) 2 f) (hg : ContMDiff I 𝓘(ℝ, ℂ) 2 g) (x : G) :
    complexLaplaceBeltrami I (f - g) x =
      complexLaplaceBeltrami I f x - complexLaplaceBeltrami I g x := by
  have hsub : f - g = f + (-1 : ℂ) • g := by ext y; simp [sub_eq_add_neg]
  have hneg : ContMDiff I 𝓘(ℝ, ℂ) 2 ((-1 : ℂ) • g) :=
    (ContinuousLinearMap.lsmul ℝ ℂ (-1 : ℂ)).contDiff.contMDiff.comp hg
  rw [hsub, complexLaplaceBeltrami_add I hf hneg x,
    complexLaplaceBeltrami_smul I (-1 : ℂ) hg x]
  ring

/-- Left-translation invariance of `complexLaplaceBeltrami` under a bi-invariant metric. -/
theorem complexLaplaceBeltrami_comp_mul_left (hbi : IsBiInvariantMetric I G)
    (a : G) {f : G → ℂ} (hf : ContMDiff I 𝓘(ℝ, ℂ) 2 f) (x : G) :
    complexLaplaceBeltrami I (fun y ↦ f (a * y)) x = complexLaplaceBeltrami I f (a * x) := by
  have hiso : TauCeti.IsLocalRiemannianIsometry I I (fun y : G ↦ a * y) := by
    refine ⟨contMDiff_mul_left, fun y ↦ ?_, fun y v w ↦ hbi.1 a y v w⟩
    have hinv₁ : (fun z : G ↦ a⁻¹ * z) ∘ (fun z : G ↦ a * z) = id := by ext z; simp
    have hcomp₁ := mfderiv_comp (I := I) (I' := I) (I'' := I) y
      ((contMDiff_mul_left (I := I) (G := G) (n := 2) (a := a⁻¹)).mdifferentiable
        (by simp) (a * y))
      ((contMDiff_mul_left (I := I) (G := G) (n := 2) (a := a)).mdifferentiable (by simp) y)
    rw [hinv₁, mfderiv_id] at hcomp₁
    let L : TangentSpace I y →L[ℝ] TangentSpace I (a * y) := mfderiv% (fun z : G ↦ a * z) y
    let R : TangentSpace I (a * y) →L[ℝ] TangentSpace I y :=
      mfderiv% (fun z : G ↦ a⁻¹ * z) (a * y)
    have hinv₂ : (fun z : G ↦ a * z) ∘ (fun z : G ↦ a⁻¹ * z) = id := by ext z; simp
    have hcomp₂ := mfderiv_comp (I := I) (I' := I) (I'' := I) (a * y)
      ((contMDiff_mul_left (I := I) (G := G) (n := 2) (a := a)).mdifferentiable
        (by simp) (a⁻¹ * (a * y)))
      ((contMDiff_mul_left (I := I) (G := G) (n := 2) (a := a⁻¹)).mdifferentiable
        (by simp) (a * y))
    rw [hinv₂, mfderiv_id] at hcomp₂
    refine ⟨{ toLinearEquiv :=
        { toFun := L, invFun := R, map_add' := map_add L, map_smul' := map_smul L,
          left_inv := fun v ↦ congrArg (fun f ↦ f v) hcomp₁.symm,
          right_inv := fun w ↦ by
            have h := congrArg (fun f ↦ f w) hcomp₂.symm
            rw [inv_mul_cancel_left] at h
            exact h } }, rfl⟩
  have hfre : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ (f y).re) := Complex.reCLM.contDiff.contMDiff.comp hf
  have hfim : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ (f y).im) := Complex.imCLM.contDiff.contMDiff.comp hf
  have hre_comp : (fun y ↦ (f (a * y)).re) = (fun y ↦ (f y).re) ∘ (fun y ↦ a * y) := rfl
  have him_comp : (fun y ↦ (f (a * y)).im) = (fun y ↦ (f y).im) ∘ (fun y ↦ a * y) := rfl
  simp only [complexLaplaceBeltrami_def]
  rw [hre_comp, him_comp, hiso.laplaceBeltrami_comp (hfre.contMDiffAt),
    hiso.laplaceBeltrami_comp (hfim.contMDiffAt)]

/-- Right-translation invariance of `complexLaplaceBeltrami` under a bi-invariant metric. -/
theorem complexLaplaceBeltrami_comp_mul_right (hbi : IsBiInvariantMetric I G)
    (a : G) {f : G → ℂ} (hf : ContMDiff I 𝓘(ℝ, ℂ) 2 f) (x : G) :
    complexLaplaceBeltrami I (fun y ↦ f (y * a)) x = complexLaplaceBeltrami I f (x * a) := by
  have hiso : TauCeti.IsLocalRiemannianIsometry I I (fun y : G ↦ y * a) := by
    refine ⟨contMDiff_mul_right, fun y ↦ ?_, fun y v w ↦ hbi.2 a y v w⟩
    have hinv₁ : (fun z : G ↦ z * a⁻¹) ∘ (fun z : G ↦ z * a) = id := by ext z; simp
    have hcomp₁ := mfderiv_comp (I := I) (I' := I) (I'' := I) y
      ((contMDiff_mul_right (I := I) (G := G) (n := 2) (a := a⁻¹)).mdifferentiable
        (by simp) (y * a))
      ((contMDiff_mul_right (I := I) (G := G) (n := 2) (a := a)).mdifferentiable (by simp) y)
    rw [hinv₁, mfderiv_id] at hcomp₁
    let L : TangentSpace I y →L[ℝ] TangentSpace I (y * a) := mfderiv% (fun z : G ↦ z * a) y
    let R : TangentSpace I (y * a) →L[ℝ] TangentSpace I y :=
      mfderiv% (fun z : G ↦ z * a⁻¹) (y * a)
    have hinv₂ : (fun z : G ↦ z * a) ∘ (fun z : G ↦ z * a⁻¹) = id := by ext z; simp
    have hcomp₂ := mfderiv_comp (I := I) (I' := I) (I'' := I) (y * a)
      ((contMDiff_mul_right (I := I) (G := G) (n := 2) (a := a)).mdifferentiable
        (by simp) (y * a * a⁻¹))
      ((contMDiff_mul_right (I := I) (G := G) (n := 2) (a := a⁻¹)).mdifferentiable
        (by simp) (y * a))
    rw [hinv₂, mfderiv_id] at hcomp₂
    refine ⟨{ toLinearEquiv :=
        { toFun := L, invFun := R, map_add' := map_add L, map_smul' := map_smul L,
          left_inv := fun v ↦ congrArg (fun f ↦ f v) hcomp₁.symm,
          right_inv := fun w ↦ by
            have h := congrArg (fun f ↦ f w) hcomp₂.symm
            rw [mul_inv_cancel_right] at h
            exact h } }, rfl⟩
  have hfre : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ (f y).re) := Complex.reCLM.contDiff.contMDiff.comp hf
  have hfim : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ (f y).im) := Complex.imCLM.contDiff.contMDiff.comp hf
  have hre_comp : (fun y ↦ (f (y * a)).re) = (fun y ↦ (f y).re) ∘ (fun y ↦ y * a) := rfl
  have him_comp : (fun y ↦ (f (y * a)).im) = (fun y ↦ (f y).im) ∘ (fun y ↦ y * a) := rfl
  simp only [complexLaplaceBeltrami_def]
  rw [hre_comp, him_comp, hiso.laplaceBeltrami_comp (hfre.contMDiffAt),
    hiso.laplaceBeltrami_comp (hfim.contMDiffAt)]

variable [IsTopologicalGroup G] [IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x)]
  [I.Boundaryless] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

omit [IsTopologicalGroup G] [I.Boundaryless] in
private lemma integrable_mul_laplaceBeltrami_real {u v : G → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 2 u) (hv : ContMDiff I 𝓘(ℝ) 2 v) :
    Integrable (fun x ↦ u x * TauCeti.Manifold.laplaceBeltrami I v x)
      (TauCeti.riemannianVolume I G) := by
  exact (hu.continuous.mul
    (TauCeti.Manifold.continuous_laplaceBeltrami hv)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

omit [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
private lemma integral_ofReal_complex {μ : Measure G} {u : G → ℝ} (hu : Integrable u μ) :
    ∫ x, (u x : ℂ) ∂μ = ((∫ x, u x ∂μ : ℝ) : ℂ) :=
  Complex.ofRealCLM.integral_comp_comm hu

/-- Green's second identity for `complexLaplaceBeltrami` against `TauCeti.haarProb G`. -/
theorem integral_mul_complexLaplaceBeltrami_right_eq_left
    (hbi : IsBiInvariantMetric I G) {f g : G → ℂ}
    (hf : ContMDiff I 𝓘(ℝ, ℂ) 2 f) (hg : ContMDiff I 𝓘(ℝ, ℂ) 2 g) :
    ∫ x, f x * complexLaplaceBeltrami I g x ∂TauCeti.haarProb G =
      ∫ x, complexLaplaceBeltrami I f x * g x ∂TauCeti.haarProb G := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  rw [integral_haarProb_eq_inv_vol_mul_integral_riemannianVolume hbi,
    integral_haarProb_eq_inv_vol_mul_integral_riemannianVolume hbi]
  congr 1
  have hfre : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ (f y).re) := Complex.reCLM.contDiff.contMDiff.comp hf
  have hfim : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ (f y).im) := Complex.imCLM.contDiff.contMDiff.comp hf
  have hgre : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ (g y).re) := Complex.reCLM.contDiff.contMDiff.comp hg
  have hgim : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ (g y).im) := Complex.imCLM.contDiff.contMDiff.comp hg
  have h_rr := TauCeti.Manifold.integral_mul_laplaceBeltrami_right_eq_left
    hfre (HasCompactSupport.of_compactSpace _) hgre
  have h_ri := TauCeti.Manifold.integral_mul_laplaceBeltrami_right_eq_left
    hfre (HasCompactSupport.of_compactSpace _) hgim
  have h_ir := TauCeti.Manifold.integral_mul_laplaceBeltrami_right_eq_left
    hfim (HasCompactSupport.of_compactSpace _) hgre
  have h_ii := TauCeti.Manifold.integral_mul_laplaceBeltrami_right_eq_left
    hfim (HasCompactSupport.of_compactSpace _) hgim
  have h1 : (fun x ↦ f x * complexLaplaceBeltrami I g x) =
      (fun x ↦ (((f x).re * TauCeti.Manifold.laplaceBeltrami I (fun y ↦ (g y).re) x : ℝ) : ℂ) -
        (((f x).im * TauCeti.Manifold.laplaceBeltrami I (fun y ↦ (g y).im) x : ℝ) : ℂ)) +
      (fun x ↦ Complex.I *
        ((((f x).re * TauCeti.Manifold.laplaceBeltrami I (fun y ↦ (g y).im) x : ℝ) : ℂ) +
        (((f x).im * TauCeti.Manifold.laplaceBeltrami I (fun y ↦ (g y).re) x : ℝ) : ℂ))) := by
    ext x; apply Complex.ext <;> simp [complexLaplaceBeltrami_def]
  have h2 : (fun x ↦ complexLaplaceBeltrami I f x * g x) =
      (fun x ↦ ((TauCeti.Manifold.laplaceBeltrami I (fun y ↦ (f y).re) x * (g x).re : ℝ) : ℂ) -
        ((TauCeti.Manifold.laplaceBeltrami I (fun y ↦ (f y).im) x * (g x).im : ℝ) : ℂ)) +
      (fun x ↦ Complex.I *
        (((TauCeti.Manifold.laplaceBeltrami I (fun y ↦ (f y).re) x * (g x).im : ℝ) : ℂ) +
        ((TauCeti.Manifold.laplaceBeltrami I (fun y ↦ (f y).im) x * (g x).re : ℝ) : ℂ))) := by
    ext x; apply Complex.ext <;> simp [complexLaplaceBeltrami_def]
  have hfr_gr : Integrable (fun x ↦ (((f x).re *
      TauCeti.Manifold.laplaceBeltrami I (fun y ↦ (g y).re) x : ℝ) : ℂ))
      (TauCeti.riemannianVolume I G) := (integrable_mul_laplaceBeltrami_real I hfre hgre).ofReal
  have hfi_gi : Integrable (fun x ↦ (((f x).im *
      TauCeti.Manifold.laplaceBeltrami I (fun y ↦ (g y).im) x : ℝ) : ℂ))
      (TauCeti.riemannianVolume I G) := (integrable_mul_laplaceBeltrami_real I hfim hgim).ofReal
  have hfr_gi : Integrable (fun x ↦ (((f x).re *
      TauCeti.Manifold.laplaceBeltrami I (fun y ↦ (g y).im) x : ℝ) : ℂ))
      (TauCeti.riemannianVolume I G) := (integrable_mul_laplaceBeltrami_real I hfre hgim).ofReal
  have hfi_gr : Integrable (fun x ↦ (((f x).im *
      TauCeti.Manifold.laplaceBeltrami I (fun y ↦ (g y).re) x : ℝ) : ℂ))
      (TauCeti.riemannianVolume I G) := (integrable_mul_laplaceBeltrami_real I hfim hgre).ofReal
  have hgr_fr : Integrable (fun x ↦
      ((TauCeti.Manifold.laplaceBeltrami I (fun y ↦ (f y).re) x * (g x).re : ℝ) : ℂ))
      (TauCeti.riemannianVolume I G) :=
    ((integrable_mul_laplaceBeltrami_real I hgre hfre).congr
      (Filter.EventuallyEq.of_eq (funext fun x ↦ mul_comm _ _))).ofReal
  have hgi_fi : Integrable (fun x ↦
      ((TauCeti.Manifold.laplaceBeltrami I (fun y ↦ (f y).im) x * (g x).im : ℝ) : ℂ))
      (TauCeti.riemannianVolume I G) :=
    ((integrable_mul_laplaceBeltrami_real I hgim hfim).congr
      (Filter.EventuallyEq.of_eq (funext fun x ↦ mul_comm _ _))).ofReal
  have hgi_fr : Integrable (fun x ↦
      ((TauCeti.Manifold.laplaceBeltrami I (fun y ↦ (f y).re) x * (g x).im : ℝ) : ℂ))
      (TauCeti.riemannianVolume I G) :=
    ((integrable_mul_laplaceBeltrami_real I hgim hfre).congr
      (Filter.EventuallyEq.of_eq (funext fun x ↦ mul_comm _ _))).ofReal
  have hgr_fi : Integrable (fun x ↦
      ((TauCeti.Manifold.laplaceBeltrami I (fun y ↦ (f y).im) x * (g x).re : ℝ) : ℂ))
      (TauCeti.riemannianVolume I G) :=
    ((integrable_mul_laplaceBeltrami_real I hgre hfim).congr
      (Filter.EventuallyEq.of_eq (funext fun x ↦ mul_comm _ _))).ofReal
  rw [h1, h2]
  erw [integral_add (hfr_gr.sub hfi_gi) ((hfr_gi.add hfi_gr).const_mul Complex.I),
    integral_add (hgr_fr.sub hgi_fi) ((hgi_fr.add hgr_fi).const_mul Complex.I),
    integral_sub hfr_gr hfi_gi, integral_sub hgr_fr hgi_fi,
    integral_const_mul, integral_const_mul,
    integral_add hfr_gi hfi_gr, integral_add hgi_fr hgr_fi]
  rw [integral_ofReal_complex (integrable_mul_laplaceBeltrami_real I hfre hgre),
    integral_ofReal_complex (integrable_mul_laplaceBeltrami_real I hfim hgim),
    integral_ofReal_complex (integrable_mul_laplaceBeltrami_real I hfre hgim),
    integral_ofReal_complex (integrable_mul_laplaceBeltrami_real I hfim hgre),
    integral_ofReal_complex ((integrable_mul_laplaceBeltrami_real I hgre hfre).congr
      (Filter.EventuallyEq.of_eq (funext fun x ↦ mul_comm _ _))),
    integral_ofReal_complex ((integrable_mul_laplaceBeltrami_real I hgim hfim).congr
      (Filter.EventuallyEq.of_eq (funext fun x ↦ mul_comm _ _))),
    integral_ofReal_complex ((integrable_mul_laplaceBeltrami_real I hgim hfre).congr
      (Filter.EventuallyEq.of_eq (funext fun x ↦ mul_comm _ _))),
    integral_ofReal_complex ((integrable_mul_laplaceBeltrami_real I hgre hfim).congr
      (Filter.EventuallyEq.of_eq (funext fun x ↦ mul_comm _ _))),
    h_rr, h_ri, h_ir, h_ii]

/-- Dirichlet energy identity for `complexLaplaceBeltrami` against `TauCeti.haarProb G`:
$$\int_G \overline{f(x)} (-\mathcal{L} f(x)) \, dx =
\mathrm{vol}(G)^{-1} \int_G \bigl(\|\nabla \mathrm{Re} f\|^2 +
\|\nabla \mathrm{Im} f\|^2\bigr)\,dV.$$ -/
theorem integral_conj_mul_neg_complexLaplaceBeltrami
    (hbi : IsBiInvariantMetric I G) {f : G → ℂ} (hf : ContMDiff I 𝓘(ℝ, ℂ) 2 f) :
    ∫ x, starRingEnd ℂ (f x) * (-complexLaplaceBeltrami I f x) ∂TauCeti.haarProb G =
      ((TauCeti.riemannianTotalVolume I G)⁻¹ *
        (∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (f y).re) x‖ ^ 2
            ∂TauCeti.riemannianVolume I G +
          ∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (f y).im) x‖ ^ 2
            ∂TauCeti.riemannianVolume I G) : ℝ) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  rw [integral_haarProb_eq_inv_vol_mul_integral_riemannianVolume hbi]
  have hfre : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ (f y).re) := Complex.reCLM.contDiff.contMDiff.comp hf
  have hfim : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ (f y).im) := Complex.imCLM.contDiff.contMDiff.comp hf
  have h1 : (fun x ↦ starRingEnd ℂ (f x) * (-complexLaplaceBeltrami I f x)) =
      (fun x ↦ -(((f x).re * TauCeti.Manifold.laplaceBeltrami I (fun y ↦ (f y).re) x : ℝ) : ℂ) -
        (((f x).im * TauCeti.Manifold.laplaceBeltrami I (fun y ↦ (f y).im) x : ℝ) : ℂ)) +
      (fun x ↦ Complex.I *
        ((((f x).im * TauCeti.Manifold.laplaceBeltrami I (fun y ↦ (f y).re) x : ℝ) : ℂ) -
        (((f x).re * TauCeti.Manifold.laplaceBeltrami I (fun y ↦ (f y).im) x : ℝ) : ℂ))) := by
    ext x; apply Complex.ext <;> simp [complexLaplaceBeltrami_def]; ring
  have hre_int := TauCeti.Manifold.integral_mul_laplaceBeltrami
    (hfre.of_le (by norm_num)) (HasCompactSupport.of_compactSpace _) hfre
  have him_int := TauCeti.Manifold.integral_mul_laplaceBeltrami
    (hfim.of_le (by norm_num)) (HasCompactSupport.of_compactSpace _) hfim
  have hcross := TauCeti.Manifold.integral_mul_laplaceBeltrami_right_eq_left
    hfim (HasCompactSupport.of_compactSpace _) hfre
  have hcross' :
      ∫ x, (f x).im * TauCeti.Manifold.laplaceBeltrami I (fun y ↦ (f y).re) x
        ∂TauCeti.riemannianVolume I G =
      ∫ x, (f x).re * TauCeti.Manifold.laplaceBeltrami I (fun y ↦ (f y).im) x
        ∂TauCeti.riemannianVolume I G := by
    simpa only [mul_comm] using hcross
  simp only [real_inner_self_eq_norm_sq] at hre_int him_int
  have hfr_fr : Integrable (fun x ↦ (((f x).re *
      TauCeti.Manifold.laplaceBeltrami I (fun y ↦ (f y).re) x : ℝ) : ℂ))
      (TauCeti.riemannianVolume I G) := (integrable_mul_laplaceBeltrami_real I hfre hfre).ofReal
  have hfi_fi : Integrable (fun x ↦ (((f x).im *
      TauCeti.Manifold.laplaceBeltrami I (fun y ↦ (f y).im) x : ℝ) : ℂ))
      (TauCeti.riemannianVolume I G) := (integrable_mul_laplaceBeltrami_real I hfim hfim).ofReal
  have hfi_fr : Integrable (fun x ↦ (((f x).im *
      TauCeti.Manifold.laplaceBeltrami I (fun y ↦ (f y).re) x : ℝ) : ℂ))
      (TauCeti.riemannianVolume I G) := (integrable_mul_laplaceBeltrami_real I hfim hfre).ofReal
  have hfr_fi : Integrable (fun x ↦ (((f x).re *
      TauCeti.Manifold.laplaceBeltrami I (fun y ↦ (f y).im) x : ℝ) : ℂ))
      (TauCeti.riemannianVolume I G) := (integrable_mul_laplaceBeltrami_real I hfre hfim).ofReal
  rw [h1]
  erw [integral_add (hfr_fr.neg.sub hfi_fi) ((hfi_fr.sub hfr_fi).const_mul Complex.I),
    integral_sub hfr_fr.neg hfi_fi, integral_neg,
    integral_const_mul, integral_sub hfi_fr hfr_fi]
  rw [integral_ofReal_complex (integrable_mul_laplaceBeltrami_real I hfre hfre),
    integral_ofReal_complex (integrable_mul_laplaceBeltrami_real I hfim hfim),
    integral_ofReal_complex (integrable_mul_laplaceBeltrami_real I hfim hfre),
    integral_ofReal_complex (integrable_mul_laplaceBeltrami_real I hfre hfim),
    hre_int, him_int, hcross']
  simp only [sub_self, mul_zero, add_zero, neg_neg,
    Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_neg]
  ring

end ComplexLaplacian

/-! ### 3. Automatic Smoothness and Schur Eigenvalue of Unitary Representations -/

section SchurEigenvalue

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [IsTopologicalGroup G]
  [LieGroup I ∞ G]

/-- Automatic smoothness of a unitary representation `m : TauCeti.IrrepModel ℂ G`:
the map `x ↦ m.rep x` is $C^\infty$ into
`EuclideanSpace ℂ (Fin m.dim) →L[ℂ] EuclideanSpace ℂ (Fin m.dim)`. -/
theorem IrrepModel.contMDiff_rep (m : TauCeti.IrrepModel ℂ G) :
    ContMDiff I 𝓘(ℝ, EuclideanSpace ℂ (Fin m.dim) →L[ℂ] EuclideanSpace ℂ (Fin m.dim)) ∞
      (fun x : G ↦ m.rep x) := by
  let V := EuclideanSpace ℂ (Fin m.dim)
  let uHom : G →* (V →L[ℂ] V)ˣ :=
    { toFun := fun x ↦
        { val := m.rep x
          inv := m.rep x⁻¹
          val_inv := by rw [← map_mul, mul_inv_cancel, map_one]
          inv_val := by rw [← map_mul, inv_mul_cancel, map_one] }
      map_one' := Units.ext (map_one m.rep)
      map_mul' := fun x y ↦ Units.ext (map_mul m.rep x y) }
  have huCont : Continuous uHom :=
    Units.continuous_iff.mpr ⟨m.continuous_rep, m.continuous_rep.comp continuous_inv⟩
  have hmd : ContMDiff I 𝓘(ℝ, V →L[ℂ] V) ∞ uHom :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom uHom huCont
  exact Units.contMDiff_val.comp hmd

/-- Every matrix coefficient `x ↦ ⟪m.rep x u, v⟫_ℂ` of `m : TauCeti.IrrepModel ℂ G` is
$C^\infty$. -/
theorem IrrepModel.contMDiff_matrixCoeff (m : TauCeti.IrrepModel ℂ G)
    (u v : EuclideanSpace ℂ (Fin m.dim)) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x : G ↦ ⟪m.rep x u, v⟫_ℂ) := by
  let V := EuclideanSpace ℂ (Fin m.dim)
  let L : (V →L[ℂ] V) →L[ℝ] ℂ :=
    { toLinearMap :=
        { toFun := fun A ↦ ⟪A u, v⟫_ℂ
          map_add' := fun A B ↦ by simp [inner_add_left]
          map_smul' := fun c A ↦ by
            change ⟪(c • A) u, v⟫_ℂ = c • ⟪A u, v⟫_ℂ
            rw [smul_apply, ← algebraMap_smul ℂ c (A u), inner_smul_left]
            simp [Complex.real_smul] }
      cont := ((ContinuousLinearMap.apply ℂ V u).continuous.inner continuous_const) }
  exact L.contDiff.contMDiff.comp (IrrepModel.contMDiff_rep m)

variable [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : G ↦ TangentSpace I x)]

/-- The real nonnegative Laplace–Beltrami eigenvalue $\lambda_m^2 \ge 0$ of an irreducible unitary
representation `m : TauCeti.IrrepModel ℂ G`, extracted at the identity from its diagonal matrix
coefficient. -/
noncomputable def laplaceEigenvalue (m : TauCeti.IrrepModel ℂ G) : ℝ :=
  (-complexLaplaceBeltrami I
    (fun x : G ↦ ⟪m.rep x (m.basis ⟨0, m.dim_pos⟩), m.basis ⟨0, m.dim_pos⟩⟫_ℂ) 1).re

omit [IsTopologicalGroup G] [IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x)] in
theorem laplaceEigenvalue_def (m : TauCeti.IrrepModel ℂ G) :
    laplaceEigenvalue (I := I) m =
      (-complexLaplaceBeltrami I
        (fun x : G ↦ ⟪m.rep x (m.basis ⟨0, m.dim_pos⟩), m.basis ⟨0, m.dim_pos⟩⟫_ℂ) 1).re := rfl

private noncomputable def laplaceIntertwiner (m : TauCeti.IrrepModel ℂ G) :
    EuclideanSpace ℂ (Fin m.dim) →L[ℂ] EuclideanSpace ℂ (Fin m.dim) :=
  ∑ k : Fin m.dim,
    (LinearMap.toContinuousLinearMap
      { toFun := fun u ↦
          -complexLaplaceBeltrami I (fun x : G ↦ ⟪m.rep x (m.basis k), u⟫_ℂ) 1
        map_add' := fun u₁ u₂ ↦ by
          have hf₁ : ContMDiff I 𝓘(ℝ, ℂ) 2 (fun x : G ↦ ⟪m.rep x (m.basis k), u₁⟫_ℂ) :=
            (IrrepModel.contMDiff_matrixCoeff m (m.basis k) u₁).of_le (by simp)
          have hf₂ : ContMDiff I 𝓘(ℝ, ℂ) 2 (fun x : G ↦ ⟪m.rep x (m.basis k), u₂⟫_ℂ) :=
            (IrrepModel.contMDiff_matrixCoeff m (m.basis k) u₂).of_le (by simp)
          have hadd : (fun x : G ↦ ⟪m.rep x (m.basis k), u₁ + u₂⟫_ℂ) =
              (fun x ↦ ⟪m.rep x (m.basis k), u₁⟫_ℂ) +
                (fun x ↦ ⟪m.rep x (m.basis k), u₂⟫_ℂ) := by
            ext x; simp [inner_add_right]
          rw [hadd, complexLaplaceBeltrami_add I hf₁ hf₂ 1, neg_add]
        map_smul' := fun c u ↦ by
          have hf : ContMDiff I 𝓘(ℝ, ℂ) 2 (fun x : G ↦ ⟪m.rep x (m.basis k), u⟫_ℂ) :=
            (IrrepModel.contMDiff_matrixCoeff m (m.basis k) u).of_le (by simp)
          have hsmul : (fun x : G ↦ ⟪m.rep x (m.basis k), c • u⟫_ℂ) =
              c • (fun x : G ↦ ⟪m.rep x (m.basis k), u⟫_ℂ) := by
            ext x; simp [inner_smul_right]
          rw [hsmul, complexLaplaceBeltrami_smul I c hf 1]
          simp [mul_neg] }).smulRight (m.basis k)

omit [IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x)] in
private lemma inner_laplaceIntertwiner (m : TauCeti.IrrepModel ℂ G)
    (w u : EuclideanSpace ℂ (Fin m.dim)) :
    ⟪w, laplaceIntertwiner (I := I) m u⟫_ℂ =
      -complexLaplaceBeltrami I (fun x : G ↦ ⟪m.rep x w, u⟫_ℂ) 1 := by
  have hw : w = ∑ k : Fin m.dim, (m.basis.repr w).ofLp k • m.basis k :=
    (m.basis.sum_repr w).symm
  have hsum_fn : (fun x : G ↦ ⟪m.rep x w, u⟫_ℂ) =
      ∑ k : Fin m.dim, (starRingEnd ℂ ((m.basis.repr w).ofLp k)) •
        (fun x : G ↦ ⟪m.rep x (m.basis k), u⟫_ℂ) := by
    ext x
    conv_lhs => rw [hw, map_sum, sum_inner]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_smul, inner_smul_left]
  have hlap_sum :
      complexLaplaceBeltrami I
          (∑ k : Fin m.dim, (starRingEnd ℂ ((m.basis.repr w).ofLp k)) •
            (fun x : G ↦ ⟪m.rep x (m.basis k), u⟫_ℂ)) 1 =
        ∑ k : Fin m.dim, (starRingEnd ℂ ((m.basis.repr w).ofLp k)) *
          complexLaplaceBeltrami I (fun x : G ↦ ⟪m.rep x (m.basis k), u⟫_ℂ) 1 := by
    induction (Finset.univ : Finset (Fin m.dim)) using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      change complexLaplaceBeltrami I (fun _ : G ↦ (0 : ℂ)) 1 = 0
      have h0 := complexLaplaceBeltrami_ofReal I (fun _ : G ↦ (0 : ℝ)) 1
      rw [TauCeti.Manifold.laplaceBeltrami_const] at h0
      simpa using h0
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have ha_md : ContMDiff I 𝓘(ℝ, ℂ) 2 ((starRingEnd ℂ ((m.basis.repr w).ofLp a)) •
          fun x : G ↦ ⟪m.rep x (m.basis a), u⟫_ℂ) :=
        (ContinuousLinearMap.lsmul ℝ ℂ _).contDiff.contMDiff.comp
          ((IrrepModel.contMDiff_matrixCoeff m (m.basis a) u).of_le (by simp))
      have hs_md : ContMDiff I 𝓘(ℝ, ℂ) 2
          (fun x ↦ ∑ k ∈ s, (starRingEnd ℂ ((m.basis.repr w).ofLp k)) *
            ⟪m.rep x (m.basis k), u⟫_ℂ) :=
        ContMDiff.sum fun k _ ↦
          (ContinuousLinearMap.lsmul ℝ ℂ _).contDiff.contMDiff.comp
            ((IrrepModel.contMDiff_matrixCoeff m (m.basis k) u).of_le (by simp))
      have hs_eq : (∑ k ∈ s, (starRingEnd ℂ ((m.basis.repr w).ofLp k)) •
          fun x : G ↦ ⟪m.rep x (m.basis k), u⟫_ℂ) =
          fun x ↦ ∑ k ∈ s, (starRingEnd ℂ ((m.basis.repr w).ofLp k)) *
            ⟪m.rep x (m.basis k), u⟫_ℂ := by
        ext x; simp
      rw [hs_eq] at ih ⊢
      rw [complexLaplaceBeltrami_add I ha_md hs_md 1,
        complexLaplaceBeltrami_smul I _
          ((IrrepModel.contMDiff_matrixCoeff m (m.basis a) u).of_le (by simp)) 1, ih]
  rw [hsum_fn, hlap_sum]
  simp only [laplaceIntertwiner, sum_apply, ContinuousLinearMap.smulRight_apply,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    inner_sum, inner_smul_right, OrthonormalBasis.repr_apply_apply, inner_conj_symm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

omit [IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x)] in
private lemma laplaceIntertwiner_intertwining (hbi : IsBiInvariantMetric I G)
    (m : TauCeti.IrrepModel ℂ G) (a : G) :
    laplaceIntertwiner (I := I) m ∘L m.rep a = m.rep a ∘L laplaceIntertwiner (I := I) m := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_left ℂ fun w ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, inner_laplaceIntertwiner]
  have h1 : (fun x : G ↦ ⟪m.rep x w, m.rep a u⟫_ℂ) =
      fun x : G ↦ ⟪m.rep (a⁻¹ * x) w, u⟫_ℂ := by
    ext x
    rw [map_mul]
    change ⟪m.rep x w, m.rep a u⟫_ℂ = ⟪m.rep a⁻¹ (m.rep x w), u⟫_ℂ
    rw [(m.isUnitary.inner_map_left a⁻¹ (m.rep x w) u), inv_inv]
  have h2 : ⟪w, m.rep a (laplaceIntertwiner (I := I) m u)⟫_ℂ =
      ⟪(m.rep a).adjoint w, laplaceIntertwiner (I := I) m u⟫_ℂ :=
    (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
  have h3 : (fun y : G ↦ ⟪m.rep y ((m.rep a).adjoint w), u⟫_ℂ) =
      fun y : G ↦ ⟪m.rep (y * a⁻¹) w, u⟫_ℂ := by
    ext y
    rw [map_mul]
    congr 1
    simp [m.isUnitary.adjoint_eq_inv]
  rw [h1, complexLaplaceBeltrami_comp_mul_left I hbi a⁻¹
      ((IrrepModel.contMDiff_matrixCoeff m w u).of_le (by simp)) 1, mul_one,
    h2, inner_laplaceIntertwiner, h3, complexLaplaceBeltrami_comp_mul_right I hbi a⁻¹
      ((IrrepModel.contMDiff_matrixCoeff m w u).of_le (by simp)) 1, one_mul]

/-- **Schur eigenvalue theorem for matrix coefficients**: for every irreducible unitary
representation `m : TauCeti.IrrepModel ℂ G` of a compact Lie group with bi-invariant metric,
every matrix coefficient $x \mapsto \langle m(x) u, v\rangle$ is an eigenfunction of $-\mathcal{L}$
with real nonnegative eigenvalue `laplaceEigenvalue m`:
$$-\mathcal{L}(\langle m(\cdot) u, v\rangle)(x) = \lambda_m^2 \langle m(x) u, v\rangle.$$ -/
theorem complexLaplaceBeltrami_matrixCoeff_and_nonneg [I.Boundaryless] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (hbi : IsBiInvariantMetric I G) (m : TauCeti.IrrepModel ℂ G) :
    0 ≤ laplaceEigenvalue (I := I) m ∧
      ∀ (u v : EuclideanSpace ℂ (Fin m.dim)) (x : G),
        -complexLaplaceBeltrami I (fun y : G ↦ ⟪m.rep y u, v⟫_ℂ) x =
          (laplaceEigenvalue (I := I) m : ℂ) * ⟪m.rep x u, v⟫_ℂ := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  let F : ContIntertwiningMap m.rep m.rep :=
    { toContinuousLinearMap := laplaceIntertwiner (I := I) m
      isIntertwining' := fun a ↦ laplaceIntertwiner_intertwining hbi m a }
  obtain ⟨μ, hμ⟩ :=
    (m.rep).exists_eq_smul_one_of_isIrreducible m.isIrreducible F
  have hT_eq : laplaceIntertwiner (I := I) m = μ • (1 : _ →L[ℂ] _) :=
    congrArg ContIntertwiningMap.toContinuousLinearMap hμ
  have h_eval (w z : EuclideanSpace ℂ (Fin m.dim)) :
      -complexLaplaceBeltrami I (fun y : G ↦ ⟪m.rep y w, z⟫_ℂ) 1 = μ * ⟪w, z⟫_ℂ := by
    rw [← inner_laplaceIntertwiner (I := I) m w z, hT_eq]
    simp [inner_smul_right]
  have h_at_x (u v : EuclideanSpace ℂ (Fin m.dim)) (x : G) :
      -complexLaplaceBeltrami I (fun y : G ↦ ⟪m.rep y u, v⟫_ℂ) x =
        μ * ⟪m.rep x u, v⟫_ℂ := by
    have hcomp := complexLaplaceBeltrami_comp_mul_left I hbi x
      ((IrrepModel.contMDiff_matrixCoeff m u v).of_le (by simp)) 1
    rw [mul_one] at hcomp
    have hrep : (fun y : G ↦ ⟪m.rep (x * y) u, v⟫_ℂ) =
        fun y : G ↦ ⟪m.rep y u, (m.rep x).adjoint v⟫_ℂ := by
      ext y
      rw [map_mul]
      change ⟪m.rep x (m.rep y u), v⟫_ℂ = ⟪m.rep y u, (m.rep x).adjoint v⟫_ℂ
      rw [ContinuousLinearMap.adjoint_inner_right]
    rw [← hcomp, hrep, h_eval u ((m.rep x).adjoint v), ContinuousLinearMap.adjoint_inner_right]
  let e₀ := m.basis ⟨0, m.dim_pos⟩
  let φ : G → ℂ := fun y ↦ ⟪m.rep y e₀, e₀⟫_ℂ
  have hφ_md : ContMDiff I 𝓘(ℝ, ℂ) 2 φ :=
    (IrrepModel.contMDiff_matrixCoeff m e₀ e₀).of_le (by simp)
  have h_lhs :
      ∫ x, starRingEnd ℂ (φ x) * (-complexLaplaceBeltrami I φ x) ∂TauCeti.haarProb G =
        μ * (m.dim : ℂ)⁻¹ := by
    have hfun : (fun x ↦ starRingEnd ℂ (φ x) * (-complexLaplaceBeltrami I φ x)) =
        fun x ↦ μ * (starRingEnd ℂ (φ x) * φ x) := by
      ext x; rw [h_at_x e₀ e₀ x]; ring
    rw [hfun, integral_const_mul]
    congr 1
    have hschur := m.rep.schur_orthogonality_basis m.continuous_rep m.isUnitary
      m.isIrreducible m.basis ⟨0, m.dim_pos⟩ ⟨0, m.dim_pos⟩ ⟨0, m.dim_pos⟩ ⟨0, m.dim_pos⟩
    simp only [↓reduceIte, mul_one] at hschur
    rw [ContRepresentation.inner_matrixCoeffLp] at hschur
    have hcomm_int :
        (∫ x, starRingEnd ℂ (φ x) * φ x ∂TauCeti.haarProb G) =
          ∫ x, φ x * starRingEnd ℂ (φ x) ∂TauCeti.haarProb G :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
    exact hcomm_int.trans hschur
  have h_rhs := integral_conj_mul_neg_complexLaplaceBeltrami I hbi hφ_md
  set E_dir : ℝ := (TauCeti.riemannianTotalVolume I G)⁻¹ *
    (∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (φ y).re) x‖ ^ 2
        ∂TauCeti.riemannianVolume I G +
      ∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (φ y).im) x‖ ^ 2
        ∂TauCeti.riemannianVolume I G)
  have hE_nonneg : 0 ≤ E_dir := by
    have hV : 0 ≤ (TauCeti.riemannianTotalVolume I G)⁻¹ :=
      inv_nonneg.mpr TauCeti.riemannianTotalVolume_nonneg
    have h1 : 0 ≤ ∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (φ y).re) x‖ ^ 2
        ∂TauCeti.riemannianVolume I G := integral_nonneg fun _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (φ y).im) x‖ ^ 2
        ∂TauCeti.riemannianVolume I G := integral_nonneg fun _ ↦ sq_nonneg _
    exact mul_nonneg hV (add_nonneg h1 h2)
  have hd_pos : (0 : ℝ) < (m.dim : ℝ) := Nat.cast_pos.mpr m.dim_pos
  have hd_ne : (m.dim : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.dim_pos.ne'
  have hμ_eq : μ = ((m.dim : ℝ) * E_dir : ℝ) := by
    have heq : μ * (m.dim : ℂ)⁻¹ = (E_dir : ℂ) := h_lhs.symm.trans h_rhs
    calc μ = (μ * (m.dim : ℂ)⁻¹) * (m.dim : ℂ) := by
            rw [mul_assoc, inv_mul_cancel₀ hd_ne, mul_one]
      _ = (E_dir : ℂ) * (m.dim : ℂ) := by rw [heq]
      _ = ((m.dim : ℝ) * E_dir : ℝ) := by push_cast; ring
  have he0_inner : ⟪e₀, e₀⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, m.basis.orthonormal.1 ⟨0, m.dim_pos⟩]
    norm_num
  have h_e0 := h_eval e₀ e₀
  rw [he0_inner, mul_one] at h_e0
  have hμ_re : laplaceEigenvalue (I := I) m = (m.dim : ℝ) * E_dir := by
    rw [laplaceEigenvalue_def]
    change (-complexLaplaceBeltrami I φ 1).re = _
    rw [h_e0, hμ_eq, Complex.ofReal_re]
  have hμ_cast : μ = (laplaceEigenvalue (I := I) m : ℂ) := by
    rw [hμ_eq, hμ_re]
  refine ⟨hμ_re ▸ mul_nonneg hd_pos.le hE_nonneg, fun u v x ↦ ?_⟩
  rw [h_at_x u v x, hμ_cast]

/-- Nonnegativity of `laplaceEigenvalue m`: $0 \le \lambda_m^2$. -/
theorem laplaceEigenvalue_nonneg [I.Boundaryless] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (hbi : IsBiInvariantMetric I G) (m : TauCeti.IrrepModel ℂ G) :
    0 ≤ laplaceEigenvalue (I := I) m :=
  (complexLaplaceBeltrami_matrixCoeff_and_nonneg hbi m).1

/-- Eigenfunction identity $-\mathcal{L}(\langle m(\cdot) u, v\rangle)(x) =
\lambda_m^2 \langle m(x) u, v\rangle$. -/
theorem complexLaplaceBeltrami_matrixCoeff [I.Boundaryless] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (hbi : IsBiInvariantMetric I G) (m : TauCeti.IrrepModel ℂ G)
    (u v : EuclideanSpace ℂ (Fin m.dim)) (x : G) :
    -complexLaplaceBeltrami I (fun y : G ↦ ⟪m.rep y u, v⟫_ℂ) x =
      (laplaceEigenvalue (I := I) m : ℂ) * ⟪m.rep x u, v⟫_ℂ :=
  (complexLaplaceBeltrami_matrixCoeff_and_nonneg hbi m).2 u v x

/-- **Fourier symbol of the Laplace–Beltrami operator (`\eqref{symbol}`)**: for any $C^2$ function
$f : G \to \mathbb{C}$,
$$\widehat{\mathcal{L} f}(m) = -\lambda_m^2 \widehat{f}(m).$$ -/
theorem fourierOp_complexLaplaceBeltrami [I.Boundaryless] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (hbi : IsBiInvariantMetric I G) (m : TauCeti.IrrepModel ℂ G)
    {f : G → ℂ} (hf : ContMDiff I 𝓘(ℝ, ℂ) 2 f) :
    m.fourierOp (complexLaplaceBeltrami I f) =
      (-(laplaceEigenvalue (I := I) m : ℂ)) • m.fourierOp f := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have hfre : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ (f y).re) := Complex.reCLM.contDiff.contMDiff.comp hf
  have hfim : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ (f y).im) := Complex.imCLM.contDiff.contMDiff.comp hf
  have hlap_cont : Continuous (complexLaplaceBeltrami I f) := by
    unfold complexLaplaceBeltrami
    exact (Complex.continuous_ofReal.comp (TauCeti.Manifold.continuous_laplaceBeltrami hfre)).add
      (continuous_const.mul
        (Complex.continuous_ofReal.comp (TauCeti.Manifold.continuous_laplaceBeltrami hfim)))
  have hlap_int : Integrable (complexLaplaceBeltrami I f) (TauCeti.haarProb G) :=
    hlap_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf_int : Integrable f (TauCeti.haarProb G) :=
    hf.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ ?_
  rw [m.inner_fourierOp_right hlap_int u v, smul_apply, inner_smul_right,
    m.inner_fourierOp_right hf_int u v]
  have hcomm :
      ∫ x, complexLaplaceBeltrami I f x * ⟪m.rep x u, v⟫_ℂ ∂TauCeti.haarProb G =
        ∫ x, f x * complexLaplaceBeltrami I (fun y ↦ ⟪m.rep y u, v⟫_ℂ) x ∂TauCeti.haarProb G :=
    (integral_mul_complexLaplaceBeltrami_right_eq_left I hbi hf
      ((IrrepModel.contMDiff_matrixCoeff m u v).of_le (by simp))).symm
  have heig_fn :
      (fun x ↦ f x * complexLaplaceBeltrami I (fun y ↦ ⟪m.rep y u, v⟫_ℂ) x) =
        fun x ↦ (-(laplaceEigenvalue (I := I) m : ℂ)) * (f x * ⟪m.rep x u, v⟫_ℂ) := by
    ext x
    have h := complexLaplaceBeltrami_matrixCoeff hbi m u v x
    have h' : complexLaplaceBeltrami I (fun y ↦ ⟪m.rep y u, v⟫_ℂ) x =
        (-(laplaceEigenvalue (I := I) m : ℂ)) * ⟪m.rep x u, v⟫_ℂ := by
      linear_combination -h
    rw [h']
    ring
  rw [hcomm, heig_fn, integral_const_mul]

end SchurEigenvalue

/-! ### 4. Spectral Discreteness, Spectral Gaps, and Zero Mode Characterization -/

section SpectralDiscreteness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [IsTopologicalGroup G]
  [LieGroup I ∞ G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : G ↦ TangentSpace I x)]

private lemma smooth_sobolevH1_norm_sq_bound_of_eigenfunction
    (hbi : IsBiInvariantMetric I G) {φ : G → ℂ} (hφ : ContMDiff I 𝓘(ℝ, ℂ) ∞ φ)
    {lam : ℝ} (_hlam : 0 ≤ lam) (heig : ∀ x, -complexLaplaceBeltrami I φ x = (lam : ℂ) * φ x)
    (hL2 : ∫ x, ‖φ x‖ ^ 2 ∂TauCeti.haarProb G = 1) :
    let u_re : C^∞⟮I, G; ℝ⟯ := ⟨fun x ↦ (φ x).re, Complex.reCLM.contDiff.contMDiff.comp hφ⟩
    let u_im : C^∞⟮I, G; ℝ⟯ := ⟨fun x ↦ (φ x).im, Complex.imCLM.contDiff.contMDiff.comp hφ⟩
    ‖TauCeti.Manifold.SobolevH1.ofSmooth u_re‖ ^ 2 ≤
        TauCeti.riemannianTotalVolume I G * (1 + lam) ∧
      ‖TauCeti.Manifold.SobolevH1.ofSmooth u_im‖ ^ 2 ≤
        TauCeti.riemannianTotalVolume I G * (1 + lam) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  set V := TauCeti.riemannianTotalVolume I G
  have hV_pos : 0 < V := TauCeti.riemannianTotalVolume_pos
  have h_dir := integral_conj_mul_neg_complexLaplaceBeltrami I hbi (hφ.of_le (by simp))
  have h_lhs :
      ∫ x, starRingEnd ℂ (φ x) * (-complexLaplaceBeltrami I φ x) ∂TauCeti.haarProb G =
        (lam : ℂ) := by
    have hfun : (fun x ↦ starRingEnd ℂ (φ x) * (-complexLaplaceBeltrami I φ x)) =
        fun x ↦ (lam : ℂ) * ((‖φ x‖ ^ 2 : ℝ) : ℂ) := by
      ext x
      rw [heig x, mul_left_comm, Complex.conj_mul']
      simp [Complex.ofReal_pow]
    have hre_ofReal : (∫ x, ((‖φ x‖ ^ 2 : ℝ) : ℂ) ∂TauCeti.haarProb G) =
        ((∫ x, ‖φ x‖ ^ 2 ∂TauCeti.haarProb G : ℝ) : ℂ) := integral_ofReal
    rw [hfun, integral_const_mul, hre_ofReal, hL2, Complex.ofReal_one, mul_one]
  have h_grad_sum :
      ∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (φ y).re) x‖ ^ 2
          ∂TauCeti.riemannianVolume I G +
        ∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (φ y).im) x‖ ^ 2
          ∂TauCeti.riemannianVolume I G = V * lam := by
    have hre_eq := congrArg Complex.re (h_lhs.symm.trans h_dir)
    simp only [Complex.ofReal_re] at hre_eq
    calc ∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (φ y).re) x‖ ^ 2
            ∂TauCeti.riemannianVolume I G +
          ∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (φ y).im) x‖ ^ 2
            ∂TauCeti.riemannianVolume I G
        = V * (V⁻¹ * (∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (φ y).re) x‖ ^ 2
            ∂TauCeti.riemannianVolume I G +
          ∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (φ y).im) x‖ ^ 2
            ∂TauCeti.riemannianVolume I G)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hV_pos.ne', one_mul]
      _ = V * lam := by rw [← hre_eq]
  have h_val_sum :
      ∫ x, ((φ x).re) ^ 2 ∂TauCeti.riemannianVolume I G +
        ∫ x, ((φ x).im) ^ 2 ∂TauCeti.riemannianVolume I G = V := by
    have hhaar := integral_haarProb_eq_inv_vol_mul_integral_riemannianVolume hbi
      (fun x ↦ ‖φ x‖ ^ 2)
    rw [hL2, smul_eq_mul] at hhaar
    have hvol_norm : ∫ x, ‖φ x‖ ^ 2 ∂TauCeti.riemannianVolume I G = V := by
      calc ∫ x, ‖φ x‖ ^ 2 ∂TauCeti.riemannianVolume I G
          = V * (V⁻¹ * ∫ x, ‖φ x‖ ^ 2 ∂TauCeti.riemannianVolume I G) := by
            rw [← mul_assoc, mul_inv_cancel₀ hV_pos.ne', one_mul]
        _ = V * 1 := by rw [← hhaar]
        _ = V := mul_one V
    have hsq : (fun x ↦ ‖φ x‖ ^ 2) = fun x ↦ ((φ x).re) ^ 2 + ((φ x).im) ^ 2 := by
      ext x; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hre_int : Integrable (fun x ↦ ((φ x).re) ^ 2) (TauCeti.riemannianVolume I G) :=
      ((Complex.reCLM.contDiff.contMDiff.comp hφ).continuous.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have him_int : Integrable (fun x ↦ ((φ x).im) ^ 2) (TauCeti.riemannianVolume I G) :=
      ((Complex.imCLM.contDiff.contMDiff.comp hφ).continuous.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hsq, integral_add hre_int him_int] at hvol_norm
    exact hvol_norm
  have hg1 : 0 ≤ ∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (φ y).re) x‖ ^ 2
      ∂TauCeti.riemannianVolume I G := integral_nonneg fun _ ↦ sq_nonneg _
  have hg2 : 0 ≤ ∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (φ y).im) x‖ ^ 2
      ∂TauCeti.riemannianVolume I G := integral_nonneg fun _ ↦ sq_nonneg _
  have hv1 : 0 ≤ ∫ x, ((φ x).re) ^ 2 ∂TauCeti.riemannianVolume I G :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hv2 : 0 ≤ ∫ x, ((φ x).im) ^ 2 ∂TauCeti.riemannianVolume I G :=
    integral_nonneg fun _ ↦ sq_nonneg _
  intro u_re u_im
  rw [TauCeti.Manifold.SobolevH1.norm_ofSmooth_sq u_re,
    TauCeti.Manifold.SobolevH1.norm_ofSmooth_sq u_im]
  change (∫ x, (φ x).re ^ 2 ∂TauCeti.riemannianVolume I G +
      ∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (φ y).re) x‖ ^ 2
        ∂TauCeti.riemannianVolume I G ≤ V * (1 + lam)) ∧
    (∫ x, (φ x).im ^ 2 ∂TauCeti.riemannianVolume I G +
      ∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (φ y).im) x‖ ^ 2
        ∂TauCeti.riemannianVolume I G ≤ V * (1 + lam))
  refine ⟨by linarith, by linarith⟩

/-- **Discreteness of the Laplace–Beltrami spectrum**: for any irreducible unitary dual skeleton
`h : TauCeti.IsIrrepSkeleton models` and any threshold $R \in \mathbb{R}$, the set of
representations with $\lambda_i^2 \le R$ is finite. -/
theorem finite_laplaceEigenvalue_le (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models) (R : ℝ) :
    {i : ι | laplaceEigenvalue (I := I) (models i) ≤ R}.Finite := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  by_contra hinf
  have : Infinite {i : ι | laplaceEigenvalue (I := I) (models i) ≤ R} :=
    Set.infinite_coe_iff.mpr hinf
  let emb := Infinite.natEmbedding {i : ι | laplaceEigenvalue (I := I) (models i) ≤ R}
  let idx : ℕ → ι := fun k ↦ (emb k).1
  have hidx_inj : Function.Injective idx := fun a b hab ↦
    emb.injective (Subtype.ext hab)
  have hidx_le : ∀ k, laplaceEigenvalue (I := I) (models (idx k)) ≤ R := fun k ↦ (emb k).2
  set V := TauCeti.riemannianTotalVolume I G
  have hV_pos : 0 < V := TauCeti.riemannianTotalVolume_pos
  have hR_nn : 0 ≤ max R 0 := le_max_right R 0
  let φ : ℕ → G → ℂ := fun k x ↦
    (Real.sqrt (models (idx k)).dim : ℂ) *
      ⟪(models (idx k)).rep x ((models (idx k)).basis ⟨0, (models (idx k)).dim_pos⟩),
        (models (idx k)).basis ⟨0, (models (idx k)).dim_pos⟩⟫_ℂ
  have hφ_md : ∀ k, ContMDiff I 𝓘(ℝ, ℂ) ∞ (φ k) := fun k ↦
    (ContinuousLinearMap.lsmul ℝ ℂ (Real.sqrt (models (idx k)).dim : ℂ)).contDiff.contMDiff.comp
      (IrrepModel.contMDiff_matrixCoeff (models (idx k))
        ((models (idx k)).basis ⟨0, (models (idx k)).dim_pos⟩)
        ((models (idx k)).basis ⟨0, (models (idx k)).dim_pos⟩))
  have hφ_eig : ∀ k x, -complexLaplaceBeltrami I (φ k) x =
      (laplaceEigenvalue (I := I) (models (idx k)) : ℂ) * φ k x := by
    intro k x
    let e₀ := (models (idx k)).basis ⟨0, (models (idx k)).dim_pos⟩
    let ψ : G → ℂ := fun y ↦ ⟪(models (idx k)).rep y e₀, e₀⟫_ℂ
    have hsmul : φ k = (Real.sqrt (models (idx k)).dim : ℂ) • ψ := rfl
    have hψ_md : ContMDiff I 𝓘(ℝ, ℂ) 2 ψ :=
      (IrrepModel.contMDiff_matrixCoeff (models (idx k)) e₀ e₀).of_le (by simp)
    rw [hsmul, complexLaplaceBeltrami_smul I _ hψ_md x]
    have hmc : -complexLaplaceBeltrami I ψ x =
        (laplaceEigenvalue (I := I) (models (idx k)) : ℂ) * ψ x :=
      complexLaplaceBeltrami_matrixCoeff hbi (models (idx k)) e₀ e₀ x
    calc -((Real.sqrt (models (idx k)).dim : ℂ) * complexLaplaceBeltrami I ψ x)
        = (Real.sqrt (models (idx k)).dim : ℂ) * (-complexLaplaceBeltrami I ψ x) := by ring
      _ = (Real.sqrt (models (idx k)).dim : ℂ) *
            ((laplaceEigenvalue (I := I) (models (idx k)) : ℂ) * ψ x) := by rw [hmc]
      _ = (laplaceEigenvalue (I := I) (models (idx k)) : ℂ) *
            ((Real.sqrt (models (idx k)).dim : ℂ) * ψ x) := by ring
  let pw : ℕ → Lp ℂ 2 (TauCeti.haarProb G) := fun k ↦
    TauCeti.peterWeylFamily models ⟨idx k, ⟨0, (models (idx k)).dim_pos⟩,
      ⟨0, (models (idx k)).dim_pos⟩⟩
  have hpw_ortho : Orthonormal ℂ pw :=
    h.orthonormal_peterWeylFamily.comp _ fun a b hab ↦
      hidx_inj (congrArg Sigma.fst hab)
  have hpw_ae : ∀ k, pw k =ᵐ[TauCeti.haarProb G] φ k := by
    intro k
    filter_upwards [TauCeti.coeFn_peterWeylFamily models
      ⟨idx k, ⟨0, (models (idx k)).dim_pos⟩, ⟨0, (models (idx k)).dim_pos⟩⟩] with x hx
    exact hx
  have hφ_L2 : ∀ k, ∫ x, ‖φ k x‖ ^ 2 ∂TauCeti.haarProb G = 1 := by
    intro k
    have hnorm := hpw_ortho.1 k
    have hsq : ‖pw k‖ ^ 2 = 1 := by rw [hnorm, one_pow]
    rw [← Lp.integral_norm_sq_eq_norm_sq] at hsq
    have hcongr : ∫ x, ‖pw k x‖ ^ 2 ∂TauCeti.haarProb G =
        ∫ x, ‖φ k x‖ ^ 2 ∂TauCeti.haarProb G :=
      integral_congr_ae ((hpw_ae k).mono fun x hx ↦ by dsimp only; rw [hx])
    exact hcongr.symm.trans hsq
  let w_re : ℕ → TauCeti.Manifold.SobolevH1 I G := fun k ↦
    TauCeti.Manifold.SobolevH1.ofSmooth
      ⟨fun x ↦ (φ k x).re, Complex.reCLM.contDiff.contMDiff.comp (hφ_md k)⟩
  let w_im : ℕ → TauCeti.Manifold.SobolevH1 I G := fun k ↦
    TauCeti.Manifold.SobolevH1.ofSmooth
      ⟨fun x ↦ (φ k x).im, Complex.imCLM.contDiff.contMDiff.comp (hφ_md k)⟩
  have hw_bdd : ∀ k, ‖w_re k‖ ^ 2 ≤ V * (1 + max R 0) ∧
      ‖w_im k‖ ^ 2 ≤ V * (1 + max R 0) := by
    intro k
    obtain ⟨h1, h2⟩ := smooth_sobolevH1_norm_sq_bound_of_eigenfunction hbi (hφ_md k)
      (laplaceEigenvalue_nonneg hbi _) (hφ_eig k) (hφ_L2 k)
    have hle : V * (1 + laplaceEigenvalue (I := I) (models (idx k))) ≤ V * (1 + max R 0) :=
      mul_le_mul_of_nonneg_left (by linarith [hidx_le k, le_max_left R 0]) hV_pos.le
    exact ⟨h1.trans hle, h2.trans hle⟩
  have hcomp := TauCeti.Manifold.SobolevH1.isCompactOperator_toLp (I := I) (M := G)
  obtain ⟨_, _, σ₁, hσ₁_mono, htend_re⟩ :=
    (hcomp.isCompact_closure_image_closedBall
      (r := Real.sqrt (V * (1 + max R 0)))).tendsto_subseq fun k ↦
      subset_closure ⟨w_re k, mem_closedBall_zero_iff.mpr
        (Real.le_sqrt_of_sq_le (hw_bdd k).1), rfl⟩
  have hcauchy_re : CauchySeq (fun k ↦ TauCeti.Manifold.SobolevH1.toLp (w_re (σ₁ k))) :=
    htend_re.cauchySeq
  obtain ⟨_, _, σ₂, hσ₂_mono, htend_im⟩ :=
    (hcomp.isCompact_closure_image_closedBall
      (r := Real.sqrt (V * (1 + max R 0)))).tendsto_subseq fun k ↦
      subset_closure ⟨w_im (σ₁ k), mem_closedBall_zero_iff.mpr
        (Real.le_sqrt_of_sq_le (hw_bdd (σ₁ k)).2), rfl⟩
  have hcauchy_im : CauchySeq (fun k ↦ TauCeti.Manifold.SobolevH1.toLp (w_im (σ₁ (σ₂ k)))) :=
    htend_im.cauchySeq
  let σ := σ₁ ∘ σ₂
  have hre_sub : CauchySeq (fun k ↦ TauCeti.Manifold.SobolevH1.toLp (w_re (σ k))) :=
    hcauchy_re.comp_tendsto hσ₂_mono.tendsto_atTop
  have him_sub : CauchySeq (fun k ↦ TauCeti.Manifold.SobolevH1.toLp (w_im (σ k))) :=
    hcauchy_im
  rw [Metric.cauchySeq_iff] at hre_sub him_sub
  obtain ⟨N₁, hN₁⟩ := hre_sub (Real.sqrt V / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := him_sub (Real.sqrt V / 4) (by positivity)
  let N := max N₁ N₂
  have h_re_diff :
      dist (TauCeti.Manifold.SobolevH1.toLp (w_re (σ (N + 1))))
        (TauCeti.Manifold.SobolevH1.toLp (w_re (σ N))) < Real.sqrt V / 4 :=
    hN₁ (N + 1) (Nat.le_succ_of_le (le_max_left N₁ N₂)) N (le_max_left N₁ N₂)
  have h_im_diff :
      dist (TauCeti.Manifold.SobolevH1.toLp (w_im (σ (N + 1))))
        (TauCeti.Manifold.SobolevH1.toLp (w_im (σ N))) < Real.sqrt V / 4 :=
    hN₂ (N + 1) (Nat.le_succ_of_le (le_max_right N₁ N₂)) N (le_max_right N₁ N₂)
  have h_l2_diff_sq :
      ‖pw (σ (N + 1)) - pw (σ N)‖ ^ 2 = 2 := by
    have hne : σ (N + 1) ≠ σ N := ne_of_gt ((hσ₁_mono.comp hσ₂_mono) (Nat.lt_succ_self N))
    rw [norm_sub_sq (𝕜 := ℂ), hpw_ortho.1 (σ (N + 1)), hpw_ortho.1 (σ N), hpw_ortho.2 hne]
    norm_num
  have h_vol_diff_sq :
      V * ‖pw (σ (N + 1)) - pw (σ N)‖ ^ 2 =
        ‖TauCeti.Manifold.SobolevH1.toLp (w_re (σ (N + 1))) -
          TauCeti.Manifold.SobolevH1.toLp (w_re (σ N))‖ ^ 2 +
        ‖TauCeti.Manifold.SobolevH1.toLp (w_im (σ (N + 1))) -
          TauCeti.Manifold.SobolevH1.toLp (w_im (σ N))‖ ^ 2 := by
    have hhaar := integral_haarProb_eq_inv_vol_mul_integral_riemannianVolume hbi
      (fun x ↦ ‖(pw (σ (N + 1)) - pw (σ N)) x‖ ^ 2)
    rw [Lp.integral_norm_sq_eq_norm_sq, smul_eq_mul] at hhaar
    have hvol_eq :
        ∫ x, ‖(pw (σ (N + 1)) - pw (σ N)) x‖ ^ 2 ∂TauCeti.riemannianVolume I G =
          V * ‖pw (σ (N + 1)) - pw (σ N)‖ ^ 2 := by
      calc ∫ x, ‖(pw (σ (N + 1)) - pw (σ N)) x‖ ^ 2 ∂TauCeti.riemannianVolume I G
          = V * (V⁻¹ * ∫ x, ‖(pw (σ (N + 1)) - pw (σ N)) x‖ ^ 2
              ∂TauCeti.riemannianVolume I G) := by
            rw [← mul_assoc, mul_inv_cancel₀ hV_pos.ne', one_mul]
        _ = V * ‖pw (σ (N + 1)) - pw (σ N)‖ ^ 2 := by rw [← hhaar]
    rw [← hvol_eq, ← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
    have hae_of_haar : ∀ {f g : G → ℂ},
        f =ᵐ[TauCeti.haarProb G] g → f =ᵐ[TauCeti.riemannianVolume I G] g := by
      intro f g hfg
      change ∀ᵐ x ∂TauCeti.haarProb G, f x = g x at hfg
      rw [haarProb_eq_inv_vol_smul_riemannianVolume hbi, ae_iff] at hfg
      simp only [smul_apply, smul_eq_mul, mul_eq_zero] at hfg
      exact ae_iff.mpr (hfg.resolve_left (by positivity))
    have hae_diff : (fun x ↦ ‖(pw (σ (N + 1)) - pw (σ N)) x‖ ^ 2) =ᵐ[TauCeti.riemannianVolume I G]
        fun x ↦ ‖(TauCeti.Manifold.SobolevH1.toLp (w_re (σ (N + 1))) -
            TauCeti.Manifold.SobolevH1.toLp (w_re (σ N))) x‖ ^ 2 +
          ‖(TauCeti.Manifold.SobolevH1.toLp (w_im (σ (N + 1))) -
            TauCeti.Manifold.SobolevH1.toLp (w_im (σ N))) x‖ ^ 2 := by
      filter_upwards [hae_of_haar (Lp.coeFn_sub (pw (σ (N + 1))) (pw (σ N))),
        Lp.coeFn_sub (TauCeti.Manifold.SobolevH1.toLp (w_re (σ (N + 1))))
          (TauCeti.Manifold.SobolevH1.toLp (w_re (σ N))),
        Lp.coeFn_sub (TauCeti.Manifold.SobolevH1.toLp (w_im (σ (N + 1))))
          (TauCeti.Manifold.SobolevH1.toLp (w_im (σ N))),
        hae_of_haar (hpw_ae (σ (N + 1))), hae_of_haar (hpw_ae (σ N)),
        TauCeti.Manifold.SobolevH1.toLp_ofSmooth_ae_eq
          ⟨fun x ↦ (φ (σ (N + 1)) x).re, Complex.reCLM.contDiff.contMDiff.comp (hφ_md (σ (N + 1)))⟩,
        TauCeti.Manifold.SobolevH1.toLp_ofSmooth_ae_eq
          ⟨fun x ↦ (φ (σ N) x).re, Complex.reCLM.contDiff.contMDiff.comp (hφ_md (σ N))⟩,
        TauCeti.Manifold.SobolevH1.toLp_ofSmooth_ae_eq
          ⟨fun x ↦ (φ (σ (N + 1)) x).im, Complex.imCLM.contDiff.contMDiff.comp (hφ_md (σ (N + 1)))⟩,
        TauCeti.Manifold.SobolevH1.toLp_ofSmooth_ae_eq
          ⟨fun x ↦ (φ (σ N) x).im, Complex.imCLM.contDiff.contMDiff.comp (hφ_md (σ N))⟩]
        with x hsub hsub_re hsub_im hp1 hp2 hr1 hr2 hi1 hi2
      have hr1' : (TauCeti.Manifold.SobolevH1.toLp (w_re (σ (N + 1))) : G → ℝ) x =
          (φ (σ (N + 1)) x).re := hr1
      have hr2' : (TauCeti.Manifold.SobolevH1.toLp (w_re (σ N)) : G → ℝ) x =
          (φ (σ N) x).re := hr2
      have hi1' : (TauCeti.Manifold.SobolevH1.toLp (w_im (σ (N + 1))) : G → ℝ) x =
          (φ (σ (N + 1)) x).im := hi1
      have hi2' : (TauCeti.Manifold.SobolevH1.toLp (w_im (σ N)) : G → ℝ) x =
          (φ (σ N) x).im := hi2
      rw [hsub, Pi.sub_apply, hp1, hp2, hsub_re, Pi.sub_apply, hr1', hr2',
        hsub_im, Pi.sub_apply, hi1', hi2']
      simp only [Real.norm_eq_abs, sq_abs]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      ring
    have hint_re : Integrable
        (fun x ↦ ‖(TauCeti.Manifold.SobolevH1.toLp (w_re (σ (N + 1))) -
          TauCeti.Manifold.SobolevH1.toLp (w_re (σ N))) x‖ ^ 2)
        (TauCeti.riemannianVolume I G) := by
      have hm := (Lp.memLp (TauCeti.Manifold.SobolevH1.toLp (w_re (σ (N + 1))) -
        TauCeti.Manifold.SobolevH1.toLp (w_re (σ N)))).integrable_norm_rpow
        two_ne_zero ENNReal.ofNat_ne_top
      simpa using hm
    have hint_im : Integrable
        (fun x ↦ ‖(TauCeti.Manifold.SobolevH1.toLp (w_im (σ (N + 1))) -
          TauCeti.Manifold.SobolevH1.toLp (w_im (σ N))) x‖ ^ 2)
        (TauCeti.riemannianVolume I G) := by
      have hm := (Lp.memLp (TauCeti.Manifold.SobolevH1.toLp (w_im (σ (N + 1))) -
        TauCeti.Manifold.SobolevH1.toLp (w_im (σ N)))).integrable_norm_rpow
        two_ne_zero ENNReal.ofNat_ne_top
      simpa using hm
    rw [integral_congr_ae hae_diff, integral_add hint_re hint_im]
  rw [h_l2_diff_sq] at h_vol_diff_sq
  rw [dist_eq_norm] at h_re_diff h_im_diff
  have h1 : ‖TauCeti.Manifold.SobolevH1.toLp (w_re (σ (N + 1))) -
      TauCeti.Manifold.SobolevH1.toLp (w_re (σ N))‖ ^ 2 < V / 16 := by
    calc _ < (Real.sqrt V / 4) ^ 2 := by gcongr
      _ = V / 16 := by rw [div_pow, Real.sq_sqrt hV_pos.le]; norm_num
  have h2 : ‖TauCeti.Manifold.SobolevH1.toLp (w_im (σ (N + 1))) -
      TauCeti.Manifold.SobolevH1.toLp (w_im (σ N))‖ ^ 2 < V / 16 := by
    calc _ < (Real.sqrt V / 4) ^ 2 := by gcongr
      _ = V / 16 := by rw [div_pow, Real.sq_sqrt hV_pos.le]; norm_num
  linarith

/-- **Spectral gap on $\mathcal{R}_2 = \{[\xi] \in \widehat{G} : 0 < \lambda_\xi^2 < 1\}$
(`\eqref{eqA}`)**: there exist constants $0 < \delta_1 \le \delta_2 < 1$ such that
$\delta_1 \le \lambda_i^2 \le \delta_2$ for all $i$ with $0 < \lambda_i^2 < 1$. -/
theorem exists_spectralGap_regionTwo (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models) :
    ∃ δ₁ δ₂ : ℝ, 0 < δ₁ ∧ δ₁ ≤ δ₂ ∧ δ₂ < 1 ∧
      ∀ i : ι, 0 < laplaceEigenvalue (I := I) (models i) →
        laplaceEigenvalue (I := I) (models i) < 1 →
        δ₁ ≤ laplaceEigenvalue (I := I) (models i) ∧
          laplaceEigenvalue (I := I) (models i) ≤ δ₂ := by
  let S : Set ι := {i : ι | 0 < laplaceEigenvalue (I := I) (models i) ∧
    laplaceEigenvalue (I := I) (models i) < 1}
  have hfin : S.Finite :=
    (finite_laplaceEigenvalue_le hbi h 1).subset fun i hi ↦ hi.2.le
  rcases hfin.toFinset.eq_empty_or_nonempty with hemp | hne
  · refine ⟨1 / 2, 1 / 2, by norm_num, le_rfl, by norm_num, fun i h0 h1 ↦ ?_⟩
    have hmem : i ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨h0, h1⟩
    rw [hemp] at hmem
    exact absurd hmem (Finset.notMem_empty i)
  · let vals : Finset ℝ := hfin.toFinset.image (fun i ↦ laplaceEigenvalue (I := I) (models i))
    have hvals_ne : vals.Nonempty := hne.image _
    refine ⟨vals.min' hvals_ne, vals.max' hvals_ne, ?_, Finset.min'_le_max' vals hvals_ne, ?_,
      fun i h0 h1 ↦ ?_⟩
    · obtain ⟨i₀, hi₀, heq⟩ := Finset.mem_image.mp (Finset.min'_mem vals hvals_ne)
      rw [← heq]
      exact (hfin.mem_toFinset.mp hi₀).1
    · obtain ⟨i₁, hi₁, heq⟩ := Finset.mem_image.mp (Finset.max'_mem vals hvals_ne)
      rw [← heq]
      exact (hfin.mem_toFinset.mp hi₁).2
    · have hmem : laplaceEigenvalue (I := I) (models i) ∈ vals :=
        Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr ⟨h0, h1⟩)
      exact ⟨Finset.min'_le vals _ hmem, Finset.le_max' vals _ hmem⟩

/-- **Spectral gap on $\mathcal{R}_4 = \{[\xi] \in \widehat{G} : \lambda_\xi^2 > 1\}$
(`\eqref{eqB}`)**: there exists $\delta_3 > 1$ such that $\delta_3 \le \lambda_i^2$ for all
$i$ with $\lambda_i^2 > 1$. -/
theorem exists_spectralGap_regionFour (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models) :
    ∃ δ₃ : ℝ, 1 < δ₃ ∧
      ∀ i : ι, 1 < laplaceEigenvalue (I := I) (models i) →
        δ₃ ≤ laplaceEigenvalue (I := I) (models i) := by
  let S : Set ι := {i : ι | 1 < laplaceEigenvalue (I := I) (models i) ∧
    laplaceEigenvalue (I := I) (models i) ≤ 2}
  have hfin : S.Finite :=
    (finite_laplaceEigenvalue_le hbi h 2).subset fun i hi ↦ hi.2
  rcases hfin.toFinset.eq_empty_or_nonempty with hemp | hne
  · refine ⟨2, by norm_num, fun i h1 ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hmem : i ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨h1, hlt.le⟩
    rw [hemp] at hmem
    exact absurd hmem (Finset.notMem_empty i)
  · let vals : Finset ℝ := hfin.toFinset.image (fun i ↦ laplaceEigenvalue (I := I) (models i))
    have hvals_ne : vals.Nonempty := hne.image _
    refine ⟨vals.min' hvals_ne, ?_, fun i h1 ↦ ?_⟩
    · obtain ⟨i₀, hi₀, heq⟩ := Finset.mem_image.mp (Finset.min'_mem vals hvals_ne)
      rw [← heq]
      exact (hfin.mem_toFinset.mp hi₀).1
    · by_cases h2 : laplaceEigenvalue (I := I) (models i) ≤ 2
      · exact Finset.min'_le vals _ (Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr ⟨h1, h2⟩))
      · push Not at h2
        have hmin_le : vals.min' hvals_ne ≤ 2 := by
          obtain ⟨i₀, hi₀, heq⟩ := Finset.mem_image.mp (Finset.min'_mem vals hvals_ne)
          rw [← heq]
          exact (hfin.mem_toFinset.mp hi₀).2
        linarith

/-- **Zero-eigenvalue characterization on a compact connected Lie group**: $\lambda_m^2 = 0$ if and
only if $m$ is the trivial representation ($m.\mathrm{rep}(x) = 1$ for all $x \in G$), which forces
$d_m = 1$ by irreducibility. -/
theorem laplaceEigenvalue_eq_zero_iff_trivial [PreconnectedSpace G]
    (hbi : IsBiInvariantMetric I G) (m : TauCeti.IrrepModel ℂ G) :
    laplaceEigenvalue (I := I) m = 0 ↔ ∀ x : G, m.rep x = 1 := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  constructor
  · intro h0
    have h_entry (j k : Fin m.dim) :
        ∀ x : G, ⟪m.rep x (m.basis k), m.basis j⟫_ℂ = ⟪m.basis k, m.basis j⟫_ℂ := by
      let φ : G → ℂ := fun x ↦ ⟪m.rep x (m.basis k), m.basis j⟫_ℂ
      have hφ_md : ContMDiff I 𝓘(ℝ, ℂ) ∞ φ :=
        IrrepModel.contMDiff_matrixCoeff m (m.basis k) (m.basis j)
      have heig : ∀ x, -complexLaplaceBeltrami I φ x = 0 := by
        intro x
        rw [complexLaplaceBeltrami_matrixCoeff hbi m (m.basis k) (m.basis j) x, h0]
        simp
      have h_dir := integral_conj_mul_neg_complexLaplaceBeltrami I hbi (hφ_md.of_le (by simp))
      simp only [heig, mul_zero, integral_zero] at h_dir
      have hV_pos : 0 < TauCeti.riemannianTotalVolume I G :=
        TauCeti.riemannianTotalVolume_pos
      have hre_eq := congrArg Complex.re h_dir
      simp only [Complex.zero_re, Complex.ofReal_re] at hre_eq
      have hsum0 :
          ∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (φ y).re) x‖ ^ 2
              ∂TauCeti.riemannianVolume I G +
            ∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (φ y).im) x‖ ^ 2
              ∂TauCeti.riemannianVolume I G = 0 :=
        (mul_eq_zero.mp hre_eq.symm).resolve_left (inv_ne_zero hV_pos.ne')
      have hg1_nn : 0 ≤ ∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (φ y).re) x‖ ^ 2
          ∂TauCeti.riemannianVolume I G := integral_nonneg fun _ ↦ sq_nonneg _
      have hg2_nn : 0 ≤ ∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (φ y).im) x‖ ^ 2
          ∂TauCeti.riemannianVolume I G := integral_nonneg fun _ ↦ sq_nonneg _
      have hg1_zero : ∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (φ y).re) x‖ ^ 2
          ∂TauCeti.riemannianVolume I G = 0 := by linarith
      have hg2_zero : ∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (φ y).im) x‖ ^ 2
          ∂TauCeti.riemannianVolume I G = 0 := by linarith
      let u_re : C^∞⟮I, G; ℝ⟯ := ⟨fun y ↦ (φ y).re, Complex.reCLM.contDiff.contMDiff.comp hφ_md⟩
      let u_im : C^∞⟮I, G; ℝ⟯ := ⟨fun y ↦ (φ y).im, Complex.imCLM.contDiff.contMDiff.comp hφ_md⟩
      have hd1 : TauCeti.Manifold.SobolevH1.dirichletForm
          (TauCeti.Manifold.SobolevH1.ofSmooth u_re)
          (TauCeti.Manifold.SobolevH1.ofSmooth u_re) = 0 := by
        rw [TauCeti.Manifold.SobolevH1.dirichletForm_ofSmooth]
        change ∫ x, inner ℝ (TauCeti.Manifold.mgradient I (fun y ↦ (φ y).re) x)
          (TauCeti.Manifold.mgradient I (fun y ↦ (φ y).re) x) ∂TauCeti.riemannianVolume I G = 0
        simp only [real_inner_self_eq_norm_sq]
        exact hg1_zero
      have hd2 : TauCeti.Manifold.SobolevH1.dirichletForm
          (TauCeti.Manifold.SobolevH1.ofSmooth u_im)
          (TauCeti.Manifold.SobolevH1.ofSmooth u_im) = 0 := by
        rw [TauCeti.Manifold.SobolevH1.dirichletForm_ofSmooth]
        change ∫ x, inner ℝ (TauCeti.Manifold.mgradient I (fun y ↦ (φ y).im) x)
          (TauCeti.Manifold.mgradient I (fun y ↦ (φ y).im) x) ∂TauCeti.riemannianVolume I G = 0
        simp only [real_inner_self_eq_norm_sq]
        exact hg2_zero
      obtain ⟨c₁, hc₁⟩ :=
        TauCeti.Manifold.SobolevH1.exists_eq_ofSmooth_const_of_dirichletForm_eq_zero hd1
      obtain ⟨c₂, hc₂⟩ :=
        TauCeti.Manifold.SobolevH1.exists_eq_ofSmooth_const_of_dirichletForm_eq_zero hd2
      have hre_const : ∀ x : G, (φ x).re = c₁ := by
        have hae := TauCeti.Manifold.SobolevH1.toLp_ofSmooth_ae_eq u_re
        rw [hc₁] at hae
        have hae' : (fun x : G ↦ (φ x).re) =ᵐ[TauCeti.riemannianVolume I G] fun _ ↦ c₁ :=
          hae.symm.trans
            (TauCeti.Manifold.SobolevH1.toLp_ofSmooth_ae_eq (ContMDiffMap.const c₁))
        have hae_haar : (fun x : G ↦ (φ x).re) =ᵐ[TauCeti.haarProb G] fun _ ↦ c₁ := by
          change ∀ᵐ x ∂TauCeti.haarProb G, (φ x).re = c₁
          rw [haarProb_eq_inv_vol_smul_riemannianVolume hbi, ae_iff]
          simp only [smul_apply, smul_eq_mul, mul_eq_zero]
          exact Or.inr (ae_iff.mp hae')
        have hcont : Continuous (fun x : G ↦ (φ x).re) := u_re.contMDiff.continuous
        exact fun x ↦ congrFun ((hcont.ae_eq_iff_eq (μ := TauCeti.haarProb G) continuous_const).mp
          hae_haar) x
      have him_const : ∀ x : G, (φ x).im = c₂ := by
        have hae := TauCeti.Manifold.SobolevH1.toLp_ofSmooth_ae_eq u_im
        rw [hc₂] at hae
        have hae' : (fun x : G ↦ (φ x).im) =ᵐ[TauCeti.riemannianVolume I G] fun _ ↦ c₂ :=
          hae.symm.trans
            (TauCeti.Manifold.SobolevH1.toLp_ofSmooth_ae_eq (ContMDiffMap.const c₂))
        have hae_haar : (fun x : G ↦ (φ x).im) =ᵐ[TauCeti.haarProb G] fun _ ↦ c₂ := by
          change ∀ᵐ x ∂TauCeti.haarProb G, (φ x).im = c₂
          rw [haarProb_eq_inv_vol_smul_riemannianVolume hbi, ae_iff]
          simp only [smul_apply, smul_eq_mul, mul_eq_zero]
          exact Or.inr (ae_iff.mp hae')
        have hcont : Continuous (fun x : G ↦ (φ x).im) := u_im.contMDiff.continuous
        exact fun x ↦ congrFun ((hcont.ae_eq_iff_eq (μ := TauCeti.haarProb G) continuous_const).mp
          hae_haar) x
      intro x
      apply Complex.ext
      · rw [hre_const x, ← hre_const 1]; simp [φ]
      · rw [him_const x, ← him_const 1]; simp [φ]
    intro x
    refine ContinuousLinearMap.ext fun u ↦ ?_
    rw [← m.basis.sum_repr u, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul]
    congr 1
    refine ext_inner_left ℂ fun y ↦ ?_
    rw [← m.basis.sum_repr y, sum_inner, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, inner_smul_left]
    congr 1
    have hj := h_entry j k x
    rw [← inner_conj_symm (m.basis j) ((m.rep x) (m.basis k)),
      ← inner_conj_symm (m.basis j) (m.basis k)]
    exact congrArg (starRingEnd ℂ) hj
  · intro htriv
    rw [laplaceEigenvalue_def]
    have he0_inner : ⟪m.basis ⟨0, m.dim_pos⟩, m.basis ⟨0, m.dim_pos⟩⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, m.basis.orthonormal.1 ⟨0, m.dim_pos⟩]
      norm_num
    have hfun : (fun x : G ↦ ⟪m.rep x (m.basis ⟨0, m.dim_pos⟩),
        m.basis ⟨0, m.dim_pos⟩⟫_ℂ) = fun _ ↦ (1 : ℂ) := by
      ext x; rw [htriv x]; exact he0_inner
    rw [hfun]
    have h0 := complexLaplaceBeltrami_ofReal I (fun _ : G ↦ (1 : ℝ)) 1
    have hlap1 : TauCeti.Manifold.laplaceBeltrami I (fun _ : G ↦ (1 : ℝ)) 1 = 0 :=
      TauCeti.Manifold.laplaceBeltrami_const (I := I) (1 : ℝ) 1
    rw [hlap1] at h0
    have h0' : complexLaplaceBeltrami I (fun _ : G ↦ (1 : ℂ)) 1 = 0 := by simpa using h0
    rw [h0', neg_zero, Complex.zero_re]

end SpectralDiscreteness

end Papers.arxiv_2207_06645

