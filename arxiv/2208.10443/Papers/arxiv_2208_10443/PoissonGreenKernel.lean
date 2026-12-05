module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zewen Shen, Kirill Serkh, "Rapid evaluation
   of Newtonian potentials on planar domains", arXiv:2208.10443,
   https://arxiv.org/abs/2208.10443, DOI: https://doi.org/10.1137/22M1526666. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_10443.ContourMoments
public import Mathlib.Analysis.Convolution

import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Potential

/-!
# Planar Poisson Green's Function and Newtonian Potential Operator

Formalization of the planar Poisson Green's function $G(x, y) = \frac{1}{2\pi}\log\|x - y\|$, its
distributional fundamental-solution identity $\Delta_x G(x, y) = \delta(x - y)$, the planar
Newtonian potential operator $\mathcal{N}_\Omega[f]$, basic linearity and additivity properties,
and the whole-plane convolution Poisson equation (`arXiv:2208.10443v4`,
`test225.tex`, Section 1 `\label{for:intro}` and Section 2.1
`\label{sec:newton}`). All declarations live in
`namespace Papers.arxiv_2208_10443`.

## Main declarations

* **Poisson Green's function**: `planarPoissonGreen`, `planarPoissonGreenC`,
  `planarPoissonGreen_eq_neg_singleLayerKernel`, `planarPoissonGreenC_eq_neg_planarNewtonianKernel`,
  `planarPoissonGreen_eq_planarPoissonGreenC_toComplex`, `planarPoissonGreen_comm`,
  `planarPoissonGreenC_comm`, `planarPoissonGreen_self`, `planarPoissonGreenC_self`,
  `harmonicOnNhd_planarPoissonGreenC`, `laplacian_planarPoissonGreenC`,
  `integral_planarPoissonGreenC_mul_laplacian`, `integral_planarPoissonGreen_mul_laplacian`.
* **Planar Newtonian potential operator and whole-plane Poisson equation**:
  `planarNewtonianPotential`, `planarNewtonianPotentialE`,
  `planarNewtonianPotentialE_eq_planarNewtonianPotential`, `planarNewtonianPotential_zero`,
  `planarNewtonianPotential_smul`, `planarNewtonianPotential_add`, `planarNewtonianPotential_union`,
  `planarNewtonianPotential_eq_neg_integral`, `planarNewtonianPotential_univ_eq_neg_convolution`,
  `contDiff_planarNewtonianPotential_univ`, `laplacian_planarNewtonianPotential_univ`,
  `integrable_uncurry_planarPoissonGreenC_mul_laplacian`.

## Source correspondence

* `test225.tex` (`arXiv:2208.10443v4`):
  - Section 1 (`\label{for:intro}`, lines 244–249) and Section 2.1 (`\label{sec:newton}`,
    Definition 2.1, Definition 2.2, lines 368–394).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_10443

open MeasureTheory Set
open scoped Convolution

/-! ### Section 1: Infinite-Space Poisson Green's Function -/

section PoissonGreen

/-- Infinite-space Green's function for the planar Poisson equation $\Delta u = f$ on
`EuclideanSpace ℝ (Fin 2)`: $G(x, y) = \frac{1}{2\pi}\log\|x - y\|$. On the diagonal $x = y$,
Lean's totalization `Real.log 0 = 0` assigns the value `0`. -/
noncomputable def planarPoissonGreen (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / (2 * Real.pi)) * Real.log ‖x - y‖

/-- Definitional expansion of `planarPoissonGreen`. -/
theorem planarPoissonGreen_def (x y : EuclideanSpace ℝ (Fin 2)) :
    planarPoissonGreen x y = (1 / (2 * Real.pi)) * Real.log ‖x - y‖ := rfl

@[simp, grind =]
theorem planarPoissonGreen_apply (x y : EuclideanSpace ℝ (Fin 2)) :
    planarPoissonGreen x y = (1 / (2 * Real.pi)) * Real.log ‖x - y‖ := rfl

/-- Complex-plane counterpart of the infinite-space Poisson Green's function:
$G(x, y) = \frac{1}{2\pi}\log\|x - y\|$ for $x, y \in \mathbb{C}$. On the diagonal $x = y$,
Lean's totalization `Real.log 0 = 0` assigns the value `0`. -/
noncomputable def planarPoissonGreenC (x y : ℂ) : ℝ :=
  (1 / (2 * Real.pi)) * Real.log ‖x - y‖

/-- Definitional expansion of `planarPoissonGreenC`. -/
theorem planarPoissonGreenC_def (x y : ℂ) :
    planarPoissonGreenC x y = (1 / (2 * Real.pi)) * Real.log ‖x - y‖ := rfl

@[simp, grind =]
theorem planarPoissonGreenC_apply (x y : ℂ) :
    planarPoissonGreenC x y = (1 / (2 * Real.pi)) * Real.log ‖x - y‖ := rfl

/-- Sign-flip bridge relating `planarPoissonGreen` to `BoundaryElement.singleLayerKernel`. -/
theorem planarPoissonGreen_eq_neg_singleLayerKernel (x y : EuclideanSpace ℝ (Fin 2)) :
    planarPoissonGreen x y = -BoundaryElement.singleLayerKernel x y := by
  rw [planarPoissonGreen_def, BoundaryElement.singleLayerKernel_def]; ring

/-- Sign-flip bridge relating `planarPoissonGreenC` to `TauCeti.planarNewtonianKernel`. -/
theorem planarPoissonGreenC_eq_neg_planarNewtonianKernel (x y : ℂ) :
    planarPoissonGreenC x y = -TauCeti.planarNewtonianKernel (x - y) := by
  rw [planarPoissonGreenC_def, TauCeti.planarNewtonianKernel_def, one_div]; ring

/-- Isometric identification of `planarPoissonGreen` with `planarPoissonGreenC` under
`BoundaryElement.toComplex`. -/
theorem planarPoissonGreen_eq_planarPoissonGreenC_toComplex (x y : EuclideanSpace ℝ (Fin 2)) :
    planarPoissonGreen x y =
      planarPoissonGreenC (BoundaryElement.toComplex x) (BoundaryElement.toComplex y) := by
  rw [planarPoissonGreen_def, planarPoissonGreenC_def, BoundaryElement.norm_toComplex_sub]

/-- Symmetry of the Euclidean planar Poisson Green's function: $G(x, y) = G(y, x)$. -/
theorem planarPoissonGreen_comm (x y : EuclideanSpace ℝ (Fin 2)) :
    planarPoissonGreen x y = planarPoissonGreen y x := by
  rw [planarPoissonGreen_def, planarPoissonGreen_def, norm_sub_rev]

/-- Symmetry of the complex planar Poisson Green's function: $G(x, y) = G(y, x)$. -/
theorem planarPoissonGreenC_comm (x y : ℂ) : planarPoissonGreenC x y = planarPoissonGreenC y x := by
  rw [planarPoissonGreenC_def, planarPoissonGreenC_def, norm_sub_rev]

/-- Diagonal evaluation of `planarPoissonGreen` under `Real.log 0 = 0`. -/
theorem planarPoissonGreen_self (x : EuclideanSpace ℝ (Fin 2)) :
    planarPoissonGreen x x = 0 := by simp

/-- Diagonal evaluation of `planarPoissonGreenC` under `Real.log 0 = 0`. -/
theorem planarPoissonGreenC_self (x : ℂ) : planarPoissonGreenC x x = 0 := by simp

/-- Classical harmonicity of $x \mapsto G(x, y)$ away from the pole $x = y$. -/
theorem harmonicOnNhd_planarPoissonGreenC (y : ℂ) :
    InnerProductSpace.HarmonicOnNhd (fun x ↦ planarPoissonGreenC x y) ({y}ᶜ : Set ℂ) := by
  rw [show (fun x ↦ planarPoissonGreenC x y) = fun x ↦ -TauCeti.planarNewtonianKernel (x - y) from
    funext fun x ↦ planarPoissonGreenC_eq_neg_planarNewtonianKernel x y]
  exact fun x hx ↦ (TauCeti.harmonicOnNhd_planarNewtonianKernel_sub y x hx).neg

/-- Pointwise vanishing of the Laplacian $\Delta_x G(x, y) = 0$ for every $x \ne y$. -/
theorem laplacian_planarPoissonGreenC {x y : ℂ} (hxy : x ≠ y) :
    Laplacian.laplacian (fun z ↦ planarPoissonGreenC z y) x = 0 :=
  (harmonicOnNhd_planarPoissonGreenC y x (Set.mem_compl_singleton_iff.mpr hxy)).2.self_of_nhds

/-- **Distributional fundamental-solution identity** $\Delta_x G(x, y) = \delta(x - y)$: for every
$C^2$ test function $\psi : \mathbb{C} \to \mathbb{R}$ with compact support and every
$y \in \mathbb{C}$, $\int_{\mathbb{C}} G(x, y)\,\Delta\psi(x)\,dx = \psi(y)$. -/
theorem integral_planarPoissonGreenC_mul_laplacian {ψ : ℂ → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hsupp : HasCompactSupport ψ) (y : ℂ) :
    ∫ x : ℂ, planarPoissonGreenC x y * Laplacian.laplacian ψ x = ψ y := by
  rw [show (fun x : ℂ ↦ planarPoissonGreenC x y * Laplacian.laplacian ψ x) =
      fun x : ℂ ↦ -(Laplacian.laplacian ψ x * TauCeti.planarNewtonianKernel (x - y)) from
      funext fun x ↦ by rw [planarPoissonGreenC_eq_neg_planarNewtonianKernel]; ring,
    integral_neg, TauCeti.integral_laplacian_mul_planarNewtonianKernel_sub hψ hsupp y, neg_neg]

/-- **Euclidean distributional fundamental-solution identity**
$\Delta_x G(x, y) = \delta(x - y)$ on $\mathbb{R}^2$: for every $C^2$ test function
$\psi : \mathbb{R}^2 \to \mathbb{R}$ with compact support and every $y \in \mathbb{R}^2$,
$\int_{\mathbb{R}^2} G(x, y)\,\Delta\psi(x)\,dx = \psi(y)$. -/
theorem integral_planarPoissonGreen_mul_laplacian
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : ContDiff ℝ 2 ψ) (hsupp : HasCompactSupport ψ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    ∫ x : EuclideanSpace ℝ (Fin 2), planarPoissonGreen x y * Laplacian.laplacian ψ x = ψ y := by
  let e := toComplexLinearIsometryEquiv
  let ψC : ℂ → ℝ := ψ ∘ e.symm
  have hψC : ContDiff ℝ 2 ψC := hψ.comp e.symm.toContinuousLinearEquiv.contDiff
  have hsuppC : HasCompactSupport ψC := hsupp.comp_homeomorph e.symm.toHomeomorph
  have hlap : ∀ x : EuclideanSpace ℝ (Fin 2),
      Laplacian.laplacian ψ x = Laplacian.laplacian ψC (e x) := by
    intro x
    have hcomp : ψC ∘ e = ψ := funext fun z ↦ by simp [ψC]
    rw [← hcomp, TauCeti.laplacian_comp_linearIsometryEquiv_right e ψC, Function.comp_apply]
  have hmp : MeasurePreserving e volume volume := e.measurePreserving
  have hemb : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hint_eq :
      (∫ x : EuclideanSpace ℝ (Fin 2), planarPoissonGreen x y * Laplacian.laplacian ψ x) =
        ∫ z : ℂ, planarPoissonGreenC z (e y) * Laplacian.laplacian ψC z := by
    rw [← hmp.integral_comp hemb (fun z ↦ planarPoissonGreenC z (e y) * Laplacian.laplacian ψC z)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [Function.comp_def]
    rw [planarPoissonGreen_eq_planarPoissonGreenC_toComplex, hlap]
    rfl
  rw [hint_eq, integral_planarPoissonGreenC_mul_laplacian hψC hsuppC (e y)]
  simp [ψC]

end PoissonGreen

/-! ### Section 2: Planar Newtonian Potential Operator and Whole-Plane Poisson Equation -/

section NewtonianPotentialBase

/-- The planar Newtonian potential operator on $\mathbb{C}$ over a region $\Omega \subseteq
\mathbb{C}$ with density $f : \mathbb{C} \to \mathbb{R}$:
$\mathcal{N}_\Omega[f](x) = \int_\Omega G(x, y)\,f(y)\,dA_y$. -/
noncomputable def planarNewtonianPotential (Ω : Set ℂ) (f : ℂ → ℝ) (x : ℂ) : ℝ :=
  ∫ y in Ω, planarPoissonGreenC x y * f y

/-- Definitional expansion of `planarNewtonianPotential`. -/
theorem planarNewtonianPotential_def (Ω : Set ℂ) (f : ℂ → ℝ) (x : ℂ) :
    planarNewtonianPotential Ω f x = ∫ y in Ω, planarPoissonGreenC x y * f y := rfl

@[simp, grind =]
theorem planarNewtonianPotential_apply (Ω : Set ℂ) (f : ℂ → ℝ) (x : ℂ) :
    planarNewtonianPotential Ω f x = ∫ y in Ω, planarPoissonGreenC x y * f y := rfl

/-- The Euclidean-space planar Newtonian potential over $\Omega \subseteq \mathbb{R}^2$ with
density $f : \mathbb{R}^2 \to \mathbb{R}$. -/
noncomputable def planarNewtonianPotentialE
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ y in Ω, planarPoissonGreen x y * f y

/-- Definitional expansion of `planarNewtonianPotentialE`. -/
theorem planarNewtonianPotentialE_def
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarNewtonianPotentialE Ω f x = ∫ y in Ω, planarPoissonGreen x y * f y := rfl

@[simp, grind =]
theorem planarNewtonianPotentialE_apply
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarNewtonianPotentialE Ω f x = ∫ y in Ω, planarPoissonGreen x y * f y := rfl

/-- Exact isometric equivalence between `planarNewtonianPotentialE` on `EuclideanSpace ℝ (Fin 2)`
and `planarNewtonianPotential` on `ℂ` via `toComplexLinearIsometryEquiv`. -/
theorem planarNewtonianPotentialE_eq_planarNewtonianPotential
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarNewtonianPotentialE Ω f x =
      planarNewtonianPotential (toComplexLinearIsometryEquiv '' Ω)
        (f ∘ toComplexLinearIsometryEquiv.symm)
        (BoundaryElement.toComplex x) := by
  let e := toComplexLinearIsometryEquiv
  have hmp : MeasurePreserving e volume volume := e.measurePreserving
  have hemb : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [planarNewtonianPotentialE_def, planarNewtonianPotential_def,
    ← hmp.setIntegral_preimage_emb hemb _ (e '' Ω), Set.preimage_image_eq Ω e.injective]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [Function.comp_apply, e, toComplexLinearIsometryEquiv_apply,
    symm_toComplex_apply, planarPoissonGreen_eq_planarPoissonGreenC_toComplex]

/-- The Newtonian potential of the zero density vanishes identically. -/
theorem planarNewtonianPotential_zero (Ω : Set ℂ) (x : ℂ) :
    planarNewtonianPotential Ω 0 x = 0 := by simp

/-- Homogeneity of the planar Newtonian potential in its density. -/
theorem planarNewtonianPotential_smul (Ω : Set ℂ) (c : ℝ) (f : ℂ → ℝ) (x : ℂ) :
    planarNewtonianPotential Ω (c • f) x = c * planarNewtonianPotential Ω f x := by
  rw [planarNewtonianPotential_def, planarNewtonianPotential_def, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by simp [mul_left_comm])

/-- Additivity of the planar Newtonian potential in its density under integrability. -/
theorem planarNewtonianPotential_add {Ω : Set ℂ} {f g : ℂ → ℝ} {x : ℂ}
    (hf : IntegrableOn (fun y ↦ planarPoissonGreenC x y * f y) Ω)
    (hg : IntegrableOn (fun y ↦ planarPoissonGreenC x y * g y) Ω) :
    planarNewtonianPotential Ω (f + g) x =
      planarNewtonianPotential Ω f x + planarNewtonianPotential Ω g x := by
  rw [planarNewtonianPotential_def, planarNewtonianPotential_def, planarNewtonianPotential_def,
    ← integral_add hf hg]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by simp [mul_add])

/-- Domain additivity of the planar Newtonian potential over disjoint measurable subsets when the
kernel-weighted density is integrable on each piece. -/
theorem planarNewtonianPotential_union {Ω₁ Ω₂ : Set ℂ} {f : ℂ → ℝ} {x : ℂ}
    (hdisj : Disjoint Ω₁ Ω₂) (hΩ₂ : MeasurableSet Ω₂)
    (h₁ : IntegrableOn (fun y ↦ planarPoissonGreenC x y * f y) Ω₁)
    (h₂ : IntegrableOn (fun y ↦ planarPoissonGreenC x y * f y) Ω₂) :
    planarNewtonianPotential (Ω₁ ∪ Ω₂) f x =
      planarNewtonianPotential Ω₁ f x + planarNewtonianPotential Ω₂ f x :=
  setIntegral_union hdisj hΩ₂ h₁ h₂

/-- Negated-kernel integral expression for `planarNewtonianPotential` in terms of
`TauCeti.planarNewtonianKernel`. -/
theorem planarNewtonianPotential_eq_neg_integral (Ω : Set ℂ) (f : ℂ → ℝ) (x : ℂ) :
    planarNewtonianPotential Ω f x = -(∫ y in Ω, TauCeti.planarNewtonianKernel (x - y) * f y) := by
  rw [planarNewtonianPotential_def, ← integral_neg]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
    dsimp only; rw [planarPoissonGreenC_eq_neg_planarNewtonianKernel]; ring)

/-- Identification of the whole-plane Newtonian potential with the negated convolution
`-(TauCeti.planarNewtonianKernel ⋆ f)`. -/
theorem planarNewtonianPotential_univ_eq_neg_convolution (f : ℂ → ℝ) :
    planarNewtonianPotential Set.univ f = -(TauCeti.planarNewtonianKernel ⋆ f) := by
  funext x
  rw [planarNewtonianPotential_eq_neg_integral, Measure.restrict_univ, Pi.neg_apply,
    MeasureTheory.convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  congr 1
  rw [← integral_sub_left_eq_self (fun y ↦ TauCeti.planarNewtonianKernel y * f (x - y)) volume x]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by dsimp only; rw [sub_sub_cancel])

/-- Regularity transfer: the whole-plane Newtonian potential of a $C^k$ compactly supported
density is $C^k$. -/
theorem contDiff_planarNewtonianPotential_univ {k : ℕ∞} {f : ℂ → ℝ}
    (hf : ContDiff ℝ k f) (hsupp : HasCompactSupport f) :
    ContDiff ℝ k (planarNewtonianPotential Set.univ f) := by
  rw [planarNewtonianPotential_univ_eq_neg_convolution]
  exact (TauCeti.contDiff_planarNewtonianKernel_convolution hf hsupp).neg

/-- **Classical Poisson equation** $\Delta \mathcal{N}_{\mathbb{C}}[f] = f$: for every $C^2$
density $f : \mathbb{C} \to \mathbb{R}$ with compact support, the whole-plane Newtonian potential
satisfies $\Delta u = f$ everywhere on $\mathbb{C}$. -/
theorem laplacian_planarNewtonianPotential_univ {f : ℂ → ℝ}
    (hf : ContDiff ℝ 2 f) (hsupp : HasCompactSupport f) :
    Laplacian.laplacian (planarNewtonianPotential Set.univ f) = f := by
  rw [planarNewtonianPotential_univ_eq_neg_convolution, InnerProductSpace.laplacian_neg,
    TauCeti.laplacian_planarNewtonianKernel_convolution hf hsupp, neg_neg]

private lemma integrable_green_mul_laplacian_slice {ψ : ℂ → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hψ_supp : HasCompactSupport ψ) (c : ℝ) (y : ℂ) :
    Integrable (fun x : ℂ ↦ planarPoissonGreenC x y * c * Laplacian.laplacian ψ x) := by
  refine ((TauCeti.integrable_laplacian_mul_planarNewtonianKernel_sub hψ hψ_supp y).neg.const_mul
    c).congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.neg_apply]; rw [planarPoissonGreenC_eq_neg_planarNewtonianKernel]; ring

/-- Joint Fubini integrability of `(x, y) ↦ G(x, y) * f y * Δψ x` on `ℂ × Ω` for bounded
measurable `Ω`, integrable `f`, and compactly supported $C^2$ test function `ψ`. -/
theorem integrable_uncurry_planarPoissonGreenC_mul_laplacian
    {Ω : Set ℂ} {f ψ : ℂ → ℝ}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hf : IntegrableOn f Ω)
    (hψ : ContDiff ℝ 2 ψ) (hψ_supp : HasCompactSupport ψ) :
    Integrable
      (Function.uncurry fun x y : ℂ ↦ planarPoissonGreenC x y * f y * Laplacian.laplacian ψ x)
      (volume.prod (volume.restrict Ω)) := by
  have hmeas_green : Measurable (fun p : ℂ × ℂ ↦ planarPoissonGreenC p.1 p.2) := by
    rw [show (fun p : ℂ × ℂ ↦ planarPoissonGreenC p.1 p.2) =
        fun p : ℂ × ℂ ↦ (1 / (2 * Real.pi)) * Real.log ‖p.1 - p.2‖ from
      funext fun p ↦ planarPoissonGreenC_def p.1 p.2]
    exact measurable_const.mul
      (Real.measurable_log.comp (continuous_fst.sub continuous_snd).norm.measurable)
  have hmeas_prod : AEStronglyMeasurable
      (Function.uncurry fun x y : ℂ ↦ planarPoissonGreenC x y * f y * Laplacian.laplacian ψ x)
      (volume.prod (volume.restrict Ω)) :=
    (hmeas_green.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd).mul
      (hψ.continuous_laplacian.comp continuous_fst).aestronglyMeasurable
  rw [integrable_prod_iff' hmeas_prod]
  obtain ⟨R₁, hR₁⟩ := hΩ_bdd.subset_closedBall 0
  obtain ⟨R₂, hR₂⟩ := hψ_supp.laplacian.isCompact.isBounded.subset_closedBall 0
  obtain ⟨M, hM⟩ := hψ_supp.laplacian.exists_bound_of_continuous hψ.continuous_laplacian
  have hM_nonneg : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let R : ℝ := max R₁ 0 + max R₂ 0
  have hker_int : IntegrableOn (fun z : ℂ ↦ ‖TauCeti.planarNewtonianKernel z‖)
      (Metric.closedBall 0 R) :=
    (TauCeti.locallyIntegrable_planarNewtonianKernel.integrableOn_isCompact
      (isCompact_closedBall 0 R)).norm
  refine ⟨Filter.Eventually.of_forall fun y ↦
    integrable_green_mul_laplacian_slice hψ hψ_supp (f y) y, ?_⟩
  set C : ℝ := M * ∫ z in Metric.closedBall (0 : ℂ) R, ‖TauCeti.planarNewtonianKernel z‖
  refine (hf.norm.const_mul C).mono' hmeas_prod.norm.prod_swap.integral_prod_right' ?_
  filter_upwards [ae_restrict_mem hΩ_meas] with y hy
  have hyR₁ : ‖y‖ ≤ max R₁ 0 := (mem_closedBall_zero_iff.mp (hR₁ hy)).trans (le_max_left _ _)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  have hpt : ∀ x : ℂ, ‖planarPoissonGreenC x y * f y * Laplacian.laplacian ψ x‖ ≤
      (Metric.closedBall (0 : ℂ) (max R₂ 0)).indicator
        (fun x ↦ (M * ‖f y‖) * ‖TauCeti.planarNewtonianKernel (x - y)‖) x := fun x ↦ by
    by_cases hx : x ∈ Metric.closedBall (0 : ℂ) (max R₂ 0)
    · rw [Set.indicator_of_mem hx, norm_mul, norm_mul,
        planarPoissonGreenC_eq_neg_planarNewtonianKernel, norm_neg]
      linarith [mul_le_mul_of_nonneg_left (hM x)
        (mul_nonneg (norm_nonneg (TauCeti.planarNewtonianKernel (x - y))) (norm_nonneg (f y)))]
    · rw [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport fun hs ↦
        hx (mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp (hR₂ hs)).trans
          (le_max_left _ _))), mul_zero, norm_zero]
  have hsub : (fun z : ℂ ↦ z + y) ⁻¹' Metric.closedBall (0 : ℂ) (max R₂ 0) ⊆
      Metric.closedBall (0 : ℂ) R := fun z hz ↦ by
    rw [Set.mem_preimage, mem_closedBall_zero_iff] at hz; rw [mem_closedBall_zero_iff]
    linarith [norm_sub_le (z + y) y, show ‖(z + y) - y‖ = ‖z‖ by rw [add_sub_cancel_right],
      show R = max R₁ 0 + max R₂ 0 from rfl]
  have hmp := measurePreserving_add_right (volume : Measure ℂ) y
  have hhemb := measurableEmbedding_addRight y
  have hker_shift : IntegrableOn (fun x : ℂ ↦ ‖TauCeti.planarNewtonianKernel (x - y)‖)
      (Metric.closedBall (0 : ℂ) (max R₂ 0)) := by
    rw [← hmp.integrableOn_comp_preimage hhemb]
    simpa only [Function.comp_def, add_sub_cancel_right] using hker_int.mono_set hsub
  calc ∫ x : ℂ, ‖planarPoissonGreenC x y * f y * Laplacian.laplacian ψ x‖
      ≤ ∫ x : ℂ, (Metric.closedBall (0 : ℂ) (max R₂ 0)).indicator
          (fun x ↦ (M * ‖f y‖) * ‖TauCeti.planarNewtonianKernel (x - y)‖) x :=
        integral_mono (integrable_green_mul_laplacian_slice hψ hψ_supp _ y).norm
          ((integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
            (hker_shift.const_mul (M * ‖f y‖))) hpt
    _ = (M * ‖f y‖) * ∫ z in (fun z : ℂ ↦ z + y) ⁻¹' Metric.closedBall (0 : ℂ) (max R₂ 0),
          ‖TauCeti.planarNewtonianKernel z‖ := by
        rw [integral_indicator Metric.isClosed_closedBall.measurableSet, integral_const_mul,
          ← hmp.setIntegral_preimage_emb hhemb]
        simp only [add_sub_cancel_right]
    _ ≤ C * ‖f y‖ := by
        have hle := mul_le_mul_of_nonneg_left (setIntegral_mono_set hker_int
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (Filter.Eventually.of_forall hsub))
          (mul_nonneg hM_nonneg (norm_nonneg (f y)))
        dsimp only [C]; linarith

end NewtonianPotentialBase

end Papers.arxiv_2208_10443
