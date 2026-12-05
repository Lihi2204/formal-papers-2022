module

/- Source paper attribution (adapted work):
   Adapted from: Giovanni Domenico Di Salvo (Giovanni D. Di Salvo), "Extended explanation of
   Orevkov's paper on proper holomorphic embeddings of complements of Cantor sets in C^2 and a
   discussion of their measure", arXiv:2211.05046 (v2), https://arxiv.org/abs/2211.05046
   (DOI: 10.48550/arXiv.2211.05046v2). Copyright (c) 2022 Giovanni Domenico Di Salvo, retained
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original author or licensor is implied.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Immersion.Differential

/-!
# Complex 2-Space Coordinates, Embedding Stability, and Proper Holomorphic Embeddings

This module develops the complex-analytic and manifold-theoretic foundations used in the
Orevkov--Di Salvo construction of proper holomorphic embeddings of complements of Cantor sets in
the Riemann sphere `OnePoint ℂ` into complex Euclidean 2-space `EuclideanSpace ℂ (Fin 2)`.

Specifically, we establish:
1. Coordinate, norm, complex-derivative, and `ℂ × ℂ`-model equivalence APIs for
   `EuclideanSpace ℂ (Fin 2)` via the pair constructor `Papers.arxiv_2211_05046.c2`.
2. Cauchy/Weierstrass compact embedding stability
   (`Papers.arxiv_2211_05046.exists_embedding_stability_delta`): if
   `g : ℂ → EuclideanSpace ℂ (Fin 2)` is
   holomorphic on `interior K_curr` and an immersion and injective on a compact subset
   `K_prev ⊆ interior K_curr`, then every sufficiently uniformly close holomorphic map `h` on
   `interior K_curr` has nonvanishing derivative on `K_prev`, is injective on `K_prev`, and
   restricts to a topological embedding on `K_prev`.
3. Lifting holomorphic maps from open affine domains `affineDomain U ⊆ ℂ` to open subsets
   `U : TopologicalSpace.Opens (OnePoint ℂ)` avoiding `∞`, upgrading nonvanishing-derivative
   holomorphic maps to analytic immersions (`Papers.arxiv_2211_05046.isImmersion_liftFromAffine`)
   and proper
   injective lifts to analytic smooth embeddings
   (`Papers.arxiv_2211_05046.isSmoothEmbedding_liftFromAffine_of_isProperMap`).
4. Exhaustion-layer escape along boundary-convergent sequences
   (`Papers.arxiv_2211_05046.tendsto_exhaustionLayer_atTop`), properness from exhaustion-shell
   norm lower
   bounds (`Papers.arxiv_2211_05046.isProperMap_of_exhaustion_shell_lower_bound`), and continuous
   extension
   of proper maps to the one-point compactification
   (`Papers.arxiv_2211_05046.continuous_onePointExtend_of_isProperMap`).

## Main declarations

* `Papers.arxiv_2211_05046.c2`, `Papers.arxiv_2211_05046.norm_c2_sq`,
  `Papers.arxiv_2211_05046.norm_coord_le`,
  `Papers.arxiv_2211_05046.max_norm_coord_le`,
  `Papers.arxiv_2211_05046.norm_le_sqrt_two_mul_max`: canonical pair
  constructor `(x, y) ↦ !₂[x, y]` into `EuclideanSpace ℂ (Fin 2)` and Euclidean/sup-norm bounds.
* `Papers.arxiv_2211_05046.complex2LinearEquivProd`,
  `Papers.arxiv_2211_05046.complex2DiffeomorphProd`: canonical
  `ℂ`-linear equivalence and `C^ω` diffeomorphism `EuclideanSpace ℂ (Fin 2) ≃ ℂ × ℂ`, together with
  transfer equivalences for `IsProperMap`, `MDifferentiable`, and `Manifold.IsSmoothEmbedding`.
* `Papers.arxiv_2211_05046.exists_embedding_stability_delta`: uniform perturbation radius
  preserving
  nonvanishing complex derivative, injectivity, and topological embedding on `K_prev`.
* `Papers.arxiv_2211_05046.affineDomain`, `Papers.arxiv_2211_05046.liftFromAffine`: affine trace
  and lift for open
  subsets of `OnePoint ℂ` avoiding `∞`.
* `Papers.arxiv_2211_05046.mdifferentiable_liftFromAffine`,
  `Papers.arxiv_2211_05046.contMDiff_liftFromAffine`,
  `Papers.arxiv_2211_05046.isImmersion_liftFromAffine`,
  `Papers.arxiv_2211_05046.isSmoothEmbedding_liftFromAffine_of_isProperMap`: manifold regularity,
  immersion,
  and analytic smooth embedding bridges for lifted holomorphic maps.
* `Papers.arxiv_2211_05046.exhaustionLayer`,
  `Papers.arxiv_2211_05046.tendsto_exhaustionLayer_atTop`: first-entry
  compact-exhaustion index and divergence of indices along boundary-convergent sequences.
* `Papers.arxiv_2211_05046.isProperMap_of_exhaustion_shell_lower_bound`: properness criterion from
  lower
  norm bounds on compact exhaustion shells `K n \ K (n - 1)`.
* `Papers.arxiv_2211_05046.onePointExtend`,
  `Papers.arxiv_2211_05046.continuous_onePointExtend_of_isProperMap`,
  `Papers.arxiv_2211_05046.tendsto_norm_atTop_of_isProperMap`: continuous extension of proper maps
  across a
  closed set `C ⊆ OnePoint ℂ` by sending `C` to `∞`, recovering `C` as the preimage of `∞` and
  giving boundary norm blowup.

## Source correspondence

* Section 3.2 (stability constants `\delta_n` on compact pieces `K_{n-1} ⊂ K_n^\circ`) and
  Section 4.2 (local embedding stability of the uniform limit):
  `Papers.arxiv_2211_05046.exists_embedding_stability_delta`.
* Section 4.2, `\label{wlog}` (exhaustion shell localization along boundary-convergent sequences):
  `Papers.arxiv_2211_05046.exhaustionLayer`,
  `Papers.arxiv_2211_05046.mem_exhaustionLayer_sdiff`,
  `Papers.arxiv_2211_05046.tendsto_exhaustionLayer_atTop`.
* Section 4.2, `\label{proper}` (properness from shell norm lower bounds `|\gamma(z)| ≥ R_{n-3}` on
  `K_n \setminus K_{n-1}` and global proper holomorphic embedding):
  `Papers.arxiv_2211_05046.isProperMap_of_exhaustion_shell_lower_bound`,
  `Papers.arxiv_2211_05046.isSmoothEmbedding_liftFromAffine_of_isProperMap`.
* Section 4.4, `\label{orevkovdef}` (continuous extension of `\gamma` to `\infty_2` on `C` and
  characterization `C = \gamma^{-1}(\infty_2)`):
  `Papers.arxiv_2211_05046.onePointExtend`,
  `Papers.arxiv_2211_05046.preimage_infty_onePointExtend`,
  `Papers.arxiv_2211_05046.continuous_onePointExtend_of_isProperMap`,
  `Papers.arxiv_2211_05046.tendsto_norm_atTop_of_isProperMap`.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ContDiff Manifold OnePoint

namespace Papers.arxiv_2211_05046

/-! ### Complex Euclidean 2-space coordinates and `ℂ × ℂ` equivalence -/

/-- Canonical pair constructor `(x, y) ↦ !₂[x, y]` in complex Euclidean 2-space
`EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def c2 (x y : ℂ) : EuclideanSpace ℂ (Fin 2) := !₂[x, y]

/-- Explicit `WithLp` vector representation of `c2`. -/
theorem c2_def (x y : ℂ) : c2 x y = !₂[x, y] := rfl

@[simp, grind =]
theorem c2_zero (x y : ℂ) : c2 x y 0 = x := rfl

@[simp, grind =]
theorem c2_one (x y : ℂ) : c2 x y 1 = y := rfl

@[simp]
theorem c2_eta (v : EuclideanSpace ℂ (Fin 2)) : c2 (v 0) (v 1) = v := by
  ext i
  fin_cases i <;> simp

@[simp]
theorem c2_zero_zero : c2 0 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- Coordinatewise addition identity for `c2`. -/
theorem c2_add (x₁ y₁ x₂ y₂ : ℂ) : c2 (x₁ + x₂) (y₁ + y₂) = c2 x₁ y₁ + c2 x₂ y₂ := by
  ext i
  fin_cases i <;> simp

/-- Coordinatewise negation identity for `c2`. -/
theorem c2_neg (x y : ℂ) : c2 (-x) (-y) = -c2 x y := by
  ext i
  fin_cases i <;> simp

/-- Coordinatewise subtraction identity for `c2`. -/
theorem c2_sub (x₁ y₁ x₂ y₂ : ℂ) : c2 (x₁ - x₂) (y₁ - y₂) = c2 x₁ y₁ - c2 x₂ y₂ := by
  ext i
  fin_cases i <;> simp

/-- Coordinatewise scalar multiplication identity for `c2`. -/
theorem c2_smul {R : Type*} [Semiring R] [DistribMulAction R ℂ] (c : R) (x y : ℂ) :
    c2 (c • x) (c • y) = c • c2 x y := by
  ext i
  fin_cases i <;> simp

/-- Two `c2` pairs are equal if and only if both complex coordinates coincide. -/
@[simp]
theorem c2_inj {x₁ y₁ x₂ y₂ : ℂ} : c2 x₁ y₁ = c2 x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩
  · simpa using congr($h 0)
  · simpa using congr($h 1)

/-- Squared Euclidean norm of `c2 x y` in terms of the squared moduli of its coordinates. -/
theorem norm_c2_sq (x y : ℂ) : ‖c2 x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, c2_zero, c2_one]

/-- Each coordinate of a vector in `EuclideanSpace ℂ (Fin 2)` has modulus at most the Euclidean
norm of the vector. -/
theorem norm_coord_le (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) : ‖v i‖ ≤ ‖v‖ :=
  PiLp.norm_apply_le v i

/-- The maximum coordinate modulus is bounded above by the Euclidean norm on
`EuclideanSpace ℂ (Fin 2)`. -/
theorem max_norm_coord_le (v : EuclideanSpace ℂ (Fin 2)) : max ‖v 0‖ ‖v 1‖ ≤ ‖v‖ :=
  max_le (norm_coord_le v 0) (norm_coord_le v 1)

/-- The Euclidean norm on `EuclideanSpace ℂ (Fin 2)` is at most `√2` times the maximum coordinate
modulus. -/
theorem norm_le_sqrt_two_mul_max (v : EuclideanSpace ℂ (Fin 2)) :
    ‖v‖ ≤ Real.sqrt 2 * max ‖v 0‖ ‖v 1‖ := by
  have hmax_nonneg : 0 ≤ max ‖v 0‖ ‖v 1‖ := le_trans (norm_nonneg _) (le_max_left _ _)
  have hrhs_nonneg : 0 ≤ Real.sqrt 2 * max ‖v 0‖ ‖v 1‖ :=
    mul_nonneg (Real.sqrt_nonneg 2) hmax_nonneg
  rw [← sq_le_sq₀ (norm_nonneg v) hrhs_nonneg, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    mul_pow, Real.sq_sqrt (by norm_num), two_mul]
  exact add_le_add
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2)

/-- Canonical `ℂ`-linear topological equivalence between `EuclideanSpace ℂ (Fin 2)` and `ℂ × ℂ`
reading off the two coordinates `v ↦ (v 0, v 1)` with inverse `p ↦ c2 p.1 p.2`. -/
noncomputable def complex2LinearEquivProd : EuclideanSpace ℂ (Fin 2) ≃L[ℂ] (ℂ × ℂ) where
  toFun v := (v 0, v 1)
  invFun p := c2 p.1 p.2
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  left_inv v := c2_eta v
  right_inv p := by simp
  continuous_toFun := (PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1)
  continuous_invFun := by
    let e := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 ↦ ℂ)).symm
    have hcomp : (fun p : ℂ × ℂ ↦ c2 p.1 p.2) =
        e ∘ fun p : ℂ × ℂ ↦ fun i : Fin 2 ↦ if i = 0 then p.1 else p.2 := by
      ext p i
      fin_cases i <;> rfl
    rw [hcomp]
    refine e.continuous.comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · simpa using continuous_fst
    · simpa using continuous_snd

@[simp, grind =]
theorem complex2LinearEquivProd_apply (v : EuclideanSpace ℂ (Fin 2)) :
    complex2LinearEquivProd v = (v 0, v 1) := rfl

@[simp, grind =]
theorem complex2LinearEquivProd_symm_apply (p : ℂ × ℂ) :
    complex2LinearEquivProd.symm p = c2 p.1 p.2 := rfl

@[simp]
theorem complex2LinearEquivProd_c2 (x y : ℂ) : complex2LinearEquivProd (c2 x y) = (x, y) := rfl

/-- Complex derivative of a pair map `w ↦ c2 (f w) (g w)` from the complex derivatives of its two
coordinate functions. -/
theorem hasDerivAt_c2 {f g : ℂ → ℂ} {f' g' z : ℂ}
    (hf : HasDerivAt f f' z) (hg : HasDerivAt g g' z) :
    HasDerivAt (fun w ↦ c2 (f w) (g w)) (c2 f' g') z :=
  (complex2LinearEquivProd.symm : (ℂ × ℂ) →L[ℂ] EuclideanSpace ℂ (Fin 2)).hasFDerivAt
    |>.comp_hasDerivAt z (hf.prodMk hg)

/-- Complex differentiability at a point of `w ↦ c2 (f w) (g w)` from complex differentiability of
its coordinate functions. -/
theorem differentiableAt_c2 {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z) :
    DifferentiableAt ℂ (fun w ↦ c2 (f w) (g w)) z :=
  (hasDerivAt_c2 hf.hasDerivAt hg.hasDerivAt).differentiableAt

/-- Complex differentiability on a set of `w ↦ c2 (f w) (g w)` from complex differentiability on
the set of its coordinate functions. -/
theorem differentiableOn_c2 {f g : ℂ → ℂ} {s : Set ℂ}
    (hf : DifferentiableOn ℂ f s) (hg : DifferentiableOn ℂ g s) :
    DifferentiableOn ℂ (fun w ↦ c2 (f w) (g w)) s := by
  rw [differentiableOn_piLp]
  intro i
  fin_cases i
  · simpa using hf
  · simpa using hg

/-- Coordinatewise formula for the complex derivative of `w ↦ c2 (f w) (g w)`. -/
theorem deriv_c2 {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z) :
    deriv (fun w ↦ c2 (f w) (g w)) z = c2 (deriv f z) (deriv g z) :=
  (hasDerivAt_c2 hf.hasDerivAt hg.hasDerivAt).deriv

/-- Canonical complex-analytic (`C^ω`) diffeomorphism between `EuclideanSpace ℂ (Fin 2)` and
`ℂ × ℂ` induced by `complex2LinearEquivProd`. -/
noncomputable def complex2DiffeomorphProd :
    Diffeomorph 𝓘(ℂ, EuclideanSpace ℂ (Fin 2)) 𝓘(ℂ, ℂ × ℂ)
      (EuclideanSpace ℂ (Fin 2)) (ℂ × ℂ) ω where
  toEquiv := complex2LinearEquivProd.toLinearEquiv.toEquiv
  contMDiff_toFun := complex2LinearEquivProd.contDiff.contMDiff
  contMDiff_invFun := complex2LinearEquivProd.symm.contDiff.contMDiff

@[simp]
theorem coe_complex2DiffeomorphProd :
    ⇑complex2DiffeomorphProd = complex2LinearEquivProd := rfl

@[simp]
theorem coe_complex2DiffeomorphProd_symm :
    ⇑complex2DiffeomorphProd.symm = complex2LinearEquivProd.symm := rfl

/-- Properness of a map into `EuclideanSpace ℂ (Fin 2)` is invariant under postcomposition with
`complex2LinearEquivProd`. -/
theorem isProperMap_complex2LinearEquivProd_comp_iff
    {M : Type*} [TopologicalSpace M] {γ : M → EuclideanSpace ℂ (Fin 2)} :
    IsProperMap (complex2LinearEquivProd ∘ γ) ↔ IsProperMap γ := by
  refine ⟨fun h ↦ ?_, fun h ↦ complex2LinearEquivProd.toHomeomorph.isProperMap.comp h⟩
  have hcomp : complex2LinearEquivProd.symm.toHomeomorph ∘ (complex2LinearEquivProd ∘ γ) = γ := by
    ext x
    simp
  rw [← hcomp]
  exact complex2LinearEquivProd.symm.toHomeomorph.isProperMap.comp h

/-- Holomorphy (`MDifferentiable 𝓘(ℂ, ℂ) ...`) of a map into `EuclideanSpace ℂ (Fin 2)` is
invariant under postcomposition with `complex2LinearEquivProd`. -/
theorem mdifferentiable_complex2LinearEquivProd_comp_iff
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {γ : M → EuclideanSpace ℂ (Fin 2)} :
    MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) (complex2LinearEquivProd ∘ γ) ↔
      MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, EuclideanSpace ℂ (Fin 2)) γ := by
  refine ⟨fun h ↦ ?_, fun h ↦ (complex2DiffeomorphProd.mdifferentiable (by simp)).comp h⟩
  have hcomp : ⇑complex2DiffeomorphProd.symm ∘ (complex2LinearEquivProd ∘ γ) = γ := by
    ext x
    simp
  rw [← hcomp]
  exact (complex2DiffeomorphProd.symm.mdifferentiable (by simp)).comp h

/-- Being a complex-analytic smooth embedding (`Manifold.IsSmoothEmbedding ... ω`) from a
1-dimensional complex analytic manifold into `EuclideanSpace ℂ (Fin 2)` is invariant under
postcomposition with `complex2LinearEquivProd`. -/
theorem isSmoothEmbedding_complex2LinearEquivProd_comp_iff
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    {γ : M → EuclideanSpace ℂ (Fin 2)} :
    Manifold.IsSmoothEmbedding 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) ω (complex2LinearEquivProd ∘ γ) ↔
      Manifold.IsSmoothEmbedding 𝓘(ℂ, ℂ) 𝓘(ℂ, EuclideanSpace ℂ (Fin 2)) ω γ := by
  have hn : (1 : ℕ∞ω) ≤ ω := by simp
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ ⟨?_, ?_⟩⟩
  · have hcomp : ⇑complex2DiffeomorphProd.symm ∘ (complex2LinearEquivProd ∘ γ) = γ := by
      ext x
      simp
    rw [← hcomp]
    exact complex2DiffeomorphProd.symm.isImmersion_comp hn h.isImmersion
  · exact complex2LinearEquivProd.toHomeomorph.isEmbedding.of_comp_iff.mp h.isEmbedding
  · exact complex2DiffeomorphProd.isImmersion_comp hn h.isImmersion
  · exact complex2LinearEquivProd.toHomeomorph.isEmbedding.of_comp_iff.mpr h.isEmbedding

/-! ### Cauchy/Weierstrass compact holomorphic embedding stability -/

/-- Cauchy derivative bound on a closed disk contained in an open domain. -/
private lemma norm_deriv_sub_le_of_closedBall_subset
    {U : Set ℂ} (hU : IsOpen U) {g h : ℂ → EuclideanSpace ℂ (Fin 2)}
    (hg : DifferentiableOn ℂ g U) (hh : DifferentiableOn ℂ h U)
    {δ r : ℝ} (hr : 0 < r) (hbound : ∀ ζ ∈ U, ‖h ζ - g ζ‖ ≤ δ)
    {w : ℂ} (hball : closedBall w r ⊆ U) :
    ‖deriv h w - deriv g w‖ ≤ δ / r := by
  have hwU : w ∈ U := hball (mem_closedBall_self hr.le)
  have hdiff_sub : DifferentiableOn ℂ (fun ζ ↦ h ζ - g ζ) U := hh.sub hg
  have hcderiv : Complex.cderiv r (fun ζ ↦ h ζ - g ζ) w = deriv (fun ζ ↦ h ζ - g ζ) w :=
    Complex.cderiv_eq_deriv hU hdiff_sub hr hball
  have hderiv_sub : deriv (fun ζ ↦ h ζ - g ζ) w = deriv h w - deriv g w :=
    deriv_sub (hh.differentiableAt (hU.mem_nhds hwU)) (hg.differentiableAt (hU.mem_nhds hwU))
  rw [← hderiv_sub, ← hcderiv]
  exact Complex.norm_cderiv_le hr fun ζ hζ ↦ hbound ζ (hball (sphere_subset_closedBall hζ))

/-- Local injectivity on a small ball where `deriv h` stays close to `deriv g z₁`. -/
private lemma ne_of_mem_ball_of_deriv_close
    {U : Set ℂ} (hU : IsOpen U) {h : ℂ → EuclideanSpace ℂ (Fin 2)} (hh : DifferentiableOn ℂ h U)
    {z₁ z₂ : ℂ} {ρ m : ℝ} (hm_pos : 0 < m) (hball_U : ball z₁ ρ ⊆ U)
    (hz₁_ball : z₁ ∈ ball z₁ ρ) (hz₂_ball : z₂ ∈ ball z₁ ρ) (hne : z₁ ≠ z₂)
    {v₀ : EuclideanSpace ℂ (Fin 2)} (hv₀ : m ≤ ‖v₀‖)
    (hderiv_close : ∀ w ∈ ball z₁ ρ, ‖deriv h w - v₀‖ ≤ m / 2) :
    h z₁ ≠ h z₂ := by
  let φ : ℂ → EuclideanSpace ℂ (Fin 2) := fun ζ ↦ h ζ - (ζ - z₁) • v₀
  have hφ_hasDeriv : ∀ w ∈ ball z₁ ρ, HasDerivAt φ (deriv h w - v₀) w := by
    intro w hw
    have hw_diff : DifferentiableAt ℂ h w := hh.differentiableAt (hU.mem_nhds (hball_U hw))
    have hlin : HasDerivAt (fun ζ : ℂ ↦ (ζ - z₁) • v₀) v₀ w := by
      simpa using ((hasDerivAt_id w).sub_const z₁).smul_const v₀
    exact hw_diff.hasDerivAt.sub hlin
  have hφ_diff : ∀ w ∈ ball z₁ ρ, DifferentiableAt ℂ φ w :=
    fun w hw ↦ (hφ_hasDeriv w hw).differentiableAt
  have hφ_bound : ∀ w ∈ ball z₁ ρ, ‖deriv φ w‖ ≤ m / 2 := by
    intro w hw
    rw [(hφ_hasDeriv w hw).deriv]
    exact hderiv_close w hw
  have hlip : ‖φ z₂ - φ z₁‖ ≤ (m / 2) * ‖z₂ - z₁‖ :=
    (convex_ball z₁ ρ).norm_image_sub_le_of_norm_deriv_le hφ_diff hφ_bound hz₁_ball hz₂_ball
  have hφ_z₁ : φ z₁ = h z₁ := by simp [φ]
  intro heq
  have hφ_diff_eq : φ z₂ - φ z₁ = -((z₂ - z₁) • v₀) := by
    simp [φ, hφ_z₁, heq]
  rw [hφ_diff_eq, norm_neg, norm_smul] at hlip
  have hnorm_pos : 0 < ‖z₂ - z₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hm_le : ‖z₂ - z₁‖ * m ≤ ‖z₂ - z₁‖ * ‖v₀‖ :=
    mul_le_mul_of_nonneg_left hv₀ hnorm_pos.le
  have hpos_prod : 0 < (m / 2) * ‖z₂ - z₁‖ := mul_pos (half_pos hm_pos) hnorm_pos
  have hring : ‖z₂ - z₁‖ * m = 2 * ((m / 2) * ‖z₂ - z₁‖) := by ring
  linarith

private lemma norm_sub_le_of_eq {E : Type*} [SeminormedAddCommGroup E] {g₁ g₂ h₁ h₂ : E}
    (heq : h₁ = h₂) : ‖g₁ - g₂‖ ≤ ‖h₁ - g₁‖ + ‖h₂ - g₂‖ := by
  simpa [dist_eq_norm, heq, norm_sub_rev] using dist_triangle g₁ h₁ g₂

/-- Uniform separation radius ensuring injectivity on pairs in `K` at distance at least `ρ`. -/
private lemma exists_distant_pair_delta
    {E : Type*} [NormedAddCommGroup E]
    {K : Set ℂ} (hK : IsCompact K) {g : ℂ → E}
    (hg_cont : ContinuousOn g K) (hg_inj : Set.InjOn g K) {ρ : ℝ} (hρ_pos : 0 < ρ) :
    ∃ δ_dist : ℝ, 0 < δ_dist ∧
      ∀ {h : ℂ → E}, (∀ z ∈ K, ‖h z - g z‖ ≤ δ_dist) →
        ∀ z₁ ∈ K, ∀ z₂ ∈ K, ρ ≤ dist z₁ z₂ → h z₁ ≠ h z₂ := by
  let D : Set (ℂ × ℂ) := (K ×ˢ K) ∩ {p : ℂ × ℂ | ρ ≤ dist p.1 p.2}
  have hD_compact : IsCompact D :=
    (hK.prod hK).inter_right (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  rcases D.eq_empty_or_nonempty with hD_empty | hD_ne
  · refine ⟨1, zero_lt_one, fun _ z₁ hz₁ z₂ hz₂ hdist _ ↦ ?_⟩
    have hp : (z₁, z₂) ∈ D := ⟨⟨hz₁, hz₂⟩, hdist⟩
    rw [hD_empty] at hp
    exact hp
  · have hdist_g_cont : ContinuousOn (fun p : ℂ × ℂ ↦ ‖g p.1 - g p.2‖) D := by
      have hc1 : ContinuousOn (fun p : ℂ × ℂ ↦ g p.1) D :=
        hg_cont.comp continuousOn_fst fun p hp ↦ hp.1.1
      have hc2 : ContinuousOn (fun p : ℂ × ℂ ↦ g p.2) D :=
        hg_cont.comp continuousOn_snd fun p hp ↦ hp.1.2
      exact continuous_norm.comp_continuousOn (hc1.sub hc2)
    obtain ⟨p₀, hp₀D, hp₀_min⟩ := hD_compact.exists_isMinOn hD_ne hdist_g_cont
    have hp₀_ne : p₀.1 ≠ p₀.2 := by
      intro heq
      have h0 : dist p₀.1 p₀.2 = 0 := by simp [heq]
      have hdist_ge : ρ ≤ dist p₀.1 p₀.2 := hp₀D.2
      linarith
    have hμ_pos : 0 < ‖g p₀.1 - g p₀.2‖ :=
      norm_sub_pos_iff.mpr (fun heq ↦ hp₀_ne (hg_inj hp₀D.1.1 hp₀D.1.2 heq))
    have hp₀_le : ∀ p ∈ D, ‖g p₀.1 - g p₀.2‖ ≤ ‖g p.1 - g p.2‖ := isMinOn_iff.mp hp₀_min
    refine ⟨‖g p₀.1 - g p₀.2‖ / 3, by positivity, fun {h} hbound z₁ hz₁ z₂ hz₂ hdist heq ↦ ?_⟩
    have hpD : (z₁, z₂) ∈ D := ⟨⟨hz₁, hz₂⟩, hdist⟩
    have hμ_le : ‖g p₀.1 - g p₀.2‖ ≤ ‖g z₁ - g z₂‖ := hp₀_le (z₁, z₂) hpD
    have h1 : ‖h z₁ - g z₁‖ ≤ ‖g p₀.1 - g p₀.2‖ / 3 := hbound z₁ hz₁
    have h2 : ‖h z₂ - g z₂‖ ≤ ‖g p₀.1 - g p₀.2‖ / 3 := hbound z₂ hz₂
    have htri : ‖g z₁ - g z₂‖ ≤ ‖h z₁ - g z₁‖ + ‖h z₂ - g z₂‖ := norm_sub_le_of_eq heq
    linarith

/-- Open-neighborhood form of Cauchy/Weierstrass compact embedding stability. -/
private lemma exists_embedding_stability_delta_open
    {K U : Set ℂ} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {g : ℂ → EuclideanSpace ℂ (Fin 2)}
    (hg : DifferentiableOn ℂ g U) (hg_inj : Set.InjOn g K)
    (hg_deriv : ∀ z ∈ K, deriv g z ≠ 0)
    {δ_bound : ℝ} (hδ_bound : 0 < δ_bound) :
    ∃ δ : ℝ, 0 < δ ∧ δ < δ_bound ∧
      ∀ h : ℂ → EuclideanSpace ℂ (Fin 2),
        DifferentiableOn ℂ h U → (∀ z ∈ U, ‖h z - g z‖ ≤ δ) →
          (∀ z ∈ K, deriv h z ≠ 0) ∧ Set.InjOn h K ∧
            Topology.IsEmbedding (K.domRestrict h) := by
  have hemb_of_inj : ∀ h : ℂ → EuclideanSpace ℂ (Fin 2),
      DifferentiableOn ℂ h U → Set.InjOn h K → Topology.IsEmbedding (K.domRestrict h) := by
    intro h hh hinj
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    have hcont : Continuous (K.domRestrict h) :=
      continuousOn_iff_continuous_domRestrict.mp (hh.continuousOn.mono hKU)
    exact (hcont.isClosedEmbedding (Set.injOn_iff_injective.mp hinj)).isEmbedding
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · refine ⟨δ_bound / 2, half_pos hδ_bound, half_lt_self hδ_bound, fun h hh _ ↦ ?_⟩
    exact ⟨by simp, Set.injOn_empty h, hemb_of_inj h hh (Set.injOn_empty h)⟩
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := hK.cthickening.exists_cthickening_subset_open hU hr₁_sub
  have hderiv_g_cont : ContinuousOn (deriv g) U := (hg.deriv hU).continuousOn
  obtain ⟨z_min, hz_min, hmin_raw⟩ :=
    hK.exists_isMinOn hKne (continuous_norm.comp_continuousOn (hderiv_g_cont.mono hKU))
  have hmin : ∀ z ∈ K, ‖deriv g z_min‖ ≤ ‖deriv g z‖ := isMinOn_iff.mp hmin_raw
  have hm_pos : 0 < ‖deriv g z_min‖ := norm_pos_iff.mpr (hg_deriv z_min hz_min)
  have huc : UniformContinuousOn (deriv g) (cthickening r₁ K) :=
    hK.cthickening.uniformContinuousOn_of_continuous (hderiv_g_cont.mono hr₁_sub)
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_uc⟩ :=
    Metric.uniformContinuousOn_iff.mp huc (‖deriv g z_min‖ / 4) (by positivity)
  have hρ_pos : 0 < min r₁ ρ₀ := lt_min hr₁_pos hρ₀_pos
  obtain ⟨δ_dist, hδ_dist_pos, hδ_dist⟩ :=
    exists_distant_pair_delta hK (hg.continuousOn.mono hKU) hg_inj hρ_pos
  let δ : ℝ := min (min (δ_bound / 2) (‖deriv g z_min‖ * r₂ / 4)) δ_dist
  have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hδ_bound) (by positivity)) hδ_dist_pos
  have hδ_lt : δ < δ_bound :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ_bound)
  refine ⟨δ, hδ_pos, hδ_lt, fun h hh hbound ↦ ?_⟩
  have hδ_le_mr : δ ≤ ‖deriv g z_min‖ * r₂ / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_div : δ / r₂ ≤ ‖deriv g z_min‖ / 4 := (div_le_iff₀ hr₂_pos).mpr (by linarith)
  have hL_deriv : ∀ w ∈ cthickening r₁ K, ‖deriv h w - deriv g w‖ ≤ ‖deriv g z_min‖ / 4 := by
    intro w hw
    have hball : closedBall w r₂ ⊆ U := (closedBall_subset_cthickening hw r₂).trans hr₂_sub
    exact (norm_deriv_sub_le_of_closedBall_subset hU hg hh hr₂_pos hbound hball).trans hδ_div
  have hderiv_ne : ∀ z ∈ K, deriv h z ≠ 0 := by
    intro z hz hzero
    have hclose := hL_deriv z (self_subset_cthickening _ hz)
    rw [hzero, zero_sub, norm_neg] at hclose
    have hm_le : ‖deriv g z_min‖ ≤ ‖deriv g z‖ := hmin z hz
    linarith
  have hinj : Set.InjOn h K := by
    intro z₁ hz₁ z₂ hz₂ heq
    rcases lt_or_ge (dist z₁ z₂) (min r₁ ρ₀) with hdist | hdist
    · by_contra hne
      have hball_L : ball z₁ (min r₁ ρ₀) ⊆ cthickening r₁ K :=
        ball_subset_closedBall.trans ((closedBall_subset_closedBall (min_le_left _ _)).trans
          (closedBall_subset_cthickening hz₁ r₁))
      have hz₁L : z₁ ∈ cthickening r₁ K := self_subset_cthickening _ hz₁
      have hclose_ball :
          ∀ w ∈ ball z₁ (min r₁ ρ₀), ‖deriv h w - deriv g z₁‖ ≤ ‖deriv g z_min‖ / 2 := by
        intro w hw
        have hwL : w ∈ cthickening r₁ K := hball_L hw
        have hgw : ‖deriv g w - deriv g z₁‖ < ‖deriv g z_min‖ / 4 := by
          simpa [dist_eq_norm] using hρ₀_uc w hwL z₁ hz₁L
            (lt_of_lt_of_le (mem_ball.mp hw) (min_le_right _ _))
        have htri : ‖deriv h w - deriv g z₁‖ ≤
            ‖deriv h w - deriv g w‖ + ‖deriv g w - deriv g z₁‖ := by
          simpa [dist_eq_norm] using dist_triangle (deriv h w) (deriv g w) (deriv g z₁)
        have hsum : ‖deriv h w - deriv g w‖ + ‖deriv g w - deriv g z₁‖ ≤ ‖deriv g z_min‖ / 2 := by
          linarith [hL_deriv w hwL]
        exact htri.trans hsum
      exact ne_of_mem_ball_of_deriv_close hU hh hm_pos (hball_L.trans hr₁_sub)
        (mem_ball_self hρ_pos) (by simpa [mem_ball, dist_comm] using hdist) hne
        (hmin z₁ hz₁) hclose_ball heq
    · exfalso
      have hbound_K : ∀ z ∈ K, ‖h z - g z‖ ≤ δ_dist :=
        fun z hz ↦ (hbound z (hKU hz)).trans (min_le_right _ _)
      exact hδ_dist hbound_K z₁ hz₁ z₂ hz₂ hdist heq
  exact ⟨hderiv_ne, hinj, hemb_of_inj h hh hinj⟩

/-- **Cauchy/Weierstrass compact holomorphic embedding stability.**
Given a compact set `K_prev : Set ℂ` and `K_curr : Set ℂ` with `K_prev ⊆ interior K_curr`, a map
`g : ℂ → EuclideanSpace ℂ (Fin 2)` holomorphic on `interior K_curr` that is injective with
everywhere nonvanishing complex derivative on `K_prev`, and `δ_bound > 0`, there exists
`0 < δ < δ_bound` such that every map `h : ℂ → EuclideanSpace ℂ (Fin 2)` holomorphic on
`interior K_curr` with `‖h z - g z‖ ≤ δ` on `interior K_curr` has nonvanishing derivative on
`K_prev`, is injective on `K_prev`, and restricts to a topological embedding on `K_prev`. -/
theorem exists_embedding_stability_delta
    {K_prev K_curr : Set ℂ} (hK_prev : IsCompact K_prev)
    (hsub : K_prev ⊆ interior K_curr)
    {g : ℂ → EuclideanSpace ℂ (Fin 2)}
    (hg_diff : DifferentiableOn ℂ g (interior K_curr))
    (hg_inj : Set.InjOn g K_prev)
    (hg_deriv : ∀ z ∈ K_prev, deriv g z ≠ 0)
    {δ_bound : ℝ} (hδ_bound : 0 < δ_bound) :
    ∃ δ : ℝ, 0 < δ ∧ δ < δ_bound ∧
      ∀ h : ℂ → EuclideanSpace ℂ (Fin 2),
        DifferentiableOn ℂ h (interior K_curr) →
        (∀ z ∈ interior K_curr, ‖h z - g z‖ ≤ δ) →
          (∀ z ∈ K_prev, deriv h z ≠ 0) ∧
          Set.InjOn h K_prev ∧
          Topology.IsEmbedding (K_prev.domRestrict h) :=
  exists_embedding_stability_delta_open hK_prev isOpen_interior hsub hg_diff hg_inj hg_deriv
    hδ_bound

/-! ### Open Riemann-sphere domains avoiding `∞` and holomorphic immersion/embedding lifts -/

/-- The affine complex trace `{z : ℂ | (z : OnePoint ℂ) ∈ U}` of an open subset `U` of the Riemann
sphere `OnePoint ℂ`. -/
noncomputable def affineDomain (U : TopologicalSpace.Opens (OnePoint ℂ)) : Set ℂ :=
  OnePoint.some ⁻¹' (U : Set (OnePoint ℂ))

/-- Explicit preimage definition of `affineDomain`. -/
theorem affineDomain_def (U : TopologicalSpace.Opens (OnePoint ℂ)) :
    affineDomain U = OnePoint.some ⁻¹' (U : Set (OnePoint ℂ)) := rfl

@[simp, grind =]
theorem mem_affineDomain {U : TopologicalSpace.Opens (OnePoint ℂ)} {z : ℂ} :
    z ∈ affineDomain U ↔ (z : OnePoint ℂ) ∈ U := Iff.rfl

/-- The affine complex trace `affineDomain U` is an open subset of `ℂ`. -/
theorem isOpen_affineDomain (U : TopologicalSpace.Opens (OnePoint ℂ)) :
    IsOpen (affineDomain U) :=
  U.isOpen.preimage OnePoint.continuous_coe

/-- Lift a map `F : ℂ → EuclideanSpace ℂ (Fin 2)` to an open subset `U` of `OnePoint ℂ` via the
affine chart `OnePoint.affineChart`. -/
noncomputable def liftFromAffine (U : TopologicalSpace.Opens (OnePoint ℂ))
    (F : ℂ → EuclideanSpace ℂ (Fin 2)) (x : U) : EuclideanSpace ℂ (Fin 2) :=
  F (OnePoint.affineChart (x : OnePoint ℂ))

/-- Explicit chart definition of `liftFromAffine`. -/
theorem liftFromAffine_def (U : TopologicalSpace.Opens (OnePoint ℂ))
    (F : ℂ → EuclideanSpace ℂ (Fin 2)) (x : U) :
    liftFromAffine U F x = F (OnePoint.affineChart (x : OnePoint ℂ)) := rfl

@[simp, grind =]
theorem liftFromAffine_coe (U : TopologicalSpace.Opens (OnePoint ℂ))
    (F : ℂ → EuclideanSpace ℂ (Fin 2)) {z : ℂ} (hz : (z : OnePoint ℂ) ∈ U) :
    liftFromAffine U F ⟨(z : OnePoint ℂ), hz⟩ = F z := by
  rw [liftFromAffine_def, OnePoint.affineChart_coe]

/-- Bundled open subset of `ℂ` corresponding to `affineDomain U`. -/
private noncomputable def affineOpens (U : TopologicalSpace.Opens (OnePoint ℂ)) :
    TopologicalSpace.Opens ℂ :=
  ⟨affineDomain U, isOpen_affineDomain U⟩

private lemma coe_ne_infty_of_notMem (U : TopologicalSpace.Opens (OnePoint ℂ))
    (hU_inf : (OnePoint.infty : OnePoint ℂ) ∉ (U : Set (OnePoint ℂ))) (x : U) :
    (x : OnePoint ℂ) ≠ (OnePoint.infty : OnePoint ℂ) :=
  fun hx ↦ hU_inf (hx ▸ x.property)

private lemma coe_affineChart_of_notMem (U : TopologicalSpace.Opens (OnePoint ℂ))
    (hU_inf : (OnePoint.infty : OnePoint ℂ) ∉ (U : Set (OnePoint ℂ))) (x : U) :
    ((OnePoint.affineChart (x : OnePoint ℂ) : ℂ) : OnePoint ℂ) = (x : OnePoint ℂ) := by
  have hmem : (x : OnePoint ℂ) ∈ OnePoint.affineChart.source := by
    rw [OnePoint.affineChart_source]
    exact coe_ne_infty_of_notMem U hU_inf x
  simpa [OnePoint.affineChart_symm_apply] using OnePoint.affineChart.left_inv hmem

private lemma affineChart_mem_affineDomain (U : TopologicalSpace.Opens (OnePoint ℂ))
    (hU_inf : (OnePoint.infty : OnePoint ℂ) ∉ (U : Set (OnePoint ℂ))) (x : U) :
    OnePoint.affineChart (x : OnePoint ℂ) ∈ affineDomain U := by
  rw [mem_affineDomain, coe_affineChart_of_notMem U hU_inf x]
  exact x.property

/-- Analytic (`C^ω`) diffeomorphism between an open subset `U` of `OnePoint ℂ` avoiding `∞` and its
affine trace `affineOpens U`. -/
private noncomputable def affineDiffeomorph (U : TopologicalSpace.Opens (OnePoint ℂ))
    (hU_inf : (OnePoint.infty : OnePoint ℂ) ∉ (U : Set (OnePoint ℂ))) :
    U ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ affineOpens U where
  toFun x := ⟨OnePoint.affineChart (x : OnePoint ℂ),
    show OnePoint.affineChart (x : OnePoint ℂ) ∈ affineOpens U from
      affineChart_mem_affineDomain U hU_inf x⟩
  invFun z := ⟨(z.val : OnePoint ℂ),
    show (z.val : OnePoint ℂ) ∈ U from mem_affineDomain.mp z.property⟩
  left_inv x := Subtype.ext (coe_affineChart_of_notMem U hU_inf x)
  right_inv z := Subtype.ext (OnePoint.affineChart_coe z.val)
  contMDiff_toFun := by
    apply (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).1
    intro x
    have hmem : (x : OnePoint ℂ) ∈ OnePoint.affineChart.source := by
      rw [OnePoint.affineChart_source]
      exact coe_ne_infty_of_notMem U hU_inf x
    have hchart : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω OnePoint.affineChart (x : OnePoint ℂ) :=
      contMDiffAt_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas (OnePoint.mem_atlas_iff.mpr (Or.inl rfl))) hmem
    exact hchart.comp x (contMDiff_subtype_val x)
  contMDiff_invFun := by
    apply (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).1
    exact OnePoint.contMDiff_coe.comp contMDiff_subtype_val

/-- If `U` is an open subset of `OnePoint ℂ` avoiding `∞` and `F` is complex differentiable on
`affineDomain U`, then `liftFromAffine U F` is complex-analytic (`C^ω`) on `U`. -/
theorem contMDiff_liftFromAffine (U : TopologicalSpace.Opens (OnePoint ℂ))
    (hU_inf : (OnePoint.infty : OnePoint ℂ) ∉ (U : Set (OnePoint ℂ)))
    {F : ℂ → EuclideanSpace ℂ (Fin 2)} (hF : DifferentiableOn ℂ F (affineDomain U)) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, EuclideanSpace ℂ (Fin 2)) ω (liftFromAffine U F) := by
  have hF_smooth : ContDiffOn ℂ ω F (affineDomain U) :=
    hF.contDiffOn (isOpen_affineDomain U)
  have hF_sub : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, EuclideanSpace ℂ (Fin 2)) ω
      (fun z : affineOpens U ↦ F z.val) := by
    intro z
    have hFz : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, EuclideanSpace ℂ (Fin 2)) ω F z.val :=
      contMDiffAt_iff_contDiffAt.mpr
        (hF_smooth.contDiffAt ((isOpen_affineDomain U).mem_nhds z.property))
    exact hFz.comp z (contMDiff_subtype_val z)
  have hcomp : liftFromAffine U F =
      (fun z : affineOpens U ↦ F z.val) ∘ affineDiffeomorph U hU_inf := rfl
  rw [hcomp]
  exact hF_sub.comp (affineDiffeomorph U hU_inf).contMDiff

/-- If `U` is an open subset of `OnePoint ℂ` avoiding `∞` and `F` is complex differentiable on
`affineDomain U`, then `liftFromAffine U F` is holomorphic (`MDifferentiable`) on `U`. -/
theorem mdifferentiable_liftFromAffine (U : TopologicalSpace.Opens (OnePoint ℂ))
    (hU_inf : (OnePoint.infty : OnePoint ℂ) ∉ (U : Set (OnePoint ℂ)))
    {F : ℂ → EuclideanSpace ℂ (Fin 2)} (hF : DifferentiableOn ℂ F (affineDomain U)) :
    MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, EuclideanSpace ℂ (Fin 2)) (liftFromAffine U F) :=
  (contMDiff_liftFromAffine U hU_inf hF).mdifferentiable (by simp)

/-- If `U` is an open subset of `OnePoint ℂ` avoiding `∞` and `F` is complex differentiable on
`affineDomain U` with nonvanishing derivative everywhere on `affineDomain U`, then
`liftFromAffine U F` is a complex-analytic immersion (`Manifold.IsImmersion ... ω`). -/
theorem isImmersion_liftFromAffine (U : TopologicalSpace.Opens (OnePoint ℂ))
    (hU_inf : (OnePoint.infty : OnePoint ℂ) ∉ (U : Set (OnePoint ℂ)))
    {F : ℂ → EuclideanSpace ℂ (Fin 2)} (hF : DifferentiableOn ℂ F (affineDomain U))
    (hF_deriv : ∀ z ∈ affineDomain U, deriv F z ≠ 0) :
    Manifold.IsImmersion 𝓘(ℂ, ℂ) 𝓘(ℂ, EuclideanSpace ℂ (Fin 2)) ω (liftFromAffine U F) := by
  have hF_smooth : ContDiffOn ℂ ω F (affineDomain U) :=
    hF.contDiffOn (isOpen_affineDomain U)
  have hF_sub_smooth : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, EuclideanSpace ℂ (Fin 2)) ω
      (F ∘ (Subtype.val : affineOpens U → ℂ)) := by
    intro z
    have hFz : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, EuclideanSpace ℂ (Fin 2)) ω F z.val :=
      contMDiffAt_iff_contDiffAt.mpr
        (hF_smooth.contDiffAt ((isOpen_affineDomain U).mem_nhds z.property))
    exact hFz.comp z (contMDiff_subtype_val z)
  have hF_sub_imm : Manifold.IsImmersion 𝓘(ℂ, ℂ) 𝓘(ℂ, EuclideanSpace ℂ (Fin 2)) ω
      (F ∘ (Subtype.val : affineOpens U → ℂ)) := by
    refine hF_sub_smooth.isImmersion_of_injective_mfderiv (by simp) fun z ↦ ?_
    have hz_open : affineDomain U ∈ 𝓝 z.val := (isOpen_affineDomain U).mem_nhds z.property
    have hFz_diff : DifferentiableAt ℂ F z.val := hF.differentiableAt hz_open
    have hfderiv_inj : Function.Injective (fderiv ℂ F z.val) := by
      have himm_z : Manifold.IsImmersionAt 𝓘(ℂ, ℂ) 𝓘(ℂ, EuclideanSpace ℂ (Fin 2)) ω F z.val := by
        refine (hF_smooth.isImmersionAt_iff_injective_fderiv
          (isOpen_affineDomain U) z.property (by simp)).mpr ?_
        intro u v huv
        have hfderiv_eq : fderiv ℂ F z.val =
            ContinuousLinearMap.toSpanSingleton ℂ (deriv F z.val) :=
          hFz_diff.hasDerivAt.hasFDerivAt.fderiv
        rw [hfderiv_eq, ContinuousLinearMap.toSpanSingleton_apply,
          ContinuousLinearMap.toSpanSingleton_apply] at huv
        have hsub_eq : (u - v) • deriv F z.val = 0 := by rw [sub_smul, huv, sub_self]
        rcases smul_eq_zero.mp hsub_eq with h0 | h0
        · exact sub_eq_zero.mp h0
        · exact absurd h0 (hF_deriv z.val z.property)
      exact (hF_smooth.isImmersionAt_iff_injective_fderiv
        (isOpen_affineDomain U) z.property (by simp)).mp himm_z
    have hmf_F : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, EuclideanSpace ℂ (Fin 2)) F z.val :=
      mdifferentiableAt_iff_differentiableAt.mpr hFz_diff
    have hmf_val : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (Subtype.val : affineOpens U → ℂ) z :=
      (contMDiff_subtype_val (n := ω) z).mdifferentiableAt (by simp)
    rw [mfderiv_comp z hmf_F hmf_val, ContinuousLinearMap.coe_comp, mfderiv_eq_fderiv]
    have hval_inj : Function.Injective
        (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (Subtype.val : affineOpens U → ℂ) z) :=
      (Manifold.IsImmersion.of_opens (I := 𝓘(ℂ, ℂ)) (n := ω) (affineOpens U)).mfderiv_injective
        (by simp) z
    exact hfderiv_inj.comp hval_inj
  have hcomp : liftFromAffine U F =
      (F ∘ (Subtype.val : affineOpens U → ℂ)) ∘ affineDiffeomorph U hU_inf := rfl
  rw [hcomp]
  exact TauCeti.isImmersion_comp_diffeomorph (affineDiffeomorph U hU_inf) hF_sub_imm

/-- If `U` is an open subset of `OnePoint ℂ` avoiding `∞` and `F` is holomorphic, injective, and
has nonvanishing complex derivative on `affineDomain U`, and `liftFromAffine U F` is proper, then
`liftFromAffine U F` is a complex-analytic smooth embedding. -/
theorem isSmoothEmbedding_liftFromAffine_of_isProperMap
    (U : TopologicalSpace.Opens (OnePoint ℂ))
    (hU_inf : (OnePoint.infty : OnePoint ℂ) ∉ (U : Set (OnePoint ℂ)))
    {F : ℂ → EuclideanSpace ℂ (Fin 2)}
    (hF_diff : DifferentiableOn ℂ F (affineDomain U))
    (hF_deriv : ∀ z ∈ affineDomain U, deriv F z ≠ 0)
    (hF_inj : Set.InjOn F (affineDomain U))
    (hF_proper : IsProperMap (liftFromAffine U F)) :
    Manifold.IsSmoothEmbedding 𝓘(ℂ, ℂ) 𝓘(ℂ, EuclideanSpace ℂ (Fin 2)) ω (liftFromAffine U F) := by
  refine (isImmersion_liftFromAffine U hU_inf hF_diff hF_deriv).isSmoothEmbedding_of_isProperMap
    ?_ hF_proper
  intro x y hxy
  have hx_mem : OnePoint.affineChart (x : OnePoint ℂ) ∈ affineDomain U :=
    affineChart_mem_affineDomain U hU_inf x
  have hy_mem : OnePoint.affineChart (y : OnePoint ℂ) ∈ affineDomain U :=
    affineChart_mem_affineDomain U hU_inf y
  have hchart_eq : OnePoint.affineChart (x : OnePoint ℂ) =
      OnePoint.affineChart (y : OnePoint ℂ) :=
    hF_inj hx_mem hy_mem hxy
  apply Subtype.ext
  rw [← coe_affineChart_of_notMem U hU_inf x, ← coe_affineChart_of_notMem U hU_inf y, hchart_eq]

/-! ### Exhaustion shells, boundary escape, properness, and continuous `OnePoint` extension -/

/-- For a countable family of sets `K : ℕ → Set α` and a point `z : α`, the least index `n` with
`z ∈ K n`, or `0` if `z ∉ ⋃ n, K n`. -/
noncomputable def exhaustionLayer {α : Type*} (K : ℕ → Set α) (z : α) : ℕ := by
  classical
  exact if h : ∃ n, z ∈ K n then Nat.find h else 0

/-- Explicit `Nat.find` definition of `exhaustionLayer`. -/
theorem exhaustionLayer_def {α : Type*} (K : ℕ → Set α) (z : α) :
    exhaustionLayer K z =
      @dite _ (∃ n, z ∈ K n) (Classical.propDecidable _)
        (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0) := by
  unfold exhaustionLayer
  congr!

/-- Every point `z ∈ ⋃ n, K n` belongs to `K (exhaustionLayer K z)`. -/
theorem mem_exhaustionLayer {α : Type*} {K : ℕ → Set α} {z : α} (hz : z ∈ ⋃ n, K n) :
    z ∈ K (exhaustionLayer K z) := by
  classical
  obtain ⟨n, hn⟩ := mem_iUnion.mp hz
  have hex : ∃ m, z ∈ K m := ⟨n, hn⟩
  have heq : exhaustionLayer K z = Nat.find hex := by
    unfold exhaustionLayer
    simp [hex]
  rw [heq]
  exact Nat.find_spec hex

/-- Minimality of `exhaustionLayer`: no index strictly smaller than `exhaustionLayer K z` contains
`z`. -/
theorem notMem_of_lt_exhaustionLayer {α : Type*} {K : ℕ → Set α} {z : α} {m : ℕ}
    (hz : z ∈ ⋃ n, K n) (hm : m < exhaustionLayer K z) :
    z ∉ K m := by
  classical
  obtain ⟨n, hn⟩ := mem_iUnion.mp hz
  have hex : ∃ k, z ∈ K k := ⟨n, hn⟩
  have heq : exhaustionLayer K z = Nat.find hex := by
    unfold exhaustionLayer
    simp [hex]
  rw [heq] at hm
  exact Nat.find_min hex hm

/-- Upper bound on `exhaustionLayer`: if `z ∈ K n`, then `exhaustionLayer K z ≤ n`. -/
theorem exhaustionLayer_le_of_mem {α : Type*} {K : ℕ → Set α} {z : α} {n : ℕ} (hzn : z ∈ K n) :
    exhaustionLayer K z ≤ n := by
  classical
  have hex : ∃ k, z ∈ K k := ⟨n, hzn⟩
  have heq : exhaustionLayer K z = Nat.find hex := by
    unfold exhaustionLayer
    simp [hex]
  rw [heq]
  exact Nat.find_min' hex hzn

/-- When `K 0 = ∅`, every point `z ∈ ⋃ n, K n` has `1 ≤ exhaustionLayer K z`. -/
theorem one_le_exhaustionLayer {α : Type*} {K : ℕ → Set α} (hK0 : K 0 = ∅)
    {z : α} (hz : z ∈ ⋃ n, K n) :
    1 ≤ exhaustionLayer K z := by
  have hmem := mem_exhaustionLayer hz
  rcases Nat.eq_zero_or_pos (exhaustionLayer K z) with h0 | hpos
  · rw [h0, hK0] at hmem
    exact False.elim hmem
  · exact hpos

/-- Shell membership: when `K 0 = ∅`, every `z ∈ ⋃ n, K n` lies in the first-entry shell
`K (exhaustionLayer K z) \ K (exhaustionLayer K z - 1)`. -/
theorem mem_exhaustionLayer_sdiff {α : Type*} {K : ℕ → Set α} (hK0 : K 0 = ∅)
    {z : α} (hz : z ∈ ⋃ n, K n) :
    z ∈ K (exhaustionLayer K z) \ K (exhaustionLayer K z - 1) := by
  have h1 : 1 ≤ exhaustionLayer K z := one_le_exhaustionLayer hK0 hz
  exact ⟨mem_exhaustionLayer hz, notMem_of_lt_exhaustionLayer hz (by omega)⟩

/-- **Exhaustion-layer divergence along boundary-convergent sequences.**
If `K` is an increasing compact exhaustion of an open domain `Ω ⊆ OnePoint ℂ` and `z_m ∈ Ω`
converges to a boundary point `z₀ ∈ frontier Ω`, then `exhaustionLayer K (z_m m) → ∞` as
`m → ∞`. -/
theorem tendsto_exhaustionLayer_atTop
    {Ω : Set (OnePoint ℂ)} (hΩ : IsOpen Ω)
    {K : ℕ → Set (OnePoint ℂ)} (hK_compact : ∀ n, IsCompact (K n))
    (hK_mono : ∀ n, K n ⊆ K (n + 1)) (hK_union : (⋃ n, K n) = Ω)
    {z_m : ℕ → OnePoint ℂ} (hz_mem : ∀ m, z_m m ∈ Ω)
    {z₀ : OnePoint ℂ} (hz₀ : z₀ ∈ frontier Ω) (hz_lim : Tendsto z_m atTop (𝓝 z₀)) :
    Tendsto (fun m ↦ exhaustionLayer K (z_m m)) atTop atTop := by
  have hmono : Monotone K := monotone_nat_of_le_succ hK_mono
  have hz₀_notMem : z₀ ∉ Ω := by
    have hfr : frontier Ω = closure Ω \ Ω := by rw [frontier, hΩ.interior_eq]
    rw [hfr] at hz₀
    exact hz₀.2
  rw [tendsto_atTop_atTop]
  intro N
  have hKN_sub : K N ⊆ Ω := hK_union ▸ subset_iUnion K N
  have hz₀_compl : z₀ ∈ (K N)ᶜ := fun h ↦ hz₀_notMem (hKN_sub h)
  have hnhds : (K N)ᶜ ∈ 𝓝 z₀ := (hK_compact N).isClosed.isOpen_compl.mem_nhds hz₀_compl
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hz_lim.eventually hnhds)
  refine ⟨M, fun m hm ↦ ?_⟩
  have hmem_union : z_m m ∈ ⋃ n, K n := hK_union.symm ▸ hz_mem m
  have hmem_layer : z_m m ∈ K (exhaustionLayer K (z_m m)) := mem_exhaustionLayer hmem_union
  have hnotMem_KN : z_m m ∉ K N := hM m hm
  by_contra hlt
  exact hnotMem_KN (hmono (Nat.le_of_lt_succ (not_le.mp hlt |> Nat.lt_succ_of_lt)) hmem_layer)

/-- **Properness from exhaustion-shell norm lower bounds.**
If `K` is an increasing compact exhaustion of an open set `U : Opens (OnePoint ℂ)` with `K 0 = ∅`,
`R : ℕ → ℝ` diverges to `+∞`, `γ : U → EuclideanSpace ℂ (Fin 2)` is continuous, and for all
`n ≥ 3` every `z ∈ U` in the shell `K n \ K (n - 1)` satisfies `R (n - 3) ≤ ‖γ ⟨z, hz⟩‖`, then `γ`
is a proper map. -/
theorem isProperMap_of_exhaustion_shell_lower_bound
    {U : TopologicalSpace.Opens (OnePoint ℂ)}
    {K : ℕ → Set (OnePoint ℂ)} (hK0 : K 0 = ∅)
    (hK_compact : ∀ n, IsCompact (K n)) (hK_mono : ∀ n, K n ⊆ K (n + 1))
    (hK_union : (⋃ n, K n) = (U : Set (OnePoint ℂ)))
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    {γ : U → EuclideanSpace ℂ (Fin 2)} (hγ_cont : Continuous γ)
    (hshell : ∀ n ≥ 3, ∀ (z : OnePoint ℂ) (hz : z ∈ (U : Set (OnePoint ℂ))),
      z ∈ K n \ K (n - 1) → R (n - 3) ≤ ‖γ ⟨z, hz⟩‖) :
    IsProperMap γ := by
  have hmono : Monotone K := monotone_nat_of_le_succ hK_mono
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨hγ_cont, fun C hC ↦ ?_⟩
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · simp
  obtain ⟨y₀, _, hy₀⟩ := hC.exists_isMaxOn hCne continuous_norm.continuousOn
  let B : ℝ := ‖y₀‖
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_atTop.mp hR) (B + 1))
  let L_U : Set U := (Subtype.val : U → OnePoint ℂ) ⁻¹' K (N₀ + 2)
  have hK_sub_U : K (N₀ + 2) ⊆ (U : Set (OnePoint ℂ)) :=
    hK_union ▸ subset_iUnion K (N₀ + 2)
  have hLU_compact : IsCompact L_U := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    have himg : (Subtype.val : U → OnePoint ℂ) '' L_U = K (N₀ + 2) := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hz
        exact ⟨⟨z, hK_sub_U hz⟩, hz, rfl⟩
    rw [himg]
    exact hK_compact (N₀ + 2)
  have hpre_sub : γ ⁻¹' C ⊆ L_U := by
    intro x hx
    have hx_norm : ‖γ x‖ ≤ B := hy₀ hx
    have hz_union : (x : OnePoint ℂ) ∈ ⋃ n, K n := hK_union.symm ▸ x.property
    let n := exhaustionLayer K (x : OnePoint ℂ)
    have hshell_x : (x : OnePoint ℂ) ∈ K n \ K (n - 1) := mem_exhaustionLayer_sdiff hK0 hz_union
    have hn_le : n ≤ N₀ + 2 := by
      by_contra hn_gt
      have hn3 : 3 ≤ n := by omega
      have hN₀_le : N₀ ≤ n - 3 := by omega
      have hR_le : R (n - 3) ≤ ‖γ x‖ := hshell n hn3 x.val x.property hshell_x
      have hB1_le : B + 1 ≤ R (n - 3) := hN₀ (n - 3) hN₀_le
      linarith
    exact hmono hn_le hshell_x.1
  exact hLU_compact.of_isClosed_subset (hC.isClosed.preimage hγ_cont) hpre_sub

/-- Extension of a map `γ : Cᶜ → EuclideanSpace ℂ (Fin 2)` across `C : Set (OnePoint ℂ)` into
`OnePoint (EuclideanSpace ℂ (Fin 2))` by sending every point of `C` to `OnePoint.infty`. -/
noncomputable def onePointExtend (C : Set (OnePoint ℂ))
    (γ : (Cᶜ : Set (OnePoint ℂ)) → EuclideanSpace ℂ (Fin 2)) (z : OnePoint ℂ) :
    OnePoint (EuclideanSpace ℂ (Fin 2)) := by
  classical
  exact if hz : z ∈ C then OnePoint.infty else (γ ⟨z, hz⟩ : OnePoint (EuclideanSpace ℂ (Fin 2)))

/-- Explicit piecewise definition of `onePointExtend`. -/
theorem onePointExtend_def (C : Set (OnePoint ℂ))
    (γ : (Cᶜ : Set (OnePoint ℂ)) → EuclideanSpace ℂ (Fin 2)) (z : OnePoint ℂ) :
    onePointExtend C γ z =
      @dite _ (z ∈ C) (Classical.propDecidable _) (fun _ ↦ OnePoint.infty)
        (fun hz ↦ (γ ⟨z, hz⟩ : OnePoint (EuclideanSpace ℂ (Fin 2)))) := by
  unfold onePointExtend
  congr!

@[simp, grind =]
theorem onePointExtend_of_mem {C : Set (OnePoint ℂ)}
    (γ : (Cᶜ : Set (OnePoint ℂ)) → EuclideanSpace ℂ (Fin 2)) {z : OnePoint ℂ} (hz : z ∈ C) :
    onePointExtend C γ z = OnePoint.infty := by
  classical
  unfold onePointExtend
  simp [hz]

@[simp, grind =]
theorem onePointExtend_of_notMem {C : Set (OnePoint ℂ)}
    (γ : (Cᶜ : Set (OnePoint ℂ)) → EuclideanSpace ℂ (Fin 2)) {z : OnePoint ℂ} (hz : z ∉ C) :
    onePointExtend C γ z = (γ ⟨z, hz⟩ : OnePoint (EuclideanSpace ℂ (Fin 2))) := by
  classical
  unfold onePointExtend
  simp [hz]

/-- The preimage of `OnePoint.infty` under `onePointExtend C γ` is `C`. -/
@[simp]
theorem preimage_infty_onePointExtend (C : Set (OnePoint ℂ))
    (γ : (Cᶜ : Set (OnePoint ℂ)) → EuclideanSpace ℂ (Fin 2)) :
    onePointExtend C γ ⁻¹' {(OnePoint.infty : OnePoint (EuclideanSpace ℂ (Fin 2)))} = C := by
  ext z
  by_cases hz : z ∈ C <;> simp [hz]

/-- **Continuous extension to the one-point compactification from properness.**
For any closed set `C ⊆ OnePoint ℂ` (`U := ⟨Cᶜ, hC.isOpen_compl⟩`) and any proper map
`γ : U → EuclideanSpace ℂ (Fin 2)`, the extension `onePointExtend C γ` sending `C` to
`OnePoint.infty` is continuous on `OnePoint ℂ`. -/
theorem continuous_onePointExtend_of_isProperMap
    (C : Set (OnePoint ℂ)) (hC : IsClosed C)
    {γ : (⟨Cᶜ, hC.isOpen_compl⟩ : TopologicalSpace.Opens (OnePoint ℂ)) → EuclideanSpace ℂ (Fin 2)}
    (hγ : IsProperMap γ) :
    Continuous (onePointExtend C γ) := by
  rw [continuous_def]
  intro V hV
  let U : TopologicalSpace.Opens (OnePoint ℂ) := ⟨Cᶜ, hC.isOpen_compl⟩
  by_cases hinf : (OnePoint.infty : OnePoint (EuclideanSpace ℂ (Fin 2))) ∈ V
  · obtain ⟨_, hK_compact⟩ := (OnePoint.isOpen_iff_of_mem hinf).mp hV
    let K : Set (EuclideanSpace ℂ (Fin 2)) := ((↑) ⁻¹' V : Set (EuclideanSpace ℂ (Fin 2)))ᶜ
    have hpre_compl : (onePointExtend C γ ⁻¹' V)ᶜ =
        (Subtype.val : U → OnePoint ℂ) '' (γ ⁻¹' K) := by
      ext z
      constructor
      · intro hzV
        have hz_notC : z ∉ C := by
          intro hzC
          apply hzV
          rw [mem_preimage, onePointExtend_of_mem _ hzC]
          exact hinf
        refine ⟨⟨z, hz_notC⟩, ?_, rfl⟩
        change (γ ⟨z, hz_notC⟩ : OnePoint (EuclideanSpace ℂ (Fin 2))) ∉ V
        rwa [← onePointExtend_of_notMem γ hz_notC]
      · rintro ⟨x, hxK, rfl⟩
        have hx_notC : (x : OnePoint ℂ) ∉ C := x.property
        change ¬onePointExtend C γ (x : OnePoint ℂ) ∈ V
        rw [onePointExtend_of_notMem γ hx_notC]
        exact hxK
    rw [← isClosed_compl_iff, hpre_compl]
    exact ((hγ.isCompact_preimage hK_compact).image continuous_subtype_val).isClosed
  · have hV_coe : IsOpen ((↑) ⁻¹' V : Set (EuclideanSpace ℂ (Fin 2))) :=
      (OnePoint.isOpen_iff_of_notMem hinf).mp hV
    have hpre_eq : onePointExtend C γ ⁻¹' V =
        (Subtype.val : U → OnePoint ℂ) '' (γ ⁻¹' ((↑) ⁻¹' V)) := by
      ext z
      constructor
      · intro hzV
        have hz_notC : z ∉ C := by
          intro hzC
          rw [mem_preimage, onePointExtend_of_mem _ hzC] at hzV
          exact hinf hzV
        refine ⟨⟨z, hz_notC⟩, ?_, rfl⟩
        change (γ ⟨z, hz_notC⟩ : OnePoint (EuclideanSpace ℂ (Fin 2))) ∈ V
        rwa [← onePointExtend_of_notMem γ hz_notC]
      · rintro ⟨x, hxV, rfl⟩
        have hx_notC : (x : OnePoint ℂ) ∉ C := x.property
        rw [mem_preimage, onePointExtend_of_notMem γ hx_notC]
        exact hxV
    rw [hpre_eq]
    exact U.isOpen.isOpenMap_subtype_val _ (hV_coe.preimage hγ.continuous)

/-- **Boundary norm blowup for proper maps on complements of closed sets.**
For any closed set `C ⊆ OnePoint ℂ` (`U := ⟨Cᶜ, hC.isOpen_compl⟩`), any proper map
`γ : U → EuclideanSpace ℂ (Fin 2)`, and any `z₀ ∈ C`, `‖γ x‖ → +∞` as `x : U` approaches `z₀` in
`OnePoint ℂ`. -/
theorem tendsto_norm_atTop_of_isProperMap
    (C : Set (OnePoint ℂ)) (hC : IsClosed C)
    {γ : (⟨Cᶜ, hC.isOpen_compl⟩ : TopologicalSpace.Opens (OnePoint ℂ)) → EuclideanSpace ℂ (Fin 2)}
    (hγ : IsProperMap γ) {z₀ : OnePoint ℂ} (hz₀ : z₀ ∈ C) :
    Tendsto (fun x : (⟨Cᶜ, hC.isOpen_compl⟩ : TopologicalSpace.Opens (OnePoint ℂ)) ↦ ‖γ x‖)
      (comap Subtype.val (𝓝 z₀)) atTop := by
  let U : TopologicalSpace.Opens (OnePoint ℂ) := ⟨Cᶜ, hC.isOpen_compl⟩
  have hcont : ContinuousAt (onePointExtend C γ) z₀ :=
    (continuous_onePointExtend_of_isProperMap C hC hγ).continuousAt
  have htend_inf : Tendsto (onePointExtend C γ) (𝓝 z₀)
      (𝓝 (OnePoint.infty : OnePoint (EuclideanSpace ℂ (Fin 2)))) := by
    simpa [onePointExtend_of_mem γ hz₀] using hcont.tendsto
  have htend_sub : Tendsto (fun x : U ↦ (γ x : OnePoint (EuclideanSpace ℂ (Fin 2))))
      (comap Subtype.val (𝓝 z₀)) (𝓝 (OnePoint.infty : OnePoint (EuclideanSpace ℂ (Fin 2)))) := by
    have hcomp := htend_inf.comp (tendsto_comap (f := (Subtype.val : U → OnePoint ℂ)))
    refine hcomp.congr fun x ↦ ?_
    exact onePointExtend_of_notMem γ x.property
  rw [Filter.tendsto_atTop]
  intro R
  let B : Set (EuclideanSpace ℂ (Fin 2)) := closedBall 0 R
  let W := OnePoint.opensOfCompl B isClosed_closedBall (isCompact_closedBall 0 R)
  have hW_nhds : (W : Set (OnePoint (EuclideanSpace ℂ (Fin 2)))) ∈
      𝓝 (OnePoint.infty : OnePoint (EuclideanSpace ℂ (Fin 2))) :=
    W.isOpen.mem_nhds (OnePoint.infty_mem_opensOfCompl isClosed_closedBall
      (isCompact_closedBall 0 R))
  filter_upwards [htend_sub.eventually hW_nhds] with x hx
  have hx_not_B : γ x ∉ B := by
    intro hmem
    exact hx ⟨γ x, hmem, rfl⟩
  have hlt : R < ‖γ x‖ := by
    simpa [B, mem_closedBall, dist_zero_right, not_le] using hx_not_B
  exact hlt.le

end Papers.arxiv_2211_05046
