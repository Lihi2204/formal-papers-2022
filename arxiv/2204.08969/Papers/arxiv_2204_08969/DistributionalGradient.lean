

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jürgen Voigt, "Couplings and primitives on
   topological spaces", arXiv:2204.08969 (v3), https://arxiv.org/abs/2204.08969. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.Distribution.Restriction

import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Distribution.Constancy.Basic
import TauCeti.Analysis.Distribution.Gluing
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Distributional Gradient, Coordinate Constancy, and Punctured-Plane Sharpness

This module develops the distributional gradient operator `Papers.arxiv_2204_08969.grad` (and
its bundled continuous linear map `Papers.arxiv_2204_08969.gradCLM`) on open subsets of
`EuclideanSpace ℝ (Fin n)`, establishes commutation of open-subset restriction with directional
differentiation, proves the necessity of the mixed-partial symmetry condition and coordinate-basis
constancy on connected open sets, identifies classical directional derivatives of smooth functions
with their distributional counterparts on open sets, and constructs the punctured-plane
counterexample demonstrating that simple connectedness cannot be weakened to path-connectedness in
the distributional Poincaré lemma, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_08969.lineDerivOp_restrictCLM`: restriction `Distribution.restrictCLM`
  commutes with directional differentiation `∂_{v}`.
* `Papers.arxiv_2204_08969.grad` and `Papers.arxiv_2204_08969.gradCLM`: the distributional
  gradient operator `T ↦ fun j ↦ ∂_{e_j} T` on `𝓓'(Ω, F)` and its bundled continuous linear map,
  together with `Papers.arxiv_2204_08969.grad_def`, `Papers.arxiv_2204_08969.grad_apply`,
  `Papers.arxiv_2204_08969.grad_eq_iff`, `Papers.arxiv_2204_08969.grad_zero`,
  `Papers.arxiv_2204_08969.grad_add`, `Papers.arxiv_2204_08969.grad_sub`,
  `Papers.arxiv_2204_08969.grad_neg`, `Papers.arxiv_2204_08969.grad_smul`,
  `Papers.arxiv_2204_08969.grad_restrictCLM`, `Papers.arxiv_2204_08969.gradCLM_def`,
  `Papers.arxiv_2204_08969.gradCLM_apply`, and `Papers.arxiv_2204_08969.grad_ofFun_const`.
* `Papers.arxiv_2204_08969.lineDerivOp_single_grad_comm`: symmetry of mixed coordinate partial
  derivatives `∂_{e_j} (grad T k) = ∂_{e_k} (grad T j)` for every distribution `T`.
* `Papers.arxiv_2204_08969.lineDerivOp_eq_sum_single` and
  `Papers.arxiv_2204_08969.forall_lineDerivOp_eq_zero_iff_grad_eq_zero`: coordinate expansion
  of directional derivatives and equivalence between vanishing of all directional derivatives and
  `grad T = 0`.
* `Papers.arxiv_2204_08969.existsUnique_eq_ofFun_const_of_grad_eq_zero`,
  `Papers.arxiv_2204_08969.grad_eq_zero_iff`, and
  `Papers.arxiv_2204_08969.existsUnique_sub_eq_ofFun_const_of_grad_eq`: constancy up to a unique
  constant for Banach-valued distributions with vanishing or equal gradients on connected open
  subsets of `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2204_08969.lineDerivOp_ofFun_of_contDiffOn`: compatibility of classical and
  distributional directional derivatives
  `∂_{v} (ofFun Ω g μ ⊤) = ofFun Ω (fun x ↦ fderiv ℝ g x v) μ ⊤` for scalar functions smooth on
  `Ω`.
* `Papers.arxiv_2204_08969.exists_curlFree_not_exists_grad_eq_puncturedPlane`: sharpness of
  simple connectedness on the path-connected punctured plane `ℝ² \ {0}`, exhibiting a curl-free
  pair of distributions admitting no global distributional potential.

## Source correspondence

* Jürgen Voigt, *Couplings and primitives on topological spaces* (`arXiv:2204.08969v3`), Section 4:
  * : `Papers.arxiv_2204_08969.grad`,
    `Papers.arxiv_2204_08969.gradCLM`,
    `Papers.arxiv_2204_08969.lineDerivOp_single_grad_comm`.
  *  (restriction compatibility, constancy of gradient-zero differences on
    connected overlaps, and sharpness of simple connectedness):
    `Papers.arxiv_2204_08969.lineDerivOp_restrictCLM`,
    `Papers.arxiv_2204_08969.grad_restrictCLM`, `Papers.arxiv_2204_08969.grad_ofFun_const`,
    `Papers.arxiv_2204_08969.lineDerivOp_eq_sum_single`,
    `Papers.arxiv_2204_08969.forall_lineDerivOp_eq_zero_iff_grad_eq_zero`,
    `Papers.arxiv_2204_08969.existsUnique_eq_ofFun_const_of_grad_eq_zero`,
    `Papers.arxiv_2204_08969.grad_eq_zero_iff`,
    `Papers.arxiv_2204_08969.existsUnique_sub_eq_ofFun_const_of_grad_eq`,
    `Papers.arxiv_2204_08969.lineDerivOp_ofFun_of_contDiffOn`,
    `Papers.arxiv_2204_08969.exists_curlFree_not_exists_grad_eq_puncturedPlane`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_08969

noncomputable section

open Distribution MeasureTheory Set TopologicalSpace LineDeriv
open scoped ContDiff Distributions

/-! ### Commutation of restriction and directional differentiation -/

section RestrictLineDeriv

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
  {Ω Ω' : Opens E}

/-- Restriction of distributions to an open subset commutes with directional differentiation. -/
theorem lineDerivOp_restrictCLM (T : 𝓓'(Ω, F)) (v : E) :
    ∂_{v} (restrictCLM T : 𝓓'(Ω', F)) = restrictCLM (∂_{v} T) := by
  ext φ
  simp only [lineDerivOp_apply_apply, restrictCLM_apply, map_neg]
  congr 2
  by_cases h : Ω' ≤ Ω
  · have hmono : ∀ ψ : 𝓓(Ω', ℝ), ⇑(TestFunction.monoCLM ℝ ψ : 𝓓(Ω, ℝ)) = ⇑ψ := fun ψ ↦ by
      ext x
      simp [TestFunction.monoCLM_apply, h]
    apply TestFunction.ext
    intro x
    rw [hmono (∂_{v} φ), TestFunction.lineDerivOp_apply_eq_fderiv,
      TestFunction.lineDerivOp_apply_eq_fderiv, hmono φ]
  · have hzero : (TestFunction.monoCLM ℝ : 𝓓(Ω', ℝ) →L[ℝ] 𝓓(Ω, ℝ)) = 0 :=
      TestFunction.monoCLM_eq_zero (by simp [h])
    simp [hzero]

end RestrictLineDeriv

/-! ### Distributional gradient operator and symmetry of mixed partials -/

section Grad

variable {n : ℕ} {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
  {Ω Ω' : Opens (EuclideanSpace ℝ (Fin n))}

/-- The distributional gradient `grad T : Fin n → 𝓓'(Ω, F)` of a distribution `T` on an open
subset `Ω` of `EuclideanSpace ℝ (Fin n)`, sending each coordinate index `j` to the partial
derivative `∂_{e_j} T` along `e_j = EuclideanSpace.single j 1`. -/
@[expose] def grad (T : 𝓓'(Ω, F)) : Fin n → 𝓓'(Ω, F) :=
  fun j ↦ ∂_{EuclideanSpace.single j (1 : ℝ)} T

/-- Definitional unfolding of `Papers.arxiv_2204_08969.grad`. -/
theorem grad_def (T : 𝓓'(Ω, F)) :
    grad T = fun j ↦ ∂_{EuclideanSpace.single j (1 : ℝ)} T :=
  rfl

@[simp, grind =]
theorem grad_apply (T : 𝓓'(Ω, F)) (j : Fin n) :
    grad T j = ∂_{EuclideanSpace.single j (1 : ℝ)} T :=
  rfl

/-- Equality of `grad T` with a tuple `G` is equivalent to componentwise equality of all coordinate
partial derivatives. -/
theorem grad_eq_iff {T : 𝓓'(Ω, F)} {G : Fin n → 𝓓'(Ω, F)} :
    grad T = G ↔ ∀ j : Fin n, ∂_{EuclideanSpace.single j (1 : ℝ)} T = G j :=
  funext_iff

@[simp]
theorem grad_zero : grad (0 : 𝓓'(Ω, F)) = 0 := by
  ext j
  simp

@[simp]
theorem grad_add (T S : 𝓓'(Ω, F)) : grad (T + S) = grad T + grad S := by
  ext j
  simp [lineDerivOp_add]

@[simp]
theorem grad_neg (T : 𝓓'(Ω, F)) : grad (-T) = -grad T := by
  ext j
  simp [lineDerivOp_neg]

@[simp]
theorem grad_sub (T S : 𝓓'(Ω, F)) : grad (T - S) = grad T - grad S := by
  rw [sub_eq_add_neg, grad_add, grad_neg, ← sub_eq_add_neg]

@[simp]
theorem grad_smul (c : ℝ) (T : 𝓓'(Ω, F)) : grad (c • T) = c • grad T := by
  ext j
  simp [lineDerivOp_smul]

/-- Restriction to an open subset commutes componentwise with
`Papers.arxiv_2204_08969.grad`. -/
@[simp]
theorem grad_restrictCLM (T : 𝓓'(Ω, F)) :
    grad (restrictCLM T : 𝓓'(Ω', F)) = fun j ↦ restrictCLM (grad T j) := by
  ext j
  simp [lineDerivOp_restrictCLM]

/-- The distributional gradient packaged as a continuous `ℝ`-linear map
`𝓓'(Ω, F) →L[ℝ] (Fin n → 𝓓'(Ω, F))`. -/
@[expose] def gradCLM : 𝓓'(Ω, F) →L[ℝ] (Fin n → 𝓓'(Ω, F)) :=
  ContinuousLinearMap.pi fun j ↦ lineDerivCLM (EuclideanSpace.single j (1 : ℝ))

/-- Definitional unfolding of `Papers.arxiv_2204_08969.gradCLM`. -/
theorem gradCLM_def :
    (gradCLM : 𝓓'(Ω, F) →L[ℝ] (Fin n → 𝓓'(Ω, F))) =
      ContinuousLinearMap.pi fun j ↦ lineDerivCLM (EuclideanSpace.single j (1 : ℝ)) :=
  rfl

@[simp, grind =]
theorem gradCLM_apply (T : 𝓓'(Ω, F)) : gradCLM T = grad T :=
  rfl

/-- Every distributional gradient satisfies symmetry of mixed coordinate partial derivatives
`∂_{e_j} (grad T k) = ∂_{e_k} (grad T j)`. -/
theorem lineDerivOp_single_grad_comm (T : 𝓓'(Ω, F)) (j k : Fin n) :
    ∂_{EuclideanSpace.single j (1 : ℝ)} (grad T k) =
      ∂_{EuclideanSpace.single k (1 : ℝ)} (grad T j) := by
  ext φ
  simp only [grad_apply, lineDerivOp_apply_apply, map_neg, neg_neg]
  rw [TestFunction.lineDerivOp_comm]

/-- Every directional derivative of a distribution on `Ω ⊆ EuclideanSpace ℝ (Fin n)` expands in the
standard coordinate basis as `∂_{v} T = ∑ j, v j • ∂_{e_j} T`. -/
theorem lineDerivOp_eq_sum_single (T : 𝓓'(Ω, F)) (v : EuclideanSpace ℝ (Fin n)) :
    ∂_{v} T = ∑ j : Fin n, v j • ∂_{EuclideanSpace.single j (1 : ℝ)} T := by
  have hv : v = ∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [lineDerivOp_left_sum]
  exact Finset.sum_congr rfl fun j _ ↦ lineDerivOp_left_smul (v j) _ T

/-- Vanishing of all directional derivatives of `T` is equivalent to vanishing of its coordinate
gradient `grad T`. -/
theorem forall_lineDerivOp_eq_zero_iff_grad_eq_zero (T : 𝓓'(Ω, F)) :
    (∀ v : EuclideanSpace ℝ (Fin n), ∂_{v} T = 0) ↔ grad T = 0 := by
  refine ⟨fun h ↦ funext fun j ↦ h (EuclideanSpace.single j (1 : ℝ)), fun h v ↦ ?_⟩
  rw [lineDerivOp_eq_sum_single]
  simp [grad_eq_iff.mp h]

end Grad

/-! ### Constancy of gradient-zero distributions on Euclidean domains -/

section GradOfFunConst

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω : Opens (EuclideanSpace ℝ (Fin n))}

/-- The regular distribution associated to any constant function has vanishing distributional
gradient. -/
@[simp]
theorem grad_ofFun_const (c : F) :
    grad (ofFun Ω (fun _ ↦ c) volume ⊤) = 0 := by
  classical
  by_cases hF : CompleteSpace F
  · exact funext fun j ↦ lineDerivOp_ofFun_const volume c (EuclideanSpace.single j (1 : ℝ))
  · funext j
    ext φ
    rw [grad_apply, lineDerivOp_apply_apply, map_neg, ofFun_apply (locallyIntegrableOn_const c),
      integral_of_not_completeSpace hF, neg_zero]
    simp

end GradOfFunConst

section GradConstancy

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens (EuclideanSpace ℝ (Fin n))}

/-- A Banach-valued distribution on a connected nonempty open subset `Ω` of
`EuclideanSpace ℝ (Fin n)` with `grad T = 0` is integration against a unique constant with respect
to `volume`. -/
theorem existsUnique_eq_ofFun_const_of_grad_eq_zero (T : 𝓓'(Ω, F))
    (hΩ : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin n)))) (hT : grad T = 0) :
    ∃! c : F, T = ofFun Ω (fun _ ↦ c) volume ⊤ :=
  T.existsUnique_eq_ofFun_const_of_forall_lineDerivOp_eq_zero volume hΩ
    ((forall_lineDerivOp_eq_zero_iff_grad_eq_zero T).mpr hT)

/-- On a connected nonempty open subset `Ω` of `EuclideanSpace ℝ (Fin n)`, vanishing of `grad T`
characterizes Banach-valued distributions induced by a constant function, which is then unique. -/
theorem grad_eq_zero_iff (T : 𝓓'(Ω, F))
    (hΩ : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    grad T = 0 ↔ ∃! c : F, T = ofFun Ω (fun _ ↦ c) volume ⊤ := by
  rw [← forall_lineDerivOp_eq_zero_iff_grad_eq_zero, T.forall_lineDerivOp_eq_zero_iff volume hΩ]

/-- Two Banach-valued distributions with the same distributional gradient on a connected nonempty
open subset `Ω` of `EuclideanSpace ℝ (Fin n)` differ by integration against a unique constant. -/
theorem existsUnique_sub_eq_ofFun_const_of_grad_eq (T S : 𝓓'(Ω, F))
    (hΩ : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin n)))) (hTS : grad T = grad S) :
    ∃! c : F, T - S = ofFun Ω (fun _ ↦ c) volume ⊤ :=
  existsUnique_eq_ofFun_const_of_grad_eq_zero (T - S) hΩ (by simp [hTS])

end GradConstancy

/-! ### Classical-to-distributional directional derivatives on open sets -/

section SmoothOfFun

/-- For a scalar function `g : E → ℝ` smooth on an open set `Ω` and an additive Haar measure `μ`,
the distributional directional derivative of `ofFun Ω g μ ⊤` along `v` coincides with the regular
distribution of the classical directional derivative `x ↦ fderiv ℝ g x v`. -/
theorem lineDerivOp_ofFun_of_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} (μ : Measure E)
    [μ.IsAddHaarMeasure] {g : E → ℝ} (hg : ContDiffOn ℝ ∞ g Ω) (v : E) :
    ∂_{v} (ofFun Ω g μ ⊤) = ofFun Ω (fun x ↦ fderiv ℝ g x v) μ ⊤ := by
  have hg_loc : LocallyIntegrableOn g Ω μ :=
    hg.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet
  have hdf_cont : ContinuousOn (fun x ↦ fderiv ℝ g x v) Ω :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_continuousOn
      (hg.fderiv_of_isOpen Ω.isOpen (m := 1) (by simp)).continuousOn
  have hdf_loc : LocallyIntegrableOn (fun x ↦ fderiv ℝ g x v) Ω μ :=
    hdf_cont.locallyIntegrableOn Ω.isOpen.measurableSet
  have hg_diff : DifferentiableOn ℝ g Ω := hg.differentiableOn (by simp)
  ext φ
  obtain ⟨ψ, hψ⟩ := TestFunction.exists_coe_eq_smul_of_contDiffOn hg φ
  have hint0 : ∫ x, lineDeriv ℝ (ψ : E → ℝ) x v ∂μ = 0 :=
    TestFunction.integral_lineDeriv_eq_zero ψ v
  have hprod : ∀ x, lineDeriv ℝ (ψ : E → ℝ) x v =
      (∂_{v} φ : 𝓓(Ω, ℝ)) x • g x + φ x • fderiv ℝ g x v := fun x ↦ by
    rw [hψ, TestFunction.lineDeriv_fun_smul_of_differentiableOn hg_diff φ x v,
      TestFunction.lineDerivOp_apply]
    simp [smul_eq_mul, mul_comm]
  simp_rw [hprod] at hint0
  rw [integral_add ((∂_{v} φ).integrable_smul hg_loc) (φ.integrable_smul hdf_loc)] at hint0
  rw [lineDerivOp_apply_apply, map_neg, ofFun_apply hg_loc, ofFun_apply hdf_loc]
  linarith

end SmoothOfFun

/-! ### Punctured-plane counterexample showing sharpness of simple connectedness -/

section PuncturedPlaneCounterexample

private def puncturedPlane : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{(0 : EuclideanSpace ℝ (Fin 2))}ᶜ, isClosed_singleton.isOpen_compl⟩

private def halfPos0 : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{x | 0 < x 0}, isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous⟩

private def halfNeg0 : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{x | x 0 < 0}, isOpen_lt (EuclideanSpace.proj 0).continuous continuous_const⟩

private def halfPos1 : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{x | 0 < x 1}, isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous⟩

private def halfNeg1 : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{x | x 1 < 0}, isOpen_lt (EuclideanSpace.proj 1).continuous continuous_const⟩

private def angleForm0 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -x 1 / (x 0 ^ 2 + x 1 ^ 2)

private def angleForm1 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 0 / (x 0 ^ 2 + x 1 ^ 2)

private def angleBranch0 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.arctan (x 1 / x 0)

private def angleBranch1 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -Real.arctan (x 0 / x 1)

private theorem norm_sq_coords_ne_zero {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ puncturedPlane) : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by
  intro h0
  apply hx
  have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  ext i
  fin_cases i <;> simp [hx0, hx1]

private theorem contDiffOn_angleForm0 :
    ContDiffOn ℝ ∞ angleForm0 puncturedPlane := by
  have p0 : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) puncturedPlane :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.contDiffOn
  have p1 : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) puncturedPlane :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.contDiffOn
  exact p1.neg.div ((p0.pow 2).add (p1.pow 2)) fun x hx ↦ norm_sq_coords_ne_zero hx

private theorem contDiffOn_angleForm1 :
    ContDiffOn ℝ ∞ angleForm1 puncturedPlane := by
  have p0 : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) puncturedPlane :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.contDiffOn
  have p1 : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) puncturedPlane :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.contDiffOn
  exact p0.div ((p0.pow 2).add (p1.pow 2)) fun x hx ↦ norm_sq_coords_ne_zero hx

private theorem restrictCLM_ofFun_of_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U W : Opens E} (hUW : U ≤ W) {f : E → F} {μ : Measure E}
    (hf : LocallyIntegrableOn f W μ) :
    (restrictCLM (ofFun W f μ ⊤) : 𝓓'(U, F)) = ofFun U f μ ⊤ := by
  ext φ
  rw [restrictCLM_apply, ofFun_apply hf, ofFun_apply (hf.mono_set hUW)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [TestFunction.monoCLM_apply, hUW]

private theorem ofFun_congr_eqOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Opens E} {f₁ f₂ : E → F} {μ : Measure E} (h : Set.EqOn f₁ f₂ U) :
    ofFun U f₁ μ ⊤ = ofFun U f₂ μ ⊤ :=
  ofFun_congr_ae ((ae_restrict_iff' U.isOpen.measurableSet).mpr (Filter.Eventually.of_forall h))

private theorem eq_of_forall_restrictCLM_eq {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] {Ω : Opens E} {ι : Type*} {U : ι → Opens E}
    (hU : ⨆ i, U i = Ω) {S S' : 𝓓'(Ω, V)}
    (h : ∀ i, (restrictCLM S : 𝓓'(U i, V)) = restrictCLM S') : S = S' := by
  let S_clm : 𝓓(Ω, ℝ) →L[ℝ] V := S
  let S'_clm : 𝓓(Ω, ℝ) →L[ℝ] V := S'
  have hclm : S_clm = S'_clm :=
    eq_of_forall_comp_monoCLM_eq hU fun i ↦ by
      ext φ
      change S (TestFunction.monoCLM ℝ φ) = S' (TestFunction.monoCLM ℝ φ)
      simpa [restrictCLM_apply] using DFunLike.congr_fun (h i) φ
  ext φ
  exact DFunLike.congr_fun hclm φ

private theorem contDiffOn_angleBranch0 {U : Opens (EuclideanSpace ℝ (Fin 2))}
    (hU : ∀ x ∈ U, x 0 ≠ 0) : ContDiffOn ℝ ∞ angleBranch0 U := by
  have p0 : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) U :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.contDiffOn
  have p1 : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) U :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.contDiffOn
  exact Real.contDiff_arctan.comp_contDiffOn (p1.div p0 hU)

private theorem contDiffOn_angleBranch1 {U : Opens (EuclideanSpace ℝ (Fin 2))}
    (hU : ∀ x ∈ U, x 1 ≠ 0) : ContDiffOn ℝ ∞ angleBranch1 U := by
  have p0 : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) U :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.contDiffOn
  have p1 : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) U :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.contDiffOn
  exact (Real.contDiff_arctan.comp_contDiffOn (p0.div p1 hU)).neg

private theorem hasFDerivAt_angleBranch0 {x : EuclideanSpace ℝ (Fin 2)} (hx0 : x 0 ≠ 0) :
    HasFDerivAt angleBranch0
      ((1 / (1 + (x 1 / x 0) ^ 2)) •
        (x 1 • ((-(x 0 ^ 2)⁻¹) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) +
          (x 0)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1)) x := by
  have hp0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt
  have hinv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0)⁻¹)
      ((-(x 0 ^ 2)⁻¹) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) x :=
    (hasDerivAt_inv hx0).comp_hasFDerivAt x hp0
  have hdiv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 / y 0)
      (x 1 • ((-(x 0 ^ 2)⁻¹) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) +
        (x 0)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) x := by
    simpa only [div_eq_mul_inv] using hp1.fun_mul hinv
  exact (Real.hasDerivAt_arctan (x 1 / x 0)).comp_hasFDerivAt x hdiv

private theorem hasFDerivAt_angleBranch1 {x : EuclideanSpace ℝ (Fin 2)} (hx1 : x 1 ≠ 0) :
    HasFDerivAt angleBranch1
      (-((1 / (1 + (x 0 / x 1) ^ 2)) •
        (x 0 • ((-(x 1 ^ 2)⁻¹) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) +
          (x 1)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0))) x := by
  have hp0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt
  have hinv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1)⁻¹)
      ((-(x 1 ^ 2)⁻¹) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) x :=
    (hasDerivAt_inv hx1).comp_hasFDerivAt x hp1
  have hdiv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 / y 1)
      (x 0 • ((-(x 1 ^ 2)⁻¹) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) +
        (x 1)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) x := by
    simpa only [div_eq_mul_inv] using hp0.fun_mul hinv
  exact ((Real.hasDerivAt_arctan (x 0 / x 1)).comp_hasFDerivAt x hdiv).neg

private theorem grad_ofFun_angleBranch0 {U : Opens (EuclideanSpace ℝ (Fin 2))}
    (hUΩ : U ≤ puncturedPlane) (hU : ∀ x ∈ U, x 0 ≠ 0) :
    grad (ofFun U angleBranch0 volume ⊤) =
      fun j ↦ restrictCLM
        (![ofFun puncturedPlane angleForm0 volume ⊤,
          ofFun puncturedPlane angleForm1 volume ⊤] j) := by
  have hg0 : LocallyIntegrableOn angleForm0 puncturedPlane volume :=
    contDiffOn_angleForm0.continuousOn.locallyIntegrableOn puncturedPlane.isOpen.measurableSet
  have hg1 : LocallyIntegrableOn angleForm1 puncturedPlane volume :=
    contDiffOn_angleForm1.continuousOn.locallyIntegrableOn puncturedPlane.isOpen.measurableSet
  funext j
  rw [grad_apply, lineDerivOp_ofFun_of_contDiffOn volume (contDiffOn_angleBranch0 hU)]
  fin_cases j
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    rw [restrictCLM_ofFun_of_le hUΩ hg0]
    refine ofFun_congr_eqOn fun x hx ↦ ?_
    have hne : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := norm_sq_coords_ne_zero (hUΩ hx)
    have hx0 : x 0 ≠ 0 := hU x hx
    rw [(hasFDerivAt_angleBranch0 hx0).fderiv]
    simp only [smul_apply, add_apply, EuclideanSpace.coe_proj, PiLp.single_apply,
      Fin.isValue, one_ne_zero, ↓reduceIte, smul_eq_mul, mul_zero, add_zero, mul_one, angleForm0]
    field_simp
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [restrictCLM_ofFun_of_le hUΩ hg1]
    refine ofFun_congr_eqOn fun x hx ↦ ?_
    have hne : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := norm_sq_coords_ne_zero (hUΩ hx)
    have hx0 : x 0 ≠ 0 := hU x hx
    rw [(hasFDerivAt_angleBranch0 hx0).fderiv]
    simp only [smul_apply, add_apply, EuclideanSpace.coe_proj, PiLp.single_apply,
      Fin.isValue, zero_ne_one, ↓reduceIte, smul_eq_mul, mul_one, mul_zero, zero_add, angleForm1]
    field_simp

private theorem grad_ofFun_angleBranch1 {U : Opens (EuclideanSpace ℝ (Fin 2))}
    (hUΩ : U ≤ puncturedPlane) (hU : ∀ x ∈ U, x 1 ≠ 0) :
    grad (ofFun U angleBranch1 volume ⊤) =
      fun j ↦ restrictCLM
        (![ofFun puncturedPlane angleForm0 volume ⊤,
          ofFun puncturedPlane angleForm1 volume ⊤] j) := by
  have hg0 : LocallyIntegrableOn angleForm0 puncturedPlane volume :=
    contDiffOn_angleForm0.continuousOn.locallyIntegrableOn puncturedPlane.isOpen.measurableSet
  have hg1 : LocallyIntegrableOn angleForm1 puncturedPlane volume :=
    contDiffOn_angleForm1.continuousOn.locallyIntegrableOn puncturedPlane.isOpen.measurableSet
  funext j
  rw [grad_apply, lineDerivOp_ofFun_of_contDiffOn volume (contDiffOn_angleBranch1 hU)]
  fin_cases j
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    rw [restrictCLM_ofFun_of_le hUΩ hg0]
    refine ofFun_congr_eqOn fun x hx ↦ ?_
    have hne : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := norm_sq_coords_ne_zero (hUΩ hx)
    have hx1 : x 1 ≠ 0 := hU x hx
    rw [(hasFDerivAt_angleBranch1 hx1).fderiv]
    simp only [neg_apply, smul_apply, add_apply, EuclideanSpace.coe_proj, PiLp.single_apply,
      Fin.isValue, one_ne_zero, ↓reduceIte, smul_eq_mul, mul_one, mul_zero, zero_add, angleForm0]
    field_simp
    ring
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [restrictCLM_ofFun_of_le hUΩ hg1]
    refine ofFun_congr_eqOn fun x hx ↦ ?_
    have hne : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := norm_sq_coords_ne_zero (hUΩ hx)
    have hx1 : x 1 ≠ 0 := hU x hx
    rw [(hasFDerivAt_angleBranch1 hx1).fderiv]
    simp only [neg_apply, smul_apply, add_apply, EuclideanSpace.coe_proj, PiLp.single_apply,
      Fin.isValue, zero_ne_one, ↓reduceIte, smul_eq_mul, mul_zero, add_zero, mul_one, angleForm1]
    field_simp
    ring

private theorem overlap_const_sub_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω U V : Opens E}
    (μ : Measure E) [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hUΩ : U ≤ Ω) (hVΩ : V ≤ Ω) (hUV : ((U ⊓ V : Opens E) : Set E).Nonempty)
    {T : 𝓓'(Ω, ℝ)} {fU fV : E → ℝ}
    (hfU : LocallyIntegrableOn fU U μ) (hfV : LocallyIntegrableOn fV V μ)
    {cU cV d : ℝ}
    (hTU : (restrictCLM T : 𝓓'(U, ℝ)) - ofFun U fU μ ⊤ = ofFun U (fun _ ↦ cU) μ ⊤)
    (hTV : (restrictCLM T : 𝓓'(V, ℝ)) - ofFun V fV μ ⊤ = ofFun V (fun _ ↦ cV) μ ⊤)
    (hd : ∀ x ∈ U ⊓ V, fU x - fV x = d) :
    cV - cU = d := by
  have hQU : U ⊓ V ≤ U := inf_le_left
  have hQV : U ⊓ V ≤ V := inf_le_right
  have rU := congrArg (restrictCLM : 𝓓'(U, ℝ) →L[ℝ] 𝓓'(U ⊓ V, ℝ)) hTU
  simp only [map_sub, restrictCLM_restrictCLM hQU hUΩ, restrictCLM_ofFun_of_le hQU hfU,
    restrictCLM_ofFun_of_le hQU (locallyIntegrableOn_const cU)] at rU
  have rV := congrArg (restrictCLM : 𝓓'(V, ℝ) →L[ℝ] 𝓓'(U ⊓ V, ℝ)) hTV
  simp only [map_sub, restrictCLM_restrictCLM hQV hVΩ, restrictCLM_ofFun_of_le hQV hfV,
    restrictCLM_ofFun_of_le hQV (locallyIntegrableOn_const cV)] at rV
  have hsub : ofFun (U ⊓ V) (fun _ ↦ cV) μ ⊤ - ofFun (U ⊓ V) (fun _ ↦ cU) μ ⊤ =
      ofFun (U ⊓ V) fU μ ⊤ - ofFun (U ⊓ V) fV μ ⊤ := by
    rw [← rV, ← rU]
    abel
  have hconst_lhs : ofFun (U ⊓ V) (fun _ ↦ cV) μ ⊤ - ofFun (U ⊓ V) (fun _ ↦ cU) μ ⊤ =
      ofFun (U ⊓ V) (fun _ ↦ cV - cU) μ ⊤ := by
    rw [sub_eq_add_neg, ← ofFun_neg, ← ofFun_add (locallyIntegrableOn_const cV)
      (locallyIntegrableOn_const cU).neg]
    rfl
  have hconst_rhs : ofFun (U ⊓ V) fU μ ⊤ - ofFun (U ⊓ V) fV μ ⊤ =
      ofFun (U ⊓ V) (fun _ ↦ d) μ ⊤ := by
    rw [sub_eq_add_neg, ← ofFun_neg, ← ofFun_add (hfU.mono_set hQU) (hfV.mono_set hQV).neg]
    exact ofFun_congr_eqOn fun x hx ↦ by
      simp only [Pi.add_apply, Pi.neg_apply, ← sub_eq_add_neg, hd x hx]
  exact ofFun_const_injective hUV (hconst_lhs.symm.trans (hsub.trans hconst_rhs))

/-- **Sharpness of simple connectedness on the punctured plane.** On the path-connected open domain
`Ω = ℝ² \ {0}`, the regular distributions `G₀, G₁ ∈ 𝓓'(Ω, ℝ)` associated to
`-x₁ / (x₀² + x₁²)` and `x₀ / (x₀² + x₁²)` satisfy the mixed-partial compatibility condition
`∂_{e_j} (G k) = ∂_{e_k} (G j)` for all `j, k : Fin 2`, yet there exists no distribution
`T ∈ 𝓓'(Ω, ℝ)` satisfying `grad T = G`. -/
theorem exists_curlFree_not_exists_grad_eq_puncturedPlane :
    ∃ (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (G : Fin 2 → 𝓓'(Ω, ℝ)),
      IsPathConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (∀ j k : Fin 2,
        ∂_{EuclideanSpace.single j (1 : ℝ)} (G k) =
          ∂_{EuclideanSpace.single k (1 : ℝ)} (G j)) ∧
      ¬ ∃ T : 𝓓'(Ω, ℝ), grad T = G := by
  let G : Fin 2 → 𝓓'(puncturedPlane, ℝ) :=
    ![ofFun puncturedPlane angleForm0 volume ⊤, ofFun puncturedPlane angleForm1 volume ⊤]
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank]
    simp
  have hpath : IsPathConnected (puncturedPlane : Set (EuclideanSpace ℝ (Fin 2))) :=
    isPathConnected_compl_singleton_of_one_lt_rank hrank 0
  have hhp0_le : halfPos0 ≤ puncturedPlane := by
    rintro x hx (rfl : x = 0)
    exact lt_irrefl (0 : ℝ) hx
  have hhn0_le : halfNeg0 ≤ puncturedPlane := by
    rintro x hx (rfl : x = 0)
    exact lt_irrefl (0 : ℝ) hx
  have hhp1_le : halfPos1 ≤ puncturedPlane := by
    rintro x hx (rfl : x = 0)
    exact lt_irrefl (0 : ℝ) hx
  have hhn1_le : halfNeg1 ≤ puncturedPlane := by
    rintro x hx (rfl : x = 0)
    exact lt_irrefl (0 : ℝ) hx
  let U : Fin 4 → Opens (EuclideanSpace ℝ (Fin 2)) := ![halfPos0, halfPos1, halfNeg0, halfNeg1]
  have hU_sup : ⨆ i : Fin 4, U i = puncturedPlane := by
    refine le_antisymm (iSup_le fun i ↦ by fin_cases i <;> assumption) fun x hx ↦ ?_
    rw [Opens.mem_iSup]
    by_cases hx0 : x 0 = 0
    · have hx1 : x 1 ≠ 0 := fun hx1 ↦ hx <| by
        ext j
        fin_cases j <;> simp [hx0, hx1]
      rcases lt_or_gt_of_ne hx1 with hlt | hgt
      · exact ⟨3, hlt⟩
      · exact ⟨1, hgt⟩
    · rcases lt_or_gt_of_ne hx0 with hlt | hgt
      · exact ⟨2, hlt⟩
      · exact ⟨0, hgt⟩
  have hhp0_grad : grad (ofFun halfPos0 angleBranch0 volume ⊤) =
      fun j ↦ restrictCLM (G j) :=
    grad_ofFun_angleBranch0 hhp0_le fun _ hx ↦ ne_of_gt hx
  have hhn0_grad : grad (ofFun halfNeg0 angleBranch0 volume ⊤) =
      fun j ↦ restrictCLM (G j) :=
    grad_ofFun_angleBranch0 hhn0_le fun _ hx ↦ ne_of_lt hx
  have hhp1_grad : grad (ofFun halfPos1 angleBranch1 volume ⊤) =
      fun j ↦ restrictCLM (G j) :=
    grad_ofFun_angleBranch1 hhp1_le fun _ hx ↦ ne_of_gt hx
  have hhn1_grad : grad (ofFun halfNeg1 angleBranch1 volume ⊤) =
      fun j ↦ restrictCLM (G j) :=
    grad_ofFun_angleBranch1 hhn1_le fun _ hx ↦ ne_of_lt hx
  have hcurl : ∀ j k : Fin 2,
      ∂_{EuclideanSpace.single j (1 : ℝ)} (G k) =
        ∂_{EuclideanSpace.single k (1 : ℝ)} (G j) := fun j k ↦ by
    refine eq_of_forall_restrictCLM_eq hU_sup fun i ↦ ?_
    have hloc : ∃ P : 𝓓'(U i, ℝ), grad P = fun m ↦ restrictCLM (G m) := by
      fin_cases i
      · exact ⟨ofFun halfPos0 angleBranch0 volume ⊤, hhp0_grad⟩
      · exact ⟨ofFun halfPos1 angleBranch1 volume ⊤, hhp1_grad⟩
      · exact ⟨ofFun halfNeg0 angleBranch0 volume ⊤, hhn0_grad⟩
      · exact ⟨ofFun halfNeg1 angleBranch1 volume ⊤, hhn1_grad⟩
    obtain ⟨P, hP⟩ := hloc
    have hPk : (restrictCLM (G k) : 𝓓'(U i, ℝ)) = grad P k := (congrFun hP k).symm
    have hPj : (restrictCLM (G j) : 𝓓'(U i, ℝ)) = grad P j := (congrFun hP j).symm
    rw [← lineDerivOp_restrictCLM, ← lineDerivOp_restrictCLM, hPk, hPj,
      lineDerivOp_single_grad_comm]
  refine ⟨puncturedPlane, G, hpath, hcurl, ?_⟩
  rintro ⟨T, hT⟩
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have hconn_hp0 : IsConnected (halfPos0 : Set (EuclideanSpace ℝ (Fin 2))) :=
    ((convex_Ioi (0 : ℝ)).linear_preimage
      (EuclideanSpace.projₗ (𝕜 := ℝ) (ι := Fin 2) 0)).isConnected ⟨e0, by simp [e0]⟩
  have hconn_hn0 : IsConnected (halfNeg0 : Set (EuclideanSpace ℝ (Fin 2))) :=
    ((convex_Iio (0 : ℝ)).linear_preimage
      (EuclideanSpace.projₗ (𝕜 := ℝ) (ι := Fin 2) 0)).isConnected ⟨-e0, by simp [e0]⟩
  have hconn_hp1 : IsConnected (halfPos1 : Set (EuclideanSpace ℝ (Fin 2))) :=
    ((convex_Ioi (0 : ℝ)).linear_preimage
      (EuclideanSpace.projₗ (𝕜 := ℝ) (ι := Fin 2) 1)).isConnected ⟨e1, by simp [e1]⟩
  have hconn_hn1 : IsConnected (halfNeg1 : Set (EuclideanSpace ℝ (Fin 2))) :=
    ((convex_Iio (0 : ℝ)).linear_preimage
      (EuclideanSpace.projₗ (𝕜 := ℝ) (ι := Fin 2) 1)).isConnected ⟨-e1, by simp [e1]⟩
  obtain ⟨c_hp0, hc_hp0, -⟩ := existsUnique_sub_eq_ofFun_const_of_grad_eq
    (restrictCLM T : 𝓓'(halfPos0, ℝ)) (ofFun halfPos0 angleBranch0 volume ⊤) hconn_hp0
    (by rw [grad_restrictCLM, hT, hhp0_grad])
  obtain ⟨c_hn0, hc_hn0, -⟩ := existsUnique_sub_eq_ofFun_const_of_grad_eq
    (restrictCLM T : 𝓓'(halfNeg0, ℝ)) (ofFun halfNeg0 angleBranch0 volume ⊤) hconn_hn0
    (by rw [grad_restrictCLM, hT, hhn0_grad])
  obtain ⟨c_hp1, hc_hp1, -⟩ := existsUnique_sub_eq_ofFun_const_of_grad_eq
    (restrictCLM T : 𝓓'(halfPos1, ℝ)) (ofFun halfPos1 angleBranch1 volume ⊤) hconn_hp1
    (by rw [grad_restrictCLM, hT, hhp1_grad])
  obtain ⟨c_hn1, hc_hn1, -⟩ := existsUnique_sub_eq_ofFun_const_of_grad_eq
    (restrictCLM T : 𝓓'(halfNeg1, ℝ)) (ofFun halfNeg1 angleBranch1 volume ⊤) hconn_hn1
    (by rw [grad_restrictCLM, hT, hhn1_grad])
  have hloc_hp0 : LocallyIntegrableOn angleBranch0 halfPos0 volume :=
    (contDiffOn_angleBranch0 fun _ hx ↦ ne_of_gt hx).continuousOn.locallyIntegrableOn
      halfPos0.isOpen.measurableSet
  have hloc_hn0 : LocallyIntegrableOn angleBranch0 halfNeg0 volume :=
    (contDiffOn_angleBranch0 fun _ hx ↦ ne_of_lt hx).continuousOn.locallyIntegrableOn
      halfNeg0.isOpen.measurableSet
  have hloc_hp1 : LocallyIntegrableOn angleBranch1 halfPos1 volume :=
    (contDiffOn_angleBranch1 fun _ hx ↦ ne_of_gt hx).continuousOn.locallyIntegrableOn
      halfPos1.isOpen.measurableSet
  have hloc_hn1 : LocallyIntegrableOn angleBranch1 halfNeg1 volume :=
    (contDiffOn_angleBranch1 fun _ hx ↦ ne_of_lt hx).continuousOn.locallyIntegrableOn
      halfNeg1.isOpen.measurableSet
  have hQ1 : c_hp1 - c_hp0 = Real.pi / 2 :=
    overlap_const_sub_eq volume hhp0_le hhp1_le
      ⟨e0 + e1, by simp [halfPos0, halfPos1, e0, e1]⟩ hloc_hp0 hloc_hp1 hc_hp0 hc_hp1
      fun x hx ↦ by
        have ht : 0 < x 0 / x 1 := div_pos hx.1 hx.2
        have hinv : (x 0 / x 1)⁻¹ = x 1 / x 0 := inv_div (x 0) (x 1)
        simp only [angleBranch0, angleBranch1, sub_neg_eq_add, ← hinv,
          Real.arctan_inv_of_pos ht]
        ring
  have hQ2 : c_hp1 - c_hn0 = -(Real.pi / 2) :=
    overlap_const_sub_eq volume hhn0_le hhp1_le
      ⟨-e0 + e1, by simp [halfNeg0, halfPos1, e0, e1]⟩ hloc_hn0 hloc_hp1 hc_hn0 hc_hp1
      fun x hx ↦ by
        have ht : x 0 / x 1 < 0 := div_neg_of_neg_of_pos hx.1 hx.2
        have hinv : (x 0 / x 1)⁻¹ = x 1 / x 0 := inv_div (x 0) (x 1)
        simp only [angleBranch0, angleBranch1, sub_neg_eq_add, ← hinv,
          Real.arctan_inv_of_neg ht]
        ring
  have hQ3 : c_hn1 - c_hn0 = Real.pi / 2 :=
    overlap_const_sub_eq volume hhn0_le hhn1_le
      ⟨-e0 - e1, by simp [halfNeg0, halfNeg1, e0, e1]⟩ hloc_hn0 hloc_hn1 hc_hn0 hc_hn1
      fun x hx ↦ by
        have ht : 0 < x 0 / x 1 := div_pos_of_neg_of_neg hx.1 hx.2
        have hinv : (x 0 / x 1)⁻¹ = x 1 / x 0 := inv_div (x 0) (x 1)
        simp only [angleBranch0, angleBranch1, sub_neg_eq_add, ← hinv,
          Real.arctan_inv_of_pos ht]
        ring
  have hQ4 : c_hn1 - c_hp0 = -(Real.pi / 2) :=
    overlap_const_sub_eq volume hhp0_le hhn1_le
      ⟨e0 - e1, by simp [halfPos0, halfNeg1, e0, e1]⟩ hloc_hp0 hloc_hn1 hc_hp0 hc_hn1
      fun x hx ↦ by
        have ht : x 0 / x 1 < 0 := div_neg_of_pos_of_neg hx.1 hx.2
        have hinv : (x 0 / x 1)⁻¹ = x 1 / x 0 := inv_div (x 0) (x 1)
        simp only [angleBranch0, angleBranch1, sub_neg_eq_add, ← hinv,
          Real.arctan_inv_of_neg ht]
        ring
  linarith [Real.pi_pos]

end PuncturedPlaneCounterexample

end

end Papers.arxiv_2204_08969
