module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tina Mai, Siu Wun Cheung, Jun Sur Richard
   Park, "Constraint Energy Minimizing Generalized Multiscale Finite Element Method for
   multi-continuum Richards equations", arXiv:2205.11294 (v1), https://arxiv.org/abs/2205.11294,
   DOI: https://doi.org/10.1016/j.jcp.2023.111915. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import TauCeti.Analysis.Sobolev.Poincare.W1p0
public import TauCeti.Analysis.Sobolev.RellichKondrachov

/-!
# Multi-Continuum Sobolev Spaces and Coefficient Families

This module formalizes the functional-analytic Sobolev and Lebesgue spaces, Rellich--Kondrachov
compactness, Frobenius weak-gradient norms, multi-continuum Poincaré inequalities, and uniform
hydraulic-conductivity and inter-continuum mass-transfer coefficient classes for coupled
$N$-continuum nonlinear Richards equations (`arXiv:2205.11294v1`, Section 2) under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2205_11294.RichardsSpace`, `Papers.arxiv_2205_11294.MultiContinuumSpace`,
  `Papers.arxiv_2205_11294.LocalContinuumSpace`, `Papers.arxiv_2205_11294.MultiContinuumL2`:
  canonical Sobolev and Lebesgue spaces $V = H^1_0(\Omega)$, $\mathbf{V} = [H^1_0(\Omega)]^N$,
  $\mathbf{V}(D) = [H^1(D)]^N$, and $[L^2(D)]^N$.
- `Papers.arxiv_2205_11294.multiContinuumValueL`,
  `Papers.arxiv_2205_11294.isCompactOperator_multiContinuumValueL`: coordinatewise value
  embedding $\mathbf{V} \to [L^2(\Omega)]^N$ and Rellich--Kondrachov compactness on bounded open
  domains.
- `Papers.arxiv_2205_11294.multiContinuumGradNormSq`,
  `Papers.arxiv_2205_11294.localContinuumGradNormSq`,
  `Papers.arxiv_2205_11294.norm_richardsSpace_sq`,
  `Papers.arxiv_2205_11294.norm_multiContinuumSpace_sq`,
  `Papers.arxiv_2205_11294.norm_multiContinuumValueL_le_of_subset_slab`,
  `Papers.arxiv_2205_11294.exists_poincare_const_of_isBounded`: Frobenius gradient norms, Hilbert
  graph norm identities, and multi-continuum Poincaré inequalities.
- `Papers.arxiv_2205_11294.IsConductivityFamily`,
  `Papers.arxiv_2205_11294.HasBoundedSpatialConductivityGrad`,
  `Papers.arxiv_2205_11294.IsExchangeFamily`, `Papers.arxiv_2205_11294.IsSymmetricExchange`:
  uniform coefficient bounds, spatial-gradient bounds, reciprocal exchange symmetry, and Nemytskii
  measurability/$L^\infty$ lemmas.

## Source correspondence

- `CEM_Multicontinuum_Richards_Eqs.tex` (`arXiv:2205.11294v1`),
  Section 2: spaces $V = H^1_0(\Omega)$ and $\mathbf{V} = V^N$, Frobenius
  gradient norm $\|\nabla\mathbf{v}\|_{\mathbb{L}^2(\Omega)}$, and uniform coefficient bounds
  `\eqref{Coercivity}` (lines 334--505).
-/

public section

noncomputable section

namespace Papers.arxiv_2205_11294

open Bornology MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

/-! ### Canonical Sobolev and Lebesgue spaces -/

section Spaces

variable {d N : ℕ} {Ω D : Opens (EuclideanSpace ℝ (Fin d))}

/-- Single-continuum homogeneous Dirichlet Sobolev space $V = H^1_0(\Omega) = W^{1,2}_0(\Omega)$
on an open domain $\Omega \subseteq \mathbb{R}^d$. -/
abbrev RichardsSpace (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Type :=
  TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2

/-- Coupled $N$-continuum homogeneous Dirichlet Sobolev space
$\mathbf{V} = V^N = [H^1_0(\Omega)]^N$ equipped with the Euclidean product norm. -/
abbrev MultiContinuumSpace (N : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Type :=
  PiLp 2 (fun _ : Fin N ↦ RichardsSpace Ω)

/-- Local $N$-continuum first-order Sobolev space $\mathbf{V}(D) = [H^1(D)]^N$ on an open
subdomain $D \subseteq \mathbb{R}^d$, equipped with the Euclidean product norm. -/
abbrev LocalContinuumSpace (N : ℕ) (D : Opens (EuclideanSpace ℝ (Fin d))) : Type :=
  PiLp 2 (fun _ : Fin N ↦ TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) D 2)

/-- Coupled $N$-continuum square-integrable space $[L^2(D)]^N$ on an open domain
$D \subseteq \mathbb{R}^d$, equipped with the Euclidean product norm. -/
abbrev MultiContinuumL2 (N : ℕ) (D : Opens (EuclideanSpace ℝ (Fin d))) : Type :=
  PiLp 2 (fun _ : Fin N ↦ Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict D))

private def richardsCoordL (N : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) (i : Fin N) :
    MultiContinuumSpace N Ω →L[ℝ] RichardsSpace Ω :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ v i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun v ↦ by rw [one_mul]; exact PiLp.norm_apply_le v i

@[simp]
private theorem richardsCoordL_apply (N : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (i : Fin N) (v : MultiContinuumSpace N Ω) :
    richardsCoordL N Ω i v = v i := rfl

/-- Continuous linear coordinatewise value inclusion $\mathbf{V} \to [L^2(\Omega)]^N$ applying
`TauCeti.W1p0.valueL` on each continuum component. -/
def multiContinuumValueL (N : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    MultiContinuumSpace N Ω →L[ℝ] MultiContinuumL2 N Ω :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 (fun i ↦ TauCeti.W1p0.valueL (v i))
      map_add' := fun u v ↦ PiLp.ext fun i ↦ map_add TauCeti.W1p0.valueL (u i) (v i)
      map_smul' := fun c u ↦ PiLp.ext fun i ↦ map_smul TauCeti.W1p0.valueL c (u i) }
    1 fun v ↦ le_of_sq_le_sq (by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [PiLp.norm_sq_eq_of_L2, one_mul, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [WithLp.ofLp_toLp, TauCeti.W1p0.valueL_apply]
      exact (TauCeti.W1p.norm_value_le (v i).1).trans_eq (Submodule.norm_coe _))
      (mul_nonneg zero_le_one (norm_nonneg v))

/-- Definitional unfolding of `multiContinuumValueL` on a multi-continuum element `v`. -/
theorem multiContinuumValueL_def (N : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (v : MultiContinuumSpace N Ω) :
    multiContinuumValueL N Ω v = WithLp.toLp 2 (fun i ↦ TauCeti.W1p0.valueL (v i)) := by rfl

/-- Coordinatewise evaluation of `multiContinuumValueL`. -/
@[simp, grind =]
theorem multiContinuumValueL_apply (v : MultiContinuumSpace N Ω) (i : Fin N) :
    multiContinuumValueL N Ω v i =
      TauCeti.W1p.value ((v i : RichardsSpace Ω) : TauCeti.W1p volume Ω 2) := by
  simp [multiContinuumValueL_def]

/-- Coordinate evaluation of `multiContinuumValueL` written via `TauCeti.W1p0.valueL`. -/
theorem multiContinuumValueL_apply_eq_valueL (v : MultiContinuumSpace N Ω) (i : Fin N) :
    multiContinuumValueL N Ω v i = TauCeti.W1p0.valueL (v i) := by simp

private def multiContinuumL2SingleL (i : Fin N) :
    Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) →L[ℝ]
      MultiContinuumL2 N Ω :=
  let E := Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω)
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ E)).symm : (Fin N → E) →L[ℝ] _).comp
    (ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ E) i)

/-- Rellich--Kondrachov compactness for `multiContinuumValueL N Ω` on bounded open domains. -/
theorem isCompactOperator_multiContinuumValueL
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    IsCompactOperator (multiContinuumValueL N Ω) := by
  have hsum : (multiContinuumValueL N Ω : MultiContinuumSpace N Ω → MultiContinuumL2 N Ω) =
      ∑ i : Fin N, fun v ↦ multiContinuumL2SingleL i (TauCeti.W1p0.valueL
        (richardsCoordL N Ω i v)) := by
    ext v j; delta multiContinuumL2SingleL; simp [Finset.sum_apply, Pi.single_apply]
  rw [hsum]
  refine Finset.sum_induction _ IsCompactOperator (fun _ _ hf hg ↦ hf.add hg)
    isCompactOperator_zero fun i _ ↦ ?_
  exact ((TauCeti.W1p0.isCompactOperator_valueL (mu := volume) (Omega := Ω) (p := 2) (by simp) hΩ
    ).comp_clm (richardsCoordL N Ω i)).clm_comp (multiContinuumL2SingleL i)

/-- Squared $L^2(\Omega)$ Frobenius norm $\sum_{i=1}^N \|\nabla v_i\|_{L^2(\Omega)}^2$ of the
spatial weak gradient of a multi-continuum field $v \in \mathbf{V}$. -/
def multiContinuumGradNormSq (v : MultiContinuumSpace N Ω) : ℝ :=
  ∑ i : Fin N, ‖TauCeti.W1p.gradient (v i).1‖ ^ 2

/-- Definitional unfolding of `multiContinuumGradNormSq`. -/
theorem multiContinuumGradNormSq_def (v : MultiContinuumSpace N Ω) :
    multiContinuumGradNormSq v = ∑ i : Fin N,
      ‖TauCeti.W1p.gradient ((v i : RichardsSpace Ω) : TauCeti.W1p volume Ω 2)‖ ^ 2 := by rfl

/-- The squared Frobenius gradient norm of zero vanishes. -/
@[simp, grind =]
theorem multiContinuumGradNormSq_zero :
    multiContinuumGradNormSq (0 : MultiContinuumSpace N Ω) = 0 := by
  have h0 : TauCeti.W1p.gradient
      (0 : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2) = 0 := by
    rw [← TauCeti.W1p.gradientL_apply, map_zero]
  simp [multiContinuumGradNormSq_def, h0]

/-- Nonnegativity of `multiContinuumGradNormSq`. -/
theorem multiContinuumGradNormSq_nonneg (v : MultiContinuumSpace N Ω) :
    0 ≤ multiContinuumGradNormSq v := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Squared $L^2(D)$ Frobenius norm $\sum_{i=1}^N \|\nabla v_i\|_{L^2(D)}^2$ of the spatial weak
gradient of a local multi-continuum field $v \in \mathbf{V}(D)$. -/
def localContinuumGradNormSq (v : LocalContinuumSpace N D) : ℝ :=
  ∑ i : Fin N, ‖TauCeti.W1p.gradient (v i)‖ ^ 2

/-- Definitional unfolding of `localContinuumGradNormSq`. -/
theorem localContinuumGradNormSq_def (v : LocalContinuumSpace N D) :
    localContinuumGradNormSq v = ∑ i : Fin N, ‖TauCeti.W1p.gradient (v i)‖ ^ 2 := by rfl

/-- The local squared Frobenius gradient norm of zero vanishes. -/
@[simp, grind =]
theorem localContinuumGradNormSq_zero :
    localContinuumGradNormSq (0 : LocalContinuumSpace N D) = 0 := by
  have h0 : TauCeti.W1p.gradient
      (0 : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) D 2) = 0 := by
    rw [← TauCeti.W1p.gradientL_apply, map_zero]
  simp [localContinuumGradNormSq_def, h0]

/-- Nonnegativity of `localContinuumGradNormSq`. -/
theorem localContinuumGradNormSq_nonneg (v : LocalContinuumSpace N D) :
    0 ≤ localContinuumGradNormSq v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Pointwise Frobenius norm integral representation of `localContinuumGradNormSq` on $D$. -/
theorem localContinuumGradNormSq_eq_sum_integral (v : LocalContinuumSpace N D) :
    localContinuumGradNormSq v = ∑ i : Fin N, ∫ x in D, ‖TauCeti.W1p.gradient (v i) x‖ ^ 2 := by
  rw [localContinuumGradNormSq_def]
  exact Finset.sum_congr rfl fun i _ ↦
    (TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq (v i)).symm

/-- Single-continuum Hilbert graph norm identity
$\|v\|_V^2 = \|v\|_{L^2(\Omega)}^2 + \|\nabla v\|_{L^2(\Omega)}^2$ on `RichardsSpace Ω`. -/
theorem norm_richardsSpace_sq (v : RichardsSpace Ω) :
    ‖v‖ ^ 2 =
      ‖TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)‖ ^ 2 +
        ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)‖ ^ 2 :=
  TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq v.1

/-- Multi-continuum Hilbert graph norm identity
$\|\mathbf{v}\|_{\mathbf{V}}^2 = \|\mathbf{v}\|_{[L^2(\Omega)]^N}^2
+ \|\nabla\mathbf{v}\|_{\mathbb{L}^2(\Omega)}^2$ on `MultiContinuumSpace N Ω`. -/
theorem norm_multiContinuumSpace_sq (v : MultiContinuumSpace N Ω) :
    ‖v‖ ^ 2 = ‖multiContinuumValueL N Ω v‖ ^ 2 + multiContinuumGradNormSq v := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, multiContinuumGradNormSq_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [multiContinuumValueL_apply, norm_richardsSpace_sq]

/-- Contractivity of the multi-continuum value embedding:
$\|\mathbf{v}\|_{[L^2(\Omega)]^N} \le \|\mathbf{v}\|_{\mathbf{V}}$. -/
theorem norm_multiContinuumValueL_le (v : MultiContinuumSpace N Ω) :
    ‖multiContinuumValueL N Ω v‖ ≤ ‖v‖ := by
  have hsq : ‖multiContinuumValueL N Ω v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    linarith [norm_multiContinuumSpace_sq v, multiContinuumGradNormSq_nonneg v]
  nlinarith [norm_nonneg (multiContinuumValueL N Ω v), norm_nonneg v]

/-- Pointwise Frobenius norm integral representation of `multiContinuumGradNormSq`. -/
theorem multiContinuumGradNormSq_eq_sum_integral (v : MultiContinuumSpace N Ω) :
    multiContinuumGradNormSq v =
      ∑ i : Fin N, ∫ x in Ω,
        ‖TauCeti.W1p.gradient ((v i : RichardsSpace Ω) : TauCeti.W1p volume Ω 2) x‖ ^ 2 := by
  rw [multiContinuumGradNormSq_def]
  exact Finset.sum_congr rfl fun i _ ↦
    (TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq (v i).1).symm

/-- Squared multi-continuum Poincaré inequality on a slab: if $\Omega \subseteq \mathbb{R}^d$ lies
in $\{x \mid x_r \in [a, b]\}$ with $a \le b$, then
$\|\mathbf{v}\|_{[L^2(\Omega)]^N}^2 \le (b - a)^2 \|\nabla \mathbf{v}\|_{L^2}^2$. -/
theorem norm_multiContinuumValueL_sq_le_of_subset_slab {r : Fin d} {a b : ℝ} (hab : a ≤ b)
    (hΩ : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), x r ∈ Icc a b)
    (v : MultiContinuumSpace N Ω) :
    ‖multiContinuumValueL N Ω v‖ ^ 2 ≤ (b - a) ^ 2 * multiContinuumGradNormSq v := by
  cases d with
  | zero => exact r.elim0
  | succ n =>
    rw [PiLp.norm_sq_eq_of_L2, multiContinuumGradNormSq_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [multiContinuumValueL_apply]
    have hi : ‖TauCeti.W1p.value (v i).1‖ ≤ (b - a) * ‖TauCeti.W1p.gradient (v i).1‖ :=
      TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_slab hΩ (v i).2
    have hnonneg : 0 ≤ (b - a) * ‖TauCeti.W1p.gradient (v i).1‖ :=
      mul_nonneg (sub_nonneg.mpr hab) (norm_nonneg _)
    nlinarith [mul_self_le_mul_self (norm_nonneg _) hi, hnonneg]

/-- Multi-continuum Poincaré inequality on a slab: if $\Omega \subseteq \mathbb{R}^d$ lies in
$\{x \mid x_r \in [a, b]\}$ with $a \le b$, then both the linear and squared slab Poincaré
estimates hold for every $\mathbf{v} \in \mathbf{V}$. -/
theorem norm_multiContinuumValueL_le_of_subset_slab {r : Fin d} {a b : ℝ} (hab : a ≤ b)
    (hΩ : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), x r ∈ Icc a b)
    (v : MultiContinuumSpace N Ω) :
    ‖multiContinuumValueL N Ω v‖ ≤ (b - a) * Real.sqrt (multiContinuumGradNormSq v) ∧
      ‖multiContinuumValueL N Ω v‖ ^ 2 ≤ (b - a) ^ 2 * multiContinuumGradNormSq v := by
  have hsq := norm_multiContinuumValueL_sq_le_of_subset_slab hab hΩ v
  refine ⟨?_, hsq⟩
  have hrhs_nonneg : 0 ≤ (b - a) * Real.sqrt (multiContinuumGradNormSq v) :=
    mul_nonneg (sub_nonneg.mpr hab) (Real.sqrt_nonneg _)
  have hrhs_sq : ((b - a) * Real.sqrt (multiContinuumGradNormSq v)) ^ 2 =
      (b - a) ^ 2 * multiContinuumGradNormSq v := by
    rw [mul_pow, Real.sq_sqrt (multiContinuumGradNormSq_nonneg v)]
  nlinarith [hsq, hrhs_sq, norm_nonneg (multiContinuumValueL N Ω v), hrhs_nonneg]

/-- Bounded-domain multi-continuum Poincaré inequality: for $d > 0$ and any bounded open domain
$\Omega \subseteq \mathbb{R}^d$, there exists $C_P > 0$ controlling the $[L^2(\Omega)]^N$ norm by
the Frobenius weak gradient norm on $\mathbf{V}$. -/
theorem exists_poincare_const_of_isBounded (hd : 0 < d)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C_P : ℝ, 0 < C_P ∧ ∀ v : MultiContinuumSpace N Ω,
      ‖multiContinuumValueL N Ω v‖ ≤ C_P * Real.sqrt (multiContinuumGradNormSq v) ∧
        ‖multiContinuumValueL N Ω v‖ ^ 2 ≤ C_P ^ 2 * multiContinuumGradNormSq v := by
  obtain ⟨R, hR, hball⟩ := hΩ.subset_ball_lt 0 0
  let r0 : Fin d := ⟨0, hd⟩
  have hslab : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), x r0 ∈ Icc (-R) R := fun x hx ↦ by
    have hxR : ‖x r0‖ ≤ R := (PiLp.norm_apply_le x r0).trans
      (by simpa [dist_zero_right] using (Metric.mem_ball.mp (hball hx)).le)
    rw [Real.norm_eq_abs] at hxR; exact abs_le.mp hxR
  refine ⟨2 * R, by linarith, fun v ↦ ?_⟩
  have hwidth : R - (-R) = 2 * R := by ring
  simpa [hwidth] using norm_multiContinuumValueL_le_of_subset_slab (by linarith) hslab v

end Spaces

/-! ### Uniform coefficient bounds and Nemytskii measurability -/

section Coefficients

variable {d N : ℕ}

/-- Uniform measurability and positive bounds
$0 < \underline{\varkappa} \le \varkappa_i(x, s) \le \overline{\varkappa}$ for hydraulic
conductivities. -/
def IsConductivityFamily (κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (κ_min κ_max : ℝ) : Prop :=
  0 < κ_min ∧ (∀ i, Measurable (Function.uncurry (κ i))) ∧
    ∀ i x s, κ_min ≤ κ i x s ∧ κ i x s ≤ κ_max

/-- Definitional characterization of `IsConductivityFamily`. -/
@[grind =]
theorem isConductivityFamily_iff {κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {κ_min κ_max : ℝ} : IsConductivityFamily κ κ_min κ_max ↔
      0 < κ_min ∧ (∀ i, Measurable (Function.uncurry (κ i))) ∧
        ∀ i x s, κ_min ≤ κ i x s ∧ κ i x s ≤ κ_max := by rfl

/-- Spatial differentiability and uniform Fréchet-derivative bound
$\|\nabla_x \varkappa_i(x, s)\| \le \overline{\varkappa}$ for hydraulic conductivities. -/
def HasBoundedSpatialConductivityGrad (κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (κ_max : ℝ) : Prop :=
  ∀ i x s, DifferentiableAt ℝ (fun y ↦ κ i y s) x ∧ ‖fderiv ℝ (fun y ↦ κ i y s) x‖ ≤ κ_max

/-- Definitional characterization of `HasBoundedSpatialConductivityGrad`. -/
@[grind =]
theorem hasBoundedSpatialConductivityGrad_iff
    {κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_max : ℝ} :
    HasBoundedSpatialConductivityGrad κ κ_max ↔
      ∀ i x s, DifferentiableAt ℝ (fun y ↦ κ i y s) x ∧ ‖fderiv ℝ (fun y ↦ κ i y s) x‖ ≤ κ_max := by
  rfl

/-- Uniform measurability and positive bounds
$0 < \underline{\beta} \le Q_{il}(x, s_1, s_2) \le \overline{\beta}$ for mass-transfer
coefficients. -/
def IsExchangeFamily (Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (β_min β_max : ℝ) : Prop :=
  0 < β_min ∧
    (∀ i l, Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ × ℝ ↦ Q i l p.1 p.2.1 p.2.2)) ∧
    ∀ i l x s₁ s₂, β_min ≤ Q i l x s₁ s₂ ∧ Q i l x s₁ s₂ ≤ β_max

/-- Definitional characterization of `IsExchangeFamily`. -/
@[grind =]
theorem isExchangeFamily_iff {Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ}
    {β_min β_max : ℝ} : IsExchangeFamily Q β_min β_max ↔ 0 < β_min ∧
      (∀ i l, Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ × ℝ ↦ Q i l p.1 p.2.1 p.2.2)) ∧
      ∀ i l x s₁ s₂, β_min ≤ Q i l x s₁ s₂ ∧ Q i l x s₁ s₂ ≤ β_max := by rfl

/-- Reciprocal pairwise symmetry $Q_{il}(x, s_1, s_2) = Q_{li}(x, s_2, s_1)$ of mass-transfer
exchange coefficients across continua. -/
def IsSymmetricExchange (Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ) : Prop :=
  ∀ i l x s₁ s₂, Q i l x s₁ s₂ = Q l i x s₂ s₁

/-- Definitional characterization of `IsSymmetricExchange`. -/
@[grind =]
theorem isSymmetricExchange_iff {Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} :
    IsSymmetricExchange Q ↔ ∀ i l x s₁ s₂, Q i l x s₁ s₂ = Q l i x s₂ s₁ := by rfl

section ConductivityHelpers

variable {κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min κ_max : ℝ}

/-- Strict positivity $0 < \underline{\varkappa}$ extracted from `IsConductivityFamily`. -/
theorem IsConductivityFamily.pos (hκ : IsConductivityFamily κ κ_min κ_max) : 0 < κ_min :=
  (isConductivityFamily_iff.mp hκ).1

/-- Joint measurability of `Function.uncurry (κ i)` extracted from `IsConductivityFamily`. -/
theorem IsConductivityFamily.measurable_uncurry (hκ : IsConductivityFamily κ κ_min κ_max)
    (i : Fin N) : Measurable (Function.uncurry (κ i)) :=
  (isConductivityFamily_iff.mp hκ).2.1 i

/-- Pointwise lower and upper bounds $\underline{\varkappa} \le \varkappa_i(x, s) \le
\overline{\varkappa}$ extracted from `IsConductivityFamily`. -/
theorem IsConductivityFamily.bounds (hκ : IsConductivityFamily κ κ_min κ_max)
    (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    κ_min ≤ κ i x s ∧ κ i x s ≤ κ_max :=
  (isConductivityFamily_iff.mp hκ).2.2 i x s

/-- Pointwise norm bound $\|\varkappa_i(x, s)\| \le \overline{\varkappa}$. -/
theorem IsConductivityFamily.norm_apply_le (hκ : IsConductivityFamily κ κ_min κ_max)
    (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : ℝ) : ‖κ i x s‖ ≤ κ_max := by
  rw [Real.norm_eq_abs, abs_of_nonneg (hκ.pos.le.trans (hκ.bounds i x s).1)]
  exact (hκ.bounds i x s).2

/-- Composing a conductivity family with an a.e. strongly measurable scalar field is a.e. strongly
measurable. -/
theorem IsConductivityFamily.aestronglyMeasurable_comp (hκ : IsConductivityFamily κ κ_min κ_max)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (i : Fin N)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : AEStronglyMeasurable w μ) :
    AEStronglyMeasurable (fun x ↦ κ i x (w x)) μ :=
  ((hκ.measurable_uncurry i).comp_aemeasurable
    (aemeasurable_id.prodMk hw.aemeasurable)).aestronglyMeasurable

/-- Composing a conductivity family with an a.e. strongly measurable scalar field lies in
$L^\infty(\mu)$. -/
theorem IsConductivityFamily.memLp_top_comp (hκ : IsConductivityFamily κ κ_min κ_max)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (i : Fin N)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : AEStronglyMeasurable w μ) :
    MemLp (fun x ↦ κ i x (w x)) ⊤ μ :=
  memLp_top_of_bound (hκ.aestronglyMeasurable_comp i hw) κ_max
    (Filter.Eventually.of_forall fun x ↦ hκ.norm_apply_le i x (w x))

/-- Composing a conductivity family with `TauCeti.W1p.value` lies in $L^\infty(D)$. -/
theorem IsConductivityFamily.memLp_top_value (hκ : IsConductivityFamily κ κ_min κ_max)
    {D : Opens (EuclideanSpace ℝ (Fin d))} (i : Fin N)
    (u : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) D 2) :
    MemLp (fun x ↦ κ i x (TauCeti.W1p.value u x)) ⊤
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict D) :=
  hκ.memLp_top_comp i (Lp.aestronglyMeasurable (TauCeti.W1p.value u))

end ConductivityHelpers

section ExchangeHelpers

variable {Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {β_min β_max : ℝ}

/-- Strict positivity $0 < \underline{\beta}$ extracted from `IsExchangeFamily`. -/
theorem IsExchangeFamily.pos (hQ : IsExchangeFamily Q β_min β_max) : 0 < β_min :=
  (isExchangeFamily_iff.mp hQ).1

/-- Joint measurability of `Q i l` extracted from `IsExchangeFamily`. -/
theorem IsExchangeFamily.measurable_uncurry (hQ : IsExchangeFamily Q β_min β_max)
    (i l : Fin N) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ × ℝ ↦ Q i l p.1 p.2.1 p.2.2) :=
  (isExchangeFamily_iff.mp hQ).2.1 i l

/-- Pointwise lower and upper bounds $\underline{\beta} \le Q_{il}(x, s_1, s_2) \le
\overline{\beta}$ extracted from `IsExchangeFamily`. -/
theorem IsExchangeFamily.bounds (hQ : IsExchangeFamily Q β_min β_max)
    (i l : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s₁ s₂ : ℝ) :
    β_min ≤ Q i l x s₁ s₂ ∧ Q i l x s₁ s₂ ≤ β_max :=
  (isExchangeFamily_iff.mp hQ).2.2 i l x s₁ s₂

/-- Pointwise norm bound $\|Q_{il}(x, s_1, s_2)\| \le \overline{\beta}$. -/
theorem IsExchangeFamily.norm_apply_le (hQ : IsExchangeFamily Q β_min β_max)
    (i l : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s₁ s₂ : ℝ) : ‖Q i l x s₁ s₂‖ ≤ β_max := by
  rw [Real.norm_eq_abs, abs_of_nonneg (hQ.pos.le.trans (hQ.bounds i l x s₁ s₂).1)]
  exact (hQ.bounds i l x s₁ s₂).2

/-- Composing an exchange family with two a.e. strongly measurable scalar fields is a.e. strongly
measurable. -/
theorem IsExchangeFamily.aestronglyMeasurable_comp (hQ : IsExchangeFamily Q β_min β_max)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (i l : Fin N)
    {w₁ w₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw₁ : AEStronglyMeasurable w₁ μ) (hw₂ : AEStronglyMeasurable w₂ μ) :
    AEStronglyMeasurable (fun x ↦ Q i l x (w₁ x) (w₂ x)) μ :=
  ((hQ.measurable_uncurry i l).comp_aemeasurable
    (aemeasurable_id.prodMk (hw₁.aemeasurable.prodMk hw₂.aemeasurable))).aestronglyMeasurable

/-- Composing an exchange family with two a.e. strongly measurable scalar fields lies in
$L^\infty(\mu)$. -/
theorem IsExchangeFamily.memLp_top_comp (hQ : IsExchangeFamily Q β_min β_max)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (i l : Fin N)
    {w₁ w₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw₁ : AEStronglyMeasurable w₁ μ) (hw₂ : AEStronglyMeasurable w₂ μ) :
    MemLp (fun x ↦ Q i l x (w₁ x) (w₂ x)) ⊤ μ :=
  memLp_top_of_bound (hQ.aestronglyMeasurable_comp i l hw₁ hw₂) β_max
    (Filter.Eventually.of_forall fun x ↦ hQ.norm_apply_le i l x (w₁ x) (w₂ x))

/-- Composing an exchange family with `TauCeti.W1p.value` on two Sobolev functions lies in
$L^\infty(D)$. -/
theorem IsExchangeFamily.memLp_top_value (hQ : IsExchangeFamily Q β_min β_max)
    {D : Opens (EuclideanSpace ℝ (Fin d))} (i l : Fin N)
    (u₁ u₂ : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) D 2) :
    MemLp (fun x ↦ Q i l x (TauCeti.W1p.value u₁ x) (TauCeti.W1p.value u₂ x)) ⊤
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict D) :=
  hQ.memLp_top_comp i l (Lp.aestronglyMeasurable (TauCeti.W1p.value u₁))
    (Lp.aestronglyMeasurable (TauCeti.W1p.value u₂))

end ExchangeHelpers

end Coefficients

end Papers.arxiv_2205_11294
