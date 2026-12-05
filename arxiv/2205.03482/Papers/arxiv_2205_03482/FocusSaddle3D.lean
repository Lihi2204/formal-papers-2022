module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael I. Tribelsky, Boris Y. Rubinstein,
   "Nature of the Poynting Vector Field Singularities in Resonant Light Scattering by
   Nanoparticles", arXiv:2205.03482 (v1), https://arxiv.org/abs/2205.03482, DOI:
   https://doi.org/10.3390/nano12111878. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03482.StreamlinesAnd3D

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Three-Dimensional Focus-Saddle Classification and Geometric-Poincaré Equivalence

This module formalizes the topological classification of three-dimensional invariant-plane Poynting
singularities (saddles, node-saddles, and focus-saddles with opposite transversal stability and
twice-modulus transversal index) and proves the equivalence between the geometric and Poincaré
singularity criteria across generic linear singularities for `arXiv:2205.03482v1`
(M. I. Tribelsky and B. Y. Rubinstein, *Nanomaterials* 2022, 12(11), 1878).

## Main declarations

* `isPlanarSaddle_inPlaneSubmatrix_iff`, `isPlanarNode_inPlaneSubmatrix_iff`,
  `classification3D_discriminant_pos`: positive-discriminant 3D saddle and node-saddle
  classification with opposite transversal eigenvalue sign.
* `focusSaddle3D_of_discriminant_neg`, `det_ne_zero_iff_gamma3D_ne_zero_of_discriminant_neg`,
  `focusSaddle3D_of_discriminant_neg_of_det_ne_zero`: negative in-plane discriminant focus-saddle
  theorem, non-degenerate center exclusion in 3D, and $|J_{11}| = 2|\gamma|$.
* `isPoincareSingularity3D_of_isGeometricSingularity3D`,
  `isGeometricSingularity3D_of_eigenpair_opposite_rays`,
  `isGeometricSingularity3D_of_planarFocus`, `isGeometricSingularity3D_of_planarCenter`,
  `isGeometricSingularity3D_iff_isPoincareSingularity3D_affine`: equivalence of geometric and
  Poincaré singularity criteria.

## Source correspondence

- `nanomaterials.tex`:
  - Sec. 3.1 (lines 243–248) & Sec. 4 Bullet 6 (line 352): `isPlanarSaddle_inPlaneSubmatrix_iff`,
    `isPlanarNode_inPlaneSubmatrix_iff`, `classification3D_discriminant_pos`,
    `focusSaddle3D_of_discriminant_neg`, `det_ne_zero_iff_gamma3D_ne_zero_of_discriminant_neg`,
    `focusSaddle3D_of_discriminant_neg_of_det_ne_zero`.
  - Sec. 3.1 (lines 186–205) & Sec. 4 Bullet 1 (line 347):
    `isPoincareSingularity3D_of_isGeometricSingularity3D`,
    `isGeometricSingularity3D_of_eigenpair_opposite_rays`,
    `isGeometricSingularity3D_of_planarFocus`, `isGeometricSingularity3D_of_planarCenter`,
    `isGeometricSingularity3D_iff_isPoincareSingularity3D_affine`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_03482

open Complex Filter Matrix MeasureTheory Metric Polynomial Set
open scoped Topology

/-! ### 1. 3D Saddle, Node-Saddle, and Focus-Saddle Topological Classification -/

private lemma det_inPlaneSubmatrix_eq (J : Matrix (Fin 3) (Fin 3) ℝ) :
    (inPlaneSubmatrix J).det = (gamma3D J) ^ 2 - inPlaneDiscriminant3D J / 4 := by
  rw [Matrix.det_fin_two, inPlaneSubmatrix_zero_zero, inPlaneSubmatrix_zero_one,
    inPlaneSubmatrix_one_zero, inPlaneSubmatrix_one_one, gamma3D_apply,
    inPlaneDiscriminant3D_apply]
  ring

private lemma planarDiscriminant_inPlaneSubmatrix_eq (J : Matrix (Fin 3) (Fin 3) ℝ) :
    planarDiscriminant (inPlaneSubmatrix J) = inPlaneDiscriminant3D J := by
  rw [planarDiscriminant_apply, inPlaneSubmatrix_zero_zero, inPlaneSubmatrix_zero_one,
    inPlaneSubmatrix_one_zero, inPlaneSubmatrix_one_one, inPlaneDiscriminant3D_apply]

/-- For positive in-plane discriminant, the $(x, z)$ Jacobian block is a planar saddle if and only
if $|\gamma| < \alpha$, in which case the two in-plane eigenvalues $\gamma \pm \alpha$ have
strictly opposite signs. -/
theorem isPlanarSaddle_inPlaneSubmatrix_iff {J : Matrix (Fin 3) (Fin 3) ℝ}
    (hΔ : 0 < inPlaneDiscriminant3D J) :
    (|gamma3D J| < alpha3DReal J ↔ IsPlanarSaddle (inPlaneSubmatrix J)) ∧
      (|gamma3D J| < alpha3DReal J →
        gamma3D J - alpha3DReal J < 0 ∧ 0 < gamma3D J + alpha3DReal J) := by
  have hαpos : 0 < alpha3DReal J := by
    rw [alpha3DReal_apply]; exact half_pos (Real.sqrt_pos.mpr hΔ)
  have hαsq : (alpha3DReal J) ^ 2 = inPlaneDiscriminant3D J / 4 := by
    rw [alpha3DReal_apply, div_pow, Real.sq_sqrt hΔ.le]; ring
  rw [isPlanarSaddle_iff, det_inPlaneSubmatrix_eq, ← hαsq]
  constructor
  · rw [← sq_lt_sq₀ (abs_nonneg _) hαpos.le, sq_abs]
    constructor <;> intro h <;> linarith
  · intro h; rw [abs_lt] at h; exact ⟨by linarith, by linarith⟩

/-- For positive in-plane discriminant, the $(x, z)$ Jacobian block is a planar node if and only if
$\alpha < |\gamma|$. -/
theorem isPlanarNode_inPlaneSubmatrix_iff {J : Matrix (Fin 3) (Fin 3) ℝ}
    (hΔ : 0 < inPlaneDiscriminant3D J) :
    alpha3DReal J < |gamma3D J| ↔ IsPlanarNode (inPlaneSubmatrix J) := by
  have hαpos : 0 < alpha3DReal J := by
    rw [alpha3DReal_apply]; exact half_pos (Real.sqrt_pos.mpr hΔ)
  have hαsq : (alpha3DReal J) ^ 2 = inPlaneDiscriminant3D J / 4 := by
    rw [alpha3DReal_apply, div_pow, Real.sq_sqrt hΔ.le]; ring
  rw [isPlanarNode_iff, det_inPlaneSubmatrix_eq, planarDiscriminant_inPlaneSubmatrix_eq, ← hαsq,
    ← sq_lt_sq₀ hαpos.le (abs_nonneg _), sq_abs]
  exact ⟨fun h ↦ ⟨by linarith, hΔ⟩, fun ⟨h, _⟩ ↦ by linarith⟩

/-- Complete positive-discriminant classification for a trace-free 3D Jacobian with invariant plane
$y = 0$: all three characteristic roots are real; $|\gamma| < \alpha$ characterizes an in-plane
saddle with $\gamma - \alpha < 0 < \gamma + \alpha$; and $\alpha < |\gamma|$ characterizes an
in-plane node whose transversal eigenvalue $\kappa_1 = J_{11} = -2\gamma$ has strictly opposite
sign to both in-plane eigenvalues $\kappa_{2,3} = \gamma \pm \alpha$. -/
theorem classification3D_discriminant_pos {J : Matrix (Fin 3) (Fin 3) ℝ}
    (h10 : J 1 0 = 0) (h12 : J 1 2 = 0) (htr : J.trace = 0)
    (hΔ : 0 < inPlaneDiscriminant3D J) :
    (∀ κ : ℂ, (J.map Complex.ofReal).charpoly.eval κ = 0 → κ.im = 0) ∧
      ((|gamma3D J| < alpha3DReal J ↔ IsPlanarSaddle (inPlaneSubmatrix J)) ∧
        (|gamma3D J| < alpha3DReal J →
          gamma3D J - alpha3DReal J < 0 ∧ 0 < gamma3D J + alpha3DReal J)) ∧
      ((alpha3DReal J < |gamma3D J| ↔ IsPlanarNode (inPlaneSubmatrix J)) ∧
        (alpha3DReal J < |gamma3D J| →
          J 1 1 * (gamma3D J + alpha3DReal J) < 0 ∧
            J 1 1 * (gamma3D J - alpha3DReal J) < 0)) := by
  obtain ⟨_, _, hJ11⟩ := gamma3D_eq_neg_half_syy htr
  have hαpos : 0 < alpha3DReal J := by
    rw [alpha3DReal_apply]; exact half_pos (Real.sqrt_pos.mpr hΔ)
  refine ⟨?_, isPlanarSaddle_inPlaneSubmatrix_iff hΔ, isPlanarNode_inPlaneSubmatrix_iff hΔ, ?_⟩
  · intro κ hκ
    rw [charpoly_eval_jacobian3D_iff h10 h12 htr, alpha3DComplex_eq_real hΔ.le] at hκ
    rcases hκ with rfl | rfl | rfl <;> simp
  · intro hnode
    rw [lt_abs] at hnode; rw [hJ11]
    rcases hnode with hγpos | hγneg
    · exact ⟨mul_neg_of_neg_of_pos (by linarith) (by linarith),
        mul_neg_of_neg_of_pos (by linarith) (by linarith)⟩
    · exact ⟨mul_neg_of_pos_of_neg (by linarith) (by linarith),
        mul_neg_of_pos_of_neg (by linarith) (by linarith)⟩

/-- Focus-saddle theorem for negative in-plane discriminant: any trace-free 3D Jacobian with
invariant plane $y = 0$, negative in-plane discriminant, and nonzero in-plane index $\gamma \neq 0$
is a 3D focus-saddle (`IsFocusSaddle3D J`), with complex conjugate in-plane eigenvalues of real
part $\gamma$ and nonzero imaginary part, opposite stability between the in-plane focus and the
transversal $y$-direction, and transversal index modulus $|J_{11}| = 2|\gamma|$. -/
theorem focusSaddle3D_of_discriminant_neg {J : Matrix (Fin 3) (Fin 3) ℝ}
    (h10 : J 1 0 = 0) (h12 : J 1 2 = 0) (htr : J.trace = 0)
    (hΔ : inPlaneDiscriminant3D J < 0) (hγ : gamma3D J ≠ 0) :
    IsFocusSaddle3D J ∧
      ((gamma3D J : ℂ) + alpha3DComplex J).im ≠ 0 ∧
      ((gamma3D J : ℂ) + alpha3DComplex J).re = gamma3D J ∧
      (gamma3D J < 0 ↔ 0 < J 1 1) ∧
      (0 < gamma3D J ↔ J 1 1 < 0) ∧
      |J 1 1| = 2 * |gamma3D J| := by
  obtain ⟨_, _, hJ11⟩ := gamma3D_eq_neg_half_syy htr
  have hfocus : IsPlanarFocus (inPlaneSubmatrix J) := by
    rw [isPlanarFocus_iff, planarDiscriminant_inPlaneSubmatrix_eq]
    have htr2 : (inPlaneSubmatrix J).trace = 2 * gamma3D J := by
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, inPlaneSubmatrix_zero_zero,
        inPlaneSubmatrix_one_one, gamma3D_apply]; ring
    exact ⟨by rw [htr2]; exact mul_ne_zero two_ne_zero hγ, hΔ⟩
  have hprod : J 1 1 * gamma3D J < 0 := by
    rw [hJ11]; nlinarith [sq_pos_of_ne_zero hγ]
  have hωpos : 0 < Real.sqrt (-inPlaneDiscriminant3D J) / 2 :=
    half_pos (Real.sqrt_pos.mpr (neg_pos.mpr hΔ))
  refine ⟨isFocusSaddle3D_iff.mpr ⟨h10, h12, hfocus, hprod⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [alpha3DComplex_eq_I_mul hΔ]; simpa using hωpos.ne'
  · rw [alpha3DComplex_eq_I_mul hΔ]; simp
  · rw [hJ11]; constructor <;> intro h <;> linarith
  · rw [hJ11]; constructor <;> intro h <;> linarith
  · rw [hJ11, abs_mul]; norm_num

/-- Under invariant-plane decoupling, zero trace, and negative in-plane discriminant, 3D Jacobian
non-degeneracy ($\det J \neq 0$) is equivalent to $\gamma \neq 0$, excluding 3D non-degenerate
centers. -/
theorem det_ne_zero_iff_gamma3D_ne_zero_of_discriminant_neg {J : Matrix (Fin 3) (Fin 3) ℝ}
    (h10 : J 1 0 = 0) (h12 : J 1 2 = 0) (htr : J.trace = 0)
    (hΔ : inPlaneDiscriminant3D J < 0) :
    J.det ≠ 0 ↔ gamma3D J ≠ 0 := by
  obtain ⟨_, _, hJ11⟩ := gamma3D_eq_neg_half_syy htr
  have hdet : J.det = (-2 * gamma3D J) * ((gamma3D J) ^ 2 - inPlaneDiscriminant3D J / 4) := by
    rw [Matrix.det_fin_three, h10, h12, hJ11, gamma3D_apply, inPlaneDiscriminant3D_apply]; ring
  have hpos : 0 < (gamma3D J) ^ 2 - inPlaneDiscriminant3D J / 4 := by
    linarith [sq_nonneg (gamma3D J)]
  rw [hdet, mul_ne_zero_iff, and_iff_left hpos.ne', mul_ne_zero_iff,
    and_iff_right (by norm_num : (-2 : ℝ) ≠ 0)]

/-- Every non-degenerate ($\det J \neq 0$) trace-free 3D Jacobian with invariant plane $y = 0$ and
negative in-plane discriminant is necessarily a 3D focus-saddle. -/
theorem focusSaddle3D_of_discriminant_neg_of_det_ne_zero {J : Matrix (Fin 3) (Fin 3) ℝ}
    (h10 : J 1 0 = 0) (h12 : J 1 2 = 0) (htr : J.trace = 0)
    (hΔ : inPlaneDiscriminant3D J < 0) (hdet : J.det ≠ 0) :
    IsFocusSaddle3D J :=
  (focusSaddle3D_of_discriminant_neg h10 h12 htr hΔ
    ((det_ne_zero_iff_gamma3D_ne_zero_of_discriminant_neg h10 h12 htr hΔ).mp hdet)).1

/-! ### 2. Equivalence of Geometric and Poincaré Singularity Criteria -/

/-- Every geometric singularity of a continuous 3D vector field `S` is a Poincaré equilibrium
point ($\mathbf{S}(\mathbf{r}_0) = 0$). -/
theorem isPoincareSingularity3D_of_isGeometricSingularity3D {S : Euclid3 → Euclid3} {r₀ : Euclid3}
    (hcont : ContinuousAt S r₀) (hgeom : IsGeometricSingularity3D S r₀) :
    IsPoincareSingularity3D S r₀ := by
  rw [isPoincareSingularity3D_iff]
  by_contra hne
  rw [isGeometricSingularity3D_def] at hgeom
  rcases hgeom with ⟨r₁, r₂, I₁, I₂, t₁, t₂, u₁, u₂, _, _, _, _, hlim₁, hlim₂, hu₁, hu₂, hne_u⟩ |
      hloop
  · have hunit_cont : ContinuousAt (fun v : Euclid3 ↦ ‖v‖⁻¹ • v) (S r₀) :=
      (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hne)).smul continuousAt_id
    have h₁ : Tendsto (fun n ↦ ‖S (r₁ (t₁ n))‖⁻¹ • S (r₁ (t₁ n))) atTop (𝓝 (‖S r₀‖⁻¹ • S r₀)) :=
      hunit_cont.tendsto.comp (hcont.tendsto.comp hlim₁)
    have h₂ : Tendsto (fun n ↦ ‖S (r₂ (t₂ n))‖⁻¹ • S (r₂ (t₂ n))) atTop (𝓝 (‖S r₀‖⁻¹ • S r₀)) :=
      hunit_cont.tendsto.comp (hcont.tendsto.comp hlim₂)
    exact hne_u ((tendsto_nhds_unique hu₁ h₁).trans (tendsto_nhds_unique hu₂ h₂).symm)
  · let L : Euclid3 →L[ℝ] ℝ :=
      S r₀ 0 • (EuclideanSpace.proj 0 : Euclid3 →L[ℝ] ℝ) +
        S r₀ 1 • (EuclideanSpace.proj 1 : Euclid3 →L[ℝ] ℝ) +
        S r₀ 2 • (EuclideanSpace.proj 2 : Euclid3 →L[ℝ] ℝ)
    have hLpos : 0 < L (S r₀) := by
      have heq : L (S r₀) = ‖S r₀‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq (S r₀), Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]
        change S r₀ 0 * S r₀ 0 + S r₀ 1 * S r₀ 1 + S r₀ 2 * S r₀ 2 = _; ring
      exact heq ▸ sq_pos_of_pos (norm_pos_iff.mpr hne)
    obtain ⟨δ, hδ, hball_pos⟩ := Metric.mem_nhds_iff.mp
      ((L.continuous.continuousAt.comp hcont).preimage_mem_nhds (Ioi_mem_nhds hLpos))
    obtain ⟨r, T, hT, hr, hper, _, hr_ball⟩ := hloop δ hδ
    rw [isStreamline3D_iff] at hr
    have hφderiv : ∀ t : ℝ, HasDerivAt (fun s ↦ L (r s)) (L (S (r t))) t := fun t ↦
      L.hasFDerivAt.comp_hasDerivAt t (hr t (mem_univ t))
    have hφeq : L (r 0) = L (r T) := by have hp := hper 0; rw [zero_add] at hp; rw [hp]
    obtain ⟨c, _, hc0⟩ := exists_hasDerivAt_eq_zero hT
      (fun t _ ↦ (hφderiv t).continuousAt.continuousWithinAt) hφeq (fun t _ ↦ hφderiv t)
    have hcpos : 0 < L (S (r c)) := hball_pos (hr_ball c); linarith

private lemma isStreamline3D_shift {J : Matrix (Fin 3) (Fin 3) ℝ} (r₀ : Euclid3)
    {v : ℝ → Euclid3} (hv : IsStreamline3D (fun p ↦ WithLp.toLp 2 (J.mulVec p.ofLp)) v univ) :
    IsStreamline3D (fun p ↦ WithLp.toLp 2 (J.mulVec (p - r₀).ofLp))
      (fun t ↦ r₀ + v t) univ := by
  rw [isStreamline3D_iff] at hv ⊢
  intro t ht
  exact ((hv t ht).const_add r₀).congr_deriv (by simp)

private lemma unit_smul_pos {c : ℝ} (hc : 0 < c) {w : Euclid3} (hw : w ≠ 0) :
    ‖c • w‖⁻¹ • (c • w) = ‖w‖⁻¹ • w ∧ ‖(-c) • w‖⁻¹ • ((-c) • w) = -(‖w‖⁻¹ • w) := by
  have hnorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have hc_ne : c ≠ 0 := hc.ne'
  constructor
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul]; congr 1; field_simp
  · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hc, smul_smul, ← neg_smul]
    congr 1; field_simp

private lemma ne_neg_self_of_ne_zero {u : Euclid3} (hu : u ≠ 0) : u ≠ -u := by
  intro heq
  apply hu
  have h2 : (2 : ℝ) • u = 0 := by rw [two_smul]; nth_rw 2 [heq]; exact add_neg_cancel u
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Any 3D linear vector field $\mathbf{p} \mapsto J(\mathbf{p} - \mathbf{r}_0)$ possessing a real
nonzero eigenpair $(\kappa, \mathbf{v})$ (covering all saddles, nodes, and focus-saddles) satisfies
the geometric singularity criterion at $\mathbf{r}_0$ via opposite ray streamlines
$\mathbf{r}_0 \pm e^{\kappa t}\mathbf{v}$. -/
theorem isGeometricSingularity3D_of_eigenpair_opposite_rays {J : Matrix (Fin 3) (Fin 3) ℝ}
    (r₀ : Euclid3) {κ : ℝ} {v : Euclid3} (hκ : κ ≠ 0) (hv : v ≠ 0)
    (heig : J.mulVec v.ofLp = κ • v.ofLp) :
    IsGeometricSingularity3D (fun p ↦ WithLp.toLp 2 (J.mulVec (p - r₀).ofLp)) r₀ := by
  rw [isGeometricSingularity3D_def]
  left
  let r₁ : ℝ → Euclid3 := fun t ↦ r₀ + Real.exp (κ * t) • v
  let r₂ : ℝ → Euclid3 := fun t ↦ r₀ + (-Real.exp (κ * t)) • v
  let tseq : ℕ → ℝ := fun n ↦ -(n : ℝ) / κ
  let w : Euclid3 := κ • v
  have hw : w ≠ 0 := smul_ne_zero hκ hv
  let u : Euclid3 := ‖w‖⁻¹ • w
  have hu : u ≠ 0 := smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hw)) hw
  have hJv : ∀ c : ℝ, WithLp.toLp 2 (J.mulVec (c • v).ofLp) = c • w := fun c ↦ by
    rw [WithLp.ofLp_smul, Matrix.mulVec_smul, heig, WithLp.toLp_smul]; rfl
  have hlin : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ κ * s) κ t := fun t ↦ by
    have h := (hasDerivAt_id' t).const_mul κ; rwa [mul_one] at h
  have hr₁ : IsStreamline3D (fun p ↦ WithLp.toLp 2 (J.mulVec (p - r₀).ofLp)) r₁ univ := by
    rw [isStreamline3D_iff]; intro t _
    refine (((hlin t).exp.smul_const v).const_add r₀).congr_deriv ?_
    simp only [r₁, add_sub_cancel_left, hJv, w, smul_smul, mul_comm]
  have hr₂ : IsStreamline3D (fun p ↦ WithLp.toLp 2 (J.mulVec (p - r₀).ofLp)) r₂ univ := by
    rw [isStreamline3D_iff]; intro t _
    refine (((hlin t).exp.neg.smul_const v).const_add r₀).congr_deriv ?_
    dsimp only [r₂, w]; rw [add_sub_cancel_left, hJv (-Real.exp (κ * t))]
    dsimp only [w]; rw [smul_smul]; congr 1; ring
  have hκt : ∀ n : ℕ, κ * tseq n = -(n : ℝ) := fun n ↦ by simp only [tseq]; field_simp
  have hexp_lim : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hS₁ : ∀ n : ℕ, WithLp.toLp 2 (J.mulVec (r₁ (tseq n) - r₀).ofLp) =
      Real.exp (-(n : ℝ)) • w := fun n ↦ by simp only [r₁, add_sub_cancel_left, hκt, hJv]
  have hS₂ : ∀ n : ℕ, WithLp.toLp 2 (J.mulVec (r₂ (tseq n) - r₀).ofLp) =
      (-Real.exp (-(n : ℝ))) • w := fun n ↦ by simp only [r₂, add_sub_cancel_left, hκt, hJv]
  refine ⟨r₁, r₂, univ, univ, tseq, tseq, u, -u, hr₁, hr₂, ?_, ?_, ?_, ?_, ?_, ?_,
    ne_neg_self_of_ne_zero hu⟩
  · intro n; exact ⟨mem_univ _, by rw [hS₁]; exact smul_ne_zero (Real.exp_pos _).ne' hw⟩
  · intro n
    exact ⟨mem_univ _, by rw [hS₂]; exact smul_ne_zero (neg_ne_zero.mpr (Real.exp_pos _).ne') hw⟩
  · have h0 : r₀ + (0 : ℝ) • v = r₀ := by simp
    exact (((hexp_lim.smul_const v).const_add r₀).congr fun n ↦ by simp [r₁, hκt]) |>.trans
      (by rw [h0])
  · have h0 : r₀ + (-(0 : ℝ)) • v = r₀ := by simp
    exact (((hexp_lim.neg.smul_const v).const_add r₀).congr fun n ↦ by simp [r₂, hκt]) |>.trans
      (by rw [h0])
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
    dsimp only; rw [hS₁]; exact (unit_smul_pos (Real.exp_pos _) hw).1.symm
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
    dsimp only; rw [hS₂]; exact (unit_smul_pos (Real.exp_pos _) hw).2.symm

/-- Any 3D linear vector field $\mathbf{p} \mapsto J(\mathbf{p} - \mathbf{r}_0)$ with invariant
plane $y = 0$ ($J_{10} = J_{12} = 0$) and an in-plane focus (`IsPlanarFocus (inPlaneSubmatrix J)`)
satisfies the geometric singularity criterion at $\mathbf{r}_0$ via opposite logarithmic-spiral
streamlines on $y = 0$. -/
theorem isGeometricSingularity3D_of_planarFocus {J : Matrix (Fin 3) (Fin 3) ℝ}
    (h10 : J 1 0 = 0) (h12 : J 1 2 = 0) (hfocus : IsPlanarFocus (inPlaneSubmatrix J))
    (r₀ : Euclid3) :
    IsGeometricSingularity3D (fun p ↦ WithLp.toLp 2 (J.mulVec (p - r₀).ofLp)) r₀ := by
  rw [isPlanarFocus_iff, planarDiscriminant_inPlaneSubmatrix_eq] at hfocus
  rcases hfocus with ⟨htr_ne, hΔ⟩
  have hγ : gamma3D J ≠ 0 := by
    intro h0; apply htr_ne
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, inPlaneSubmatrix_zero_zero,
      inPlaneSubmatrix_one_one]
    rw [gamma3D_apply] at h0; linarith
  have hJ20 : J 2 0 ≠ 0 := by
    intro h0; rw [inPlaneDiscriminant3D_apply, h0, mul_zero, add_zero] at hΔ
    linarith [sq_nonneg (J 0 0 - J 2 2)]
  set ω := Real.sqrt (-inPlaneDiscriminant3D J) / 2
  have hωpos : 0 < ω := half_pos (Real.sqrt_pos.mpr (neg_pos.mpr hΔ))
  let α := alpha3DComplex J
  let vpos : ℝ → Euclid3 := fun t ↦
    WithLp.toLp 2 ![streamline3DInPlaneX J α 1 0 t, 0, streamline3DInPlaneZ J α 1 0 t]
  let vneg : ℝ → Euclid3 := fun t ↦
    WithLp.toLp 2 ![streamline3DInPlaneX J α (-1) 0 t, 0, streamline3DInPlaneZ J α (-1) 0 t]
  have hr₁ := isStreamline3D_shift r₀ (streamline3D_inPlane_isStreamline h10 h12 hΔ.ne 1 0).2
  have hr₂ := isStreamline3D_shift r₀ (streamline3D_inPlane_isStreamline h10 h12 hΔ.ne (-1) 0).2
  let tseq : ℕ → ℝ := fun n ↦
    if gamma3D J < 0 then 2 * Real.pi * (n : ℝ) / ω else -(2 * Real.pi * (n : ℝ) / ω)
  have hsin_mul : ∀ n : ℕ, Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 := fun n ↦ by
    simpa using Real.sin_add_nat_mul_two_pi 0 n
  have hsin : ∀ n : ℕ, Real.sin (ω * tseq n) = 0 := by
    intro n; simp only [tseq]; split_ifs
    · rw [(mul_div_cancel₀ _ hωpos.ne').trans (mul_comm _ _), hsin_mul]
    · rw [mul_neg, mul_div_cancel₀ _ hωpos.ne', mul_comm, Real.sin_neg, hsin_mul, neg_zero]
  have hcos : ∀ n : ℕ, Real.cos (ω * tseq n) = 1 := by
    intro n; simp only [tseq]; split_ifs
    · rw [(mul_div_cancel₀ _ hωpos.ne').trans (mul_comm _ _)]; exact Real.cos_nat_mul_two_pi n
    · rw [mul_neg, mul_div_cancel₀ _ hωpos.ne', mul_comm, Real.cos_neg]
      exact Real.cos_nat_mul_two_pi n
  have hγt : ∀ n : ℕ, gamma3D J * tseq n = -(|gamma3D J| * (2 * Real.pi / ω) * (n : ℝ)) := by
    intro n; simp only [tseq]; split_ifs with hlt
    · rw [abs_of_neg hlt]; ring
    · rw [abs_of_pos (lt_of_le_of_ne (not_lt.mp hlt) hγ.symm)]; ring
  have hv_at : ∀ (c₁ : ℝ) (n : ℕ),
      WithLp.toLp 2 ![streamline3DInPlaneX J α c₁ 0 (tseq n), 0,
        streamline3DInPlaneZ J α c₁ 0 (tseq n)] =
        (c₁ * Real.exp (gamma3D J * tseq n)) • EuclideanSpace.single 0 1 := by
    intro c₁ n
    have hx : streamline3DInPlaneX J α c₁ 0 (tseq n) = c₁ * Real.exp (gamma3D J * tseq n) := by
      rw [streamline3DInPlaneX_eq_trig_of_discriminant_neg hΔ]
      change Real.exp (gamma3D J * tseq n) *
          ((2 * 0 * J 0 2 + c₁ * (J 0 0 - J 2 2)) / (2 * ω) * Real.sin (ω * tseq n) +
            c₁ * Real.cos (ω * tseq n)) = _
      rw [hsin n, hcos n]; ring
    have hz : streamline3DInPlaneZ J α c₁ 0 (tseq n) = 0 := by
      rw [streamline3DInPlaneZ_eq_trig_of_discriminant_neg hΔ]
      change Real.exp (gamma3D J * tseq n) *
          ((2 * c₁ * J 2 0 + 0 * (J 2 2 - J 0 0)) / (2 * ω) * Real.sin (ω * tseq n) +
            0 * Real.cos (ω * tseq n)) = _
      rw [hsin n, hcos n]; ring
    ext i; fin_cases i <;> simp [hx, hz]
  have hvpos_eq : ∀ n : ℕ, vpos (tseq n) =
      Real.exp (gamma3D J * tseq n) • EuclideanSpace.single 0 1 := fun n ↦ by
    simpa only [one_mul] using hv_at 1 n
  have hvneg_eq : ∀ n : ℕ, vneg (tseq n) =
      (-Real.exp (gamma3D J * tseq n)) • EuclideanSpace.single 0 1 := fun n ↦ by
    simpa only [neg_one_mul] using hv_at (-1) n
  let w : Euclid3 := WithLp.toLp 2 (J.mulVec (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)).ofLp)
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hw2 : w 2 = J 2 0 := by simp [w, Matrix.mulVec, dotProduct]
    exact hJ20 (hw2 ▸ (by rw [hw0]; rfl))
  let u : Euclid3 := ‖w‖⁻¹ • w
  have hu_ne : u ≠ 0 := smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hw_ne)) hw_ne
  have hexp_lim : Tendsto (fun n : ℕ ↦ Real.exp (gamma3D J * tseq n)) atTop (𝓝 0) := by
    have hrate : 0 < |gamma3D J| * (2 * Real.pi / ω) :=
      mul_pos (abs_pos.mpr hγ) (div_pos Real.two_pi_pos hωpos)
    have htop : Tendsto (fun n : ℕ ↦ |gamma3D J| * (2 * Real.pi / ω) * (n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hrate tendsto_natCast_atTop_atTop
    exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp htop).congr fun n ↦ by
      dsimp only [Function.comp_def]; rw [hγt n]
  have hSpos : ∀ n : ℕ, WithLp.toLp 2 (J.mulVec (r₀ + vpos (tseq n) - r₀).ofLp) =
      Real.exp (gamma3D J * tseq n) • w := fun n ↦ by
    rw [add_sub_cancel_left, hvpos_eq n, WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul]
  have hSneg : ∀ n : ℕ, WithLp.toLp 2 (J.mulVec (r₀ + vneg (tseq n) - r₀).ofLp) =
      (-Real.exp (gamma3D J * tseq n)) • w := fun n ↦ by
    rw [add_sub_cancel_left, hvneg_eq n, WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul]
  rw [isGeometricSingularity3D_def]; left
  refine ⟨fun t ↦ r₀ + vpos t, fun t ↦ r₀ + vneg t, univ, univ, tseq, tseq, u, -u, hr₁, hr₂,
    ?_, ?_, ?_, ?_, ?_, ?_, ne_neg_self_of_ne_zero hu_ne⟩
  · intro n; exact ⟨mem_univ _, by rw [hSpos]; exact smul_ne_zero (Real.exp_pos _).ne' hw_ne⟩
  · intro n
    exact ⟨mem_univ _, by
      rw [hSneg]; exact smul_ne_zero (neg_ne_zero.mpr (Real.exp_pos _).ne') hw_ne⟩
  · have h0 : r₀ + (0 : ℝ) • EuclideanSpace.single (0 : Fin 3) 1 = r₀ := by simp
    exact (((hexp_lim.smul_const (EuclideanSpace.single (0 : Fin 3) 1)).const_add r₀).congr
      fun n ↦ by rw [← hvpos_eq n]) |>.trans (by rw [h0])
  · have h0 : r₀ + (-(0 : ℝ)) • EuclideanSpace.single (0 : Fin 3) 1 = r₀ := by simp
    exact (((hexp_lim.neg.smul_const (EuclideanSpace.single (0 : Fin 3) 1)).const_add r₀).congr
      fun n ↦ by rw [← hvneg_eq n]) |>.trans (by rw [h0])
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
    dsimp only; rw [hSpos]; exact (unit_smul_pos (Real.exp_pos _) hw_ne).1.symm
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
    dsimp only; rw [hSneg]; exact (unit_smul_pos (Real.exp_pos _) hw_ne).2.symm

/-- Any 3D linear vector field $\mathbf{p} \mapsto J(\mathbf{p} - \mathbf{r}_0)$ with invariant
plane $y = 0$ ($J_{10} = J_{12} = 0$) and an in-plane center (`IsPlanarCenter (inPlaneSubmatrix J)`)
satisfies the geometric singularity criterion at $\mathbf{r}_0$ via arbitrarily small closed
elliptic streamline loops on $y = 0$. -/
theorem isGeometricSingularity3D_of_planarCenter {J : Matrix (Fin 3) (Fin 3) ℝ}
    (h10 : J 1 0 = 0) (h12 : J 1 2 = 0) (hcenter : IsPlanarCenter (inPlaneSubmatrix J))
    (r₀ : Euclid3) :
    IsGeometricSingularity3D (fun p ↦ WithLp.toLp 2 (J.mulVec (p - r₀).ofLp)) r₀ := by
  rw [isPlanarCenter_iff, planarDiscriminant_inPlaneSubmatrix_eq] at hcenter
  rcases hcenter with ⟨htr0, hΔ⟩
  have hγ : gamma3D J = 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, inPlaneSubmatrix_zero_zero,
      inPlaneSubmatrix_one_one] at htr0
    rw [gamma3D_apply]; linarith
  set ω := Real.sqrt (-inPlaneDiscriminant3D J) / 2
  have hωpos : 0 < ω := half_pos (Real.sqrt_pos.mpr (neg_pos.mpr hΔ))
  let α := alpha3DComplex J
  rw [isGeometricSingularity3D_def]; right
  intro δ hδ
  let M : ℝ := 1 + |(J 0 0 - J 2 2) / (2 * ω)| + |J 2 0 / ω|
  have hMpos : 0 < M := by positivity
  let c₁ : ℝ := δ / (2 * M)
  have hc₁pos : 0 < c₁ := div_pos hδ (mul_pos zero_lt_two hMpos)
  let v : ℝ → Euclid3 := fun t ↦
    WithLp.toLp 2 ![streamline3DInPlaneX J α c₁ 0 t, 0, streamline3DInPlaneZ J α c₁ 0 t]
  have hv_stream := isStreamline3D_shift r₀ (streamline3D_inPlane_isStreamline h10 h12 hΔ.ne c₁ 0).2
  have hvX : ∀ t : ℝ, streamline3DInPlaneX J α c₁ 0 t =
      c₁ * ((J 0 0 - J 2 2) / (2 * ω) * Real.sin (ω * t) + Real.cos (ω * t)) := by
    intro t
    rw [streamline3DInPlaneX_eq_trig_of_discriminant_neg hΔ, hγ, zero_mul, Real.exp_zero, one_mul]
    change (2 * 0 * J 0 2 + c₁ * (J 0 0 - J 2 2)) / (2 * ω) * Real.sin (ω * t) +
        c₁ * Real.cos (ω * t) = _
    ring
  have hvZ : ∀ t : ℝ, streamline3DInPlaneZ J α c₁ 0 t =
      c₁ * ((J 2 0 / ω) * Real.sin (ω * t)) := by
    intro t
    rw [streamline3DInPlaneZ_eq_trig_of_discriminant_neg hΔ, hγ, zero_mul, Real.exp_zero, one_mul]
    change (2 * c₁ * J 2 0 + 0 * (J 2 2 - J 0 0)) / (2 * ω) * Real.sin (ω * t) +
        0 * Real.cos (ω * t) = _
    have hωne : ω ≠ 0 := hωpos.ne'
    field_simp [hωne]; ring
  refine ⟨fun t ↦ r₀ + v t, 2 * Real.pi / ω, div_pos Real.two_pi_pos hωpos, hv_stream,
    ?_, ?_, ?_⟩
  · intro t
    have harg : ω * (t + 2 * Real.pi / ω) = ω * t + 2 * Real.pi := by
      rw [mul_add, mul_div_cancel₀ _ hωpos.ne']
    ext i; fin_cases i <;> simp [v, hvX, hvZ, harg, Real.sin_add_two_pi, Real.cos_add_two_pi]
  · refine ⟨0, Real.pi / ω, fun heq ↦ ?_⟩
    have h0 := congr_arg (fun p : Euclid3 ↦ p 0) heq
    have harg : ω * (Real.pi / ω) = Real.pi := mul_div_cancel₀ _ hωpos.ne'
    simp only [PiLp.add_apply, v, Matrix.cons_val_zero, hvX, mul_zero, harg, Real.sin_zero,
      Real.cos_zero, Real.sin_pi, Real.cos_pi] at h0
    linarith
  · intro t
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    have hx_le : |streamline3DInPlaneX J α c₁ 0 t| ≤
        c₁ * (|(J 0 0 - J 2 2) / (2 * ω)| + 1) := by
      rw [hvX, abs_mul, abs_of_pos hc₁pos]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hc₁pos.le
      rw [abs_mul]
      exact add_le_add
        (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
        (Real.abs_cos_le_one _)
    have hz_le : |streamline3DInPlaneZ J α c₁ 0 t| ≤ c₁ * |J 2 0 / ω| := by
      rw [hvZ, abs_mul, abs_mul, abs_of_pos hc₁pos]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)) hc₁pos.le
    have hnorm_le : ‖v t‖ ≤ c₁ * M := by
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc₁pos.le hMpos.le),
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      have hv0 : v t 0 = streamline3DInPlaneX J α c₁ 0 t := rfl
      have hv1 : v t 1 = 0 := rfl
      have hv2 : v t 2 = streamline3DInPlaneZ J α c₁ 0 t := rfl
      rw [hv0, hv1, hv2]; simp only [Real.norm_eq_abs, abs_zero]
      have hsum : |streamline3DInPlaneX J α c₁ 0 t| + |streamline3DInPlaneZ J α c₁ 0 t| ≤
          c₁ * M := by simp only [M]; linarith
      nlinarith [abs_nonneg (streamline3DInPlaneX J α c₁ 0 t),
        abs_nonneg (streamline3DInPlaneZ J α c₁ 0 t)]
    have hcM : c₁ * M = δ / 2 := by simp only [c₁]; field_simp [hMpos.ne']
    linarith

private lemma exists_inPlane_real_eigenpair {J : Matrix (Fin 3) (Fin 3) ℝ}
    (h10 : J 1 0 = 0) (h12 : J 1 2 = 0)
    (hsn : IsPlanarSaddle (inPlaneSubmatrix J) ∨ IsPlanarNode (inPlaneSubmatrix J)) :
    ∃ (κ : ℝ) (v : Euclid3), κ ≠ 0 ∧ v ≠ 0 ∧ J.mulVec v.ofLp = κ • v.ofLp := by
  have hdet_ne : (inPlaneSubmatrix J).det ≠ 0 := by
    rcases hsn with hs | hn
    · exact (isPlanarSaddle_iff.mp hs).ne
    · exact (isPlanarNode_iff.mp hn).1.ne'
  have hΔnonneg : 0 ≤ inPlaneDiscriminant3D J := by
    rcases hsn with hs | hn
    · have hs' := isPlanarSaddle_iff.mp hs
      rw [det_inPlaneSubmatrix_eq] at hs'; linarith [sq_nonneg (gamma3D J)]
    · exact (planarDiscriminant_inPlaneSubmatrix_eq J ▸ (isPlanarNode_iff.mp hn).2).le
  let κ : ℝ := gamma3D J + alpha3DReal J
  have hchar : (J 0 0 - κ) * (J 2 2 - κ) - J 0 2 * J 2 0 = 0 := by
    have hαsq : (alpha3DReal J) ^ 2 = inPlaneDiscriminant3D J / 4 := by
      rw [alpha3DReal_apply, div_pow, Real.sq_sqrt hΔnonneg]; ring
    simp only [κ, gamma3D_apply]; rw [inPlaneDiscriminant3D_apply] at hαsq
    linear_combination hαsq
  have hκne : κ ≠ 0 := by
    intro h0; rw [h0] at hchar; apply hdet_ne
    rw [Matrix.det_fin_two, inPlaneSubmatrix_zero_zero, inPlaneSubmatrix_zero_one,
      inPlaneSubmatrix_one_zero, inPlaneSubmatrix_one_one]; linarith
  by_cases hb : J 0 2 ≠ 0
  · refine ⟨κ, WithLp.toLp 2 ![J 0 2, 0, κ - J 0 0], hκne, ?_, ?_⟩
    · intro hv0; exact hb (by simpa using congr_arg (fun p : Euclid3 ↦ p 0) hv0)
    · ext i; fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h10, h12]
      · dsimp only
        have h2 : ![(J 0 2), 0, κ - J 0 0] 2 = κ - J 0 0 := rfl
        simp only [Fin.reduceFinMk, Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, h2, Pi.smul_apply, smul_eq_mul]
        linear_combination -hchar
  · push Not at hb
    by_cases hκ2 : κ = J 2 2
    · refine ⟨κ, WithLp.toLp 2 ![0, 0, 1], hκne,
        fun hv0 ↦ by have h1 := congr_arg (fun p : Euclid3 ↦ p 2) hv0; norm_num at h1, ?_⟩
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hb, h10, h12, hκ2]
    · rw [hb, zero_mul, sub_zero, mul_eq_zero] at hchar
      have hκ0 : κ = J 0 0 := by
        rcases hchar with ha | hd
        · linarith
        · exact False.elim (hκ2 (by linarith))
      have hdiff : J 0 0 - J 2 2 ≠ 0 := fun hd ↦ hκ2 (by linarith)
      refine ⟨κ, WithLp.toLp 2 ![J 0 0 - J 2 2, 0, J 2 0], hκne,
        fun hv0 ↦ hdiff (by simpa using congr_arg (fun p : Euclid3 ↦ p 0) hv0), ?_⟩
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hb, h10, h12, hκ0]; ring

/-- Complete equivalence between geometric and Poincaré singularity criteria for any affine-linear
3D vector field $\mathbf{p} \mapsto \mathbf{b} + J(\mathbf{p} - \mathbf{r}_0)$ with invariant plane
$y = 0$ whose $(x, z)$ Jacobian block is a saddle, node, focus, or center. -/
theorem isGeometricSingularity3D_iff_isPoincareSingularity3D_affine
    {J : Matrix (Fin 3) (Fin 3) ℝ} (h10 : J 1 0 = 0) (h12 : J 1 2 = 0)
    (hgen : IsPlanarSaddle (inPlaneSubmatrix J) ∨ IsPlanarNode (inPlaneSubmatrix J) ∨
      IsPlanarFocus (inPlaneSubmatrix J) ∨ IsPlanarCenter (inPlaneSubmatrix J))
    (b r₀ : Euclid3) :
    IsGeometricSingularity3D (fun p ↦ b + WithLp.toLp 2 (J.mulVec (p - r₀).ofLp)) r₀ ↔
      IsPoincareSingularity3D (fun p ↦ b + WithLp.toLp 2 (J.mulVec (p - r₀).ofLp)) r₀ := by
  constructor
  · intro hgeom
    have hlin : Continuous fun p : Euclid3 ↦
        (WithLp.toLp 2 (J.mulVec (p - r₀).ofLp) : Euclid3) := by
      let rowCoord (i : Fin 3) (p : Euclid3) : ℝ :=
        J i 0 * ((EuclideanSpace.proj 0 : Euclid3 →L[ℝ] ℝ) p - r₀ 0) +
          J i 1 * ((EuclideanSpace.proj 1 : Euclid3 →L[ℝ] ℝ) p - r₀ 1) +
          J i 2 * ((EuclideanSpace.proj 2 : Euclid3 →L[ℝ] ℝ) p - r₀ 2)
      have hrow : ∀ i : Fin 3, Continuous (rowCoord i) := fun i ↦ by
        simp only [rowCoord]; fun_prop
      have heq : (fun p : Euclid3 ↦ (WithLp.toLp 2 (J.mulVec (p - r₀).ofLp) : Euclid3)) =
          fun p ↦ rowCoord 0 p • EuclideanSpace.single 0 (1 : ℝ) +
            rowCoord 1 p • EuclideanSpace.single 1 (1 : ℝ) +
            rowCoord 2 p • EuclideanSpace.single 2 (1 : ℝ) := by
        ext p i; fin_cases i <;> simp [rowCoord, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [heq]
      exact (((hrow 0).smul continuous_const).add ((hrow 1).smul continuous_const)).add
        ((hrow 2).smul continuous_const)
    exact isPoincareSingularity3D_of_isGeometricSingularity3D
      ((continuous_const.add hlin).continuousAt) hgeom
  · intro hpoinc
    rw [isPoincareSingularity3D_iff] at hpoinc
    have hb0 : b = 0 := by simpa using hpoinc
    subst hb0; simp only [zero_add]
    rcases hgen with hs | hn | hf | hc
    · obtain ⟨κ, v, hκ, hv, heig⟩ := exists_inPlane_real_eigenpair h10 h12 (Or.inl hs)
      exact isGeometricSingularity3D_of_eigenpair_opposite_rays r₀ hκ hv heig
    · obtain ⟨κ, v, hκ, hv, heig⟩ := exists_inPlane_real_eigenpair h10 h12 (Or.inr hn)
      exact isGeometricSingularity3D_of_eigenpair_opposite_rays r₀ hκ hv heig
    · exact isGeometricSingularity3D_of_planarFocus h10 h12 hf r₀
    · exact isGeometricSingularity3D_of_planarCenter h10 h12 hc r₀

end Papers.arxiv_2205_03482
