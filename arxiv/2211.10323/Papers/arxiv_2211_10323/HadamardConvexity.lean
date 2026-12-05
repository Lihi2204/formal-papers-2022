module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Antônio do Couto Fernandes,
   "Möbius inversion of surfaces in the Minkowski 3-space", arXiv:2211.10323,
   https://arxiv.org/abs/2211.10323. Original paper copyright (c) 2022 the author,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Topology.IsLocalHomeomorph
public import Papers.arxiv_2211_10323.OvaloidConvexity

import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
import PaperLib.Topology.Covering.ProperHomeomorph
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Maps.Basic
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Geometry.Manifold.Topology

/-!
# Hadamard's Convexity Theorem for Ovaloids

This module formalizes the global convexity and Gauss-map diffeomorphism properties of ovaloids
used in Section 4 (Lemma `\ref{prop:R}` and Theorem `\ref{teo:inv_ov}`) of Marco Antônio do Couto
Fernandes, "Möbius inversion of surfaces in the Minkowski 3-space" (`arXiv:2211.10323`):

1. **Inward Gauss map homeomorphism**: `isLocalHomeomorph_inwardNormal`,
   `pathConnectedSpace_of_isClosedSurface`, `inwardNormalHomeomorph`, `inwardNormal_injective`,
   and `inwardNormal_surjective` (by Hadamard's theorem via covering maps on simply connected
   `S²`).
2. **Global strict convexity & tangent plane intersection**: `strictly_convex_of_isOvaloid`
   (`0 < ⟪q - p, N_E(p)⟫_ℝ` for `q ≠ p`) and `tangentPlane_inter_eq_singleton_of_isOvaloid`
   (`S ∩ T_p S = {p}`).

## Main declarations

- `Papers.arxiv_2211_10323.isLocalHomeomorph_inwardNormal`
- `Papers.arxiv_2211_10323.pathConnectedSpace_of_isClosedSurface`
- `Papers.arxiv_2211_10323.inwardNormalHomeomorph`,
  `Papers.arxiv_2211_10323.inwardNormalHomeomorph_apply`,
  `Papers.arxiv_2211_10323.inwardNormal_injective`,
  `Papers.arxiv_2211_10323.inwardNormal_surjective`
- `Papers.arxiv_2211_10323.strictly_convex_of_isOvaloid`,
  `Papers.arxiv_2211_10323.tangentPlane_inter_eq_singleton_of_isOvaloid`

## Source correspondence

- `arXiv:2211.10323`, Section 4 (strict convexity of ovaloids and `S ∩ T_p S = {p}` used in
  `\ref{prop:R}`): `inwardNormalHomeomorph`, `strictly_convex_of_isOvaloid`,
  `tangentPlane_inter_eq_singleton_of_isOvaloid`.
-/

public section

open ParametricSurface
open scoped BigOperators ContDiff InnerProductSpace Manifold Matrix Topology

namespace Papers.arxiv_2211_10323

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Local and Global Homeomorphism of the Inward Gauss Map -/

section Hadamard

private lemma isHermitian_of_isSymm_h {n : Type*} {M : Matrix n n ℝ} (hM : M.IsSymm) :
    M.IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, hM.apply j i]

private lemma posDef_of_det_pos_of_zero_zero_nonneg {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsSymm) (hdet : 0 < M.det) (h00 : 0 ≤ M 0 0) : M.PosDef := by
  have h10 : M 1 0 = M 0 1 := hM.apply 0 1
  rw [Matrix.det_fin_two, h10] at hdet
  have h00_ne : M 0 0 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul, zero_sub] at hdet
    linarith [sq_nonneg (M 0 1)]
  have h00_pos : 0 < M 0 0 := lt_of_le_of_ne h00 h00_ne.symm
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_of_isSymm_h hM) fun x hx ↦ ?_
  have hquad : M 0 0 * (x ⬝ᵥ (M *ᵥ x)) =
      (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 + (M 0 0 * M 1 1 - M 0 1 * M 0 1) * x 1 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h10]
    ring
  have hmul : 0 < M 0 0 * (x ⬝ᵥ (M *ᵥ x)) := by
    rw [hquad]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> simp [h0, hx1])
      have hsq : 0 < (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 :=
        sq_pos_of_ne_zero (by simp [hx1, h00_pos.ne', hx0])
      linarith [mul_nonneg hdet.le (sq_nonneg (x 1))]
    · have hsq2 : 0 < (M 0 0 * M 1 1 - M 0 1 * M 0 1) * x 1 ^ 2 :=
        mul_pos hdet (sq_pos_of_ne_zero hx1)
      linarith [sq_nonneg (M 0 0 * x 0 + M 0 1 * x 1)]
  simpa using pos_of_mul_pos_right hmul h00_pos.le

private lemma vec_fin_two_eq {v : ℝ²} :
    v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
  have hr := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v
  rw [Fin.sum_univ_two] at hr
  simpa [EuclideanSpace.basisFun_apply] using hr.symm

/-- The inward Gauss map `inwardNormal S hS : ↥S → Metric.sphere (0 : ℝ³) 1` of an ovaloid `S`
is a local homeomorphism. -/
theorem isLocalHomeomorph_inwardNormal {S : Set ℝ³} (hS : IsOvaloid S) :
    IsLocalHomeomorph (inwardNormal S hS) := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro x
  obtain ⟨φ, δ, η, W, s, hη_pos, hη_le, hW_open, hpW, hφ0, hs_cases, hφ_cd, hφ_nc, hφ_bij,
    hinw_eq, hpd₀, τ, hτ_cont, hτ_φ, hφ_τ⟩ := exists_sliceChart_inwardNormal hS x.2
  have hδ_pos : 0 < δ := hη_pos.trans_le hη_le
  have hφ_cd0 : ContDiffAt ℝ 2 φ 0 := hφ_cd 0 (Metric.mem_ball_self hδ_pos)
  have hφ_nc0 : normalCross φ 0 ≠ 0 := hφ_nc 0 (Metric.mem_ball_self hδ_pos)
  let N : ℝ² → ℝ³ := fun u ↦ s • unitNormal φ u
  let N₀ : ℝ³ := N 0
  have hN₀_norm : ‖N₀‖ = 1 := by
    have : N₀ = (inwardNormal S hS x : ℝ³) := by
      have h := hinw_eq 0 (Metric.mem_ball_self hη_pos) (hφ0.symm ▸ x.2)
      simpa [N₀, N, hφ0] using h.symm
    rw [this]
    exact norm_inwardNormal hS x
  have hs_sq : s ^ 2 = 1 := by rcases hs_cases with h | h <;> norm_num [h]
  have hN₀_orth : N₀ ∈ (fderiv ℝ φ 0).rangeᗮ :=
    (fderiv ℝ φ 0).rangeᗮ.smul_mem s (unitNormal_mem_orthogonal_range_fderiv φ 0)
  let J : ℝ² →L[ℝ] ℝ³ := fderiv ℝ φ 0
  let Pₗ : ℝ³ →ₗ[ℝ] ℝ² :=
    { toFun := fun w ↦ WithLp.toLp 2 ![⟪w, paramTangent φ 0 0⟫_ℝ, ⟪w, paramTangent φ 0 1⟫_ℝ]
      map_add' := fun a b ↦ by ext i; fin_cases i <;> simp [inner_add_left]
      map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp [real_inner_smul_left] }
  let P : ℝ³ →L[ℝ] ℝ² := Pₗ.toContinuousLinearMap
  have hP_adj : ∀ (u : ℝ²) (w : ℝ³), ⟪u, P w⟫_ℝ = ⟪J u, w⟫_ℝ := fun u w ↦ by
    have hP0 : P w 0 = ⟪w, paramTangent φ 0 0⟫_ℝ := rfl
    have hP1 : P w 1 = ⟪w, paramTangent φ 0 1⟫_ℝ := rfl
    have hJu : J u = u 0 • paramTangent φ 0 0 + u 1 • paramTangent φ 0 1 := by
      simpa [J] using fderiv_apply_fin_two φ 0 u
    rw [PiLp.inner_apply, Fin.sum_univ_two, hP0, hP1, hJu, inner_add_left,
      real_inner_smul_left, real_inner_smul_left]
    simp only [RCLike.inner_apply, conj_trivial]
    rw [real_inner_comm w (paramTangent φ 0 0), real_inner_comm w (paramTangent φ 0 1)]
    ring
  have hJ_inj : Function.Injective J :=
    (injective_fderiv_iff_normalCross_ne_zero φ 0).mpr hφ_nc0
  let PJ : ℝ² →L[ℝ] ℝ² := P.comp J
  have hPJ_inj : Function.Injective (PJ : ℝ² →ₗ[ℝ] ℝ²) := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    change P (J u) = 0 at hu
    have h1 : ⟪u, P (J u)⟫_ℝ = 0 := by rw [hu, inner_zero_right]
    rw [hP_adj, real_inner_self_eq_norm_sq] at h1
    have hJu0 : J u = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h1)
    exact hJ_inj (hJu0.trans J.map_zero.symm)
  have hPJ_bij : Function.Bijective (PJ : ℝ² →ₗ[ℝ] ℝ²) :=
    ⟨hPJ_inj, LinearMap.injective_iff_surjective.mp hPJ_inj⟩
  let PJ_equiv : ℝ² ≃L[ℝ] ℝ² := (LinearEquiv.ofBijective _ hPJ_bij).toContinuousLinearEquiv
  let Q_tan : ℝ² →L[ℝ] ℝ³ := J.comp PJ_equiv.symm.toContinuousLinearMap
  have hPQ : ∀ z : ℝ², P (Q_tan z) = z := fun z ↦ by
    change PJ (PJ_equiv.symm z) = z
    exact PJ_equiv.apply_symm_apply z
  have hQ_orth : ∀ z : ℝ², ⟪Q_tan z, N₀⟫_ℝ = 0 := fun z ↦
    (Submodule.mem_orthogonal _ _).mp hN₀_orth _ ⟨PJ_equiv.symm z, rfl⟩
  have hP_N₀ : P N₀ = 0 := by
    ext i
    fin_cases i
    · dsimp [P, Pₗ]
      rw [real_inner_comm, paramTangent_def]
      exact (Submodule.mem_orthogonal _ _).mp hN₀_orth _
        ⟨EuclideanSpace.single 0 1, rfl⟩
    · dsimp [P, Pₗ]
      rw [real_inner_comm, paramTangent_def]
      exact (Submodule.mem_orthogonal _ _).mp hN₀_orth _
        ⟨EuclideanSpace.single 1 1, rfl⟩
  have hdecomp : ∀ w : ℝ³, w = Q_tan (P w) + ⟪w, N₀⟫_ℝ • N₀ := fun w ↦ by
    have hdiff_orth : w - Q_tan (P w) ∈ (fderiv ℝ φ 0).rangeᗮ := by
      rw [Submodule.mem_orthogonal]
      rintro _ ⟨u, rfl⟩
      change ⟪fderiv ℝ φ 0 u, w - Q_tan (P w)⟫_ℝ = 0
      rw [show fderiv ℝ φ 0 = J from rfl, inner_sub_right, ← hP_adj u w,
        ← hP_adj u (Q_tan (P w)), hPQ, sub_self]
    have hsm := eq_smul_unitNormal_of_mem_orthogonal hφ_nc0 hdiff_orth
    have hsm_N : w - Q_tan (P w) = ⟪w, N₀⟫_ℝ • N₀ := by
      have hsub_inn : ⟪w - Q_tan (P w), N₀⟫_ℝ = ⟪w, N₀⟫_ℝ := by
        rw [inner_sub_left, hQ_orth, sub_zero]
      rw [← hsub_inn]
      calc w - Q_tan (P w)
          = ⟪unitNormal φ 0, w - Q_tan (P w)⟫_ℝ • unitNormal φ 0 := hsm
        _ = (s ^ 2 * ⟪unitNormal φ 0, w - Q_tan (P w)⟫_ℝ) • unitNormal φ 0 := by
            rw [hs_sq, one_mul]
        _ = (s * ⟪unitNormal φ 0, w - Q_tan (P w)⟫_ℝ) • (s • unitNormal φ 0) := by
            rw [smul_smul]; ring_nf
        _ = ⟪w - Q_tan (P w), N₀⟫_ℝ • N₀ := by
            congr 1
            rw [show N₀ = s • unitNormal φ 0 from rfl, real_inner_smul_right,
              real_inner_comm (w - Q_tan (P w)) (unitNormal φ 0)]
    calc w = Q_tan (P w) + (w - Q_tan (P w)) := (add_sub_cancel (Q_tan (P w)) w).symm
      _ = Q_tan (P w) + ⟪w, N₀⟫_ℝ • N₀ := by rw [hsm_N]
  have hpyth_vec : ∀ (a : ℝ³) (c : ℝ), ⟪a, N₀⟫_ℝ = 0 →
      ‖a + c • N₀‖ ^ 2 = ‖a‖ ^ 2 + c ^ 2 := fun a c ha ↦ by
    have hac : ⟪c • N₀, a⟫_ℝ = 0 := by
      rw [real_inner_smul_left, real_inner_comm, ha, mul_zero]
    have ha' : ⟪a, c • N₀⟫_ℝ = 0 := by rw [real_inner_comm, hac]
    have hN₀_sq : ⟪N₀, N₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hN₀_norm, one_pow]
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      ha', hac, real_inner_smul_left, real_inner_smul_right, hN₀_sq,
      real_inner_self_eq_norm_sq]
    ring
  have hpyth : ∀ w : ℝ³, ‖w‖ ^ 2 = ‖Q_tan (P w)‖ ^ 2 + ⟪w, N₀⟫_ℝ ^ 2 := fun w ↦ by
    have h1 := hdecomp w
    conv_lhs => rw [h1]
    exact hpyth_vec (Q_tan (P w)) ⟪w, N₀⟫_ℝ (hQ_orth (P w))
  let H_set : Set (Metric.sphere (0 : ℝ³) 1) := {y | 0 < ⟪(y : ℝ³), N₀⟫_ℝ}
  let B_tan : Set ℝ² := {z | ‖Q_tan z‖ < 1}
  have hH_open : IsOpen H_set :=
    isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)
  have hB_open : IsOpen B_tan :=
    isOpen_lt Q_tan.continuous.norm continuous_const
  let mem_B : ∀ y : H_set, P (y : ℝ³) ∈ B_tan := fun y ↦ by
    change ‖Q_tan (P (y : ℝ³))‖ < 1
    have hy1 : ‖(y.1 : ℝ³)‖ = 1 := mem_sphere_zero_iff_norm.mp y.1.2
    have hsq := hpyth (y.1 : ℝ³)
    rw [hy1, one_pow] at hsq
    have hpos : 0 < ⟪(y.1 : ℝ³), N₀⟫_ℝ ^ 2 := sq_pos_of_pos y.2
    have hlt1 : ‖Q_tan (P (y.1 : ℝ³))‖ ^ 2 < 1 := by linarith
    nlinarith [norm_nonneg (Q_tan (P (y.1 : ℝ³)))]
  let eH : H_set ≃ₜ B_tan :=
    { toFun := fun y ↦ ⟨P (y : ℝ³), mem_B y⟩
      invFun := fun z ↦ ⟨⟨Q_tan z.1 + Real.sqrt (1 - ‖Q_tan z.1‖ ^ 2) • N₀, by
        rw [mem_sphere_zero_iff_norm]
        have h1pos : 0 ≤ 1 - ‖Q_tan z.1‖ ^ 2 := by
          have hz1 : ‖Q_tan z.1‖ < 1 := z.2
          nlinarith [norm_nonneg (Q_tan z.1)]
        have hnsq : ‖Q_tan z.1 + Real.sqrt (1 - ‖Q_tan z.1‖ ^ 2) • N₀‖ ^ 2 = 1 := by
          rw [hpyth_vec (Q_tan z.1) (Real.sqrt (1 - ‖Q_tan z.1‖ ^ 2)) (hQ_orth z.1),
            Real.sq_sqrt h1pos]
          ring
        nlinarith [norm_nonneg (Q_tan z.1 + Real.sqrt (1 - ‖Q_tan z.1‖ ^ 2) • N₀)]⟩, by
        change 0 < ⟪Q_tan z.1 + Real.sqrt (1 - ‖Q_tan z.1‖ ^ 2) • N₀, N₀⟫_ℝ
        have hN₀_sq : ⟪N₀, N₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hN₀_norm, one_pow]
        rw [inner_add_left, hQ_orth, zero_add, real_inner_smul_left, hN₀_sq, mul_one]
        apply Real.sqrt_pos.mpr
        have hz1 : ‖Q_tan z.1‖ < 1 := z.2
        nlinarith [norm_nonneg (Q_tan z.1)]⟩
      left_inv := fun y ↦ by
        ext1; ext1
        change Q_tan (P (y.1 : ℝ³)) +
          Real.sqrt (1 - ‖Q_tan (P (y.1 : ℝ³))‖ ^ 2) • N₀ = (y.1 : ℝ³)
        have hy1 : ‖(y.1 : ℝ³)‖ = 1 := mem_sphere_zero_iff_norm.mp y.1.2
        have hsq := hpyth (y.1 : ℝ³)
        rw [hy1, one_pow] at hsq
        have hrt : Real.sqrt (1 - ‖Q_tan (P (y.1 : ℝ³))‖ ^ 2) = ⟪(y.1 : ℝ³), N₀⟫_ℝ := by
          rw [show 1 - ‖Q_tan (P (y.1 : ℝ³))‖ ^ 2 = ⟪(y.1 : ℝ³), N₀⟫_ℝ ^ 2 by linarith]
          exact Real.sqrt_sq y.2.le
        rw [hrt]
        exact (hdecomp (y.1 : ℝ³)).symm
      right_inv := fun z ↦ by
        ext1
        change P (Q_tan z.1 + Real.sqrt (1 - ‖Q_tan z.1‖ ^ 2) • N₀) = z.1
        rw [map_add, map_smul, hPQ, hP_N₀, smul_zero, add_zero]
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ mem_B
        exact P.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        have hc1 : Continuous fun z : B_tan ↦ Q_tan z.1 :=
          Q_tan.continuous.comp continuous_subtype_val
        have hc2 : Continuous fun z : B_tan ↦ Real.sqrt (1 - ‖Q_tan z.1‖ ^ 2) :=
          Real.continuous_sqrt.comp (continuous_const.sub (hc1.norm.pow 2))
        exact hc1.add (hc2.smul continuous_const) }
  let Φ : ℝ² → ℝ² := fun u ↦ P (N u)
  have hN_cd : ContDiffAt ℝ 1 N 0 := (contDiffAt_unitNormal hφ_cd0 hφ_nc0).const_smul s
  have hΦ_cd : ContDiffAt ℝ 1 Φ 0 := P.contDiff.contDiffAt.comp 0 hN_cd
  have hΦ_d : HasFDerivAt Φ (fderiv ℝ Φ 0) 0 := (hΦ_cd.differentiableAt (by norm_num)).hasFDerivAt
  have hN_d : HasFDerivAt N (fderiv ℝ N 0) 0 := (hN_cd.differentiableAt (by norm_num)).hasFDerivAt
  have hΦ_neg_def : ∀ v : ℝ², v ≠ 0 → ⟪fderiv ℝ Φ 0 v, v⟫_ℝ < 0 := fun v hv ↦ by
    have hΦ_comp : fderiv ℝ Φ 0 = P.comp (fderiv ℝ N 0) :=
      (P.hasFDerivAt.comp 0 hN_d).fderiv
    rw [hΦ_comp, ContinuousLinearMap.comp_apply, real_inner_comm, hP_adj]
    have h_orth_ev : (fun u ↦ ⟪N u, fderiv ℝ φ u v⟫_ℝ) =ᶠ[𝓝 (0 : ℝ²)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds 0 hδ_pos] with u _
      have hNu : N u ∈ (fderiv ℝ φ u).rangeᗮ :=
        (fderiv ℝ φ u).rangeᗮ.smul_mem s (unitNormal_mem_orthogonal_range_fderiv φ u)
      rw [Submodule.mem_orthogonal] at hNu
      rw [real_inner_comm]
      exact hNu (fderiv ℝ φ u v) ⟨v, rfl⟩
    have htan_d : HasFDerivAt (fun u ↦ fderiv ℝ φ u v)
        ((fderiv ℝ (fderiv ℝ φ) 0).flip v) 0 :=
      hφ_cd0.hasFDerivAt_fderiv_apply (by norm_num) v
    have hprod_d := hN_d.inner ℝ htan_d
    have hprod_zero : fderiv ℝ (fun u ↦ ⟪N u, fderiv ℝ φ u v⟫_ℝ) 0 = 0 := by
      rw [h_orth_ev.fderiv_eq]; simp
    have hval := congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L v) (hprod_d.fderiv.symm.trans hprod_zero)
    simp only [zero_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.flip_apply] at hval
    have hhess : TauCeti.hessianQuadraticForm (fun u ↦ ⟪φ u - x.1, N₀⟫_ℝ) 0 v =
        ⟪N₀, fderiv ℝ (fderiv ℝ φ) 0 v v⟫_ℝ := by
      have hsub : (fun u ↦ ⟪φ u - x.1, N₀⟫_ℝ) = fun u ↦ ⟪φ u - φ 0, N₀⟫_ℝ := by
        simp [hφ0]
      let ℓ : ℝ³ →L[ℝ] ℝ := innerSL ℝ N₀
      have hℓ : (fun u ↦ ⟪φ u - φ 0, N₀⟫_ℝ) = fun u ↦ ℓ (φ u) - ⟪φ 0, N₀⟫_ℝ := by
        ext u; simp [ℓ, inner_sub_left, real_inner_comm]
      have hf_sub : fderiv ℝ (fun u ↦ ℓ (φ u) - ⟪φ 0, N₀⟫_ℝ) = fderiv ℝ (ℓ ∘ φ) := by
        ext u w; rw [fderiv_sub_const]; rfl
      rw [hsub, hℓ, TauCeti.hessianQuadraticForm_apply, hf_sub,
        ← TauCeti.hessianQuadraticForm_apply, ℓ.hessianQuadraticForm_comp_left_apply hφ_cd0 v]
      rfl
    have hpd_val : 0 < TauCeti.hessianQuadraticForm (fun u ↦ ⟪φ u - x.1, N₀⟫_ℝ) 0 v := by
      have hpd' : (TauCeti.hessianQuadraticForm (fun u ↦ ⟪φ u - x.1, N₀⟫_ℝ) 0).PosDef := by
        simpa [N₀, N] using hpd₀
      exact lt_of_le_of_ne (hpd'.nonneg v) (Ne.symm fun h0 ↦ hv (hpd'.anisotropic v h0))
    have heq : ⟪J v, fderiv ℝ N 0 v⟫_ℝ =
        - TauCeti.hessianQuadraticForm (fun u ↦ ⟪φ u - x.1, N₀⟫_ℝ) 0 v := by
      change ⟪N 0, ((fderiv ℝ (fderiv ℝ φ) 0) v) v⟫_ℝ + ⟪(fderiv ℝ N 0) v, J v⟫_ℝ = 0 at hval
      rw [show N 0 = N₀ from rfl, ← hhess] at hval
      rw [real_inner_comm]
      linarith
    linarith
  have hd_inj : Function.Injective (fderiv ℝ Φ 0 : ℝ² →ₗ[ℝ] ℝ²) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hne
    have hlt := hΦ_neg_def v hne
    change ⟪(fderiv ℝ Φ 0 : ℝ² →ₗ[ℝ] ℝ²) v, v⟫_ℝ < 0 at hlt
    rw [hv, inner_zero_left] at hlt
    exact lt_irrefl 0 hlt
  have hd_bij : Function.Bijective (fderiv ℝ Φ 0 : ℝ² →ₗ[ℝ] ℝ²) :=
    ⟨hd_inj, LinearMap.injective_iff_surjective.mp hd_inj⟩
  let dΦ_equiv : ℝ² ≃L[ℝ] ℝ² := (LinearEquiv.ofBijective _ hd_bij).toContinuousLinearEquiv
  have hΦ_d' : HasFDerivAt Φ (dΦ_equiv : ℝ² →L[ℝ] ℝ²) 0 := hΦ_d
  let eΦ := hΦ_cd.toOpenPartialHomeomorph Φ hΦ_d' (by norm_num)
  have h0_src : (0 : ℝ²) ∈ eΦ.source := hΦ_cd.mem_toOpenPartialHomeomorph_source hΦ_d' (by norm_num)
  have hN_cont0 : ContinuousAt (fun u ↦ ⟪N u, N₀⟫_ℝ) 0 :=
    (hN_cd.continuousAt).inner continuousAt_const
  have hN_pos0 : ∀ᶠ u in 𝓝 (0 : ℝ²), 0 < ⟪N u, N₀⟫_ℝ :=
    hN_cont0.eventually (isOpen_Ioi.mem_nhds (by
      change 0 < ⟪N₀, N₀⟫_ℝ; rw [real_inner_self_eq_norm_sq, hN₀_norm]; norm_num))
  have h_nh : ∀ᶠ u in 𝓝 (0 : ℝ²), u ∈ eΦ.source ∧ u ∈ Metric.ball (0 : ℝ²) η ∧ 0 < ⟪N u, N₀⟫_ℝ :=
    Filter.inter_mem (eΦ.open_source.mem_nhds h0_src)
      (Filter.inter_mem (Metric.ball_mem_nhds 0 hη_pos) hN_pos0)
  obtain ⟨η', hη'_pos, hη'⟩ := Metric.eventually_nhds_iff.mp h_nh
  let B₀ : Set ℝ² := Metric.ball (0 : ℝ²) η'
  let U : Set ↥S := Subtype.val ⁻¹' (W ∩ τ ⁻¹' B₀)
  have hU_open : IsOpen U :=
    (hτ_cont.isOpen_inter_preimage hW_open Metric.isOpen_ball).preimage continuous_subtype_val
  have hx_U : x ∈ U := by
    refine ⟨hpW, ?_⟩
    have hτ0 : τ x.1 = 0 := by rw [← hφ0]; exact hτ_φ 0 (Metric.mem_ball_self hδ_pos)
    simp [B₀, hτ0, hη'_pos]
  refine ⟨U, hU_open.mem_nhds hx_U, ?_⟩
  let eΦ' := eΦ.restrOpen B₀ Metric.isOpen_ball
  have heΦ'_src : eΦ'.source = B₀ := by
    rw [eΦ.restrOpen_source B₀ Metric.isOpen_ball]
    exact Set.inter_eq_right.mpr fun u hu ↦ (hη' hu).1
  have hB₀_sub_η : B₀ ⊆ Metric.ball (0 : ℝ²) η := fun u hu ↦ (hη' hu).2.1
  have hB₀_sub_δ : B₀ ⊆ Metric.ball (0 : ℝ²) δ := hB₀_sub_η.trans (Metric.ball_subset_ball hη_le)
  have hφ_contOn : ContinuousOn φ B₀ := fun u hu ↦
    (hφ_cd u (hB₀_sub_δ hu)).continuousAt.continuousWithinAt
  let uToB₀ : U ≃ₜ B₀ :=
    { toFun := fun q ↦ ⟨τ q.1.1, q.2.2⟩
      invFun := fun u ↦ ⟨⟨φ u.1, (hφ_bij.mapsTo (hB₀_sub_δ u.2)).1⟩,
        ⟨(hφ_bij.mapsTo (hB₀_sub_δ u.2)).2, by
          change τ (φ u.1) ∈ B₀
          rw [hτ_φ u.1 (hB₀_sub_δ u.2)]
          exact u.2⟩⟩
      left_inv := fun q ↦ by
        ext1; ext1
        exact hφ_τ q.1.1 ⟨q.1.2, q.2.1⟩
      right_inv := fun u ↦ by
        ext1
        exact hτ_φ u.1 (hB₀_sub_δ u.2)
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have hc : Continuous fun q : U ↦ q.1.1 :=
          continuous_subtype_val.comp continuous_subtype_val
        exact hτ_cont.comp_continuous hc fun q ↦ q.2.1
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact hφ_contOn.comp_continuous continuous_subtype_val fun u ↦ u.2 }
  let g_emb : H_set → ℝ² := (fun z : B_tan ↦ (z : ℝ²)) ∘ eH
  have hg_emb : Topology.IsOpenEmbedding g_emb :=
    hB_open.isOpenEmbedding_subtypeVal.comp eH.isOpenEmbedding
  have hinw_q : ∀ q : U, (inwardNormal S hS q.1 : ℝ³) = N (τ q.1.1) := fun q ↦ by
    have hτq : τ q.1.1 ∈ B₀ := q.2.2
    have hφτ : φ (τ q.1.1) = q.1.1 := hφ_τ q.1.1 ⟨q.1.2, q.2.1⟩
    have huS : φ (τ q.1.1) ∈ S := hφτ.symm ▸ q.1.2
    have hq_eq : q.1 = ⟨φ (τ q.1.1), huS⟩ := Subtype.ext hφτ.symm
    rw [congrArg (fun z : ↥S ↦ (inwardNormal S hS z : ℝ³)) hq_eq]
    exact hinw_eq (τ q.1.1) (hB₀_sub_η hτq) huS
  let f_H : U → H_set := fun q ↦
    ⟨inwardNormal S hS q.1, by
      change 0 < ⟪(inwardNormal S hS q.1 : ℝ³), N₀⟫_ℝ
      rw [hinw_q q]
      exact (hη' q.2.2).2.2⟩
  have hf_comp : g_emb ∘ f_H =
      (fun z : eΦ'.target ↦ (z : ℝ²)) ∘ eΦ'.toHomeomorphSourceTarget ∘
        (Homeomorph.setCongr heΦ'_src.symm) ∘ uToB₀ := by
    funext q
    change P (inwardNormal S hS q.1 : ℝ³) = eΦ' (τ q.1.1)
    rw [hinw_q q]
    have heΦ_coe : (eΦ : ℝ² → ℝ²) = Φ :=
      hΦ_cd.toOpenPartialHomeomorph_coe hΦ_d' (by norm_num)
    change Φ (τ q.1.1) = eΦ (τ q.1.1)
    rw [heΦ_coe]
  have hcomp_emb : Topology.IsOpenEmbedding (g_emb ∘ f_H) := by
    rw [hf_comp]
    exact eΦ'.open_target.isOpenEmbedding_subtypeVal.comp
      (eΦ'.toHomeomorphSourceTarget.isOpenEmbedding.comp
        ((Homeomorph.setCongr heΦ'_src.symm).isOpenEmbedding.comp uToB₀.isOpenEmbedding))
  have hf_H_emb : Topology.IsOpenEmbedding f_H :=
    Topology.IsOpenEmbedding.of_comp f_H hg_emb hcomp_emb
  exact hH_open.isOpenEmbedding_subtypeVal.comp hf_H_emb

/-- Every closed surface `S ⊆ ℝ³` is path-connected. -/
theorem pathConnectedSpace_of_isClosedSurface {S : Set ℝ³} (hS : IsClosedSurface S) :
    PathConnectedSpace ↥S := by
  obtain ⟨C, _⟩ := hS.isEmbeddedSubmanifold.exists_inducedManifold
  have : ConnectedSpace ↥S := isConnected_iff_connectedSpace.mp hS.isConnected
  exact ModelWithCorners.pathConnectedSpace 𝓘(ℝ, Fin 2 → ℝ) ↥S

/-- **Hadamard's theorem for ovaloids**: the inward Gauss map of an ovaloid `S ⊆ ℝ³` is a
homeomorphism onto the Euclidean unit sphere `Metric.sphere (0 : ℝ³) 1`. -/
noncomputable def inwardNormalHomeomorph {S : Set ℝ³} (hS : IsOvaloid S) :
    ↥S ≃ₜ Metric.sphere (0 : ℝ³) 1 :=
  let _ : CompactSpace ↥S := isCompact_iff_compactSpace.mp hS.1.isCompact
  let _ : PathConnectedSpace ↥S := pathConnectedSpace_of_isClosedSurface hS.1
  let _ : SimplyConnectedSpace (Metric.sphere (0 : ℝ³) 1) :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := 2) le_rfl
  (isLocalHomeomorph_inwardNormal hS).toHomeomorphOfIsProperMap
    (continuous_inwardNormal hS).isProperMap

/-- Evaluation formula for `inwardNormalHomeomorph`. -/
theorem inwardNormalHomeomorph_apply {S : Set ℝ³} (hS : IsOvaloid S) (x : ↥S) :
    inwardNormalHomeomorph hS x = inwardNormal S hS x := by
  let _ : CompactSpace ↥S := isCompact_iff_compactSpace.mp hS.1.isCompact
  let _ : PathConnectedSpace ↥S := pathConnectedSpace_of_isClosedSurface hS.1
  let _ : SimplyConnectedSpace (Metric.sphere (0 : ℝ³) 1) :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := 2) le_rfl
  exact IsLocalHomeomorph.toHomeomorphOfIsProperMap_apply (isLocalHomeomorph_inwardNormal hS)
    (continuous_inwardNormal hS).isProperMap x

/-- The inward Gauss map `inwardNormal S hS` of an ovaloid is injective. -/
theorem inwardNormal_injective {S : Set ℝ³} (hS : IsOvaloid S) :
    Function.Injective (inwardNormal S hS) := by
  have heq : inwardNormal S hS = inwardNormalHomeomorph hS :=
    funext fun x ↦ (inwardNormalHomeomorph_apply hS x).symm
  rw [heq]
  exact (inwardNormalHomeomorph hS).injective

/-- The inward Gauss map `inwardNormal S hS` of an ovaloid is surjective onto `S²`. -/
theorem inwardNormal_surjective {S : Set ℝ³} (hS : IsOvaloid S) :
    Function.Surjective (inwardNormal S hS) := by
  have heq : inwardNormal S hS = inwardNormalHomeomorph hS :=
    funext fun x ↦ (inwardNormalHomeomorph_apply hS x).symm
  rw [heq]
  exact (inwardNormalHomeomorph hS).surjective

/-! ### 2. Global Strict Convexity and Tangent Plane Separation -/

private lemma inwardNormal_eq_of_isMinOn {S : Set ℝ³} (hS : IsOvaloid S) {p z ν : ℝ³}
    (hz : z ∈ S) (hν_norm : ‖ν‖ = 1) (hmin : IsMinOn (fun w : ℝ³ ↦ ⟪w - p, ν⟫_ℝ) S z) :
    inwardNormal S hS ⟨z, hz⟩ = ⟨ν, mem_sphere_zero_iff_norm.mpr hν_norm⟩ := by
  have hS2 : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ³) 2 2 S :=
    Manifold.isEmbeddedSubmanifold_mono_regularity (by simp) hS.isEmbeddedSubmanifold
  obtain ⟨φ, δ, W, hδ_pos, _, _, hφ0, hφ_cd, hφ_nc, hφ_bij, _⟩ :=
    exists_sliceChart_param le_rfl hS2 hz
  have hφ_cd0 := hφ_cd 0 (Metric.mem_ball_self hδ_pos)
  have hφ_nc0 := hφ_nc 0 (Metric.mem_ball_self hδ_pos)
  have hφS : ∀ᶠ u in 𝓝 0, φ u ∈ S :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ_pos) fun u hu ↦ (hφ_bij.mapsTo hu).1
  let h : ℝ² → ℝ := fun u ↦ ⟪φ u - z, ν⟫_ℝ
  have hh_min : IsLocalMin h 0 := by
    change ∀ᶠ u in 𝓝 (0 : ℝ²), h 0 ≤ h u
    filter_upwards [hφS] with u huS
    have hle : ⟪z - p, ν⟫_ℝ ≤ ⟪φ u - p, ν⟫_ℝ := hmin huS
    have hdiff : h u - h 0 = ⟪φ u - p, ν⟫_ℝ - ⟪z - p, ν⟫_ℝ := by
      simp only [h, hφ0, sub_self, inner_zero_left, sub_zero]
      rw [show φ u - z = (φ u - p) - (z - p) by abel, inner_sub_left]
    linarith
  have hh_cd : ContDiffAt ℝ 2 h 0 := (hφ_cd0.sub contDiffAt_const).inner ℝ contDiffAt_const
  have hcrit : fderiv ℝ h 0 = 0 := hh_min.fderiv_eq_zero
  have hν_orth : ν ∈ (fderiv ℝ φ 0).rangeᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨v, rfl⟩
    let ℓ : ℝ³ →L[ℝ] ℝ := innerSL ℝ ν
    have hfun : h = fun u ↦ ℓ (φ u) - ⟪z, ν⟫_ℝ := by
      ext u; simp [h, ℓ, inner_sub_left, real_inner_comm]
    have hd : HasFDerivAt h (ℓ.comp (fderiv ℝ φ 0)) 0 := by
      rw [hfun]
      exact (ℓ.hasFDerivAt.comp 0 (hφ_cd0.differentiableAt (by norm_num)).hasFDerivAt).sub_const _
    have hv := congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L v) (hd.fderiv.symm.trans hcrit)
    simpa [ℓ, real_inner_comm] using hv
  have hK : 0 < gaussCurvature φ 0 :=
    (hasA1PlusContactAt_iff_gaussCurvature_pos le_rfl hS2 hφ_cd0 hφ0 hφ_nc0 hφS).mp
      (hS.hasA1PlusContactAt hz)
  have hdet : 0 < (secondFundFormMat φ 0).det := by
    rw [gaussCurvature_eq_det_div hφ_nc0] at hK
    have hI := (firstFundForm_det_pos_iff φ 0).mpr hφ_nc0
    have hm := mul_pos hK hI
    rwa [div_mul_cancel₀ _ hI.ne'] at hm
  set sz : ℝ := ⟪unitNormal φ 0, ν⟫_ℝ
  have hν_eq : ν = sz • unitNormal φ 0 := eq_smul_unitNormal_of_mem_orthogonal hφ_nc0 hν_orth
  have hsz_sq : sz ^ 2 = 1 := by
    have h1 : ‖ν‖ ^ 2 = 1 := by rw [hν_norm, one_pow]
    rw [← real_inner_self_eq_norm_sq, hν_eq, real_inner_smul_left, real_inner_smul_right,
      inner_self_unitNormal_of_ne_zero hφ_nc0] at h1
    linarith
  have hsdet : 0 < (sz • secondFundFormMat φ 0).det := by
    rw [Matrix.det_smul, Fintype.card_fin, hsz_sq, one_mul]; exact hdet
  have h00_nonneg : 0 ≤ (sz • secondFundFormMat φ 0) 0 0 := by
    have hle := hessianQuadraticForm_nonneg_of_isLocalMin hh_cd hh_min (WithLp.toLp 2 ![1, 0])
    have hht := hessianQuadraticForm_height_eq hφ_cd0 hφ_nc0 hν_orth (WithLp.toLp 2 ![1, 0])
    rw [hφ0] at hht
    change TauCeti.hessianQuadraticForm h 0 (WithLp.toLp 2 ![1, 0]) = _ at hht
    rw [hht] at hle
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul] using hle
  have hMpd : (sz • secondFundFormMat φ 0).PosDef :=
    posDef_of_det_pos_of_zero_zero_nonneg ((secondFundFormMat_isSymm hφ_cd0).smul sz) hsdet
      h00_nonneg
  have hQ_pd : (TauCeti.hessianQuadraticForm h 0).PosDef := by
    have hM := hMpd
    rw [QuadraticMap.posDef_iff_nonneg]
    refine ⟨fun v ↦ ?_, fun v hv ↦ ?_⟩
    · have hht := hessianQuadraticForm_height_eq hφ_cd0 hφ_nc0 hν_orth v
      rw [hφ0] at hht
      change TauCeti.hessianQuadraticForm h 0 v = _ at hht
      rw [hht]
      by_cases hv0 : v = 0
      · simp [hv0]
      · have hx : WithLp.ofLp v ≠ 0 := fun h0 ↦ hv0 (by ext i; exact congrFun h0 i)
        simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using
          (hM.dotProduct_mulVec_pos hx).le
    · by_contra hv0
      have hx : WithLp.ofLp v ≠ 0 := fun h0 ↦ hv0 (by ext i; exact congrFun h0 i)
      have hpos : 0 < sz * (WithLp.ofLp v ⬝ᵥ (secondFundFormMat φ 0 *ᵥ WithLp.ofLp v)) := by
        simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using hM.dotProduct_mulVec_pos hx
      have hht := hessianQuadraticForm_height_eq hφ_cd0 hφ_nc0 hν_orth v
      rw [hφ0] at hht
      change TauCeti.hessianQuadraticForm h 0 v = _ at hht
      rw [hht] at hv
      linarith
  have hinw : IsInwardUnitNormal S z ν :=
    ⟨hz, hν_norm, φ, hφ_cd0, hφ0, hφ_nc0, hφS, hν_orth, hQ_pd⟩
  ext1
  exact inwardNormal_eq_of_isInwardUnitNormal hS hinw

/-- Global strict convexity of ovaloids: for any distinct points `p ≠ q` on an ovaloid `S ⊆ ℝ³`,
`q - p` has strictly positive inner product with the inward unit normal at `p`. -/
theorem strictly_convex_of_isOvaloid {S : Set ℝ³} (hS : IsOvaloid S) {p q : ℝ³}
    (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q) :
    0 < ⟪q - p, (inwardNormal S hS ⟨p, hp⟩ : ℝ³)⟫_ℝ := by
  let ν : ℝ³ := (inwardNormal S hS ⟨p, hp⟩ : ℝ³)
  have hν_norm : ‖ν‖ = 1 := norm_inwardNormal hS ⟨p, hp⟩
  have hcont : ContinuousOn (fun w : ℝ³ ↦ ⟪w - p, ν⟫_ℝ) S :=
    ((continuous_id.sub continuous_const).inner continuous_const).continuousOn
  obtain ⟨q₀, hq₀S, hmin⟩ :=
    hS.1.isCompact.exists_isMinOn hS.1.nonempty hcont
  have h_inw := inwardNormal_eq_of_isMinOn hS hq₀S hν_norm hmin
  have hq₀_eq : q₀ = p := by
    have hinj := inwardNormal_injective hS
    have hsp : inwardNormal S hS ⟨q₀, hq₀S⟩ = inwardNormal S hS ⟨p, hp⟩ := by
      rw [h_inw]
    exact congrArg Subtype.val (hinj hsp)
  have hnonneg : 0 ≤ ⟪q - p, ν⟫_ℝ := by
    have hle : ⟪q₀ - p, ν⟫_ℝ ≤ ⟪q - p, ν⟫_ℝ := hmin hq
    simpa [hq₀_eq] using hle
  by_contra hle0
  have hzero : ⟪q - p, ν⟫_ℝ = 0 := le_antisymm (not_lt.mp hle0) hnonneg
  have hmin_q : IsMinOn (fun w : ℝ³ ↦ ⟪w - p, ν⟫_ℝ) S q := by
    intro w hw
    have hle : ⟪q₀ - p, ν⟫_ℝ ≤ ⟪w - p, ν⟫_ℝ := hmin hw
    simpa [hq₀_eq, hzero] using hle
  have h_inwq := inwardNormal_eq_of_isMinOn hS hq hν_norm hmin_q
  have hqp : q = p := by
    have hsp : inwardNormal S hS ⟨q, hq⟩ = inwardNormal S hS ⟨p, hp⟩ := by
      rw [h_inwq]
    exact congrArg Subtype.val (inwardNormal_injective hS hsp)
  exact hpq hqp.symm

/-- For every point `p` of an ovaloid `S ⊆ ℝ³`, the tangent plane `T_p S` meets `S` solely at `p`:
`S ∩ T_p S = {p}` (`\ref{prop:R}` proof step). -/
theorem tangentPlane_inter_eq_singleton_of_isOvaloid {S : Set ℝ³} (hS : IsOvaloid S) {p : ℝ³}
    (hp : p ∈ S) :
    {q ∈ S | ⟪q - p, (inwardNormal S hS ⟨p, hp⟩ : ℝ³)⟫_ℝ = 0} = {p} := by
  ext q
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hq, hzero⟩
    by_contra hne
    have hpos := strictly_convex_of_isOvaloid hS hp hq (Ne.symm hne)
    linarith
  · rintro rfl
    exact ⟨hp, by simp⟩

end Hadamard

end Papers.arxiv_2211_10323
