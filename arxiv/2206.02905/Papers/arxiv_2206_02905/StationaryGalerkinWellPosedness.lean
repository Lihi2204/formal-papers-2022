module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jehanzeb Chaudhry, Zachary Stevens,
   "Adjoint-based Adaptive Multi-Level Monte Carlo for Differential Equations",
   arXiv:2206.02905, https://arxiv.org/abs/2206.02905. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02905.AdjointError
public import PaperLib.Dynamics.NonautonomousDichotomy.LinearPropagator
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Well-Posedness of Stationary Continuous Galerkin and Backward Adjoint ODEs (`arXiv:2206.02905`)

This module proves existence, uniqueness, and non-degenerate witnesses for the stationary
Continuous Galerkin formulation (`IsContinuousGalerkinStationarySolution`) and the backward
linearized and secant-averaged ODE adjoint equations (`IsLinearizedODEAdjointSolutionOn` and
`IsODEAdjointSolutionOn`) in Jehanzeb Chaudhry and Zachary Stevens,
*Adjoint-based Adaptive Multi-Level Monte Carlo for Differential Equations* (`arXiv:2206.02905`),
verified under standard Lean axioms.

## Main declarations

- Stationary Continuous Galerkin Lax–Milgram well-posedness and witnesses (Section 5.1):
  `existsUnique_isContinuousGalerkinStationarySolution`,
  `existsUnique_isContinuousGalerkinStationarySolution_of_bounded`,
  `existsUnique_isContinuousGalerkinStationarySolution_of_finiteDimensional`,
  `exists_continuousGalerkin_stationary_witness`.
- Backward linearized and secant-averaged ODE adjoint well-posedness (Section 3.2):
  `Papers.arxiv_2206_02905.exists_isLinearizedODEAdjointSolutionOn`,
  `Papers.arxiv_2206_02905.eqOn_of_isLinearizedODEAdjointSolutionOn`,
  `Papers.arxiv_2206_02905.exists_isLinearizedODEAdjointSolutionOn_affine`,
  `Papers.arxiv_2206_02905.exists_isLinearizedODEAdjointSolutionOn_of_continuousOn`,
  `Papers.arxiv_2206_02905.exists_isODEAdjointSolutionOn`,
  `Papers.arxiv_2206_02905.eqOn_of_isODEAdjointSolutionOn`.

## Source correspondence

- `main.tex` (`arXiv:2206.02905`), Section 5.1 (`main.tex:540-553`):
  stationary Continuous Galerkin well-posedness on coercive Hilbert/finite-element subspaces and
  `P1` Lagrange/hat-function finite element spaces.
- `main.tex:293-305`: existence and uniqueness of solutions to the
  backward-in-time linearized and secant-averaged adjoint ODE systems on `[0, t*]`.

## Formalization notes

See `Papers/arxiv_2206_02905/README.md` (`## Formalization Notes`) for documented statement
discrepancies and machine-checked counterexamples.
-/

public section

namespace Papers.arxiv_2206_02905

open MeasureTheory Set TopologicalSpace Filter
open scoped RealInnerProductSpace Topology ContDiff ENNReal

/-! ### 1. Stationary Continuous Galerkin Lax–Milgram Well-Posedness -/

section StationaryGalerkin

private theorem existsUnique_isContinuousGalerkinStationarySolution_subspace
    {W G H : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Vh : Submodule ℝ W) [CompleteSpace ↥Vh]
    {D₁ D₂ : W →ₗ[ℝ] G} {j : W →ₗ[ℝ] H}
    (D₁_sub D₂_sub : ↥Vh →L[ℝ] G) (j_sub : ↥Vh →L[ℝ] H)
    (hD₁ : ∀ v : ↥Vh, D₁_sub v = D₁ (v : W))
    (hD₂ : ∀ v : ↥Vh, D₂_sub v = D₂ (v : W))
    (hj : ∀ v : ↥Vh, j_sub v = j (v : W))
    {α : ℝ} (hα : 0 < α) (hcoerc : ∀ v : ↥Vh, α * ‖v‖ ^ 2 ≤ ⟪D₁_sub v, D₂_sub v⟫)
    (f : H) :
    ∃! U : W, IsContinuousGalerkinStationarySolution Vh D₁ D₂ j f U := by
  let B : ↥Vh →L[ℝ] ↥Vh →L[ℝ] ℝ :=
    ContinuousLinearMap.bilinearComp (innerSL ℝ : G →L[ℝ] G →L[ℝ] ℝ) D₁_sub D₂_sub
  have hB : IsCoercive B := by
    refine ⟨α, hα, fun v ↦ ?_⟩
    have hBv : B v v = ⟪D₁_sub v, D₂_sub v⟫ := rfl
    rw [hBv]
    calc
      α * ‖v‖ * ‖v‖ = α * ‖v‖ ^ 2 := by ring
      _ ≤ ⟪D₁_sub v, D₂_sub v⟫ := hcoerc v
  let ℓ : StrongDual ℝ ↥Vh := (innerSL ℝ f).comp j_sub
  obtain ⟨u₀, hu₀, huniq₀⟩ := hB.existsUnique_forall_eq ℓ
  refine ⟨(u₀ : W), ?_, ?_⟩
  · dsimp only
    rw [isContinuousGalerkinStationarySolution_iff]
    refine ⟨u₀.2, fun v hv ↦ ?_⟩
    have heq := hu₀ ⟨v, hv⟩
    change ⟪D₁_sub u₀, D₂_sub ⟨v, hv⟩⟫ = ⟪f, j_sub ⟨v, hv⟩⟫ at heq
    rwa [hD₁ u₀, hD₂ ⟨v, hv⟩, hj ⟨v, hv⟩] at heq
  · intro U hU
    rw [isContinuousGalerkinStationarySolution_iff] at hU
    have hU_sub : ∀ v : ↥Vh, B ⟨U, hU.1⟩ v = ℓ v := by
      intro v
      change ⟪D₁_sub ⟨U, hU.1⟩, D₂_sub v⟫ = ⟪f, j_sub v⟫
      rw [hD₁ ⟨U, hU.1⟩, hD₂ v, hj v]
      exact hU.2 (v : W) v.2
    exact congrArg Subtype.val (huniq₀ ⟨U, hU.1⟩ hU_sub)

/-- Lax–Milgram existence and uniqueness for the stationary Continuous Galerkin formulation on a
complete inner-product subspace `V_h ≤ W` with continuous linear operators `D₁, D₂, j`. -/
theorem existsUnique_isContinuousGalerkinStationarySolution
    {W G H : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Vh : Submodule ℝ W) [CompleteSpace ↥Vh]
    (D₁ D₂ : W →L[ℝ] G) (j : W →L[ℝ] H)
    {α : ℝ} (hα : 0 < α) (hcoerc : ∀ v ∈ Vh, α * ‖v‖ ^ 2 ≤ ⟪D₁ v, D₂ v⟫)
    (f : H) :
    ∃! U : W, IsContinuousGalerkinStationarySolution Vh
      (D₁ : W →ₗ[ℝ] G) (D₂ : W →ₗ[ℝ] G) (j : W →ₗ[ℝ] H) f U :=
  existsUnique_isContinuousGalerkinStationarySolution_subspace Vh
    (D₁.comp Vh.subtypeL) (D₂.comp Vh.subtypeL) (j.comp Vh.subtypeL)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    hα (fun v ↦ hcoerc (v : W) v.2) f

/-- Lax–Milgram existence and uniqueness for the stationary Continuous Galerkin formulation when
the unbundled linear operators `D₁, D₂, j` are bounded on the complete subspace `V_h`. -/
theorem existsUnique_isContinuousGalerkinStationarySolution_of_bounded
    {W G H : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Vh : Submodule ℝ W) [CompleteSpace ↥Vh]
    (D₁ D₂ : W →ₗ[ℝ] G) (j : W →ₗ[ℝ] H)
    (hD₁ : ∃ C₁ : ℝ, ∀ v ∈ Vh, ‖D₁ v‖ ≤ C₁ * ‖v‖)
    (hD₂ : ∃ C₂ : ℝ, ∀ v ∈ Vh, ‖D₂ v‖ ≤ C₂ * ‖v‖)
    (hj : ∃ Cj : ℝ, ∀ v ∈ Vh, ‖j v‖ ≤ Cj * ‖v‖)
    {α : ℝ} (hα : 0 < α) (hcoerc : ∀ v ∈ Vh, α * ‖v‖ ^ 2 ≤ ⟪D₁ v, D₂ v⟫)
    (f : H) :
    ∃! U : W, IsContinuousGalerkinStationarySolution Vh D₁ D₂ j f U := by
  obtain ⟨C₁, hC₁⟩ := hD₁
  obtain ⟨C₂, hC₂⟩ := hD₂
  obtain ⟨Cj, hCj⟩ := hj
  exact existsUnique_isContinuousGalerkinStationarySolution_subspace Vh
    ((D₁.comp Vh.subtype).mkContinuous C₁ fun v ↦ hC₁ (v : W) v.2)
    ((D₂.comp Vh.subtype).mkContinuous C₂ fun v ↦ hC₂ (v : W) v.2)
    ((j.comp Vh.subtype).mkContinuous Cj fun v ↦ hCj (v : W) v.2)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    hα (fun v ↦ hcoerc (v : W) v.2) f

/-- Finite-dimensional existence and uniqueness for the stationary Continuous Galerkin formulation
on any finite-dimensional subspace `V_h ≤ W` with strictly positive diagonal `⟪D₁ v, D₂ v⟫ > 0`
for `v ∈ V_h \ {0}`. -/
theorem existsUnique_isContinuousGalerkinStationarySolution_of_finiteDimensional
    {W G H : Type*} [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Vh : Submodule ℝ W) [FiniteDimensional ℝ Vh]
    (D₁ D₂ : W →ₗ[ℝ] G) (j : W →ₗ[ℝ] H)
    (hpos : ∀ v ∈ Vh, v ≠ 0 → 0 < ⟪D₁ v, D₂ v⟫)
    (f : H) :
    ∃! U : W, IsContinuousGalerkinStationarySolution Vh D₁ D₂ j f U := by
  let b := Module.finBasis ℝ ↥Vh
  let e : ↥Vh ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ ↥Vh)) :=
    b.equivFun.trans (WithLp.linearEquiv 2 ℝ (Fin (Module.finrank ℝ ↥Vh) → ℝ)).symm
  let D₁E : EuclideanSpace ℝ (Fin (Module.finrank ℝ ↥Vh)) →L[ℝ] G :=
    ((D₁.comp Vh.subtype).comp e.symm.toLinearMap).toContinuousLinearMap
  let D₂E : EuclideanSpace ℝ (Fin (Module.finrank ℝ ↥Vh)) →L[ℝ] G :=
    ((D₂.comp Vh.subtype).comp e.symm.toLinearMap).toContinuousLinearMap
  let jE : EuclideanSpace ℝ (Fin (Module.finrank ℝ ↥Vh)) →L[ℝ] H :=
    ((j.comp Vh.subtype).comp e.symm.toLinearMap).toContinuousLinearMap
  have hposE : ∀ x : EuclideanSpace ℝ (Fin (Module.finrank ℝ ↥Vh)),
      x ≠ 0 → 0 < ⟪D₁E x, D₂E x⟫ := by
    intro x hx
    have hsub_ne : (e.symm x : W) ≠ 0 := by
      intro hzero
      apply hx
      exact e.symm.injective ((Subtype.ext hzero : e.symm x = 0).trans (map_zero e.symm).symm)
    exact hpos (e.symm x : W) (e.symm x).2 hsub_ne
  have hex_coerc : ∃ α : ℝ, 0 < α ∧
      ∀ x : EuclideanSpace ℝ (Fin (Module.finrank ℝ ↥Vh)), α * ‖x‖ ^ 2 ≤ ⟪D₁E x, D₂E x⟫ := by
    rcases subsingleton_or_nontrivial (EuclideanSpace ℝ (Fin (Module.finrank ℝ ↥Vh))) with
      hsub | hnt
    · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
      rw [Subsingleton.elim x 0]; simp [D₁E, D₂E]
    · have hcomp : IsCompact
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ ↥Vh))) 1) :=
        isCompact_sphere 0 1
      have hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ ↥Vh))) 1).Nonempty :=
        NormedSpace.sphere_nonempty.mpr zero_le_one
      have hcont : Continuous
          (fun x : EuclideanSpace ℝ (Fin (Module.finrank ℝ ↥Vh)) ↦ ⟪D₁E x, D₂E x⟫) :=
        D₁E.continuous.inner D₂E.continuous
      obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
      rw [mem_sphere_zero_iff_norm] at hx₀_mem
      have hx₀_ne : x₀ ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hx₀_mem; norm_num at hx₀_mem
      refine ⟨⟪D₁E x₀, D₂E x₀⟫, hposE x₀ hx₀_ne, fun x ↦ ?_⟩
      by_cases hx : x = 0
      · subst hx; simp [D₁E, D₂E]
      · have hnorm_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
        let y := ‖x‖⁻¹ • x
        have hy_mem : y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ ↥Vh))) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), inv_mul_cancel₀ hnorm_ne]
        have hle : ⟪D₁E x₀, D₂E x₀⟫ ≤ ⟪D₁E y, D₂E y⟫ := hx₀_min hy_mem
        have hscale : ⟪D₁E y, D₂E y⟫ = (‖x‖⁻¹) ^ 2 * ⟪D₁E x, D₂E x⟫ := by
          simp only [y, map_smul, inner_smul_left, inner_smul_right, conj_trivial]; ring
        rw [hscale] at hle
        have hmul := mul_le_mul_of_nonneg_right hle (sq_pos_of_ne_zero hnorm_ne).le
        have hcancel : (‖x‖⁻¹) ^ 2 * ⟪D₁E x, D₂E x⟫ * ‖x‖ ^ 2 = ⟪D₁E x, D₂E x⟫ := by
          field_simp [hnorm_ne]
        linarith
  obtain ⟨α, hα, hcoerc⟩ := hex_coerc
  obtain ⟨xSol, hxSol, huniqE⟩ :=
    existsUnique_isContinuousGalerkinStationarySolution
      (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ ↥Vh))))
      D₁E D₂E jE hα (fun x _ ↦ hcoerc x) f
  refine ⟨(e.symm xSol : W), ?_, ?_⟩
  · dsimp only
    rw [isContinuousGalerkinStationarySolution_iff] at hxSol ⊢
    refine ⟨(e.symm xSol).2, fun v hv ↦ ?_⟩
    simpa [D₁E, D₂E, jE] using hxSol.2 (e ⟨v, hv⟩) trivial
  · intro U hU
    rw [isContinuousGalerkinStationarySolution_iff] at hU
    have hxU : IsContinuousGalerkinStationarySolution
        (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ ↥Vh))))
        (D₁E : EuclideanSpace ℝ (Fin (Module.finrank ℝ ↥Vh)) →ₗ[ℝ] G)
        (D₂E : EuclideanSpace ℝ (Fin (Module.finrank ℝ ↥Vh)) →ₗ[ℝ] G)
        (jE : EuclideanSpace ℝ (Fin (Module.finrank ℝ ↥Vh)) →ₗ[ℝ] H) f (e ⟨U, hU.1⟩) := by
      rw [isContinuousGalerkinStationarySolution_iff]
      refine ⟨trivial, fun y _ ↦ ?_⟩
      simpa [D₁E, D₂E, jE] using hU.2 (e.symm y : W) (e.symm y).2
    have heq_sub : (⟨U, hU.1⟩ : ↥Vh) = e.symm xSol := by
      simpa using congrArg e.symm (huniqE (e ⟨U, hU.1⟩) hxU)
    exact congrArg Subtype.val heq_sub

section Witness

open TauCeti

private noncomputable def unitHatFun (x : ℝ) : ℝ :=
  max 0 (min (2 * x) (2 - 2 * x))

private lemma unitHatFun_lipschitz : LipschitzWith 2 unitHatFun := by
  have h1 : LipschitzWith 2 (fun x : ℝ ↦ 2 * x) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, Real.dist_eq]
    have habs : |2 * x - 2 * y| = 2 * |x - y| := by rw [← mul_sub, abs_mul]; norm_num
    simpa [NNReal.coe_ofNat] using habs.le
  have h2 : LipschitzWith 2 (fun x : ℝ ↦ 2 - 2 * x) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, Real.dist_eq]
    have habs : |(2 - 2 * x) - (2 - 2 * y)| = 2 * |x - y| := by
      have hsub : (2 - 2 * x) - (2 - 2 * y) = (-2) * (x - y) := by ring
      rw [hsub, abs_mul]; norm_num
    simpa [NNReal.coe_ofNat] using habs.le
  have hmin : LipschitzWith 2 (fun x : ℝ ↦ min (2 * x) (2 - 2 * x)) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have hdist : dist (min (2 * x) (2 - 2 * x)) (min (2 * y) (2 - 2 * y)) ≤
        max (dist (2 * x) (2 * y)) (dist (2 - 2 * x) (2 - 2 * y)) := by
      rw [Real.dist_eq, Real.dist_eq, Real.dist_eq]
      exact abs_min_sub_min_le_max _ _ _ _
    exact hdist.trans (max_le (h1.dist_le_mul x y) (h2.dist_le_mul x y))
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hdist : dist (unitHatFun x) (unitHatFun y) ≤
      max (dist (0 : ℝ) 0) (dist (min (2 * x) (2 - 2 * x)) (min (2 * y) (2 - 2 * y))) := by
    rw [unitHatFun, unitHatFun, Real.dist_eq, Real.dist_eq, Real.dist_eq]
    exact abs_max_sub_max_le_max _ _ _ _
  simp only [dist_self, max_eq_right dist_nonneg] at hdist
  exact hdist.trans (hmin.dist_le_mul x y)

private lemma unitHatFun_eq_of_mem_Icc_left {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    unitHatFun x = 2 * x := by
  simp [unitHatFun, min_eq_left (by linarith : 2 * x ≤ 2 - 2 * x),
    max_eq_right (by linarith : (0 : ℝ) ≤ 2 * x)]

private lemma unitHatFun_eq_of_mem_Icc_right {x : ℝ} (hx0 : 1 / 2 ≤ x) (hx1 : x ≤ 1) :
    unitHatFun x = 2 - 2 * x := by
  simp [unitHatFun, min_eq_right (by linarith : 2 - 2 * x ≤ 2 * x),
    max_eq_right (by linarith : (0 : ℝ) ≤ 2 - 2 * x)]

private lemma unitHatFun_hasDerivAt {x : ℝ} (hx0 : 0 < x) (hxHalf : x ≠ 1 / 2) (hx1 : x < 1) :
    HasDerivAt unitHatFun (if x < 1 / 2 then (2 : ℝ) else -2) x := by
  rcases lt_or_gt_of_ne hxHalf with hlt | hgt
  · have hnhds : ∀ᶠ t in 𝓝 x, unitHatFun t = 2 * t := by
      filter_upwards [Ioo_mem_nhds hx0 hlt] with t ht
      exact unitHatFun_eq_of_mem_Icc_left ht.1.le ht.2.le
    have hd : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    rw [ite_eq_left_iff.mpr fun h ↦ (h hlt).elim]
    exact hd.congr_of_eventuallyEq hnhds
  · have hnhds : ∀ᶠ t in 𝓝 x, unitHatFun t = 2 - 2 * t := by
      filter_upwards [Ioo_mem_nhds hgt hx1] with t ht
      exact unitHatFun_eq_of_mem_Icc_right ht.1.le ht.2.le
    have hd : HasDerivAt (fun t : ℝ ↦ 2 - 2 * t) (-2) x := by
      simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).const_sub (2 : ℝ)
    rw [ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hgt.le h).elim]
    exact hd.congr_of_eventuallyEq hnhds

private lemma integral_Ioo_zero_one_split {g : ℝ → ℝ}
    (hint1 : IntervalIntegrable g volume 0 (1 / 2))
    (hint2 : IntervalIntegrable g volume (1 / 2) 1) :
    ∫ x in Ioo (0 : ℝ) 1, g x ∂volume =
      (∫ x in (0 : ℝ)..(1 / 2), g x) + ∫ x in (1 / 2 : ℝ)..1, g x := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm

private lemma ibp_unitInterval_testFun_local
    (φ : TestFunction (⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ) ℝ ⊤) :
    ∫ x in Ioo (0 : ℝ) 1, (1 - 2 * x) * deriv (φ : ℝ → ℝ) x ∂volume =
      ∫ x in Ioo (0 : ℝ) 1, 2 * (φ : ℝ → ℝ) x ∂volume := by
  let g : ℝ → ℝ := fun x ↦ (1 - 2 * x) * (φ : ℝ → ℝ) x
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt g ((-2) * (φ : ℝ → ℝ) x + (1 - 2 * x) * deriv (φ : ℝ → ℝ) x) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - 2 * t) (-2) x := by
      simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).const_sub 1
    exact h1.mul ((φ.contDiff.differentiable (by simp)).differentiableAt.hasDerivAt)
  have hcont :
      Continuous fun x ↦ (-2) * (φ : ℝ → ℝ) x + (1 - 2 * x) * deriv (φ : ℝ → ℝ) x :=
    (continuous_const.mul φ.continuous).add
      ((continuous_const.sub (continuous_const.mul continuous_id)).mul
        (φ.contDiff.continuous_deriv (by simp)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    hcont.continuousOn.intervalIntegrable
  have hφ0 : (φ : ℝ → ℝ) 0 = 0 := by
    by_contra hne
    have hsub := φ.tsupport_subset (subset_tsupport _ hne); simp at hsub
  have hφ1 : (φ : ℝ → ℝ) 1 = 0 := by
    by_contra hne
    have hsub := φ.tsupport_subset (subset_tsupport _ hne); simp at hsub
  have hg_zero : g 1 - g 0 = 0 := by simp [g, hφ0, hφ1]
  rw [hg_zero, intervalIntegral.integral_of_le (by norm_num),
    MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc
  have hintA : IntegrableOn (fun x ↦ (-2) * (φ : ℝ → ℝ) x) (Ioo (0 : ℝ) 1) volume :=
    (continuous_const.mul φ.continuous).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hintB : IntegrableOn (fun x ↦ (1 - 2 * x) * deriv (φ : ℝ → ℝ) x) (Ioo (0 : ℝ) 1) volume :=
    ((continuous_const.sub (continuous_const.mul continuous_id)).mul
      (φ.contDiff.continuous_deriv (by simp))).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  rw [integral_add hintA hintB] at hftc
  have hneg : ∫ x in Ioo (0 : ℝ) 1, (-2) * (φ : ℝ → ℝ) x ∂volume =
      -(∫ x in Ioo (0 : ℝ) 1, 2 * (φ : ℝ → ℝ) x ∂volume) := by
    rw [← integral_neg]; refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_; ring
  linarith

private lemma unitInterval_lagrange_span_le :
    Submodule.span ℝ {(fun x : ℝ ↦ 1 - x), (fun x : ℝ ↦ x)} ≤
      continuousLagrangeFESpace ℝ (Icc (0 : ℝ) 1) {Icc (0 : ℝ) 1} 1 := by
  have hC : MvPolynomial.C (1 : ℝ) ∈ MvPolynomial.restrictTotalDegree (Fin 1) ℝ 1 := by
    rw [← MvPolynomial.monomial_zero']
    exact MvPolynomial.monomial_mem_restrictTotalDegree (by simp [Finsupp.degree]) (1 : ℝ)
  have hX : MvPolynomial.X (0 : Fin 1) ∈ MvPolynomial.restrictTotalDegree (Fin 1) ℝ 1 := by
    change MvPolynomial.monomial (Finsupp.single (0 : Fin 1) 1) (1 : ℝ) ∈
      MvPolynomial.restrictTotalDegree (Fin 1) ℝ 1
    exact MvPolynomial.monomial_mem_restrictTotalDegree
      (by rw [Finsupp.degree_single]) (1 : ℝ)
  rw [Submodule.span_le]
  intro v hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  change v ∈ continuousLagrangeFESpace ℝ (Icc (0 : ℝ) 1) {Icc (0 : ℝ) 1} 1
  rw [mem_continuousLagrangeFESpace_iff]
  rcases hv with rfl | rfl
  · refine ⟨(continuous_const.sub continuous_id).continuousOn, fun τ hτ ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hτ; subst hτ
    refine ⟨fun x : ℝ ↦ 1 - x, ?_, fun _ _ ↦ rfl⟩
    rw [Module.mem_polyFunSubmodule_iff_of_linearEquiv (LinearEquiv.funUnique (Fin 1) ℝ ℝ).symm]
    exact ⟨MvPolynomial.C 1 - MvPolynomial.X 0, Submodule.sub_mem _ hC hX, fun x ↦ by simp⟩
  · refine ⟨continuous_id.continuousOn, fun τ hτ ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hτ; subst hτ
    refine ⟨fun x : ℝ ↦ x, ?_, fun _ _ ↦ rfl⟩
    rw [Module.mem_polyFunSubmodule_iff_of_linearEquiv (LinearEquiv.funUnique (Fin 1) ℝ ℝ).symm]
    exact ⟨MvPolynomial.X 0, hX, fun x ↦ by simp⟩

private lemma exists_unitHatW1p0 :
    ∃ hat0 : W1p0 volume (⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ) 2,
      (W1p.value (hat0 : W1p volume (⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ) 2)
        =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] unitHatFun) ∧
      (W1p.gradient (hat0 : W1p volume (⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ) 2)
        =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦ if x < 1 / 2 then (2 : ℝ) else -2) := by
  let Ω₀ : Opens ℝ := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
  let gHat : ℝ → ℝ := fun x ↦ if x < 1 / 2 then (2 : ℝ) else -2
  have hfin : IsFiniteMeasure (volume.restrict (Ω₀ : Set ℝ)) := ⟨by simp [Ω₀, Real.volume_Ioo]⟩
  have hHat_memLp : MemLp unitHatFun 2 (volume.restrict (Ω₀ : Set ℝ)) :=
    @MemLp.of_bound _ _ _ _ _ _ hfin _ unitHatFun_lipschitz.continuous.aestronglyMeasurable 2
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        have h1 : |unitHatFun x - unitHatFun 0| ≤ 2 * |x - 0| := by
          simpa [Real.dist_eq, NNReal.coe_ofNat] using unitHatFun_lipschitz.dist_le_mul x 0
        have h0 : unitHatFun 0 = 0 := by simp [unitHatFun]
        rw [h0, sub_zero, sub_zero] at h1
        by_cases hx : |x| ≤ 1
        · linarith
        · push Not at hx
          have hle : unitHatFun x ≤ 1 := by
            dsimp [unitHatFun]; apply max_le zero_le_one
            rcases le_total x (1 / 2) with h | h
            · exact (min_le_left _ _).trans (by linarith)
            · exact (min_le_right _ _).trans (by linarith)
          rw [abs_of_nonneg (le_max_left _ _)]; linarith)
  have hgHat_meas : Measurable gHat :=
    Measurable.ite measurableSet_Iio measurable_const measurable_const
  have hgHat_memLp : MemLp (fun x ↦ innerSL ℝ (gHat x)) 2 (volume.restrict (Ω₀ : Set ℝ)) :=
    @MemLp.of_bound _ _ _ _ _ _ hfin _
      (((innerSL ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).continuous.measurable).comp hgHat_meas).aestronglyMeasurable
      2 (Filter.Eventually.of_forall fun x ↦ by
        rw [innerSL_apply_norm, Real.norm_eq_abs]; dsimp [gHat]; split_ifs <;> norm_num)
  have hHat_deriv : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ (Ω₀ : Set ℝ) →
      HasFDerivAt unitHatFun (innerSL ℝ (gHat x)) x := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (1 / 2 : ℝ))] with x hx hxΩ
    have hd : HasDerivAt unitHatFun (gHat x) x :=
      unitHatFun_hasDerivAt hxΩ.1 (by simpa using hx) hxΩ.2
    convert hd.hasFDerivAt using 1; ext; simp
  obtain ⟨hatW1p, hhat_val, hhat_grad⟩ :=
    W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hHat_memLp hgHat_memLp
      (LocallyLipschitzOn.hasWeakFDerivOn
        unitHatFun_lipschitz.locallyLipschitz.locallyLipschitzOn hHat_deriv)
  have hhat_grad' : W1p.gradient hatW1p =ᵐ[volume.restrict (Ω₀ : Set ℝ)] gHat := by
    filter_upwards [hhat_grad] with x hx
    rw [hx]
    simpa using InnerProductSpace.toDual_symm_apply (x := (1 : ℝ)) (y := innerSL ℝ (gHat x))
  have hhat_front : ∀ x ∈ frontier (Ω₀ : Set ℝ), unitHatFun x = 0 := by
    intro x hx
    have hx' : x ∈ frontier (Ioo (0 : ℝ) 1) := hx
    rw [frontier_Ioo (by norm_num : (0 : ℝ) < 1)] at hx'
    rcases hx' with rfl | rfl <;> simp [unitHatFun]
  have hhat_mem0 : hatW1p ∈ w1p0Submodule volume Ω₀ 2 :=
    W1p.mem_w1p0Submodule_of_continuousOn_closure (by simp) (Metric.isBounded_Ioo 0 1)
      unitHatFun_lipschitz.continuous.continuousOn hhat_front hhat_val
  exact ⟨⟨hatW1p, hhat_mem0⟩, hhat_val, hhat_grad'⟩

private lemma unitInterval_quad_variational
    {f : Lp ℝ 2 (volume.restrict ((⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ))}
    {u0 : W1p volume (⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ) 2}
    (hf : f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ (4 : ℝ))
    (hu_grad : W1p.gradient u0 =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦ 2 * (1 - 2 * x))
    (v : W1p0 volume (⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ) 2) :
    ⟪W1p.gradientL u0, W1p.gradientL (v : W1p volume _ 2)⟫ =
      ⟪f, W1p.valueL (v : W1p volume _ 2)⟫ := by
  let Ω₀ : Opens ℝ := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
  have hclosed : IsClosed {w : W1p volume Ω₀ 2 |
      ⟪W1p.gradientL u0, W1p.gradientL w⟫ = ⟪f, W1p.valueL w⟫} :=
    isClosed_eq ((innerSL ℝ (W1p.gradientL u0)).continuous.comp W1p.gradientL.continuous)
      ((innerSL ℝ f).continuous.comp W1p.valueL.continuous)
  have htest : ∀ ψt : TestFunction Ω₀ ℝ ⊤,
      W1p.ofTestFunctionₗ volume Ω₀ 2 ψt ∈
        {w : W1p volume Ω₀ 2 | ⟪W1p.gradientL u0, W1p.gradientL w⟫ = ⟪f, W1p.valueL w⟫} := by
    intro ψt
    change ⟪W1p.gradientL u0, W1p.gradientL (W1p.ofTestFunctionₗ volume Ω₀ 2 ψt)⟫ =
      ⟪f, W1p.valueL (W1p.ofTestFunctionₗ volume Ω₀ 2 ψt)⟫
    simp only [W1p.gradientL_apply, W1p.valueL_apply]
    rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
    have hgrad_test :
        W1p.gradient (W1p.ofTestFunctionₗ volume Ω₀ 2 ψt)
          =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦ deriv (ψt : ℝ → ℝ) x := by
      rw [W1p.gradient_ofTestFunctionₗ]
      filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 ψt] with x hx
      rw [hx]
      have hhd := ((ψt.contDiff.differentiable (by simp)) x).hasDerivAt
      have hfg : fderiv ℝ (ψt : ℝ → ℝ) x 1 = deriv (ψt : ℝ → ℝ) x := by
        rw [hhd.hasFDerivAt.fderiv]; simp
      simpa [mul_one] using
        (inner_gradient_left (f := (ψt : ℝ → ℝ)) (x := x) (y := 1)).trans hfg
    have hlhs : ∫ x in Ioo (0 : ℝ) 1,
        ⟪W1p.gradient u0 x, W1p.gradient (W1p.ofTestFunctionₗ volume Ω₀ 2 ψt) x⟫ ∂volume =
        2 * ∫ x in Ioo (0 : ℝ) 1, (1 - 2 * x) * deriv (ψt : ℝ → ℝ) x ∂volume := by
      rw [← integral_const_mul]; refine integral_congr_ae ?_
      filter_upwards [hu_grad, hgrad_test] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, conj_trivial]; ring
    have hrhs : ∫ x in Ioo (0 : ℝ) 1,
        ⟪f x, W1p.value (W1p.ofTestFunctionₗ volume Ω₀ 2 ψt) x⟫ ∂volume =
        2 * ∫ x in Ioo (0 : ℝ) 1, 2 * (ψt : ℝ → ℝ) x ∂volume := by
      rw [← integral_const_mul]; refine integral_congr_ae ?_
      filter_upwards [hf, W1p.value_ofTestFunctionₗ_ae (mu := volume)
        (Omega := Ω₀) (p := 2) ψt] with x hx1 hx2
      have hxf : (f : ℝ → ℝ) x = 4 := hx1
      rw [hxf, hx2, RCLike.inner_apply, conj_trivial]; ring
    exact hlhs.trans ((congrArg (2 * ·) (ibp_unitInterval_testFun_local ψt)).trans hrhs.symm)
  exact w1p0Submodule_subset_of_isClosed hclosed htest v.2

private lemma unitInterval_quad_qoi
    {ψ : Lp ℝ 2 (volume.restrict ((⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ))}
    {u : W1p0 volume (⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ) 2}
    (hψ : ψ =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ (2 : ℝ))
    (hu_val :
      W1p.value (u : W1p volume (⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ) 2)
        =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦ 2 * x * (1 - x)) :
    stationaryStandardQoI
      (W1p0.valueL (mu := volume) (Omega := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 2)).toLinearMap
      ψ u = 2 / 3 := by
  rw [stationaryStandardQoI_apply, MeasureTheory.L2.inner_def]
  have hcongr : ∫ x in Ioo (0 : ℝ) 1,
      ⟪(W1p0.valueL (mu := volume) (Omega := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 2)).toLinearMap
        u x, ψ x⟫ ∂volume =
      ∫ x in Ioo (0 : ℝ) 1, (2 * x * (1 - x)) * 2 ∂volume := by
    refine integral_congr_ae ?_
    filter_upwards [hu_val, hψ] with x hx1 hx2
    have hju :
        ((W1p0.valueL (mu := volume) (Omega := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 2)).toLinearMap
          u : ℝ → ℝ) x = 2 * x * (1 - x) := by
      rw [ContinuousLinearMap.coe_coe, W1p0.valueL_apply]
      exact hx1
    have hxψ : (ψ : ℝ → ℝ) x = 2 := hx2
    rw [hju, hxψ, RCLike.inner_apply, conj_trivial, mul_comm]
  change (∫ x in Ioo (0 : ℝ) 1,
    ⟪(W1p0.valueL (mu := volume) (Omega := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 2)).toLinearMap
      u x, ψ x⟫ ∂volume) = 2 / 3
  rw [hcongr, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num)]
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2 - 4 / 3 * t ^ 3) ((2 * x * (1 - x)) * 2) x := by
    intro x _
    convert ((hasDerivAt_pow 2 x).const_mul (2 : ℝ)).sub
      ((hasDerivAt_pow 3 x).const_mul (4 / 3 : ℝ)) using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((continuous_const.mul continuous_id).mul
      (continuous_const.sub continuous_id)).mul continuous_const).continuousOn.intervalIntegrable]
  norm_num

private lemma w1p0_valueL_eq_w1p_valueL {Ω : Opens ℝ} (v : W1p0 volume Ω 2) :
    W1p0.valueL.toLinearMap v = W1p.valueL (v : W1p volume Ω 2) := by
  change W1p0.valueL v = W1p.valueL (v : W1p volume Ω 2)
  rw [W1p0.valueL_apply, W1p.valueL_apply]

private lemma isStationaryAdjointVariationalSolution_of_primal_twice
    {W G H : Type*} [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {D : W →ₗ[ℝ] G} {j : W →ₗ[ℝ] H} {f ψ : H} {u : W}
    (hu : IsStationaryVariationalSolution D D j f u)
    (hf : f = (2 : ℝ) • ψ) :
    IsStationaryAdjointVariationalSolution D D j ψ ((-1 / 2 : ℝ) • u) := by
  rw [isStationaryAdjointVariationalSolution_iff]
  rw [isStationaryVariationalSolution_iff] at hu
  intro w
  have hw := hu w
  rw [hf, real_inner_smul_left] at hw
  rw [D.map_smul, real_inner_smul_right, real_inner_comm (D u) (D w), real_inner_comm ψ (j w)]
  linarith

private lemma exists_unitInterval_primal_adjoint
    (Ω₀ : Opens ℝ) (hΩ₀ : Ω₀ = ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩)
    (D : W1p0 volume Ω₀ 2 →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Ω₀ : Set ℝ)))
    (hD : D = W1p.gradientL.toLinearMap.comp (w1p0Submodule volume Ω₀ 2).subtype)
    (j : W1p0 volume Ω₀ 2 →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Ω₀ : Set ℝ)))
    (hj : j = W1p0.valueL.toLinearMap) :
    ∃ (f ψ : Lp ℝ 2 (volume.restrict (Ω₀ : Set ℝ))) (u φ : W1p0 volume Ω₀ 2),
      (f =ᵐ[volume.restrict (Ω₀ : Set ℝ)] fun _ ↦ (4 : ℝ)) ∧
      (ψ =ᵐ[volume.restrict (Ω₀ : Set ℝ)] fun _ ↦ (2 : ℝ)) ∧
      (W1p.value (u : W1p volume Ω₀ 2) =ᵐ[volume.restrict (Ω₀ : Set ℝ)]
        fun x ↦ 2 * x * (1 - x)) ∧
      IsStationaryVariationalSolution D D j f u ∧
      IsStationaryAdjointVariationalSolution D D j ψ φ ∧
      stationaryStandardQoI j ψ u = 2 / 3 := by
  subst hΩ₀ hD hj
  have hfin : IsFiniteMeasure (volume.restrict ((⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
    ⟨by simp [Real.volume_Ioo]⟩
  let fourFun : ℝ → ℝ := fun _ ↦ 4
  let twoFun : ℝ → ℝ := fun _ ↦ 2
  have hfour_mem :
      MemLp fourFun 2 (volume.restrict ((⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
    @MemLp.of_bound _ _ _ _ _ _ hfin _ aestronglyMeasurable_const 4
      (Filter.Eventually.of_forall fun _ ↦ by norm_num)
  have htwo_mem :
      MemLp twoFun 2 (volume.restrict ((⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
    @MemLp.of_bound _ _ _ _ _ _ hfin _ aestronglyMeasurable_const 2
      (Filter.Eventually.of_forall fun _ ↦ by norm_num)
  let f : Lp ℝ 2 (volume.restrict ((⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
    hfour_mem.toLp fourFun
  let ψ : Lp ℝ 2 (volume.restrict ((⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
    htwo_mem.toLp twoFun
  let gu : ℝ → ℝ := fun x ↦ 2 * x * (1 - x)
  obtain ⟨u0, hu0_val, hu0_grad⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 2) isOpen_univ
    ((contDiff_const.mul contDiff_id).mul (contDiff_const.sub contDiff_id)).contDiffOn
    isCompact_Icc Ioo_subset_Icc_self (subset_univ _)
  have hgu_front : ∀ x ∈ frontier (Ioo (0 : ℝ) 1), gu x = 0 := by
    intro x hx; rw [frontier_Ioo (by norm_num : (0 : ℝ) < 1)] at hx
    rcases hx with rfl | rfl <;> simp [gu]
  have hu0_mem : u0 ∈ w1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 :=
    W1p.mem_w1p0Submodule_of_continuousOn_closure (by simp) (Metric.isBounded_Ioo 0 1)
      ((continuous_const.mul continuous_id).mul
        (continuous_const.sub continuous_id)).continuousOn hgu_front hu0_val
  let u : W1p0 volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 := ⟨u0, hu0_mem⟩
  let φ : W1p0 volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 := (-1 / 2 : ℝ) • u
  have hu_grad_ae :
      W1p.gradient u0 =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦ 2 * (1 - 2 * x) := by
    filter_upwards [hu0_grad] with x hx
    rw [hx]
    have hd : HasDerivAt gu (2 * (1 - 2 * x)) x := by
      have hsub : HasDerivAt (fun t : ℝ ↦ 2 * t - 2 * t * t)
          (2 * 1 - (2 * 1 * x + 2 * x * 1)) x :=
        ((hasDerivAt_id x).const_mul 2).sub
          (((hasDerivAt_id x).const_mul 2).mul (hasDerivAt_id x))
      have hge : gu = fun t : ℝ ↦ 2 * t - 2 * t * t := by funext t; simp [gu]; ring
      rw [hge]; convert hsub using 1; ring
    have hfg : fderiv ℝ gu x 1 = 2 * (1 - 2 * x) := by rw [hd.hasFDerivAt.fderiv]; simp
    simpa [mul_one] using (inner_gradient_left (f := gu) (x := x) (y := (1 : ℝ))).trans hfg
  have hu_sol : IsStationaryVariationalSolution
      (W1p.gradientL.toLinearMap.comp
        (w1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2).subtype)
      (W1p.gradientL.toLinearMap.comp
        (w1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2).subtype)
      W1p0.valueL.toLinearMap f u := by
    rw [isStationaryVariationalSolution_iff]
    intro v
    rw [w1p0_valueL_eq_w1p_valueL v]
    exact unitInterval_quad_variational hfour_mem.coeFn_toLp hu_grad_ae v
  have hf_eq : f = (2 : ℝ) • ψ := by
    ext1
    filter_upwards [hfour_mem.coeFn_toLp, htwo_mem.coeFn_toLp,
      Lp.coeFn_smul (2 : ℝ) ψ] with x hx4 hx2 hxsmul
    have h4 : (f : ℝ → ℝ) x = 4 := hx4
    have h2 : (ψ : ℝ → ℝ) x = 2 := hx2
    rw [hxsmul, Pi.smul_apply, h4, h2, smul_eq_mul]; norm_num
  have hφ_sol : IsStationaryAdjointVariationalSolution
      (W1p.gradientL.toLinearMap.comp
        (w1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2).subtype)
      (W1p.gradientL.toLinearMap.comp
        (w1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2).subtype)
      W1p0.valueL.toLinearMap ψ φ :=
    isStationaryAdjointVariationalSolution_of_primal_twice hu_sol hf_eq
  have hqoi_u :
      stationaryStandardQoI
        (W1p0.valueL (mu := volume) (Omega := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 2)).toLinearMap
        ψ u = 2 / 3 :=
    unitInterval_quad_qoi htwo_mem.coeFn_toLp hu0_val
  exact ⟨f, ψ, u, φ, hfour_mem.coeFn_toLp, htwo_mem.coeFn_toLp, hu0_val, hu_sol, hφ_sol, hqoi_u⟩

private lemma unitHat_galerkin_relations
    (Ω₀ : Opens ℝ) (hΩ₀ : Ω₀ = ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩)
    (D : W1p0 volume Ω₀ 2 →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Ω₀ : Set ℝ)))
    (hD : D = W1p.gradientL.toLinearMap.comp (w1p0Submodule volume Ω₀ 2).subtype)
    (j : W1p0 volume Ω₀ 2 →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Ω₀ : Set ℝ)))
    (hj : j = W1p0.valueL.toLinearMap)
    {f ψ : Lp ℝ 2 (volume.restrict (Ω₀ : Set ℝ))}
    {hat0 : W1p0 volume Ω₀ 2}
    (hf : f =ᵐ[volume.restrict (Ω₀ : Set ℝ)] fun _ ↦ (4 : ℝ))
    (hψ : ψ =ᵐ[volume.restrict (Ω₀ : Set ℝ)] fun _ ↦ (2 : ℝ))
    (hhat_val : W1p.value (hat0 : W1p volume Ω₀ 2) =ᵐ[volume.restrict (Ω₀ : Set ℝ)] unitHatFun)
    (hhat_grad : W1p.gradient (hat0 : W1p volume Ω₀ 2) =ᵐ[volume.restrict (Ω₀ : Set ℝ)]
      fun x ↦ if x < 1 / 2 then (2 : ℝ) else -2) :
    ⟪D hat0, D hat0⟫ = 4 ∧ ⟪f, j hat0⟫ = 2 ∧ ⟪j hat0, ψ⟫ = 1 := by
  subst hΩ₀ hD hj
  let Ω₀ : Opens ℝ := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
  let gHat : ℝ → ℝ := fun x ↦ if x < 1 / 2 then (2 : ℝ) else -2
  have hDhat_sq : ⟪(W1p.gradientL.toLinearMap.comp
      (w1p0Submodule volume Ω₀ 2).subtype) hat0,
      (W1p.gradientL.toLinearMap.comp
        (w1p0Submodule volume Ω₀ 2).subtype) hat0⟫ = 4 := by
    change ⟪W1p.gradientL (hat0 : W1p volume Ω₀ 2), W1p.gradientL (hat0 : W1p volume Ω₀ 2)⟫ = 4
    rw [MeasureTheory.L2.inner_def]
    have hcongr : ∫ x in Ioo (0 : ℝ) 1,
        ⟪W1p.gradientL (hat0 : W1p volume Ω₀ 2) x,
          W1p.gradientL (hat0 : W1p volume Ω₀ 2) x⟫ ∂volume =
        ∫ x in Ioo (0 : ℝ) 1, gHat x * gHat x ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [hhat_grad] with x hx
      rw [W1p.gradientL_apply, hx, RCLike.inner_apply, conj_trivial]
    have hg_sq : ∀ x : ℝ, gHat x * gHat x = 4 := by
      intro x; dsimp only [gHat]; split_ifs <;> norm_num
    have hint1 : IntervalIntegrable (fun x ↦ gHat x * gHat x) volume 0 (1 / 2) :=
      (intervalIntegrable_const (c := (4 : ℝ))).congr fun x _ ↦ (hg_sq x).symm
    have hint2 : IntervalIntegrable (fun x ↦ gHat x * gHat x) volume (1 / 2) 1 :=
      (intervalIntegrable_const (c := (4 : ℝ))).congr fun x _ ↦ (hg_sq x).symm
    change ∫ x in Ioo (0 : ℝ) 1,
      ⟪W1p.gradientL (hat0 : W1p volume Ω₀ 2) x,
        W1p.gradientL (hat0 : W1p volume Ω₀ 2) x⟫ ∂volume = 4
    rw [hcongr, integral_Ioo_zero_one_split hint1 hint2]
    simp_rw [hg_sq]
    simp
    norm_num
  have hf_hat : ⟪f, W1p0.valueL.toLinearMap hat0⟫ = 2 := by
    rw [w1p0_valueL_eq_w1p_valueL hat0, MeasureTheory.L2.inner_def]
    have hcongr : ∫ x in Ioo (0 : ℝ) 1,
        ⟪f x, W1p.valueL (hat0 : W1p volume Ω₀ 2) x⟫ ∂volume =
        ∫ x in Ioo (0 : ℝ) 1, 4 * unitHatFun x ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [hf, hhat_val] with x hx1 hx2
      rw [W1p.valueL_apply, hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
    change ∫ x in Ioo (0 : ℝ) 1,
      ⟪f x, W1p.valueL (hat0 : W1p volume Ω₀ 2) x⟫ ∂volume = 2
    have hcont4 : Continuous (fun x : ℝ ↦ 4 * unitHatFun x) :=
      continuous_const.mul unitHatFun_lipschitz.continuous
    rw [hcongr, integral_Ioo_zero_one_split
      (hcont4.intervalIntegrable 0 (1 / 2))
      (hcont4.intervalIntegrable (1 / 2) 1)]
    have h1 : ∫ x in (0 : ℝ)..(1 / 2), 4 * unitHatFun x = ∫ x in (0 : ℝ)..(1 / 2), 8 * x := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le (by norm_num)] at hx
      rw [unitHatFun_eq_of_mem_Icc_left hx.1 hx.2]; ring
    have h2 : ∫ x in (1 / 2 : ℝ)..1, 4 * unitHatFun x = ∫ x in (1 / 2 : ℝ)..1, (8 - 8 * x) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le (by norm_num)] at hx
      rw [unitHatFun_eq_of_mem_Icc_right hx.1 hx.2]; ring
    rw [h1, h2]
    have hd1 : ∀ x ∈ uIcc (0 : ℝ) (1 / 2), HasDerivAt (fun t : ℝ ↦ 4 * t ^ 2) (8 * x) x := by
      intro x _; convert (hasDerivAt_pow 2 x).const_mul (4 : ℝ) using 1; ring
    have hd2 : ∀ x ∈ uIcc (1 / 2 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ 8 * t - 4 * t ^ 2) (8 - 8 * x) x := by
      intro x _
      have h : HasDerivAt (fun t : ℝ ↦ 8 * t - 4 * t ^ 2)
          (8 * 1 - 4 * ((2 : ℕ) * x ^ (2 - 1))) x :=
        ((hasDerivAt_id x).const_mul (8 : ℝ)).sub ((hasDerivAt_pow 2 x).const_mul (4 : ℝ))
      convert h using 1; norm_num; ring
    have hint8x : IntervalIntegrable (fun x : ℝ ↦ 8 * x) volume 0 (1 / 2) :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 (1 / 2)
    have hint8sub : IntervalIntegrable (fun x : ℝ ↦ 8 - 8 * x) volume (1 / 2) 1 :=
      (continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable (1 / 2) 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 hint8x,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 hint8sub]
    norm_num
  have hhat_ψ : ⟪W1p0.valueL.toLinearMap hat0, ψ⟫ = 1 := by
    rw [real_inner_comm]
    have hf2 : f = (2 : ℝ) • ψ := by
      ext1
      filter_upwards [hf, hψ, Lp.coeFn_smul (2 : ℝ) ψ] with x hx4 hx2 hxsmul
      rw [hxsmul, Pi.smul_apply, hx4, hx2, smul_eq_mul]; norm_num
    have h2 := hf_hat
    rw [hf2, inner_smul_left, conj_trivial] at h2
    linarith
  exact ⟨hDhat_sq, hf_hat, hhat_ψ⟩

private lemma isContinuousGalerkinStationarySolution_span_singleton
    {W G H : Type*} [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D : W →ₗ[ℝ] G) (j : W →ₗ[ℝ] H) (f : H) (hat0 : W)
    (hD : ⟪D hat0, D hat0⟫ = 4) (hf : ⟪f, j hat0⟫ = 2) :
    IsContinuousGalerkinStationarySolution
      (Submodule.span ℝ {hat0}) D D j f ((1 / 2 : ℝ) • hat0) := by
  rw [isContinuousGalerkinStationarySolution_iff]
  refine ⟨Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton hat0)), fun v hv ↦ ?_⟩
  rw [Submodule.mem_span_singleton] at hv
  obtain ⟨c, rfl⟩ := hv
  rw [D.map_smul, D.map_smul, j.map_smul, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_right, hD, hf]
  ring

/-- Concrete non-degenerate witness for stationary Continuous Galerkin finite element spaces and
error representation:
1. The linear span `V_h = span {1 - x, x}` lies in `continuousLagrangeFESpace ℝ [0, 1] {[0, 1]} 1`
   and is finite-dimensional.
2. The 1D `P1` hat-function subspace `V_h = span {hat}` with `hat(x) = max(0, min(2x, 2 - 2x))`
   lies in `H₀¹(0, 1) = W1p0 volume (0, 1) 2`, admits a unique Continuous Galerkin solution
   `U = (1/2) • hat` for forcing `f = 4`, and satisfies
   `continuousGalerkin_stationary_error_representation` with nonzero QoI error `1 / 6`. -/
theorem exists_continuousGalerkin_stationary_witness :
    let Ω₀ : Opens ℝ := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
    let D : W1p0 volume Ω₀ 2 →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Ω₀ : Set ℝ)) :=
      W1p.gradientL.toLinearMap.comp (w1p0Submodule volume Ω₀ 2).subtype
    let j : W1p0 volume Ω₀ 2 →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Ω₀ : Set ℝ)) :=
      W1p0.valueL.toLinearMap
    let VhLag : Submodule ℝ (ℝ → ℝ) :=
      Submodule.span ℝ {(fun x : ℝ ↦ 1 - x), (fun x : ℝ ↦ x)}
    ∃ (VhHat : Submodule ℝ (W1p0 volume Ω₀ 2))
      (hat0 : W1p0 volume Ω₀ 2)
      (f ψ : Lp ℝ 2 (volume.restrict (Ω₀ : Set ℝ)))
      (u U φ φh : W1p0 volume Ω₀ 2),
      VhLag ≤ continuousLagrangeFESpace ℝ (Icc (0 : ℝ) 1) {Icc (0 : ℝ) 1} 1 ∧
      FiniteDimensional ℝ VhLag ∧
      VhHat = Submodule.span ℝ {hat0} ∧
      FiniteDimensional ℝ VhHat ∧
      (W1p.value (hat0 : W1p volume Ω₀ 2) =ᵐ[volume.restrict (Ω₀ : Set ℝ)]
        fun x ↦ max 0 (min (2 * x) (2 - 2 * x))) ∧
      (W1p.value (u : W1p volume Ω₀ 2) =ᵐ[volume.restrict (Ω₀ : Set ℝ)]
        fun x ↦ 2 * x * (1 - x)) ∧
      IsStationaryVariationalSolution D D j f u ∧
      IsContinuousGalerkinStationarySolution VhHat D D j f U ∧
      IsStationaryAdjointVariationalSolution D D j ψ φ ∧
      φh ∈ VhHat ∧
      U ≠ u ∧
      stationaryStandardQoI j ψ (u - U) = 1 / 6 ∧
      stationaryStandardQoI j ψ (u - U) ≠ 0 ∧
      stationaryStandardQoI j ψ (u - U) =
        ⟪D U, D (φ - φh)⟫ - ⟪f, j (φ - φh)⟫ := by
  intro Ω₀ D j VhLag
  obtain ⟨hat0, hhat_val, hhat_grad⟩ := exists_unitHatW1p0
  obtain ⟨f, ψ, u, φ, hf, hψ, hu_val, hu_sol, hφ_sol, hqoi_u⟩ :=
    exists_unitInterval_primal_adjoint Ω₀ rfl D rfl j rfl
  obtain ⟨hDhat_sq, hf_hat, hhat_ψ⟩ :=
    unitHat_galerkin_relations Ω₀ rfl D rfl j rfl hf hψ hhat_val hhat_grad
  let VhHat : Submodule ℝ (W1p0 volume Ω₀ 2) := Submodule.span ℝ {hat0}
  let U : W1p0 volume Ω₀ 2 := (1 / 2 : ℝ) • hat0
  have hU_sol : IsContinuousGalerkinStationarySolution VhHat D D j f U :=
    isContinuousGalerkinStationarySolution_span_singleton D j f hat0 hDhat_sq hf_hat
  have hqoi_U : stationaryStandardQoI j ψ U = 1 / 2 := by
    rw [stationaryStandardQoI_apply, j.map_smul, inner_smul_left, conj_trivial, hhat_ψ]
    norm_num
  have hqoi_diff : stationaryStandardQoI j ψ (u - U) = 1 / 6 := by
    rw [stationaryStandardQoI_apply, j.map_sub, inner_sub_left,
      ← stationaryStandardQoI_apply, ← stationaryStandardQoI_apply, hqoi_u, hqoi_U]
    norm_num
  have hqoi_ne : stationaryStandardQoI j ψ (u - U) ≠ 0 := by
    rw [hqoi_diff]; norm_num
  have hUneu : U ≠ u := by
    intro hEq
    have h0 : u - U = 0 := sub_eq_zero.mpr hEq.symm
    rw [h0, stationaryStandardQoI_apply, j.map_zero, inner_zero_left] at hqoi_ne
    exact hqoi_ne rfl
  have hErr : stationaryStandardQoI j ψ (u - U) = ⟪D U, D (φ - 0)⟫ - ⟪f, j (φ - 0)⟫ :=
    continuousGalerkin_stationary_error_representation hu_sol hU_sol hφ_sol
      (Submodule.zero_mem VhHat)
  exact ⟨VhHat, hat0, f, ψ, u, U, φ, (0 : W1p0 volume Ω₀ 2),
    unitInterval_lagrange_span_le, FiniteDimensional.span_of_finite ℝ (Set.toFinite _),
    rfl, FiniteDimensional.span_of_finite ℝ (Set.toFinite _), hhat_val, hu_val,
    hu_sol, hU_sol, hφ_sol, Submodule.zero_mem VhHat, hUneu, hqoi_diff, hqoi_ne, hErr⟩

end Witness

end StationaryGalerkin

/-! ### 2. Backward Linear and Secant-Averaged Adjoint ODE Well-Posedness -/

section AdjointODEWellPosedness

private theorem exists_backwardAdjointOperatorSolutionOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (B : ℝ → E →L[ℝ] E) {tStar : ℝ} (htStar : 0 ≤ tStar)
    (hB : ContinuousOn B (Icc 0 tStar)) (ψ : E) :
    ∃ φ : ℝ → E, φ tStar = ψ ∧
      ∀ t ∈ Icc (0 : ℝ) tStar, HasDerivAt φ (-((B t).adjoint (φ t))) t := by
  let B_ext : ℝ → E →L[ℝ] E := fun t ↦ B (Set.projIcc 0 tStar htStar t)
  have hB_ext : Continuous B_ext :=
    hB.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun t ↦ (Set.projIcc 0 tStar htStar t).2
  let A_adj : ℝ → E →L[ℝ] E := fun t ↦ -((B_ext t).adjoint)
  have hA_adj : Continuous A_adj :=
    (ContinuousLinearMap.adjoint.continuous.comp hB_ext).neg
  have hT := Dynamics.isLinearODEEvol_linearODEEvol hA_adj
  refine ⟨fun t ↦ Dynamics.linearODEEvol A_adj t tStar ψ, ?_, fun t ht ↦ ?_⟩
  · simp [hT.diag tStar]
  · have hd := (hT.hasDerivAt_fst t tStar).clm_apply (hasDerivAt_const t ψ)
    have hproj : (Set.projIcc 0 tStar htStar t : ℝ) = t := by
      simp [Set.projIcc_of_mem htStar ht]
    have hA_t : A_adj t = -((B t).adjoint) := by
      simp [A_adj, B_ext, hproj]
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, neg_apply,
      map_zero, add_zero, hA_t] using hd

private theorem eqOn_backwardAdjointOperatorSolutionOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {B : ℝ → E →L[ℝ] E} {tStar : ℝ} {ψ : E} {φ₁ φ₂ : ℝ → E}
    (hB : ContinuousOn B (Icc 0 tStar))
    (h₁ : φ₁ tStar = ψ ∧ ∀ t ∈ Icc (0 : ℝ) tStar, HasDerivAt φ₁ (-((B t).adjoint (φ₁ t))) t)
    (h₂ : φ₂ tStar = ψ ∧ ∀ t ∈ Icc (0 : ℝ) tStar, HasDerivAt φ₂ (-((B t).adjoint (φ₂ t))) t) :
    EqOn φ₁ φ₂ (Icc 0 tStar) := by
  intro t ht
  have htStar : 0 ≤ tStar := ht.1.trans ht.2
  have hcont_norm : ContinuousOn (fun s ↦ ‖(B s).adjoint‖) (Icc 0 tStar) :=
    continuous_norm.comp_continuousOn (ContinuousLinearMap.adjoint.continuous.comp_continuousOn hB)
  obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image hcont_norm
  let δ : ℝ → E := fun s ↦ φ₁ s - φ₂ s
  let δ' : ℝ → E := fun s ↦ -((B s).adjoint (δ s))
  have hδ_deriv : ∀ s ∈ Icc (0 : ℝ) tStar, HasDerivWithinAt δ (δ' s) (Icc 0 tStar) s := by
    intro s hs
    have hd := (h₁.2 s hs).sub (h₂.2 s hs)
    have heq : -((B s).adjoint (φ₁ s)) - -((B s).adjoint (φ₂ s)) = δ' s := by
      simp only [δ', δ, map_sub]
      abel
    rw [heq] at hd
    exact hd.hasDerivWithinAt
  have hbound : ∀ s ∈ Icc (0 : ℝ) tStar, ‖δ' s‖ ≤ K * ‖δ s‖ := by
    intro s hs
    have hKs : ‖(B s).adjoint‖ ≤ K := hK ⟨s, hs, rfl⟩
    calc
      ‖δ' s‖ = ‖(B s).adjoint (δ s)‖ := norm_neg _
      _ ≤ ‖(B s).adjoint‖ * ‖δ s‖ := (B s).adjoint.le_opNorm (δ s)
      _ ≤ K * ‖δ s‖ := mul_le_mul_of_nonneg_right hKs (norm_nonneg _)
  have hzero := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
    hδ_deriv hbound (right_mem_Icc.mpr htStar) (sub_eq_zero.mpr (h₁.1.trans h₂.1.symm)) t ht
  exact sub_eq_zero.mp hzero

/-- Existence of solutions to the backward linearized adjoint ODE on `[0, t*]` when the spatial
Fréchet derivative `t ↦ D_z f(U(t), t)` is continuous on `[0, t*]`, constructed via the linear
propagator `Dynamics.linearODEEvol`. -/
theorem exists_isLinearizedODEAdjointSolutionOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ → E) (U : ℝ → E) {tStar : ℝ} (htStar : 0 ≤ tStar)
    (hJ : ContinuousOn (fun t ↦ fderiv ℝ (fun z ↦ f z t) (U t)) (Icc 0 tStar))
    (ψ : E) :
    ∃ φ : ℝ → E, IsLinearizedODEAdjointSolutionOn f U tStar ψ φ := by
  simpa only [isLinearizedODEAdjointSolutionOn_iff] using
    exists_backwardAdjointOperatorSolutionOn
      (fun t ↦ fderiv ℝ (fun z ↦ f z t) (U t)) htStar hJ ψ

/-- Uniqueness on `[0, t*]` of solutions to the backward linearized adjoint ODE when
`t ↦ D_z f(U(t), t)` is continuous on `[0, t*]`. -/
theorem eqOn_of_isLinearizedODEAdjointSolutionOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ → E} {U : ℝ → E} {tStar : ℝ} {ψ : E} {φ₁ φ₂ : ℝ → E}
    (hJ : ContinuousOn (fun t ↦ fderiv ℝ (fun z ↦ f z t) (U t)) (Icc 0 tStar))
    (h₁ : IsLinearizedODEAdjointSolutionOn f U tStar ψ φ₁)
    (h₂ : IsLinearizedODEAdjointSolutionOn f U tStar ψ φ₂) :
    EqOn φ₁ φ₂ (Icc 0 tStar) :=
  eqOn_backwardAdjointOperatorSolutionOn hJ
    (isLinearizedODEAdjointSolutionOn_iff.mp h₁) (isLinearizedODEAdjointSolutionOn_iff.mp h₂)

/-- Unconditional existence of solutions to the backward linearized adjoint ODE for any
nonautonomous affine system `f(z, t) = f̃(t) - A z`. -/
theorem exists_isLinearizedODEAdjointSolutionOn_affine
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (fTilde : ℝ → E) (A : E →L[ℝ] E) (U : ℝ → E) {tStar : ℝ} (htStar : 0 ≤ tStar)
    (ψ : E) :
    ∃ φ : ℝ → E, IsLinearizedODEAdjointSolutionOn (fun z t ↦ fTilde t - A z) U tStar ψ φ := by
  have hJ : ContinuousOn (fun t ↦ fderiv ℝ (fun z ↦ fTilde t - A z) (U t)) (Icc 0 tStar) := by
    have hconst : ContinuousOn (fun _ : ℝ ↦ -A) (Icc 0 tStar) := continuousOn_const
    refine hconst.congr fun t _ ↦ ?_
    have hc : HasFDerivAt (fun _ : E ↦ fTilde t) (0 : E →L[ℝ] E) (U t) := hasFDerivAt_const _ _
    have hsub : HasFDerivAt (fun z : E ↦ fTilde t - A z) (0 - A) (U t) := hc.sub A.hasFDerivAt
    simpa using hsub.fderiv
  exact exists_isLinearizedODEAdjointSolutionOn (fun z t ↦ fTilde t - A z) U htStar hJ ψ

/-- Existence of solutions to the backward linearized adjoint ODE along a trajectory `U` mapping
`[0, t*]` into `S` when `(z, t) ↦ D_z f(z, t)` is jointly continuous on `S × [0, t*]`. -/
theorem exists_isLinearizedODEAdjointSolutionOn_of_continuousOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ → E) (U : ℝ → E) {S : Set E} {tStar : ℝ} (htStar : 0 ≤ tStar)
    (hJ : ContinuousOn (fun p : E × ℝ ↦ fderiv ℝ (fun z ↦ f z p.2) p.1) (S ×ˢ Icc 0 tStar))
    (hU : ContinuousOn U (Icc 0 tStar))
    (hUS : MapsTo U (Icc 0 tStar) S)
    (ψ : E) :
    ∃ φ : ℝ → E, IsLinearizedODEAdjointSolutionOn f U tStar ψ φ :=
  exists_isLinearizedODEAdjointSolutionOn f U htStar
    (hJ.comp (hU.prodMk continuousOn_id) fun _ ht ↦ ⟨hUS ht, ht⟩) ψ

/-- Existence of solutions to the backward secant-averaged adjoint ODE on `[0, t*]` when
`secantAveragedJacobian f u U` is continuous on `[0, t*]`. -/
theorem exists_isODEAdjointSolutionOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ → E) (u U : ℝ → E) {tStar : ℝ} (htStar : 0 ≤ tStar)
    (hSec : ContinuousOn (secantAveragedJacobian f u U) (Icc 0 tStar))
    (ψ : E) :
    ∃ φ : ℝ → E, IsODEAdjointSolutionOn f u U tStar ψ φ := by
  simpa only [isODEAdjointSolutionOn_iff] using
    exists_backwardAdjointOperatorSolutionOn (secantAveragedJacobian f u U) htStar hSec ψ

/-- Uniqueness on `[0, t*]` of solutions to the backward secant-averaged adjoint ODE when
`secantAveragedJacobian f u U` is continuous on `[0, t*]`. -/
theorem eqOn_of_isODEAdjointSolutionOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ → E} {u U : ℝ → E} {tStar : ℝ} {ψ : E} {φ₁ φ₂ : ℝ → E}
    (hSec : ContinuousOn (secantAveragedJacobian f u U) (Icc 0 tStar))
    (h₁ : IsODEAdjointSolutionOn f u U tStar ψ φ₁)
    (h₂ : IsODEAdjointSolutionOn f u U tStar ψ φ₂) :
    EqOn φ₁ φ₂ (Icc 0 tStar) :=
  eqOn_backwardAdjointOperatorSolutionOn hSec
    (isODEAdjointSolutionOn_iff.mp h₁) (isODEAdjointSolutionOn_iff.mp h₂)

end AdjointODEWellPosedness

end Papers.arxiv_2206_02905
