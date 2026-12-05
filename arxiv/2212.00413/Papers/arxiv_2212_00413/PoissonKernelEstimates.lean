/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toru Kan, Rolando Magnanini, Michiaki
   Onodera, "The interior Backus problem: Local resolution in Hölder spaces", arXiv:2212.00413,
   https://arxiv.org/abs/2212.00413, DOI: https://doi.org/10.1016/j.jde.2023.10.050. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00413.HolderSpaces
public import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import Mathlib.Algebra.Order.Ring.Pow
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.PDE.GreenFunction.Ball

/-!
# Pointwise and Boundary-Integral Estimates for the Ball Poisson Kernel

This module proves pointwise multi-index derivative bounds and weighted spherical integral
estimates for `TauCeti.ballPoissonKernel` on the Euclidean unit ball, interior smoothness and
differentiation under the spherical integral for `TauCeti.ballPoissonIntegral`, and existence and
uniqueness for `IsBallDirichletSolution` via `ballPoissonExt`.

## Main declarations

* `Papers.arxiv_2212_00413.exists_ballPoissonKernel_multiDeriv_eq`,
  `Papers.arxiv_2212_00413.exists_abs_multiDeriv_ballPoissonKernel_le`.
* `Papers.arxiv_2212_00413.exists_integral_abs_multiDeriv_ballPoissonKernel_le`.
* `Papers.arxiv_2212_00413.contDiffOn_ballPoissonIntegral`,
  `Papers.arxiv_2212_00413.multiDeriv_ballPoissonIntegral`.
* `Papers.arxiv_2212_00413.ballPoissonExt`,
  `Papers.arxiv_2212_00413.isBallDirichletSolution_ballPoissonExt`,
  `Papers.arxiv_2212_00413.isBallDirichletSolution_iff_eqOn_ballPoissonExt`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2212.00413`) Section 2.1
, , , and
.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2212_00413

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff Laplacian NNReal RealInnerProductSpace

variable {N : ℕ}

/-! ### Homogeneity and Pointwise Estimates for Derivatives of the Poisson Kernel -/

private theorem multiDeriv_eq_norm_rpow_mul_unit {d : ℝ} (β : Fin N → ℕ)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg : ContDiffOn ℝ (multiOrder β : ℕ) g {z | z ≠ 0})
    (hhom : ∀ t : ℝ, 0 < t → ∀ z, z ≠ 0 → g (t • z) = t ^ d * g z)
    {z : EuclideanSpace ℝ (Fin N)} (hz : z ≠ 0) :
    multiDeriv β g z = ‖z‖ ^ (d - (multiOrder β : ℝ)) * multiDeriv β g (‖z‖⁻¹ • z) := by
  set t : ℝ := ‖z‖
  have ht : 0 < t := norm_pos_iff.mpr hz
  have hu : t⁻¹ • z ≠ 0 := smul_ne_zero (inv_ne_zero ht.ne') hz
  have hev : (fun w ↦ g (t • w)) =ᶠ[𝓝 (t⁻¹ • z)] (t ^ d • g) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hu] with w hw
    simp [smul_eq_mul, hhom t ht w hw]
  have hkey := congrArg (fun M ↦ M (multiIndexTuple β))
    (hev.iteratedFDeriv ℝ (multiOrder β)).eq_of_nhds
  rw [TauCeti.iteratedFDeriv_comp_const_smul_apply, smul_smul, mul_inv_cancel₀ ht.ne', one_smul,
    iteratedFDeriv_const_smul_apply (hg.contDiffAt (isOpen_compl_singleton.mem_nhds hu))] at hkey
  simp only [smul_apply, smul_eq_mul] at hkey
  rw [multiDeriv_def, multiDeriv_def, Real.rpow_sub ht, Real.rpow_natCast, div_mul_eq_mul_div,
    eq_div_iff (pow_ne_zero _ ht.ne')]
  linarith [hkey]

private theorem exists_bound_multiDeriv_on_unit_sphere (β : Fin N → ℕ)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg : ContDiffOn ℝ (multiOrder β : ℕ) g {z | z ≠ 0}) :
    ∃ M ≥ 0, ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1, |multiDeriv β g u| ≤ M := by
  have hU : IsOpen ({z : EuclideanSpace ℝ (Fin N) | z ≠ 0}) := isOpen_compl_singleton
  have hc_iter : ContinuousOn (iteratedFDeriv ℝ (multiOrder β) g) {z | z ≠ 0} :=
    (hg.continuousOn_iteratedFDerivWithin le_rfl hU.uniqueDiffOn).congr fun z hz ↦
      (iteratedFDerivWithin_of_isOpen (multiOrder β) hU hz).symm
  have hc_md : ContinuousOn (multiDeriv β g) (Metric.sphere 0 1) := by
    refine ((ContinuousMultilinearMap.apply ℝ _ ℝ
      (multiIndexTuple β)).continuous.comp_continuousOn (hc_iter.mono ?_)).congr fun z _ ↦
        multiDeriv_def β g z
    exact fun u hu ↦ norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hu]; exact one_ne_zero)
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin N)) 1).exists_bound_of_continuousOn
    hc_md
  exact ⟨max M 0, le_max_right M 0, fun u hu ↦
    (Real.norm_eq_abs _ ▸ hM u hu).trans (le_max_left M 0)⟩

private theorem ballPoissonKernel_add_eq_sum_homogeneous {y z : EuclideanSpace ℝ (Fin N)}
    (hy : y ∈ Metric.sphere 0 1) (hz : z ≠ 0) :
    TauCeti.ballPoissonKernel N (z + y) y =
      -((N : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹ *
        ‖z‖ ^ (2 - (N : ℝ)) +
      ∑ i : Fin N, y i *
        (-2 * ((N : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹ *
          z i * ‖z‖ ^ (-(N : ℝ))) := by
  have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hnum : 1 - ‖z + y‖ ^ 2 = -(‖z‖ ^ 2 + 2 * ⟪y, z⟫_ℝ) := by
    rw [norm_add_sq_real, hy1, real_inner_comm z y]; ring
  have hrpow2 : ‖z‖ ^ (2 - (N : ℝ)) = ‖z‖ ^ 2 * (‖z‖ ^ N)⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hpos, Real.rpow_two, Real.rpow_neg hpos.le, Real.rpow_natCast]
  have hrpowN : ‖z‖ ^ (-(N : ℝ)) = (‖z‖ ^ N)⁻¹ := by rw [Real.rpow_neg hpos.le, Real.rpow_natCast]
  have hinner : ⟪y, z⟫_ℝ = ∑ i : Fin N, y i * z i := by simp [PiLp.inner_apply, mul_comm]
  set c := ((N : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹
  rw [TauCeti.ballPoissonKernel_def, add_sub_cancel_right, hnum, hrpow2, hinner]
  simp_rw [hrpowN]; rw [div_eq_mul_inv, mul_inv]
  have hsum : ∑ i : Fin N, y i * (-2 * c * z i * (‖z‖ ^ N)⁻¹) =
      (-2 * c * (‖z‖ ^ N)⁻¹) * ∑ i : Fin N, y i * z i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; ring

/-- Every spatial partial derivative $D^\beta_x P_B(x; y)$ of the unit-ball Poisson kernel admits
the representation $a_\beta(x, y) / \|x - y\|^{|\beta| + N - 1}$ on $B \times \mathcal{S}$ with
$|a_\beta(x, y)| \le C$ for a constant $C > 0$ depending only on $N$ and $\beta$. -/
theorem exists_ballPoissonKernel_multiDeriv_eq (hN : 2 ≤ N) (β : Fin N → ℕ) :
    ∃ (a : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℝ) (C : ℝ), 0 < C ∧
      ∀ x ∈ Metric.ball 0 1, ∀ y ∈ Metric.sphere 0 1,
        multiDeriv β (fun x' ↦ TauCeti.ballPoissonKernel N x' y) x =
          a x y / ‖x - y‖ ^ (multiOrder β + N - 1) ∧ |a x y| ≤ C := by
  set cN : ℝ := -((N : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹
  let g₁ : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ cN * ‖z‖ ^ (2 - (N : ℝ))
  let ψ : Fin N → EuclideanSpace ℝ (Fin N) → ℝ := fun i z ↦ 2 * cN * z i * ‖z‖ ^ (-(N : ℝ))
  have hg₁_cd : ContDiffOn ℝ (multiOrder β : ℕ) g₁ {z | z ≠ 0} := fun z hz ↦
    (contDiffAt_const.mul ((contDiffAt_norm ℝ hz).rpow_const_of_ne
      (norm_ne_zero_iff.mpr hz))).contDiffWithinAt
  have hψ_cd : ∀ i : Fin N, ContDiffOn ℝ (multiOrder β : ℕ) (ψ i) {z | z ≠ 0} := fun i z hz ↦ by
    let pr : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin N ↦ ℝ) i
    exact ((contDiffAt_const.mul pr.contDiff.contDiffAt).mul
      ((contDiffAt_norm ℝ hz).rpow_const_of_ne (norm_ne_zero_iff.mpr hz))).contDiffWithinAt
  have hg₁_hom : ∀ t : ℝ, 0 < t → ∀ z, z ≠ 0 → g₁ (t • z) = t ^ (2 - (N : ℝ)) * g₁ z :=
    fun t ht z _ ↦ by
      simp only [g₁, norm_smul, Real.norm_of_nonneg ht.le, Real.mul_rpow ht.le (norm_nonneg z)]
      ring
  have hψ_hom : ∀ i : Fin N, ∀ t : ℝ, 0 < t → ∀ z, z ≠ 0 →
      ψ i (t • z) = t ^ (1 - (N : ℝ)) * ψ i z := fun i t ht z _ ↦ by
    have ht1 : t ^ (1 - (N : ℝ)) = t * t ^ (-(N : ℝ)) := by
      rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_one]
    simp only [ψ, PiLp.smul_apply, smul_eq_mul, norm_smul, Real.norm_of_nonneg ht.le,
      Real.mul_rpow ht.le (norm_nonneg z), ht1]; ring
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := exists_bound_multiDeriv_on_unit_sphere β hg₁_cd
  choose M hM_nn hM using fun i ↦ exists_bound_multiDeriv_on_unit_sphere β (hψ_cd i)
  let a : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℝ := fun x y ↦
    ‖x - y‖ * multiDeriv β g₁ (‖x - y‖⁻¹ • (x - y)) +
      ∑ i : Fin N, y i * multiDeriv β (ψ i) (‖x - y‖⁻¹ • (x - y))
  set C : ℝ := 2 * M₀ + ∑ i : Fin N, M i + 1
  refine ⟨a, C, by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hM_nn i],
    fun x hx y hy ↦ ?_⟩
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
  set z : EuclideanSpace ℝ (Fin N) := x - y
  have hz_ne : z ≠ 0 := sub_ne_zero.mpr fun hxy ↦ hx1.ne (hxy ▸ hy1)
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  have hz_le : ‖z‖ ≤ 2 := (norm_sub_le x y).trans (by linarith)
  have hu_mem : ‖z‖⁻¹ • z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le),
      inv_mul_cancel₀ hz_pos.ne']
  constructor
  · have hshift : multiDeriv β (fun x' ↦ TauCeti.ballPoissonKernel N x' y) x =
        multiDeriv β (fun w ↦ TauCeti.ballPoissonKernel N (w + y) y) z := by
      have hcomp : (fun x' ↦ TauCeti.ballPoissonKernel N x' y) =
          fun x' ↦ (fun w ↦ TauCeti.ballPoissonKernel N (w + y) y) (x' - y) := by
        funext x'; simp [sub_add_cancel]
      rw [multiDeriv_def, multiDeriv_def, hcomp,
        iteratedFDeriv_comp_sub (f := fun w ↦ TauCeti.ballPoissonKernel N (w + y) y)
          (multiOrder β) y x]
    let S_fn : EuclideanSpace ℝ (Fin N) → ℝ := fun w ↦ ∑ i ∈ Finset.univ, y i • ψ i w
    have hev_F : (fun w ↦ TauCeti.ballPoissonKernel N (w + y) y) =ᶠ[𝓝 z] (g₁ + S_fn) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hz_ne] with w hw
      rw [ballPoissonKernel_add_eq_sum_homogeneous hy hw]
      simp only [Pi.add_apply, S_fn, smul_eq_mul, g₁, ψ, cN]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hψ_at : ∀ i : Fin N, ContDiffAt ℝ (multiOrder β : ℕ) (ψ i) z := fun i ↦
      (hψ_cd i).contDiffAt (isOpen_compl_singleton.mem_nhds hz_ne)
    have hS_cd : ContDiffOn ℝ (multiOrder β : ℕ) S_fn {w | w ≠ 0} :=
      ContDiffOn.sum fun i _ ↦ (hψ_cd i).const_smul (y i)
    have hF_md : multiDeriv β (g₁ + S_fn) z =
        multiDeriv β g₁ z + ∑ i : Fin N, y i * multiDeriv β (ψ i) z := by
      rw [multiDeriv_add β (hg₁_cd.contDiffAt (isOpen_compl_singleton.mem_nhds hz_ne))
        (hS_cd.contDiffAt (isOpen_compl_singleton.mem_nhds hz_ne))]
      congr 1
      have hS_sum : S_fn = ∑ i ∈ (Finset.univ : Finset (Fin N)), fun w ↦ y i • ψ i w := by
        funext w; simp [S_fn]
      rw [multiDeriv_def, hS_sum, iteratedFDeriv_sum_apply (fun i _ ↦ (hψ_at i).const_smul (y i)),
        sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (iteratedFDeriv ℝ (multiOrder β) (y i • ψ i) z) (multiIndexTuple β) = _
      rw [iteratedFDeriv_const_smul_apply (hψ_at i), smul_apply, smul_eq_mul, ← multiDeriv_def]
    have hev_md : multiDeriv β (fun w ↦ TauCeti.ballPoissonKernel N (w + y) y) z =
        multiDeriv β (g₁ + S_fn) z := by
      rw [multiDeriv_def, multiDeriv_def, (hev_F.iteratedFDeriv ℝ (multiOrder β)).eq_of_nhds]
    rw [hshift, hev_md, hF_md, multiDeriv_eq_norm_rpow_mul_unit β hg₁_cd hg₁_hom hz_ne]
    simp_rw [fun i ↦ multiDeriv_eq_norm_rpow_mul_unit β (hψ_cd i) (hψ_hom i) hz_ne]
    have hexp_nat : ((multiOrder β + N - 1 : ℕ) : ℝ) = (multiOrder β : ℝ) + (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ multiOrder β + N), Nat.cast_add, Nat.cast_one]
    have hexp1 : ‖z‖ ^ (1 - (N : ℝ) - (multiOrder β : ℝ)) =
        (‖z‖ ^ (multiOrder β + N - 1))⁻¹ := by
      rw [show 1 - (N : ℝ) - (multiOrder β : ℝ) = -((multiOrder β + N - 1 : ℕ) : ℝ) by
        rw [hexp_nat]; ring, Real.rpow_neg hz_pos.le, Real.rpow_natCast]
    have hexp2 : ‖z‖ ^ (2 - (N : ℝ) - (multiOrder β : ℝ)) =
        ‖z‖ * (‖z‖ ^ (multiOrder β + N - 1))⁻¹ := by
      rw [show 2 - (N : ℝ) - (multiOrder β : ℝ) = 1 + (1 - (N : ℝ) - (multiOrder β : ℝ)) by ring,
        Real.rpow_add hz_pos, Real.rpow_one, hexp1]
    rw [hexp2]; simp_rw [hexp1]; dsimp only [a, z]
    rw [div_eq_mul_inv, add_mul, Finset.sum_mul]; congr 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · dsimp only [a, C]
    have h1 : |‖z‖ * multiDeriv β g₁ (‖z‖⁻¹ • z)| ≤ 2 * M₀ := by
      rw [abs_mul, abs_of_nonneg (norm_nonneg z)]
      exact mul_le_mul hz_le (hM₀ _ hu_mem) (abs_nonneg _) zero_le_two
    have h2 : |∑ i : Fin N, y i * multiDeriv β (ψ i) (‖z‖⁻¹ • z)| ≤ ∑ i : Fin N, M i := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul]
      have hyi : |y i| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le y i).trans hy1.le
      simpa using mul_le_mul hyi (hM i _ hu_mem) (abs_nonneg _) zero_le_one
    linarith [abs_add_le (‖z‖ * multiDeriv β g₁ (‖z‖⁻¹ • z))
      (∑ i : Fin N, y i * multiDeriv β (ψ i) (‖z‖⁻¹ • z))]

/-- Pointwise bound $|D^\beta_x P_B(x; y)| \le C / \|x - y\|^{|\beta| + N - 1}$ for all $x \in B$
and $y \in \mathcal{S}$, with $C > 0$ depending only on $N$ and $\beta$. -/
theorem exists_abs_multiDeriv_ballPoissonKernel_le (hN : 2 ≤ N) (β : Fin N → ℕ) :
    ∃ C > 0, ∀ x ∈ Metric.ball 0 1, ∀ y ∈ Metric.sphere 0 1,
      |multiDeriv β (fun x' ↦ TauCeti.ballPoissonKernel N x' y) x| ≤
        C / ‖x - y‖ ^ (multiOrder β + N - 1) := by
  obtain ⟨a, C, hC, ha⟩ := exists_ballPoissonKernel_multiDeriv_eq hN β
  refine ⟨C, hC, fun x hx y hy ↦ ?_⟩
  obtain ⟨heq, habs⟩ := ha x hx y hy
  rw [heq, abs_div, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  exact div_le_div_of_nonneg_right habs (pow_nonneg (norm_nonneg _) _)

/-! ### Joint Continuity of Spatial Kernel Jets -/

private theorem iteratedFDeriv_ballPoissonKernel_left (k : ℕ)
    {x y : EuclideanSpace ℝ (Fin N)} (hxy : x ≠ y) :
    iteratedFDeriv ℝ k (fun z ↦ TauCeti.ballPoissonKernel N z y) x =
      ContinuousMultilinearMap.compContinuousLinearMapL (F := ℝ)
        (fun _ : Fin k ↦ ContinuousLinearMap.inl ℝ _ _)
        (iteratedFDeriv ℝ k
          (fun q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
            TauCeti.ballPoissonKernel N q.1 q.2) (x, y)) := by
  let E := EuclideanSpace ℝ (Fin N)
  let K2 : E × E → ℝ := fun q ↦ TauCeti.ballPoissonKernel N q.1 q.2
  let f : E × E → ℝ := fun q ↦ K2 (q + (0, y))
  let L : E →L[ℝ] E × E := ContinuousLinearMap.inl ℝ E E
  let S : Set (E × E) := {q | q.1 ≠ q.2 + y}
  have hS : IsOpen S := isOpen_ne_fun continuous_fst (continuous_snd.add continuous_const)
  have hLS : IsOpen (L ⁻¹' S) := hS.preimage L.continuous
  have hf_cd : ContDiffOn ℝ (k : ℕ) f S :=
    TauCeti.contDiffOn_ballPoissonKernel.comp (contDiff_id.add contDiff_const).contDiffOn
      fun q hq ↦ by simpa [Set.mem_ofPred_eq, S] using hq
  have hxS : L x ∈ S := by simpa [S, L] using hxy
  have hcomp := L.iteratedFDerivWithin_comp_right hf_cd hS.uniqueDiffOn hLS.uniqueDiffOn hxS le_rfl
  rw [iteratedFDerivWithin_of_isOpen k hLS hxS, iteratedFDerivWithin_of_isOpen k hS hxS] at hcomp
  have hfn : (fun z : E ↦ TauCeti.ballPoissonKernel N z y) = f ∘ L := by funext z; simp [f, K2, L]
  rw [hfn, hcomp]; dsimp only [f]
  rw [iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := K2) k (0, y) (L x)]
  simp only [K2, L, zero_add, add_zero, ContinuousLinearMap.inl_apply, Prod.mk_add_mk]; rfl

theorem continuousOn_iteratedFDeriv_ballPoissonKernel_left (k : ℕ) :
    ContinuousOn
      (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 × EuclideanSpace ℝ (Fin N) ↦
        iteratedFDeriv ℝ k (fun z ↦ TauCeti.ballPoissonKernel N z p.1) p.2)
      (Set.univ ×ˢ Metric.ball 0 1) := by
  let E := EuclideanSpace ℝ (Fin N)
  have hW : IsOpen {q : E × E | q.1 ≠ q.2} := isOpen_ne_fun continuous_fst continuous_snd
  have hc_iter : ContinuousOn
      (iteratedFDeriv ℝ k (fun q : E × E ↦ TauCeti.ballPoissonKernel N q.1 q.2))
      {q | q.1 ≠ q.2} :=
    ((TauCeti.contDiffOn_ballPoissonKernel (k := (k : ℕ))).continuousOn_iteratedFDerivWithin
      le_rfl hW.uniqueDiffOn).congr fun q hq ↦ (iteratedFDerivWithin_of_isOpen k hW hq).symm
  have hne : ∀ p : Metric.sphere (0 : E) 1 × E, p ∈ Set.univ ×ˢ Metric.ball 0 1 →
      p.2 ≠ (p.1 : E) := fun p hp h ↦
    (mem_ball_zero_iff.mp hp.2).ne ((congrArg norm h).trans (norm_eq_of_mem_sphere p.1))
  let compL := ContinuousMultilinearMap.compContinuousLinearMapL (F := ℝ)
    (fun _ : Fin k ↦ ContinuousLinearMap.inl ℝ E E)
  exact (compL.continuous.comp_continuousOn (hc_iter.comp
    (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst)).continuousOn hne)).congr
    fun p hp ↦ iteratedFDeriv_ballPoissonKernel_left k (hne p hp)

/-! ### Spherical Cap Measure and Weighted Boundary Integral Estimates -/

private theorem toSphere_real_ball_le (hN : 1 ≤ N)
    (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) {ρ : ℝ} (hρ : 0 < ρ) :
    volume.toSphere.real (Metric.ball x₀ ρ) ≤
      (2 ^ N * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)) * ρ ^ (N - 1) := by
  let E := EuclideanSpace ℝ (Fin N)
  have : Nontrivial E := by have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩; infer_instance
  let Cap : Set (Metric.sphere (0 : E) 1) := Metric.ball x₀ ρ
  have hCap : MeasurableSet Cap := measurableSet_ball
  let a : Set.Ioi (0 : ℝ) := ⟨1, zero_lt_one⟩
  let b : Set.Ioi (0 : ℝ) := ⟨1 + ρ, mem_Ioi.mpr (by linarith)⟩
  let J : Set (Set.Ioi (0 : ℝ)) := Set.Iio b \ Set.Iio a
  have hJ_meas : MeasurableSet J := measurableSet_Iio.diff measurableSet_Iio
  have hN_sub : N - 1 + 1 = N := by omega
  have hN_cast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hN_sub
  have hJ_vol : Measure.volumeIoiPow (N - 1) J =
      ENNReal.ofReal (((1 + ρ) ^ N - 1) / (N : ℝ)) := by
    have hsub : Set.Iio a ⊆ Set.Iio b := Set.Iio_subset_Iio (Subtype.mk_le_mk.mpr (by linarith))
    rw [measure_sdiff hsub measurableSet_Iio.nullMeasurableSet
      (by simp [Measure.volumeIoiPow_apply_Iio]),
      Measure.volumeIoiPow_apply_Iio, Measure.volumeIoiPow_apply_Iio, hN_sub, hN_cast]
    change ENNReal.ofReal ((1 + ρ) ^ N / (N : ℝ)) - ENNReal.ofReal (1 ^ N / (N : ℝ)) = _
    rw [one_pow, ← ENNReal.ofReal_sub _ (by positivity), sub_div]
  have hρ_le : ρ ≤ ((1 + ρ) ^ N - 1) / (N : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < N) : (0 : ℝ) < N), mul_comm]
    linarith [one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ ρ) N]
  have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (E := E) volume
  rw [finrank_euclideanSpace_fin] at hmp
  have hpre := hmp.measure_preimage (hCap.prod hJ_meas).nullMeasurableSet
  rw [Measure.prod_prod, (MeasurableEmbedding.subtype_coe
    (isOpen_compl_singleton (x := (0 : E))).measurableSet).comap_apply] at hpre
  have himg_sub : Subtype.val '' (homeomorphUnitSphereProd E ⁻¹' (Cap ×ˢ J)) ⊆
      Metric.ball (x₀ : E) (2 * ρ) := by
    rintro w ⟨z, hz, rfl⟩
    let p := homeomorphUnitSphereProd E z
    have hp : p ∈ Cap ×ˢ J := hz
    have hz_eq : (z : E) = p.2.1 • (p.1 : E) := by
      rw [← (homeomorphUnitSphereProd E).symm_apply_apply z]
      exact homeomorphUnitSphereProd_symm_apply_coe E (p.1, p.2)
    have hyx₀ : ‖(p.1 : E) - (x₀ : E)‖ < ρ := by
      simpa [Cap, Subtype.dist_eq, dist_eq_norm] using mem_ball.mp hp.1
    have hr1 : 1 ≤ p.2.1 := not_lt.mp hp.2.2
    have hr2 : p.2.1 < 1 + ρ := hp.2.1
    rw [mem_ball, dist_eq_norm, hz_eq,
      show p.2.1 • (p.1 : E) - (x₀ : E) = (p.2.1 - 1) • (p.1 : E) + ((p.1 : E) - (x₀ : E))
        by module]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_of_mem_sphere p.1, mul_one]
    linarith
  have hmeas_le : volume.toSphere Cap * ENNReal.ofReal ρ ≤
      volume (Metric.ball (x₀ : E) (2 * ρ)) := by
    calc volume.toSphere Cap * ENNReal.ofReal ρ
        ≤ volume.toSphere Cap * Measure.volumeIoiPow (N - 1) J := by rw [hJ_vol]; gcongr
      _ = volume (Subtype.val '' (homeomorphUnitSphereProd E ⁻¹' (Cap ×ˢ J))) := hpre.symm
      _ ≤ volume (Metric.ball (x₀ : E) (2 * ρ)) := measure_mono himg_sub
  rw [volume.addHaar_ball (x₀ : E) (by positivity : 0 ≤ 2 * ρ),
    finrank_euclideanSpace_fin] at hmeas_le
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne) hmeas_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hρ.le,
    ENNReal.toReal_ofReal (by positivity)] at hreal
  change volume.toSphere.real Cap * ρ ≤
    (2 * ρ) ^ N * volume.real (Metric.ball (0 : E) 1) at hreal
  have hρN : ρ ^ N = ρ ^ (N - 1) * ρ := by conv_lhs => rw [← hN_sub, pow_succ]
  rw [show (2 * ρ) ^ N * volume.real (Metric.ball (0 : E) 1) =
    ((2 ^ N * volume.real (Metric.ball (0 : E) 1)) * ρ ^ (N - 1)) * ρ by rw [mul_pow, hρN]; ring]
    at hreal
  exact le_of_mul_le_mul_right hreal hρ

private theorem dyadic_cover_le_two_pow :
    ∀ (M : ℕ) {r d : ℝ}, d < 2 ^ M * r →
      d < r ∨ ∃ j ∈ Finset.range M, 2 ^ j * r ≤ d ∧ d < 2 ^ (j + 1) * r
  | 0, _, _, hd => Or.inl (by simpa using hd)
  | M + 1, r, d, hd => by
    by_cases hlt : d < 2 ^ M * r
    · rcases dyadic_cover_le_two_pow M hlt with h0 | ⟨j, hj, h1, h2⟩
      · exact Or.inl h0
      · exact Or.inr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)), h1, h2⟩
    · exact Or.inr ⟨M, Finset.mem_range.mpr (Nat.lt_succ_self M), not_lt.mp hlt, hd⟩

private theorem exists_dyadic_majorant_toSphere_le (hN : 2 ≤ N) (m : ℕ)
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκm : κ < (m : ℝ)) :
    ∃ C > 0, ∀ x₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ {r : ℝ}, 0 < r →
      ∃ g : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ,
        Integrable g volume.toSphere ∧
        (∀ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
          ‖(y : EuclideanSpace ℝ (Fin N)) - x₀‖ ^ κ /
            (r + ‖(y : EuclideanSpace ℝ (Fin N)) - x₀‖) ^ (m + N - 1) ≤ g y) ∧
        ∫ y, g y ∂volume.toSphere ≤ C * r ^ (-(m : ℝ) + κ) := by
  let E := EuclideanSpace ℝ (Fin N)
  set KN : ℝ := 2 ^ N * volume.real (Metric.ball (0 : E) 1)
  have hKN_pos : 0 < KN := mul_pos (by positivity) (TauCeti.volume_real_unitBall_pos N)
  set q : ℝ := (2 : ℝ) ^ (κ - (m : ℝ))
  have hq_pos : 0 < q := Real.rpow_pos_of_pos zero_lt_two _
  have hq_lt : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  set C : ℝ := KN * (1 + (2 : ℝ) ^ (N - 1) * (2 : ℝ) ^ κ * (1 - q)⁻¹)
  refine ⟨C, by have : 0 < 1 - q := sub_pos.mpr hq_lt; positivity, fun x₀ hx₀ r hr ↦ ?_⟩
  let z₀ : Metric.sphere (0 : E) 1 := ⟨x₀, hx₀⟩
  obtain ⟨M, hM⟩ := (tendsto_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const hr) 3).exists
  let c₀ : ℝ := r ^ κ / r ^ (m + N - 1)
  let c : ℕ → ℝ := fun j ↦ ((2 : ℝ) ^ (j + 1) * r) ^ κ / ((2 : ℝ) ^ j * r) ^ (m + N - 1)
  let g : Metric.sphere (0 : E) 1 → ℝ := fun y ↦
    (Metric.ball z₀ r).indicator (fun _ ↦ c₀) y +
      ∑ j ∈ Finset.range M,
        (Metric.ball z₀ ((2 : ℝ) ^ (j + 1) * r)).indicator (fun _ ↦ c j) y
  have hc₀_nn : 0 ≤ c₀ := by positivity
  have hc_nn : ∀ j, 0 ≤ c j := fun _ ↦ by positivity
  have hsum_int : Integrable (fun y ↦ ∑ j ∈ Finset.range M,
      (Metric.ball z₀ ((2 : ℝ) ^ (j + 1) * r)).indicator (fun _ ↦ c j) y) volume.toSphere :=
    integrable_finsetSum _ fun j _ ↦ (integrable_const (c j)).indicator measurableSet_ball
  have hg_int : Integrable g volume.toSphere :=
    ((integrable_const c₀).indicator measurableSet_ball).add hsum_int
  have hle : ∀ y : Metric.sphere (0 : E) 1,
      ‖(y : E) - x₀‖ ^ κ / (r + ‖(y : E) - x₀‖) ^ (m + N - 1) ≤ g y := fun y ↦ by
    set d := ‖(y : E) - x₀‖
    have hd_lt : d < (2 : ℝ) ^ M * r := by
      have hd_le : d ≤ 2 := (norm_sub_le _ _).trans_eq
        (by rw [norm_eq_of_mem_sphere y, mem_sphere_zero_iff_norm.mp hx₀]; norm_num)
      linarith
    have hy_ball : ∀ ρ : ℝ, d < ρ → y ∈ Metric.ball z₀ ρ := fun ρ h ↦ by
      simpa [Subtype.dist_eq, dist_eq_norm, d] using h
    rcases dyadic_cover_le_two_pow M hd_lt with hr_lt | ⟨j, hj, hj1, hj2⟩
    · have hf_le : d ^ κ / (r + d) ^ (m + N - 1) ≤ c₀ := div_le_div₀ (Real.rpow_nonneg hr.le κ)
        (Real.rpow_le_rpow (norm_nonneg _) hr_lt.le hκ0) (pow_pos hr _)
        (pow_le_pow_left₀ hr.le (by linarith [norm_nonneg ((y : E) - x₀)]) _)
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range M,
          (Metric.ball z₀ ((2 : ℝ) ^ (j + 1) * r)).indicator (fun _ ↦ c j) y :=
        Finset.sum_nonneg fun j _ ↦ Set.indicator_nonneg (fun _ _ ↦ hc_nn j) y
      dsimp only [g, d] at hf_le ⊢; rw [Set.indicator_of_mem (hy_ball r hr_lt)]; linarith
    · have hbase_pos : 0 < (2 : ℝ) ^ j * r := by positivity
      have hf_le : d ^ κ / (r + d) ^ (m + N - 1) ≤ c j := div_le_div₀ (by positivity)
        (Real.rpow_le_rpow (norm_nonneg _) hj2.le hκ0) (pow_pos hbase_pos _)
        (pow_le_pow_left₀ hbase_pos.le (by linarith) _)
      have h0_nn : 0 ≤ (Metric.ball z₀ r).indicator (fun _ ↦ c₀) y :=
        Set.indicator_nonneg (fun _ _ ↦ hc₀_nn) y
      have hj_le : c j ≤ ∑ i ∈ Finset.range M,
          (Metric.ball z₀ ((2 : ℝ) ^ (i + 1) * r)).indicator (fun _ ↦ c i) y := by
        have hsingle := Finset.single_le_sum
          (f := fun i ↦ (Metric.ball z₀ ((2 : ℝ) ^ (i + 1) * r)).indicator (fun _ ↦ c i) y)
          (fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ hc_nn i) y) hj
        rwa [Set.indicator_of_mem (hy_ball _ hj2)] at hsingle
      dsimp only [g, d] at hf_le ⊢; linarith
  have hmN : m + N - 1 = m + (N - 1) := by omega
  have hr_exp : r ^ κ / r ^ m = r ^ (-(m : ℝ) + κ) := by
    rw [div_eq_mul_inv, ← Real.rpow_natCast, ← Real.rpow_neg hr.le, ← Real.rpow_add hr, add_comm]
  have hg_eval : ∫ y, g y ∂volume.toSphere =
      volume.toSphere.real (Metric.ball z₀ r) * c₀ +
        ∑ j ∈ Finset.range M,
          volume.toSphere.real (Metric.ball z₀ ((2 : ℝ) ^ (j + 1) * r)) * c j := by
    dsimp only [g]
    rw [integral_add ((integrable_const c₀).indicator measurableSet_ball) hsum_int,
      integral_indicator_const _ measurableSet_ball, smul_eq_mul,
      integral_finsetSum _ fun j _ ↦ (integrable_const (c j)).indicator measurableSet_ball]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul]
  have hterm0 : volume.toSphere.real (Metric.ball z₀ r) * c₀ ≤ KN * r ^ (-(m : ℝ) + κ) := by
    refine (mul_le_mul_of_nonneg_right (toSphere_real_ball_le (by omega) z₀ hr) hc₀_nn).trans_eq ?_
    dsimp only [c₀, KN]; rw [hmN, pow_add, ← hr_exp]
    have : r ^ (N - 1) ≠ 0 := pow_ne_zero _ hr.ne'; field_simp
  have htermj : ∀ j : ℕ,
      volume.toSphere.real (Metric.ball z₀ ((2 : ℝ) ^ (j + 1) * r)) * c j ≤
        KN * ((2 : ℝ) ^ (N - 1) * (2 : ℝ) ^ κ) * r ^ (-(m : ℝ) + κ) * q ^ j := fun j ↦ by
    have hnum_pow : ((2 : ℝ) ^ (j + 1) * r) ^ κ =
        (2 : ℝ) ^ κ * ((2 : ℝ) ^ κ) ^ j * r ^ κ := by
      rw [Real.mul_rpow (by positivity) hr.le, pow_succ',
        Real.mul_rpow zero_le_two (by positivity), ← Real.rpow_natCast ((2 : ℝ) ^ κ) j,
        ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul zero_le_two,
        mul_comm κ (j : ℝ)]
    have hden_pow : ((2 : ℝ) ^ j * r) ^ (m + N - 1) =
        ((2 : ℝ) ^ m) ^ j * ((2 : ℝ) ^ (N - 1)) ^ j * (r ^ m * r ^ (N - 1)) := by
      rw [hmN, mul_pow, pow_add, pow_add, pow_right_comm (2 : ℝ) j m,
        pow_right_comm (2 : ℝ) j (N - 1)]
    have hcap_pow : ((2 : ℝ) ^ (j + 1) * r) ^ (N - 1) =
        (2 : ℝ) ^ (N - 1) * ((2 : ℝ) ^ (N - 1)) ^ j * r ^ (N - 1) := by
      rw [mul_pow, pow_succ', mul_pow, pow_right_comm (2 : ℝ) j (N - 1)]
    have hq_pow : ((2 : ℝ) ^ κ) ^ j / ((2 : ℝ) ^ m) ^ j = q ^ j := by
      rw [← div_pow, ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_sub zero_lt_two]
    refine (mul_le_mul_of_nonneg_right
      (toSphere_real_ball_le (by omega) z₀ (by positivity)) (hc_nn j)).trans_eq ?_
    dsimp only [c, KN]; rw [hcap_pow, hnum_pow, hden_pow, ← hr_exp, ← hq_pow]
    have : r ^ (N - 1) ≠ 0 := pow_ne_zero _ hr.ne'
    have : r ^ m ≠ 0 := pow_ne_zero _ hr.ne'
    have : ((2 : ℝ) ^ (N - 1)) ^ j ≠ 0 := by positivity
    have : ((2 : ℝ) ^ m) ^ j ≠ 0 := by positivity
    field_simp
  have hgeom : ∑ j ∈ Finset.range M, q ^ j ≤ (1 - q)⁻¹ := by
    have h1q : 0 < 1 - q := sub_pos.mpr hq_lt
    rw [← mul_le_mul_iff_left₀ h1q, inv_mul_cancel₀ h1q.ne']
    have heq : (∑ j ∈ Finset.range M, q ^ j) * (1 - q) = 1 - q ^ M := by
      linear_combination -(geom_sum_mul q M)
    linarith [pow_nonneg hq_pos.le M]
  refine ⟨g, hg_int, hle, ?_⟩
  rw [hg_eval]
  refine (add_le_add hterm0 (Finset.sum_le_sum fun j _ ↦ htermj j)).trans ?_
  rw [← Finset.mul_sum]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hgeom (by positivity))).trans_eq
    (by dsimp only [C]; ring)

private theorem one_sub_norm_add_le_three_mul_norm_sub {x x₀ y : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ Metric.ball 0 1) (hy : y ∈ Metric.sphere 0 1)
    (hx₀ : (x = 0 ∧ x₀ ∈ Metric.sphere 0 1) ∨ (x ≠ 0 ∧ x₀ = ‖x‖⁻¹ • x)) :
    (1 - ‖x‖ + ‖y - x₀‖) / 3 ≤ ‖x - y‖ := by
  have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
  rcases hx₀ with ⟨rfl, hx₀s⟩ | ⟨hx_ne, rfl⟩
  · have hle : ‖y - x₀‖ ≤ 2 := (norm_sub_le y x₀).trans_eq
      (by rw [hy1, mem_sphere_zero_iff_norm.mp hx₀s]; norm_num)
    simp only [norm_zero, sub_zero, zero_sub, norm_neg, hy1]; linarith
  · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    have hx_lt : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    have h1 : 1 - ‖x‖ ≤ ‖y - x‖ := by simpa [hy1] using norm_sub_norm_le y x
    have hxx₀ : ‖x - ‖x‖⁻¹ • x‖ = 1 - ‖x‖ := by
      rw [show x - ‖x‖⁻¹ • x = (‖x‖ - 1) • (‖x‖⁻¹ • x) by
        rw [sub_smul, one_smul, smul_inv_smul₀ hnx.ne'], norm_smul, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hnx.le), inv_mul_cancel₀ hnx.ne', mul_one,
        Real.norm_eq_abs, abs_of_neg (by linarith)]
      ring
    rw [norm_sub_rev x y]; linarith [norm_sub_le_norm_sub_add_norm_sub y x (‖x‖⁻¹ • x)]

/-- Weighted spherical integral bound for derivatives of the unit-ball Poisson kernel: for
$0 \le \kappa < |\beta|$, there exists $C > 0$ depending only on $N$, $\beta$, and $\kappa$ such
that $\int_{\mathcal{S}} |D^\beta_x P_B(x; y)| \|y - x_0\|^\kappa\,dS_y
\le C (1 - \|x\|)^{-|\beta| + \kappa}$ for $x \in B \setminus \{0\}$ with $x_0 = x / \|x\|$, and
$\le C$ at $x = 0$ for any $x_0 \in \mathcal{S}$. -/
theorem exists_integral_abs_multiDeriv_ballPoissonKernel_le (hN : 2 ≤ N) (β : Fin N → ℕ)
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκβ : κ < (multiOrder β : ℝ)) :
    ∃ C > 0,
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, x ≠ 0 →
        ∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
          |multiDeriv β (fun z ↦ TauCeti.ballPoissonKernel N z y) x| *
            ‖(y : EuclideanSpace ℝ (Fin N)) - ‖x‖⁻¹ • x‖ ^ κ
          ∂volume.toSphere ≤
        C * (1 - ‖x‖) ^ (-(multiOrder β : ℝ) + κ)) ∧
      (∀ x₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        ∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
          |multiDeriv β (fun z ↦ TauCeti.ballPoissonKernel N z y) 0| *
            ‖(y : EuclideanSpace ℝ (Fin N)) - x₀‖ ^ κ
          ∂volume.toSphere ≤ C) := by
  obtain ⟨C₁, hC₁, hker⟩ := exists_abs_multiDeriv_ballPoissonKernel_le hN β
  obtain ⟨C₂, hC₂, hcap⟩ := exists_dyadic_majorant_toSphere_le hN (multiOrder β) hκ0 hκβ
  let E := EuclideanSpace ℝ (Fin N)
  set K : ℝ := C₁ * (3 : ℝ) ^ (multiOrder β + N - 1) * C₂
  have hmain : ∀ x ∈ Metric.ball (0 : E) 1, ∀ x₀ : E,
      ((x = 0 ∧ x₀ ∈ Metric.sphere (0 : E) 1) ∨ (x ≠ 0 ∧ x₀ = ‖x‖⁻¹ • x)) →
      ∫ y : Metric.sphere (0 : E) 1,
        |multiDeriv β (fun z ↦ TauCeti.ballPoissonKernel N z y) x| *
          ‖(y : E) - x₀‖ ^ κ ∂volume.toSphere ≤
        K * (1 - ‖x‖) ^ (-(multiOrder β : ℝ) + κ) := by
    intro x hx x₀ hx₀
    have hx₀_mem : x₀ ∈ Metric.sphere (0 : E) 1 := by
      rcases hx₀ with ⟨_, h⟩ | ⟨hx_ne, rfl⟩
      · exact h
      · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnx.le),
          inv_mul_cancel₀ hnx.ne']
    set r : ℝ := 1 - ‖x‖
    obtain ⟨g, hg_int, hg_le, hg_bound⟩ := hcap x₀ hx₀_mem (sub_pos.mpr (mem_ball_zero_iff.mp hx))
    have hrpow_cont : Continuous fun y : Metric.sphere (0 : E) 1 ↦ ‖(y : E) - x₀‖ ^ κ :=
      ((continuous_subtype_val.sub (continuous_const (y := x₀))).norm).rpow_const
        fun _ ↦ Or.inr hκ0
    have hmd_cont : Continuous fun y : Metric.sphere (0 : E) 1 ↦
        multiDeriv β (fun z ↦ TauCeti.ballPoissonKernel N z y) x := by
      let evalTuple := ContinuousMultilinearMap.apply ℝ (fun _ : Fin (multiOrder β) ↦ E) ℝ
        (multiIndexTuple β)
      have hc := (continuousOn_iteratedFDeriv_ballPoissonKernel_left
        (multiOrder β)).comp_continuous (continuous_id.prodMk continuous_const)
        fun y ↦ ⟨mem_univ y, hx⟩
      exact (evalTuple.continuous.comp hc).congr fun y ↦ (multiDeriv_def _ _ _).symm
    have hpt : ∀ y : Metric.sphere (0 : E) 1,
        |multiDeriv β (fun z ↦ TauCeti.ballPoissonKernel N z y) x| * ‖(y : E) - x₀‖ ^ κ ≤
          C₁ * (3 : ℝ) ^ (multiOrder β + N - 1) * g y := fun y ↦ by
      have hdist := one_sub_norm_add_le_three_mul_norm_sub hx y.2 hx₀
      have hbase_pos : 0 < (r + ‖(y : E) - x₀‖) / 3 := by
        have : 0 < r := sub_pos.mpr (mem_ball_zero_iff.mp hx)
        have : 0 ≤ ‖(y : E) - x₀‖ := norm_nonneg _; positivity
      have hk_le : |multiDeriv β (fun z ↦ TauCeti.ballPoissonKernel N z y) x| ≤
          C₁ * (3 : ℝ) ^ (multiOrder β + N - 1) /
            (r + ‖(y : E) - x₀‖) ^ (multiOrder β + N - 1) := by
        refine (hker x hx y y.2).trans ((div_le_div_of_nonneg_left hC₁.le (pow_pos hbase_pos _)
          (pow_le_pow_left₀ hbase_pos.le hdist _)).trans_eq ?_)
        rw [div_pow, div_div_eq_mul_div]
      refine (mul_le_mul_of_nonneg_right hk_le (Real.rpow_nonneg (norm_nonneg _) κ)).trans ?_
      rw [div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hg_le y) (by positivity)
    refine (integral_mono
      ((hmd_cont.abs.mul hrpow_cont).integrable_of_hasCompactSupport (.of_compactSpace _))
      (hg_int.const_mul _) hpt).trans ?_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hg_bound (by positivity)).trans_eq (by dsimp only [K]; ring)
  refine ⟨K, by positivity, fun x hx hx_ne ↦ hmain x hx (‖x‖⁻¹ • x) (Or.inr ⟨hx_ne, rfl⟩),
    fun x₀ hx₀ ↦ ?_⟩
  simpa using hmain 0 (mem_ball_self zero_lt_one) x₀ (Or.inl ⟨rfl, hx₀⟩)

/-! ### Smoothness, Differentiation Under the Integral, and Dirichlet Uniqueness -/

/-- The Poisson integral `TauCeti.ballPoissonIntegral g` is $C^\infty$ on the open unit ball for
any boundary function $g$ on $\mathcal{S}$. -/
theorem contDiffOn_ballPoissonIntegral
    (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (TauCeti.ballPoissonIntegral g) (Metric.ball 0 1) := by
  by_cases hg : Integrable g volume.toSphere
  · have hW : IsOpen {q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) | q.1 ≠ q.2} :=
      isOpen_ne_fun continuous_fst continuous_snd
    have hUW : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
        ∀ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1, (x, (y : _)) ∈ {q | q.1 ≠ q.2} :=
      fun x hx y hxy ↦
        (mem_ball_zero_iff.mp hx).ne ((congrArg norm hxy).trans (norm_eq_of_mem_sphere y))
    refine (TauCeti.contDiffOn_integral_smul_of_contDiffOn (n := (⊤ : ℕ∞)) hg
      continuous_subtype_val hW TauCeti.contDiffOn_ballPoissonKernel hUW).congr fun x _ ↦ ?_
    rw [TauCeti.ballPoissonIntegral_def]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
  · rw [funext (TauCeti.ballPoissonIntegral_eq_zero_of_not_integrable hg)]; exact contDiffOn_const

/-- Differentiation under the spherical Poisson integral: for continuous boundary data $g$ on
$\mathcal{S}$ and $x \in B$,
$D^\beta (P_B[g])(x) = \int_{\mathcal{S}} D^\beta_x P_B(x; y) g(y)\,dS_y$. -/
theorem multiDeriv_ballPoissonIntegral (β : Fin N → ℕ)
    {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ} (hg : Continuous g)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.ball 0 1) :
    multiDeriv β (TauCeti.ballPoissonIntegral g) x =
      ∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        multiDeriv β (fun z ↦ TauCeti.ballPoissonKernel N z y) x * g y ∂volume.toSphere := by
  let E := EuclideanSpace ℝ (Fin N)
  let Y := Metric.sphere (0 : E) 1
  let f : Y → E → ℝ := fun y z ↦ TauCeti.ballPoissonKernel N z y * g y
  have hW : IsOpen {q : E × E | q.1 ≠ q.2} := isOpen_ne_fun continuous_fst continuous_snd
  have hK_at : ∀ (k : ℕ∞ω) (y : Y) {z : E}, z ∈ Metric.ball (0 : E) 1 →
      ContDiffAt ℝ k (fun z' ↦ TauCeti.ballPoissonKernel N z' y) z := fun k y {z} hz ↦ by
    have hne : z ≠ (y : E) := fun h ↦
      (mem_ball_zero_iff.mp hz).ne ((congrArg norm h).trans (norm_eq_of_mem_sphere y))
    exact ((TauCeti.contDiffOn_ballPoissonKernel (k := k)).contDiffAt (hW.mem_nhds hne)).comp z
      (contDiffAt_id.prodMk contDiffAt_const)
  have hf_smooth : ∀ y : Y, ContDiffOn ℝ (⊤ : ℕ∞) (f y) (Metric.ball 0 1) := fun y _ hz ↦
    ((hK_at (⊤ : ℕ∞) y hz).mul contDiffAt_const).contDiffWithinAt
  have hjets : ∀ k : ℕ, ContinuousOn (fun p : Y × E ↦ iteratedFDeriv ℝ k (f p.1) p.2)
      (Set.univ ×ˢ Metric.ball 0 1) := fun k ↦ by
    refine ((hg.comp continuous_fst).continuousOn.smul
      (continuousOn_iteratedFDeriv_ballPoissonKernel_left k)).congr fun p hp ↦ ?_
    have hf_smul : f p.1 = g p.1 • (fun z' ↦ TauCeti.ballPoissonKernel N z' p.1) := by
      funext z'; simp [f, mul_comm]
    ext v; rw [hf_smul, iteratedFDeriv_const_smul_apply (hK_at k p.1 hp.2)]; rfl
  have hiter := TauCeti.iteratedFDeriv_integral_of_continuous_jets (μ := volume.toSphere)
    isOpen_ball hf_smooth hjets (multiOrder β) hx
  let evalTuple := ContinuousMultilinearMap.apply ℝ (fun _ : Fin (multiOrder β) ↦ E) ℝ
    (multiIndexTuple β)
  have hint_jet : Integrable (fun y : Y ↦ iteratedFDeriv ℝ (multiOrder β) (f y) x)
      volume.toSphere :=
    ((hjets (multiOrder β)).comp_continuous (continuous_id.prodMk continuous_const)
      fun y ↦ ⟨mem_univ y, hx⟩).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [multiDeriv_def, funext (TauCeti.ballPoissonIntegral_def g), hiter]
  change evalTuple (∫ y : Y, iteratedFDeriv ℝ (multiOrder β) (f y) x ∂volume.toSphere) = _
  rw [← evalTuple.integral_comp_comm hint_jet]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have hf_smul : f y = g y • (fun z ↦ TauCeti.ballPoissonKernel N z y) := by
    funext z; simp [f, mul_comm]
  simp only [evalTuple, ContinuousMultilinearMap.apply_apply, hf_smul,
    iteratedFDeriv_const_smul_apply (hK_at (multiOrder β) y hx),
    smul_apply, multiDeriv_def, smul_eq_mul, mul_comm]

/-- Canonical extension of the unit-ball Poisson integral to $\mathbb{R}^N$, equal to
`TauCeti.ballPoissonIntegral` on `Metric.ball 0 1` and to $\varphi$ outside `Metric.ball 0 1`. -/
def ballPoissonExt (φ : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  @ite ℝ (x ∈ Metric.ball 0 1) (Classical.propDecidable _)
    (TauCeti.ballPoissonIntegral (fun y : Metric.sphere 0 1 ↦ φ y) x) (φ x)

theorem ballPoissonExt_def (φ : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    ballPoissonExt φ x = @ite ℝ (x ∈ Metric.ball 0 1) (Classical.propDecidable _)
      (TauCeti.ballPoissonIntegral (fun y : Metric.sphere 0 1 ↦ φ y) x) (φ x) := by rfl

theorem ballPoissonExt_of_mem_ball (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.ball 0 1) :
    ballPoissonExt φ x = TauCeti.ballPoissonIntegral (fun y : Metric.sphere 0 1 ↦ φ y) x := by
  classical simp [ballPoissonExt_def, hx]

theorem ballPoissonExt_of_notMem_ball (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∉ Metric.ball 0 1) : ballPoissonExt φ x = φ x := by
  classical simp [ballPoissonExt_def, hx]

theorem ballPoissonExt_of_mem_sphere (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.sphere 0 1) : ballPoissonExt φ x = φ x :=
  ballPoissonExt_of_notMem_ball φ fun h ↦
    (mem_ball_zero_iff.mp h).ne (mem_sphere_zero_iff_norm.mp hx)

/-- For continuous boundary data $\varphi$ on $\mathcal{S}$, `ballPoissonExt φ` solves the
unit-ball Laplace–Dirichlet problem. -/
theorem isBallDirichletSolution_ballPoissonExt {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : ContinuousOn φ (Metric.sphere 0 1)) :
    IsBallDirichletSolution φ (ballPoissonExt φ) := by
  let g : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ := fun y ↦ φ y
  obtain ⟨u, _, hu_cont, hu_sph, hu_ball⟩ :=
    TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eq (g := g)
      (hφ.comp_continuous continuous_subtype_val fun y ↦ y.2)
  have heq_cl : Set.EqOn (ballPoissonExt φ) u (Metric.closedBall 0 1) := by
    rw [← ball_union_sphere]; rintro x (hx | hx)
    · rw [ballPoissonExt_of_mem_ball φ hx, hu_ball hx]
    · rw [ballPoissonExt_of_mem_sphere φ hx, hu_sph ⟨x, hx⟩]
  have heq_b : Set.EqOn (ballPoissonExt φ) (TauCeti.ballPoissonIntegral g) (Metric.ball 0 1) :=
    fun x hx ↦ ballPoissonExt_of_mem_ball φ hx
  rw [isBallDirichletSolution_def]
  refine ⟨hu_cont.congr heq_cl,
    ((contDiffOn_ballPoissonIntegral g).of_le (by norm_num)).congr heq_b,
    fun x hx ↦ ?_, fun x hx ↦ ballPoissonExt_of_mem_sphere φ hx⟩
  rw [(InnerProductSpace.laplacian_congr_nhds
    (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx) heq_b)).self_of_nhds]
  simpa using (TauCeti.harmonicOnNhd_ballPoissonIntegral x fun hs ↦
    (mem_ball_zero_iff.mp hx).ne (mem_sphere_zero_iff_norm.mp hs)).2.self_of_nhds

/-- Every solution $w$ of `IsBallDirichletSolution φ w` ($N \ge 1$) agrees on `Metric.ball 0 1`
with the Poisson integral of $\varphi|_{\mathcal{S}}$. -/
theorem eqOn_ballPoissonIntegral_of_isBallDirichletSolution (hN : 1 ≤ N)
    {φ w : EuclideanSpace ℝ (Fin N) → ℝ} (hw : IsBallDirichletSolution φ w) :
    Set.EqOn w (TauCeti.ballPoissonIntegral fun y : Metric.sphere 0 1 ↦ φ y)
      (Metric.ball 0 1) := by
  rw [isBallDirichletSolution_def] at hw
  obtain ⟨hw_cont, hw_cd, hw_lap, hw_bdry⟩ := hw
  have heq := TauCeti.eqOn_ballPoissonIntegral_of_harmonicOnNhd (by omega : N ≠ 0) hw_cont
    fun x hx ↦ ⟨(hw_cd x hx).contDiffAt (isOpen_ball.mem_nhds hx),
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx) fun z hz ↦ hw_lap z hz⟩
  have hbdry_eq : (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦ w y) =
      (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦ φ y) :=
    funext fun y ↦ hw_bdry y y.2
  rwa [hbdry_eq] at heq

/-- Every solution $w$ of `IsBallDirichletSolution φ w` ($N \ge 1$) is $C^\infty$ on the open unit
ball. -/
theorem contDiffOn_ball_of_isBallDirichletSolution (hN : 1 ≤ N)
    {φ w : EuclideanSpace ℝ (Fin N) → ℝ} (hw : IsBallDirichletSolution φ w) :
    ContDiffOn ℝ (⊤ : ℕ∞) w (Metric.ball 0 1) :=
  (contDiffOn_ballPoissonIntegral _).congr
    (eqOn_ballPoissonIntegral_of_isBallDirichletSolution hN hw)

/-- Characterization and uniqueness of solutions to the unit-ball Laplace–Dirichlet problem: for
$N \ge 1$ and $\varphi$ continuous on $\mathcal{S}$, $w$ solves `IsBallDirichletSolution φ w` if
and only if $w$ agrees with `ballPoissonExt φ` throughout `Metric.closedBall 0 1`. -/
theorem isBallDirichletSolution_iff_eqOn_ballPoissonExt (hN : 1 ≤ N)
    {φ w : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContinuousOn φ (Metric.sphere 0 1)) :
    IsBallDirichletSolution φ w ↔ Set.EqOn w (ballPoissonExt φ) (Metric.closedBall 0 1) := by
  refine ⟨fun hw ↦ ?_, fun heq ↦ ?_⟩
  · have hb := eqOn_ballPoissonIntegral_of_isBallDirichletSolution hN hw
    rw [isBallDirichletSolution_def] at hw; rw [← ball_union_sphere]
    rintro x (hx | hx)
    · rw [ballPoissonExt_of_mem_ball φ hx, hb hx]
    · rw [ballPoissonExt_of_mem_sphere φ hx, hw.2.2.2 x hx]
  · have hsol := isBallDirichletSolution_ballPoissonExt hφ
    rw [isBallDirichletSolution_def] at hsol ⊢
    refine ⟨hsol.1.congr heq, hsol.2.1.congr (heq.mono ball_subset_closedBall),
      fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [(InnerProductSpace.laplacian_congr_nhds (Filter.eventuallyEq_of_mem
        (isOpen_ball.mem_nhds hx) (heq.mono ball_subset_closedBall))).self_of_nhds]
      exact hsol.2.2.1 x hx
    · rw [heq (sphere_subset_closedBall hx), ballPoissonExt_of_mem_sphere φ hx]

/-- Every solution $w$ of `IsBallDirichletSolution φ w` ($N \ge 1$) satisfies
$D^\beta w(x) = \int_{\mathcal{S}} D^\beta_x P_B(x; y)\varphi(y)\,dS_y$ for all $x \in B$. -/
theorem multiDeriv_of_isBallDirichletSolution (hN : 1 ≤ N) (β : Fin N → ℕ)
    {φ w : EuclideanSpace ℝ (Fin N) → ℝ} (hw : IsBallDirichletSolution φ w)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.ball 0 1) :
    multiDeriv β w x =
      ∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        multiDeriv β (fun z ↦ TauCeti.ballPoissonKernel N z y) x * φ y ∂volume.toSphere := by
  have heq := eqOn_ballPoissonIntegral_of_isBallDirichletSolution hN hw
  rw [isBallDirichletSolution_def] at hw
  have hbdry_eq : (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦ φ y) =
      (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦ w y) :=
    funext fun y ↦ (hw.2.2.2 y y.2).symm
  have hg : Continuous (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦ φ y) := by
    rw [hbdry_eq]
    exact hw.1.comp_continuous continuous_subtype_val fun y ↦ sphere_subset_closedBall y.2
  rw [multiDeriv_def,
    ((Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx) heq).iteratedFDeriv ℝ
      (multiOrder β)).eq_of_nhds,
    ← multiDeriv_def, multiDeriv_ballPoissonIntegral β hg hx]

end Papers.arxiv_2212_00413
