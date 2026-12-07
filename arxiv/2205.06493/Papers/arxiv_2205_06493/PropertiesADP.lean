module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Arndt, "Regularization Theory of
   the Analytic Deep Prior Approach", arXiv:2205.06493 (v2), https://arxiv.org/abs/2205.06493,
   DOI: https://doi.org/10.1088/1361-6420/ac9011. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_06493.Equivalence

import PaperLib.Analysis.NormedSpace.KadecKlee
import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Parameter Choice, Existence, Stability, and Convergence for ADP

This module develops the parameter comparison, dual-functional coercivity, existence, strong
stability, and Tikhonov/Bregman convergence properties for the Analytic Deep Prior (ADP)
inverse-problem formulation on real Hilbert spaces `X` and `Y`.

## Main declarations

* `Papers.arxiv_2205_06493.tikhonov_param_le_and_singular_of_isADPSolution`: when
  `A† yδ ≠ 0`, any coinciding quadratic-penalty ADP solution (`αADP > 0`) and classical Tikhonov
  minimizer (`αTilde ≥ 0`) satisfy `αTilde ≤ αADP`, and equality `αTilde = αADP` forces the
  singular-vector equation `A (A† yδ) = αADP • yδ`.
* `Papers.arxiv_2205_06493.not_tikhonov_param_le_without_adjoint_ne_zero`: sharpness witness
  for Erratum 1 showing that `αTilde ≤ αADP` fails when `A† yδ = 0`.
* `Papers.arxiv_2205_06493.isNormCoercive_adpDualFunctional`: norm coercivity of
  `adpDualFunctional R` under `R 0 ≠ ⊤` and norm coercivity of `R`.
* `Papers.arxiv_2205_06493.adpDualConstraintSet_eq_sublevel_adpDualFunctional`: identification
  of `adpDualConstraintSet yδ α R` with the sublevel
  `{x | adpDualFunctional R x ≤ ‖yδ‖ ^ 2 / (4 * α)}` when `0 < α` and `adpDualFunctional R` is
  attained on nonempty subdifferentials.
* `Papers.arxiv_2205_06493.not_isNormCoercive_adpDualFunctional_without_dom_zero`: sharpness
  witness for Erratum 2 showing that norm coercivity of `adpDualFunctional R` fails without
  `R 0 ≠ ⊤`.
* `Papers.arxiv_2205_06493.exists_isADPSolution`: existence of ADP solutions for general convex
  proper weakly lower semicontinuous norm-coercive penalties `R` with `R 0 ≠ ⊤`, weakly lower
  semicontinuous `adpDualFunctional R`, and subdifferential attainment (`yδ ≠ 0`, `0 < α`).
* `Papers.arxiv_2205_06493.exists_isADPSolution_half_norm_sq`: unconditional existence of ADP
  solutions for `R(x) = (1 / 2) * ‖x‖ ^ 2` across all `yδ : Y` (including `yδ = 0`) and `0 < α`.
* `Papers.arxiv_2205_06493.stability_isADPSolution_half_norm_sq`: strong norm stability of
  unique boundary-attaining quadratic-penalty ADP solutions as `y k → yHat` via reflexivity and
  the Kadec--Klee property.
* `Papers.arxiv_2205_06493.adpDualFunctional_tikhonov_equiv`: Vasin-type equivalence between
  ADP and `adpDualFunctional R`-penalized Tikhonov regularization when `adpDualFunctional R` has
  convex epigraph (`yδ ≠ 0`, `0 < α`).
* `Papers.arxiv_2205_06493.erealBregmanDistance_adpDualFunctional_le_of_source`: Burger--Osher
  Bregman error bound with respect to `adpDualFunctional R` under the adjoint source condition
  `A† w ∈ ∂(adpDualFunctional R)(xExact)`.

## Source correspondence

* `main_v2.tex`:
  * `\label{lem_parameters}` and `\label{app_proof_parameters}` (lines 313–316, 764–804):
    `Papers.arxiv_2205_06493.tikhonov_param_le_and_singular_of_isADPSolution`.
  * `\label{eq_tildeR}` and `\label{eq_sideconstraint}` (lines 362–370):
    `Papers.arxiv_2205_06493.isNormCoercive_adpDualFunctional`,
    `Papers.arxiv_2205_06493.adpDualConstraintSet_eq_sublevel_adpDualFunctional`.
  * Existence remark (lines 372–376):
    `Papers.arxiv_2205_06493.exists_isADPSolution`,
    `Papers.arxiv_2205_06493.exists_isADPSolution_half_norm_sq`.
  * `\label{theo_stabilityADP}` and `\label{app_proof_stabilityADP}` (lines 381–383, 810–826):
    `Papers.arxiv_2205_06493.stability_isADPSolution_half_norm_sq`.
  * `\label{eq_tikhonovtilde}` and Convergence remark (lines 387–395):
    `Papers.arxiv_2205_06493.adpDualFunctional_tikhonov_equiv`,
    `Papers.arxiv_2205_06493.erealBregmanDistance_adpDualFunctional_le_of_source`.

## Formalization Notes

* Erratum 1 (`\label{lem_parameters}`, `main_v2.tex` lines 313–316): the source states
  `\tilde{\alpha} \leqslant \alpha_{\text{ADP}}` unconditionally whenever the ADP and Tikhonov
  solutions coincide and mentions `A^* y^\delta = 0` only for the equality clause. In fact,
  `A^* y^\delta \neq 0` is already necessary for `\tilde{\alpha} \leqslant \alpha_{\text{ADP}}`:
  if `A = 0` and `y^\delta = 1` on `ℝ`, then `x = 0` is both an ADP solution for `\alphaADP = 1`
  and the Tikhonov minimizer for `\alphaTilde = 2 > 1`; see
  `Papers.arxiv_2205_06493.not_tikhonov_param_le_without_adjoint_ne_zero`.
* Erratum 2 (`\label{eq_tildeR}`, `main_v2.tex` line 370): the source claims that norm coercivity
  of `R` implies norm coercivity of `\tilde{R}(x) = \inf_{v \in \partial R(x)} \langle v, x \rangle`
  via `\langle v, x \rangle = R(x) + R^*(v)`, omitting `0 \in \mathrm{dom}(R)` (`R 0 ≠ ⊤`) needed
  to bound `R^*` below by `-R(0)`. Without `R 0 ≠ ⊤`, `R(x₁, x₂) = ‖x‖^2` on `{x₁ ≥ 1}` (`⊤`
  outside) on `ℝ^2` is convex, nonnegative, proper, sequentially weakly lower semicontinuous, and
  norm-coercive, yet `\tilde{R}(1, k) = ⊥` for every `k : ℕ`, so `\tilde{R}` is not norm-coercive;
  see `Papers.arxiv_2205_06493.not_isNormCoercive_adpDualFunctional_without_dom_zero`.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2205_06493

section HalfNormSqHelpers

private lemma convex_epigraph_half_norm_sq {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] :
    Convex ℝ {p : X × ℝ | (((1 / 2 : ℝ) * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ (p.2 : EReal)} := by
  simpa using (VariationalAnalysis.isStronglyConvexWith_half_mul_norm_sq (H := X) 1).convex_epigraph
    zero_le_one

private lemma isWeakSeqLowerSemicontinuous_half_norm_sq {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] :
    TauCeti.IsWeakSeqLowerSemicontinuous (fun x : X ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)) := by
  have h := (TauCeti.isWeakSeqLowerSemicontinuous_rpow_norm (E := X)
    (by norm_num : (1 : ℝ) ≤ 2)).const_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)
  simpa only [← EReal.coe_mul, Real.rpow_two] using h

private lemma isNormCoercive_half_norm_sq {X : Type*} [NormedAddCommGroup X] :
    TauCeti.IsNormCoercive (fun x : X ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)) :=
  TauCeti.isNormCoercive_of_rpow_norm_le (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 : ℝ) ≤ 2) (β := 0) fun x ↦ by rw [Real.rpow_two, sub_zero]

end HalfNormSqHelpers

section ParameterComparison

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private lemma isMinOn_tikhonov_half_norm_sq_iff (A : X →L[ℝ] Y) (yδ : Y) {α : ℝ} (hα : 0 < α)
    (x : X) :
    IsMinOn (fun z : X ↦ (1 / 2 : ℝ) * ‖A z - yδ‖ ^ 2 + (α / 2) * ‖z‖ ^ 2) univ x ↔
      A.adjoint (A x - yδ) + α • x = 0 := by
  let R₂ : X → EReal := fun z ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)
  have heq :
      IsMinOn (fun z : X ↦ (1 / 2 : ℝ) * ‖A z - yδ‖ ^ 2 + (α / 2) * ‖z‖ ^ 2) univ x ↔
        IsMinOn (A.erealTikhonovFunctional yδ α R₂) univ x := by
    simp only [isMinOn_univ_iff]
    refine forall_congr' fun z ↦ ?_
    have hval (w : X) :
        A.erealTikhonovFunctional yδ α R₂ w =
          (((1 / 2 : ℝ) * ‖A w - yδ‖ ^ 2 + (α / 2) * ‖w‖ ^ 2 : ℝ) : EReal) := by
      rw [A.erealTikhonovFunctional_def]
      dsimp only [R₂]
      rw [← EReal.coe_mul, ← EReal.coe_add]
      congr 1
      ring
    rw [hval x, hval z, EReal.coe_le_coe_iff]
  rw [heq, A.isMinOn_erealTikhonovFunctional_iff_mem_subdifferential yδ hα
    convex_epigraph_half_norm_sq (fun _ ↦ EReal.coe_ne_bot _) ⟨0, EReal.coe_ne_top _⟩ x,
    mem_subdifferential_half_norm_sq_iff]
  constructor
  · intro h
    have hsmul := congrArg (fun z : X ↦ α • z) h
    simp only [smul_neg, smul_inv_smul₀ hα.ne'] at hsmul
    rw [← hsmul]
    abel
  · intro h
    have hsub : A.adjoint (A x - yδ) = -(α • x) := eq_neg_of_add_eq_zero_left h
    rw [hsub, smul_neg, neg_neg, inv_smul_smul₀ hα.ne']

/-- **Parameter comparison**: if `A† yδ ≠ 0`, `0 < αADP`, `0 ≤ αTilde`, `xHat` is an ADP solution
for `R(x) = (1 / 2) * ‖x‖ ^ 2` with parameter `αADP`, and `xHat` also minimizes the classical
Tikhonov functional `(1 / 2) * ‖A x - yδ‖ ^ 2 + (αTilde / 2) * ‖x‖ ^ 2`, then `αTilde ≤ αADP`;
moreover, `αTilde = αADP` implies `A (A† yδ) = αADP • yδ`. -/
theorem tikhonov_param_le_and_singular_of_isADPSolution
    (A : X →L[ℝ] Y) {yδ : Y} (hAdj : A.adjoint yδ ≠ 0) {αADP αTilde : ℝ}
    (hADP : 0 < αADP) (hTilde : 0 ≤ αTilde) {BHat : X →L[ℝ] Y} {xHat : X}
    (hxADP : IsADPSolution A yδ αADP (fun x : X ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal))
      BHat xHat)
    (hxTilde : IsMinOn (fun x : X ↦ (1 / 2 : ℝ) * ‖A x - yδ‖ ^ 2 + (αTilde / 2) * ‖x‖ ^ 2)
      univ xHat) :
    αTilde ≤ αADP ∧ (αTilde = αADP → A (A.adjoint yδ) = αADP • yδ) := by
  rcases eq_or_lt_of_le hTilde with rfl | hTilde_pos
  · exact ⟨hADP.le, fun heq ↦ absurd heq.symm hADP.ne'⟩
  let R₂ : X → EReal := fun x ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)
  have hnorm_eq_tik : ∀ {α : ℝ} {x : X},
      IsMinOn (A.erealTikhonovFunctional yδ α R₂) univ x →
        ∀ z : X, (1 / 2 : ℝ) * ‖A x - yδ‖ ^ 2 + (α / 2) * ‖x‖ ^ 2 ≤
          (1 / 2 : ℝ) * ‖A z - yδ‖ ^ 2 + (α / 2) * ‖z‖ ^ 2 := by
    intro α x hx z
    have hle := isMinOn_iff.mp hx z (mem_univ z)
    rw [A.erealTikhonovFunctional_def, A.erealTikhonovFunctional_def] at hle
    dsimp only [R₂] at hle
    rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hle
    linarith
  obtain ⟨xA, hxA_min⟩ := A.exists_isMinOn_erealTikhonovFunctional yδ hADP
    isWeakSeqLowerSemicontinuous_half_norm_sq isNormCoercive_half_norm_sq
  have hxA_le := hnorm_eq_tik hxA_min xHat
  have hxHat_fid : (1 / 2 : ℝ) * ‖A xHat - yδ‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖A xA - yδ‖ ^ 2 :=
    (isADPSolution_iff_forall_pair.mp hxADP).2 A xA hxA_min
  have hnorm_le : ‖xA‖ ^ 2 ≤ ‖xHat‖ ^ 2 := by
    have hmul : (αADP / 2) * ‖xA‖ ^ 2 ≤ (αADP / 2) * ‖xHat‖ ^ 2 := by linarith
    nlinarith
  have hxTilde_le := isMinOn_iff.mp hxTilde xA (mem_univ xA)
  have hle_α : αTilde ≤ αADP := by
    by_contra! hlt
    have hdiff_pos : 0 < (αTilde - αADP) / 2 := by linarith
    have hprod_le : ((αTilde - αADP) / 2) * (‖xHat‖ ^ 2 - ‖xA‖ ^ 2) ≤ 0 := by linarith
    have hnorm_ge : ‖xHat‖ ^ 2 ≤ ‖xA‖ ^ 2 := by
      have hsub_le : ‖xHat‖ ^ 2 - ‖xA‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hprod_le hdiff_pos
      linarith
    have hnorm_eq : ‖xHat‖ ^ 2 = ‖xA‖ ^ 2 := le_antisymm hnorm_ge hnorm_le
    have hxHat_min_ADP : IsMinOn (fun z : X ↦ (1 / 2 : ℝ) * ‖A z - yδ‖ ^ 2 +
        (αADP / 2) * ‖z‖ ^ 2) univ xHat := by
      refine isMinOn_iff.mpr fun z _ ↦ ?_
      have hxA_z := hnorm_eq_tik hxA_min z
      nlinarith
    have h1 := (isMinOn_tikhonov_half_norm_sq_iff A yδ hADP xHat).mp hxHat_min_ADP
    have h2 := (isMinOn_tikhonov_half_norm_sq_iff A yδ hTilde_pos xHat).mp hxTilde
    have hdiff_smul : (αTilde - αADP) • xHat = 0 := by
      rw [sub_smul]
      calc αTilde • xHat - αADP • xHat
          = (A.adjoint (A xHat - yδ) + αTilde • xHat) -
              (A.adjoint (A xHat - yδ) + αADP • xHat) := by abel
        _ = 0 - 0 := by rw [h2, h1]
        _ = 0 := sub_zero 0
    have hxHat_zero : xHat = 0 :=
      (smul_eq_zero.mp hdiff_smul).resolve_left (sub_ne_zero.mpr hlt.ne')
    subst hxHat_zero
    simp only [map_zero, zero_sub, map_neg, smul_zero, add_zero, neg_eq_zero] at h1
    exact hAdj h1
  refine ⟨hle_α, fun heq ↦ ?_⟩
  subst heq
  have hnorm_eq : A.adjoint (A xHat - yδ) + αTilde • xHat = 0 :=
    (isMinOn_tikhonov_half_norm_sq_iff A yδ hTilde_pos xHat).mp hxTilde
  obtain ⟨hle_ball, hmin_ball⟩ :=
    (exists_isADPSolution_half_norm_sq_iff A yδ hTilde_pos xHat).mp ⟨BHat, hxADP⟩
  have hball_eq : ‖xHat‖ ^ 2 = ‖yδ‖ ^ 2 / (4 * αTilde) := by
    by_contra hne
    have hlt_ball : ‖xHat‖ ^ 2 < ‖yδ‖ ^ 2 / (4 * αTilde) := lt_of_le_of_ne hle_ball hne
    have hgrad_zero : ∀ z : X, ⟪A.adjoint (A xHat - yδ), z⟫_ℝ = 0 := fun z ↦ by
      have hdir : ∀ w : X, 0 ≤ ⟪A.adjoint (A xHat - yδ), w⟫_ℝ := fun w ↦ by
        have hcont : Continuous fun t : ℝ ↦ ‖xHat + t • w‖ ^ 2 := by fun_prop
        have htend0 : Tendsto (fun t : ℝ ↦ ‖xHat + t • w‖ ^ 2) (𝓝[>] (0 : ℝ))
            (𝓝 (‖xHat‖ ^ 2)) := by
          simpa only [zero_smul, add_zero] using
            (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
        have hev_mem : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
            xHat + t • w ∈ {x : X | ‖x‖ ^ 2 ≤ ‖yδ‖ ^ 2 / (4 * αTilde)} :=
          (htend0.eventually (Iio_mem_nhds hlt_ball)).mono fun _ ht ↦ (mem_Iio.mp ht).le
        have hev_ge : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
            0 ≤ ⟪A.adjoint (A xHat - yδ), w⟫_ℝ + (t / 2) * ‖A w‖ ^ 2 := by
          filter_upwards [hev_mem, self_mem_nhdsWithin] with t ht_mem ht_pos
          have hle_t := isMinOn_iff.mp hmin_ball _ ht_mem
          have hexp :
              (1 / 2 : ℝ) * ‖A (xHat + t • w) - yδ‖ ^ 2 - (1 / 2 : ℝ) * ‖A xHat - yδ‖ ^ 2 =
                t * (⟪A.adjoint (A xHat - yδ), w⟫_ℝ + (t / 2) * ‖A w‖ ^ 2) := by
            have hsplit : A (xHat + t • w) - yδ = (A xHat - yδ) + t • A w := by
              rw [map_add, map_smul]
              abel
            rw [hsplit, norm_add_sq_real, real_inner_smul_right, ← A.adjoint_inner_left,
              norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow]
            ring
          have hmul : 0 ≤ t * (⟪A.adjoint (A xHat - yδ), w⟫_ℝ + (t / 2) * ‖A w‖ ^ 2) := by
            linarith
          exact (mul_nonneg_iff_of_pos_left ht_pos).mp hmul
        have hlim_dir :
            Tendsto (fun t : ℝ ↦ ⟪A.adjoint (A xHat - yδ), w⟫_ℝ + (t / 2) * ‖A w‖ ^ 2)
              (𝓝[>] (0 : ℝ)) (𝓝 (⟪A.adjoint (A xHat - yδ), w⟫_ℝ + (0 / 2) * ‖A w‖ ^ 2)) :=
          (by fun_prop : Continuous _).continuousWithinAt
        simpa only [zero_div, zero_mul, add_zero] using ge_of_tendsto hlim_dir hev_ge
      have h1 := hdir z
      have h2 := hdir (-z)
      rw [inner_neg_right] at h2
      linarith
    have hAdj_res : A.adjoint (A xHat - yδ) = 0 :=
      ext_inner_right ℝ fun z ↦ by simpa only [inner_zero_left] using hgrad_zero z
    rw [hAdj_res, zero_add] at hnorm_eq
    have hxHat_zero : xHat = 0 := (smul_eq_zero.mp hnorm_eq).resolve_left hTilde_pos.ne'
    subst hxHat_zero
    simp only [map_zero, zero_sub, map_neg, neg_eq_zero] at hAdj_res
    exact hAdj hAdj_res
  have hαnorm : αTilde * ‖xHat‖ ^ 2 = ‖yδ‖ ^ 2 / 4 := by
    rw [hball_eq]
    field_simp [hTilde_pos.ne']
  have hinner_eq : ‖A xHat - (1 / 2 : ℝ) • yδ‖ ^ 2 = 0 := by
    have h0 := congrArg (fun u : X ↦ ⟪u, xHat⟫_ℝ) hnorm_eq
    rw [inner_add_left, inner_zero_left, A.adjoint_inner_left, inner_sub_left,
      real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_comm (A xHat) yδ, hαnorm] at h0
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hAx : A xHat = (1 / 2 : ℝ) • yδ := by
    have hnorm0 : ‖A xHat - (1 / 2 : ℝ) • yδ‖ = 0 := by
      nlinarith [sq_nonneg ‖A xHat - (1 / 2 : ℝ) • yδ‖, norm_nonneg (A xHat - (1 / 2 : ℝ) • yδ)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  have hAx_sub : A xHat - yδ = -((1 / 2 : ℝ) • yδ) := by
    rw [hAx]
    module
  have hxHat_eq : αTilde • xHat = (1 / 2 : ℝ) • A.adjoint yδ := by
    rw [hAx_sub, map_neg, map_smul] at hnorm_eq
    exact (neg_add_eq_zero.mp hnorm_eq).symm
  have hA_apply := congrArg A hxHat_eq
  rw [map_smul, hAx, map_smul] at hA_apply
  calc A (A.adjoint yδ)
      = (2 : ℝ) • ((1 / 2 : ℝ) • A (A.adjoint yδ)) := by
        rw [smul_smul]
        norm_num
    _ = (2 : ℝ) • (αTilde • ((1 / 2 : ℝ) • yδ)) := by rw [← hA_apply]
    _ = αTilde • yδ := by
        rw [smul_smul, smul_smul]
        congr 1
        ring

/-- Sharpness witness for the adjoint non-vanishing hypothesis: when `A.adjoint yδ = 0` (`A = 0`,
`yδ = 1` on `ℝ`), `xHat = 0` is both an ADP solution at `αADP = 1` and the Tikhonov minimizer at
`αTilde = 2`, violating `αTilde ≤ αADP`. -/
theorem not_tikhonov_param_le_without_adjoint_ne_zero :
    let A : ℝ →L[ℝ] ℝ := 0
    let yδ : ℝ := 1
    let αADP : ℝ := 1
    let αTilde : ℝ := 2
    let BHat : ℝ →L[ℝ] ℝ := 0
    let xHat : ℝ := 0
    A.adjoint yδ = 0 ∧ (0 : ℝ) < αADP ∧ (0 : ℝ) < αTilde ∧
      IsADPSolution A yδ αADP (fun x : ℝ ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)) BHat xHat ∧
      IsMinOn (fun x : ℝ ↦ (1 / 2 : ℝ) * ‖A x - yδ‖ ^ 2 + (αTilde / 2) * ‖x‖ ^ 2)
        univ xHat ∧
      ¬ αTilde ≤ αADP := by
  intro A yδ αADP αTilde BHat xHat
  refine ⟨by simp [A], zero_lt_one, zero_lt_two, ?_, ?_, by norm_num⟩
  · rw [isADPSolution_iff_forall_pair]
    refine ⟨isMinOn_iff.mpr fun x _ ↦ ?_, fun B' x' _ ↦ ?_⟩
    · rw [BHat.erealTikhonovFunctional_def, BHat.erealTikhonovFunctional_def]
      dsimp only [BHat, xHat, αADP]
      rw [zero_apply, zero_apply, zero_sub, norm_zero, zero_pow two_ne_zero, mul_zero,
        EReal.coe_zero, mul_zero, add_zero, ← EReal.coe_mul, ← EReal.coe_add,
        EReal.coe_le_coe_iff, le_add_iff_nonneg_right]
      positivity
    · simp [A, xHat]
  · refine isMinOn_iff.mpr fun x _ ↦ ?_
    dsimp only [A, xHat, αTilde]
    rw [zero_apply, zero_apply, zero_sub, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero,
      le_add_iff_nonneg_right]
    positivity

end ParameterComparison

section DualFunctionalCoercivity

section Coercivity

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- **Dual functional coercivity**: if `R 0 ≠ ⊤` and `R` is norm-coercive, then
`adpDualFunctional R` is norm-coercive. -/
theorem isNormCoercive_adpDualFunctional {R : X → EReal} (hR0 : R 0 ≠ ⊤)
    (hR_coerc : TauCeti.IsNormCoercive R) :
    TauCeti.IsNormCoercive (adpDualFunctional R) := by
  rw [TauCeti.isNormCoercive_iff]
  intro t
  refine (TauCeti.isNormCoercive_iff.mp hR_coerc (t + (R 0).toReal)).subset fun x hx ↦ ?_
  simp only [mem_ofPred_eq] at hx ⊢
  have hle := (sub_le_adpDualFunctional hR0 x).trans hx
  cases hRx : R x with
  | bot => exact bot_le
  | top =>
    rw [hRx, EReal.top_sub_coe] at hle
    exact absurd (top_le_iff.mp hle) (EReal.coe_ne_top t)
  | coe r =>
    rw [hRx, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
    rw [EReal.coe_le_coe_iff]
    linarith

end Coercivity

section SublevelChar

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [SeminormedAddCommGroup Y]

/-- Identification of the dual constraint set `adpDualConstraintSet yδ α R` with the sublevel set
`{x | adpDualFunctional R x ≤ ‖yδ‖ ^ 2 / (4 * α)}` when `0 < α` and the infimum defining
`adpDualFunctional R` is attained whenever `∂R(x)` is nonempty. -/
theorem adpDualConstraintSet_eq_sublevel_adpDualFunctional (yδ : Y) {α : ℝ} (hα : 0 < α)
    {R : X → EReal}
    (htilde_att : ∀ x, (TauCeti.subdifferential (innerₗ X) R x).Nonempty →
      ∃ v ∈ TauCeti.subdifferential (innerₗ X) R x,
        (⟪v, x⟫_ℝ : EReal) = adpDualFunctional R x) :
    adpDualConstraintSet yδ α R =
      {x : X | adpDualFunctional R x ≤ ((‖yδ‖ ^ 2 / (4 * α) : ℝ) : EReal)} := by
  ext x
  rw [mem_adpDualConstraintSet_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨v, hv, hle⟩
    refine (adpDualFunctional_le_of_mem_subdifferential hv).trans (EReal.coe_le_coe_iff.mpr ?_)
    rw [le_div_iff₀ (by positivity)]
    linarith
  · intro hle
    have hne : (TauCeti.subdifferential (innerₗ X) R x).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      rw [adpDualFunctional_eq_top_of_subdifferential_eq_empty hempty] at hle
      exact EReal.coe_ne_top _ (top_le_iff.mp hle)
    obtain ⟨v, hv, hv_eq⟩ := htilde_att x hne
    refine ⟨v, hv, ?_⟩
    rw [← hv_eq, EReal.coe_le_coe_iff, le_div_iff₀ (by positivity)] at hle
    linarith

end SublevelChar

section CoercivitySharpness

private lemma inner_euclideanFin2 (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Sharpness witness for finiteness at the origin: on `EuclideanSpace ℝ (Fin 2)`, the penalty
`R x = ‖x‖ ^ 2` for `1 ≤ x 0` (`⊤` otherwise) has convex epigraph, is nonnegative, proper,
sequentially weakly lower semicontinuous, and norm-coercive, yet `adpDualFunctional R !₂[1, k] = ⊥`
for every `k : ℕ`, so `adpDualFunctional R` fails to be norm-coercive. -/
theorem not_isNormCoercive_adpDualFunctional_without_dom_zero :
    let R : EuclideanSpace ℝ (Fin 2) → EReal :=
      fun x ↦ if 1 ≤ x 0 then ((‖x‖ ^ 2 : ℝ) : EReal) else ⊤
    Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | R p.1 ≤ (p.2 : EReal)} ∧
      (∀ z, 0 ≤ R z) ∧ (∀ z, R z ≠ ⊥) ∧ (∃ x₁, R x₁ ≠ ⊤) ∧
      TauCeti.IsWeakSeqLowerSemicontinuous R ∧ TauCeti.IsNormCoercive R ∧
      ¬ TauCeti.IsNormCoercive (adpDualFunctional R) := by
  classical
  intro R
  have hepi : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | R p.1 ≤ (p.2 : EReal)} := by
    rintro ⟨x₁, t₁⟩ hp₁ ⟨x₂, t₂⟩ hp₂ a b ha hb hab
    simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul, R] at hp₁ hp₂ ⊢
    by_cases hx₁ : 1 ≤ x₁ 0
    · by_cases hx₂ : 1 ≤ x₂ 0
      · simp only [hx₁, ↓reduceIte, EReal.coe_le_coe_iff] at hp₁
        simp only [hx₂, ↓reduceIte, EReal.coe_le_coe_iff] at hp₂
        have hcomb0 : 1 ≤ (a • x₁ + b • x₂) 0 := by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          nlinarith
        simp only [hcomb0, ↓reduceIte, EReal.coe_le_coe_iff]
        have htri : ‖a • x₁ + b • x₂‖ ≤ a * ‖x₁‖ + b * ‖x₂‖ :=
          (norm_add_le _ _).trans (by rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb])
        have hsq : ‖a • x₁ + b • x₂‖ ^ 2 ≤ (a * ‖x₁‖ + b * ‖x₂‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        have hdiff : (a * ‖x₁‖ + b * ‖x₂‖) ^ 2 ≤ a * ‖x₁‖ ^ 2 + b * ‖x₂‖ ^ 2 := by
          have hmul :
              a * ‖x₁‖ ^ 2 + b * ‖x₂‖ ^ 2 - (a * ‖x₁‖ + b * ‖x₂‖) ^ 2 =
                a * b * (‖x₁‖ - ‖x₂‖) ^ 2 := by
            linear_combination (a * ‖x₁‖ ^ 2 + b * ‖x₂‖ ^ 2) * hab.symm
          have hnn : 0 ≤ a * b * (‖x₁‖ - ‖x₂‖) ^ 2 := by positivity
          linarith
        nlinarith
      · simp only [hx₂, ↓reduceIte] at hp₂
        exact absurd (top_le_iff.mp hp₂) (EReal.coe_ne_top _)
    · simp only [hx₁, ↓reduceIte] at hp₁
      exact absurd (top_le_iff.mp hp₁) (EReal.coe_ne_top _)
  have hnn : ∀ z, 0 ≤ R z := fun z ↦ by
    dsimp only [R]
    split_ifs
    · exact EReal.coe_nonneg.mpr (sq_nonneg _)
    · exact le_top
  have hbot : ∀ z, R z ≠ ⊥ := fun z ↦ (EReal.bot_lt_zero.trans_le (hnn z)).ne'
  have hdom : ∃ x₁, R x₁ ≠ ⊤ := ⟨!₂[1, 0], by
    simp only [R, Matrix.cons_val_zero, le_refl, ↓reduceIte]
    exact EReal.coe_ne_top _⟩
  have hlsc_norm : LowerSemicontinuous R := by
    refine lowerSemicontinuous_iff_isClosed_preimage.mpr fun a ↦ ?_
    induction a with
    | top => simp [isClosed_univ]
    | bot =>
      have hempty : R ⁻¹' Iic ⊥ = ∅ := by
        ext x
        simp only [mem_preimage, mem_Iic, le_bot_iff, mem_empty_iff_false, iff_false]
        exact hbot x
      exact hempty ▸ isClosed_empty
    | coe r =>
      have hpre : R ⁻¹' Iic (r : EReal) =
          {x : EuclideanSpace ℝ (Fin 2) | 1 ≤ x 0} ∩
            {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ^ 2 ≤ r} := by
        ext x
        simp only [mem_preimage, mem_Iic, mem_inter_iff, mem_ofPred_eq, R]
        by_cases hx : 1 ≤ x 0
        · simp only [hx, ↓reduceIte, EReal.coe_le_coe_iff, true_and]
        · simp [hx, EReal.coe_ne_top]
      rw [hpre]
      have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
        PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
      exact (isClosed_le continuous_const h0).inter
        (isClosed_le (continuous_norm.pow 2) continuous_const)
  have hlsc : TauCeti.IsWeakSeqLowerSemicontinuous R :=
    hlsc_norm.isWeakSeqLowerSemicontinuous_of_convex_epigraph hepi
  have hcoerc : TauCeti.IsNormCoercive R := by
    refine TauCeti.isNormCoercive_of_rpow_norm_le zero_lt_one (by norm_num : (1 : ℝ) ≤ 2) (β := 0)
      fun x ↦ ?_
    rw [Real.rpow_two, one_mul, sub_zero]
    dsimp only [R]
    split_ifs
    · exact le_rfl
    · exact le_top
  refine ⟨hepi, hnn, hbot, hdom, hlsc, hcoerc, fun hbad ↦ ?_⟩
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (TauCeti.isNormCoercive_iff.mp hbad 0)
  obtain ⟨k, hk⟩ := exists_nat_gt C
  let xk : EuclideanSpace ℝ (Fin 2) := !₂[1, (k : ℝ)]
  have hdual_bot : adpDualFunctional R xk = ⊥ := by
    have hle_m : ∀ m : ℕ, adpDualFunctional R xk ≤ ((2 * (k : ℝ) ^ 2 - (m : ℝ) : ℝ) : EReal) :=
      fun m ↦ by
        have hsub : !₂[-(m : ℝ), 2 * (k : ℝ)] ∈ TauCeti.subdifferential (innerₗ _) R xk := by
          have hxk0 : (1 : ℝ) ≤ xk 0 := by simp [xk]
          have hRxk : R xk = ((‖xk‖ ^ 2 : ℝ) : EReal) := ite_eq_left_iff.mpr fun h ↦ absurd hxk0 h
          rw [TauCeti.mem_subdifferential_iff]
          refine ⟨hbot xk, hRxk ▸ EReal.coe_ne_top _, fun z ↦ ?_⟩
          rw [hRxk]
          dsimp only [R]
          split_ifs with hz
          · have hxk_sq : ‖xk‖ ^ 2 = 1 + (k : ℝ) ^ 2 := by
              rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
              simp [xk]
            have hz_sq : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
              rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
            rw [innerₗ_apply_apply, inner_euclideanFin2, ← EReal.coe_add,
              EReal.coe_le_coe_iff, hxk_sq, hz_sq]
            simp only [PiLp.sub_apply, xk, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one]
            have h1 : 0 ≤ (m : ℝ) * (z 0 - 1) := mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.mpr hz)
            have h2 : 1 ≤ (z 0) ^ 2 := by nlinarith
            have h3 : 0 ≤ (z 1 - (k : ℝ)) ^ 2 := sq_nonneg _
            linarith
          · exact le_top
        have hle := adpDualFunctional_le_of_mem_subdifferential hsub
        rw [inner_euclideanFin2] at hle
        simp only [xk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hle
        convert hle using 2
        ring
    cases hadp : adpDualFunctional R xk with
    | bot => rfl
    | top =>
      have h0 := hadp ▸ hle_m 0
      exact absurd (top_le_iff.mp h0) (EReal.coe_ne_top _)
    | coe r =>
      obtain ⟨m, hm⟩ := exists_nat_gt (2 * (k : ℝ) ^ 2 - r)
      have hm' := hadp ▸ hle_m m
      rw [EReal.coe_le_coe_iff] at hm'
      linarith
  have hmem : xk ∈ {x : EuclideanSpace ℝ (Fin 2) | adpDualFunctional R x ≤ (0 : ℝ)} := by
    rw [mem_ofPred_eq, hdual_bot]
    exact bot_le
  have hnorm_le := hC xk hmem
  have hk_le_norm : (k : ℝ) ≤ ‖xk‖ := by
    have hsq : (k : ℝ) ^ 2 ≤ ‖xk‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [xk]
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg xk) hsq
  linarith

end CoercivitySharpness

end DualFunctionalCoercivity

section ADPExistence

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private lemma exists_subdifferential_zero_and_adpDualFunctional_nonpos {R : X → EReal}
    (hR_lsc : TauCeti.IsWeakSeqLowerSemicontinuous R)
    (hR_coerc : TauCeti.IsNormCoercive R)
    (hR_bot : ∀ z, R z ≠ ⊥) (hR0 : R 0 ≠ ⊤) :
    ∃ x_min : X, (0 : X) ∈ TauCeti.subdifferential (innerₗ X) R x_min ∧
      adpDualFunctional R x_min ≤ 0 := by
  obtain ⟨x_min, -, hx_min, -⟩ := TauCeti.exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace ⟨0, mem_univ 0⟩
    TauCeti.isWeakSeqClosed_univ (hR_lsc.isWeakSeqLowerSemicontinuousOn univ)
    (Or.inr (hR_coerc.isNormCoerciveOn univ))
  have hzero : (0 : X) ∈ TauCeti.subdifferential (innerₗ X) R x_min := by
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨hR_bot x_min, ne_top_of_le_ne_top hR0 (isMinOn_iff.mp hx_min 0 (mem_univ 0)),
      fun z ↦ ?_⟩
    simp only [map_zero, EReal.coe_zero, add_zero]
    exact isMinOn_iff.mp hx_min z (mem_univ z)
  have hle : adpDualFunctional R x_min ≤ 0 := by
    simpa only [inner_zero_left, EReal.coe_zero] using
      adpDualFunctional_le_of_mem_subdifferential hzero
  exact ⟨x_min, hzero, hle⟩

/-- **Existence of ADP solutions**: for `yδ ≠ 0`, `0 < α`, a proper convex weakly lower
semicontinuous norm-coercive penalty `R` with `R 0 ≠ ⊤`, sequentially weakly lower semicontinuous
`adpDualFunctional R`, and subdifferential attainment of `adpDualFunctional R`, there exists an ADP
solution `(B, x₀)` for `(A, yδ, α, R)`. -/
theorem exists_isADPSolution (A : X →L[ℝ] Y) {yδ : Y} (hyδ : yδ ≠ 0) {α : ℝ} (hα : 0 < α)
    {R : X → EReal}
    (hR_conv : Convex ℝ {p : X × ℝ | R p.1 ≤ (p.2 : EReal)})
    (hR_lsc : TauCeti.IsWeakSeqLowerSemicontinuous R)
    (hR_coerc : TauCeti.IsNormCoercive R)
    (hR_bot : ∀ z, R z ≠ ⊥) (hR0 : R 0 ≠ ⊤)
    (htilde_lsc : TauCeti.IsWeakSeqLowerSemicontinuous (adpDualFunctional R))
    (htilde_att : ∀ x, (TauCeti.subdifferential (innerₗ X) R x).Nonempty →
      ∃ v ∈ TauCeti.subdifferential (innerₗ X) R x,
        (⟪v, x⟫_ℝ : EReal) = adpDualFunctional R x) :
    ∃ (B : X →L[ℝ] Y) (x₀ : X), IsADPSolution A yδ α R B x₀ := by
  let C : Set X := adpDualConstraintSet yδ α R
  have hC_eq : C = {x : X | adpDualFunctional R x ≤ ((‖yδ‖ ^ 2 / (4 * α) : ℝ) : EReal)} :=
    adpDualConstraintSet_eq_sublevel_adpDualFunctional yδ hα htilde_att
  obtain ⟨x_min, hzero, _⟩ :=
    exists_subdifferential_zero_and_adpDualFunctional_nonpos hR_lsc hR_coerc hR_bot hR0
  have hx_min_mem : x_min ∈ C := by
    rw [mem_adpDualConstraintSet_iff]
    refine ⟨0, hzero, ?_⟩
    rw [inner_zero_left, mul_zero]
    positivity
  have hC_closed : TauCeti.IsWeakSeqClosed C := by
    rw [hC_eq, TauCeti.isWeakSeqClosed_iff]
    intro u x hu hlim
    rw [mem_ofPred_eq]
    refine (TauCeti.isWeakSeqLowerSemicontinuous_iff.mp htilde_lsc hlim).trans ?_
    exact (liminf_le_liminf (Eventually.of_forall fun n ↦ by
      simpa only [mem_ofPred_eq] using hu n)).trans_eq (liminf_const _)
  have hC_bdd : Bornology.IsBounded C := by
    rw [hC_eq]
    exact TauCeti.isNormCoercive_iff.mp (isNormCoercive_adpDualFunctional hR0 hR_coerc)
      (‖yδ‖ ^ 2 / (4 * α))
  let φ : X → EReal := fun x ↦ (((1 / 2 : ℝ) * ‖A x - yδ‖ ^ 2 : ℝ) : EReal)
  have hφ_eq : φ = A.erealTikhonovFunctional yδ 0 (fun _ ↦ 0) := by
    ext x
    rw [A.erealTikhonovFunctional_zero_param]
  have hφ_lsc : TauCeti.IsWeakSeqLowerSemicontinuous φ := by
    rw [hφ_eq]
    exact A.isWeakSeqLowerSemicontinuous_erealTikhonovFunctional yδ le_rfl
      (TauCeti.isWeakSeqLowerSemicontinuous_const 0)
  obtain ⟨x₀, hx₀_mem, hx₀_min, -⟩ := TauCeti.exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace ⟨x_min, hx_min_mem⟩ hC_closed
    (hφ_lsc.isWeakSeqLowerSemicontinuousOn C) (Or.inl hC_bdd)
  have hx₀_min_real : IsMinOn (fun x : X ↦ (1 / 2 : ℝ) * ‖A x - yδ‖ ^ 2) C x₀ :=
    isMinOn_iff.mpr fun x hx ↦ EReal.coe_le_coe_iff.mp (isMinOn_iff.mp hx₀_min x hx)
  obtain ⟨B, hB⟩ :=
    (exists_isADPSolution_iff_dualConstraint A hyδ hα hR_conv hR_bot ⟨0, hR0⟩ x₀).mpr
      ⟨hx₀_mem, hx₀_min_real⟩
  exact ⟨B, x₀, hB⟩

/-- **Unconditional existence of quadratic-penalty ADP solutions**: for `R(x) = (1 / 2) * ‖x‖ ^ 2`,
every `A : X →L[ℝ] Y`, every `yδ : Y` (including `yδ = 0`), and `0 < α`, an ADP solution `(B, x₀)`
exists. -/
theorem exists_isADPSolution_half_norm_sq (A : X →L[ℝ] Y) (yδ : Y) {α : ℝ} (hα : 0 < α) :
    ∃ (B : X →L[ℝ] Y) (x₀ : X),
      IsADPSolution A yδ α (fun x : X ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)) B x₀ := by
  let r : ℝ := ‖yδ‖ / (2 * Real.sqrt α)
  have hr_nn : 0 ≤ r := by positivity
  have hr_sq : r ^ 2 = ‖yδ‖ ^ 2 / (4 * α) := by
    dsimp only [r]
    rw [div_pow, mul_pow, Real.sq_sqrt hα.le]
    ring
  have hball_eq :
      {x : X | ‖x‖ ^ 2 ≤ ‖yδ‖ ^ 2 / (4 * α)} = Metric.closedBall (0 : X) r := by
    ext x
    simp only [mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right, ← hr_sq]
    exact ⟨fun h ↦ le_of_pow_le_pow_left₀ two_ne_zero hr_nn h,
      fun h ↦ pow_le_pow_left₀ (norm_nonneg x) h 2⟩
  let C : Set X := Metric.closedBall (0 : X) r
  have hC_closed : TauCeti.IsWeakSeqClosed C :=
    Metric.isClosed_closedBall.isWeakSeqClosed_of_convex (convex_closedBall 0 r)
  let φ : X → EReal := fun x ↦ (((1 / 2 : ℝ) * ‖A x - yδ‖ ^ 2 : ℝ) : EReal)
  have hφ_eq : φ = A.erealTikhonovFunctional yδ 0 (fun _ ↦ 0) := by
    ext x
    rw [A.erealTikhonovFunctional_zero_param]
  have hφ_lsc : TauCeti.IsWeakSeqLowerSemicontinuous φ := by
    rw [hφ_eq]
    exact A.isWeakSeqLowerSemicontinuous_erealTikhonovFunctional yδ le_rfl
      (TauCeti.isWeakSeqLowerSemicontinuous_const 0)
  obtain ⟨x₀, hx₀_mem, hx₀_min, -⟩ := TauCeti.exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
    ⟨0, Metric.mem_closedBall_self hr_nn⟩ hC_closed
    (hφ_lsc.isWeakSeqLowerSemicontinuousOn C) (Or.inl Metric.isBounded_closedBall)
  have hx₀_ball : ‖x₀‖ ^ 2 ≤ ‖yδ‖ ^ 2 / (4 * α) := by
    change x₀ ∈ {x : X | ‖x‖ ^ 2 ≤ ‖yδ‖ ^ 2 / (4 * α)}
    rwa [hball_eq]
  have hx₀_min_real :
      IsMinOn (fun x : X ↦ (1 / 2 : ℝ) * ‖A x - yδ‖ ^ 2)
        {x : X | ‖x‖ ^ 2 ≤ ‖yδ‖ ^ 2 / (4 * α)} x₀ := by
    rw [hball_eq]
    exact isMinOn_iff.mpr fun x hx ↦ EReal.coe_le_coe_iff.mp (isMinOn_iff.mp hx₀_min x hx)
  obtain ⟨B, hB⟩ :=
    (exists_isADPSolution_half_norm_sq_iff A yδ hα x₀).mpr ⟨hx₀_ball, hx₀_min_real⟩
  exact ⟨B, x₀, hB⟩

end ADPExistence

section ADPStability

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **Strong stability of quadratic-penalty ADP solutions**:
if `y k → yHat` in `Y`, each `(B k, x k)` solves the quadratic-penalty ADP problem for `y k`
with equality `‖x k‖ ^ 2 = ‖y k‖ ^ 2 / (4 * α)`, `(BHat, xHat)` solves the quadratic-penalty
ADP problem for `yHat` with `‖xHat‖ ^ 2 = ‖yHat‖ ^ 2 / (4 * α)`, and the `x`-component of the
ADP solution at `yHat` is unique, then `x k → xHat` in norm in `X`. -/
theorem stability_isADPSolution_half_norm_sq
    (A : X →L[ℝ] Y) {α : ℝ} (hα : 0 < α) {y : ℕ → Y} {yHat : Y}
    (hy : Tendsto y atTop (𝓝 yHat)) {B : ℕ → X →L[ℝ] Y} {x : ℕ → X}
    (hx : ∀ k, IsADPSolution A (y k) α
      (fun z : X ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)) (B k) (x k))
    (hx_eq : ∀ k, ‖x k‖ ^ 2 = ‖y k‖ ^ 2 / (4 * α))
    {BHat : X →L[ℝ] Y} {xHat : X}
    (hxHat : IsADPSolution A yHat α
      (fun z : X ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)) BHat xHat)
    (hxHat_eq : ‖xHat‖ ^ 2 = ‖yHat‖ ^ 2 / (4 * α))
    (hxHat_uniq : ∀ ⦃z₁ z₂ : X⦄,
      (∃ B₁, IsADPSolution A yHat α
        (fun w : X ↦ (((1 / 2 : ℝ) * ‖w‖ ^ 2 : ℝ) : EReal)) B₁ z₁) →
      (∃ B₂, IsADPSolution A yHat α
        (fun w : X ↦ (((1 / 2 : ℝ) * ‖w‖ ^ 2 : ℝ) : EReal)) B₂ z₂) → z₁ = z₂) :
    Tendsto x atTop (𝓝 xHat) := by
  have hnorm_sq : Tendsto (fun k ↦ ‖x k‖ ^ 2) atTop (𝓝 (‖xHat‖ ^ 2)) := by
    have hlim_y : Tendsto (fun k ↦ ‖y k‖ ^ 2 / (4 * α)) atTop (𝓝 (‖yHat‖ ^ 2 / (4 * α))) :=
      ((hy.norm.pow 2).div_const (4 * α))
    simpa only [hx_eq, hxHat_eq] using hlim_y
  have hnorm_tendsto : Tendsto (fun k ↦ ‖x k‖) atTop (𝓝 ‖xHat‖) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto (‖xHat‖ ^ 2)).comp hnorm_sq
  have hweak : Tendsto (fun k ↦ toWeakSpace ℝ X (x k)) atTop (𝓝 (toWeakSpace ℝ X xHat)) := by
    refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
    let v : ℕ → X := fun k ↦ x (ν k)
    have hv_bdd : Bornology.IsBounded (range v) := by
      obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp
        (Metric.isBounded_range_of_tendsto _ hnorm_tendsto)
      refine isBounded_iff_forall_norm_le.mpr ⟨M, ?_⟩
      rintro _ ⟨k, rfl⟩
      simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
        hM (‖x (ν k)‖) (mem_range_self (ν k))
    obtain ⟨x_inf, τ, hτ, hlim⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
      (TauCeti.isCompact_closure_toWeakSpace_of_isBounded
        TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace hv_bdd)
      (fun k ↦ mem_range_self k)
    let φ : ℕ → ℕ := fun j ↦ ν (τ j)
    have hφ : Tendsto φ atTop atTop := hν.comp hτ.tendsto_atTop
    have hx_inf_norm_le : ‖x_inf‖ ≤ ‖xHat‖ := by
      have hweak_norm := NormedSpace.norm_le_liminf_of_tendsto_weak (𝕜 := ℝ) hlim
      have hnorm_sub : Tendsto (fun j ↦ ‖x (φ j)‖) atTop (𝓝 ‖xHat‖) :=
        hnorm_tendsto.comp hφ
      exact hweak_norm.trans_eq hnorm_sub.liminf_eq
    have hx_inf_ball : ‖x_inf‖ ^ 2 ≤ ‖yHat‖ ^ 2 / (4 * α) := by
      rw [← hxHat_eq]
      exact pow_le_pow_left₀ (norm_nonneg _) hx_inf_norm_le 2
    have hmin_ball : IsMinOn (fun z : X ↦ (1 / 2 : ℝ) * ‖A z - yHat‖ ^ 2)
        {z : X | ‖z‖ ^ 2 ≤ ‖yHat‖ ^ 2 / (4 * α)} x_inf := by
      refine isMinOn_iff.mpr fun z hz ↦ ?_
      rw [mem_ofPred_eq] at hz
      by_cases hy0 : yHat = 0
      · subst hy0
        rw [norm_zero, zero_pow two_ne_zero, zero_div] at hz hx_inf_ball
        have hz0 : z = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖z‖, norm_nonneg z])
        have hx0 : x_inf = 0 :=
          norm_eq_zero.mp (by nlinarith [sq_nonneg ‖x_inf‖, norm_nonneg x_inf])
        rw [hz0, hx0]
      · have hy_pos : 0 < ‖yHat‖ ^ 2 / (4 * α) := by
          have hy_n : 0 < ‖yHat‖ := norm_pos_iff.mpr hy0
          positivity
        have hweak_res :
            Tendsto (fun j ↦ toWeakSpace ℝ Y (A (x (φ j)) - y (φ j))) atTop
              (𝓝 (toWeakSpace ℝ Y (A x_inf - yHat))) := by
          rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
          intro g
          have h1 : Tendsto (fun j ↦ g (A (x (φ j)))) atTop (𝓝 (g (A x_inf))) :=
            TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim (g.comp A)
          have h2 : Tendsto (fun j ↦ g (y (φ j))) atTop (𝓝 (g yHat)) :=
            (g.continuous.tendsto yHat).comp (hy.comp hφ)
          simpa only [map_sub] using h1.sub h2
        have hres_le : ∀ t ∈ Ioo (0 : ℝ) 1, ‖A x_inf - yHat‖ ≤ ‖A (t • z) - yHat‖ := by
          intro t ht
          have ht_ball : ‖t • z‖ ^ 2 < ‖yHat‖ ^ 2 / (4 * α) := by
            rw [norm_smul, Real.norm_of_nonneg ht.1.le, mul_pow]
            have ht_sq : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
            calc t ^ 2 * ‖z‖ ^ 2 ≤ t ^ 2 * (‖yHat‖ ^ 2 / (4 * α)) :=
                  mul_le_mul_of_nonneg_left hz (sq_nonneg t)
              _ < 1 * (‖yHat‖ ^ 2 / (4 * α)) :=
                  mul_lt_mul_of_pos_right ht_sq hy_pos
              _ = ‖yHat‖ ^ 2 / (4 * α) := one_mul _
          have hyφ : Tendsto (fun j ↦ ‖y (φ j)‖ ^ 2 / (4 * α)) atTop
              (𝓝 (‖yHat‖ ^ 2 / (4 * α))) :=
            (((hy.comp hφ).norm.pow 2).div_const (4 * α))
          have hev_mem : ∀ᶠ j in atTop, ‖t • z‖ ^ 2 ≤ ‖y (φ j)‖ ^ 2 / (4 * α) :=
            (hyφ.eventually (Ioi_mem_nhds ht_ball)).mono fun _ hj ↦ (mem_Ioi.mp hj).le
          have hev_norm : ∀ᶠ j in atTop,
              ((‖A (x (φ j)) - y (φ j)‖ : ℝ) : EReal) ≤ ((‖A (t • z) - y (φ j)‖ : ℝ) : EReal) := by
            refine hev_mem.mono fun j hj ↦ EReal.coe_le_coe_iff.mpr ?_
            have hmin_j := ((exists_isADPSolution_half_norm_sq_iff A (y (φ j)) hα
              (x (φ j))).mp ⟨B (φ j), hx (φ j)⟩).2
            have hle_j := isMinOn_iff.mp hmin_j (t • z) hj
            have hsq_j : ‖A (x (φ j)) - y (φ j)‖ ^ 2 ≤ ‖A (t • z) - y (φ j)‖ ^ 2 := by
              linarith
            exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq_j
          have hereal : ((‖A x_inf - yHat‖ : ℝ) : EReal) ≤
              liminf (fun j ↦ ((‖A (x (φ j)) - y (φ j)‖ : ℝ) : EReal)) atTop :=
            TauCeti.isWeakSeqLowerSemicontinuous_iff.mp TauCeti.isWeakSeqLowerSemicontinuous_norm
              hweak_res
          have hlim_rhs : Tendsto (fun j ↦ ((‖A (t • z) - y (φ j)‖ : ℝ) : EReal)) atTop
              (𝓝 ((‖A (t • z) - yHat‖ : ℝ) : EReal)) :=
            (continuous_coe_real_ereal.tendsto _).comp
              ((tendsto_const_nhds.sub (hy.comp hφ)).norm)
          have hle_ereal := (hereal.trans (liminf_le_liminf hev_norm)).trans_eq hlim_rhs.liminf_eq
          exact EReal.coe_le_coe_iff.mp hle_ereal
        have hlim_t : Tendsto (fun n : ℕ ↦ ‖A ((1 - 1 / ((n : ℝ) + 2)) • z) - yHat‖)
            atTop (𝓝 ‖A z - yHat‖) := by
          have ht1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) := by
            refine tendsto_const_nhds.sub ?_
            exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
              (tendsto_add_atTop_nat 1) |>.congr fun n ↦ by
                simp only [Function.comp_def]
                push_cast
                ring
          rw [sub_zero] at ht1
          have hsmul : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) • z) atTop (𝓝 z) := by
            simpa only [one_smul] using ht1.smul_const z
          exact ((A.continuous.tendsto z).comp hsmul |>.sub tendsto_const_nhds).norm
        have hnorm_le_z : ‖A x_inf - yHat‖ ≤ ‖A z - yHat‖ := by
          refine ge_of_tendsto hlim_t (Eventually.of_forall fun n ↦ ?_)
          refine hres_le _ ⟨?_, ?_⟩
          · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
            have hdiv : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
              div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith)
            linarith
          · have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
            linarith
        have hsq_le_z : ‖A x_inf - yHat‖ ^ 2 ≤ ‖A z - yHat‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_le_z 2
        linarith
    have hx_inf_sol :
        ∃ B_inf, IsADPSolution A yHat α
          (fun w : X ↦ (((1 / 2 : ℝ) * ‖w‖ ^ 2 : ℝ) : EReal)) B_inf x_inf :=
      (exists_isADPSolution_half_norm_sq_iff A yHat hα x_inf).mpr ⟨hx_inf_ball, hmin_ball⟩
    have hx_inf_eq : x_inf = xHat := hxHat_uniq hx_inf_sol ⟨BHat, hxHat⟩
    exact ⟨τ, hx_inf_eq ▸ hlim⟩
  exact NormedSpace.HasKadecKlee.tendsto_of_tendsto_weak_of_tendsto_norm hweak hnorm_tendsto

end ADPStability

section ADPTikhonovAndBregman

private lemma convexOn_half_norm_sq_sub {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (A : X →L[ℝ] Y) (y : Y) :
    ConvexOn ℝ univ (fun x : X ↦ (1 / 2 : ℝ) * ‖A x - y‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ z _ a b ha hb hab ↦ ?_⟩
  have hlin : A (a • x + b • z) - y = a • (A x - y) + b • (A z - y) := by
    calc A (a • x + b • z) - y
        = a • A x + b • A z - (a + b) • y := by rw [map_add, map_smul, map_smul, hab, one_smul]
      _ = a • (A x - y) + b • (A z - y) := by rw [add_smul, smul_sub, smul_sub]; abel
  have htri : ‖A (a • x + b • z) - y‖ ≤ a * ‖A x - y‖ + b * ‖A z - y‖ := by
    rw [hlin]
    exact (norm_add_le _ _).trans (by rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb])
  have hsq : ‖A (a • x + b • z) - y‖ ^ 2 ≤ (a * ‖A x - y‖ + b * ‖A z - y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hdiff : (a * ‖A x - y‖ + b * ‖A z - y‖) ^ 2 ≤
      a * ‖A x - y‖ ^ 2 + b * ‖A z - y‖ ^ 2 := by
    have hmul : a * ‖A x - y‖ ^ 2 + b * ‖A z - y‖ ^ 2 - (a * ‖A x - y‖ + b * ‖A z - y‖) ^ 2 =
        a * b * (‖A x - y‖ - ‖A z - y‖) ^ 2 := by
      linear_combination (a * ‖A x - y‖ ^ 2 + b * ‖A z - y‖ ^ 2) * hab.symm
    have hnn : 0 ≤ a * b * (‖A x - y‖ - ‖A z - y‖) ^ 2 := by positivity
    linarith
  simp only [smul_eq_mul]
  linarith

section TikhonovAndBregmanTheorems

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **Vasin-type Tikhonov equivalence for `adpDualFunctional R`**:
for `yδ ≠ 0`, `0 < α`, a convex nonnegative weakly lower semicontinuous norm-coercive penalty `R`
with `R 0 ≠ ⊤`, and convex `adpDualFunctional R` attained on nonempty subdifferentials, `x₀` is an
ADP solution iff `adpDualFunctional R x₀ ≤ ‖yδ‖ ^ 2 / (4 * α)` and there exists `αTilde ≥ 0`
satisfying complementary slackness such that `x₀` minimizes
`(1 / 2) * ‖A x - yδ‖ ^ 2 + αTilde * (adpDualFunctional R x).toReal` on
`{x | adpDualFunctional R x ≠ ⊤}` (and in `EReal` on `univ` when `0 < αTilde`). -/
theorem adpDualFunctional_tikhonov_equiv (A : X →L[ℝ] Y) {yδ : Y} (hyδ : yδ ≠ 0) {α : ℝ}
    (hα : 0 < α) {R : X → EReal}
    (hR_conv : Convex ℝ {p : X × ℝ | R p.1 ≤ (p.2 : EReal)})
    (hR_lsc : TauCeti.IsWeakSeqLowerSemicontinuous R) (hR_coerc : TauCeti.IsNormCoercive R)
    (hR_nn : ∀ z, 0 ≤ R z) (hR0 : R 0 ≠ ⊤)
    (htilde_conv : Convex ℝ {p : X × ℝ | adpDualFunctional R p.1 ≤ (p.2 : EReal)})
    (htilde_att : ∀ x, (TauCeti.subdifferential (innerₗ X) R x).Nonempty →
      ∃ v ∈ TauCeti.subdifferential (innerₗ X) R x,
        (⟪v, x⟫_ℝ : EReal) = adpDualFunctional R x)
    (x₀ : X) :
    (∃ B : X →L[ℝ] Y, IsADPSolution A yδ α R B x₀) ↔
      adpDualFunctional R x₀ ≤ ((‖yδ‖ ^ 2 / (4 * α) : ℝ) : EReal) ∧
        ∃ αTilde : ℝ, 0 ≤ αTilde ∧
          αTilde * ((adpDualFunctional R x₀).toReal - ‖yδ‖ ^ 2 / (4 * α)) = 0 ∧
          IsMinOn (fun x : X ↦ (1 / 2 : ℝ) * ‖A x - yδ‖ ^ 2 +
            αTilde * (adpDualFunctional R x).toReal)
            {x : X | adpDualFunctional R x ≠ ⊤} x₀ ∧
          (0 < αTilde →
            IsMinOn (fun x : X ↦ (((1 / 2 : ℝ) * ‖A x - yδ‖ ^ 2 : ℝ) : EReal) +
              (αTilde : EReal) * adpDualFunctional R x) univ x₀) := by
  have hR_bot : ∀ z, R z ≠ ⊥ := fun z ↦ (EReal.bot_lt_zero.trans_le (hR_nn z)).ne'
  rw [exists_isADPSolution_iff_dualConstraint A hyδ hα hR_conv hR_bot ⟨0, hR0⟩ x₀,
    adpDualConstraintSet_eq_sublevel_adpDualFunctional yδ hα htilde_att]
  refine and_congr_right fun hfeas ↦ ?_
  obtain ⟨x_s, -, hxs_le⟩ :=
    exists_subdifferential_zero_and_adpDualFunctional_nonpos hR_lsc hR_coerc hR_bot hR0
  have hy_pos : (0 : ℝ) < ‖yδ‖ ^ 2 / (4 * α) := by
    have hy_n : 0 < ‖yδ‖ := norm_pos_iff.mpr hyδ
    positivity
  have hsl : ∃ x_s : X, adpDualFunctional R x_s < ((‖yδ‖ ^ 2 / (4 * α) : ℝ) : EReal) :=
    ⟨x_s, hxs_le.trans_lt (EReal.coe_lt_coe_iff.mpr hy_pos)⟩
  exact ContinuousLinearMap.erealIvanov_equiv_tikhonov_of_hasSlater
    (convexOn_half_norm_sq_sub A yδ) htilde_conv (adpDualFunctional_ne_bot_of_nonneg hR_nn hR0) hsl
    hfeas

/-- **Burger--Osher Bregman distance bound with respect to `adpDualFunctional R`**: under
`0 < αTilde`, `A xExact = yExact`, `‖yδ - yExact‖ ≤ δ`, the adjoint source condition
`A† w ∈ ∂(adpDualFunctional R)(xExact)`, and global minimality of `xα` for
`(1 / 2) * ‖A x - yδ‖ ^ 2 + αTilde * adpDualFunctional R x`, there exists a finite nonnegative
element `d ∈ InnerProductSpace.erealBregmanDistance (adpDualFunctional R) xα xExact` satisfying
`d ≤ (δ + αTilde * ‖w‖) ^ 2 / (2 * αTilde)`. -/
theorem erealBregmanDistance_adpDualFunctional_le_of_source
    (A : X →L[ℝ] Y) {R : X → EReal} {xExact xα : X} {yExact yδ w : Y} {αTilde δ : ℝ}
    (hαTilde : 0 < αTilde) (hxEq : A xExact = yExact) (hnoise : ‖yδ - yExact‖ ≤ δ)
    (hsrc : A.adjoint w ∈ TauCeti.subdifferential (innerₗ X) (adpDualFunctional R) xExact)
    (hmin : IsMinOn (fun x : X ↦ (((1 / 2 : ℝ) * ‖A x - yδ‖ ^ 2 : ℝ) : EReal) +
        (αTilde : EReal) * adpDualFunctional R x) univ xα) :
    ∃ d : ℝ,
      (d : EReal) ∈ InnerProductSpace.erealBregmanDistance (adpDualFunctional R) xα xExact ∧
        0 ≤ d ∧ d ≤ (δ + αTilde * ‖w‖) ^ 2 / (2 * αTilde) := by
  have hmin' : IsMinOn (A.erealTikhonovFunctional yδ αTilde (adpDualFunctional R)) univ xα := by
    convert hmin using 2
    exact A.erealTikhonovFunctional_def yδ αTilde (adpDualFunctional R) _
  exact ⟨_, InnerProductSpace.erealBregmanDistance_erealTikhonov_le_of_source A hαTilde hxEq hnoise
    hsrc hmin'⟩

end TikhonovAndBregmanTheorems

end ADPTikhonovAndBregman

end Papers.arxiv_2205_06493
