module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilay Duruk Mutlubas, Igor Leite Freire,
   "The Cauchy problem and continuation of periodic solutions for a generalized Camassa-Holm
   equation", arXiv:2202.07110, https://arxiv.org/abs/2202.07110, DOI:
   https://doi.org/10.1080/00036811.2022.2057304. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07110.Equivalences
public import Papers.arxiv_2202_07110.GalerkinApprox

import PaperLib.Analysis.TorusSobolev.FriedrichsCommutator
import PaperLib.Analysis.TorusSobolev.SpectralMollifier
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2202_07110.EnergyUniqueness
import Papers.arxiv_2202_07110.PeriodicConvolution
import TauCeti.Analysis.ODE.Gronwall

/-!
# Local Well-Posedness and Continuation for `(2.2.1)` in $H^3(\mathbb{S})$

This module proves (under standard Lean axioms):
1. Self-adjointness of `projMode N 1` in `RealFracSobolev (Fin 1) 1`, the uniform $H^1$ Cauchy
   estimate for the Galerkin approximants `galerkinSol c u₀ N`, and uniform $H^2$ convergence to
   a continuous limit `v`.
2. Upgrading `v` into $H^3(\mathbb{S})$ via `PeriodicSobolev.ofRealFourierCoeffs`, together with
   the weak $H^1(\mathbb{S})$ integral and differential formulation obtained by dominated
   convergence.
3. Uniform-in-`ε` commutator energy Lipschitz estimates for spectral mollifications, strong $H^3$
   continuity of the limit curve `u`, and verification of `IsZeroEqSolutionOn`.
4. Public local existence in $H^3(\mathbb{S})$, two-sided local existence via time reversal,
   time-translation invariance, solution gluing, and continuation of bounded solutions.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_07110

open Filter MeasureTheory Metric Set Topology
open UnitAddTorus
open scoped ContDiff InnerProductSpace Interval Real

/-! ### 1. Self-Adjointness of `projMode` in `RealFracSobolev (Fin 1) 1` -/

section RealFracProjMode

/-- Self-adjointness of `projMode N 1` in the `RealFracSobolev (Fin 1) 1` inner product
(whose Fourier weight `(1 + k ^ 2) ^ 1` differs from the `PeriodicSobolev 1 1 1` weight). -/
theorem inner_toRealFracSobolev_projMode_self (N : ℕ) (u v : PeriodicSobolev 1 1 1) :
    ⟪(projMode N 1 u).toRealFracSobolev, v.toRealFracSobolev⟫_ℝ =
      ⟪u.toRealFracSobolev, (projMode N 1 v).toRealFracSobolev⟫_ℝ := by
  have h1 := RealFracSobolev.hasSum_inner (projMode N 1 u).toRealFracSobolev v.toRealFracSobolev
  have h2 := RealFracSobolev.hasSum_inner u.toRealFracSobolev (projMode N 1 v).toRealFracSobolev
  refine h1.unique (h2.congr_fun fun k ↦ ?_)
  simp only [PeriodicSobolev.val_toRealFracSobolev, torusCosCoeff_periodicL2ToVolCLE one_pos,
    torusSinCoeff_periodicL2ToVolCLE one_pos, torusCosCoeff_projMode, torusSinCoeff_projMode]
  split_ifs <;> ring

private lemma inner_toRealFracSobolev_projMode_sub_eq_zero {N M : ℕ} (hNM : N ≤ M)
    {u : PeriodicSobolev 1 1 1} (hu : projMode N 1 u = u) (w : PeriodicSobolev 1 1 1) :
    ⟪u.toRealFracSobolev, (projMode M 1 w - w).toRealFracSobolev⟫_ℝ = 0 := by
  have huM : projMode M 1 u = u := by rw [← hu, projMode_mono hNM 1 u, hu]
  rw [map_sub, inner_sub_right, ← inner_toRealFracSobolev_projMode_self M u w, huM, sub_self]

private lemma inner_toRealFracSobolev_sub_projMode_right (N : ℕ) (u w : PeriodicSobolev 1 1 1) :
    ⟪u.toRealFracSobolev, (projMode N 1 w - w).toRealFracSobolev⟫_ℝ =
      ⟪(projMode N 1 u - u).toRealFracSobolev, w.toRealFracSobolev⟫_ℝ := by
  rw [map_sub, map_sub, inner_sub_right, inner_sub_left,
    inner_toRealFracSobolev_projMode_self N u w]

end RealFracProjMode

/-! ### 2. $H^1$ Cauchy Estimate and Uniform $H^2$ Convergence of Galerkin Approximants -/

section UniformH2Convergence

private lemma continuous_zeroEqRhs (c : ℝ) : Continuous (zeroEqRhs c) := by
  rw [Metric.continuous_iff]
  intro u ε hε
  obtain ⟨L, hL0, hLip⟩ := exists_const_zeroEqRhs_lipschitzOn (‖u‖ + 1) (by positivity)
  let K : ℝ := |c| * L + 1
  have hK : 0 < K := by positivity
  refine ⟨min 1 (ε / K), lt_min zero_lt_one (div_pos hε hK), fun v hv ↦ ?_⟩
  rw [dist_eq_norm] at hv ⊢
  have hv_norm : ‖v‖ ≤ ‖u‖ + 1 := by
    calc ‖v‖ = ‖u + (v - u)‖ := by rw [add_sub_cancel]
      _ ≤ ‖u‖ + ‖v - u‖ := norm_add_le _ _
      _ ≤ ‖u‖ + 1 := add_le_add_right (hv.le.trans (min_le_left _ _)) _
  have hbd := hLip c v u hv_norm (by linarith)
  have hvu_lt : ‖v - u‖ < ε / K := hv.trans_le (min_le_right _ _)
  calc ‖zeroEqRhs c v - zeroEqRhs c u‖ ≤ |c| * L * ‖v - u‖ := hbd
    _ ≤ K * ‖v - u‖ := mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) (norm_nonneg _)
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hvu_lt hK
    _ = ε := mul_div_cancel₀ _ hK.ne'

private lemma toLower_one_three_projModeUp (N : ℕ) (w : PeriodicSobolev 1 1 2) :
    PeriodicSobolev.toLower (by omega : 1 ≤ 3) (projModeUp N 2 3 w) =
      projMode N 1 (PeriodicSobolev.toLower (by omega : 1 ≤ 2) w) := by
  rw [← PeriodicSobolev.toLower_toLower (by omega : 1 ≤ 2) (by omega : 2 ≤ 3)
      (projModeUp N 2 3 w),
    toLower_projModeUp (by omega : 2 ≤ 3) N w, toLower_projMode (by omega : 1 ≤ 2) N w]

private lemma realFrac_toLower_one_cast_eq_inner (a b : RealFracSobolev (Fin 1) (1 : ℕ)) :
    ⟪RealFracSobolev.toLower (by norm_num : ((2 : ℕ) : ℝ) - 1 ≤ (1 : ℕ)) a,
        RealFracSobolev.toLower (by norm_num : ((2 : ℕ) : ℝ) - 1 ≤ (1 : ℕ)) b⟫_ℝ =
      ⟪a, b⟫_ℝ :=
  (RealFracSobolev.hasSum_inner _ _).unique
    ((RealFracSobolev.hasSum_inner a b).congr_fun fun k ↦ by
      rw [RealFracSobolev.val_toLower, RealFracSobolev.val_toLower,
        show ((2 : ℕ) : ℝ) - 1 = ((1 : ℕ) : ℝ) by norm_num])

private lemma realFrac_toLower_one_cast_norm_sq (a : RealFracSobolev (Fin 1) (1 : ℕ)) :
    ‖RealFracSobolev.toLower (by norm_num : ((2 : ℕ) : ℝ) - 1 ≤ (1 : ℕ)) a‖ ^ 2 = ‖a‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, realFrac_toLower_one_cast_eq_inner,
    real_inner_self_eq_norm_sq]

private lemma realFrac_toLower_two_three_eq (u : PeriodicSobolev 1 1 3) :
    RealFracSobolev.toLower (by norm_num : ((2 : ℕ) : ℝ) - 1 ≤ (2 : ℕ))
        (PeriodicSobolev.toLower (by omega : 2 ≤ 3) u).toRealFracSobolev =
      RealFracSobolev.toLower (by norm_num : ((2 : ℕ) : ℝ) - 1 ≤ (1 : ℕ))
        (PeriodicSobolev.toLower (by omega : 1 ≤ 3) u).toRealFracSobolev := by
  apply RealFracSobolev.ext
  simp only [RealFracSobolev.val_toLower, PeriodicSobolev.val_toRealFracSobolev,
    PeriodicSobolev.val_toLower]

private lemma norm_toLower_projMode_diff_le {N M : ℕ} (hNM : N ≤ M)
    (u : PeriodicSobolev 1 1 3) :
    ‖PeriodicSobolev.toLower (by omega : 1 ≤ 3) (projMode N 3 u - projMode M 3 u)‖ ≤
      (1 + (2 * Real.pi * ((N : ℝ) + 1)) ^ 2)⁻¹ * ‖u‖ := by
  let w := PeriodicSobolev.toLower (by omega : 1 ≤ 3) u
  have heq : PeriodicSobolev.toLower (by omega : 1 ≤ 3) (projMode N 3 u - projMode M 3 u) =
      -(projMode M 1 (w - projMode N 1 w)) := by
    rw [map_sub, toLower_projMode, toLower_projMode, map_sub, neg_sub, projMode_mono hNM 1 w]
  rw [heq, norm_neg]
  exact (norm_projMode_le M 1 _).trans (norm_sub_projMode_one_three_le N u)

private lemma exists_galerkin_h1_cauchy_sq (c : ℝ) (u₀ : PeriodicSobolev 1 1 3) :
    ∃ C₁ ≥ 0, ∀ {N M : ℕ}, N ≤ M → ∀ t ∈ Icc 0 (galerkinTime c u₀),
      ‖(PeriodicSobolev.toLower (by omega : 1 ≤ 3)
          (galerkinSol c u₀ N t - galerkinSol c u₀ M t)).toRealFracSobolev‖ ^ 2 ≤
        C₁ * (1 + (2 * Real.pi * ((N : ℝ) + 1)) ^ 2)⁻¹ := by
  let T : ℝ := galerkinTime c u₀
  let R : ℝ := 2 * (‖u₀‖ + 1)
  have hT : 0 < T := galerkinTime_pos c u₀
  have hR : 0 ≤ R := by positivity
  obtain ⟨K₀, hK₀, hdiff⟩ := exists_const_nonlocal_diff_inner_le 0 c 1
    (by norm_num : (3 / 2 : ℝ) < (2 : ℕ)) R hR
  obtain ⟨C₀, hC₀, hnorm_rhs⟩ := exists_const_norm_zeroEqRhs_le
  let C_err : ℝ := 4 * R * (|c| * C₀ * R ^ 2)
  let C₁ : ℝ := (‖u₀‖ ^ 2 + C_err * T) * Real.exp (K₀ * T)
  have hC_err : 0 ≤ C_err := by positivity
  refine ⟨C₁, by positivity, fun {N M} hNM t ht ↦ ?_⟩
  let uN := galerkinSol c u₀ N
  let uM := galerkinSol c u₀ M
  let L : PeriodicSobolev 1 1 3 →L[ℝ] RealFracSobolev (Fin 1) (1 : ℕ) :=
    PeriodicSobolev.toRealFracSobolev.comp (PeriodicSobolev.toLower (by omega : 1 ≤ 3))
  let w₁ : ℝ → PeriodicSobolev 1 1 1 := fun τ ↦
    PeriodicSobolev.toLower (by omega : 1 ≤ 3) (uN τ - uM τ)
  let φ : ℝ → ℝ := fun τ ↦ ‖(w₁ τ).toRealFracSobolev‖ ^ 2
  let rhs₁ : ℝ → PeriodicSobolev 1 1 1 := fun τ ↦
    projMode N 1 (PeriodicSobolev.toLower (by omega : 1 ≤ 2) (zeroEqRhs c (uN τ))) -
      projMode M 1 (PeriodicSobolev.toLower (by omega : 1 ≤ 2) (zeroEqRhs c (uM τ)))
  let φ' : ℝ → ℝ := fun τ ↦ 2 * ⟪(w₁ τ).toRealFracSobolev, (rhs₁ τ).toRealFracSobolev⟫_ℝ
  have hw₁_cont : ContinuousOn (fun τ ↦ (w₁ τ).toRealFracSobolev) (Icc 0 T) :=
    L.continuous.comp_continuousOn
      ((continuousOn_galerkinSol c u₀ N).sub (continuousOn_galerkinSol c u₀ M))
  have hφ_cont : ContinuousOn φ (Icc 0 T) := hw₁_cont.norm.pow 2
  have hrhs_cont : ContinuousOn (fun τ ↦ (rhs₁ τ).toRealFracSobolev) (Icc 0 T) := by
    have hp : ∀ K, ContinuousOn (fun τ ↦ projMode K 1
        (PeriodicSobolev.toLower (by omega : 1 ≤ 2) (zeroEqRhs c (galerkinSol c u₀ K τ))))
        (Icc 0 T) := fun K ↦
      ((projMode K 1).continuous.comp
        ((PeriodicSobolev.toLower (by omega : 1 ≤ 2)).continuous.comp
          (continuous_zeroEqRhs c))).comp_continuousOn (continuousOn_galerkinSol c u₀ K)
    exact PeriodicSobolev.toRealFracSobolev.continuous.comp_continuousOn ((hp N).sub (hp M))
  have hφ'_cont : ContinuousOn φ' (Icc 0 T) :=
    continuousOn_const.mul (hw₁_cont.inner hrhs_cont)
  have hφ_deriv : ∀ τ ∈ Icc 0 T, HasDerivWithinAt φ (φ' τ) (Icc 0 T) τ := fun τ hτ ↦ by
    have hL_deriv : HasDerivWithinAt (fun r ↦ (w₁ r).toRealFracSobolev)
        (rhs₁ τ).toRealFracSobolev (Icc 0 T) τ := by
      have hc := L.hasFDerivAt.comp_hasDerivWithinAt τ
        ((hasDerivWithinAt_galerkinSol c u₀ N hτ).sub (hasDerivWithinAt_galerkinSol c u₀ M hτ))
      have hder : L (projModeUp N 2 3 (zeroEqRhs c (uN τ)) -
          projModeUp M 2 3 (zeroEqRhs c (uM τ))) = (rhs₁ τ).toRealFracSobolev := by
        dsimp only [L, rhs₁]
        rw [ContinuousLinearMap.comp_apply, map_sub, map_sub, toLower_one_three_projModeUp,
          toLower_one_three_projModeUp, map_sub]
      rwa [hder] at hc
    exact (hL_deriv.norm_sq).congr_deriv (by change 2 * _ = 2 * _; rw [real_inner_comm])
  let δN : ℝ := (1 + (2 * Real.pi * ((N : ℝ) + 1)) ^ 2)⁻¹
  have hδN_pos : 0 < δN := by positivity
  have hδN_le : δN ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [sq_nonneg (2 * Real.pi * ((N : ℝ) + 1))])
  have hφ'_le : ∀ τ ∈ Icc 0 T, φ' τ ≤ K₀ * φ τ + C_err * δN := fun τ hτ ↦ by
    let zN := PeriodicSobolev.toLower (by omega : 1 ≤ 2) (zeroEqRhs c (uN τ))
    let zM := PeriodicSobolev.toLower (by omega : 1 ≤ 2) (zeroEqRhs c (uM τ))
    have hsplit : rhs₁ τ = (zN - zM) + (projMode N 1 zN - zN) - (projMode M 1 zM - zM) := by
      dsimp only [rhs₁, zN, zM]; abel
    have hw₁_proj : projMode M 1 (w₁ τ) = w₁ τ := by
      have hsub : ∀ {K} (hK : K ≤ M), projMode M 1
          (PeriodicSobolev.toLower (by omega : 1 ≤ 3) (galerkinSol c u₀ K τ)) =
          PeriodicSobolev.toLower (by omega : 1 ≤ 3) (galerkinSol c u₀ K τ) := fun {K} hK ↦ by
        have hK1 : projMode K 1
            (PeriodicSobolev.toLower (by omega : 1 ≤ 3) (galerkinSol c u₀ K τ)) =
            PeriodicSobolev.toLower (by omega : 1 ≤ 3) (galerkinSol c u₀ K τ) := by
          rw [← toLower_projMode, projMode_galerkinSol c u₀ K hτ]
        calc projMode M 1 _ = projMode M 1 (projMode K 1 _) := by rw [hK1]
          _ = _ := by rw [projMode_mono hK 1 _, hK1]
      dsimp only [w₁, uN, uM]; rw [map_sub, map_sub, hsub hNM, hsub le_rfl]
    have hterm3 : ⟪(w₁ τ).toRealFracSobolev, (projMode M 1 zM - zM).toRealFracSobolev⟫_ℝ = 0 :=
      inner_toRealFracSobolev_projMode_sub_eq_zero le_rfl hw₁_proj zM
    have hterm1 : 2 * ⟪(w₁ τ).toRealFracSobolev, (zN - zM).toRealFracSobolev⟫_ℝ ≤ K₀ * φ τ := by
      let u2N := (PeriodicSobolev.toLower (by omega : 2 ≤ 3) (uN τ)).toRealFracSobolev
      let u2M := (PeriodicSobolev.toLower (by omega : 2 ≤ 3) (uM τ)).toRealFracSobolev
      let utN := RealFracSobolev.toLower (by norm_num : ((2 : ℕ) : ℝ) - 1 ≤ (1 : ℕ))
        zN.toRealFracSobolev
      let utM := RealFracSobolev.toLower (by norm_num : ((2 : ℕ) : ℝ) - 1 ≤ (1 : ℕ))
        zM.toRealFracSobolev
      have hu2 : ∀ {K}, ‖(PeriodicSobolev.toLower (by omega : 2 ≤ 3)
          (galerkinSol c u₀ K τ)).toRealFracSobolev‖ ≤ R := fun {K} ↦
        (PeriodicSobolev.norm_toRealFracSobolev_le _).trans
          ((PeriodicSobolev.norm_toLower_le (by omega : 2 ≤ 3) _).trans
            (norm_galerkinSol_le c u₀ K hτ))
      have hkd :=
        hdiff u2N u2M utN utM hu2 hu2 (hpde_zeroEqRhs c (uN τ)) (hpde_zeroEqRhs c (uM τ))
      have hsub_u : RealFracSobolev.toLower (by linarith : ((2 : ℕ) : ℝ) - 1 ≤ (2 : ℕ))
          (u2N - u2M) =
          RealFracSobolev.toLower (by norm_num : ((2 : ℕ) : ℝ) - 1 ≤ (1 : ℕ))
            (w₁ τ).toRealFracSobolev := by
        rw [map_sub, realFrac_toLower_two_three_eq, realFrac_toLower_two_three_eq, ← map_sub]
        dsimp only [w₁]
        rw [map_sub (PeriodicSobolev.toLower _), map_sub (PeriodicSobolev.toRealFracSobolev)]
      have hsub_ut : utN - utM =
          RealFracSobolev.toLower (by norm_num : ((2 : ℕ) : ℝ) - 1 ≤ (1 : ℕ))
            (zN - zM).toRealFracSobolev := by dsimp only [utN, utM]; rw [map_sub, map_sub]
      rwa [hsub_u, hsub_ut, realFrac_toLower_one_cast_eq_inner,
        realFrac_toLower_one_cast_norm_sq] at hkd
    have hterm2 : 2 * ⟪(w₁ τ).toRealFracSobolev, (projMode N 1 zN - zN).toRealFracSobolev⟫_ℝ ≤
        C_err * δN := by
      rw [inner_toRealFracSobolev_sub_projMode_right]
      have hcs := abs_real_inner_le_norm (projMode N 1 (w₁ τ) - w₁ τ).toRealFracSobolev
        zN.toRealFracSobolev
      have hdiff_w : ‖(projMode N 1 (w₁ τ) - w₁ τ).toRealFracSobolev‖ ≤ δN * (2 * R) := by
        refine (PeriodicSobolev.norm_toRealFracSobolev_le _).trans ?_
        rw [norm_sub_rev, show w₁ τ = PeriodicSobolev.toLower (by omega : 1 ≤ 3) (uN τ - uM τ)
          from rfl]
        refine (norm_sub_projMode_one_three_le N (uN τ - uM τ)).trans
          (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by
            linarith [norm_galerkinSol_le c u₀ N hτ, norm_galerkinSol_le c u₀ M hτ])) hδN_pos.le)
      have hzN_le : ‖zN.toRealFracSobolev‖ ≤ |c| * C₀ * R ^ 2 :=
        (PeriodicSobolev.norm_toRealFracSobolev_le _).trans
          ((PeriodicSobolev.norm_toLower_le (by omega : 1 ≤ 2) _).trans
            ((hnorm_rhs c (uN τ)).trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (norm_galerkinSol_le c u₀ N hτ) 2)
              (by positivity))))
      have hprod := mul_le_mul hdiff_w hzN_le (norm_nonneg _) (by positivity)
      linarith [le_abs_self
        ⟪(projMode N 1 (w₁ τ) - w₁ τ).toRealFracSobolev, zN.toRealFracSobolev⟫_ℝ,
        show 2 * ((δN * (2 * R)) * (|c| * C₀ * R ^ 2)) = C_err * δN by dsimp only [C_err]; ring]
    dsimp only [φ']
    rw [hsplit, map_sub, map_add, inner_sub_right, inner_add_right, hterm3, sub_zero, mul_add]
    linarith
  have hgr_hyp : ∀ s ∈ Icc 0 T,
      φ s ≤ (‖u₀‖ ^ 2 + C_err * T) * δN + K₀ * ∫ τ in (0 : ℝ)..s, φ τ := fun s hs ↦ by
    have hsub_s : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc_right hs.2
    have hftc : ∫ τ in (0 : ℝ)..s, φ' τ = φ s - φ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs.1 (hφ_cont.mono hsub_s)
        (fun x hx ↦ (((hφ_deriv x (hsub_s (Ioo_subset_Icc_self hx))).mono hsub_s).hasDerivAt
          (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt)
        ((hφ'_cont.mono hsub_s).intervalIntegrable_of_Icc hs.1)
    have hrhs_c : ContinuousOn (fun τ ↦ K₀ * φ τ + C_err * δN) (Icc 0 s) :=
      (continuousOn_const.mul (hφ_cont.mono hsub_s)).add continuousOn_const
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hs.1
      ((hφ'_cont.mono hsub_s).intervalIntegrable_of_Icc hs.1)
      (hrhs_c.intervalIntegrable_of_Icc hs.1) fun τ hτ ↦ hφ'_le τ (hsub_s hτ)
    have hk_ii : IntervalIntegrable (fun τ ↦ K₀ * φ τ) volume 0 s :=
      (continuousOn_const.mul (hφ_cont.mono hsub_s)).intervalIntegrable_of_Icc hs.1
    rw [hftc, intervalIntegral.integral_add hk_ii
        (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ C_err * δN) volume 0 s),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hφ0 : φ 0 ≤ ‖u₀‖ ^ 2 * δN := by
      have h1 : ‖(w₁ 0).toRealFracSobolev‖ ≤ δN * ‖u₀‖ := by
        refine (PeriodicSobolev.norm_toRealFracSobolev_le _).trans ?_
        dsimp only [w₁, uN, uM]; rw [galerkinSol_zero, galerkinSol_zero]
        exact norm_toLower_projMode_diff_le hNM u₀
      have h2 : φ 0 ≤ δN * (δN * ‖u₀‖ ^ 2) :=
        (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by ring)
      exact h2.trans ((mul_le_mul_of_nonneg_right hδN_le (by positivity)).trans_eq (by ring))
    have hrem : (s - 0) * (C_err * δN) ≤ C_err * T * δN :=
      (mul_le_mul_of_nonneg_right (sub_le_sub_right hs.2 0) (by positivity)).trans_eq (by ring)
    linarith
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont hK₀ hgr_hyp t ht
  rw [sub_zero] at hgron
  exact hgron.trans ((mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hK₀)) (by positivity)).trans_eq
    (by dsimp only [C₁, δN]; ring))

private lemma exists_galerkin_h2_cauchy (c : ℝ) (u₀ : PeriodicSobolev 1 1 3) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ M ≥ N₀, ∀ t ∈ Icc 0 (galerkinTime c u₀),
      ‖PeriodicSobolev.toLower (by omega : 2 ≤ 3)
          (galerkinSol c u₀ N t - galerkinSol c u₀ M t)‖ < ε := by
  obtain ⟨C₁, hC₁, hsq⟩ := exists_galerkin_h1_cauchy_sq c u₀
  let R : ℝ := 2 * (‖u₀‖ + 1)
  let K : ℝ := 4 * Real.pi * R * Real.sqrt C₁
  have hR : 0 ≤ R := by positivity
  have hK : 0 ≤ K := by positivity
  have htail_lim : Tendsto (fun N : ℕ ↦ K ^ 2 * (1 + (2 * Real.pi * ((N : ℝ) + 1)) ^ 2)⁻¹)
      atTop (𝓝 0) := by
    have hmul : Tendsto (fun N : ℕ ↦ 2 * Real.pi * ((N : ℝ) + 1)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hinv := tendsto_inv_atTop_zero.comp
      ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hmul))
    simpa only [mul_zero, Function.comp_apply] using hinv.const_mul (K ^ 2)
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.1 htail_lim) (ε ^ 4) (by positivity)
  refine ⟨N₀, fun N hN M hM t ht ↦ ?_⟩
  have hle_case : ∀ {A B : ℕ}, N₀ ≤ A → A ≤ B →
      ‖PeriodicSobolev.toLower (by omega : 2 ≤ 3)
          (galerkinSol c u₀ A t - galerkinSol c u₀ B t)‖ < ε := fun {A B} hA hAB ↦ by
    let w := galerkinSol c u₀ A t - galerkinSol c u₀ B t
    have hw_norm : ‖w‖ ≤ 2 * R := (norm_sub_le _ _).trans
      (by linarith [norm_galerkinSol_le c u₀ A ht, norm_galerkinSol_le c u₀ B ht])
    have hh1 : ‖(PeriodicSobolev.toLower (by omega : 1 ≤ 3) w).toRealFracSobolev‖ ≤
        Real.sqrt C₁ * Real.sqrt ((1 + (2 * Real.pi * ((A : ℝ) + 1)) ^ 2)⁻¹) := by
      rw [← Real.sqrt_mul hC₁, ← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt (hsq hAB t ht)
    have hh1_p : ‖PeriodicSobolev.toLower (by omega : 1 ≤ 3) w‖ ≤
        2 * Real.pi * (Real.sqrt C₁ * Real.sqrt ((1 + (2 * Real.pi * ((A : ℝ) + 1)) ^ 2)⁻¹)) :=
      (PeriodicSobolev.norm_le_two_pi_pow_mul_toRealFracSobolev _).trans
        (by rw [pow_one]; exact mul_le_mul_of_nonneg_left hh1 (by positivity))
    have hh2_sq : ‖PeriodicSobolev.toLower (by omega : 2 ≤ 3) w‖ ^ 2 ≤
        K * Real.sqrt ((1 + (2 * Real.pi * ((A : ℝ) + 1)) ^ 2)⁻¹) :=
      ((PeriodicSobolev.norm_sq_toLower_two_le_one_mul_three w).trans
        (mul_le_mul hh1_p hw_norm (norm_nonneg _) (by positivity))).trans_eq
        (by dsimp only [K]; ring)
    have hh2_p4 : ‖PeriodicSobolev.toLower (by omega : 2 ≤ 3) w‖ ^ 4 ≤
        K ^ 2 * (1 + (2 * Real.pi * ((A : ℝ) + 1)) ^ 2)⁻¹ := by
      have hsq2 := pow_le_pow_left₀ (sq_nonneg _) hh2_sq 2
      rwa [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul] at hsq2
    have hlt4 := hN₀ A hA
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt4
    by_contra hge; push Not at hge
    exact absurd (pow_le_pow_left₀ hε.le hge 4) (not_le.2 (hh2_p4.trans_lt hlt4))
  rcases le_total N M with hNM | hMN
  · exact hle_case hN hNM
  · rw [← neg_sub (galerkinSol c u₀ M t) (galerkinSol c u₀ N t), map_neg, norm_neg]
    exact hle_case hM hMN

private lemma exists_galerkin_h2_limit (c : ℝ) (u₀ : PeriodicSobolev 1 1 3) :
    ∃ v : ℝ → PeriodicSobolev 1 1 2,
      ContinuousOn v (Icc 0 (galerkinTime c u₀)) ∧
      v 0 = PeriodicSobolev.toLower (by omega : 2 ≤ 3) u₀ ∧
      TendstoUniformlyOn
        (fun N t ↦ PeriodicSobolev.toLower (by omega : 2 ≤ 3) (galerkinSol c u₀ N t))
        v atTop (Icc 0 (galerkinTime c u₀)) := by
  let T := galerkinTime c u₀
  have hT : 0 < T := galerkinTime_pos c u₀
  have hcauchy := exists_galerkin_h2_cauchy c u₀
  have hpt : ∀ t ∈ Icc 0 T, ∃ l : PeriodicSobolev 1 1 2,
      Tendsto (fun N ↦ PeriodicSobolev.toLower (by omega : 2 ≤ 3) (galerkinSol c u₀ N t))
        atTop (𝓝 l) := fun t ht ↦ cauchySeq_tendsto_of_complete
    (Metric.cauchySeq_iff.2 fun ε hε ↦ by
      obtain ⟨N₀, hN₀⟩ := hcauchy ε hε
      exact ⟨N₀, fun N hN M hM ↦ by rw [dist_eq_norm, ← map_sub]; exact hN₀ N hN M hM t ht⟩)
  let v : ℝ → PeriodicSobolev 1 1 2 := fun t ↦
    if ht : t ∈ Icc 0 T then Classical.choose (hpt t ht) else 0
  have hv_lim : ∀ t ∈ Icc 0 T,
      Tendsto (fun N ↦ PeriodicSobolev.toLower (by omega : 2 ≤ 3) (galerkinSol c u₀ N t))
        atTop (𝓝 (v t)) := fun t ht ↦ by
    simp only [v, ht, ↓reduceDIte]; exact Classical.choose_spec (hpt t ht)
  have hunif : TendstoUniformlyOn
      (fun N t ↦ PeriodicSobolev.toLower (by omega : 2 ≤ 3) (galerkinSol c u₀ N t))
      v atTop (Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hcauchy (ε / 2) (by positivity)
    refine eventually_atTop.2 ⟨N₀, fun N hN t ht ↦ ?_⟩
    have hdist_le : dist (v t)
        (PeriodicSobolev.toLower (by omega : 2 ≤ 3) (galerkinSol c u₀ N t)) ≤ ε / 2 :=
      le_of_tendsto ((hv_lim t ht).dist tendsto_const_nhds) (eventually_atTop.2 ⟨N₀, fun M hM ↦ by
        rw [dist_eq_norm, ← map_sub]; exact (hN₀ M hM N hN t ht).le⟩)
    exact hdist_le.trans_lt (half_lt_self hε)
  have hv_cont : ContinuousOn v (Icc 0 T) := hunif.continuousOn (Frequently.of_forall fun N ↦
    (PeriodicSobolev.toLower (by omega : 2 ≤ 3)).continuous.comp_continuousOn
      (continuousOn_galerkinSol c u₀ N))
  have hv0 : v 0 = PeriodicSobolev.toLower (by omega : 2 ≤ 3) u₀ := by
    have hlim0 : Tendsto
        (fun N ↦ PeriodicSobolev.toLower (by omega : 2 ≤ 3) (galerkinSol c u₀ N 0))
        atTop (𝓝 (PeriodicSobolev.toLower (by omega : 2 ≤ 3) u₀)) := by
      have heq : (fun N ↦ PeriodicSobolev.toLower (by omega : 2 ≤ 3) (galerkinSol c u₀ N 0)) =
          fun N ↦ projMode N 2 (PeriodicSobolev.toLower (by omega : 2 ≤ 3) u₀) :=
        funext fun N ↦ by rw [galerkinSol_zero, toLower_projMode]
      rw [heq]; exact tendsto_projMode 2 _
    exact tendsto_nhds_unique (hv_lim 0 ⟨le_rfl, hT.le⟩) hlim0
  exact ⟨v, hv_cont, hv0, hunif⟩

end UniformH2Convergence

/-! ### 3. $H^3$ Lift and Weak $H^1$ ODE -/

section H3LiftAndWeakODE

private lemma continuous_sobolevMul {m : ℕ} (hm : 1 ≤ m) :
    Continuous (fun p : PeriodicSobolev 1 1 m × PeriodicSobolev 1 1 m ↦
      PeriodicSobolev.mul hm p.1 p.2) := by
  obtain ⟨C, hC, hmul⟩ := PeriodicSobolev.norm_mul_le hm
  rw [Metric.continuous_iff]
  rintro ⟨u₀, v₀⟩ ε hε
  let K : ℝ := C * (‖u₀‖ + ‖v₀‖ + 1) + 1
  have hK : 0 < K := by positivity
  refine ⟨min 1 (ε / K), lt_min zero_lt_one (div_pos hε hK), fun ⟨u, v⟩ hdist ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hdist
  have hv_le : ‖v‖ ≤ ‖v₀‖ + 1 := by
    have := norm_add_le v₀ (v - v₀)
    rw [add_sub_cancel] at this; linarith [hdist.2.trans_le (min_le_left _ _)]
  have hdiff : PeriodicSobolev.mul hm u v - PeriodicSobolev.mul hm u₀ v₀ =
      PeriodicSobolev.mul hm (u - u₀) v + PeriodicSobolev.mul hm u₀ (v - v₀) := by
    rw [PeriodicSobolev.sub_mul, PeriodicSobolev.mul_sub]; abel
  rw [dist_eq_norm, hdiff]
  let d := max ‖u - u₀‖ ‖v - v₀‖
  have hd_nn : 0 ≤ d := le_max_iff.2 (Or.inl (norm_nonneg _))
  have hd_lt : d < ε / K := max_lt_iff.2
    ⟨hdist.1.trans_le (min_le_right _ _), hdist.2.trans_le (min_le_right _ _)⟩
  have h1 : ‖PeriodicSobolev.mul hm (u - u₀) v‖ ≤ C * d * (‖v₀‖ + 1) :=
    (hmul _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (le_max_left _ _) hC.le)
      hv_le (norm_nonneg _) (by positivity))
  have h2 : ‖PeriodicSobolev.mul hm u₀ (v - v₀)‖ ≤ C * ‖u₀‖ * d :=
    (hmul _ _).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
  have hle : ‖PeriodicSobolev.mul hm (u - u₀) v + PeriodicSobolev.mul hm u₀ (v - v₀)‖ ≤
      K * d := calc
    _ ≤ C * d * (‖v₀‖ + 1) + C * ‖u₀‖ * d := (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = C * (‖u₀‖ + ‖v₀‖ + 1) * d := by ring
    _ ≤ K * d := mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) hd_nn
  exact hle.trans_lt ((mul_lt_mul_of_pos_left hd_lt hK).trans_eq (mul_div_cancel₀ _ hK.ne'))

private def zeroEqRhsH2 (c : ℝ) (v : PeriodicSobolev 1 1 2) : PeriodicSobolev 1 1 1 :=
  -(c • PeriodicSobolev.mul (by omega : 1 ≤ 1)
      (PeriodicSobolev.toLower (by omega : 1 ≤ 2) v) (PeriodicSobolev.derivL 1 v)) -
    PeriodicSobolev.derivL 1
      (PeriodicSobolev.helmholtzInvL 0
        (PeriodicSobolev.toLower (by omega : 0 ≤ 1)
          (((3 * c) / 2) • PeriodicSobolev.mul (by omega : 1 ≤ 1)
            (PeriodicSobolev.derivL 1 v) (PeriodicSobolev.derivL 1 v))))

private lemma zeroEqRhsH2_toLower (c : ℝ) (w : PeriodicSobolev 1 1 3) :
    zeroEqRhsH2 c (PeriodicSobolev.toLower (by omega : 2 ≤ 3) w) =
      PeriodicSobolev.toLower (by omega : 1 ≤ 2) (zeroEqRhs c w) := by
  have hconv : PeriodicSobolev.mul (by omega : 1 ≤ 1)
      (PeriodicSobolev.toLower (by omega : 1 ≤ 2) (PeriodicSobolev.toLower (by omega : 2 ≤ 3) w))
      (PeriodicSobolev.derivL 1 (PeriodicSobolev.toLower (by omega : 2 ≤ 3) w)) =
      PeriodicSobolev.toLower (by omega : 1 ≤ 2) (convTerm 1 w) := by
    rw [PeriodicSobolev.toLower_toLower,
      ← PeriodicSobolev.toLower_derivL (by omega : 1 ≤ 2) w, convTerm_def]
    have hmul1 : PeriodicSobolev.mulPow (by omega : 1 ≤ 2)
        (PeriodicSobolev.toLower (by omega : 2 ≤ 3) w) 1 =
        PeriodicSobolev.toLower (by omega : 2 ≤ 3) w := by
      apply PeriodicSobolev.evalLift_injective (by omega : 1 ≤ 2); ext x; simp
    rw [hmul1, ← PeriodicSobolev.mul_toLower (by omega : 1 ≤ 1) (by omega : 1 ≤ 2),
      PeriodicSobolev.toLower_toLower]
  have hden : ((3 * c) / 2) • PeriodicSobolev.mul (by omega : 1 ≤ 1)
      (PeriodicSobolev.derivL 1 (PeriodicSobolev.toLower (by omega : 2 ≤ 3) w))
      (PeriodicSobolev.derivL 1 (PeriodicSobolev.toLower (by omega : 2 ≤ 3) w)) =
      zeroEqDensity c w := by
    rw [← PeriodicSobolev.toLower_derivL (by omega : 1 ≤ 2) w, zeroEqDensity_def]
  rw [zeroEqRhsH2, hconv, hden, ← toLower_helmholtzInvL (by omega : 0 ≤ 1) (zeroEqDensity c w),
    ← PeriodicSobolev.toLower_derivL (by omega : 1 ≤ 2), zeroEqRhs_def, map_sub, map_neg,
    map_smul]

private lemma continuous_zeroEqRhsH2 (c : ℝ) : Continuous (zeroEqRhsH2 c) := by
  have h1 : Continuous fun v : PeriodicSobolev 1 1 2 ↦
      -(c • PeriodicSobolev.mul (by omega : 1 ≤ 1)
        (PeriodicSobolev.toLower (by omega : 1 ≤ 2) v) (PeriodicSobolev.derivL 1 v)) :=
    ((continuous_sobolevMul (by omega : 1 ≤ 1)).comp
      ((PeriodicSobolev.toLower (by omega : 1 ≤ 2)).continuous.prodMk
        (PeriodicSobolev.derivL 1).continuous)).const_smul c |>.neg
  have h2 : Continuous fun v : PeriodicSobolev 1 1 2 ↦
      PeriodicSobolev.derivL 1 (PeriodicSobolev.helmholtzInvL 0
        (PeriodicSobolev.toLower (by omega : 0 ≤ 1)
          (((3 * c) / 2) • PeriodicSobolev.mul (by omega : 1 ≤ 1)
            (PeriodicSobolev.derivL 1 v) (PeriodicSobolev.derivL 1 v)))) :=
    (PeriodicSobolev.derivL 1).continuous.comp ((PeriodicSobolev.helmholtzInvL 0).continuous.comp
      ((PeriodicSobolev.toLower (by omega : 0 ≤ 1)).continuous.comp
        (((continuous_sobolevMul (by omega : 1 ≤ 1)).comp
          ((PeriodicSobolev.derivL 1).continuous.prodMk
            (PeriodicSobolev.derivL 1).continuous)).const_smul ((3 * c) / 2))))
  exact h1.sub h2

private lemma hasDerivWithinAt_of_eq_integral_continuousOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T : ℝ} (hT : 0 ≤ T) {F f : ℝ → E}
    (hf_cont : ContinuousOn f (Icc 0 T))
    (hint : ∀ t ∈ Icc 0 T, F t - F 0 = ∫ τ in (0 : ℝ)..t, f τ) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt F (f t) (Icc 0 T) t := fun t ht ↦ by
  let clamp : ℝ → ℝ := fun τ ↦ max 0 (min T τ)
  have hclamp_mem : ∀ τ : ℝ, clamp τ ∈ Icc 0 T := fun τ ↦
    ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  have hclamp_eq : ∀ {τ : ℝ}, τ ∈ Icc 0 T → clamp τ = τ := fun {τ} hτ ↦ by
    dsimp only [clamp]; rw [min_eq_right hτ.2, max_eq_right hτ.1]
  let g : ℝ → E := fun τ ↦ f (clamp τ)
  have hg_cont : Continuous g :=
    hf_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hclamp_mem
  have hg_deriv : HasDerivAt (fun x ↦ F 0 + ∫ τ in (0 : ℝ)..x, g τ) (g t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_cont.continuousAt).const_add (F 0)
  rw [show g t = f t from congrArg f (hclamp_eq ht)] at hg_deriv
  have hcongr : ∀ {x : ℝ}, x ∈ Icc 0 T → ∫ τ in (0 : ℝ)..x, g τ = ∫ τ in (0 : ℝ)..x, f τ :=
    fun {x} hx ↦ intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [Set.uIcc_of_le hx.1] at hτ; exact congrArg f (hclamp_eq ⟨hτ.1, hτ.2.trans hx.2⟩)
  refine hg_deriv.hasDerivWithinAt.congr (fun x hx ↦ ?_) ?_
  · rw [hcongr hx, ← hint x hx]; abel
  · rw [hcongr ht, ← hint t ht]; abel

private lemma exists_galerkin_h3_limit (c : ℝ) (u₀ : PeriodicSobolev 1 1 3) :
    ∃ u : ℝ → PeriodicSobolev 1 1 3,
      u 0 = u₀ ∧
      (∀ t ∈ Icc 0 (galerkinTime c u₀), ‖u t‖ ≤ 2 * (‖u₀‖ + 1)) ∧
      ContinuousOn (fun t ↦ PeriodicSobolev.toLower (by omega : 2 ≤ 3) (u t))
        (Icc 0 (galerkinTime c u₀)) ∧
      (∀ s ∈ Icc 0 (galerkinTime c u₀), ∀ t ∈ Icc 0 (galerkinTime c u₀), s ≤ t →
        PeriodicSobolev.toLower (by omega : 1 ≤ 3) (u t) -
            PeriodicSobolev.toLower (by omega : 1 ≤ 3) (u s) =
          ∫ τ in s..t, PeriodicSobolev.toLower (by omega : 1 ≤ 2) (zeroEqRhs c (u τ))) ∧
      (∀ t ∈ Icc 0 (galerkinTime c u₀),
        HasDerivWithinAt (fun τ ↦ PeriodicSobolev.toLower (by omega : 1 ≤ 3) (u τ))
          (PeriodicSobolev.toLower (by omega : 1 ≤ 2) (zeroEqRhs c (u t)))
          (Icc 0 (galerkinTime c u₀)) t) := by
  let T : ℝ := galerkinTime c u₀
  let R : ℝ := 2 * (‖u₀‖ + 1)
  have hT : 0 < T := galerkinTime_pos c u₀
  have hR : 0 ≤ R := by positivity
  obtain ⟨v, hv_cont, hv0, hv_unif⟩ := exists_galerkin_h2_limit c u₀
  have hv_lim : ∀ t ∈ Icc 0 T, Tendsto
      (fun N ↦ PeriodicSobolev.toLower (by omega : 2 ≤ 3) (galerkinSol c u₀ N t))
      atTop (𝓝 (v t)) := fun t ht ↦ hv_unif.tendsto_at ht
  have hsum_bd : ∀ t ∈ Icc 0 T, ∀ S : Finset (Fin 1 → ℤ),
      ∑ k ∈ S, (1 + periodicFreqSq 1 k) ^ 3 *
        (PeriodicSobolev.cosCoeffCLM k (v t) ^ 2 +
          PeriodicSobolev.sinCoeffCLM k (v t) ^ 2) ≤ R ^ 2 := fun t ht S ↦ by
    have hlim_term : ∀ k : Fin 1 → ℤ, Tendsto (fun N ↦ (1 + periodicFreqSq 1 k) ^ 3 *
        (torusCosCoeff (galerkinSol c u₀ N t).val k ^ 2 +
          torusSinCoeff (galerkinSol c u₀ N t).val k ^ 2)) atTop
        (𝓝 ((1 + periodicFreqSq 1 k) ^ 3 *
          (PeriodicSobolev.cosCoeffCLM k (v t) ^ 2 +
            PeriodicSobolev.sinCoeffCLM k (v t) ^ 2))) := fun k ↦ by
      have hc : Tendsto (fun N ↦ torusCosCoeff (galerkinSol c u₀ N t).val k) atTop
          (𝓝 (PeriodicSobolev.cosCoeffCLM k (v t))) :=
        (((PeriodicSobolev.cosCoeffCLM (d := 1) (L := 1) (m := 2) k).continuous.tendsto
          (v t)).comp (hv_lim t ht)).congr fun N ↦ by
          simp only [Function.comp_apply, PeriodicSobolev.cosCoeffCLM_apply,
            PeriodicSobolev.val_toLower]
      have hs : Tendsto (fun N ↦ torusSinCoeff (galerkinSol c u₀ N t).val k) atTop
          (𝓝 (PeriodicSobolev.sinCoeffCLM k (v t))) :=
        (((PeriodicSobolev.sinCoeffCLM (d := 1) (L := 1) (m := 2) k).continuous.tendsto
          (v t)).comp (hv_lim t ht)).congr fun N ↦ by
          simp only [Function.comp_apply, PeriodicSobolev.sinCoeffCLM_apply,
            PeriodicSobolev.val_toLower]
      exact tendsto_const_nhds.mul ((hc.pow 2).add (hs.pow 2))
    have hlim_sum : Tendsto (fun N ↦ ∑ k ∈ S, (1 + periodicFreqSq 1 k) ^ 3 *
        (torusCosCoeff (galerkinSol c u₀ N t).val k ^ 2 +
          torusSinCoeff (galerkinSol c u₀ N t).val k ^ 2)) atTop
        (𝓝 (∑ k ∈ S, (1 + periodicFreqSq 1 k) ^ 3 *
          (PeriodicSobolev.cosCoeffCLM k (v t) ^ 2 +
            PeriodicSobolev.sinCoeffCLM k (v t) ^ 2))) := by
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp only [Finset.sum_insert ha]; exact (hlim_term a).add ih
    refine le_of_tendsto hlim_sum (Eventually.of_forall fun N ↦ ?_)
    have hle := sum_le_hasSum S (fun k _ ↦ by
      simp only [one_pow, one_mul]
      exact mul_nonneg (one_add_periodicFreqSq_pow_pos 1 3 k).le (by positivity))
      (PeriodicSobolev.hasSum_norm_sq (galerkinSol c u₀ N t))
    simp only [one_pow, one_mul] at hle
    exact hle.trans (pow_le_pow_left₀ (norm_nonneg _) (norm_galerkinSol_le c u₀ N ht) 2)
  have hsumm : ∀ t ∈ Icc 0 T, Summable fun k : Fin 1 → ℤ ↦
      (1 + periodicFreqSq 1 k) ^ 3 *
        (PeriodicSobolev.cosCoeffCLM k (v t) ^ 2 +
          PeriodicSobolev.sinCoeffCLM k (v t) ^ 2) := fun t ht ↦
    summable_of_sum_le
      (fun k ↦ mul_nonneg (one_add_periodicFreqSq_pow_pos 1 3 k).le (by positivity))
      (hsum_bd t ht)
  let u : ℝ → PeriodicSobolev 1 1 3 := fun t ↦
    if ht : t ∈ Icc 0 T then
      PeriodicSobolev.ofRealFourierCoeffs
        (fun k ↦ PeriodicSobolev.cosCoeffCLM k (v t))
        (fun k ↦ PeriodicSobolev.sinCoeffCLM k (v t))
        (fun k ↦ by simp only [PeriodicSobolev.cosCoeffCLM_apply]; exact torusCosCoeff_neg _ k)
        (fun k ↦ by simp only [PeriodicSobolev.sinCoeffCLM_apply]; exact torusSinCoeff_neg _ k)
        (hsumm t ht)
    else 0
  have hu_low : ∀ t ∈ Icc 0 T, PeriodicSobolev.toLower (by omega : 2 ≤ 3) (u t) = v t :=
    fun t ht ↦ by
      apply PeriodicSobolev.ext
      refine eq_of_torusCoeff_eq_periodic one_pos (fun k ↦ ?_) (fun k ↦ ?_) <;>
        simp only [u, ht, ↓reduceDIte, PeriodicSobolev.val_toLower,
          PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
          PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs,
          PeriodicSobolev.cosCoeffCLM_apply, PeriodicSobolev.sinCoeffCLM_apply]
  have hu0 : u 0 = u₀ :=
    PeriodicSobolev.toLower_injective (by omega : 2 ≤ 3) (by rw [hu_low 0 ⟨le_rfl, hT.le⟩, hv0])
  have hu_norm : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ R := fun t ht ↦ by
    have hsq : ‖u t‖ ^ 2 ≤ R ^ 2 := by
      rw [PeriodicSobolev.norm_sq_eq_tsum, one_pow, one_mul]
      have heq : (fun k : Fin 1 → ℤ ↦ (1 + periodicFreqSq 1 k) ^ 3 *
          (torusCosCoeff (u t).val k ^ 2 + torusSinCoeff (u t).val k ^ 2)) =
          fun k ↦ (1 + periodicFreqSq 1 k) ^ 3 *
            (PeriodicSobolev.cosCoeffCLM k (v t) ^ 2 +
              PeriodicSobolev.sinCoeffCLM k (v t) ^ 2) := by
        ext k; simp only [u, ht, ↓reduceDIte, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
          PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs]
      rw [heq]; exact (hsumm t ht).tsum_le_of_sum_le (hsum_bd t ht)
    exact (abs_le_of_sq_le_sq' hsq hR).2
  have hu_low_cont : ContinuousOn (fun t ↦ PeriodicSobolev.toLower (by omega : 2 ≤ 3) (u t))
      (Icc 0 T) := hv_cont.congr fun t ht ↦ hu_low t ht
  have hint : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      PeriodicSobolev.toLower (by omega : 1 ≤ 3) (u t) -
          PeriodicSobolev.toLower (by omega : 1 ≤ 3) (u s) =
        ∫ τ in s..t, PeriodicSobolev.toLower (by omega : 1 ≤ 2) (zeroEqRhs c (u τ)) := by
    intro s hs t ht hst
    let uN := fun N ↦ galerkinSol c u₀ N
    let F : ℕ → ℝ → PeriodicSobolev 1 1 1 := fun N τ ↦
      projMode N 1 (zeroEqRhsH2 c (PeriodicSobolev.toLower (by omega : 2 ≤ 3) (uN N τ)))
    let f : ℝ → PeriodicSobolev 1 1 1 := fun τ ↦ zeroEqRhsH2 c (v τ)
    have hsub_st : Icc s t ⊆ Icc 0 T := fun x hx ↦ ⟨hs.1.trans hx.1, hx.2.trans ht.2⟩
    have hF_cont : ∀ N, ContinuousOn (F N) (Icc s t) := fun N ↦
      (projMode N 1).continuous.comp_continuousOn ((continuous_zeroEqRhsH2 c).comp_continuousOn
        ((PeriodicSobolev.toLower (by omega : 2 ≤ 3)).continuous.comp_continuousOn
          ((continuousOn_galerkinSol c u₀ N).mono hsub_st)))
    have hN_eq : ∀ N,
        PeriodicSobolev.toLower (by omega : 1 ≤ 3) (uN N t) -
            PeriodicSobolev.toLower (by omega : 1 ≤ 3) (uN N s) =
          ∫ τ in s..t, F N τ := fun N ↦ by
      have hderiv_N : ∀ τ ∈ Icc s t, HasDerivWithinAt
          (fun r ↦ PeriodicSobolev.toLower (by omega : 1 ≤ 3) (uN N r)) (F N τ) (Icc s t) τ :=
        fun τ hτ ↦ by
          have hd :=
            (PeriodicSobolev.toLower (by omega : 1 ≤ 3)).hasFDerivAt.comp_hasDerivWithinAt
              τ (hasDerivWithinAt_galerkinSol c u₀ N (hsub_st hτ))
          have heq : PeriodicSobolev.toLower (by omega : 1 ≤ 3)
              (projModeUp N 2 3 (zeroEqRhs c (galerkinSol c u₀ N τ))) = F N τ := by
            dsimp only [F, uN]; rw [toLower_one_three_projModeUp, zeroEqRhsH2_toLower]
          rw [heq] at hd
          exact hd.mono hsub_st
      have hcont_N : ContinuousOn (fun r ↦ PeriodicSobolev.toLower (by omega : 1 ≤ 3) (uN N r))
          (Icc s t) := (PeriodicSobolev.toLower (by omega : 1 ≤ 3)).continuous.comp_continuousOn
        ((continuousOn_galerkinSol c u₀ N).mono hsub_st)
      exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hst hcont_N
        (fun x hx ↦ ((hderiv_N x (Ioo_subset_Icc_self hx)).hasDerivAt
          (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt)
        ((hF_cont N).intervalIntegrable_of_Icc hst)).symm
    have hLHS : Tendsto (fun N ↦
        PeriodicSobolev.toLower (by omega : 1 ≤ 3) (uN N t) -
          PeriodicSobolev.toLower (by omega : 1 ≤ 3) (uN N s)) atTop
        (𝓝 (PeriodicSobolev.toLower (by omega : 1 ≤ 3) (u t) -
          PeriodicSobolev.toLower (by omega : 1 ≤ 3) (u s))) := by
      have hlim_low : ∀ {r : ℝ}, r ∈ Icc 0 T →
          Tendsto (fun N ↦ PeriodicSobolev.toLower (by omega : 1 ≤ 3) (uN N r)) atTop
            (𝓝 (PeriodicSobolev.toLower (by omega : 1 ≤ 3) (u r))) := fun {r} hr ↦ by
        have h1 := ((PeriodicSobolev.toLower (d := 1) (L := 1)
          (by omega : 1 ≤ 2)).continuous.tendsto (v r)).comp (hv_lim r hr)
        rw [← hu_low r hr, PeriodicSobolev.toLower_toLower] at h1
        exact h1.congr fun N ↦ PeriodicSobolev.toLower_toLower _ _ _
      exact (hlim_low ht).sub (hlim_low hs)
    obtain ⟨C₀, hC₀, hnorm_rhs⟩ := exists_const_norm_zeroEqRhs_le
    let K_bd : ℝ := |c| * C₀ * R ^ 2
    have hRHS_ioc : Tendsto (fun N ↦ ∫ τ in Ioc s t, F N τ) atTop
        (𝓝 (∫ τ in Ioc s t, f τ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ K_bd)
        (fun N ↦ ((hF_cont N).integrableOn_Icc.mono_set Ioc_subset_Icc_self).aestronglyMeasurable)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (fun N ↦ ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦ by
          dsimp only [F]
          refine (norm_projMode_le N 1 _).trans ?_
          rw [zeroEqRhsH2_toLower]
          refine (PeriodicSobolev.norm_toLower_le (by omega : 1 ≤ 2) _).trans ?_
          exact (hnorm_rhs c (uN N τ)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
            (norm_nonneg _) (norm_galerkinSol_le c u₀ N (hsub_st (Ioc_subset_Icc_self hτ))) 2)
            (by positivity)))
        (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦ by
          have hτ_cc : τ ∈ Icc 0 T := hsub_st (Ioc_subset_Icc_self hτ)
          have h1 : Tendsto (fun N ↦
              projMode N 1 (zeroEqRhsH2 c (PeriodicSobolev.toLower (by omega : 2 ≤ 3) (uN N τ))) -
                projMode N 1 (f τ)) atTop (𝓝 0) := by
            refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
            have hc : Tendsto (fun N ↦ zeroEqRhsH2 c
                (PeriodicSobolev.toLower (by omega : 2 ≤ 3) (uN N τ))) atTop (𝓝 (f τ)) :=
              ((continuous_zeroEqRhsH2 c).tendsto (v τ)).comp (hv_lim τ hτ_cc)
            exact squeeze_zero (g := fun N ↦ ‖zeroEqRhsH2 c
                (PeriodicSobolev.toLower (by omega : 2 ≤ 3) (uN N τ)) - f τ‖)
              (fun _ ↦ norm_nonneg _)
              (fun N ↦ (norm_projMode_le N 1 _).trans_eq' (by rw [← map_sub]))
              (by simpa only [sub_self, norm_zero] using
                (hc.sub (tendsto_const_nhds (x := f τ))).norm)
          simpa only [sub_add_cancel, zero_add] using h1.add (tendsto_projMode 1 (f τ)))
    have hcongr_rhs : ∫ τ in Ioc s t, f τ =
        ∫ τ in Ioc s t, PeriodicSobolev.toLower (by omega : 1 ≤ 2) (zeroEqRhs c (u τ)) :=
      setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ by
        dsimp only [f]; rw [← hu_low τ (hsub_st (Ioc_subset_Icc_self hτ)), zeroEqRhsH2_toLower]
    have hRHS : Tendsto (fun N ↦ ∫ τ in s..t, F N τ) atTop
        (𝓝 (∫ τ in s..t, PeriodicSobolev.toLower (by omega : 1 ≤ 2) (zeroEqRhs c (u τ)))) := by
      simp_rw [intervalIntegral.integral_of_le hst]; rwa [hcongr_rhs] at hRHS_ioc
    rw [show (fun N ↦ PeriodicSobolev.toLower (by omega : 1 ≤ 3) (uN N t) -
        PeriodicSobolev.toLower (by omega : 1 ≤ 3) (uN N s)) = fun N ↦ ∫ τ in s..t, F N τ from
      funext hN_eq] at hLHS
    exact tendsto_nhds_unique hLHS hRHS
  have hderiv : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun τ ↦ PeriodicSobolev.toLower (by omega : 1 ≤ 3) (u τ))
        (PeriodicSobolev.toLower (by omega : 1 ≤ 2) (zeroEqRhs c (u t))) (Icc 0 T) t :=
    hasDerivWithinAt_of_eq_integral_continuousOn hT.le
      (((continuous_zeroEqRhsH2 c).comp_continuousOn hv_cont).congr fun τ hτ ↦ by
        rw [Function.comp_apply, ← hu_low τ hτ, zeroEqRhsH2_toLower])
      fun t ht ↦ hint 0 ⟨le_rfl, hT.le⟩ t ht ht.1
  exact ⟨u, hu0, hu_norm, hu_low_cont, hint, hderiv⟩

end H3LiftAndWeakODE

/-! ### 4. Mollified Energy Estimate, Strong $H^3$ Continuity, and Local Existence -/

section MollifiedEnergyAndContinuity

private lemma inner_helmholtzL_one (a b : PeriodicSobolev 1 1 3) :
    ⟪a, b⟫_ℝ = ⟪PeriodicSobolev.helmholtzL 1 a, PeriodicSobolev.helmholtzL 1 b⟫_ℝ := by
  have h1 :
      ‖a + b‖ ^ 2 = ‖PeriodicSobolev.helmholtzL 1 a + PeriodicSobolev.helmholtzL 1 b‖ ^ 2 := by
    rw [← map_add, PeriodicSobolev.norm_helmholtzL 1]
  rw [norm_add_sq_real, norm_add_sq_real, PeriodicSobolev.norm_helmholtzL 1 a,
    PeriodicSobolev.norm_helmholtzL 1 b] at h1
  linarith

private lemma inner_h0_eq_toL2 (p q : PeriodicSobolev 1 1 0) :
    ⟪p, q⟫_ℝ = ⟪PeriodicSobolev.toL2 p, PeriodicSobolev.toL2 q⟫_ℝ := by
  have h1 : ‖p + q‖ ^ 2 = ‖PeriodicSobolev.toL2 p + PeriodicSobolev.toL2 q‖ ^ 2 := by
    rw [← map_add, PeriodicSobolev.norm_zero_order]
  rw [norm_add_sq_real, norm_add_sq_real, PeriodicSobolev.norm_zero_order p,
    PeriodicSobolev.norm_zero_order q] at h1
  linarith

private lemma periodicLift_ae_eq_of_ae {f g : UnitAddTorus (Fin 1) → ℝ} (h : f =ᵐ[volume] g) :
    (fun x : ℝ ↦ f (fun _ ↦ (x : UnitAddCircle))) =ᵐ[volume]
      fun x : ℝ ↦ g (fun _ ↦ (x : UnitAddCircle)) := by
  rw [Filter.EventuallyEq, ae_iff]
  let lift : ℝ → UnitAddTorus (Fin 1) := fun x _ ↦ (x : UnitAddCircle)
  have hmp : ∀ n : ℤ, MeasurePreserving lift (volume.restrict (Ioc (n : ℝ) ((n : ℝ) + 1)))
      (volume : Measure (UnitAddTorus (Fin 1))) := fun n ↦
    (volume_preserving_funUnique (Fin 1) UnitAddCircle).symm.comp
      (UnitAddCircle.measurePreserving_mk (n : ℝ))
  have hS : {x : ℝ | ¬ f (lift x) = g (lift x)} =
      ⋃ n : ℤ, ({x : ℝ | ¬ f (lift x) = g (lift x)} ∩ Ioc (n : ℝ) ((n : ℝ) + 1)) := by
    ext x; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_Ioc]
    exact ⟨fun hx ↦ ⟨Int.ceil x - 1, hx, by have := Int.ceil_lt_add_one x; push_cast; linarith,
      by have := Int.le_ceil x; push_cast; linarith⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
  rw [show {x : ℝ | ¬ f (fun _ ↦ (x : UnitAddCircle)) = g (fun _ ↦ (x : UnitAddCircle))} =
      {x : ℝ | ¬ f (lift x) = g (lift x)} from rfl, hS]
  refine measure_iUnion_null fun n ↦ ?_
  simpa [Measure.restrict_apply'] using ae_iff.mp ((hmp n).quasiMeasurePreserving.ae_eq_comp h)

private lemma locallyIntegrable_periodicLift_sq (w : Lp ℝ 2 (periodicBoxMeasure 1 1)) :
    LocallyIntegrable (fun x ↦ periodicLift w x ^ 2) volume := by
  have hw_int : Integrable (fun z : UnitAddTorus (Fin 1) ↦ w z ^ 2) volume := by
    rw [show (volume : Measure (UnitAddTorus (Fin 1))) = periodicBoxMeasure 1 1 from
      (by simp [periodicBoxMeasure_def])]
    simpa only [Real.norm_eq_abs, sq_abs] using (Lp.memLp w).integrable_sq
  have hmp := (volume_preserving_funUnique (Fin 1) UnitAddCircle).symm.comp
    (UnitAddCircle.measurePreserving_mk 0)
  rw [zero_add] at hmp
  have h01 : IntervalIntegrable (fun x ↦ periodicLift w x ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      ((hmp.integrable_comp_of_integrable hw_int).congr
        (Eventually.of_forall fun x ↦ by simp [periodicLift_apply]; rfl))
  have hii := Function.Periodic.intervalIntegrable₀ (f := fun x ↦ periodicLift w x ^ 2)
    (fun x ↦ by dsimp only; rw [periodic_periodicLift w x]) one_ne_zero h01
  exact fun x ↦ ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith),
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : x - 1 ≤ x + 1)).1
      (hii (x - 1) (x + 1))).mono_set Ioo_subset_Ioc_self⟩

private lemma norm_zeroOrderMulCont_le (a : ℝ → ℝ) (ha : Continuous a)
    (hper : Function.Periodic a 1) {M_a : ℝ} (hM_a : 0 ≤ M_a) (hbd : ∀ x, |a x| ≤ M_a)
    (w : PeriodicSobolev 1 1 0) : ‖zeroOrderMulCont a ha hper w‖ ≤ M_a * ‖w‖ := by
  let Z := zeroOrderMulCont a ha hper w
  have hbox : (volume : Measure (UnitAddTorus (Fin 1))) = periodicBoxMeasure 1 1 := by
    simp [periodicBoxMeasure_def]
  have hsq_int : ∀ x : PeriodicSobolev 1 1 0,
      Integrable (fun z ↦ x.val z ^ 2) volume := fun x ↦ by
    rw [hbox]; simpa only [Real.norm_eq_abs, sq_abs] using (Lp.memLp x.val).integrable_sq
  have hnorm_sq : ∀ x : PeriodicSobolev 1 1 0,
      ‖x‖ ^ 2 = ∫ z : UnitAddTorus (Fin 1), x.val z ^ 2 := fun x ↦ by
    rw [PeriodicSobolev.norm_zero_order, ← real_inner_self_eq_norm_sq,
      PeriodicSobolev.toL2_apply, L2.inner_def, integral_periodicBoxMeasure_real zero_le_one,
      one_pow, one_mul]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp [sq])
  have hle : ∫ z : UnitAddTorus (Fin 1), Z.val z ^ 2 ≤
      ∫ z : UnitAddTorus (Fin 1), M_a ^ 2 * w.val z ^ 2 := by
    refine integral_mono_ae (hsq_int Z) ((hsq_int w).const_mul (M_a ^ 2)) ?_
    filter_upwards [zeroOrderMulCont_ae_eq a ha hper w] with z hz
    have hz0 : z = fun _ : Fin 1 ↦ ((Quotient.out (z 0) : ℝ) : UnitAddCircle) :=
      funext fun i ↦ by rw [Subsingleton.elim i 0]; exact (QuotientAddGroup.out_eq' (z 0)).symm
    have ha_le : |Fourier.unitCircleLift hper z| ≤ M_a := by
      conv_lhs => rw [hz0, Fourier.unitCircleLift_coe]
      exact hbd (Quotient.out (z 0))
    rw [hz, mul_pow]
    exact mul_le_mul_of_nonneg_right
      ((sq_abs (Fourier.unitCircleLift hper z)).symm ▸ pow_le_pow_left₀ (abs_nonneg _) ha_le 2)
      (sq_nonneg _)
  rw [integral_const_mul, ← hnorm_sq w, ← hnorm_sq Z] at hle
  exact (abs_le_of_sq_le_sq' (hle.trans_eq (by ring)) (by positivity)).2

private lemma exists_const_mollifyL_inner_zeroEqRhs_le (c R : ℝ) (hR : 0 ≤ R) :
    ∃ K ≥ 0, ∀ {ε : ℝ}, 0 < ε → ∀ u : PeriodicSobolev 1 1 3, ‖u‖ ≤ R →
      |2 * ⟪PeriodicSobolev.mollifyL ε 3 3 u,
          PeriodicSobolev.mollifyL ε 2 3 (zeroEqRhs c u)⟫_ℝ| ≤ K := by
  obtain ⟨C₀, hC₀, hsup₀⟩ := PeriodicSobolev.exists_norm_evalLift_le (by omega : 1 ≤ 3)
  obtain ⟨C₁, hC₁, hsup₁⟩ := PeriodicSobolev.exists_norm_evalLift_le (by omega : 1 ≤ 2)
  obtain ⟨C_F, hC_F, hcomm⟩ := exists_const_commutator_L2_le
  let M_a : ℝ := |c| * C₀ * R
  let L : ℝ := |c| * C₁ * R
  have hM_a : 0 ≤ M_a := by positivity
  have hL : 0 ≤ L := by positivity
  refine ⟨(2 * M_a + 1 + (C_F * L) ^ 2 + L) * R ^ 2, by positivity, fun {ε} hε u hu ↦ ?_⟩
  let m := momentum u
  let dm := PeriodicSobolev.derivL 0 m
  have hm_norm : ‖m‖ ≤ R := by
    simpa only [m, momentum_def, PeriodicSobolev.norm_helmholtzL 1 u] using hu
  have hdm_norm : ‖dm‖ ≤ R := (PeriodicSobolev.norm_derivL_le 0 m).trans hm_norm
  let a : ℝ → ℝ := fun x ↦ c * PeriodicSobolev.evalLift (by omega : 1 ≤ 3) u x
  have ha_cd : ContDiff ℝ 1 a :=
    contDiff_const.mul ((PeriodicSobolev.contDiff_evalLift (by omega : 1 ≤ 3) u).of_le
      (by exact_mod_cast (by omega : 1 ≤ 3 - 1)))
  have ha_cont : Continuous a := ha_cd.continuous
  have ha_per : Function.Periodic a 1 := fun x ↦ by
    dsimp only [a]; rw [PeriodicSobolev.periodic_evalLift (by omega : 1 ≤ 3) u x]
  have ha_bd : ∀ x : ℝ, |a x| ≤ M_a := fun x ↦ by
    rw [show |a x| = |c| * |PeriodicSobolev.evalLift (by omega : 1 ≤ 3) u x| from abs_mul _ _]
    exact (mul_le_mul_of_nonneg_left ((hsup₀ u x).trans (mul_le_mul_of_nonneg_left hu hC₀.le))
      (abs_nonneg _)).trans_eq (by dsimp only [M_a]; ring)
  have hda_bd : ∀ x : ℝ, |deriv a x| ≤ L := fun x ↦ by
    have hd := (PeriodicSobolev.hasDerivAt_evalLift (by omega : 1 ≤ 2) u x).const_mul c
    rw [hd.deriv, abs_mul]
    have hd2 := (hsup₁ (PeriodicSobolev.derivL 2 u) x).trans
      (mul_le_mul_of_nonneg_left ((PeriodicSobolev.norm_derivL_le 2 u).trans hu) hC₁.le)
    exact (mul_le_mul_of_nonneg_left hd2 (abs_nonneg _)).trans_eq (by dsimp only [L]; ring)
  let Z := zeroOrderMulCont a ha_cont ha_per dm
  have hZ_norm : ‖Z‖ ≤ M_a * R :=
    (norm_zeroOrderMulCont_le a ha_cont ha_per hM_a ha_bd dm).trans
      (mul_le_mul_of_nonneg_left hdm_norm hM_a)
  have hrhs_helm : PeriodicSobolev.helmholtzL 0 (zeroEqRhs c u) = -Z := by
    have hmv := congrArg PeriodicSobolev.val (momentum_terms_eq 0 c (le_refl 1) u)
    simp only [zero_add, PeriodicSobolev.val_sub, PeriodicSobolev.val_smul, zero_smul, add_zero,
      sub_zero] at hmv
    have hZ_val : Z.val = (c • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm 1 u)).val -
        (dispTerm c 1 u).val :=
      (congrArg PeriodicSobolev.val
        (zeroOrderMulCont_congr _ _ _ _ (fun x ↦ by dsimp only [a]; rw [pow_one]) _)).trans hmv
    apply PeriodicSobolev.val_injective
    rw [helmholtzL_zeroEqRhs, PeriodicSobolev.val_add, PeriodicSobolev.val_neg,
      PeriodicSobolev.val_neg, hZ_val]; abel
  have hm_eq : PeriodicSobolev.helmholtzL 1 (PeriodicSobolev.mollifyL ε 3 3 u) =
      PeriodicSobolev.mollifyL ε 1 1 m := by
    simpa only [m, momentum_def] using PeriodicSobolev.helmholtzL_mollifyL ε 1 1 u
  have hz_eq : PeriodicSobolev.helmholtzL 1 (PeriodicSobolev.mollifyL ε 2 3 (zeroEqRhs c u)) =
      -PeriodicSobolev.mollifyL ε 0 1 Z := by
    rw [PeriodicSobolev.helmholtzL_mollifyL ε 0 1 (zeroEqRhs c u), hrhs_helm, map_neg]
  rw [inner_helmholtzL_one, hm_eq, hz_eq, inner_neg_right, PeriodicSobolev.inner_succ 0]
  have h0_bd :
      |2 * ⟪PeriodicSobolev.toLower (Nat.le_succ 0) (PeriodicSobolev.mollifyL ε 1 1 m),
          PeriodicSobolev.toLower (Nat.le_succ 0) (PeriodicSobolev.mollifyL ε 0 1 Z)⟫_ℝ| ≤
        2 * M_a * R ^ 2 := by
    rw [PeriodicSobolev.toLower_mollifyL, PeriodicSobolev.toLower_mollifyL, abs_mul,
      abs_of_pos zero_lt_two]
    have hcs := abs_real_inner_le_norm (PeriodicSobolev.mollifyL ε 1 0 m)
      (PeriodicSobolev.mollifyL ε 0 0 Z)
    have hm1 := (PeriodicSobolev.norm_mollifyL_le (by omega : 0 ≤ 1) ε m).trans hm_norm
    have hz1 := (PeriodicSobolev.norm_mollifyL_le le_rfl ε Z).trans hZ_norm
    exact ((mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul hm1 hz1 (norm_nonneg _)
      (by positivity))) zero_le_two)).trans_eq (by ring)
  let f : ℝ → ℝ := periodicLift dm.val
  let f_ε : ℝ → ℝ := realPeriodicMollify ε f
  let g_ε : ℝ → ℝ := realPeriodicMollifyDeriv ε (fun y ↦ a y * f y)
  have hf_per : Function.Periodic f 1 := periodic_periodicLift dm.val
  have hf_loc : LocallyIntegrable f volume := locallyIntegrable_periodicLift dm.val
  have hf2_loc : LocallyIntegrable (fun x ↦ f x ^ 2) volume :=
    locallyIntegrable_periodicLift_sq dm.val
  have hZ_ae : periodicLift Z.val =ᵐ[volume] fun y ↦ a y * f y := by
    filter_upwards [periodicLift_ae_eq_of_ae (zeroOrderMulCont_ae_eq a ha_cont ha_per dm)]
      with y hy
    rw [periodicLift_apply, hy, Fourier.unitCircleLift_coe ha_per y,
      ← periodicLift_apply dm.val y]
  have haf_loc : LocallyIntegrable (fun y ↦ a y * f y) volume :=
    (locallyIntegrable_periodicLift Z.val).congr hZ_ae
  have h1_int :
      ⟪PeriodicSobolev.derivL 0 (PeriodicSobolev.mollifyL ε 1 1 m),
          PeriodicSobolev.derivL 0 (PeriodicSobolev.mollifyL ε 0 1 Z)⟫_ℝ =
        ∫ x in (0 : ℝ)..1, f_ε x * g_ε x := by
    rw [PeriodicSobolev.derivL_mollifyL,
      ← PeriodicSobolev.toLower_mollifyL ε 0 (by omega : 0 ≤ 1) dm,
      ← PeriodicSobolev.toLower_mollifyL ε 0 (by omega : 1 ≤ 2) Z,
      ← PeriodicSobolev.toLower_derivL (by omega : 0 ≤ 1), inner_h0_eq_toL2,
      PeriodicSobolev.toL2_toLower, PeriodicSobolev.toL2_toLower,
      PeriodicSobolev.inner_toL2_eq_integral_evalLift (by omega : 1 ≤ 1) (by omega : 1 ≤ 1)]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hL_ev : PeriodicSobolev.evalLift (by omega : 1 ≤ 1)
        (PeriodicSobolev.mollifyL ε 0 1 dm) x = f_ε x := by
      rw [PeriodicSobolev.evalLift_apply]
      exact PeriodicSobolev.realSobolevRep_toRealFracSobolev_mollifyL hε 0 le_rfl dm x
    have hR_ev : PeriodicSobolev.evalLift (by omega : 1 ≤ 1)
        (PeriodicSobolev.derivL 1 (PeriodicSobolev.mollifyL ε 0 2 Z)) x = g_ε x := by
      rw [← PeriodicSobolev.deriv_evalLift (by omega : 1 ≤ 1)
        (PeriodicSobolev.mollifyL ε 0 2 Z) x]
      have hfun : PeriodicSobolev.evalLift (by omega : 1 ≤ 2)
          (PeriodicSobolev.mollifyL ε 0 2 Z) = realPeriodicMollify ε (periodicLift Z.val) :=
        funext fun y ↦ by
          rw [PeriodicSobolev.evalLift_apply]
          exact PeriodicSobolev.realSobolevRep_toRealFracSobolev_mollifyL
            hε 0 (by omega : 1 ≤ 2) Z y
      rw [hfun, deriv_realPeriodicMollify ε (locallyIntegrable_periodicLift Z.val) x]
      exact realPeriodicMollifyDeriv_congr_ae ε hZ_ae x
    rw [hL_ev, hR_ev]
  have hf_int_sq : ∫ x in (0 : ℝ)..1, f x ^ 2 ≤ R ^ 2 := by
    rw [intervalIntegral_sq_periodicLift dm.val, ← PeriodicSobolev.toL2_apply,
      ← PeriodicSobolev.norm_zero_order dm]
    exact pow_le_pow_left₀ (norm_nonneg dm) hdm_norm 2
  have hf_eps_sq : ∫ x in (0 : ℝ)..1, f_ε x ^ 2 ≤ R ^ 2 :=
    (intervalIntegral_sq_realPeriodicMollify_le hf_per hf_loc hf2_loc ε).trans hf_int_sq
  let comm : ℝ → ℝ := fun x ↦ g_ε x - a x * realPeriodicMollifyDeriv ε f x
  have hcomm_sq : ∫ x in (0 : ℝ)..1, comm x ^ 2 ≤ (C_F * L) ^ 2 * R ^ 2 :=
    (hcomm ha_cd hL hda_bd hf_per hf_loc hf2_loc ε).trans
      (mul_le_mul_of_nonneg_left hf_int_sq (sq_nonneg _))
  have hf_eps_cd : ContDiff ℝ 1 f_ε :=
    (contDiff_realPeriodicMollify ε hf_loc).of_le (mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have hf_eps_cont : Continuous f_ε := hf_eps_cd.continuous
  have hcomm_cont : Continuous comm :=
    (continuous_realPeriodicMollifyDeriv ε haf_loc).sub
      (ha_cont.mul (continuous_realPeriodicMollifyDeriv ε hf_loc))
  have hderiv_sq : ∀ x : ℝ,
      deriv (fun y ↦ f_ε y ^ 2) x = 2 * f_ε x * realPeriodicMollifyDeriv ε f x := fun x ↦ by
    have hd := (hasDerivAt_realPeriodicMollify ε hf_loc x).fun_pow 2
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hd.deriv
  have hsplit_eq : (fun x ↦ 2 * (f_ε x * g_ε x)) =
      fun x ↦ 2 * (f_ε x * comm x) + a x * deriv (fun y ↦ f_ε y ^ 2) x := funext fun x ↦ by
    dsimp only [comm]; rw [hderiv_sq x]; ring
  have hint_c : IntervalIntegrable (fun x ↦ 2 * (f_ε x * comm x)) volume 0 1 :=
    (continuous_const.mul (hf_eps_cont.mul hcomm_cont)).intervalIntegrable 0 1
  have hint_i : IntervalIntegrable (fun x ↦ a x * deriv (fun y ↦ f_ε y ^ 2) x) volume 0 1 :=
    (ha_cont.mul ((hf_eps_cd.pow 2).continuous_deriv le_rfl)).intervalIntegrable 0 1
  have hc_bd : |∫ x in (0 : ℝ)..1, 2 * (f_ε x * comm x)| ≤ (1 + (C_F * L) ^ 2) * R ^ 2 := by
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
    have hf2_ii : IntervalIntegrable (fun x ↦ f_ε x ^ 2) volume 0 1 :=
      (hf_eps_cont.pow 2).intervalIntegrable 0 1
    have hc2_ii : IntervalIntegrable (fun x ↦ comm x ^ 2) volume 0 1 :=
      (hcomm_cont.pow 2).intervalIntegrable 0 1
    have h1 := intervalIntegral.integral_mono_on (μ := volume) zero_le_one hint_c.abs
      (hf2_ii.add hc2_ii) fun x _ ↦ by
        rw [abs_mul, abs_of_pos zero_lt_two, abs_mul]
        nlinarith [sq_nonneg (|f_ε x| - |comm x|), sq_abs (f_ε x), sq_abs (comm x)]
    rw [intervalIntegral.integral_add hf2_ii hc2_ii] at h1
    exact h1.trans ((add_le_add hf_eps_sq hcomm_sq).trans_eq (by ring))
  have hi_bd : |∫ x in (0 : ℝ)..1, a x * deriv (fun y ↦ f_ε y ^ 2) x| ≤ L * R ^ 2 := by
    have hibp := periodic_integral_mul_deriv_eq_neg ha_per
      (fun x ↦ show f_ε (x + 1) ^ 2 = f_ε x ^ 2 by
        dsimp only [f_ε]; rw [periodic_realPeriodicMollify ε hf_per x]) ha_cd (hf_eps_cd.pow 2)
    rw [hibp, abs_neg]
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
    have hint_d : IntervalIntegrable (fun x ↦ |deriv a x * f_ε x ^ 2|) volume 0 1 :=
      ((ha_cd.continuous_deriv le_rfl).mul (hf_eps_cont.pow 2)).abs.intervalIntegrable 0 1
    have hint_L : IntervalIntegrable (fun x ↦ L * f_ε x ^ 2) volume 0 1 :=
      (continuous_const.mul (hf_eps_cont.pow 2)).intervalIntegrable 0 1
    have hmono := intervalIntegral.integral_mono_on (μ := volume) zero_le_one hint_d hint_L
      fun x _ ↦ by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (f_ε x))]
        exact mul_le_mul_of_nonneg_right (hda_bd x) (sq_nonneg _)
    rw [intervalIntegral.integral_const_mul] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left hf_eps_sq hL)
  have h1_bd :
      |2 * ⟪PeriodicSobolev.derivL 0 (PeriodicSobolev.mollifyL ε 1 1 m),
          PeriodicSobolev.derivL 0 (PeriodicSobolev.mollifyL ε 0 1 Z)⟫_ℝ| ≤
        (1 + (C_F * L) ^ 2 + L) * R ^ 2 := by
    rw [h1_int, ← intervalIntegral.integral_const_mul, hsplit_eq,
      intervalIntegral.integral_add hint_c hint_i]
    exact (abs_add_le _ _).trans ((add_le_add hc_bd hi_bd).trans_eq (by ring))
  rw [mul_neg, abs_neg, mul_add]
  exact (abs_add_le _ _).trans ((add_le_add h0_bd h1_bd).trans_eq (by ring))

private lemma galerkin_h3_limit_isZeroEqSolutionOn (c : ℝ) (u₀ : PeriodicSobolev 1 1 3) :
    ∃ u : ℝ → PeriodicSobolev 1 1 3,
      u 0 = u₀ ∧ IsZeroEqSolutionOn c (Icc 0 (galerkinTime c u₀)) u := by
  let T : ℝ := galerkinTime c u₀
  let R : ℝ := 2 * (‖u₀‖ + 1)
  have hT : 0 < T := galerkinTime_pos c u₀
  have hR : 0 ≤ R := by positivity
  obtain ⟨u, hu0, hu_norm, hu_low_cont, hint, hderiv1⟩ := exists_galerkin_h3_limit c u₀
  obtain ⟨K_R, hK_R, hmol_bd⟩ := exists_const_mollifyL_inner_zeroEqRhs_le c R hR
  have hu_sq_lip : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      |‖u t‖ ^ 2 - ‖u s‖ ^ 2| ≤ K_R * (t - s) := fun s hs t ht hst ↦ by
    have hsub_st : Icc s t ⊆ Icc 0 T := fun τ hτ ↦ ⟨hs.1.trans hτ.1, hτ.2.trans ht.2⟩
    have hlim_diff : Tendsto (fun ε : ℝ ↦
        ‖PeriodicSobolev.mollifyL ε 3 3 (u t)‖ ^ 2 -
          ‖PeriodicSobolev.mollifyL ε 3 3 (u s)‖ ^ 2)
        (𝓝[>] 0) (𝓝 (‖u t‖ ^ 2 - ‖u s‖ ^ 2)) :=
      (((PeriodicSobolev.tendsto_mollifyL 3 (u t)).norm).pow 2).sub
        (((PeriodicSobolev.tendsto_mollifyL 3 (u s)).norm).pow 2)
    refine le_of_tendsto hlim_diff.abs
      (eventually_nhdsWithin_iff.2 (Eventually.of_forall fun ε hε ↦ ?_))
    have hε_pos : 0 < ε := mem_Ioi.1 hε
    let v : ℝ → PeriodicSobolev 1 1 3 := fun τ ↦ PeriodicSobolev.mollifyL ε 3 3 (u τ)
    let dv : ℝ → PeriodicSobolev 1 1 3 :=
      fun τ ↦ PeriodicSobolev.mollifyL ε 2 3 (zeroEqRhs c (u τ))
    have hv_deriv : ∀ τ ∈ Icc 0 T, HasDerivWithinAt v (dv τ) (Icc 0 T) τ := fun τ hτ ↦ by
      have hd := (PeriodicSobolev.mollifyL ε 1 3).hasFDerivAt.comp_hasDerivWithinAt τ
        (hderiv1 τ hτ)
      have hv_eq : (PeriodicSobolev.mollifyL ε 1 3 ∘
          fun r ↦ PeriodicSobolev.toLower (by omega : 1 ≤ 3) (u r)) = v :=
        funext fun r ↦ by simp only [Function.comp_apply, PeriodicSobolev.mollifyL_toLower, v]
      have hdv_eq : PeriodicSobolev.mollifyL ε 1 3
          (PeriodicSobolev.toLower (by omega : 1 ≤ 2) (zeroEqRhs c (u τ))) = dv τ := by
        simp only [PeriodicSobolev.mollifyL_toLower, dv]
      rwa [hv_eq, hdv_eq] at hd
    have hdv_cont : ContinuousOn dv (Icc 0 T) := by
      have heq : dv = fun τ ↦ PeriodicSobolev.mollifyL ε 1 3
          (zeroEqRhsH2 c (PeriodicSobolev.toLower (by omega : 2 ≤ 3) (u τ))) :=
        funext fun τ ↦ by
          dsimp only [dv]; rw [zeroEqRhsH2_toLower, PeriodicSobolev.mollifyL_toLower]
      rw [heq]
      exact (PeriodicSobolev.mollifyL ε 1 3).continuous.comp_continuousOn
        ((continuous_zeroEqRhsH2 c).comp_continuousOn hu_low_cont)
    have hφ_cont : ContinuousOn (fun τ ↦ ‖v τ‖ ^ 2) (Icc 0 T) :=
      (HasDerivWithinAt.continuousOn hv_deriv).norm.pow 2
    have hφ'_cont : ContinuousOn (fun τ ↦ 2 * ⟪v τ, dv τ⟫_ℝ) (Icc 0 T) :=
      continuousOn_const.mul ((HasDerivWithinAt.continuousOn hv_deriv).inner hdv_cont)
    have hftc : ∫ τ in s..t, 2 * ⟪v τ, dv τ⟫_ℝ = ‖v t‖ ^ 2 - ‖v s‖ ^ 2 :=
      intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hst (hφ_cont.mono hsub_st)
        (fun τ hτ ↦ (((hv_deriv τ (hsub_st (Ioo_subset_Icc_self hτ))).norm_sq).hasDerivAt
          (Icc_mem_nhds (hs.1.trans_lt hτ.1) (hτ.2.trans_le ht.2))).hasDerivWithinAt)
        ((hφ'_cont.mono hsub_st).intervalIntegrable_of_Icc hst)
    rw [← hftc]
    refine (intervalIntegral.abs_integral_le_integral_abs hst).trans ?_
    have hmono := intervalIntegral.integral_mono_on hst
      ((hφ'_cont.mono hsub_st).abs.intervalIntegrable_of_Icc hst)
      (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ K_R) volume s t)
      fun τ hτ ↦ hmol_bd hε_pos (u τ) (hu_norm τ (hsub_st hτ))
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - s) K_R] using hmono
  have hnorm_sq_cont : ContinuousOn (fun t ↦ ‖u t‖ ^ 2) (Icc 0 T) := by
    rw [Metric.continuousOn_iff]
    intro t₀ ht₀ δ hδ
    refine ⟨δ / (K_R + 1), div_pos hδ (by positivity), fun t ht hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hle_abs : |‖u t‖ ^ 2 - ‖u t₀‖ ^ 2| ≤ K_R * |t - t₀| := by
      rcases le_total t₀ t with h | h
      · simpa only [abs_of_nonneg (sub_nonneg.2 h)] using hu_sq_lip t₀ ht₀ t ht h
      · rw [abs_sub_comm (‖u t‖ ^ 2), abs_sub_comm t t₀]
        simpa only [abs_of_nonneg (sub_nonneg.2 h)] using hu_sq_lip t ht t₀ ht₀ h
    calc |‖u t‖ ^ 2 - ‖u t₀‖ ^ 2| ≤ K_R * |t - t₀| := hle_abs
      _ < (K_R + 1) * (δ / (K_R + 1)) := by
          nlinarith [abs_nonneg (t - t₀), show (0 : ℝ) < δ / (K_R + 1) by positivity]
      _ = δ := mul_div_cancel₀ _ (by positivity)
  have hweak_cont : ∀ φ : PeriodicSobolev 1 1 3,
      ContinuousOn (fun t ↦ ⟪φ, u t⟫_ℝ) (Icc 0 T) := fun φ ↦ by
    let g : ℕ → ℝ → ℝ := fun K t ↦ ⟪projMode K 3 φ, u t⟫_ℝ
    have hg_cont : ∀ K : ℕ, ContinuousOn (g K) (Icc 0 T) := fun K ↦ by
      let L_K : PeriodicSobolev 1 1 2 →L[ℝ] ℝ :=
        ∑ k ∈ modeSet K, ((1 + periodicFreqSq 1 k) ^ 3 : ℝ) •
          (torusCosCoeff φ.val k • PeriodicSobolev.cosCoeffCLM k +
            torusSinCoeff φ.val k • PeriodicSobolev.sinCoeffCLM k)
      have hsum_eq : g K = fun t ↦ L_K (PeriodicSobolev.toLower (by omega : 2 ≤ 3) (u t)) :=
        funext fun t ↦ by
          dsimp only [g, L_K]
          rw [← (PeriodicSobolev.hasSum_inner (projMode K 3 φ) (u t)).tsum_eq]
          refine (tsum_eq_sum (s := modeSet K) fun k hk ↦ ?_).trans ?_
          · simp only [torusCosCoeff_projMode, torusSinCoeff_projMode, hk, ↓reduceIte, zero_mul,
              add_zero, mul_zero]
          · simp only [sum_apply, smul_apply, add_apply, smul_eq_mul,
              PeriodicSobolev.cosCoeffCLM_apply, PeriodicSobolev.sinCoeffCLM_apply,
              PeriodicSobolev.val_toLower]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            simp only [one_pow, one_mul, torusCosCoeff_projMode, torusSinCoeff_projMode, hk,
              ↓reduceIte]
      rw [hsum_eq]
      exact L_K.continuous.comp_continuousOn hu_low_cont
    have hg_unif : TendstoUniformlyOn g (fun t ↦ ⟪φ, u t⟫_ℝ) atTop (Icc 0 T) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro δ hδ
      have hlim : Tendsto (fun K ↦ ‖projMode K 3 φ - φ‖ * R) atTop (𝓝 0) := by
        simpa only [sub_self, norm_zero, zero_mul] using
          (((tendsto_projMode 3 φ).sub (tendsto_const_nhds (x := φ))).norm).mul_const R
      filter_upwards [Metric.tendsto_nhds.1 hlim δ hδ] with K hK t ht
      have herr : ‖projMode K 3 φ - φ‖ * R < δ := by
        simpa only [Real.dist_eq, sub_zero,
          abs_of_nonneg (mul_nonneg (norm_nonneg _) hR)] using hK
      have hdist : dist ⟪φ, u t⟫_ℝ (g K t) ≤ ‖projMode K 3 φ - φ‖ * R := by
        dsimp only [g]
        rw [Real.dist_eq, ← inner_sub_left, real_inner_comm]
        calc |⟪u t, φ - projMode K 3 φ⟫_ℝ| ≤ ‖u t‖ * ‖φ - projMode K 3 φ‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ R * ‖projMode K 3 φ - φ‖ := by rw [norm_sub_rev]; gcongr; exact hu_norm t ht
          _ = ‖projMode K 3 φ - φ‖ * R := mul_comm _ _
      exact hdist.trans_lt herr
    exact hg_unif.continuousOn (Frequently.of_forall hg_cont)
  have hu_cont : ContinuousOn u (Icc 0 T) := fun t₀ ht₀ ↦ by
    have hlim : Tendsto (fun t ↦ ‖u t‖ ^ 2 - 2 * ⟪u t₀, u t⟫_ℝ + ‖u t₀‖ ^ 2)
        (𝓝[Icc 0 T] t₀) (𝓝 (‖u t₀‖ ^ 2 - 2 * ⟪u t₀, u t₀⟫_ℝ + ‖u t₀‖ ^ 2)) :=
      ((hnorm_sq_cont t₀ ht₀).tendsto.sub ((tendsto_const_nhds (x := (2 : ℝ))).mul
        (hweak_cont (u t₀) t₀ ht₀).tendsto)).add tendsto_const_nhds
    have hsq : Tendsto (fun t ↦ ‖u t - u t₀‖ ^ 2) (𝓝[Icc 0 T] t₀) (𝓝 0) := by
      rw [show ‖u t₀‖ ^ 2 - 2 * ⟪u t₀, u t₀⟫_ℝ + ‖u t₀‖ ^ 2 = 0 by
        rw [real_inner_self_eq_norm_sq]; ring] at hlim
      exact hlim.congr fun t ↦ by rw [norm_sub_sq_real, real_inner_comm (u t) (u t₀)]
    have hnorm : Tendsto (fun t ↦ ‖u t - u t₀‖) (𝓝[Icc 0 T] t₀) (𝓝 0) := by
      simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt
    rw [ContinuousWithinAt]
    simpa only [sub_add_cancel, zero_add] using
      (tendsto_zero_iff_norm_tendsto_zero.2 hnorm).add (tendsto_const_nhds (x := u t₀))
  have hcont_rhs : ContinuousOn (fun τ ↦ zeroEqRhs c (u τ)) (Icc 0 T) :=
    (continuous_zeroEqRhs c).comp_continuousOn hu_cont
  have hint2 : ∀ t ∈ Icc 0 T,
      PeriodicSobolev.toLower (by omega : 2 ≤ 3) (u t) -
          PeriodicSobolev.toLower (by omega : 2 ≤ 3) (u 0) =
        ∫ τ in (0 : ℝ)..t, zeroEqRhs c (u τ) := fun t ht ↦ by
    apply PeriodicSobolev.toLower_injective (d := 1) (L := 1) (by omega : 1 ≤ 2)
    rw [map_sub, PeriodicSobolev.toLower_toLower, PeriodicSobolev.toLower_toLower,
      ← ContinuousLinearMap.intervalIntegral_comp_comm _
        ((hcont_rhs.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)]
    exact hint 0 ⟨le_rfl, hT.le⟩ t ht ht.1
  refine ⟨u, hu0, ?_⟩
  rw [isZeroEqSolutionOn_iff]
  exact ⟨hu_cont, fun t ↦ zeroEqRhs c (u t), hcont_rhs,
    hasDerivWithinAt_of_eq_integral_continuousOn hT.le hcont_rhs hint2,
    fun t _ ↦ by rw [helmholtzL_zeroEqRhs, neg_add_cancel_comm]⟩

end MollifiedEnergyAndContinuity

/-! ### 5. Local Well-Posedness, Time Reversal, Gluing, and Continuation -/

section LocalWellPosednessAndContinuation

/-- Uniform local existence time $T^*(c, B) > 0$ depending only on `c` and an $H^3$ bound `B`. -/
def uniformGalerkinTime (c B : ℝ) : ℝ :=
  1 / (4 * (|c| + 1) * galerkinEnergyConst * (B + 1))

/-- Definitional unfolding of `uniformGalerkinTime`. -/
theorem uniformGalerkinTime_def (c B : ℝ) :
    uniformGalerkinTime c B = 1 / (4 * (|c| + 1) * galerkinEnergyConst * (B + 1)) := by rfl

/-- Positivity of `uniformGalerkinTime c B` for `0 ≤ B`. -/
theorem uniformGalerkinTime_pos (c : ℝ) {B : ℝ} (hB : 0 ≤ B) : 0 < uniformGalerkinTime c B := by
  rw [uniformGalerkinTime_def]; have hE := galerkinEnergyConst_pos; positivity

/-- Time-reversal symmetry `uniformGalerkinTime (-c) B = uniformGalerkinTime c B`. -/
theorem uniformGalerkinTime_neg (c B : ℝ) :
    uniformGalerkinTime (-c) B = uniformGalerkinTime c B := by
  simp only [uniformGalerkinTime_def, abs_neg]

/-- Lower bound `uniformGalerkinTime c B ≤ galerkinTime c u₀` when `‖u₀‖ ≤ B`. -/
theorem uniformGalerkinTime_le_galerkinTime (c : ℝ) {B : ℝ} {u₀ : PeriodicSobolev 1 1 3}
    (hu₀ : ‖u₀‖ ≤ B) : uniformGalerkinTime c B ≤ galerkinTime c u₀ := by
  rw [uniformGalerkinTime_def, galerkinTime_def]
  have hE := galerkinEnergyConst_pos
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

private lemma isZeroEqSolutionOn_iff_isStrongSolutionOn {c : ℝ} {J : Set ℝ}
    {u : ℝ → PeriodicSobolev 1 1 3} :
    IsZeroEqSolutionOn c J u ↔ IsStrongSolutionOn 0 c 1 J u := by
  rw [isZeroEqSolutionOn_iff, isStrongSolutionOn_iff]; simp only [zero_add, zero_smul]

private lemma isZeroEqSolutionOn_mono {c : ℝ} {J₁ J₂ : Set ℝ} (hsub : J₁ ⊆ J₂)
    {u : ℝ → PeriodicSobolev 1 1 3} (hu : IsZeroEqSolutionOn c J₂ u) :
    IsZeroEqSolutionOn c J₁ u := by
  rw [isZeroEqSolutionOn_iff] at hu ⊢
  rcases hu with ⟨hcont, ut, hut_cont, hderiv, hpde⟩
  exact ⟨hcont.mono hsub, ut, hut_cont.mono hsub, fun t ht ↦ (hderiv t (hsub ht)).mono hsub,
    fun t ht ↦ hpde t (hsub ht)⟩

private lemma hasDerivWithinAt_zeroEqRhs_of_isZeroEqSolutionOn {c : ℝ} {J : Set ℝ}
    {u : ℝ → PeriodicSobolev 1 1 3} (hu : IsZeroEqSolutionOn c J u) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (fun τ ↦ PeriodicSobolev.toLower (by omega : 2 ≤ 3) (u τ))
      (zeroEqRhs c (u t)) J t := by
  rw [isZeroEqSolutionOn_iff] at hu
  rcases hu with ⟨_, ut, _, hderiv, hpde⟩
  have hhelm : PeriodicSobolev.helmholtzL 0 (ut t) =
      PeriodicSobolev.helmholtzL 0 (zeroEqRhs c (u t)) := by
    rw [helmholtzL_zeroEqRhs, ← hpde t ht]; abel
  have hut_eq : ut t = zeroEqRhs c (u t) := by
    simpa only [PeriodicSobolev.helmholtzInvL_helmholtzL] using
      congrArg (PeriodicSobolev.helmholtzInvL 0) hhelm
  rw [← hut_eq]; exact hderiv t ht

private lemma isZeroEqSolutionOn_glue_Icc {c a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b)
    {u v : ℝ → PeriodicSobolev 1 1 3} (hu : IsZeroEqSolutionOn c (Icc a m) u)
    (hv : IsZeroEqSolutionOn c (Icc m b) v) (hmatch : v m = u m) :
    IsZeroEqSolutionOn c (Icc a b) (fun t ↦ if t ≤ m then u t else v t) := by
  let w : ℝ → PeriodicSobolev 1 1 3 := fun t ↦ if t ≤ m then u t else v t
  have hw_l : ∀ t ∈ Icc a m, w t = u t := fun t ht ↦ ite_eq_left ht.2
  have hw_r : ∀ t ∈ Icc m b, w t = v t := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | hlt
    · simpa only [w, le_rfl, ↓reduceIte] using hmatch.symm
    · exact ite_eq_right (not_le.2 hlt)
  have hw_cont : ContinuousOn w (Icc a b) := by
    rw [← Set.Icc_union_Icc_eq_Icc ham hmb]
    exact (((isZeroEqSolutionOn_iff c _ _).1 hu).1.congr hw_l).union_of_isClosed
      (((isZeroEqSolutionOn_iff c _ _).1 hv).1.congr hw_r) isClosed_Icc isClosed_Icc
  rw [isZeroEqSolutionOn_iff]
  refine ⟨hw_cont, fun τ ↦ zeroEqRhs c (w τ), (continuous_zeroEqRhs c).comp_continuousOn hw_cont,
    fun t ht ↦ ?_, fun t _ ↦ by rw [helmholtzL_zeroEqRhs, neg_add_cancel_comm]⟩
  have hdl : ∀ t ∈ Icc a m,
      HasDerivWithinAt (fun τ ↦ PeriodicSobolev.toLower (by omega : 2 ≤ 3) (w τ))
        (zeroEqRhs c (w t)) (Icc a m) t := fun t ht ↦ by
    rw [hw_l t ht]
    exact (hasDerivWithinAt_zeroEqRhs_of_isZeroEqSolutionOn hu ht).congr
      (fun τ hτ ↦ by rw [hw_l τ hτ]) (by rw [hw_l t ht])
  have hdr : ∀ t ∈ Icc m b,
      HasDerivWithinAt (fun τ ↦ PeriodicSobolev.toLower (by omega : 2 ≤ 3) (w τ))
        (zeroEqRhs c (w t)) (Icc m b) t := fun t ht ↦ by
    rw [hw_r t ht]
    exact (hasDerivWithinAt_zeroEqRhs_of_isZeroEqSolutionOn hv ht).congr
      (fun τ hτ ↦ by rw [hw_r τ hτ]) (by rw [hw_r t ht])
  rcases lt_trichotomy t m with hlt | rfl | hgt
  · exact (hdl t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.2 ⟨Iio m, isOpen_Iio, hlt, fun τ ⟨hτm, hτab⟩ ↦ ⟨hτab.1, hτm.le⟩⟩)
  · rw [← Set.Icc_union_Icc_eq_Icc ham hmb]
    exact (hdl t ⟨ham, le_rfl⟩).union (hdr t ⟨le_rfl, hmb⟩)
  · exact (hdr t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.2 ⟨Ioi m, isOpen_Ioi, hgt, fun τ ⟨hτm, hτab⟩ ↦ ⟨hτm.le, hτab.2⟩⟩)

/-- Forward local existence of strong $H^3(\mathbb{S})$ solutions of `(2.2.1)` on
`[0, galerkinTime c u₀]`. -/
theorem exists_local_isZeroEqSolutionOn_Icc (c : ℝ) (u₀ : PeriodicSobolev 1 1 3) :
    ∃ u : ℝ → PeriodicSobolev 1 1 3,
      u 0 = u₀ ∧ IsZeroEqSolutionOn c (Icc 0 (galerkinTime c u₀)) u :=
  galerkin_h3_limit_isZeroEqSolutionOn c u₀

/-- Uniform-time local existence on `[0, uniformGalerkinTime c B]` whenever `‖u₀‖ ≤ B`. -/
theorem exists_local_isZeroEqSolutionOn_Icc_of_norm_le {c B : ℝ} (_hB : 0 ≤ B)
    {u₀ : PeriodicSobolev 1 1 3} (hu₀ : ‖u₀‖ ≤ B) :
    ∃ u : ℝ → PeriodicSobolev 1 1 3,
      u 0 = u₀ ∧ IsZeroEqSolutionOn c (Icc 0 (uniformGalerkinTime c B)) u := by
  obtain ⟨u, hu0, hu⟩ := exists_local_isZeroEqSolutionOn_Icc c u₀
  exact ⟨u, hu0, isZeroEqSolutionOn_mono (Icc_subset_Icc_right
    (uniformGalerkinTime_le_galerkinTime c hu₀)) hu⟩

/-- Two-sided local existence of strong $H^3(\mathbb{S})$ solutions of `(2.2.1)` on
`[-galerkinTime c u₀, galerkinTime c u₀]`, obtained via time-reversal invariance. -/
theorem exists_local_isZeroEqSolutionOn_two_sided (c : ℝ) (u₀ : PeriodicSobolev 1 1 3) :
    ∃ u : ℝ → PeriodicSobolev 1 1 3,
      u 0 = u₀ ∧ IsZeroEqSolutionOn c (Icc (-(galerkinTime c u₀)) (galerkinTime c u₀)) u := by
  let T : ℝ := galerkinTime c u₀
  have hT : 0 ≤ T := (galerkinTime_pos c u₀).le
  obtain ⟨u_pos, hu_pos0, hu_pos⟩ := exists_local_isZeroEqSolutionOn_Icc c u₀
  obtain ⟨u_neg_r, hu_neg0, hu_neg_r⟩ := exists_local_isZeroEqSolutionOn_Icc (-c) u₀
  rw [galerkinTime_neg] at hu_neg_r
  have hmap : MapsTo (fun τ : ℝ ↦ 0 - τ) (Icc (-T) 0) (Icc 0 T) := fun τ hτ ↦
    ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hu_neg : IsZeroEqSolutionOn c (Icc (-T) 0) (fun τ ↦ u_neg_r (0 - τ)) := by
    have hrev := IsStrongSolutionOn.reflect
      (isZeroEqSolutionOn_iff_isStrongSolutionOn.1 hu_neg_r) 0 hmap
    rw [neg_zero, neg_neg] at hrev
    exact isZeroEqSolutionOn_iff_isStrongSolutionOn.2 hrev
  refine ⟨fun t ↦ if t ≤ 0 then u_neg_r (0 - t) else u_pos t, ?_, ?_⟩
  · simp only [le_rfl, ↓reduceIte, sub_zero, hu_neg0]
  · exact isZeroEqSolutionOn_glue_Icc (by linarith) hT hu_neg hu_pos (by simp [hu_pos0, hu_neg0])

/-- Time-translation invariance of `IsZeroEqSolutionOn`. -/
theorem isZeroEqSolutionOn_shift {c : ℝ} {J J' : Set ℝ}
    {u : ℝ → PeriodicSobolev 1 1 3} (hu : IsZeroEqSolutionOn c J u) (t₀ : ℝ)
    (hmap : Set.MapsTo (fun t ↦ t + t₀) J' J) :
    IsZeroEqSolutionOn c J' (fun t ↦ u (t + t₀)) :=
  isZeroEqSolutionOn_iff_isStrongSolutionOn.2
    (IsStrongSolutionOn.shift (isZeroEqSolutionOn_iff_isStrongSolutionOn.1 hu) t₀ hmap)

/-- Gluing a solution `u` on `[0, T)` with a solution `v` on `[t₁, T']` (`t₁ ∈ [0, T)`,
`t₁ < T'`, `v t₁ = u t₁`) yields a solution `w` on `[0, T')` agreeing with `u` on
`[0, min T T')`. -/
theorem isZeroEqSolutionOn_glue_Ico {c T T' t₁ : ℝ} {u v : ℝ → PeriodicSobolev 1 1 3}
    (hu : IsZeroEqSolutionOn c (Ico 0 T) u) (ht₁ : t₁ ∈ Ico 0 T)
    (hv : IsZeroEqSolutionOn c (Icc t₁ T') v) (ht₁' : t₁ < T') (hmatch : v t₁ = u t₁) :
    IsZeroEqSolutionOn c (Ico 0 T') (fun t ↦ if t ≤ t₁ then u t else v t) ∧
      ∀ t ∈ Ico 0 (min T T'), (if t ≤ t₁ then u t else v t) = u t := by
  let w : ℝ → PeriodicSobolev 1 1 3 := fun t ↦ if t ≤ t₁ then u t else v t
  have hlocal : ∀ t ∈ Ico 0 T',
      ContinuousWithinAt w (Ico 0 T') t ∧
        HasDerivWithinAt (fun τ ↦ PeriodicSobolev.toLower (by omega : 2 ≤ 3) (w τ))
          (zeroEqRhs c (w t)) (Ico 0 T') t := fun t ht ↦ by
    let b : ℝ := (max t t₁ + T') / 2
    have hmax_lt : max t t₁ < T' := max_lt ht.2 ht₁'
    have htb : t < b := (le_max_left t t₁).trans_lt (by dsimp only [b]; linarith)
    have hw_b : IsZeroEqSolutionOn c (Icc 0 b) w := isZeroEqSolutionOn_glue_Icc ht₁.1
      ((le_max_right t t₁).trans (by dsimp only [b]; linarith))
      (isZeroEqSolutionOn_mono (Set.Icc_subset_Ico_right ht₁.2) hu)
      (isZeroEqSolutionOn_mono (Icc_subset_Icc_right (by dsimp only [b]; linarith)) hv) hmatch
    have hmem : Icc 0 b ∈ 𝓝[Ico 0 T'] t :=
      mem_nhdsWithin.2 ⟨Iio b, isOpen_Iio, htb, fun τ ⟨hτb, hτ⟩ ↦ ⟨hτ.1, hτb.le⟩⟩
    exact ⟨((isZeroEqSolutionOn_iff c _ _).1 hw_b |>.1 t ⟨ht.1, htb.le⟩).mono_of_mem_nhdsWithin
        hmem,
      (hasDerivWithinAt_zeroEqRhs_of_isZeroEqSolutionOn
        hw_b ⟨ht.1, htb.le⟩).mono_of_mem_nhdsWithin hmem⟩
  have hw_cont : ContinuousOn w (Ico 0 T') := fun t ht ↦ (hlocal t ht).1
  refine ⟨?_, fun t ht ↦ ?_⟩
  · rw [isZeroEqSolutionOn_iff]
    exact ⟨hw_cont, fun τ ↦ zeroEqRhs c (w τ), (continuous_zeroEqRhs c).comp_continuousOn hw_cont,
      fun t ht ↦ (hlocal t ht).2, fun t _ ↦ by rw [helmholtzL_zeroEqRhs, neg_add_cancel_comm]⟩
  · by_cases hle : t ≤ t₁
    · exact ite_eq_left hle
    · rw [ite_eq_right hle]
      have hsub1 : Ico t₁ (min T T') ⊆ Ico 0 T := fun τ hτ ↦
        ⟨ht₁.1.trans hτ.1, hτ.2.trans_le (min_le_left _ _)⟩
      have hsub2 : Ico t₁ (min T T') ⊆ Icc t₁ T' := fun τ hτ ↦
        ⟨hτ.1, hτ.2.le.trans (min_le_right _ _)⟩
      exact eq_on_of_isStrongSolutionOn_eq_at
        (isZeroEqSolutionOn_iff_isStrongSolutionOn.1 (isZeroEqSolutionOn_mono hsub2 hv))
        (isZeroEqSolutionOn_iff_isStrongSolutionOn.1 (isZeroEqSolutionOn_mono hsub1 hu))
        (convex_Ico t₁ (min T T')) ⟨le_rfl, lt_min ht₁.2 ht₁'⟩ hmatch t
        ⟨not_le.1 hle |>.le, ht.2⟩

/-- Continuation theorem: any strong $H^3(\mathbb{S})$ solution `u` of `(2.2.1)` on `[0, T)`
bounded in $H^3$ by `B` extends strictly past `T` to `[0, T + δ)` with
`δ = uniformGalerkinTime c B / 2`. -/
theorem exists_extend_isZeroEqSolutionOn_of_bdd {c T B : ℝ} (hT : 0 < T) (hB : 0 ≤ B)
    {u : ℝ → PeriodicSobolev 1 1 3} (hu : IsZeroEqSolutionOn c (Ico 0 T) u)
    (hbdd : ∀ t ∈ Ico 0 T, ‖u t‖ ≤ B) :
    ∃ δ > 0, ∃ u_ext : ℝ → PeriodicSobolev 1 1 3,
      IsZeroEqSolutionOn c (Ico 0 (T + δ)) u_ext ∧ ∀ t ∈ Ico 0 T, u_ext t = u t := by
  let τ : ℝ := uniformGalerkinTime c B
  let δ : ℝ := τ / 2
  have hδ : 0 < δ := half_pos (uniformGalerkinTime_pos c hB)
  let t₁ : ℝ := max 0 (T - δ)
  have ht₁_mem : t₁ ∈ Ico 0 T := ⟨le_max_left _ _, max_lt hT (sub_lt_self T hδ)⟩
  obtain ⟨v₀, hv₀_0, hv₀⟩ := exists_local_isZeroEqSolutionOn_Icc_of_norm_le hB (hbdd t₁ ht₁_mem)
  have ht₁_ge : T - δ ≤ t₁ := le_max_right 0 (T - δ)
  have hmap : MapsTo (fun t ↦ t + (-t₁)) (Icc t₁ (T + δ)) (Icc 0 τ) := fun t ht ↦
    ⟨by linarith [ht.1], by dsimp only [δ] at ht ht₁_ge; linarith [ht.2, ht₁_ge]⟩
  obtain ⟨hw, heq⟩ := isZeroEqSolutionOn_glue_Ico hu ht₁_mem
    (isZeroEqSolutionOn_shift hv₀ (-t₁) hmap)
    (lt_add_of_lt_of_pos ht₁_mem.2 hδ) (by simp only [add_neg_cancel, hv₀_0])
  rw [min_eq_left (by linarith : T ≤ T + δ)] at heq
  exact ⟨δ, hδ, _, hw, heq⟩

end LocalWellPosednessAndContinuation

end Papers.arxiv_2202_07110
