/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE. -/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Colonius, Alexandre Santana, Juliana
   Setti, "Controllability of periodic linear systems, the Poincare sphere, and quasi-affine
   systems", arXiv:2212.05308, https://arxiv.org/abs/2212.05308, DOI:
   https://doi.org/10.1007/s00498-023-00369-y. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2212_05308.ControlSet

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Instances.AddCircle.Real
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Section 6 Scalar Examples: The 1D Dichotomy and Example 6.1

Formalizes the scalar (`d = 1`) corollary of `Theorem 4.6` (`main.tex:1759-1765`) and
`Example 6.1` (`main.tex:1767-1892`) from Colonius, Santana, and Setti (`arXiv:2212.05308v1`)
under standard Lean axioms, including formal disproofs and sharp repairs of the two
compiled-source discrepancies at `main.tex:1865` and `main.tex:1874`. -/

public section

namespace Papers.arxiv_2212_05308

open Filter Function MeasureTheory Module Module.End Polynomial Set Topology
open scoped ENNReal InnerProductSpace Topology

/-! ### 1. Scalar (`d = 1`) corollary of Theorem 4.6 -/

section ScalarCorollary
local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)
private lemma submodule_eq_top_of_ne_bot_euc1 {W : Submodule ℝ (Euc 1)} (hW : W ≠ ⊥) : W = ⊤ := by
  have hle := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1) ▸ Submodule.finrank_le W
  have hpos : 0 < Module.finrank ℝ W := Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hW)
  exact Submodule.eq_top_of_finrank_eq (by rw [finrank_euclideanSpace_fin]; omega)
private lemma monodromyAt_euc1_eq_smul (A : ℝ → Euc 1 →L[ℝ] Euc 1)
    (hA : LocallyIntegrable A volume) {T : ℝ} (hAper : Function.Periodic A T) (τ : AddCircle T) :
    ∃ μ : ℝ, μ ≠ 0 ∧ ∀ x : Euc 1, monodromyAt A hA T hAper τ x = μ • x := by
  let e₀ : Euc 1 := EuclideanSpace.single 0 1; let μ : ℝ := (monodromyAt A hA T hAper τ e₀) 0
  have he₀ : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congrArg (fun v : Euc 1 ↦ v 0) h
  have hμ : μ ≠ 0 := fun h0 ↦
    he₀ ((monodromyAt A hA T hAper τ).injective (by ext i; fin_cases i; simpa [μ] using h0))
  refine ⟨μ, hμ, fun x ↦ ?_⟩
  have hs (v : Euc 1) : v = (v 0) • e₀ := by ext i; fin_cases i; simp [e₀]
  conv_lhs => rw [hs x]
  rw [map_smul, hs (monodromyAt A hA T hAper τ e₀), smul_smul, mul_comm, ← smul_smul, ← hs x]
/-- On `EuclideanSpace ℝ (Fin 1)`, `monodromyAt A hA T hAper 0` acts as a nonzero scalar `μ` and
`floquetExponents A hA T hAper` is the singleton `{Real.log |μ| / T}`. -/
theorem scalar_floquetExponents_eq_singleton (A : ℝ → Euc 1 →L[ℝ] Euc 1)
    (hA : LocallyIntegrable A volume) {T : ℝ} (hAper : Function.Periodic A T) :
    ∃ μ : ℝ, μ ≠ 0 ∧ (∀ x : Euc 1, monodromyAt A hA T hAper 0 x = μ • x) ∧
      floquetMultipliers A hA T hAper = {|μ|} ∧
      floquetExponents A hA T hAper = {Real.log |μ| / T} := by
  obtain ⟨μ, hμ, hact⟩ := monodromyAt_euc1_eq_smul A hA hAper 0
  let b := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
  have hcp : (monodromyAt A hA T hAper 0 : Module.End ℝ (Euc 1)).charpoly = X - C μ := by
    rw [← LinearMap.charpoly_toMatrix _ b, show LinearMap.toMatrix b b
        (monodromyAt A hA T hAper 0 : Module.End ℝ (Euc 1)) = Matrix.diagonal (fun _ ↦ μ) by
      ext i j; fin_cases i; fin_cases j; simp [b, LinearMap.toMatrix_apply, hact],
      Matrix.charpoly_diagonal, Fin.prod_univ_one]
  have hmult : floquetMultipliers A hA T hAper = {|μ|} := by
    ext r; rw [mem_floquetMultipliers_iff, Finset.mem_singleton, hcp]
    refine ⟨fun ⟨z, hz, hr⟩ ↦ ?_, fun h ↦ h ▸ ⟨(μ : ℂ), by simp, by simp [Complex.norm_real]⟩⟩
    rw [map_sub, aeval_X, aeval_C, sub_eq_zero] at hz
    rw [← hr, hz, Complex.coe_algebraMap, Complex.norm_real, Real.norm_eq_abs]
  exact ⟨μ, hμ, hact, hmult, by rw [floquetExponents_def, hmult, Finset.image_singleton]⟩
private lemma scalar_fiber_dichotomy (A : ℝ → Euc 1 →L[ℝ] Euc 1)
    (hA : LocallyIntegrable A volume) {T : ℝ} [Fact (0 < T)] (hAper : Function.Periodic A T)
    {lam : ℝ} (hlam : floquetExponents A hA T hAper = {lam}) (τ : AddCircle T) :
    (lam < 0 → stableFiber A hA T hAper τ = ⊤ ∧ centerFiber A hA T hAper τ = ⊥ ∧
      unstableFiber A hA T hAper τ = ⊥) ∧
    (0 < lam → unstableFiber A hA T hAper τ = ⊤ ∧ centerFiber A hA T hAper τ = ⊥ ∧
      stableFiber A hA T hAper τ = ⊥) ∧
    (lam = 0 → centerFiber A hA T hAper τ = ⊤ ∧ stableFiber A hA T hAper τ = ⊥ ∧
      unstableFiber A hA T hAper τ = ⊥) := by
  have hsp : floquetSpace A hA T hAper lam τ = ⊤ :=
    submodule_eq_top_of_ne_bot_euc1 ((floquetSpace_ne_bot_iff lam τ).mpr (by rw [hlam]; simp))
  refine ⟨fun hneg ↦ ?_, fun hpos ↦ ?_, fun hzero ↦ ?_⟩
  · have hst : stableFiber A hA T hAper τ = ⊤ := eq_top_iff.mpr (hsp ▸ by
      rw [stableFiber_eq_iSup_floquetSpace, hlam]
      exact le_iSup₂_of_le lam (Finset.mem_singleton_self lam) (le_iSup_of_le hneg le_rfl))
    have hcu :=
      (hst ▸ isCompl_stable_centerUnstable_fiber A hA T hAper τ).disjoint.eq_bot_of_ge le_top
    rw [← centerFiber_sup_unstableFiber, sup_eq_bot_iff] at hcu; exact ⟨hst, hcu.1, hcu.2⟩
  · have hun : unstableFiber A hA T hAper τ = ⊤ := eq_top_iff.mpr (hsp ▸ by
      rw [unstableFiber_eq_iSup_floquetSpace, hlam]
      exact le_iSup₂_of_le lam (Finset.mem_singleton_self lam) (le_iSup_of_le hpos le_rfl))
    have hcs :=
      (hun ▸ isCompl_centerStable_unstable_fiber A hA T hAper τ).symm.disjoint.eq_bot_of_ge le_top
    rw [← stableFiber_sup_centerFiber, sup_eq_bot_iff] at hcs; exact ⟨hun, hcs.2, hcs.1⟩
  · have hce : centerFiber A hA T hAper τ = ⊤ := by
      rw [centerFiber_eq_floquetSpace_zero, ← hzero, hsp]
    exact ⟨hce, ((by rw [← centerFiber_sup_unstableFiber, hce, top_sup_eq] :
        centerUnstableFiber A hA T hAper τ = ⊤) ▸ isCompl_stable_centerUnstable_fiber
        A hA T hAper τ).symm.disjoint.eq_bot_of_ge le_top,
      ((by rw [← stableFiber_sup_centerFiber, hce, sup_top_eq] :
        centerStableFiber A hA T hAper τ = ⊤) ▸ isCompl_centerStable_unstable_fiber
        A hA T hAper τ).disjoint.eq_bot_of_ge le_top⟩
private lemma shift_reachable_nat {m : ℕ} {T : ℝ} [Fact (0 < T)] {A : ℝ → Euc 1 →L[ℝ] Euc 1}
    {B : ℝ → Euc m →L[ℝ] Euc 1} {U : Set (Euc m)} (hA : LocallyIntegrable A volume)
    (hB : MemLp B ⊤ volume) (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU₀ : (0 : Euc m) ∈ U) {y : Euc 1} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hy : y ∈ reachableSet A B U t₀ 0 0) : ∀ n : ℕ, y ∈ reachableSet A B U (t₀ + (n : ℝ) * T) 0 0
  | 0 => by simpa using hy
  | k + 1 => (show t₀ + ((k + 1 : ℕ) : ℝ) * T = (t₀ + (k : ℝ) * T) + T by push_cast; ring) ▸
      reachableSet_subset_add_period_zero hA hB hAper hBper (Fact.out : 0 < T).le hU₀
        (add_nonneg ht₀ (mul_nonneg k.cast_nonneg (Fact.out : 0 < T).le))
        (shift_reachable_nat hA hB hAper hBper hU₀ ht₀ hy k)

private lemma interior_closure_fiberwise_eq_core {m : ℕ} {T : ℝ} [Fact (0 < T)]
    {A : ℝ → Euc 1 →L[ℝ] Euc 1} {B : ℝ → Euc m →L[ℝ] Euc 1} {U : Set (Euc m)}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume)
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU_bdd : Bornology.IsBounded U) (hU_conv : Convex ℝ U) (hU_0 : (0 : Euc m) ∈ interior U)
    (hctrl : IsUnconstrainedControllable A B) (hfib : ∀ τ, stableFiber A hA T hAper τ = ⊤) :
    interior (closure (autonomizedReachableFrom A B U T (0, 0))) ⊆
      stableCoreBundle A B U hA T hAper := by
  have hT : 0 < T := Fact.out; rintro ⟨τ, x⟩ hx
  rw [mem_stableCoreBundle_iff, mem_stableCoreSlice_iff]; refine ⟨?_, hfib τ ▸ Submodule.mem_top⟩
  have hconv := convex_reachablePeriodUnion_zero hA hB hAper hBper hT.le
    (phaseRep_mem_Ico T τ).1 hU_conv (interior_subset hU_0)
  rw [← hconv.interior_closure_eq_interior_of_nonempty_interior
    ⟨0, (mem_stableCoreSlice_iff.mp (zero_mem_stableCoreSlice hA hB hAper hBper hU_0 hctrl τ)).1⟩]
  refine interior_mono (fun y hy ↦ ?_)
    (preimage_interior_subset_interior_preimage (continuous_const.prodMk continuous_id) hx)
  rw [mem_preimage] at hy; rw [Metric.mem_closure_iff]; intro ε hε; let s : ℝ := phaseRep T τ + T
  have hs_mem : s ∈ Ico T (2 * T) :=
    ⟨by linarith [(phaseRep_mem_Ico T τ).1], by linarith [(phaseRep_mem_Ico T τ).2]⟩
  obtain ⟨K_p0, hKp0⟩ := (isCompact_Icc.prod isCompact_Icc (s := Icc (0 : ℝ) (3 * T))
    (t := Icc (0 : ℝ) (3 * T))).exists_bound_of_continuousOn
    (ODE.continuous_l1LinearPropagator hA).continuousOn
  let K_p := max K_p0 1; let R_B := ‖hB.toLp B‖; have hKp_pos : 0 < K_p := by positivity
  have hRB_ae : ∀ᵐ t ∂volume, ‖B t‖ ≤ R_B := by
    filter_upwards [hB.coeFn_toLp,
      ae_le_eLpNormEssSup (f := (hB.toLp B : ℝ → Euc m →L[ℝ] Euc 1))] with t h1 h2
    rw [← h1, show R_B = ‖hB.toLp B‖ from rfl, Lp.norm_def,
      ← ENNReal.toReal_ofReal (norm_nonneg ((hB.toLp B : ℝ → Euc m →L[ℝ] Euc 1) t)), ofReal_norm]
    exact ENNReal.toReal_mono (Lp.memLp (hB.toLp B)).eLpNorm_ne_top
      (eLpNorm_exponent_top (Lp.memLp (hB.toLp B)).aestronglyMeasurable ▸ h2)
  obtain ⟨R_U0, hRU0⟩ := isBounded_iff_forall_norm_le.mp hU_bdd
  let R_U := max R_U0 1; let M_prop := K_p * (R_B + 1) * R_U
  have hMp_pos : 0 < M_prop := by positivity
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.mp ((ODE.continuous_l1LinearPropagator_right
    hA s).continuousAt (x := s)) (ε / (3 * (‖y‖ + 1))) (div_pos hε (by positivity))
  let δ := min (T / 2) (min δ₁ (ε / (3 * M_prop)))
  have hδ_pos : 0 < δ := lt_min (half_pos hT) (lt_min hδ₁ (div_pos hε (by positivity)))
  obtain ⟨⟨σ', y'⟩, ⟨⟨s', hs', hσ'_eq⟩, hy'_ball⟩, hp'_reach⟩ := mem_closure_iff.mp hy
    ((((↑) : ℝ → AddCircle T) '' Ioo (s - δ) (s + δ)) ×ˢ Metric.ball y (min 1 (ε / (3 * K_p))))
    ((QuotientAddGroup.isOpenQuotientMap_mk.isOpenMap _ isOpen_Ioo).prod Metric.isOpen_ball)
    ⟨⟨s, ⟨by linarith, by linarith⟩, by simp [s]⟩,
      Metric.mem_ball_self (lt_min zero_lt_one (div_pos hε (by positivity)))⟩
  have hss' : |s' - s| < δ := abs_lt.mpr ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
  have hs'_Ioo : s' ∈ Ioo (T / 2) (5 * T / 2) :=
    have : δ ≤ T / 2 := min_le_left _ _
    ⟨by linarith [hs'.1, hs_mem.1], by linarith [hs'.2, hs_mem.2]⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy'_ball
  have hy'_norm : ‖y'‖ ≤ ‖y‖ + 1 := by
    linarith [abs_le.mp (abs_norm_sub_norm_le y' y), hy'_ball.trans_le (min_le_left _ _)]
  rcases mem_reachablePeriodUnion_iff.mp (mem_autonomizedReachableFrom_zero_iff.mp hp'_reach)
    with ⟨k, hk_reach⟩
  have hk_add : y' ∈ reachableSet A B U (((k + 3 : ℕ) : ℝ) * T + phaseRep T σ') 0 0 :=
    (show (((k + 3 : ℕ) : ℝ) * T + phaseRep T σ') =
      ((k : ℝ) * T + phaseRep T σ') + ((3 : ℕ) : ℝ) * T by push_cast; ring) ▸
      shift_reachable_nat hA hB hAper hBper (interior_subset hU_0)
        (add_nonneg (by positivity) (phaseRep_mem_Ico T σ').1) hk_reach 3
  obtain ⟨m, hm_eq⟩ := coe_eq_iff_exists_int_mul_period.mp hσ'_eq
  have hm_le : m ≤ 2 := by_contra fun h ↦ by
    have : (3 : ℝ) ≤ m := by exact_mod_cast (by omega : (3 : ℤ) ≤ m)
    nlinarith [(phaseRep_mem_Ico T σ').1, hs'_Ioo.2]
  have hm_ge : -1 ≤ m := by_contra fun h ↦ by
    have : (m : ℝ) ≤ -2 := by exact_mod_cast (by omega : m ≤ (-2 : ℤ))
    nlinarith [(phaseRep_mem_Ico T σ').2, hs'_Ioo.1]
  lift (k : ℤ) + 3 - m to ℕ using by omega with k' hk'
  rw [show (((k + 3 : ℕ) : ℝ) * T + phaseRep T σ') = (k' : ℝ) * T + s' by
    have hk'R : ((k' : ℤ) : ℝ) = (((k : ℤ) + 3 - m : ℤ) : ℝ) := congrArg Int.cast hk'
    push_cast at hk'R; rw [hk'R, hm_eq]; push_cast; ring] at hk_add
  rcases mem_reachableSet_iff.mp hk_add with ⟨u, hu, hy'_eq⟩
  let t' := (k' : ℝ) * T + s'; let t := (k' : ℝ) * T + s
  let I_int := ∫ r in s'..s, ODE.l1LinearPropagator A s r (B r (u (r + (k' : ℝ) * T)))
  refine ⟨controlTrajectory A B 0 0 u t, mem_reachablePeriodUnion_iff.mpr ⟨k' + 1,
    mem_reachableSet_iff.mpr ⟨u, hu, by rw [show ((k' + 1 : ℕ) : ℝ) * T + phaseRep T τ = t by
      dsimp only [t, s]; push_cast; ring]⟩⟩, ?_⟩
  have hcomp := controlTrajectory_comp hA
    (locallyIntegrable_clm_apply hB (mem_admissibleControls_iff.mp hu).1) 0 t' 0 t
  rw [hy'_eq, controlTrajectory_eq_propagator_add_integral] at hcomp
  have hprop_eq : ODE.l1LinearPropagator A t t' = ODE.l1LinearPropagator A s s' := by
    simpa only [t, t', Int.cast_natCast, add_comm ((k' : ℝ) * T)] using
      ODE.l1LinearPropagator_add_int_mul hA hAper (k' : ℤ) s s'
  have hint_eq : (∫ r in t'..t, ODE.l1LinearPropagator A t r (B r (u r))) = I_int := by
    dsimp only [t, t', I_int]; rw [add_comm ((k' : ℝ) * T) s', add_comm ((k' : ℝ) * T) s,
      ← intervalIntegral.integral_comp_add_right
        (fun r ↦ ODE.l1LinearPropagator A (s + (k' : ℝ) * T) r (B r (u r))) ((k' : ℝ) * T)]
    exact intervalIntegral.integral_congr fun r _ ↦ by
      have hp := ODE.l1LinearPropagator_add_int_mul hA hAper (k' : ℤ) s r
      simp only [Int.cast_natCast] at hp; rw [hp, hBper.nat_mul k' r]
  have hae_int : ∀ᵐ r ∂volume, r ∈ Set.uIoc s' s →
      ‖ODE.l1LinearPropagator A s r (B r (u (r + (k' : ℝ) * T)))‖ ≤ M_prop := by
    filter_upwards [hRB_ae, (mem_admissibleControls_iff.mp
      (shift_mem_admissibleControls hu ((k' : ℝ) * T))).2] with r hBr hur hr_mem
    have hnp : ‖ODE.l1LinearPropagator A s r‖ ≤ K_p := (hKp0 (s, r)
      ⟨⟨by linarith [hs_mem.1], by linarith [hs_mem.2]⟩, Set.uIcc_subset_Icc
        ⟨by linarith [hs'_Ioo.1], by linarith [hs'_Ioo.2]⟩
        ⟨by linarith [hs_mem.1], by linarith [hs_mem.2]⟩ (uIoc_subset_uIcc hr_mem)⟩).trans
      (le_max_left K_p0 1)
    exact ((ODE.l1LinearPropagator A s r).le_opNorm _).trans (by
      simpa [M_prop, mul_assoc] using mul_le_mul hnp (((B r).le_opNorm _).trans (mul_le_mul
        (hBr.trans (le_add_of_nonneg_right zero_le_one)) ((hRU0 _ hur).trans (le_max_left R_U0 1))
        (norm_nonneg _) (by positivity))) (norm_nonneg _) hKp_pos.le)
  have hterm_int : ‖I_int‖ < ε / 3 := (intervalIntegral.norm_integral_le_of_norm_le_const_ae
    hae_int).trans_lt ((mul_lt_mul_of_pos_left (abs_sub_comm s s' ▸ hss') hMp_pos).trans_le
      ((mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _))
        hMp_pos.le).trans_eq (by field_simp [hMp_pos.ne'])))
  have hterm_prop : ‖(ODE.l1LinearPropagator A s s' - 1) y'‖ < ε / 3 := by
    have hb := hball₁ ((Real.dist_eq s' s).symm ▸ hss'.trans_le
      ((min_le_right _ _).trans (min_le_left _ _)))
    rw [ODE.l1LinearPropagator_self, dist_eq_norm] at hb
    exact (((ODE.l1LinearPropagator A s s' - 1).le_opNorm y').trans (mul_le_mul_of_nonneg_left
      hy'_norm (norm_nonneg _))).trans_lt ((mul_lt_mul_of_pos_right hb (by positivity)).trans_eq
        (by field_simp))
  have hterm_y : ‖y' - y‖ < ε / 3 := hy'_ball.trans_le ((min_le_right _ _).trans
    (div_le_div_of_nonneg_left hε.le (by positivity) (by linarith [le_max_right K_p0 1])))
  rw [dist_eq_norm, norm_sub_rev, show controlTrajectory A B 0 0 u t - y =
      (ODE.l1LinearPropagator A s s' - 1) y' + I_int + (y' - y) by
    rw [← hcomp, hprop_eq, hint_eq, sub_apply, one_apply_eq_self]; abel]
  linarith [norm_add_le ((ODE.l1LinearPropagator A s s' - 1) y' + I_int) (y' - y),
    norm_add_le ((ODE.l1LinearPropagator A s s' - 1) y') I_int]

private lemma univ_eq_controllableTo_of_centerStable_top {m : ℕ} {T : ℝ} [Fact (0 < T)]
    {A : ℝ → Euc 1 →L[ℝ] Euc 1} {B : ℝ → Euc m →L[ℝ] Euc 1} {U : Set (Euc m)}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume)
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU_conv : Convex ℝ U) (hU_0 : (0 : Euc m) ∈ interior U)
    (hctrl : IsUnconstrainedControllable A B) (hcs : ∀ τ, centerStableFiber A hA T hAper τ = ⊤) :
    autonomizedControllableTo A B U T (0, 0) = Set.univ := by
  rw [autonomizedControllableTo_zero_eq_controllablePeriodUnion
    hA hAper hBper (interior_subset hU_0)]
  ext ⟨τ, x⟩; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  obtain ⟨h1, h2⟩ := centerStableFiber_subset_controllablePeriodUnion hA hB hAper hBper
    (phaseRep_mem_Icc T τ) hU_conv hU_0 hctrl
  rw [coe_phaseRep] at h1; exact interior_subset (h2 (h1 (hcs τ ▸ Submodule.mem_top)))

/-- Scalar (`d = 1`) trichotomy corollary of `autonomizedControlSet_characterization` (`main.tex`,
lines 1759–1765). -/
theorem scalar_controlSet_trichotomy {m : ℕ} (A : ℝ → Euc 1 →L[ℝ] Euc 1)
    (B : ℝ → Euc m →L[ℝ] Euc 1) (U : Set (Euc m)) (hA : LocallyIntegrable A volume)
    (hB : MemLp B ⊤ volume) {T : ℝ} [Fact (0 < T)] (hAper : Function.Periodic A T)
    (hBper : Function.Periodic B T) (hU_bdd : Bornology.IsBounded U) (hU_conv : Convex ℝ U)
    (hU_0 : (0 : Euc m) ∈ interior U) (hctrl : IsUnconstrainedControllable A B) :
    ∃ lam : ℝ, floquetExponents A hA T hAper = {lam} ∧ ((lam < 0 → (∀ τ,
        stableFiber A hA T hAper τ = ⊤ ∧ centerFiber A hA T hAper τ = ⊥ ∧
        unstableFiber A hA T hAper τ = ⊥) ∧
        autonomizedControlSet A B U T = closure (autonomizedReachableFrom A B U T (0, 0)) ∧
        interior (autonomizedControlSet A B U T) ⊆ stableCoreBundle A B U hA T hAper ∧
        Bornology.IsBounded (autonomizedControlSet A B U T)) ∧ (0 < lam → (∀ τ,
        unstableFiber A hA T hAper τ = ⊤ ∧ centerFiber A hA T hAper τ = ⊥ ∧
        stableFiber A hA T hAper τ = ⊥) ∧ autonomizedReachableFrom A B U T (0, 0) = Set.univ ∧
        autonomizedControlSet A B U T = autonomizedControllableTo A B U T (0, 0) ∧
        interior (autonomizedControlSet A B U T) ⊆ unstableCoreBundle A B U hA T hAper ∧
        Bornology.IsBounded (autonomizedControlSet A B U T)) ∧ (lam = 0 → (∀ τ,
        centerFiber A hA T hAper τ = ⊤ ∧ stableFiber A hA T hAper τ = ⊥ ∧
        unstableFiber A hA T hAper τ = ⊥) ∧
        autonomizedControlSet A B U T = centerBundle A hA T hAper ∧
        centerBundle A hA T hAper = Set.univ ∧
        ¬ Bornology.IsBounded (autonomizedControlSet A B U T))) := by
  obtain ⟨μ, _, _, _, hlam⟩ := scalar_floquetExponents_eq_singleton A hA hAper
  let lam := Real.log |μ| / T
  have hbdd_iff := isBounded_autonomizedControlSet_iff_centerFiber_eq_bot
    hA hB hAper hBper hU_bdd hU_conv hU_0 hctrl
  refine ⟨lam, hlam, fun hneg ↦ ?_, fun hpos ↦ ?_, fun hzero ↦ ?_⟩
  · have hfib := fun τ ↦ (scalar_fiber_dichotomy A hA hAper hlam τ).1 hneg
    have hD_eq : autonomizedControlSet A B U T =
        closure (autonomizedReachableFrom A B U T (0, 0)) := by
      rw [autonomizedControlSet_def, univ_eq_controllableTo_of_centerStable_top hA hB hAper hBper
        hU_conv hU_0 hctrl fun τ ↦ by rw [← stableFiber_sup_centerFiber, (hfib τ).1,
          (hfib τ).2.1, top_sup_eq], Set.inter_univ]
    exact ⟨hfib, hD_eq, hD_eq ▸ interior_closure_fiberwise_eq_core hA hB hAper hBper hU_bdd
        hU_conv hU_0 hctrl (fun τ ↦ (hfib τ).1), hbdd_iff.mpr (hfib 0).2.1⟩
  · have hfib := fun τ ↦ (scalar_fiber_dichotomy A hA hAper hlam τ).2.1 hpos
    have hR_univ : autonomizedReachableFrom A B U T (0, 0) = Set.univ := by
      rw [autonomizedReachableFrom_zero_eq]; ext ⟨τ, x⟩
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      obtain ⟨h1, h2⟩ := centerUnstableFiber_subset_reachablePeriodUnion hA hB hAper hBper
        (phaseRep_mem_Ico T τ) hU_conv hU_0 hctrl
      rw [coe_phaseRep] at h1; exact interior_subset (h2 (h1 (by
        rw [← centerFiber_sup_unstableFiber, (hfib τ).2.1, (hfib τ).1, bot_sup_eq]; trivial)))
    have hD_eq : autonomizedControlSet A B U T = autonomizedControllableTo A B U T (0, 0) := by
      rw [autonomizedControlSet_def, hR_univ, closure_univ, Set.univ_inter]
    refine ⟨hfib, hR_univ, hD_eq, fun ⟨τ, x⟩ hx ↦ ?_, hbdd_iff.mpr (hfib 0).2.1⟩
    have hx_int : x ∈ interior (controllablePeriodUnion A B U T (phaseRep T τ) 0) :=
      (by ext y; rw [mem_preimage, autonomizedControllableTo_zero_eq_controllablePeriodUnion
          hA hAper hBper (interior_subset hU_0), Set.mem_ofPred_eq] :
        (fun y ↦ (τ, y)) ⁻¹' autonomizedControllableTo A B U T (0, 0) =
          controllablePeriodUnion A B U T (phaseRep T τ) 0) ▸
        preimage_interior_subset_interior_preimage (continuous_const.prodMk continuous_id)
          (hD_eq ▸ hx)
    rw [interior_controllablePeriodUnion_eq_centerStable_add_unstableCoreSlice
      hA hB hAper hBper hU_conv hU_0 hctrl τ, show centerStableFiber A hA T hAper τ = ⊥ by
        rw [← stableFiber_sup_centerFiber, (hfib τ).2.2, (hfib τ).2.1, bot_sup_eq],
      Submodule.bot_coe, Set.singleton_add,
      show (fun z : Euc 1 ↦ 0 + z) = id from funext zero_add, Set.image_id] at hx_int
    exact mem_unstableCoreBundle_iff.mpr hx_int
  · have hlam0 : floquetExponents A hA T hAper = {0} := by
      change floquetExponents A hA T hAper = {lam} at hlam; rwa [hzero] at hlam
    have hfib := fun τ ↦ (scalar_fiber_dichotomy A hA hAper hlam0 τ).2.2 rfl
    have hE0_univ : centerBundle A hA T hAper = Set.univ := Set.eq_univ_of_forall fun ⟨τ, _⟩ ↦
      mem_centerBundle_iff.mpr ((hfib τ).1 ▸ Submodule.mem_top)
    obtain ⟨_, _, _, hs1, _, _, hbdd⟩ :=
      autonomizedControlSet_characterization hA hB hAper hBper hU_bdd hU_conv hU_0 hctrl
    have hE0_sub : centerBundle A hA T hAper ⊆ interior (autonomizedControlSet A B U T) :=
      fun ⟨τ, x⟩ hx ↦ hs1 (mem_fiberwiseAdd_iff.mpr ⟨x, 0, mem_fiberwiseAdd_iff.mpr ⟨0, x,
        mem_fiberwiseImage_iff.mpr ⟨0, mem_stableCoreBundle_iff.mpr
          (zero_mem_stableCoreSlice hA hB hAper hBper hU_0 hctrl τ), map_zero _⟩,
        hx, zero_add x⟩, mem_fiberwiseImage_iff.mpr ⟨0, mem_unstableCoreBundle_iff.mpr
          (zero_mem_unstableCoreSlice hA hB hAper hBper hU_0 hctrl τ), map_zero _⟩, add_zero x⟩)
    exact ⟨hfib, Set.Subset.antisymm (hE0_univ ▸ Set.subset_univ _)
      (hE0_sub.trans interior_subset), hE0_univ, fun hdb ↦
      (hbdd.mpr ⟨(0, EuclideanSpace.single 0 (1 : ℝ)), hE0_univ ▸ Set.mem_univ _, fun h0 ↦ by
        simpa using congrArg (fun v : Euc 1 ↦ v 0) h0⟩) (hdb.subset interior_subset)⟩

end ScalarCorollary

/-! ### 2. Example 6.1: `2`-periodic piecewise-constant scalar system -/

section Example61
local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)
/-- Embedding of `ℝ` into `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def euc1 (r : ℝ) : Euc 1 := EuclideanSpace.single 0 r
theorem euc1_def (r : ℝ) : euc1 r = EuclideanSpace.single 0 r := by rfl
@[simp] theorem euc1_apply (r : ℝ) : euc1 r 0 = r := by simp [euc1_def]
private lemma euc1_eq_iff {x y : Euc 1} : x = y ↔ x 0 = y 0 :=
  ⟨fun h ↦ by rw [h], fun h ↦ by ext i; fin_cases i; exact h⟩
/-- The `2`-periodic coefficient `a(t)` of Example 6.1 (`main.tex`, lines 1772–1773). -/
noncomputable def ex61Coeff (t : ℝ) : ℝ := if Int.fract (t / 2) ≤ 1 / 2 then -1 else -2
theorem ex61Coeff_def (t : ℝ) :
    ex61Coeff t = if Int.fract (t / 2) ≤ 1 / 2 then -1 else -2 := by rfl
/-- The `2`-periodic scalar system operator `ex61A t = ex61Coeff t • 1` on `Euc 1`. -/
noncomputable def ex61A (t : ℝ) : Euc 1 →L[ℝ] Euc 1 :=
  ex61Coeff t • ContinuousLinearMap.id ℝ (Euc 1)
theorem ex61A_def (t : ℝ) : ex61A t = ex61Coeff t • ContinuousLinearMap.id ℝ (Euc 1) := by rfl
@[simp] theorem ex61A_apply (t : ℝ) (x : Euc 1) : ex61A t x = ex61Coeff t • x := by rfl
/-- The constant input operator `ex61B t = id` on `Euc 1`. -/
def ex61B (_ : ℝ) : Euc 1 →L[ℝ] Euc 1 := ContinuousLinearMap.id ℝ (Euc 1)
@[simp] theorem ex61B_apply (t : ℝ) (u : Euc 1) : ex61B t u = u := by rfl
/-- The admissible control value set `U = [-1, 1]` (`Metric.closedBall 0 1`) in `Euc 1`. -/
noncomputable def ex61U : Set (Euc 1) := Metric.closedBall 0 1
theorem ex61U_def : ex61U = Metric.closedBall (0 : Euc 1) 1 := by rfl
@[simp] theorem mem_ex61U_iff {u : Euc 1} : u ∈ ex61U ↔ |u 0| ≤ 1 := by
  rw [ex61U_def, Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]
/-- Explicit upper-boundary function `r(τ)` of `\eqref{R01}` (`main.tex`, lines 1818–1827). -/
noncomputable def ex61R (τ : ℝ) : ℝ := if τ ≤ 1 then
  (1 / 2 : ℝ) * Real.exp (-2 - τ) - Real.exp (-3) - (1 / 2 : ℝ) * Real.exp (-τ) + 1
  else (1 / 2 : ℝ) * Real.exp (2 - 2 * τ) * (1 - Real.exp (-1) - Real.exp (2 * τ - 5)) + 1 / 2
theorem ex61R_of_le_one {τ : ℝ} (hτ : τ ≤ 1) :
    ex61R τ = (1 / 2 : ℝ) * Real.exp (-2 - τ) - Real.exp (-3) - (1 / 2 : ℝ) * Real.exp (-τ) + 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hτ h
theorem ex61R_of_one_lt {τ : ℝ} (hτ : 1 < τ) : ex61R τ = (1 / 2 : ℝ) * Real.exp (2 - 2 * τ) *
    (1 - Real.exp (-1) - Real.exp (2 * τ - 5)) + 1 / 2 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hτ)
private lemma ex61Coeff_eq_neg_one_of_mem {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ex61Coeff t = -1 := ite_eq_left_iff.mpr fun h ↦ absurd
  (by rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]; linarith) h
private lemma ex61Coeff_eq_neg_two_of_mem {t : ℝ} (ht1 : 1 < t) (ht2 : t < 2) :
    ex61Coeff t = -2 := ite_eq_right_iff.mpr fun h ↦ by
  rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩] at h; linarith
theorem ex61Coeff_periodic : Function.Periodic ex61Coeff 2 := fun t ↦ by
  simp only [ex61Coeff_def, show (t + 2) / 2 = t / 2 + 1 by ring, Int.fract_add_one]
theorem ex61A_periodic : Function.Periodic ex61A 2 := fun t ↦ by
  simp [ex61A_def, ex61Coeff_periodic t]
theorem ex61B_periodic : Function.Periodic ex61B 2 := fun _ ↦ rfl
theorem ex61Coeff_locallyIntegrable : LocallyIntegrable ex61Coeff volume := by
  have hm : Measurable ex61Coeff := Measurable.ite (measurableSet_le (measurable_fract.comp
    (measurable_id.div_const 2)) measurable_const) measurable_const measurable_const
  exact (memLp_top_of_bound hm.aestronglyMeasurable 2 (Filter.Eventually.of_forall fun t ↦ by
    rw [ex61Coeff_def]; split_ifs <;> norm_num)).locallyIntegrable le_top
theorem ex61A_locallyIntegrable : LocallyIntegrable ex61A volume :=
  ex61Coeff_locallyIntegrable.smul_continuous continuous_const
theorem ex61B_memLp : MemLp ex61B ⊤ volume := memLp_top_const _
theorem ex61U_props : Bornology.IsBounded ex61U ∧ Convex ℝ ex61U ∧ (0 : Euc 1) ∈ interior ex61U :=
  ⟨Metric.isBounded_closedBall, convex_closedBall 0 1, interior_maximal
    Metric.ball_subset_closedBall Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one)⟩
private lemma ex61_propagator_eq_exp_integral (t s : ℝ) (x : Euc 1) :
    ODE.l1LinearPropagator ex61A t s x = Real.exp (∫ σ in s..t, ex61Coeff σ) • x := by
  let K := fun r ↦ ∫ σ in s..r, ex61Coeff σ; let z := fun r ↦ Real.exp (K r) • x
  have hK_iv : IntervalIntegrable ex61Coeff volume (min s t) (max s t) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le min_le_max).mpr
      (ex61Coeff_locallyIntegrable.integrableOn_isCompact isCompact_Icc)
  have hs_mem : s ∈ uIcc (min s t) (max s t) :=
    uIcc_of_le (min_le_max : min s t ≤ max s t) ▸ ⟨min_le_left _ _, le_max_left _ _⟩
  have hrep := ODE.eq_l1LinearPropagator_apply_of_ae_hasDerivAt
    (ex61A_locallyIntegrable.integrableOn_isCompact isCompact_uIcc).aestronglyMeasurable
    (ex61A_locallyIntegrable.integrableOn_isCompact isCompact_uIcc).norm
    (((ContinuousLinearMap.toSpanSingleton ℝ x).lipschitzWith.comp_absolutelyContinuousOnInterval
      ((IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral' hK_iv hs_mem
        ).comp_of_contDiffAt fun _ _ ↦ Real.contDiff_exp.contDiffAt)).mono
      (show Set.uIcc s t ⊆ Set.uIcc (min s t) (max s t) by
        rw [Set.uIcc_of_le (min_le_max : min s t ≤ max s t)]; rfl)) (by
      rw [ae_restrict_iff' measurableSet_uIcc]
      filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hK_iv] with r hrK hr
      have hexp :=
        (hrK (uIcc_of_le (min_le_max : min s t ≤ max s t) ▸ hr) s hs_mem).exp.smul_const x
      rwa [show (Real.exp (K r) * ex61Coeff r) • x = ex61A r (z r) by
        simp [z, ex61A_apply, smul_smul]] at hexp)
  simpa [K] using hrep.symm
private lemma ex61_integrand_iv {u : ℝ → Euc 1} (hu : MemLp u ⊤ volume) (t a b : ℝ) :
    IntervalIntegrable (fun σ ↦ Real.exp (∫ r in σ..t, ex61Coeff r) * (u σ 0)) volume a b := by
  have hint := ODE.intervalIntegrable_l1LinearPropagator_apply ex61A_locallyIntegrable
    (locallyIntegrable_clm_apply ex61B_memLp hu) t a b
  have h1 : IntervalIntegrable (fun σ ↦
      EuclideanSpace.proj 0 (ODE.l1LinearPropagator ex61A t σ (ex61B σ (u σ)))) volume a b :=
    ⟨(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integrable_comp hint.1,
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integrable_comp hint.2⟩
  exact h1.congr fun σ _ ↦ by simp [PiLp.proj_apply, ex61_propagator_eq_exp_integral]
private lemma ex61_traj_apply {u : ℝ → Euc 1} (hu : MemLp u ⊤ volume) (t s : ℝ) (x₀ : Euc 1) :
    (controlTrajectory ex61A ex61B s x₀ u t) 0 = Real.exp (∫ σ in s..t, ex61Coeff σ) * x₀ 0 +
        ∫ σ in s..t, Real.exp (∫ r in σ..t, ex61Coeff r) * (u σ 0) := by
  rw [controlTrajectory_eq_propagator_add_integral, PiLp.add_apply,
    ex61_propagator_eq_exp_integral, PiLp.smul_apply, smul_eq_mul]; congr 1
  have hint := ODE.intervalIntegrable_l1LinearPropagator_apply ex61A_locallyIntegrable
    (locallyIntegrable_clm_apply ex61B_memLp hu) t s t
  change (EuclideanSpace.proj (𝕜 := ℝ) 0)
    (∫ σ in s..t, ODE.l1LinearPropagator ex61A t σ (ex61B σ (u σ))) = _
  rw [← (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).intervalIntegral_comp_comm hint]
  exact intervalIntegral.integral_congr fun σ _ ↦ by
    simp [PiLp.proj_apply, ex61_propagator_eq_exp_integral]
private lemma ex61_int_coeff_01 {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    ∫ σ in a..b, ex61Coeff σ = a - b := by
  rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun σ hσ ↦
    have h := Set.uIcc_subset_Icc ha hb (uIoc_subset_uIcc hσ)
    ex61Coeff_eq_neg_one_of_mem h.1 h.2), intervalIntegral.integral_const, smul_eq_mul]; ring
private lemma ex61_int_coeff_12 {a b : ℝ} (ha : a ∈ Icc (1 : ℝ) 2) (hb : b ∈ Icc (1 : ℝ) 2) :
    ∫ σ in a..b, ex61Coeff σ = 2 * (a - b) := by
  have hae : ∀ᵐ σ, σ ∈ uIoc a b → ex61Coeff σ = -2 := by
    filter_upwards [show ∀ᵐ σ : ℝ ∂volume, σ ≠ 1 by simp [ae_iff],
      show ∀ᵐ σ : ℝ ∂volume, σ ≠ 2 by simp [ae_iff]] with σ h1 h2 hσ
    have h := Set.uIcc_subset_Icc ha hb (uIoc_subset_uIcc hσ)
    exact ex61Coeff_eq_neg_two_of_mem (lt_of_le_of_ne h.1 h1.symm) (lt_of_le_of_ne h.2 h2)
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]; ring
private lemma ex61_integral_zero_two : ∫ σ in (0 : ℝ)..2, ex61Coeff σ = -3 := by
  have hiv : IntervalIntegrable ex61Coeff volume 0 2 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0 : ℝ) ≤ 2)).mpr
      (ex61Coeff_locallyIntegrable.integrableOn_isCompact isCompact_Icc)
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hiv.mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
                      exact Icc_subset_Icc_right (by norm_num)))
    (hiv.mono_set (by rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2), uIcc_of_le (by norm_num)]
                      exact Icc_subset_Icc_left zero_le_one))
  rw [ex61_int_coeff_01 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩,
    ex61_int_coeff_12 ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩] at hadj; linarith
/-- Example 6.1 is unconstrained controllable (`main.tex`, line 1779). -/
theorem ex61_isUnconstrainedControllable : IsUnconstrainedControllable ex61A ex61B := by
  have : Fact ((0 : ℝ) < 2) := ⟨by norm_num⟩
  rw [isUnconstrainedControllable_iff_linearIndependent_brunovskyRowLp ex61A_locallyIntegrable
    ex61B_memLp ex61A_periodic ex61B_periodic (by norm_num : (0 : ℝ) < 2),
    linearIndependent_brunovskyRowLp_iff]; intro c hc
  have h01 : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), c 0 * Real.exp t = 0 := by
    rw [show ((1 : ℕ) : ℝ) * 2 = 2 by norm_num, ae_restrict_iff' measurableSet_Icc] at hc
    rw [ae_restrict_iff' measurableSet_Icc]; refine hc.mono fun t ht ht01 ↦ ?_
    have hw := (sum_smul_brunovskyRow_eq_zero_iff ex61A ex61B c t).mp
      (ht ⟨ht01.1, ht01.2.trans (by norm_num)⟩) (euc1 1)
    change ⟪c, ODE.l1LinearPropagator ex61A 0 t (euc1 1)⟫_ℝ = 0 at hw
    rw [ex61_propagator_eq_exp_integral, ex61_int_coeff_01 ht01 ⟨le_rfl, zero_le_one⟩, sub_zero,
      inner_smul_right, euc1_def, EuclideanSpace.inner_single_right] at hw; simpa using hw
  have hc0 : c 0 = 0 := by
    have hnull : volume ({t : ℝ | c 0 * Real.exp t ≠ 0} ∩ Icc (0 : ℝ) 1) = 0 := by
      rw [← Measure.restrict_apply' measurableSet_Icc]; exact ae_iff.mp h01
    by_contra hne
    have hv := measure_mono_null (s := Icc (0 : ℝ) 1) (t := {t : ℝ | c 0 * Real.exp t ≠ 0} ∩
      Icc (0 : ℝ) 1) (fun t ht ↦ ⟨mul_ne_zero hne (Real.exp_pos t).ne', ht⟩) hnull
    rw [Real.volume_Icc] at hv; norm_num at hv
  exact euc1_eq_iff.mpr hc0
/-- Example 6.1 has unique Floquet exponent `-3 / 2` (`main.tex`, lines 1779–1787). -/
theorem ex61_floquetExponents_eq : have : Fact ((0 : ℝ) < 2) := ⟨by norm_num⟩
    floquetExponents ex61A ex61A_locallyIntegrable 2 ex61A_periodic = {-3 / 2} := by
  have : Fact ((0 : ℝ) < 2) := ⟨by norm_num⟩
  obtain ⟨μ, _, hact, _, hfl⟩ :=
    scalar_floquetExponents_eq_singleton ex61A ex61A_locallyIntegrable ex61A_periodic
  have hμ : μ = Real.exp (-3) := by
    have h1 := hact (euc1 1)
    rw [monodromyAt_zero, ODE.l1LinearPropagatorEquiv_apply, ex61_propagator_eq_exp_integral,
      ex61_integral_zero_two] at h1; simpa [euc1_def] using congrArg (fun v : Euc 1 ↦ v 0) h1.symm
  rw [hfl, hμ, abs_of_pos (Real.exp_pos (-3)), Real.log_exp]
/-- Example 6.1 admits a unique bounded control set `D^a = closure (R^a(0, 0))` containing
`AddCircle 2 × {0}` in its interior (`main.tex`, lines 1779–1787). -/
theorem ex61_controlSet_eq_closure_reachable : have : Fact ((0 : ℝ) < 2) := ⟨by norm_num⟩
    (∀ τ : AddCircle (2 : ℝ), stableFiber ex61A ex61A_locallyIntegrable 2 ex61A_periodic τ = ⊤) ∧
    autonomizedControllableTo ex61A ex61B ex61U 2 (0, 0) = Set.univ ∧
    autonomizedControlSet ex61A ex61B ex61U 2 =
      closure (autonomizedReachableFrom ex61A ex61B ex61U 2 (0, 0)) ∧
    (Set.univ : Set (AddCircle (2 : ℝ))) ×ˢ {(0 : Euc 1)} ⊆
      interior (autonomizedControlSet ex61A ex61B ex61U 2) ∧
    Bornology.IsBounded (autonomizedControlSet ex61A ex61B ex61U 2) := by
  have : Fact ((0 : ℝ) < 2) := ⟨by norm_num⟩; obtain ⟨hU_bdd, hU_conv, hU_0⟩ := ex61U_props
  obtain ⟨lam, hlam, hneg, _, _⟩ := scalar_controlSet_trichotomy ex61A ex61B ex61U
    ex61A_locallyIntegrable ex61B_memLp ex61A_periodic ex61B_periodic hU_bdd hU_conv hU_0
    ex61_isUnconstrainedControllable
  have hlam_eq : lam = (-3 / 2 : ℝ) := Finset.singleton_injective
    (hlam.symm.trans ex61_floquetExponents_eq)
  obtain ⟨hfib, hD_eq, _, hD_bdd⟩ := hneg (by linarith)
  exact ⟨fun τ ↦ (hfib τ).1, univ_eq_controllableTo_of_centerStable_top ex61A_locallyIntegrable
    ex61B_memLp ex61A_periodic ex61B_periodic hU_conv hU_0 ex61_isUnconstrainedControllable
    fun τ ↦ by rw [← stableFiber_sup_centerFiber, (hfib τ).1, (hfib τ).2.1, top_sup_eq], hD_eq,
    univ_prod_zero_subset_interior_autonomizedControlSet ex61A_locallyIntegrable ex61B_memLp
      ex61A_periodic ex61B_periodic hU_0 ex61_isUnconstrainedControllable, hD_bdd⟩
/-- Comparison and odd-reflection identities (`main.tex`, lines 1793–1797). -/
theorem ex61_comparison_and_symm {t s : ℝ} (hst : s ≤ t) (x₀ : Euc 1) {u : ℝ → Euc 1}
    (hu : u ∈ admissibleControls ex61U) :
    (controlTrajectory ex61A ex61B s x₀ (fun _ ↦ euc1 (-1)) t) 0 ≤
      (controlTrajectory ex61A ex61B s x₀ u t) 0 ∧ (controlTrajectory ex61A ex61B s x₀ u t) 0 =
      -(controlTrajectory ex61A ex61B s (-x₀) (-u) t) 0 ∧
    (controlTrajectory ex61A ex61B s x₀ u t) 0 ≤
      (controlTrajectory ex61A ex61B s x₀ (fun _ ↦ euc1 1) t) 0 := by
  obtain ⟨hu_lp, hu_U⟩ := mem_admissibleControls_iff.mp hu
  have hsym : (controlTrajectory ex61A ex61B s x₀ u t) 0 =
      -(controlTrajectory ex61A ex61B s (-x₀) (-u) t) 0 := by
    have hc := congrArg (fun v : Euc 1 ↦ v 0) (controlTrajectory_smul ex61A ex61B (-1) s x₀ u t)
    simp only [neg_smul, one_smul, PiLp.neg_apply] at hc; linarith
  have hU_res : ∀ᵐ σ ∂volume.restrict (Icc s t), u σ ∈ ex61U :=
    (ae_restrict_iff' measurableSet_Icc).mpr (hu_U.mono fun _ h _ ↦ h)
  have hmono {v₁ v₂ : ℝ → Euc 1} (hv₁ : MemLp v₁ ⊤ volume) (hv₂ : MemLp v₂ ⊤ volume)
      (hbc : ∀ᵐ σ ∂volume.restrict (Icc s t), v₁ σ 0 ≤ v₂ σ 0) :
      (controlTrajectory ex61A ex61B s x₀ v₁ t) 0 ≤
        (controlTrajectory ex61A ex61B s x₀ v₂ t) 0 := by
    rw [ex61_traj_apply hv₁ t s x₀, ex61_traj_apply hv₂ t s x₀]; gcongr
    exact intervalIntegral.integral_mono_ae_restrict hst (ex61_integrand_iv hv₁ t s t)
      (ex61_integrand_iv hv₂ t s t)
      (hbc.mono fun σ hσ ↦ mul_le_mul_of_nonneg_left hσ (Real.exp_pos _).le)
  exact ⟨hmono (memLp_top_const _) hu_lp (hU_res.mono fun σ hσ ↦ by
      simpa using (abs_le.mp (mem_ex61U_iff.mp hσ)).1), hsym, hmono hu_lp (memLp_top_const _)
    (hU_res.mono fun σ hσ ↦ by simpa using (abs_le.mp (mem_ex61U_iff.mp hσ)).2)⟩
/-- For every `t ≥ 0`, `reachableSet ex61A ex61B ex61U t 0 0 = euc1 '' Icc (-c) c`, where
`c = (controlTrajectory ex61A ex61B 0 0 (fun _ ↦ euc1 1) t) 0` (`main.tex`, lines 1798–1806). -/
theorem ex61_reachableSet_eq_Icc {t : ℝ} (ht : 0 ≤ t) :
    let c : ℝ := (controlTrajectory ex61A ex61B 0 0 (fun _ ↦ euc1 1) t) 0
    reachableSet ex61A ex61B ex61U t 0 0 = euc1 '' Icc (-c) c := by
  intro c; have h1_mem : (fun _ : ℝ ↦ euc1 1) ∈ admissibleControls ex61U :=
    const_mem_admissibleControls (mem_ex61U_iff.mpr (by simp))
  have hm1_mem : (fun _ : ℝ ↦ euc1 (-1)) ∈ admissibleControls ex61U :=
    const_mem_admissibleControls (mem_ex61U_iff.mpr (by simp))
  have h_opp : (controlTrajectory ex61A ex61B 0 0 (fun _ ↦ euc1 (-1)) t) 0 = -c := by
    have hsm := (ex61_comparison_and_symm ht 0 h1_mem).2.1
    rw [neg_zero, show -(fun _ : ℝ ↦ euc1 1) = (fun _ ↦ euc1 (-1)) by ext _ i; fin_cases i; simp]
      at hsm; linarith
  have hc_nn : 0 ≤ c := by
    simpa [controlTrajectory_zero_control] using (ex61_comparison_and_symm ht 0
      (zero_mem_admissibleControls (mem_ex61U_iff.mpr (by simp)))).2.2
  have hconv := convex_reachableSet ex61A_locallyIntegrable ex61B_memLp ex61U_props.2.1 t 0 0
  ext x; refine ⟨fun hx ↦ ?_, fun ⟨r, ⟨hr1, hr2⟩, hxr⟩ ↦ ?_⟩
  · rcases mem_reachableSet_iff.mp hx with ⟨u, hu, rfl⟩
    obtain ⟨hl, _, hr⟩ := ex61_comparison_and_symm ht 0 hu
    exact ⟨_, ⟨h_opp ▸ hl, hr⟩, euc1_eq_iff.mpr (by simp)⟩
  · subst hxr; rcases eq_or_lt_of_le hc_nn with hc0 | hc_pos
    · rw [show r = 0 by linarith, show euc1 0 = 0 from euc1_eq_iff.mpr (by simp)]
      exact mem_reachableSet_iff.mpr
        ⟨0, zero_mem_admissibleControls (interior_subset ex61U_props.2.2), by simp⟩
    · have hab : (r + c) / (2 * c) + (c - r) / (2 * c) = 1 := by field_simp [hc_pos.ne']; ring
      have hcomb : ((r + c) / (2 * c)) • euc1 c + ((c - r) / (2 * c)) • euc1 (-c) = euc1 r :=
        euc1_eq_iff.mpr (by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euc1_apply]
                            field_simp [hc_pos.ne']; ring)
      exact hcomb ▸ hconv (mem_reachableSet_iff.mpr ⟨_, h1_mem, euc1_eq_iff.mpr (by simp [c])⟩)
        (mem_reachableSet_iff.mpr ⟨_, hm1_mem, euc1_eq_iff.mpr (by simp [h_opp])⟩)
        (div_nonneg (by linarith) (by linarith)) (div_nonneg (by linarith) (by linarith)) hab
local notation "φ0 " t:arg => (controlTrajectory ex61A ex61B 0 0 (fun _ ↦ euc1 1) t) 0
local notation "φ1 " t₀:arg x₀:arg t:arg =>
  (controlTrajectory ex61A ex61B t₀ (euc1 x₀) (fun _ ↦ euc1 1) t) 0
private lemma ex61_traj_const_coeff {a b c x_eq : ℝ} (hc : c ≠ 0) (hx : x_eq * c = -1)
    (hint : ∀ s t, s ∈ uIcc a b → t ∈ uIcc a b → ∫ r in s..t, ex61Coeff r = c * (t - s))
    (x₀ : ℝ) : φ1 a x₀ b = Real.exp (c * (b - a)) * (x₀ - x_eq) + x_eq := by
  rw [ex61_traj_apply (memLp_top_const _) b a (euc1 x₀), euc1_apply,
    hint a b left_mem_uIcc right_mem_uIcc]
  have hint2 : ∫ σ in a..b, Real.exp (∫ r in σ..b, ex61Coeff r) * (euc1 1 0) =
      (Real.exp (c * (b - a)) - 1) / c := by
    rw [intervalIntegral.integral_congr fun σ hσ ↦ by
      rw [euc1_apply, mul_one, hint σ b hσ right_mem_uIcc]]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun σ ↦ -Real.exp (c * (b - σ)) / c) (f' := fun σ ↦ Real.exp (c * (b - σ)))
      (fun σ _ ↦ (((((hasDerivAt_const σ b).sub (hasDerivAt_id σ)).const_mul c).exp.neg.div_const
        c).congr_deriv (by
          change -((Real.exp (c * (b - σ)) * (c * (0 - 1)))) / c = Real.exp (c * (b - σ))
          field_simp [hc]; ring))) ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable a b)
    rw [hftc, sub_self, mul_zero, Real.exp_zero]; ring
  rw [hint2]; field_simp [hc]; linear_combination (Real.exp (c * (b - a)) - 1) * hx
private lemma ex61_traj_Icc_01 {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (x₀ : ℝ) : φ1 a x₀ b = Real.exp (a - b) * (x₀ - 1) + 1 := by
  have h := ex61_traj_const_coeff (c := -1) (x_eq := 1) (by norm_num) (by norm_num)
    (fun s t hs ht ↦ by
      rw [ex61_int_coeff_01 (uIcc_subset_Icc ha hb hs) (uIcc_subset_Icc ha hb ht)]; ring) x₀
  rwa [show (-1 : ℝ) * (b - a) = a - b by ring] at h
private lemma ex61_traj_Icc_12 {a b : ℝ} (ha : a ∈ Icc (1 : ℝ) 2) (hb : b ∈ Icc (1 : ℝ) 2)
    (x₀ : ℝ) : φ1 a x₀ b = Real.exp (2 * (a - b)) * (x₀ - 1 / 2) + 1 / 2 := by
  have h := ex61_traj_const_coeff (c := -2) (x_eq := 1 / 2) (by norm_num) (by norm_num)
    (fun s t hs ht ↦ by
      rw [ex61_int_coeff_12 (uIcc_subset_Icc ha hb hs) (uIcc_subset_Icc ha hb ht)]; ring) x₀
  rwa [show (-2 : ℝ) * (b - a) = 2 * (a - b) by ring] at h
private lemma exp_add_eq {a b c : ℝ} (h : a + b = c) :
    Real.exp a * Real.exp b = Real.exp c := by rw [← Real.exp_add, h]
private lemma exp_add3_eq {a b c d : ℝ} (h : a + b + c = d) :
    Real.exp a * Real.exp b * Real.exp c = Real.exp d := by rw [← Real.exp_add, ← Real.exp_add, h]
private lemma exp_add_eq2 {a b c d : ℝ} (h : a + b = c + d) :
    Real.exp a * Real.exp b = Real.exp c * Real.exp d := by rw [← Real.exp_add, ← Real.exp_add, h]
private lemma ex61_traj_zero_Icc_12 {τ : ℝ} (hτ : τ ∈ Icc (1 : ℝ) 2) :
    φ0 τ = (1 / 2 : ℝ) * Real.exp (-2 * τ + 2) - Real.exp (-2 * τ + 1) + 1 / 2 := by
  have h1_eq : controlTrajectory ex61A ex61B 0 0 (fun _ ↦ euc1 1) 1 =
      euc1 (Real.exp (-1) * (-1) + 1) := euc1_eq_iff.mpr (by
    simpa [show (0 : Euc 1) = euc1 0 from euc1_eq_iff.mpr (by simp)] using
      ex61_traj_Icc_01 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ 0)
  rw [← controlTrajectory_comp ex61A_locallyIntegrable (locallyIntegrable_clm_apply
    ex61B_memLp (memLp_top_const (euc1 1))) 0 1 0 τ, h1_eq,
    ex61_traj_Icc_12 ⟨le_rfl, by norm_num⟩ hτ]
  linear_combination -exp_add_eq (by ring : 2 * (1 - τ) + -1 = -2 * τ + 1) +
    (1 / 2 : ℝ) * congrArg Real.exp (by ring : 2 * (1 - τ) = -2 * τ + 2)
private lemma ex61_comp_shift (k : ℕ) (a b t₀ : ℝ) (x₀ : Euc 1) :
    (controlTrajectory ex61A ex61B t₀ x₀ (fun _ ↦ euc1 1) (2 * (k : ℝ) + b)) 0 =
      φ1 a ((controlTrajectory ex61A ex61B t₀ x₀ (fun _ ↦ euc1 1) (2 * (k : ℝ) + a)) 0) b := by
  have h1 := controlTrajectory_comp ex61A_locallyIntegrable (locallyIntegrable_clm_apply
    ex61B_memLp (memLp_top_const (euc1 1))) t₀ (2 * (k : ℝ) + a) x₀ (2 * (k : ℝ) + b)
  have h2 := controlTrajectory_add_nat_mul_period ex61A_locallyIntegrable ex61A_periodic
    ex61B_periodic k a (controlTrajectory ex61A ex61B t₀ x₀ (fun _ ↦ euc1 1) ((k : ℝ) * 2 + a))
    (fun _ ↦ euc1 1) b
  rw [add_comm a ((k : ℝ) * 2), add_comm b ((k : ℝ) * 2)] at h2
  have h_eq : controlTrajectory ex61A ex61B t₀ x₀ (fun _ ↦ euc1 1) (2 * (k : ℝ) + a) =
      euc1 ((controlTrajectory ex61A ex61B t₀ x₀ (fun _ ↦ euc1 1) (2 * (k : ℝ) + a)) 0) :=
    euc1_eq_iff.mpr (by simp)
  rw [← h1, mul_comm 2 (k : ℝ), h2, ← mul_comm 2 (k : ℝ), ← h_eq]
/-- Explicit one-period return map `\eqref{6.8}` (`main.tex`, lines 1830–1844):
`φ(2 + τ; τ, x₀, 1) = exp (-3) * x₀ + r(τ)` for all `τ ∈ [0, 2]`. -/
theorem ex61_period_return {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 2) (x₀ : ℝ) :
    (controlTrajectory ex61A ex61B τ (euc1 x₀) (fun _ ↦ euc1 1) (2 + τ)) 0 =
      Real.exp (-3) * x₀ + ex61R τ := by
  have hBu := locallyIntegrable_clm_apply ex61B_memLp (memLp_top_const (euc1 1))
  rcases le_or_gt τ 1 with hτ1 | hτ1
  · have hv2 : φ1 τ x₀ 2 = Real.exp (-2) * (Real.exp (τ - 1) * (x₀ - 1) + 1 / 2) + 1 / 2 := by
      have h1 : controlTrajectory ex61A ex61B τ (euc1 x₀) (fun _ ↦ euc1 1) 1 =
          euc1 (Real.exp (τ - 1) * (x₀ - 1) + 1) :=
        euc1_eq_iff.mpr (by simpa using ex61_traj_Icc_01 ⟨hτ.1, hτ1⟩ ⟨zero_le_one, le_rfl⟩ x₀)
      rw [← controlTrajectory_comp ex61A_locallyIntegrable hBu τ 1 (euc1 x₀) 2, h1,
        ex61_traj_Icc_12 ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩]; ring_nf
    have hs := ex61_comp_shift 1 0 τ τ (euc1 x₀); rw [Nat.cast_one, mul_one, add_zero] at hs
    rw [hs, hv2, ex61_traj_Icc_01 ⟨le_rfl, zero_le_one⟩ ⟨hτ.1, hτ1⟩, zero_sub,
      ex61R_of_le_one hτ1]
    linear_combination (x₀ - 1) * exp_add3_eq (by ring : -τ + -2 + (τ - 1) = -3) +
      (1 / 2 : ℝ) * exp_add_eq (by ring : -τ + -2 = -2 - τ)
  · have hv3 : φ1 τ x₀ 3 =
        Real.exp (-1) * (Real.exp (2 * (τ - 2)) * (x₀ - 1 / 2) - 1 / 2) + 1 := by
      have hs1 := ex61_comp_shift 1 0 1 τ (euc1 x₀)
      have h2 : controlTrajectory ex61A ex61B τ (euc1 x₀) (fun _ ↦ euc1 1) 2 =
          euc1 (Real.exp (2 * (τ - 2)) * (x₀ - 1 / 2) + 1 / 2) :=
        euc1_eq_iff.mpr (by simpa using ex61_traj_Icc_12 ⟨hτ1.le, hτ.2⟩ ⟨by norm_num, le_rfl⟩ x₀)
      rw [Nat.cast_one, mul_one, add_zero, show (2 : ℝ) + 1 = 3 by norm_num] at hs1
      rw [hs1, h2, euc1_apply, ex61_traj_Icc_01 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩,
        zero_sub]; ring_nf
    have hs := ex61_comp_shift 1 1 τ τ (euc1 x₀)
    rw [Nat.cast_one, mul_one, show (2 : ℝ) + 1 = 3 by norm_num] at hs
    rw [hs, hv3, ex61_traj_Icc_12 ⟨le_rfl, by norm_num⟩ ⟨hτ1.le, hτ.2⟩, ex61R_of_one_lt hτ1,
      show 2 * (1 - τ) = 2 - 2 * τ by ring]
    linear_combination (x₀ - 1 / 2) * exp_add3_eq (by ring : 2 - 2 * τ + -1 + 2 * (τ - 2) = -3) +
      (1 / 2 : ℝ) * exp_add_eq (by ring : 2 - 2 * τ + (2 * τ - 5) = -3)
private lemma ex61_step_rec (n : ℕ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 2) :
    φ0 (2 * ((n + 1 : ℕ) : ℝ) + τ) = Real.exp (-3) * φ0 (2 * (n : ℝ) + τ) + ex61R τ := by
  rw [show 2 * ((n + 1 : ℕ) : ℝ) + τ = 2 * (n : ℝ) + (2 + τ) by push_cast; ring,
    ex61_comp_shift n τ (2 + τ) 0 0]; exact ex61_period_return hτ _
/-- Iterated period-return formula `\eqref{6.8b}` (`main.tex`, lines 1848–1852). -/
theorem ex61_k_iter (k : ℕ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 2) :
    (controlTrajectory ex61A ex61B 0 0 (fun _ ↦ euc1 1) (2 * ((k + 1 : ℕ) : ℝ) + τ)) 0 =
      Real.exp (-3 * ((k + 1 : ℕ) : ℝ)) *
        (controlTrajectory ex61A ex61B 0 0 (fun _ ↦ euc1 1) τ) 0 +
      ∑ j ∈ Finset.range (k + 1), Real.exp (-3 * (j : ℝ)) * ex61R τ := by
  induction k with
  | zero => simpa [Finset.sum_range_one] using ex61_step_rec 0 hτ
  | succ m ih =>
    rw [ex61_step_rec (m + 1) hτ, ih, mul_add, Finset.mul_sum, ← mul_assoc,
      exp_add_eq (by push_cast; ring : -3 + -3 * ((m + 1 : ℕ) : ℝ) = -3 * ((m + 1 + 1 : ℕ) : ℝ)),
      Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc,
        exp_add_eq (by push_cast; ring : -3 + -3 * (j : ℝ) = -3 * ((j + 1 : ℕ) : ℝ))]]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, Real.exp_zero, one_mul]; ring
/-- Closed-form limit `lim_{k → ∞} φ(2k + τ; 0, 0, 1) = r(τ) / (1 - exp (-3))` (`main.tex`,
line 1853). -/
theorem ex61_tendsto_limit {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 2) :
    Tendsto (fun k : ℕ ↦ (controlTrajectory ex61A ex61B 0 0 (fun _ ↦ euc1 1) (2 * (k : ℝ) + τ)) 0)
      atTop (𝓝 (ex61R τ / (1 - Real.exp (-3)))) := by
  let q := Real.exp (-3); have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hq_pow (n : ℕ) : Real.exp (-3 * (n : ℝ)) = q ^ n := by
    rw [show -3 * (n : ℝ) = (n : ℝ) * (-3) by ring, Real.exp_nat_mul]
  have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hq1).comp
    (tendsto_add_atTop_nat 1)
  have hgeom : Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range (k + 1), q ^ j * ex61R τ) atTop
      (𝓝 (ex61R τ / (1 - q))) := by
    rw [show (fun k : ℕ ↦ ∑ j ∈ Finset.range (k + 1), q ^ j * ex61R τ) =
        fun k : ℕ ↦ (1 - q ^ (k + 1)) / (1 - q) * ex61R τ from funext fun k ↦ by
      rw [← Finset.sum_mul, geom_sum_eq hq1.ne, ← neg_div_neg_eq]; ring_nf]
    simpa [sub_zero, one_div, mul_comm (ex61R τ), div_eq_mul_inv] using
      ((tendsto_const_nhds (x := (1 : ℝ)).sub hpow).div_const (1 - q)).mul_const (ex61R τ)
  rw [← tendsto_add_atTop_iff_nat 1]
  refine (by simpa using (hpow.mul_const (φ0 τ)).add hgeom : Tendsto (fun k : ℕ ↦ q ^ (k + 1) *
    φ0 τ + ∑ j ∈ Finset.range (k + 1), q ^ j * ex61R τ) atTop (𝓝 (ex61R τ / (1 - q)))).congr
      fun k ↦ ?_
  rw [ex61_k_iter k hτ, hq_pow]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ ↦ by rw [hq_pow])

private lemma ex61_step_diff_rec (k : ℕ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 2) :
    φ0 (2 * ((k + 1 : ℕ) : ℝ) + τ) - φ0 (2 * (k : ℝ) + τ) =
      (Real.exp (-3 * ((k + 1 : ℕ) : ℝ)) - Real.exp (-3 * (k : ℝ))) * φ0 τ +
        Real.exp (-3 * (k : ℝ)) * ex61R τ := by
  cases k with
  | zero =>
    have hk0 := ex61_k_iter 0 hτ; simp only [Nat.cast_zero, zero_add, Nat.cast_one, mul_one,
      Finset.range_one, Finset.sum_singleton, mul_zero, Real.exp_zero, one_mul] at hk0 ⊢
    rw [hk0]; ring
  | succ m => rw [ex61_k_iter (m + 1) hτ, ex61_k_iter m hτ, Finset.sum_range_succ]; ring
private lemma ex61_step_diff_01 (k : ℕ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    φ0 (2 * ((k + 1 : ℕ) : ℝ) + τ) - φ0 (2 * (k : ℝ) + τ) = Real.exp (-3 * (k : ℝ) - 3 - τ) *
        ((1 / 2 : ℝ) * Real.exp 3 + (1 / 2 : ℝ) * Real.exp 1 - 1) := by
  have hφ0 : φ0 τ = 1 - Real.exp (-τ) := by
    rw [show (0 : Euc 1) = euc1 0 from euc1_eq_iff.mpr (by simp),
      ex61_traj_Icc_01 ⟨le_rfl, zero_le_one⟩ hτ 0]; ring_nf
  rw [ex61_step_diff_rec k ⟨hτ.1, hτ.2.trans (by norm_num)⟩, hφ0, ex61R_of_le_one hτ.2,
    ← exp_add_eq (by push_cast; ring : -3 * (k : ℝ) + -3 = -3 * ((k + 1 : ℕ) : ℝ))]
  linear_combination
    (1 / 2 : ℝ) * exp_add_eq2 (by ring : -3 * (k : ℝ) + (-2 - τ) = -3 * (k : ℝ) - 3 - τ + 1) -
    exp_add3_eq (by ring : -3 * (k : ℝ) + -3 + -τ = -3 * (k : ℝ) - 3 - τ) +
    (1 / 2 : ℝ) * exp_add_eq2 (by ring : -3 * (k : ℝ) + -τ = -3 * (k : ℝ) - 3 - τ + 3)
/-- Sharp period-step difference identity for `τ ∈ [1, 2]` (`main.tex`, line 1865, restoring the
missing `Real.exp (-3 * k)` factor). -/
theorem ex61_step_diff_Icc_one_two (k : ℕ) {τ : ℝ} (hτ : τ ∈ Icc (1 : ℝ) 2) :
    (controlTrajectory ex61A ex61B 0 0 (fun _ ↦ euc1 1) (2 * ((k + 1 : ℕ) : ℝ) + τ)) 0 -
      (controlTrajectory ex61A ex61B 0 0 (fun _ ↦ euc1 1) (2 * (k : ℝ) + τ)) 0 =
        Real.exp (-3 * (k : ℝ)) * Real.exp (-2 * τ + 1) *
          (Real.exp (-3) * ((1 / 2 : ℝ) * Real.exp 1 - 1) + 1 / 2) := by
  rw [ex61_step_diff_rec k ⟨zero_le_one.trans hτ.1, hτ.2⟩, ex61_traj_zero_Icc_12 hτ]
  have hR_eq : ex61R τ = (1 / 2 : ℝ) * Real.exp (2 - 2 * τ) *
      (1 - Real.exp (-1) - Real.exp (2 * τ - 5)) + 1 / 2 := (eq_or_lt_of_le hτ.1).elim (fun h ↦ by
    rw [← h, ex61R_of_le_one le_rfl, show Real.exp (2 - 2 * (1 : ℝ)) = 1 by simp,
      show Real.exp (2 * (1 : ℝ) - 5) = Real.exp (-3) by congr 1; ring,
      show Real.exp (-2 - (1 : ℝ)) = Real.exp (-3) by congr 1; ring]; ring) ex61R_of_one_lt
  rw [hR_eq, ← exp_add_eq (by push_cast; ring : -3 * (k : ℝ) + -3 = -3 * ((k + 1 : ℕ) : ℝ)),
    ← exp_add_eq (by ring : -2 * τ + 1 + 1 = 2 - 2 * τ),
    ← exp_add_eq (by ring : -2 * τ + 1 + 1 = -2 * τ + 2)]
  have h4 := exp_add_eq (by ring : (1 : ℝ) + -1 = 0); rw [Real.exp_zero] at h4
  linear_combination -(1 / 2 : ℝ) * Real.exp (-3 * (k : ℝ)) * Real.exp (-2 * τ + 1) * h4 -
    (1 / 2 : ℝ) * Real.exp (-3 * (k : ℝ)) *
      exp_add3_eq (by ring : -2 * τ + 1 + 1 + (2 * τ - 5) = -3)
private lemma ex61_pos_coeff1 : 0 < (1 / 2 : ℝ) * Real.exp 3 + (1 / 2 : ℝ) * Real.exp 1 - 1 := by
  linarith [Real.exp_one_gt_d9, Real.one_lt_exp_iff.mpr (show (0 : ℝ) < 3 by norm_num)]
private lemma ex61_pos_coeff2 : 0 < Real.exp (-3) * ((1 / 2 : ℝ) * Real.exp 1 - 1) + 1 / 2 := by
  have he1 : 2 < Real.exp 1 := Real.exp_one_gt_d9.trans' (by norm_num)
  nlinarith [Real.exp_pos (-3)]
/-- Disproof of the omitted-factor identity at `main.tex:1865` (`k = 1, τ = 1`). -/
theorem ex61_step_diff_erratum_1865 :
    (controlTrajectory ex61A ex61B 0 0 (fun _ ↦ euc1 1) (2 * ((1 + 1 : ℕ) : ℝ) + 1)) 0 -
      (controlTrajectory ex61A ex61B 0 0 (fun _ ↦ euc1 1) (2 * (1 : ℕ) + 1)) 0 ≠
        Real.exp (-2 * 1 + 1) * (Real.exp (-3) * ((1 / 2 : ℝ) * Real.exp 1 - 1) + 1 / 2) := by
  rw [ex61_step_diff_Icc_one_two 1 ⟨le_rfl, by norm_num⟩]
  have hlt := mul_lt_mul_of_pos_right (Real.exp_lt_one_iff.mpr (by norm_num :
    -3 * ((1 : ℕ) : ℝ) < 0)) (mul_pos (Real.exp_pos (-2 * (1 : ℝ) + 1)) ex61_pos_coeff2)
  rw [one_mul] at hlt; intro heq; linarith
/-- Strict monotonicity in `k` (`main.tex`, lines 1856–1868). -/
theorem ex61_k_strictMono {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 2) : StrictMono fun k : ℕ ↦
    (controlTrajectory ex61A ex61B 0 0 (fun _ ↦ euc1 1) (2 * (k : ℝ) + τ)) 0 := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_; rw [← sub_pos]
  rcases le_or_gt τ 1 with hτ1 | hτ1
  · rw [ex61_step_diff_01 k ⟨hτ.1, hτ1⟩]; exact mul_pos (Real.exp_pos _) ex61_pos_coeff1
  · rw [ex61_step_diff_Icc_one_two k ⟨hτ1.le, hτ.2⟩]
    exact mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) ex61_pos_coeff2
/-- Exact open-interval characterization `\eqref{R01}` (`main.tex`, lines 1812–1816). -/
theorem ex61_reachablePeriodUnion_eq {τ : ℝ} (hτ : τ ∈ Ico (0 : ℝ) 2) :
    reachablePeriodUnion ex61A ex61B ex61U 2 τ 0 =
      euc1 '' Ioo (-ex61R τ / (1 - Real.exp (-3))) (ex61R τ / (1 - Real.exp (-3))) := by
  have ha_mono := ex61_k_strictMono ⟨hτ.1, hτ.2.le⟩
  have ha_lim := ex61_tendsto_limit ⟨hτ.1, hτ.2.le⟩; ext x; rw [mem_reachablePeriodUnion_iff]
  refine ⟨fun ⟨k, hx⟩ ↦ ?_, ?_⟩
  · change x ∈ reachableSet ex61A ex61B ex61U ((k : ℝ) * 2 + τ) 0 0 at hx
    rw [ex61_reachableSet_eq_Icc (add_nonneg (by positivity) hτ.1), mul_comm (k : ℝ) 2] at hx
    rcases hx with ⟨r, hr, rfl⟩
    have hlt := lt_of_lt_of_le (ha_mono (Nat.lt_succ_self k))
      (ha_mono.monotone.ge_of_tendsto ha_lim (k + 1))
    exact ⟨r, ⟨by linarith [hr.1, neg_div (1 - Real.exp (-3)) (ex61R τ)], hr.2.trans_lt hlt⟩, rfl⟩
  · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩
    obtain ⟨k, hk⟩ := ((tendsto_order.mp ha_lim).1 |r|
      (abs_lt.mpr ⟨by linarith [neg_div (1 - Real.exp (-3)) (ex61R τ)], hr2⟩)).exists
    refine ⟨k, ?_⟩; change euc1 r ∈ reachableSet ex61A ex61B ex61U ((k : ℝ) * 2 + τ) 0 0
    rw [ex61_reachableSet_eq_Icc (add_nonneg (by positivity) hτ.1), mul_comm (k : ℝ) 2]
    exact ⟨r, abs_le.mp hk.le, rfl⟩
/-- Sharp inequality on `[0, 1]` (`main.tex`, line 1874):
`φ(2k + σ; 0, 0, 1) ≤ exp (-τ) * (φ(2k; 0, 0, 1) - 1) + 1` for `0 ≤ σ ≤ τ ≤ 1`. -/
theorem ex61_tau_ineq_sharp (k : ℕ) {σ τ : ℝ} (hσ0 : 0 ≤ σ) (hστ : σ ≤ τ) (hτ1 : τ ≤ 1) :
    (controlTrajectory ex61A ex61B 0 0 (fun _ ↦ euc1 1) (2 * (k : ℝ) + σ)) 0 ≤ Real.exp (-τ) *
        ((controlTrajectory ex61A ex61B 0 0 (fun _ ↦ euc1 1) (2 * (k : ℝ))) 0 - 1) + 1 := by
  have hlt1 (n : ℕ) : φ0 (2 * (n : ℝ)) ≤ 1 := by
    induction n with
    | zero => simp
    | succ m ih =>
      have hs := ex61_comp_shift m 0 2 0 0; rw [add_zero] at hs
      rw [show 2 * ((m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 2 by push_cast; ring, hs]
      have hret := ex61_period_return ⟨le_rfl, zero_le_two⟩ (φ0 (2 * (m : ℝ)))
      rw [add_zero, ex61R_of_le_one zero_le_one, sub_zero, neg_zero, Real.exp_zero] at hret
      rw [hret]; nlinarith [Real.exp_pos (-3), Real.exp_pos (-2),
        Real.exp_lt_one_iff.mpr (show (-2 : ℝ) < 0 by norm_num)]
  rw [ex61_comp_shift k 0 σ 0 0, add_zero, ex61_traj_Icc_01 ⟨le_rfl, zero_le_one⟩ ⟨hσ0,
    hστ.trans hτ1⟩, zero_sub]; nlinarith [hlt1 k, Real.exp_le_exp.mpr (show -τ ≤ -σ by linarith)]
/-- Disproof of the paper's `≤` direction at `main.tex:1874` (`k = 0, σ = 0, τ = 1`). -/
theorem ex61_tau_ineq_erratum_1874 : ¬ (Real.exp (-1) *
    ((controlTrajectory ex61A ex61B 0 0 (fun _ ↦ euc1 1) (2 * (0 : ℝ))) 0 - 1) + 1 ≤
    (controlTrajectory ex61A ex61B 0 0 (fun _ ↦ euc1 1) (2 * (0 : ℝ) + 0)) 0) := by
  simp only [mul_zero, add_zero, controlTrajectory_self, PiLp.zero_apply, zero_sub, mul_neg,
    mul_one]; linarith [Real.exp_lt_one_iff.mpr (show (-1 : ℝ) < 0 by norm_num)]
/-- Monotonicity of `τ ↦ φ(2k + τ; 0, 0, 1)` on `[0, 1]` (`main.tex`, lines 1870–1877). -/
theorem ex61_tau_mono_Icc_zero_one (k : ℕ) {σ τ : ℝ} (hσ0 : 0 ≤ σ) (hστ : σ ≤ τ) (hτ1 : τ ≤ 1) :
    (controlTrajectory ex61A ex61B 0 0 (fun _ ↦ euc1 1) (2 * (k : ℝ) + σ)) 0 ≤
      (controlTrajectory ex61A ex61B 0 0 (fun _ ↦ euc1 1) (2 * (k : ℝ) + τ)) 0 := by
  rw [ex61_comp_shift k 0 τ 0 0, add_zero, ex61_traj_Icc_01 ⟨le_rfl, zero_le_one⟩
    ⟨hσ0.trans hστ, hτ1⟩, zero_sub]
  simpa only [euc1_apply] using ex61_tau_ineq_sharp k hσ0 hστ hτ1
/-- Antitonicity of `τ ↦ φ(2k + τ; 0, 0, 1)` on `[1, 2]` (`main.tex`, lines 1879–1888). -/
theorem ex61_tau_anti_Icc_one_two (k : ℕ) {σ τ : ℝ} (hσ1 : 1 ≤ σ) (hστ : σ ≤ τ) (hτ2 : τ ≤ 2) :
    (controlTrajectory ex61A ex61B 0 0 (fun _ ↦ euc1 1) (2 * (k : ℝ) + τ)) 0 ≤
      (controlTrajectory ex61A ex61B 0 0 (fun _ ↦ euc1 1) (2 * (k : ℝ) + σ)) 0 := by
  have hstep (r : ℝ) (hr : r ∈ Icc (1 : ℝ) 2) : φ0 (2 * (k : ℝ) + r) = Real.exp (2 - 2 * r) *
      (φ0 (2 * (k : ℝ) + 1) - 1 / 2) + 1 / 2 := by rw [ex61_comp_shift k 1 r 0 0,
    ex61_traj_Icc_12 ⟨le_rfl, by norm_num⟩ hr, show 2 * (1 - r) = 2 - 2 * r by ring]
  have h1_gt : 1 / 2 < φ0 (2 * (k : ℝ) + 1) := by
    have h0 := (ex61_k_strictMono ⟨zero_le_one, by norm_num⟩).monotone (Nat.zero_le k)
    have h0_eq : φ0 (2 * (0 : ℕ) + 1) = 1 - Real.exp (-1) := by
      rw [Nat.cast_zero, mul_zero, zero_add, show (0 : Euc 1) = euc1 0 from euc1_eq_iff.mpr
        (by simp), ex61_traj_Icc_01 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩, zero_sub]; ring
    have he : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    linarith
  rw [hstep τ ⟨hσ1.trans hστ, hτ2⟩, hstep σ ⟨hσ1, hστ.trans hτ2⟩]
  nlinarith [Real.exp_le_exp.mpr (show 2 - 2 * τ ≤ 2 - 2 * σ by linarith)]
private lemma ex61_reach_mono {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (hle : φ0 t₁ ≤ φ0 t₂) :
    reachableSet ex61A ex61B ex61U t₁ 0 0 ⊆ reachableSet ex61A ex61B ex61U t₂ 0 0 := by
  rw [ex61_reachableSet_eq_Icc ht₁, ex61_reachableSet_eq_Icc ht₂]
  exact Set.image_mono (Icc_subset_Icc (by linarith) hle)
/-- Complete summary of the `Claim` of Example 6.1 (`main.tex`, lines 1808–1827). -/
theorem ex61_claim_summary :
    (∀ τ ∈ Ico (0 : ℝ) 2, StrictMono fun k : ℕ ↦ reachableSet ex61A ex61B ex61U
      (2 * (k : ℝ) + τ) 0 0) ∧ (∀ k : ℕ, MonotoneOn (fun τ : ℝ ↦ reachableSet ex61A ex61B ex61U
      (2 * (k : ℝ) + τ) 0 0) (Icc 0 1)) ∧ (∀ k : ℕ, AntitoneOn (fun τ : ℝ ↦
      reachableSet ex61A ex61B ex61U (2 * (k : ℝ) + τ) 0 0) (Icc 1 2)) ∧ (∀ τ ∈ Ico (0 : ℝ) 2,
      reachablePeriodUnion ex61A ex61B ex61U 2 τ 0 =
        euc1 '' Ioo (-ex61R τ / (1 - Real.exp (-3))) (ex61R τ / (1 - Real.exp (-3)))) := by
  refine ⟨fun τ hτ k₁ k₂ hlt ↦ ?_, fun k σ hσ τ hτ hστ ↦ ex61_reach_mono
      (add_nonneg (by positivity) hσ.1) (add_nonneg (by positivity) (hσ.1.trans hστ))
      (ex61_tau_mono_Icc_zero_one k hσ.1 hστ hτ.2), fun k σ hσ τ hτ hστ ↦ ex61_reach_mono
      (add_nonneg (by positivity) (zero_le_one.trans (hσ.1.trans hστ)))
      (add_nonneg (by positivity) (zero_le_one.trans hσ.1))
      (ex61_tau_anti_Icc_one_two k hσ.1 hστ hτ.2), fun τ hτ ↦ ex61_reachablePeriodUnion_eq hτ⟩
  have hmono := ex61_k_strictMono ⟨hτ.1, hτ.2.le⟩ hlt
  have hnn1 : 0 ≤ 2 * (k₁ : ℝ) + τ := add_nonneg (by positivity) hτ.1
  have hnn2 : 0 ≤ 2 * (k₂ : ℝ) + τ := add_nonneg (by positivity) hτ.1
  refine ssubset_iff_subset_ne.mpr ⟨ex61_reach_mono hnn1 hnn2 hmono.le, fun heq ↦ ?_⟩
  dsimp only at heq; rw [ex61_reachableSet_eq_Icc hnn1, ex61_reachableSet_eq_Icc hnn2] at heq
  have h0c : 0 ≤ φ0 (2 * (k₂ : ℝ) + τ) := by
    simpa [controlTrajectory_zero_control] using (ex61_comparison_and_symm hnn2 0
      (zero_mem_admissibleControls (mem_ex61U_iff.mpr (by simp)))).2.2
  obtain ⟨r, hr, hr_eq⟩ := heq.symm ▸ Set.mem_image_of_mem euc1
    (Set.mem_Icc.mpr ⟨by linarith, le_rfl⟩)
  have hreq := congrArg (fun v : Euc 1 ↦ v 0) hr_eq
  simp only [euc1_apply] at hreq; linarith [hr.2]

end Example61

end Papers.arxiv_2212_05308
