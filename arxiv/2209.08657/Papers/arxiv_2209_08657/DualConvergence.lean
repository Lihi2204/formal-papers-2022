module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Owen Shen, "Online Regenerative Learning", arXiv:2209.08657 (v2), https://arxiv.org/abs/2209.08657.
Original paper copyright (c) 2022 Owen Shen, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2209_08657.DiscreteRegenerative
public import Papers.arxiv_2209_08657.DualConcentration
public import Papers.arxiv_2209_08657.DualConcentrationUniform
import Papers.arxiv_2209_08657.TailIntegrals
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Independence.InfinitePi

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Regenerative and I.I.D. Dual Convergence for Online Linear Programming

Proof of the Regenerative Dual Convergence Theorem (`dual_convergence_regenerative`, Theorems Q5 /
1.2 / 3.7), the i.i.d. Online Linear Programming specialization (`IsIIDOLP`,
`IsIIDOLP.to_isRegenerativeOLP`, `dual_convergence_iid`, Theorem 3.3), and 2-dimensional
non-vacuity witnesses (`exists_isIIDOLP_dimTwo`, `exists_isRegenerativeOLP_dimTwo`) for Owen Shen,
*Online Regenerative Learning* (`arXiv:2209.08657v2`), under standard Lean axioms.

## Main declarations
- Regenerative convergence: `dual_convergence_regenerative`.
- I.I.D. OLP specialization: `IsIIDOLP`, `iidRegenMeasure`, `iidRegenMeasure_def`,
  `measurePreserving_fst_iidRegenMeasure`, `iidRegenProcess`, `iidRegenProcess_cycleLen`,
  `iidRegenProcess_cycleVal_zero`, `iidRegenProcess_cycleVal_succ`, `iidRegenProcess_value`,
  `IsIIDOLP.to_isRegenerativeOLP`, `dual_convergence_iid`.
- Non-vacuity witnesses: `exists_isIIDOLP_dimTwo`, `exists_isRegenerativeOLP_dimTwo`.

## Source correspondence
Anchored to `main.tex` (`arXiv:2209.08657v2`):
- Dual Convergence Theorem for Regenerative Processes (L219–229, L475–485, L564–573, L1435–1487):
  `dual_convergence_regenerative`.
- I.I.D. OLP Assumptions 3.1–3.2 (L397–419) and Dual Convergence Theorem 3.3
  (L422–430): `IsIIDOLP`, `IsIIDOLP.to_isRegenerativeOLP`, `dual_convergence_iid`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_08657

open Finset Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

universe u

/-! ### 1. Regenerative Dual Convergence Theorem -/

section RegenerativeDualConvergence

private lemma norm_le_div_of_mem_omegaP {m : ℕ} {d_under rbar : ℝ}
    {p : EuclideanSpace ℝ (Fin m)} (hd_pos : 0 < d_under) (hrbar : 0 ≤ rbar)
    (hp : p ∈ omegaP d_under rbar) : ‖p‖ ≤ rbar / d_under := by
  rw [mem_omegaP_iff] at hp
  refine le_of_sq_le_sq ?_ (div_nonneg hrbar hd_pos.le)
  rw [EuclideanSpace.real_norm_sq_eq]
  exact (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ hp.1 i).trans
    (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ hp.1 i) hp.2 2)

private lemma min_one_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min 1 (a + b) ≤ min 1 a + min 1 b := by
  rcases le_total a 1 with ha1 | ha1 <;> rcases le_total b 1 with hb1 | hb1
  · exact (min_le_right _ _).trans (by rw [min_eq_right ha1, min_eq_right hb1])
  · exact (min_le_left _ _).trans (by rw [min_eq_left hb1]; linarith [le_min zero_le_one ha])
  · exact (min_le_left _ _).trans (by rw [min_eq_left ha1]; linarith [le_min zero_le_one hb])
  · exact (min_le_left _ _).trans (by rw [min_eq_left ha1, min_eq_left hb1]; norm_num)

private lemma integrableOn_Ioc_zero_bound {f : ℝ → ℝ} {M B : ℝ}
    (hf : Measurable f) (h0 : ∀ u ∈ Ioc 0 M, 0 ≤ f u) (hB : ∀ u ∈ Ioc 0 M, f u ≤ B) :
    IntegrableOn f (Ioc 0 M) := by
  refine Integrable.mono' (integrableOn_const (C := B) (hs := measure_Ioc_lt_top.ne))
    hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [Real.norm_of_nonneg (h0 u hu)]; exact hB u hu

private lemma dual_conv_tail_bound
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m n T : ℕ} {P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T}
    {d pStar : EuclideanSpace ℝ (Fin m)} {d_under d_bar rbar abar lamMin lamDens muDens : ℝ}
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens)
    (hm : 1 ≤ m) (hn : 1 ≤ n) {u : ℝ} (hu : 0 < u) :
    let κ : ℝ := (2 * abar + 1 +
      Real.sqrt ((2 * abar + 1) ^ 2 + lamDens * lamMin / 8)) / (lamDens * lamMin / 16)
    let c₁ : ℝ := 1 / (4 * κ ^ 2 * abar ^ 2 * (T : ℝ) ^ 2)
    let c₂ : ℝ := 1 / (κ ^ 2 * (T : ℝ) ^ 2)
    let K₁ : ℝ := dualConcDepthCoeff d_under rbar lamDens lamMin muDens abar
    let K₂ : ℝ := max κ 1
    let pHat : Ω → EuclideanSpace ℝ (Fin m) := fun ω ↦
      olpDualOptSelector d d_under rbar
        (fun j : Fin n ↦ (P.value j.1 ω).1) (fun j : Fin n ↦ (P.value j.1 ω).2)
    μ.real {ω | u < ‖pHat ω - pStar‖ ^ 2} ≤
      min 1 ((2 * Real.exp 2 * (m : ℝ)) * Real.exp (-c₁ * (n : ℝ) * u / (m : ℝ))) +
        min 1 ((2 * Real.exp 2) * Real.exp (-c₂ * (n : ℝ) * u) *
          (K₁ * (1 + max (Real.log (K₂ * Real.sqrt m / Real.sqrt u)) 0)) ^ m) := by
  intro κ c₁ c₂ K₁ K₂ pHat
  have hlamP : 0 < lamDens * lamMin / 16 := div_pos (mul_pos hOLP.hlamDens_pos hOLP.hlamMin_pos)
    (by norm_num)
  have hκ_pos : 0 < κ :=
    div_pos (add_pos_of_pos_of_nonneg (by linarith [hOLP.habar_pos]) (Real.sqrt_nonneg _)) hlamP
  set ε : ℝ := Real.sqrt u / κ
  have hε_pos : 0 < ε := div_pos (Real.sqrt_pos.mpr hu) hκ_pos
  set g : EuclideanSpace ℝ (Fin m) :=
    cycleDualSubgrad d (fun j ω' ↦ (P.cycleVal 0 ω' (j - 1)).1)
      (fun j ω' ↦ (P.cycleVal 0 ω' (j - 1)).2) (P.cycleLen 0) μ pStar
  set sAvg : Ω → EuclideanSpace ℝ (Fin m) := fun ω ↦
    (1 / (n : ℝ)) • ∑ t ∈ Finset.range n,
      olpSubgrad d pStar (P.value t ω).1 (P.value t ω).2
  let E1 : Set Ω := {ω | ‖sAvg ω - g‖ < ε}
  obtain ⟨G, _hG_meas, hG_sub, hGc, h2N⟩ :=
    prop_Q4_uniform_quadratic_lower_bad hOLP hn hε_pos
  have hsub : {ω | u < ‖pHat ω - pStar‖ ^ 2} ⊆ E1ᶜ ∪ Gᶜ := by
    intro ω hω_gt
    by_contra hnot
    rw [Set.mem_union, Set.mem_compl_iff, Set.mem_compl_iff, not_or, not_not, not_not] at hnot
    obtain ⟨hE1, hG⟩ := hnot
    have hpHat_mem : pHat ω ∈ omegaP d_under rbar :=
      olpDualOptSelector_mem_omegaP d hOLP.hd_under_pos hOLP.hrbar_pos.le _ _
    have hobj_le :
        olpDualObj d (fun j : Fin n ↦ (P.value j.1 ω).1) (fun j : Fin n ↦ (P.value j.1 ω).2)
            (pHat ω) -
          olpDualObj d (fun j : Fin n ↦ (P.value j.1 ω).1) (fun j : Fin n ↦ (P.value j.1 ω).2)
            pStar ≤ 0 :=
      sub_nonpos.mpr (olpDualOptSelector_le_of_mem_omegaP d hOLP.hd_under_pos hOLP.hrbar_pos.le
        _ _ hOLP.pStar_mem_omegaP)
    have hdecomp := olpDualObj_sub_eq hn d (fun j : Fin n ↦ (P.value j.1 ω).1)
      (fun j : Fin n ↦ (P.value j.1 ω).2) (pHat ω) pStar
    have hsAvg_eq :
        (1 / (n : ℝ)) • ∑ j : Fin n, olpSubgrad d pStar (P.value j.1 ω).1 (P.value j.1 ω).2 =
          sAvg ω := by
      congr 1
      exact Fin.sum_univ_eq_sum_range (fun t ↦ olpSubgrad d pStar (P.value t ω).1 (P.value t ω).2) n
    have hker_eq :
        (1 / (n : ℝ)) * ∑ j : Fin n,
            secondOrderKernel (P.value j.1 ω).1 (pHat ω) pStar (P.value j.1 ω).2 =
          (1 / (n : ℝ)) * ∑ t ∈ Finset.range n,
            secondOrderKernel (P.value t ω).1 (pHat ω) pStar (P.value t ω).2 := by
      congr 1
      exact Fin.sum_univ_eq_sum_range
        (fun t ↦ secondOrderKernel (P.value t ω).1 (pHat ω) pStar (P.value t ω).2) n
    have hg_nonneg : 0 ≤ ⟪g, pHat ω - pStar⟫_ℝ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
      have hp_nn : 0 ≤ pHat ω i := (mem_omegaP_iff.mp hpHat_mem).1 i
      have hg_i : 0 ≤ g i := hOLP.subgrad_nonneg i
      have hcomp : pStar i * g i = 0 := hOLP.subgrad_comp i
      rw [sub_mul, hcomp, sub_zero]
      exact mul_nonneg hp_nn hg_i
    have hlin_ge : -ε * ‖pStar - pHat ω‖ ≤ ⟪sAvg ω, pHat ω - pStar⟫_ℝ := by
      have hcs : |⟪sAvg ω - g, pHat ω - pStar⟫_ℝ| ≤ ‖sAvg ω - g‖ * ‖pHat ω - pStar‖ :=
        abs_real_inner_le_norm _ _
      have hE1' : ‖sAvg ω - g‖ < ε := hE1
      have hmul : ‖sAvg ω - g‖ * ‖pHat ω - pStar‖ ≤ ε * ‖pStar - pHat ω‖ := by
        rw [norm_sub_rev (pHat ω) pStar]
        exact mul_le_mul_of_nonneg_right hE1'.le (norm_nonneg _)
      have hneg := (abs_le.mp (hcs.trans hmul)).1
      rw [show ⟪sAvg ω, pHat ω - pStar⟫_ℝ =
          ⟪sAvg ω - g, pHat ω - pStar⟫_ℝ + ⟪g, pHat ω - pStar⟫_ℝ by
        rw [inner_sub_left]; ring]
      linarith
    have hquad_ge := hG_sub hG (pHat ω) hpHat_mem
    have hquad_le0 : -ε ^ 2 - (2 * abar + 1) * ε * ‖pStar - pHat ω‖ +
        (lamDens * lamMin / 32) * ‖pStar - pHat ω‖ ^ 2 ≤ 0 := by
      rw [hsAvg_eq, hker_eq] at hdecomp
      linarith
    have hroot := norm_sub_le_kappa_mul_eps hOLP.hlamDens_pos hOLP.hlamMin_pos hε_pos.le hquad_le0
    have hκ_eq : ((2 * abar + 1 +
        Real.sqrt ((2 * abar + 1) ^ 2 + lamDens * lamMin / 8)) /
        (lamDens * lamMin / 16)) * ε = Real.sqrt u := by
      change κ * (Real.sqrt u / κ) = Real.sqrt u
      field_simp [hκ_pos.ne']
    rw [hκ_eq] at hroot
    have hsq : ‖pHat ω - pStar‖ ^ 2 ≤ u := by
      rw [norm_sub_rev]
      calc ‖pStar - pHat ω‖ ^ 2 ≤ (Real.sqrt u) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hroot 2
        _ = u := Real.sq_sqrt hu.le
    exact absurd hsq (not_le.mpr hω_gt)
  have hQ3 : μ.real E1ᶜ ≤
      (2 * Real.exp 2 * (m : ℝ)) * Real.exp (-c₁ * (n : ℝ) * u / (m : ℝ)) := by
    have hE1c : E1ᶜ = {ω | ε ≤ ‖sAvg ω - g‖} := by ext ω; simp [E1]
    rw [hE1c]
    refine (prop_Q3_subgrad_conc hOLP hm hn hε_pos).trans_eq ?_
    have hε_sq : ε ^ 2 = u / κ ^ 2 := by
      dsimp only [ε]; rw [div_pow, Real.sq_sqrt hu.le]
    rw [hε_sq]
    congr 1; · ring
    congr 1; dsimp only [c₁]; ring
  set N := dualConcGridDepth d_under rbar lamDens lamMin muDens abar ε m
  have hQ4 : μ.real Gᶜ ≤ (2 * Real.exp 2) * Real.exp (-c₂ * (n : ℝ) * u) *
      (K₁ * (1 + max (Real.log (K₂ * Real.sqrt m / Real.sqrt u)) 0)) ^ m := by
    have hε_sq : ε ^ 2 = u / κ ^ 2 := by
      dsimp only [ε]; rw [div_pow, Real.sq_sqrt hu.le]
    have hexp_eq : Real.exp (-(n : ℝ) * ε ^ 2 / (T : ℝ) ^ 2) = Real.exp (-c₂ * (n : ℝ) * u) := by
      rw [hε_sq]; congr 1; dsimp only [c₂]; ring
    have hlog_le : Real.log (Real.sqrt m / ε) ≤ Real.log (K₂ * Real.sqrt m / Real.sqrt u) := by
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hratio_eq : Real.sqrt m / ε = κ * Real.sqrt m / Real.sqrt u := by
        dsimp only [ε]; rw [div_div_eq_mul_div, mul_comm (Real.sqrt m) κ]
      rw [hratio_eq]
      refine Real.log_le_log (by positivity) ?_
      refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg u)
      exact mul_le_mul_of_nonneg_right (le_max_left κ 1) (Real.sqrt_nonneg m)
    have hpow_le : (2 * (N : ℝ)) ^ m ≤
        (K₁ * (1 + max (Real.log (K₂ * Real.sqrt m / Real.sqrt u)) 0)) ^ m := by
      refine pow_le_pow_left₀ (by positivity) ?_ m
      refine h2N.trans (mul_le_mul_of_nonneg_left ?_ ?_)
      · linarith [max_le_max_right (0 : ℝ) hlog_le]
      · exact (by norm_num : (0 : ℝ) ≤ 4).trans
          (four_le_dualConcDepthCoeff hOLP.hlamDens_pos hOLP.hlamMin_pos hOLP.hmuDens_pos.le)
    calc μ.real Gᶜ ≤ 2 * Real.exp 2 * (2 * (N : ℝ)) ^ m *
          Real.exp (-(n : ℝ) * ε ^ 2 / (T : ℝ) ^ 2) := hGc
      _ = (2 * Real.exp 2) * Real.exp (-c₂ * (n : ℝ) * u) * (2 * (N : ℝ)) ^ m := by
          rw [hexp_eq]; ring
      _ ≤ (2 * Real.exp 2) * Real.exp (-c₂ * (n : ℝ) * u) *
          (K₁ * (1 + max (Real.log (K₂ * Real.sqrt m / Real.sqrt u)) 0)) ^ m := by
          gcongr
  have hmeas_le : μ.real {ω | u < ‖pHat ω - pStar‖ ^ 2} ≤ min 1 (μ.real E1ᶜ + μ.real Gᶜ) := by
    refine le_min ((measureReal_mono (Set.subset_univ _)).trans_eq (probReal_univ (μ := μ))) ?_
    exact (measureReal_mono hsub (measure_ne_top μ _)).trans (measureReal_union_le _ _)
  have hmin_mono : min 1 (μ.real E1ᶜ + μ.real Gᶜ) ≤
      min 1 ((2 * Real.exp 2 * (m : ℝ)) * Real.exp (-c₁ * (n : ℝ) * u / (m : ℝ))) +
        min 1 ((2 * Real.exp 2) * Real.exp (-c₂ * (n : ℝ) * u) *
          (K₁ * (1 + max (Real.log (K₂ * Real.sqrt m / Real.sqrt u)) 0)) ^ m) := by
    refine (min_one_add_le measureReal_nonneg measureReal_nonneg).trans ?_
    exact add_le_add (min_le_min le_rfl hQ3) (min_le_min le_rfl hQ4)
  exact hmeas_le.trans hmin_mono

/-- **Regenerative Dual Convergence Theorem** (Theorems 1.2 / 3.7 / Q5 of Shen 2022):
under standing assumptions 1*–3* (`IsRegenerativeOLP`), there exists a constant `C > 0` depending
only on `(d_under, rbar, abar, lamMin, lamDens, muDens, T)` such that for all `d_bar`, `m ≥ 2`,
`n ≥ max m 3`, and every compatible regenerative OLP instance,
`E[‖p_n* - p*‖₂²] ≤ C m log m log (log n) / n` and
`E[‖p_n* - p*‖₂] ≤ C √(m log m log (log n) / n)`. -/
theorem dual_convergence_regenerative {d_under rbar abar lamMin lamDens muDens : ℝ} {T : ℕ}
    (hd_under : 0 < d_under) (hrbar : 0 < rbar) (habar : 0 < abar) (hlamMin : 0 < lamMin)
    (hlamDens : 0 < lamDens) (hmuDens : 0 < muDens) (hT : 1 ≤ T) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {d_bar : ℝ} {m n : ℕ}, 2 ≤ m → max m 3 ≤ n →
        ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
          (P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T)
          (d pStar : EuclideanSpace ℝ (Fin m)),
          IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens →
          (∫ ω, ‖olpDualOptSelector d d_under rbar
              (fun j : Fin n ↦ (P.value j.1 ω).1)
              (fun j : Fin n ↦ (P.value j.1 ω).2) - pStar‖ ^ 2 ∂μ ≤
            C * ((m : ℝ) * Real.log m * Real.log (Real.log n) / (n : ℝ))) ∧
          (∫ ω, ‖olpDualOptSelector d d_under rbar
              (fun j : Fin n ↦ (P.value j.1 ω).1)
              (fun j : Fin n ↦ (P.value j.1 ω).2) - pStar‖ ∂μ ≤
            C * Real.sqrt ((m : ℝ) * Real.log m * Real.log (Real.log n) / (n : ℝ))) := by
  let κ : ℝ := (2 * abar + 1 +
    Real.sqrt ((2 * abar + 1) ^ 2 + lamDens * lamMin / 8)) / (lamDens * lamMin / 16)
  have hlamP : 0 < lamDens * lamMin / 16 := div_pos (mul_pos hlamDens hlamMin) (by norm_num)
  have hκ_pos : 0 < κ := by dsimp only [κ]; positivity
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  let B : ℝ := 2 * (rbar / d_under)
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  let M_lim : ℝ := B ^ 2
  have hM_nn : 0 ≤ M_lim := sq_nonneg B
  let c₁ : ℝ := 1 / (4 * κ ^ 2 * abar ^ 2 * (T : ℝ) ^ 2)
  let c₂ : ℝ := 1 / (κ ^ 2 * (T : ℝ) ^ 2)
  let A : ℝ := 2 * Real.exp 2
  have hc₁ : 0 < c₁ := by dsimp only [c₁]; positivity
  have hc₂ : 0 < c₂ := by dsimp only [c₂]; positivity
  have hA : 1 ≤ A := by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)]
  let K₁ : ℝ := dualConcDepthCoeff d_under rbar lamDens lamMin muDens abar
  have hK₁ : 1 ≤ K₁ :=
    (by norm_num : (1 : ℝ) ≤ 4).trans (four_le_dualConcDepthCoeff hlamDens hlamMin hmuDens.le)
  let K₂ : ℝ := max κ 1
  have hK₂ : 1 ≤ K₂ := le_max_right κ 1
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := integral_min_one_mul_exp_div_le hc₁ hA hM_nn
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := integral_min_one_exp_mul_log_pow_le hc₂ hA hK₁ hK₂ hM_nn
  let C_sq : ℝ := C₁ + C₂
  have hC_sq_pos : 0 < C_sq := add_pos hC₁_pos hC₂_pos
  let C : ℝ := max C_sq (Real.sqrt C_sq)
  have hC_pos : 0 < C := lt_of_lt_of_le hC_sq_pos (le_max_left _ _)
  refine ⟨C, hC_pos, fun {d_bar m n} hm hn {Ω} _ {μ} _ P d pStar hOLP ↦ ?_⟩
  have hm1 : 1 ≤ m := by omega
  have hn1 : 1 ≤ n := by omega
  let pHat : Ω → EuclideanSpace ℝ (Fin m) := fun ω ↦
    olpDualOptSelector d d_under rbar
      (fun j : Fin n ↦ (P.value j.1 ω).1) (fun j : Fin n ↦ (P.value j.1 ω).2)
  let X : Ω → ℝ := fun ω ↦ ‖pHat ω - pStar‖
  have hpHat_meas : Measurable pHat := by
    have hz : Measurable (fun ω : Ω ↦
        ((fun j : Fin n ↦ (P.value j.1 ω).1), (fun j : Fin n ↦ (P.value j.1 ω).2))) :=
      (measurable_pi_iff.mpr fun j : Fin n ↦
          measurable_fst.comp (P.measurable_value j.1)).prodMk
        (measurable_pi_iff.mpr fun j : Fin n ↦
          measurable_snd.comp (P.measurable_value j.1))
    exact (measurable_olpDualOptSelector d d_under rbar).comp hz
  have hX_meas : Measurable X := continuous_norm.measurable.comp (hpHat_meas.sub measurable_const)
  have hX_nn : ∀ ω, 0 ≤ X ω := fun ω ↦ norm_nonneg _
  have hX_le : ∀ ω, X ω ≤ B := fun ω ↦ by
    have hp1 : ‖pHat ω‖ ≤ rbar / d_under :=
      norm_le_div_of_mem_omegaP hd_under hrbar.le
        (olpDualOptSelector_mem_omegaP d hd_under hrbar.le _ _)
    have hp2 : ‖pStar‖ ≤ rbar / d_under :=
      norm_le_div_of_mem_omegaP hd_under hrbar.le hOLP.pStar_mem_omegaP
    exact (norm_sub_le (pHat ω) pStar).trans (by dsimp only [B]; linarith)
  let f : ℝ → ℝ := fun u ↦ μ.real {ω | u < (X ω) ^ 2}
  let t₁ : ℝ → ℝ := fun u ↦ min 1 ((A * (m : ℝ)) * Real.exp (-c₁ * (n : ℝ) * u / (m : ℝ)))
  let t₂ : ℝ → ℝ := fun u ↦ min 1 (A * Real.exp (-c₂ * (n : ℝ) * u) *
    (K₁ * (1 + max (Real.log (K₂ * Real.sqrt m / Real.sqrt u)) 0)) ^ m)
  have hf_anti : Antitone f := fun u₁ u₂ hu ↦
    measureReal_mono (fun _ hω ↦ hu.trans_lt hω) (measure_ne_top μ _)
  have hf_int : IntegrableOn f (Ioc 0 M_lim) :=
    integrableOn_Ioc_zero_bound hf_anti.measurable (fun _ _ ↦ measureReal_nonneg)
      fun _ _ ↦ (measureReal_mono (Set.subset_univ _)).trans_eq (probReal_univ (μ := μ))
  have ht₁_int : IntegrableOn t₁ (Ioc 0 M_lim) :=
    integrableOn_Ioc_zero_bound (by dsimp only [t₁]; fun_prop)
      (fun _ _ ↦ le_min zero_le_one (by positivity)) (fun _ _ ↦ min_le_left _ _)
  have ht₂_int : IntegrableOn t₂ (Ioc 0 M_lim) :=
    integrableOn_Ioc_zero_bound (by dsimp only [t₂]; fun_prop)
      (fun u _ ↦ le_min zero_le_one (mul_nonneg (by positivity)
        (pow_nonneg (mul_nonneg (by linarith)
          (by linarith [le_max_right (Real.log (K₂ * Real.sqrt m / Real.sqrt u)) 0])) _)))
      (fun _ _ ↦ min_le_left _ _)
  have hlayer : ∫ ω, (X ω) ^ 2 ∂μ = ∫ u in Ioc 0 M_lim, f u :=
    integral_sq_le_integral_tail hX_meas hX_nn hX_le
  have hmono : ∫ u in Ioc 0 M_lim, f u ≤ ∫ u in Ioc 0 M_lim, (t₁ u + t₂ u) :=
    setIntegral_mono_on hf_int (ht₁_int.add ht₂_int) measurableSet_Ioc fun u hu ↦
      dual_conv_tail_bound hOLP hm1 hn1 hu.1
  have hadd : ∫ u in Ioc 0 M_lim, (t₁ u + t₂ u) =
      (∫ u in Ioc 0 M_lim, t₁ u) + ∫ u in Ioc 0 M_lim, t₂ u :=
    integral_add ht₁_int ht₂_int
  let S : ℝ := (m : ℝ) * Real.log m * Real.log (Real.log n) / (n : ℝ)
  have hS_nn : 0 ≤ S := by
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right m 3) hn
    have hlm : 0 ≤ Real.log m := (Real.log_pos (by linarith)).le
    have hln : 1 < Real.log n := by
      have hexp1 : Real.exp 1 < (n : ℝ) := by linarith [Real.exp_one_lt_d9]
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp1
    have hlln : 0 ≤ Real.log (Real.log n) := (Real.log_pos hln).le
    dsimp only [S]; positivity
  have hL2 : ∫ ω, (X ω) ^ 2 ∂μ ≤ C_sq * S := by
    have h1 : (∫ u in Ioc 0 M_lim, t₁ u) ≤ C₁ * S := hC₁ hm hn
    have h2 : (∫ u in Ioc 0 M_lim, t₂ u) ≤ C₂ * S := hC₂ hm hn
    calc ∫ ω, (X ω) ^ 2 ∂μ = ∫ u in Ioc 0 M_lim, f u := hlayer
      _ ≤ ∫ u in Ioc 0 M_lim, (t₁ u + t₂ u) := hmono
      _ = (∫ u in Ioc 0 M_lim, t₁ u) + ∫ u in Ioc 0 M_lim, t₂ u := hadd
      _ ≤ C₁ * S + C₂ * S := add_le_add h1 h2
      _ = C_sq * S := by dsimp only [C_sq]; ring
  have hL2_C : ∫ ω, (X ω) ^ 2 ∂μ ≤ C * S :=
    hL2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hS_nn)
  have hL1 : ∫ ω, X ω ∂μ ≤ C * Real.sqrt S := by
    calc ∫ ω, X ω ∂μ ≤ Real.sqrt (∫ ω, (X ω) ^ 2 ∂μ) :=
          integral_le_sqrt_integral_sq hX_meas hX_nn hX_le
      _ ≤ Real.sqrt (C_sq * S) := Real.sqrt_le_sqrt hL2
      _ = Real.sqrt C_sq * Real.sqrt S := Real.sqrt_mul hC_sq_pos.le S
      _ ≤ C * Real.sqrt S :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg S)
  exact ⟨hL2_C, hL1⟩

private lemma setIntegral_Ioc_split_exp_le_dc {f : ℝ → ℝ} {M u₀ B r : ℝ}
    (hM : 0 ≤ M) (hu₀ : 0 ≤ u₀) (hB : 0 ≤ B) (hr : 0 < r) (hf : Measurable f)
    (h0 : ∀ u ∈ Ioc 0 M, 0 ≤ f u) (h1 : ∀ u ∈ Ioc 0 M, f u ≤ 1)
    (hdom : ∀ u ∈ Ioc u₀ M, f u ≤ B * Real.exp (-r * u)) :
    ∫ u in Ioc 0 M, f u ≤ u₀ + B * Real.exp (-r * u₀) / r := by
  by_cases hMu : M ≤ u₀
  · have hleft : ∫ u in Ioc 0 M, f u ≤ M := by
      have hint := integrableOn_Ioc_zero_bound hf h0 h1
      calc ∫ u in Ioc 0 M, f u ≤ ∫ _ in Ioc 0 M, (1 : ℝ) :=
            setIntegral_mono_on hint (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              measurableSet_Ioc h1
        _ = M := by
            rw [setIntegral_const, Measure.real, Real.volume_Ioc,
              ENNReal.toReal_ofReal (sub_nonneg.mpr hM), smul_eq_mul, sub_zero, mul_one]
    exact hleft.trans (le_add_of_le_of_nonneg hMu (by positivity))
  · push Not at hMu
    have hint := integrableOn_Ioc_zero_bound hf h0 h1
    rw [(Ioc_union_Ioc_eq_Ioc hu₀ hMu.le).symm, setIntegral_union
      (disjoint_left.mpr fun (_ : ℝ) (hx : _ ∈ Ioc 0 u₀) (hy : _ ∈ Ioc u₀ M) ↦
        (hx.2.trans_lt hy.1).false) measurableSet_Ioc
      (hint.mono_set (Ioc_subset_Ioc_right hMu.le)) (hint.mono_set (Ioc_subset_Ioc_left hu₀))]
    have hleft : ∫ u in Ioc 0 u₀, f u ≤ u₀ := by
      have h0' : ∀ u ∈ Ioc 0 u₀, 0 ≤ f u := fun u hu ↦ h0 u ⟨hu.1, hu.2.trans hMu.le⟩
      have h1' : ∀ u ∈ Ioc 0 u₀, f u ≤ 1 := fun u hu ↦ h1 u ⟨hu.1, hu.2.trans hMu.le⟩
      calc ∫ u in Ioc 0 u₀, f u ≤ ∫ _ in Ioc 0 u₀, (1 : ℝ) :=
            setIntegral_mono_on (integrableOn_Ioc_zero_bound hf h0' h1')
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc h1'
        _ = u₀ := by
            rw [setIntegral_const, Measure.real, Real.volume_Ioc,
              ENNReal.toReal_ofReal (sub_nonneg.mpr hu₀), smul_eq_mul, sub_zero, mul_one]
    have hderiv : ∀ x ∈ Ici u₀,
        HasDerivAt (fun y : ℝ ↦ -Real.exp (-r * y) / r) (Real.exp (-r * x)) x := fun x _ ↦
      (((hasDerivAt_id x).const_mul (-r)).exp.neg.div_const r).congr_deriv (by simp [hr.ne'])
    have htend : Tendsto (fun y : ℝ ↦ -Real.exp (-r * y) / r) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hr))).neg.div_const r
    have heval : ∫ x in Ioi u₀, Real.exp (-r * x) = Real.exp (-r * u₀) / r := by
      rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun _ _ ↦ (Real.exp_pos _).le) htend]; ring
    have hg_int : IntegrableOn (fun u ↦ B * Real.exp (-r * u)) (Ioi u₀) :=
      (exp_neg_integrableOn_Ioi u₀ hr).const_mul B
    have hright : ∫ u in Ioc u₀ M, f u ≤ B * Real.exp (-r * u₀) / r := calc
      ∫ u in Ioc u₀ M, f u ≤ ∫ u in Ioc u₀ M, B * Real.exp (-r * u) :=
        setIntegral_mono_on (hint.mono_set (Ioc_subset_Ioc_left hu₀))
          (hg_int.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc hdom
      _ ≤ ∫ u in Ioi u₀, B * Real.exp (-r * u) :=
        setIntegral_mono_set hg_int (Eventually.of_forall fun _ ↦ by positivity)
          Ioc_subset_Ioi_self.eventuallySubset
      _ = B * Real.exp (-r * u₀) / r := by rw [integral_const_mul, heval, mul_div_assoc]
    exact add_le_add hleft hright

/-- **1-Dimensional Regenerative Dual Convergence Theorem**: for `m = 1` and `n ≥ 3`,
under standing assumptions 1*–3* (`IsRegenerativeOLP`), there exists `C > 0` depending only on
`(d_under, rbar, abar, lamMin, lamDens, muDens, T)` such that
`E[‖p_n* - p*‖₂²] ≤ C log (log n) / n` and `E[‖p_n* - p*‖₂] ≤ C √(log (log n) / n)`. -/
theorem dual_convergence_regenerative_one {d_under rbar abar lamMin lamDens muDens : ℝ} {T : ℕ}
    (hd_under : 0 < d_under) (hrbar : 0 < rbar) (habar : 0 < abar) (hlamMin : 0 < lamMin)
    (hlamDens : 0 < lamDens) (hmuDens : 0 < muDens) (hT : 1 ≤ T) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {d_bar : ℝ} {n : ℕ}, 3 ≤ n →
        ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
          (P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin 1) × ℝ) T)
          (d pStar : EuclideanSpace ℝ (Fin 1)),
          IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens →
          (∫ ω, ‖olpDualOptSelector d d_under rbar
              (fun j : Fin n ↦ (P.value j.1 ω).1)
              (fun j : Fin n ↦ (P.value j.1 ω).2) - pStar‖ ^ 2 ∂μ ≤
            C * (Real.log (Real.log n) / (n : ℝ))) ∧
          (∫ ω, ‖olpDualOptSelector d d_under rbar
              (fun j : Fin n ↦ (P.value j.1 ω).1)
              (fun j : Fin n ↦ (P.value j.1 ω).2) - pStar‖ ∂μ ≤
            C * Real.sqrt (Real.log (Real.log n) / (n : ℝ))) := by
  let κ : ℝ := (2 * abar + 1 +
    Real.sqrt ((2 * abar + 1) ^ 2 + lamDens * lamMin / 8)) / (lamDens * lamMin / 16)
  have hlamP : 0 < lamDens * lamMin / 16 := div_pos (mul_pos hlamDens hlamMin) (by norm_num)
  have hκ_pos : 0 < κ := by dsimp only [κ]; positivity
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  let B : ℝ := 2 * (rbar / d_under)
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  let M_lim : ℝ := B ^ 2
  have hM_nn : 0 ≤ M_lim := sq_nonneg B
  let c₁ : ℝ := 1 / (4 * κ ^ 2 * abar ^ 2 * (T : ℝ) ^ 2)
  let c₂ : ℝ := 1 / (κ ^ 2 * (T : ℝ) ^ 2)
  let A : ℝ := 2 * Real.exp 2
  have hc₁ : 0 < c₁ := by dsimp only [c₁]; positivity
  have hc₂ : 0 < c₂ := by dsimp only [c₂]; positivity
  have hA : 1 ≤ A := by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)]
  let K₁ : ℝ := dualConcDepthCoeff d_under rbar lamDens lamMin muDens abar
  have hK₁ : 1 ≤ K₁ :=
    (by norm_num : (1 : ℝ) ≤ 4).trans (four_le_dualConcDepthCoeff hlamDens hlamMin hmuDens.le)
  let K₂ : ℝ := max κ 1
  have hK₂ : 1 ≤ K₂ := le_max_right κ 1
  have hlog3_gt1 : 1 < Real.log 3 := by
    have hexp1 : Real.exp 1 < (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp1
  have hll3_pos : 0 < Real.log (Real.log 3) := Real.log_pos hlog3_gt1
  let L₂ : ℝ := 1 + Real.log (K₂ * Real.sqrt (c₂ / 2) + 1)
  have hL₂_ge1 : 1 ≤ L₂ := by
    dsimp only [L₂]
    linarith [Real.log_nonneg (le_add_of_nonneg_left (by positivity) :
      (1 : ℝ) ≤ K₂ * Real.sqrt (c₂ / 2) + 1)]
  let C_t1 : ℝ := A / (c₁ * Real.log (Real.log 3))
  let C_t2 : ℝ := max (20 * M_lim / Real.log (Real.log 3))
    (2 / c₂ + A * K₁ * (L₂ + 1) / c₂)
  let C_sq : ℝ := C_t1 + C_t2
  have hC_sq_pos : 0 < C_sq := by
    have h1 : 0 < C_t1 := by dsimp only [C_t1]; positivity
    have h2 : 0 < C_t2 := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    exact add_pos h1 h2
  let C : ℝ := max C_sq (Real.sqrt C_sq)
  have hC_pos : 0 < C := lt_of_lt_of_le hC_sq_pos (le_max_left _ _)
  refine ⟨C, hC_pos, fun {d_bar n} hn {Ω} _ {μ} _ P d pStar hOLP ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  let pHat : Ω → EuclideanSpace ℝ (Fin 1) := fun ω ↦
    olpDualOptSelector d d_under rbar
      (fun j : Fin n ↦ (P.value j.1 ω).1) (fun j : Fin n ↦ (P.value j.1 ω).2)
  let X : Ω → ℝ := fun ω ↦ ‖pHat ω - pStar‖
  have hpHat_meas : Measurable pHat := by
    have hz : Measurable (fun ω : Ω ↦
        ((fun j : Fin n ↦ (P.value j.1 ω).1), (fun j : Fin n ↦ (P.value j.1 ω).2))) :=
      (measurable_pi_iff.mpr fun j : Fin n ↦
          measurable_fst.comp (P.measurable_value j.1)).prodMk
        (measurable_pi_iff.mpr fun j : Fin n ↦
          measurable_snd.comp (P.measurable_value j.1))
    exact (measurable_olpDualOptSelector d d_under rbar).comp hz
  have hX_meas : Measurable X := continuous_norm.measurable.comp (hpHat_meas.sub measurable_const)
  have hX_nn : ∀ ω, 0 ≤ X ω := fun ω ↦ norm_nonneg _
  have hX_le : ∀ ω, X ω ≤ B := fun ω ↦ by
    have hp1 : ‖pHat ω‖ ≤ rbar / d_under :=
      norm_le_div_of_mem_omegaP hd_under hrbar.le
        (olpDualOptSelector_mem_omegaP d hd_under hrbar.le _ _)
    have hp2 : ‖pStar‖ ≤ rbar / d_under :=
      norm_le_div_of_mem_omegaP hd_under hrbar.le hOLP.pStar_mem_omegaP
    exact (norm_sub_le (pHat ω) pStar).trans (by dsimp only [B]; linarith)
  let f : ℝ → ℝ := fun u ↦ μ.real {ω | u < (X ω) ^ 2}
  let t₁ : ℝ → ℝ := fun u ↦ min 1 (A * Real.exp (-c₁ * (n : ℝ) * u))
  let t₂ : ℝ → ℝ := fun u ↦ min 1 (A * Real.exp (-c₂ * (n : ℝ) * u) *
    (K₁ * (1 + max (Real.log (K₂ / Real.sqrt u)) 0)))
  have hf_anti : Antitone f := fun u₁ u₂ hu ↦
    measureReal_mono (fun _ hω ↦ hu.trans_lt hω) (measure_ne_top μ _)
  have hf_int : IntegrableOn f (Ioc 0 M_lim) :=
    integrableOn_Ioc_zero_bound hf_anti.measurable (fun _ _ ↦ measureReal_nonneg)
      fun _ _ ↦ (measureReal_mono (Set.subset_univ _)).trans_eq (probReal_univ (μ := μ))
  have ht₁_int : IntegrableOn t₁ (Ioc 0 M_lim) :=
    integrableOn_Ioc_zero_bound (by dsimp only [t₁]; fun_prop)
      (fun _ _ ↦ le_min zero_le_one (by positivity)) (fun _ _ ↦ min_le_left _ _)
  have ht₂_int : IntegrableOn t₂ (Ioc 0 M_lim) :=
    integrableOn_Ioc_zero_bound (by dsimp only [t₂]; fun_prop)
      (fun u _ ↦ le_min zero_le_one (mul_nonneg (by positivity)
        (mul_nonneg (by linarith)
          (by linarith [le_max_right (Real.log (K₂ / Real.sqrt u)) 0]))))
      (fun _ _ ↦ min_le_left _ _)
  have hlayer : ∫ ω, (X ω) ^ 2 ∂μ = ∫ u in Ioc 0 M_lim, f u :=
    integral_sq_le_integral_tail hX_meas hX_nn hX_le
  have hmono : ∫ u in Ioc 0 M_lim, f u ≤ ∫ u in Ioc 0 M_lim, (t₁ u + t₂ u) :=
    setIntegral_mono_on hf_int (ht₁_int.add ht₂_int) measurableSet_Ioc fun u hu ↦ by
      have htb := dual_conv_tail_bound hOLP le_rfl hn1 hu.1
      simpa [t₁, t₂, A, κ, c₁, c₂, K₁, K₂] using htb
  have hadd : ∫ u in Ioc 0 M_lim, (t₁ u + t₂ u) =
      (∫ u in Ioc 0 M_lim, t₁ u) + ∫ u in Ioc 0 M_lim, t₂ u :=
    integral_add ht₁_int ht₂_int
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlln_ge : Real.log (Real.log 3) ≤ Real.log (Real.log n) := by
    have hlog_mono : Real.log 3 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    exact Real.log_le_log (zero_lt_one.trans hlog3_gt1) hlog_mono
  let S : ℝ := Real.log (Real.log n) / (n : ℝ)
  have hS_nn : 0 ≤ S := div_nonneg (hll3_pos.le.trans hlln_ge) hn_pos.le
  have ht₁_le : ∫ u in Ioc 0 M_lim, t₁ u ≤ C_t1 * S := by
    have hsplit1 := setIntegral_Ioc_split_exp_le_dc (f := t₁) (B := A) hM_nn le_rfl (by positivity)
      (mul_pos hc₁ hn_pos) (by dsimp only [t₁]; fun_prop)
      (fun _ _ ↦ le_min zero_le_one (by positivity)) (fun _ _ ↦ min_le_left _ _)
      (fun u _ ↦ (min_le_right _ _).trans_eq
        (by rw [show -c₁ * (n : ℝ) * u = -(c₁ * (n : ℝ)) * u by ring]))
    simp only [zero_add, mul_zero, Real.exp_zero, mul_one] at hsplit1
    calc ∫ u in Ioc 0 M_lim, t₁ u ≤ A / (c₁ * (n : ℝ)) := hsplit1
      _ = (A / (c₁ * Real.log (Real.log 3))) * (Real.log (Real.log 3) / (n : ℝ)) := by
          field_simp [hc₁.ne', hll3_pos.ne', hn_pos.ne']
      _ ≤ C_t1 * S := by
          dsimp only [C_t1, S]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlln_ge hn_pos.le)
            (by positivity)
  have ht₂_le : ∫ u in Ioc 0 M_lim, t₂ u ≤ C_t2 * S := by
    by_cases hn21 : n < 21
    · have hle_M : ∫ u in Ioc 0 M_lim, t₂ u ≤ M_lim := calc
        ∫ u in Ioc 0 M_lim, t₂ u ≤ ∫ _ in Ioc 0 M_lim, (1 : ℝ) :=
          setIntegral_mono_on ht₂_int (integrableOn_const (hs := measure_Ioc_lt_top.ne))
            measurableSet_Ioc (fun _ _ ↦ min_le_left _ _)
        _ = M_lim := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal hM_nn, smul_eq_mul, mul_one]
      have hn_le20 : (n : ℝ) ≤ 20 := by exact_mod_cast (by omega : n ≤ 20)
      have hdiv_le : Real.log (Real.log 3) / 20 ≤ Real.log (Real.log n) / (n : ℝ) :=
        (div_le_div_of_nonneg_right hlln_ge (by norm_num)).trans
          (div_le_div_of_nonneg_left (hll3_pos.le.trans hlln_ge) hn_pos hn_le20)
      calc ∫ u in Ioc 0 M_lim, t₂ u ≤ M_lim := hle_M
        _ = (20 * M_lim / Real.log (Real.log 3)) * (Real.log (Real.log 3) / 20) := by
            field_simp [hll3_pos.ne']
        _ ≤ C_t2 * (Real.log (Real.log n) / (n : ℝ)) :=
            mul_le_mul (le_max_left _ _) hdiv_le (by positivity) (by positivity)
    · push Not at hn21
      have hlln_gt1 : 1 < Real.log (Real.log n) := by
        have hexp_e_lt : Real.exp (Real.exp 1) < (n : ℝ) := by
          have h1 : Real.exp 1 < (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
          have h2 : Real.exp (Real.exp 1) < Real.exp 3 := Real.exp_lt_exp.mpr (by linarith)
          have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
            rw [pow_three, ← Real.exp_add, ← Real.exp_add]; norm_num
          have h4 : (Real.exp 1) ^ 3 < (2.72 : ℝ) ^ 3 :=
            pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
          have h5 : (2.72 : ℝ) ^ 3 < 21 := by norm_num
          have h6 : (21 : ℝ) ≤ n := by exact_mod_cast hn21
          linarith
        have h1 : 1 < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
        have hln_gt_e : Real.exp 1 < Real.log n := by
          simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hexp_e_lt
        simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hln_gt_e
      have hln_gt1 : 1 < Real.log n := by
        have hexp1 : Real.exp 1 < (n : ℝ) := by
          have : (21 : ℝ) ≤ n := by exact_mod_cast hn21
          linarith [Real.exp_one_lt_d9]
        simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp1
      let u₀ : ℝ := (2 / c₂) * Real.log (Real.log n) / (n : ℝ)
      let B₂ : ℝ := A * K₁ * (L₂ + 1) * Real.log n
      have hu₀_nn : 0 ≤ u₀ := by dsimp only [u₀]; positivity
      have hB₂_nn : 0 ≤ B₂ := by
        dsimp only [B₂]; have : 0 ≤ Real.log n := (zero_lt_one.trans hln_gt1).le; positivity
      have hsplit2 := setIntegral_Ioc_split_exp_le_dc (f := t₂) hM_nn hu₀_nn hB₂_nn
        (mul_pos hc₂ hn_pos) (by dsimp only [t₂]; fun_prop)
        (fun u _ ↦ le_min zero_le_one (mul_nonneg (by positivity)
          (mul_nonneg (by linarith) (by linarith [le_max_right (Real.log (K₂ / Real.sqrt u)) 0]))))
        (fun _ _ ↦ min_le_left _ _) (fun u hu ↦ by
          refine (min_le_right _ _).trans ?_
          have hu_ge : (2 / c₂) / (n : ℝ) ≤ u :=
            (div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity)
              hlln_gt1.le) hn_pos.le).trans hu.1.le
          have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_ge
          have hratio_le : K₂ / Real.sqrt u ≤ (K₂ * Real.sqrt (c₂ / 2) + 1) * (n : ℝ) := by
            have hinv : 1 / Real.sqrt u ≤ Real.sqrt (c₂ / 2) * Real.sqrt n := by
              rw [div_le_iff₀ (Real.sqrt_pos.mpr hu_pos)]
              have hsq_eq :
                  Real.sqrt (c₂ / 2) * Real.sqrt n * Real.sqrt ((2 / c₂) / (n : ℝ)) = 1 := by
                rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
                have : c₂ / 2 * (n : ℝ) * (2 / c₂ / (n : ℝ)) = 1 := by
                  field_simp [hc₂.ne', hn_pos.ne']
                rw [this, Real.sqrt_one]
              exact hsq_eq.symm.trans_le (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu_ge)
                (by positivity))
            have hsn_le_n : Real.sqrt n ≤ n := by
              have h1 : 1 ≤ Real.sqrt n :=
                Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ n))
              nlinarith [Real.mul_self_sqrt hn_pos.le]
            calc K₂ / Real.sqrt u = K₂ * (1 / Real.sqrt u) := by ring
              _ ≤ K₂ * (Real.sqrt (c₂ / 2) * Real.sqrt n) := by gcongr
              _ ≤ (K₂ * Real.sqrt (c₂ / 2)) * (n : ℝ) :=
                  (mul_le_mul_of_nonneg_left hsn_le_n (by positivity)).trans_eq' (by ring)
              _ ≤ (K₂ * Real.sqrt (c₂ / 2) + 1) * (n : ℝ) :=
                  mul_le_mul_of_nonneg_right (by linarith) hn_pos.le
          have hlog_le : 1 + max (Real.log (K₂ / Real.sqrt u)) 0 ≤ (L₂ + 1) * Real.log n := by
            have harg_gt1 : 1 < (K₂ * Real.sqrt (c₂ / 2) + 1) * (n : ℝ) := by
              have h1 : 1 ≤ K₂ * Real.sqrt (c₂ / 2) + 1 := le_add_of_nonneg_left (by positivity)
              have h2 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
              nlinarith
            have hml : max (Real.log (K₂ / Real.sqrt u)) 0 ≤
                Real.log ((K₂ * Real.sqrt (c₂ / 2) + 1) * (n : ℝ)) :=
              max_le (Real.log_le_log (by positivity) hratio_le) (Real.log_pos harg_gt1).le
            rw [Real.log_mul (by positivity) hn_pos.ne'] at hml
            have h1 : 1 + Real.log (K₂ * Real.sqrt (c₂ / 2) + 1) = L₂ := rfl
            calc 1 + max (Real.log (K₂ / Real.sqrt u)) 0
                ≤ L₂ + Real.log n := by linarith
              _ ≤ L₂ * Real.log n + Real.log n := by
                  linarith [le_mul_of_one_le_right (zero_le_one.trans hL₂_ge1) hln_gt1.le]
              _ = (L₂ + 1) * Real.log n := by ring
          rw [show -c₂ * (n : ℝ) * u = -(c₂ * (n : ℝ)) * u by ring]
          have hle_mul : K₁ * (1 + max (Real.log (K₂ / Real.sqrt u)) 0) ≤
              K₁ * ((L₂ + 1) * Real.log n) := mul_le_mul_of_nonneg_left hlog_le (by linarith)
          exact (mul_le_mul_of_nonneg_left hle_mul (by positivity)).trans_eq (by
            dsimp only [B₂]; ring))
      have hexp_u₀ : Real.exp (-(c₂ * (n : ℝ)) * u₀) = 1 / (Real.log n) ^ 2 := by
        have harg : -(c₂ * (n : ℝ)) * u₀ = -(Real.log (Real.log n) + Real.log (Real.log n)) := by
          dsimp only [u₀]; field_simp [hc₂.ne', hn_pos.ne']; ring
        rw [harg, Real.exp_neg, Real.exp_add, Real.exp_log (zero_lt_one.trans hln_gt1), sq, one_div]
      have htail2 : B₂ * Real.exp (-(c₂ * (n : ℝ)) * u₀) / (c₂ * (n : ℝ)) ≤
          (A * K₁ * (L₂ + 1) / c₂) * S := by
        rw [hexp_u₀]
        have heq : B₂ * (1 / (Real.log n) ^ 2) / (c₂ * (n : ℝ)) =
            (A * K₁ * (L₂ + 1) / c₂) * (1 / Real.log n) * (1 / (n : ℝ)) := by
          dsimp only [B₂]; field_simp [(zero_lt_one.trans hln_gt1).ne', hc₂.ne', hn_pos.ne']
        rw [heq]
        have hinv_ln : 1 / Real.log n ≤ Real.log (Real.log n) :=
          (div_le_one (zero_lt_one.trans hln_gt1)).mpr hln_gt1.le |>.trans hlln_gt1.le
        have hmul1 : (A * K₁ * (L₂ + 1) / c₂) * (1 / Real.log n) ≤
            (A * K₁ * (L₂ + 1) / c₂) * Real.log (Real.log n) :=
          mul_le_mul_of_nonneg_left hinv_ln (by positivity)
        calc (A * K₁ * (L₂ + 1) / c₂) * (1 / Real.log n) * (1 / (n : ℝ))
            ≤ (A * K₁ * (L₂ + 1) / c₂) * Real.log (Real.log n) * (1 / (n : ℝ)) :=
              mul_le_mul_of_nonneg_right hmul1 (by positivity)
          _ = (A * K₁ * (L₂ + 1) / c₂) * S := by dsimp only [S]; ring
      have hu₀_eq : u₀ = (2 / c₂) * S := by dsimp only [u₀, S]; ring
      calc ∫ u in Ioc 0 M_lim, t₂ u
          ≤ u₀ + B₂ * Real.exp (-(c₂ * (n : ℝ)) * u₀) / (c₂ * (n : ℝ)) := hsplit2
        _ ≤ C_t2 * S := by
            calc u₀ + B₂ * Real.exp (-(c₂ * (n : ℝ)) * u₀) / (c₂ * (n : ℝ))
                ≤ (2 / c₂ + A * K₁ * (L₂ + 1) / c₂) * S := by linarith
              _ ≤ C_t2 * S := mul_le_mul_of_nonneg_right (le_max_right _ _) hS_nn
  have hL2 : ∫ ω, (X ω) ^ 2 ∂μ ≤ C_sq * S := calc
    ∫ ω, (X ω) ^ 2 ∂μ = ∫ u in Ioc 0 M_lim, f u := hlayer
    _ ≤ ∫ u in Ioc 0 M_lim, (t₁ u + t₂ u) := hmono
    _ = (∫ u in Ioc 0 M_lim, t₁ u) + ∫ u in Ioc 0 M_lim, t₂ u := hadd
    _ ≤ C_sq * S := by dsimp only [C_sq]; linarith
  have hL2_C : ∫ ω, (X ω) ^ 2 ∂μ ≤ C * S :=
    hL2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hS_nn)
  have hL1 : ∫ ω, X ω ∂μ ≤ C * Real.sqrt S := calc
    ∫ ω, X ω ∂μ ≤ Real.sqrt (∫ ω, (X ω) ^ 2 ∂μ) := integral_le_sqrt_integral_sq hX_meas hX_nn hX_le
    _ ≤ Real.sqrt (C_sq * S) := Real.sqrt_le_sqrt hL2
    _ = Real.sqrt C_sq * Real.sqrt S := Real.sqrt_mul hC_sq_pos.le S
    _ ≤ C * Real.sqrt S := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg S)
  exact ⟨hL2_C, hL1⟩

end RegenerativeDualConvergence

/-! ### 2. I.I.D. Online Linear Programming Specialization -/

section IIDSpecialization

/-- Standing Assumptions 3.1–3.2 (i.i.d. boundedness/capacity and non-degeneracy) for Online Linear
Programming on a sequence `X : ℕ → Ω → EuclideanSpace ℝ (Fin m) × ℝ`. -/
structure IsIIDOLP {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin m) × ℝ)
    (d pStar : EuclideanSpace ℝ (Fin m))
    (d_under d_bar rbar abar lamMin lamDens muDens : ℝ) : Prop where
  hd_under_pos : 0 < d_under
  hd_bounds : ∀ i : Fin m, d_under < d i ∧ d i ≤ d_bar
  hrbar_pos : 0 < rbar
  habar_pos : 0 < abar
  hlamMin_pos : 0 < lamMin
  hlamDens_pos : 0 < lamDens
  hmuDens_pos : 0 < muDens
  hX_meas : ∀ k, Measurable (X k)
  hX_iIndep : iIndepFun X μ
  hX_ident : ∀ k, IdentDistrib (X k) (X 0) μ μ
  ha_bdd : ∀ᵐ ω ∂μ, ‖(X 0 ω).1‖ ≤ abar
  hr_bdd : ∀ᵐ ω ∂μ, |(X 0 ω).2| ≤ rbar
  hM_lambdaMin : lamMin ≤ (∫ ω, outerProd (X 0 ω).1 ∂μ).lambdaMin
  hdens : ∀ q ∈ omegaP d_under rbar, ∀ᵐ x ∂(μ.map fun ω ↦ (X 0 ω).1),
    lamDens * |⟪x, q⟫_ℝ - ⟪x, pStar⟫_ℝ| ≤
      |((condDistrib (fun ω ↦ (X 0 ω).2) (fun ω ↦ (X 0 ω).1) μ x)
          (Set.Ioi ⟪x, q⟫_ℝ)).toReal -
        ((condDistrib (fun ω ↦ (X 0 ω).2) (fun ω ↦ (X 0 ω).1) μ x)
          (Set.Ioi ⟪x, pStar⟫_ℝ)).toReal| ∧
    |((condDistrib (fun ω ↦ (X 0 ω).2) (fun ω ↦ (X 0 ω).1) μ x)
        (Set.Ioi ⟪x, q⟫_ℝ)).toReal -
      ((condDistrib (fun ω ↦ (X 0 ω).2) (fun ω ↦ (X 0 ω).1) μ x)
        (Set.Ioi ⟪x, pStar⟫_ℝ)).toReal| ≤
      muDens * |⟪x, q⟫_ℝ - ⟪x, pStar⟫_ℝ|
  hpStar_nn : ∀ i : Fin m, 0 ≤ pStar i
  hpStar_min : ∀ p : EuclideanSpace ℝ (Fin m), (∀ i, 0 ≤ p i) →
    (∫ ω, olpH d pStar (X 0 ω).1 (X 0 ω).2 ∂μ) ≤
      ∫ ω, olpH d p (X 0 ω).1 (X 0 ω).2 ∂μ
  hstrict_comp : ∀ i : Fin m, pStar i = 0 ↔
    0 < ∫ ω, olpSubgrad d pStar (X 0 ω).1 (X 0 ω).2 i ∂μ

/-- Product measure adjoining i.i.d. auxiliary first-coordinate trajectories distributed as
`(X₀ ·).1` to `(Ω, μ)`. -/
def iidRegenMeasure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {m : ℕ}
    (X₀ : Ω → EuclideanSpace ℝ (Fin m) × ℝ) (_hX₀ : Measurable X₀) :
    Measure (Ω × (ℕ → ℕ → EuclideanSpace ℝ (Fin m))) :=
  μ.prod (Measure.infinitePi fun _ ↦ Measure.infinitePi fun _ ↦ μ.map fun ω ↦ (X₀ ω).1)

theorem iidRegenMeasure_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {m : ℕ}
    (X₀ : Ω → EuclideanSpace ℝ (Fin m) × ℝ) (hX₀ : Measurable X₀) :
    iidRegenMeasure μ X₀ hX₀ =
      μ.prod (Measure.infinitePi fun _ ↦ Measure.infinitePi fun _ ↦ μ.map fun ω ↦ (X₀ ω).1) := by
  rfl

instance instIsProbabilityMeasureIidRegenMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m : ℕ}
    (X₀ : Ω → EuclideanSpace ℝ (Fin m) × ℝ) (hX₀ : Measurable X₀) :
    IsProbabilityMeasure (iidRegenMeasure μ X₀ hX₀) := by
  rw [iidRegenMeasure_def]
  have : IsProbabilityMeasure (μ.map fun ω ↦ (X₀ ω).1) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_fst.comp hX₀).aemeasurable).mpr inferInstance
  infer_instance

theorem measurePreserving_fst_iidRegenMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m : ℕ}
    (X₀ : Ω → EuclideanSpace ℝ (Fin m) × ℝ) (hX₀ : Measurable X₀) :
    MeasurePreserving Prod.fst (iidRegenMeasure μ X₀ hX₀) μ := by
  rw [iidRegenMeasure_def]
  have : IsProbabilityMeasure (μ.map fun ω ↦ (X₀ ω).1) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_fst.comp hX₀).aemeasurable).mpr inferInstance
  exact measurePreserving_fst

private lemma infinitePi_prod_map_pair {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P₁ : ℕ → Measure α) (P₂ : ℕ → Measure β)
    [∀ k, IsProbabilityMeasure (P₁ k)] [∀ k, IsProbabilityMeasure (P₂ k)] :
    ((Measure.infinitePi P₁).prod (Measure.infinitePi P₂)).map
        (fun (z : (ℕ → α) × (ℕ → β)) k ↦ (z.1 k, z.2 k)) =
      Measure.infinitePi fun k ↦ (P₁ k).prod (P₂ k) := by
  refine Measure.eq_infinitePi (fun k ↦ (P₁ k).prod (P₂ k)) fun s t ht ↦ ?_
  let φ : (ℕ → α) × (ℕ → β) → (ℕ → α × β) := fun z k ↦ (z.1 k, z.2 k)
  let φ_s : (s → α) × (s → β) → (s → α × β) := fun z i ↦ (z.1 i, z.2 i)
  have hφ_meas : Measurable φ :=
    measurable_pi_iff.mpr fun k ↦
      ((measurable_pi_apply k).comp measurable_fst).prodMk
        ((measurable_pi_apply k).comp measurable_snd)
  have hφs_meas : Measurable φ_s :=
    measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
  have hres_meas : Measurable (Prod.map (s.restrict (π := fun _ ↦ α))
      (s.restrict (π := fun _ ↦ β))) :=
    (Finset.measurable_restrict s).prodMap (Finset.measurable_restrict s)
  have hpi_meas : MeasurableSet (Set.pi (↑s) t) :=
    MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i
  have hpis_meas : MeasurableSet (Set.univ.pi fun i : s ↦ t i.1) :=
    MeasurableSet.univ_pi fun i ↦ ht i.1
  have hpre : φ ⁻¹' Set.pi (↑s) t =
      (Prod.map s.restrict s.restrict) ⁻¹' (φ_s ⁻¹' Set.univ.pi fun i : s ↦ t i.1) := by
    ext ⟨u, v⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_univ, forall_true_left,
      Prod.map_apply, φ, φ_s]
    exact ⟨fun h i ↦ h i.1 i.2, fun h k hk ↦ h ⟨k, hk⟩⟩
  rw [Measure.map_apply hφ_meas hpi_meas, hpre, ← Measure.map_apply hres_meas (hφs_meas hpis_meas),
    ← Measure.map_prod_map _ _ (Finset.measurable_restrict s) (Finset.measurable_restrict s),
    Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict, ← Measure.map_apply hφs_meas
    hpis_meas]
  have hpi_eq : Measure.pi (fun i : s ↦ (P₁ i.1).prod (P₂ i.1)) =
      ((Measure.pi fun i : s ↦ P₁ i.1).prod (Measure.pi fun i : s ↦ P₂ i.1)).map φ_s := by
    refine Measure.pi_eq_generateFrom (fun _ ↦ generateFrom_prod) (fun _ ↦ isPiSystem_prod)
      (fun (i : s) ↦ (P₁ i.1).toFiniteSpanningSetsIn.prod (P₂ i.1).toFiniteSpanningSetsIn) ?_
    intro S hS
    choose A hA B hB hAB using fun i : s ↦ hS i
    have hpre_box : φ_s ⁻¹' Set.univ.pi S = (Set.univ.pi A) ×ˢ (Set.univ.pi B) := by
      ext ⟨u', v'⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, φ_s]
      constructor
      · intro h; exact ⟨fun i ↦ ((hAB i ▸ h i).1), fun i ↦ ((hAB i ▸ h i).2)⟩
      · rintro ⟨hu, hv⟩ i; rw [← hAB i]; exact ⟨hu i, hv i⟩
    rw [Measure.map_apply hφs_meas (MeasurableSet.univ_pi fun i ↦ by
        rw [← hAB i]; exact (hA i).prod (hB i)),
      hpre_box, Measure.prod_prod, Measure.pi_pi _ A, Measure.pi_pi _ B,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [← hAB i, Measure.prod_prod]
  rw [← hpi_eq, Measure.pi_pi _ fun i : s ↦ t i.1, Finset.univ_eq_attach,
    Finset.prod_attach s (fun k ↦ ((P₁ k).prod (P₂ k)) (t k))]

private lemma iIndepFun_prod_pair {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ} (X : ℕ → Ω → EuclideanSpace ℝ (Fin m) × ℝ)
    (hX_meas : ∀ k, Measurable (X k)) (hX_iIndep : iIndepFun X μ) :
    let ν_a : Measure (EuclideanSpace ℝ (Fin m)) := μ.map fun ω ↦ (X 0 ω).1
    let ν_row : Measure (ℕ → EuclideanSpace ℝ (Fin m)) := Measure.infinitePi fun _ ↦ ν_a
    let ν_Y : Measure (ℕ → ℕ → EuclideanSpace ℝ (Fin m)) := Measure.infinitePi fun _ ↦ ν_row
    iIndepFun (fun k (p : Ω × (ℕ → ℕ → EuclideanSpace ℝ (Fin m))) ↦ (X k p.1, p.2 k))
      (μ.prod ν_Y) := by
  intro ν_a ν_row ν_Y
  have hνa_prob : IsProbabilityMeasure ν_a :=
    (Measure.isProbabilityMeasure_map_iff (measurable_fst.comp (hX_meas 0)).aemeasurable).mpr
      inferInstance
  have hZ_meas (k : ℕ) : Measurable (fun p : Ω × (ℕ → ℕ → EuclideanSpace ℝ (Fin m)) ↦
      (X k p.1, p.2 k)) :=
    ((hX_meas k).comp measurable_fst).prodMk ((measurable_pi_apply k).comp measurable_snd)
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hZ_meas]
  let F : Ω → ℕ → EuclideanSpace ℝ (Fin m) × ℝ := fun ω k ↦ X k ω
  have hF_meas : Measurable F := measurable_pi_iff.mpr hX_meas
  let φ : (ℕ → EuclideanSpace ℝ (Fin m) × ℝ) × (ℕ → ℕ → EuclideanSpace ℝ (Fin m)) →
      ℕ → (EuclideanSpace ℝ (Fin m) × ℝ) × (ℕ → EuclideanSpace ℝ (Fin m)) :=
    fun z k ↦ (z.1 k, z.2 k)
  have hφ_meas : Measurable φ :=
    measurable_pi_iff.mpr fun k ↦
      ((measurable_pi_apply k).comp measurable_fst).prodMk
        ((measurable_pi_apply k).comp measurable_snd)
  have hcomp : (fun p : Ω × (ℕ → ℕ → EuclideanSpace ℝ (Fin m)) ↦ fun k ↦ (X k p.1, p.2 k)) =
      φ ∘ Prod.map F id := rfl
  have hmap_F : μ.map F = Measure.infinitePi fun k ↦ μ.map (X k) :=
    hX_iIndep.map_fun_eq_infinitePi_map hX_meas
  have hLHS : (μ.prod ν_Y).map (fun p k ↦ (X k p.1, p.2 k)) =
      Measure.infinitePi fun k ↦ (μ.map (X k)).prod ν_row := by
    rw [hcomp, ← Measure.map_map hφ_meas (hF_meas.prodMap measurable_id),
      ← Measure.map_prod_map _ _ hF_meas measurable_id, Measure.map_id, hmap_F]
    exact infinitePi_prod_map_pair (fun k ↦ μ.map (X k)) (fun _ ↦ ν_row)
  have hRHS : (fun k ↦ (μ.prod ν_Y).map (fun p ↦ (X k p.1, p.2 k))) =
      fun k ↦ (μ.map (X k)).prod ν_row := funext fun k ↦ by
    have heq : (fun p : Ω × (ℕ → ℕ → EuclideanSpace ℝ (Fin m)) ↦ (X k p.1, p.2 k)) =
        Prod.map (X k) (fun y ↦ y k) := rfl
    rw [heq, ← Measure.map_prod_map _ _ (hX_meas k) (measurable_pi_apply k),
      Measure.infinitePi_map_eval]
  rw [hLHS, hRHS]

/-- Canonical `T = 1` discrete regenerative process on `Ω × (ℕ → ℕ → EuclideanSpace ℝ (Fin m))`
whose cycle-`k` time-0 value is `X k ω` and whose auxiliary post-cycle coordinates come from
`y k s`. -/
def iidRegenProcess {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} (X : ℕ → Ω → EuclideanSpace ℝ (Fin m) × ℝ)
    (hX_meas : ∀ k, Measurable (X k)) (hX_iIndep : iIndepFun X μ)
    (hX_ident : ∀ k, IdentDistrib (X k) (X 0) μ μ) :
    DiscreteRegenerativeProcess (Ω × (ℕ → ℕ → EuclideanSpace ℝ (Fin m)))
      (iidRegenMeasure μ (X 0) (hX_meas 0)) (EuclideanSpace ℝ (Fin m) × ℝ) 1 where
  cycleLen _ _ := 1
  cycleVal k p s := match s with | 0 => X k p.1 | s' + 1 => (p.2 k s', 0)
  cycleLen_pos _ _ := le_rfl
  cycleLen_le _ _ := le_rfl
  measurable_cycleLen _ := measurable_const
  measurable_cycleVal k := measurable_pi_iff.mpr fun s ↦ match s with
    | 0 => (hX_meas k).comp measurable_fst
    | s' + 1 => ((measurable_pi_apply s').comp
        ((measurable_pi_apply k).comp measurable_snd)).prodMk measurable_const
  iIndepFun_cycle := by
    let Φ : (EuclideanSpace ℝ (Fin m) × ℝ) × (ℕ → EuclideanSpace ℝ (Fin m)) →
        ℕ × (ℕ → EuclideanSpace ℝ (Fin m) × ℝ) :=
      fun z ↦ (1, fun s ↦ match s with | 0 => z.1 | s' + 1 => (z.2 s', 0))
    have hΦ_meas : Measurable Φ :=
      measurable_const.prodMk (measurable_pi_iff.mpr fun s ↦ match s with
        | 0 => measurable_fst
        | s' + 1 => ((measurable_pi_apply s').comp measurable_snd).prodMk measurable_const)
    exact (iIndepFun_prod_pair X hX_meas hX_iIndep).comp (fun _ ↦ Φ) fun _ ↦ hΦ_meas
  identDistrib_cycle k := by
    let Φ : (EuclideanSpace ℝ (Fin m) × ℝ) × (ℕ → EuclideanSpace ℝ (Fin m)) →
        ℕ × (ℕ → EuclideanSpace ℝ (Fin m) × ℝ) :=
      fun z ↦ (1, fun s ↦ match s with | 0 => z.1 | s' + 1 => (z.2 s', 0))
    have hΦ_meas : Measurable Φ :=
      measurable_const.prodMk (measurable_pi_iff.mpr fun s ↦ match s with
        | 0 => measurable_fst
        | s' + 1 => ((measurable_pi_apply s').comp measurable_snd).prodMk measurable_const)
    let ν_a : Measure (EuclideanSpace ℝ (Fin m)) := μ.map fun ω ↦ (X 0 ω).1
    have hνa_prob : IsProbabilityMeasure ν_a :=
      (Measure.isProbabilityMeasure_map_iff (measurable_fst.comp (hX_meas 0)).aemeasurable).mpr
        inferInstance
    have hpair_id : IdentDistrib
        (fun p : Ω × (ℕ → ℕ → EuclideanSpace ℝ (Fin m)) ↦ (X k p.1, p.2 k))
        (fun p ↦ (X 0 p.1, p.2 0))
        (iidRegenMeasure μ (X 0) (hX_meas 0)) (iidRegenMeasure μ (X 0) (hX_meas 0)) := by
      refine ⟨(((hX_meas k).comp measurable_fst).prodMk
          ((measurable_pi_apply k).comp measurable_snd)).aemeasurable,
        (((hX_meas 0).comp measurable_fst).prodMk
          ((measurable_pi_apply 0).comp measurable_snd)).aemeasurable, ?_⟩
      rw [iidRegenMeasure_def,
        show (fun p : Ω × (ℕ → ℕ → EuclideanSpace ℝ (Fin m)) ↦ (X k p.1, p.2 k)) =
          Prod.map (X k) (fun y ↦ y k) from rfl,
        show (fun p : Ω × (ℕ → ℕ → EuclideanSpace ℝ (Fin m)) ↦ (X 0 p.1, p.2 0)) =
          Prod.map (X 0) (fun y ↦ y 0) from rfl,
        ← Measure.map_prod_map _ _ (hX_meas k) (measurable_pi_apply k),
        ← Measure.map_prod_map _ _ (hX_meas 0) (measurable_pi_apply 0),
        (hX_ident k).map_eq, Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
    exact hpair_id.comp hΦ_meas

@[simp]
theorem iidRegenProcess_cycleLen {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ} (X : ℕ → Ω → EuclideanSpace ℝ (Fin m) × ℝ)
    (hX_meas : ∀ k, Measurable (X k)) (hX_iIndep : iIndepFun X μ)
    (hX_ident : ∀ k, IdentDistrib (X k) (X 0) μ μ) (k : ℕ)
    (p : Ω × (ℕ → ℕ → EuclideanSpace ℝ (Fin m))) :
    (iidRegenProcess X hX_meas hX_iIndep hX_ident).cycleLen k p = 1 := by
  rfl

@[simp]
theorem iidRegenProcess_cycleVal_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ} (X : ℕ → Ω → EuclideanSpace ℝ (Fin m) × ℝ)
    (hX_meas : ∀ k, Measurable (X k)) (hX_iIndep : iIndepFun X μ)
    (hX_ident : ∀ k, IdentDistrib (X k) (X 0) μ μ) (k : ℕ)
    (p : Ω × (ℕ → ℕ → EuclideanSpace ℝ (Fin m))) :
    (iidRegenProcess X hX_meas hX_iIndep hX_ident).cycleVal k p 0 = X k p.1 := by
  rfl

@[simp]
theorem iidRegenProcess_cycleVal_succ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ} (X : ℕ → Ω → EuclideanSpace ℝ (Fin m) × ℝ)
    (hX_meas : ∀ k, Measurable (X k)) (hX_iIndep : iIndepFun X μ)
    (hX_ident : ∀ k, IdentDistrib (X k) (X 0) μ μ) (k s : ℕ)
    (p : Ω × (ℕ → ℕ → EuclideanSpace ℝ (Fin m))) :
    (iidRegenProcess X hX_meas hX_iIndep hX_ident).cycleVal k p (s + 1) = (p.2 k s, 0) := by
  rfl

@[simp]
theorem iidRegenProcess_value {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ} (X : ℕ → Ω → EuclideanSpace ℝ (Fin m) × ℝ)
    (hX_meas : ∀ k, Measurable (X k)) (hX_iIndep : iIndepFun X μ)
    (hX_ident : ∀ k, IdentDistrib (X k) (X 0) μ μ) (t : ℕ)
    (p : Ω × (ℕ → ℕ → EuclideanSpace ℝ (Fin m))) :
    (iidRegenProcess X hX_meas hX_iIndep hX_ident).value t p = X t p.1 := by
  let P := iidRegenProcess X hX_meas hX_iIndep hX_ident
  have harr (k : ℕ) : P.arrivalTime k p = k := by
    simp [DiscreteRegenerativeProcess.arrivalTime_def, P]
  have hrc : P.renewalCount t p = t :=
    P.renewalCount_eq_iff.mpr ⟨by simp [harr], by simp [harr, P]⟩
  rw [DiscreteRegenerativeProcess.value_def, hrc, harr, Nat.sub_self]
  exact iidRegenProcess_cycleVal_zero X hX_meas hX_iIndep hX_ident t p

/-- Embedding an i.i.d. OLP model (`IsIIDOLP`) into a `T = 1` regenerative OLP model
(`IsRegenerativeOLP`) on the auxiliary product extension. -/
theorem IsIIDOLP.to_isRegenerativeOLP
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin m) × ℝ} {d pStar : EuclideanSpace ℝ (Fin m)}
    {d_under d_bar rbar abar lamMin lamDens muDens : ℝ}
    (hIID : IsIIDOLP μ X d pStar d_under d_bar rbar abar lamMin lamDens muDens) :
    IsRegenerativeOLP (μ := iidRegenMeasure μ (X 0) (hIID.hX_meas 0))
      (iidRegenProcess X hIID.hX_meas hIID.hX_iIndep hIID.hX_ident)
      d pStar d_under d_bar rbar abar lamMin lamDens muDens := by
  classical
  let P := iidRegenProcess X hIID.hX_meas hIID.hX_iIndep hIID.hX_ident
  let μ' := iidRegenMeasure μ (X 0) (hIID.hX_meas 0)
  let ν_a : Measure (EuclideanSpace ℝ (Fin m)) := μ.map fun ω ↦ (X 0 ω).1
  let ν_row : Measure (ℕ → EuclideanSpace ℝ (Fin m)) := Measure.infinitePi fun _ ↦ ν_a
  let ν_Y : Measure (ℕ → ℕ → EuclideanSpace ℝ (Fin m)) := Measure.infinitePi fun _ ↦ ν_row
  have hm_fst0 : Measurable fun ω ↦ (X 0 ω).1 := measurable_fst.comp (hIID.hX_meas 0)
  have hm_snd0 : Measurable fun ω ↦ (X 0 ω).2 := measurable_snd.comp (hIID.hX_meas 0)
  have hνa_prob : IsProbabilityMeasure ν_a :=
    (Measure.isProbabilityMeasure_map_iff hm_fst0.aemeasurable).mpr inferInstance
  have hmp_fst : MeasurePreserving Prod.fst μ' μ :=
    measurePreserving_fst_iidRegenMeasure μ (X 0) (hIID.hX_meas 0)
  have hfst_meas (s : ℕ) : Measurable (fun p : Ω × (ℕ → ℕ → EuclideanSpace ℝ (Fin m)) ↦
      (P.cycleVal 0 p s).1) :=
    measurable_fst.comp ((measurable_pi_apply s).comp (P.measurable_cycleVal 0))
  have hfst_map (s : ℕ) : μ'.map (fun p ↦ (P.cycleVal 0 p s).1) = ν_a := by
    cases s with
    | zero =>
      rw [show (fun p : Ω × (ℕ → ℕ → EuclideanSpace ℝ (Fin m)) ↦ (P.cycleVal 0 p 0).1) =
          (fun ω ↦ (X 0 ω).1) ∘ Prod.fst from rfl,
        ← Measure.map_map hm_fst0 measurable_fst, hmp_fst.map_eq]
    | succ s' =>
      have hm_row : Measurable fun y : ℕ → ℕ → EuclideanSpace ℝ (Fin m) ↦ y 0 s' :=
        (measurable_pi_apply s').comp (measurable_pi_apply 0)
      rw [show (fun p : Ω × (ℕ → ℕ → EuclideanSpace ℝ (Fin m)) ↦ (P.cycleVal 0 p (s' + 1)).1) =
          (fun y : ℕ → ℕ → EuclideanSpace ℝ (Fin m) ↦ y 0 s') ∘ Prod.snd from rfl,
        ← Measure.map_map hm_row measurable_snd]
      dsimp only [μ']
      rw [iidRegenMeasure_def, Measure.map_snd_prod, measure_univ, one_smul,
        show (fun y : ℕ → ℕ → EuclideanSpace ℝ (Fin m) ↦ y 0 s') =
          (fun z : ℕ → EuclideanSpace ℝ (Fin m) ↦ z s') ∘ (fun y ↦ y 0) from rfl,
        ← Measure.map_map (measurable_pi_apply s') (measurable_pi_apply 0),
        Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  have hfst_ident (s : ℕ) : IdentDistrib (fun p ↦ (P.cycleVal 0 p s).1)
      (fun p ↦ (P.cycleVal 0 p 0).1) μ' μ' :=
    ⟨(hfst_meas s).aemeasurable, (hfst_meas 0).aemeasurable,
      (hfst_map s).trans (hfst_map 0).symm⟩
  have hfst_iIndep : iIndepFun (fun s p ↦ (P.cycleVal 0 p s).1) μ' := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S B hB
    let A1 : Set Ω := if 0 ∈ S then (fun ω ↦ (X 0 ω).1) ⁻¹' B 0 else Set.univ
    let I : Finset ℕ := (S.erase 0).image (· - 1)
    let A2 : Set (ℕ → ℕ → EuclideanSpace ℝ (Fin m)) :=
      (fun y ↦ y 0) ⁻¹' ⋂ j ∈ I, (fun z : ℕ → EuclideanSpace ℝ (Fin m) ↦ z j) ⁻¹' B (j + 1)
    have hpre : (⋂ s ∈ S, (fun p ↦ (P.cycleVal 0 p s).1) ⁻¹' B s) = A1 ×ˢ A2 := by
      ext ⟨ω, y⟩
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod, A1, A2, I, Finset.mem_image,
        Finset.mem_erase, ne_eq]
      constructor
      · intro h
        refine ⟨by split_ifs with h0; exacts [h 0 h0, Set.mem_univ _], ?_⟩
        intro j hj
        obtain ⟨s, ⟨hs0, hsS⟩, rfl⟩ := hj
        have hs_eq : s - 1 + 1 = s := Nat.sub_add_cancel (Nat.pos_of_ne_zero hs0)
        rw [hs_eq]
        have hmem : (P.cycleVal 0 (ω, y) (s - 1 + 1)).1 ∈ B s := by
          rw [hs_eq]; exact h s hsS
        dsimp only [P] at hmem
        rw [iidRegenProcess_cycleVal_succ] at hmem
        exact hmem
      · rintro ⟨h1, h2⟩ s hsS
        rcases eq_or_ne s 0 with rfl | hs0
        · simp only [hsS, ↓reduceIte, Set.mem_preimage] at h1; exact h1
        · have hs_eq : s - 1 + 1 = s := Nat.sub_add_cancel (Nat.pos_of_ne_zero hs0)
          dsimp only [P]
          rw [← hs_eq, iidRegenProcess_cycleVal_succ]
          exact h2 (s - 1) ⟨s, ⟨hs0, hsS⟩, rfl⟩
    have hA2 : ν_Y A2 = ∏ j ∈ I, ν_a (B (j + 1)) := by
      dsimp only [A2, ν_Y]
      have hB' : ∀ j ∈ I, MeasurableSet (B (j + 1)) := fun j hj ↦ by
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hj
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero (Finset.mem_erase.mp hs).1)]
        exact hB s (Finset.mem_erase.mp hs).2
      have hm_inter : MeasurableSet
          (⋂ j ∈ I, (fun z : ℕ → EuclideanSpace ℝ (Fin m) ↦ z j) ⁻¹' B (j + 1)) :=
        MeasurableSet.biInter I.countable_toSet fun j hj ↦ measurable_pi_apply j (hB' j hj)
      have hm_eval0 : Measurable (fun y : ℕ → ℕ → EuclideanSpace ℝ (Fin m) ↦ y 0) :=
        measurable_pi_apply 0
      rw [← Measure.map_apply hm_eval0 hm_inter, Measure.infinitePi_map_eval,
        (TauCeti.Probability.iIndepFun_eval_infinitePi
          (fun _ : ℕ ↦ ν_a)).measure_inter_preimage_eq_mul I hB']
      exact Finset.prod_congr rfl fun j hj ↦ by
        have hm_j : Measurable (fun z : ℕ → EuclideanSpace ℝ (Fin m) ↦ z j) :=
          measurable_pi_apply j
        rw [← Measure.map_apply hm_j (hB' j hj), Measure.infinitePi_map_eval]
    have hI_prod : (∏ j ∈ I, ν_a (B (j + 1))) = ∏ s ∈ S.erase 0, ν_a (B s) := by
      dsimp only [I]
      rw [Finset.prod_image fun s₁ hs₁ s₂ hs₂ h ↦ by
        have h1 := Nat.pos_of_ne_zero (Finset.mem_erase.mp hs₁).1
        have h2 := Nat.pos_of_ne_zero (Finset.mem_erase.mp hs₂).1
        omega]
      exact Finset.prod_congr rfl fun s hs ↦ by
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero (Finset.mem_erase.mp hs).1)]
    have hRHS : (∏ s ∈ S, μ' ((fun p ↦ (P.cycleVal 0 p s).1) ⁻¹' B s)) =
        ∏ s ∈ S, ν_a (B s) :=
      Finset.prod_congr rfl fun s hs ↦ by
        rw [← Measure.map_apply (hfst_meas s) (hB s hs), hfst_map s]
    have hμ'_prod : μ' (A1 ×ˢ A2) = μ A1 * ν_Y A2 := by
      change (iidRegenMeasure μ (X 0) (hIID.hX_meas 0)) (A1 ×ˢ A2) = _
      rw [iidRegenMeasure_def, Measure.prod_prod]
    rw [hpre, hμ'_prod, hA2, hI_prod, hRHS]
    by_cases h0 : 0 ∈ S
    · simp only [A1, h0, ↓reduceIte, ← Measure.map_apply hm_fst0 (hB 0 h0)]
      exact Finset.mul_prod_erase S (fun s ↦ ν_a (B s)) h0
    · simp only [A1, h0, ↓reduceIte, measure_univ, one_mul, Finset.erase_eq_of_notMem h0]
  have hfst_indep_len : IndepFun (P.cycleLen 0) (fun p s ↦ (P.cycleVal 0 p s).1) μ' := by
    rw [show P.cycleLen 0 = fun _ ↦ 1 from funext fun _ ↦ rfl]
    exact ProbabilityTheory.indepFun_const_left (1 : ℕ) _
  have hha_bdd : ∀ᵐ p ∂μ', ∀ s < P.cycleLen 0 p, ‖(P.cycleVal 0 p s).1‖ ≤ abar := by
    filter_upwards [hmp_fst.quasiMeasurePreserving.ae hIID.ha_bdd] with p hp s hs
    obtain rfl : s = 0 := by simp only [P, iidRegenProcess_cycleLen] at hs; omega
    exact hp
  have hhr_bdd : ∀ᵐ p ∂μ', ∀ s < P.cycleLen 0 p, |(P.cycleVal 0 p s).2| ≤ rbar := by
    filter_upwards [hmp_fst.quasiMeasurePreserving.ae hIID.hr_bdd] with p hp s hs
    obtain rfl : s = 0 := by simp only [P, iidRegenProcess_cycleLen] at hs; omega
    exact hp
  have hM_eq : ∫ p, outerProd (P.cycleVal 0 p 0).1 ∂μ' = ∫ ω, outerProd (X 0 ω).1 ∂μ := by
    have hm_out : AEStronglyMeasurable (fun ω ↦ outerProd (X 0 ω).1) (μ'.map Prod.fst) := by
      rw [hmp_fst.map_eq]
      exact (continuous_outerProd.measurable.comp hm_fst0).aestronglyMeasurable
    rw [show (fun p : Ω × (ℕ → ℕ → EuclideanSpace ℝ (Fin m)) ↦ outerProd (P.cycleVal 0 p 0).1) =
        fun p ↦ (fun ω ↦ outerProd (X 0 ω).1) (Prod.fst p) from rfl,
      ← integral_map measurable_fst.aemeasurable hm_out, hmp_fst.map_eq]
  have hS1 : {p : Ω × (ℕ → ℕ → EuclideanSpace ℝ (Fin m)) | 1 ≤ P.cycleLen 0 p} = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun p ↦ P.cycleLen_pos 0 p
  have hdens' : ∀ i ∈ Finset.Icc 1 1, μ' {p | i ≤ P.cycleLen 0 p} ≠ 0 →
      ∀ q ∈ omegaP d_under rbar, ∀ᵐ x ∂(μ'.map fun p ↦ (P.cycleVal 0 p (i - 1)).1),
        lamDens * |⟪x, q⟫_ℝ - ⟪x, pStar⟫_ℝ| ≤
          |((condDistrib (fun p ↦ (P.cycleVal 0 p (i - 1)).2)
              (fun p ↦ (P.cycleVal 0 p (i - 1)).1) μ'[|{p | i ≤ P.cycleLen 0 p}] x)
              (Set.Ioi ⟪x, q⟫_ℝ)).toReal -
            ((condDistrib (fun p ↦ (P.cycleVal 0 p (i - 1)).2)
              (fun p ↦ (P.cycleVal 0 p (i - 1)).1) μ'[|{p | i ≤ P.cycleLen 0 p}] x)
              (Set.Ioi ⟪x, pStar⟫_ℝ)).toReal| ∧
        |((condDistrib (fun p ↦ (P.cycleVal 0 p (i - 1)).2)
            (fun p ↦ (P.cycleVal 0 p (i - 1)).1) μ'[|{p | i ≤ P.cycleLen 0 p}] x)
            (Set.Ioi ⟪x, q⟫_ℝ)).toReal -
          ((condDistrib (fun p ↦ (P.cycleVal 0 p (i - 1)).2)
            (fun p ↦ (P.cycleVal 0 p (i - 1)).1) μ'[|{p | i ≤ P.cycleLen 0 p}] x)
            (Set.Ioi ⟪x, pStar⟫_ℝ)).toReal| ≤
          muDens * |⟪x, q⟫_ℝ - ⟪x, pStar⟫_ℝ| := by
    intro i hi _ q hq
    obtain rfl : i = 1 := by simp only [Finset.mem_Icc] at hi; omega
    simp only [hS1, cond_univ, Nat.sub_self]
    have hcd := condDistrib_fst_prod (hm_fst0.aemeasurable (μ := μ))
      (hm_snd0.aemeasurable (μ := μ)) ν_Y
    have hμ'_eq : μ.prod ν_Y = μ' :=
      (iidRegenMeasure_def μ (X 0) (hIID.hX_meas 0)).symm
    have hcd_eq :
        condDistrib (fun p ↦ (X 0 p.1).2) (fun p ↦ (X 0 p.1).1) (μ.prod ν_Y) =
        condDistrib (fun p ↦ (X 0 p.1).2) (fun p ↦ (X 0 p.1).1) μ' := by
      have hsub : ∀ {ν₁ ν₂ : Measure (Ω × (ℕ → ℕ → EuclideanSpace ℝ (Fin m)))}
          [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂], ν₁ = ν₂ →
          condDistrib (fun p ↦ (X 0 p.1).2) (fun p ↦ (X 0 p.1).1) ν₁ =
          condDistrib (fun p ↦ (X 0 p.1).2) (fun p ↦ (X 0 p.1).1) ν₂ := by
        intro ν₁ ν₂ _ _ hν; subst hν; rfl
      exact hsub hμ'_eq
    rw [hcd_eq] at hcd
    rw [hfst_map 0]
    simp only [P, iidRegenProcess_cycleVal_zero]
    filter_upwards [hcd, hIID.hdens q hq] with x hcd_x hdens_x
    rwa [hcd_x]
  have hlen_int : ∫ p, (P.cycleLen 0 p : ℝ) ∂μ' = 1 := by
    simp [P, integral_const, probReal_univ]
  have hobj_eq (p : EuclideanSpace ℝ (Fin m)) :
      cycleDualObj d (fun i p' ↦ (P.cycleVal 0 p' (i - 1)).1)
          (fun i p' ↦ (P.cycleVal 0 p' (i - 1)).2) (P.cycleLen 0) μ' p =
        ∫ ω, olpH d p (X 0 ω).1 (X 0 ω).2 ∂μ := by
    rw [cycleDualObj_def, hlen_int, div_one, one_mul]
    simp only [P, iidRegenProcess_cycleLen, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self,
      iidRegenProcess_cycleVal_zero]
    have hm_H : AEStronglyMeasurable (fun ω ↦ olpH d p (X 0 ω).1 (X 0 ω).2)
        (μ'.map Prod.fst) := by
      rw [hmp_fst.map_eq]
      have hc : Continuous (fun z : EuclideanSpace ℝ (Fin m) × ℝ ↦ olpH d p z.1 z.2) := by
        simp only [olpH_def]
        exact continuous_const.add ((continuous_snd.sub
          (continuous_inner.comp (continuous_fst.prodMk continuous_const))).max continuous_const)
      exact (hc.measurable.comp (hIID.hX_meas 0)).aestronglyMeasurable
    rw [show (fun p' : Ω × (ℕ → ℕ → EuclideanSpace ℝ (Fin m)) ↦
          olpH d p (X 0 p'.1).1 (X 0 p'.1).2) =
        fun p' ↦ (fun ω ↦ olpH d p (X 0 ω).1 (X 0 ω).2) (Prod.fst p') from rfl,
      ← integral_map measurable_fst.aemeasurable hm_H, hmp_fst.map_eq]
  have hsubg_eq (i : Fin m) :
      cycleDualSubgrad d (fun j p' ↦ (P.cycleVal 0 p' (j - 1)).1)
          (fun j p' ↦ (P.cycleVal 0 p' (j - 1)).2) (P.cycleLen 0) μ' pStar i =
        ∫ ω, olpSubgrad d pStar (X 0 ω).1 (X 0 ω).2 i ∂μ := by
    rw [cycleDualSubgrad_def, PiLp.smul_apply, smul_eq_mul, hlen_int, div_one, one_mul]
    simp only [P, iidRegenProcess_cycleLen, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self,
      iidRegenProcess_cycleVal_zero]
    let L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := (innerSL ℝ).flip (EuclideanSpace.single i 1)
    have hL (v : EuclideanSpace ℝ (Fin m)) : L v = v i := by
      change ⟪v, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = v i
      rw [PiLp.inner_apply]; simp [PiLp.single_apply]
    have hm_sg_pair : Measurable (fun z : EuclideanSpace ℝ (Fin m) × ℝ ↦
        olpSubgrad d pStar z.1 z.2) := by
      have hind : Measurable (fun z : EuclideanSpace ℝ (Fin m) × ℝ ↦
          if ⟪z.1, pStar⟫_ℝ < z.2 then (1 : ℝ) else 0) :=
        Measurable.ite (measurableSet_lt ((continuous_inner.comp
          (continuous_fst.prodMk continuous_const)).measurable) measurable_snd)
          measurable_const measurable_const
      rw [show (fun z : EuclideanSpace ℝ (Fin m) × ℝ ↦ olpSubgrad d pStar z.1 z.2) =
          fun z ↦ d - (if ⟪z.1, pStar⟫_ℝ < z.2 then (1 : ℝ) else 0) • z.1 from
        funext fun z ↦ olpSubgrad_eq_sub_smul d pStar z.1 z.2]
      exact measurable_const.sub (hind.smul measurable_fst)
    have hint_sg : Integrable (fun ω ↦ olpSubgrad d pStar (X 0 ω).1 (X 0 ω).2) μ := by
      refine Integrable.mono' (integrable_const (‖d‖ + abar))
        (hm_sg_pair.comp (hIID.hX_meas 0)).aestronglyMeasurable ?_
      filter_upwards [hIID.ha_bdd] with ω hω
      rw [olpSubgrad_eq_sub_smul]
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul, Real.norm_eq_abs]; split_ifs <;> simp [hω, hIID.habar_pos.le]
    have hint_sg' : Integrable (fun p' : Ω × (ℕ → ℕ → EuclideanSpace ℝ (Fin m)) ↦
        olpSubgrad d pStar (X 0 p'.1).1 (X 0 p'.1).2) μ' :=
      hmp_fst.integrable_comp_of_integrable hint_sg
    rw [← hL, ← L.integral_comp_comm hint_sg']
    have hcomp_eq : (fun p' : Ω × (ℕ → ℕ → EuclideanSpace ℝ (Fin m)) ↦
        L (olpSubgrad d pStar (X 0 p'.1).1 (X 0 p'.1).2)) =
        fun p' ↦ (fun ω ↦ olpSubgrad d pStar (X 0 ω).1 (X 0 ω).2 i) (Prod.fst p') := by
      ext p'; exact hL _
    have hm_coord : AEStronglyMeasurable (fun ω ↦ olpSubgrad d pStar (X 0 ω).1 (X 0 ω).2 i)
        (μ'.map Prod.fst) := by
      rw [hmp_fst.map_eq]
      exact ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).measurable.comp
        (hm_sg_pair.comp (hIID.hX_meas 0))).aestronglyMeasurable
    rw [hcomp_eq, ← integral_map measurable_fst.aemeasurable hm_coord, hmp_fst.map_eq]
  exact
    { hd_under_pos := hIID.hd_under_pos
      hd_bounds := hIID.hd_bounds
      hrbar_pos := hIID.hrbar_pos
      habar_pos := hIID.habar_pos
      hlamMin_pos := hIID.hlamMin_pos
      hlamDens_pos := hIID.hlamDens_pos
      hmuDens_pos := hIID.hmuDens_pos
      hfst_iIndep := hfst_iIndep
      hfst_ident := hfst_ident
      hfst_indep_len := hfst_indep_len
      ha_bdd := hha_bdd
      hr_bdd := hhr_bdd
      hM_lambdaMin := hM_eq ▸ hIID.hM_lambdaMin
      hdens := hdens'
      hpStar_nn := hIID.hpStar_nn
      hpStar_min := fun p hp ↦ by rw [hobj_eq pStar, hobj_eq p]; exact hIID.hpStar_min p hp
      hstrict_comp := fun i ↦ by rw [hsubg_eq i]; exact hIID.hstrict_comp i }

/-- **I.I.D. Dual Convergence Theorem** (Theorem 3.3 of Shen 2022, following
Li–Lu–Yu): under `IsIIDOLP`, there exists `C > 0` depending only on
`(d_under, rbar, abar, lamMin, lamDens, muDens)` such that for all `d_bar`, `m ≥ 2`, `n ≥ max m 3`,
and every compatible i.i.d. OLP instance,
`E[‖p_n* - p*‖₂²] ≤ C m log m log (log n) / n` and
`E[‖p_n* - p*‖₂] ≤ C √(m log m log (log n) / n)`. -/
theorem dual_convergence_iid {d_under rbar abar lamMin lamDens muDens : ℝ}
    (hd_under : 0 < d_under) (hrbar : 0 < rbar) (habar : 0 < abar) (hlamMin : 0 < lamMin)
    (hlamDens : 0 < lamDens) (hmuDens : 0 < muDens) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {d_bar : ℝ} {m n : ℕ}, 2 ≤ m → max m 3 ≤ n →
        ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
          (X : ℕ → Ω → EuclideanSpace ℝ (Fin m) × ℝ) (d pStar : EuclideanSpace ℝ (Fin m)),
          IsIIDOLP μ X d pStar d_under d_bar rbar abar lamMin lamDens muDens →
          (∫ ω, ‖olpDualOptSelector d d_under rbar
              (fun j : Fin n ↦ (X j.1 ω).1) (fun j : Fin n ↦ (X j.1 ω).2) - pStar‖ ^ 2 ∂μ ≤
            C * ((m : ℝ) * Real.log m * Real.log (Real.log n) / (n : ℝ))) ∧
          (∫ ω, ‖olpDualOptSelector d d_under rbar
              (fun j : Fin n ↦ (X j.1 ω).1) (fun j : Fin n ↦ (X j.1 ω).2) - pStar‖ ∂μ ≤
            C * Real.sqrt ((m : ℝ) * Real.log m * Real.log (Real.log n) / (n : ℝ))) := by
  obtain ⟨C, hC_pos, hreg⟩ := dual_convergence_regenerative.{u}
    hd_under hrbar habar hlamMin hlamDens hmuDens (T := 1) le_rfl
  refine ⟨C, hC_pos, fun {d_bar m n} hm hn {Ω} _ {μ} _ X d pStar hIID ↦ ?_⟩
  let P := iidRegenProcess X hIID.hX_meas hIID.hX_iIndep hIID.hX_ident
  let μ' := iidRegenMeasure μ (X 0) (hIID.hX_meas 0)
  have hmp_fst : MeasurePreserving Prod.fst μ' μ :=
    measurePreserving_fst_iidRegenMeasure μ (X 0) (hIID.hX_meas 0)
  have hbound := hreg hm hn P d pStar hIID.to_isRegenerativeOLP
  let g1 : Ω → ℝ := fun ω ↦ ‖olpDualOptSelector d d_under rbar
    (fun j : Fin n ↦ (X j.1 ω).1) (fun j : Fin n ↦ (X j.1 ω).2) - pStar‖
  have hg1_meas : Measurable g1 := by
    have hz : Measurable (fun ω : Ω ↦
        ((fun j : Fin n ↦ (X j.1 ω).1), (fun j : Fin n ↦ (X j.1 ω).2))) :=
      (measurable_pi_iff.mpr fun j : Fin n ↦
          measurable_fst.comp (hIID.hX_meas j.1)).prodMk
        (measurable_pi_iff.mpr fun j : Fin n ↦
          measurable_snd.comp (hIID.hX_meas j.1))
    exact continuous_norm.measurable.comp
      (((measurable_olpDualOptSelector d d_under rbar).comp hz).sub measurable_const)
  have heq_sq : ∫ p, ‖olpDualOptSelector d d_under rbar
      (fun j : Fin n ↦ (P.value j.1 p).1) (fun j : Fin n ↦ (P.value j.1 p).2) - pStar‖ ^ 2 ∂μ' =
      ∫ ω, (g1 ω) ^ 2 ∂μ := by
    simp_rw [P, iidRegenProcess_value]
    have haesm : AEStronglyMeasurable (fun ω ↦ (g1 ω) ^ 2) (μ'.map Prod.fst) := by
      rw [hmp_fst.map_eq]; exact (hg1_meas.pow_const 2).aestronglyMeasurable
    exact (integral_map measurable_fst.aemeasurable haesm).symm.trans (by rw [hmp_fst.map_eq])
  have heq_l1 : ∫ p, ‖olpDualOptSelector d d_under rbar
      (fun j : Fin n ↦ (P.value j.1 p).1) (fun j : Fin n ↦ (P.value j.1 p).2) - pStar‖ ∂μ' =
      ∫ ω, g1 ω ∂μ := by
    simp_rw [P, iidRegenProcess_value]
    have haesm : AEStronglyMeasurable g1 (μ'.map Prod.fst) := by
      rw [hmp_fst.map_eq]; exact hg1_meas.aestronglyMeasurable
    exact (integral_map measurable_fst.aemeasurable haesm).symm.trans (by rw [hmp_fst.map_eq])
  rw [heq_sq, heq_l1] at hbound
  exact hbound

end IIDSpecialization

/-! ### 3. Two-Dimensional Non-Vacuity Witnesses -/

section NonVacuityDimTwo

/-- Non-vacuity witness: `IsIIDOLP` is jointly satisfiable in dimension `m = 2` with
`a_k ∈ {e₀, e₁}` uniform, `r_k ~ Uniform[-1, 1]` independent of `a_k`, `d = (3/2, 3/2)`, and
`p* = 0`. -/
theorem exists_isIIDOLP_dimTwo :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : ℕ → Ω → EuclideanSpace ℝ (Fin 2) × ℝ)
      (d pStar : EuclideanSpace ℝ (Fin 2)),
      IsIIDOLP μ X d pStar 1 2 1 1 (1 / 2) (1 / 2) (1 / 2) := by
  let ν_idx : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  have hν_idx : IsProbabilityMeasure ν_idx := ⟨by
    simp only [ν_idx, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_ofNat, ENat.toENNReal_ofNat]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  let ν_r : Measure ℝ := TauCeti.Probability.uniformMeasure (-1) 1
  have hν_r : IsProbabilityMeasure ν_r :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  let ρ : Measure (Fin 2 × ℝ) := ν_idx.prod ν_r
  let Ω := ℕ → Fin 2 × ℝ
  let μ : Measure Ω := Measure.infinitePi fun _ : ℕ ↦ ρ
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k ↦ EuclideanSpace.single k (1 : ℝ)
  let X : ℕ → Ω → EuclideanSpace ℝ (Fin 2) × ℝ := fun k ω ↦ (e (ω k).1, (ω k).2)
  have hX_meas (k : ℕ) : Measurable (X k) :=
    ((measurable_of_finite e).comp (measurable_fst.comp (measurable_pi_apply k))).prodMk
      (measurable_snd.comp (measurable_pi_apply k))
  let d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ (3 / 2 : ℝ)
  have heval0 : μ.map (fun ω : Ω ↦ ω 0) = ρ :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ρ) 0).map_eq
  have hr0_map : μ.map (fun ω : Ω ↦ (X 0 ω).2) = ν_r := by
    rw [show (fun ω : Ω ↦ (X 0 ω).2) = Prod.snd ∘ (fun ω : Ω ↦ ω 0) from rfl,
      ← Measure.map_map measurable_snd (measurable_pi_apply 0), heval0,
      Measure.map_snd_prod, measure_univ, one_smul]
  have hm_a0 : Measurable fun ω : Ω ↦ (X 0 ω).1 := measurable_fst.comp (hX_meas 0)
  have hm_r0 : Measurable fun ω : Ω ↦ (X 0 ω).2 := measurable_snd.comp (hX_meas 0)
  have ha0_map : μ.map (fun ω : Ω ↦ (X 0 ω).1) = ν_idx.map e := by
    have hm_e : Measurable (e ∘ Prod.fst : Fin 2 × ℝ → EuclideanSpace ℝ (Fin 2)) :=
      (measurable_of_finite e).comp measurable_fst
    rw [show (fun ω : Ω ↦ (X 0 ω).1) = (e ∘ Prod.fst) ∘ (fun ω : Ω ↦ ω 0) from rfl,
      ← Measure.map_map hm_e (measurable_pi_apply 0),
      heval0, ← Measure.map_map (measurable_of_finite e) measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul]
  have hX0_r_ae : ∀ᵐ ω ∂μ, |(X 0 ω).2| ≤ 1 := by
    have hIoc : ∀ᵐ ω ∂μ, (X 0 ω).2 ∈ Set.Ioc (-1 : ℝ) 1 :=
      (ae_map_iff hm_r0.aemeasurable measurableSet_Ioc).mp
        (by rw [hr0_map]; exact TauCeti.Probability.ae_mem_Ioc_uniformMeasure)
    exact hIoc.mono fun _ h ↦ abs_le.mpr ⟨by linarith [h.1], h.2⟩
  have hM_eq : ∫ ω, outerProd (X 0 ω).1 ∂μ = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hmap := integral_map (hm_a0.aemeasurable (μ := μ))
      (continuous_outerProd.measurable.aestronglyMeasurable)
    have hmap2 := integral_map (measurable_of_finite e).aemeasurable
      (continuous_outerProd.measurable.aestronglyMeasurable (μ := ν_idx.map e))
    rw [ha0_map] at hmap
    rw [← hmap, hmap2, integral_fintype Integrable.of_finite]
    ext i j
    simp only [Fin.sum_univ_two, show ∀ c : Fin 2, ν_idx.real {c} = 1 / 2 from fun c ↦ by
      simp [ν_idx, Measure.real]]
    fin_cases i <;> fin_cases j <;>
      norm_num [outerProd_apply, e, PiLp.single_apply, Matrix.one_apply]
  have hν_r_Ioi : ∀ v ∈ Set.Icc (-1 : ℝ) 1, (ν_r (Set.Ioi v)).toReal = (1 - v) / 2 := fun v hv ↦ by
    have hsing : ν_r {v} = 0 := by
      rw [TauCeti.Probability.uniformMeasure_apply,
        nonpos_iff_eq_zero.mp ((measure_mono Set.inter_subset_left).trans_eq Real.volume_singleton),
        mul_zero]
    have hIci_eq : Set.Ici v = {v} ∪ Set.Ioi v := by
      ext y; simp only [Set.mem_Ici, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioi]
      exact ⟨fun h ↦ (eq_or_lt_of_le h).imp Eq.symm id,
        fun h ↦ h.elim (fun he ↦ he ▸ le_rfl) le_of_lt⟩
    rw [show ν_r (Set.Ioi v) = ν_r (Set.Ici v) from by
        rw [hIci_eq, measure_union (Set.disjoint_singleton_left.mpr (Set.notMem_Ioi.mpr le_rfl))
          measurableSet_Ioi, hsing, zero_add],
      TauCeti.Probability.uniformMeasure_Ici (by norm_num) hv.1,
      ENNReal.toReal_ofReal (by linarith [hv.2])]; ring
  have hcomp_eq : μ.map (fun ω ↦ ((X 0 ω).1, (X 0 ω).2)) =
      (μ.map fun ω ↦ (X 0 ω).1).compProd (Kernel.const _ ν_r) := by
    rw [show (fun ω : Ω ↦ ((X 0 ω).1, (X 0 ω).2)) = (Prod.map e id) ∘ (fun ω : Ω ↦ ω 0) from rfl,
      ← Measure.map_map ((measurable_of_finite e).prodMap measurable_id) (measurable_pi_apply 0),
      heval0, show ρ = ν_idx.prod ν_r from rfl,
      ← Measure.map_prod_map _ _ (measurable_of_finite e) measurable_id, Measure.map_id, ha0_map,
      Measure.compProd_const]
  have hcd := condDistrib_ae_eq_of_measure_eq_compProd
    hm_a0.aemeasurable hm_r0.aemeasurable hcomp_eq
  have hfin2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  have hae_range : ∀ᵐ x ∂(μ.map fun ω ↦ (X 0 ω).1), x = e 0 ∨ x = e 1 := by
    have hsupp : (μ.map fun ω ↦ (X 0 ω).1) ({e 0, e 1}ᶜ) = 0 := by
      rw [Measure.map_apply hm_a0 ((Set.toFinite ({e 0, e 1} :
        Set (EuclideanSpace ℝ (Fin 2)))).measurableSet.compl)]
      have hemp : (fun ω : Ω ↦ (X 0 ω).1) ⁻¹' ({e 0, e 1}ᶜ) = ∅ := by
        ext ω; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_insert_iff,
          Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_not, X]
        exact (hfin2 (ω 0).1).imp (fun h ↦ by rw [h]) (fun h ↦ by rw [h])
      rw [hemp, measure_empty]
    exact ae_iff.mpr (by convert hsupp using 2; ext x; simp)
  have hIID : IsIIDOLP μ X d 0 1 2 1 1 (1 / 2) (1 / 2) (1 / 2) :=
    { hd_under_pos := one_pos
      hd_bounds := fun i ↦ by fin_cases i <;> norm_num [d]
      hrbar_pos := one_pos
      habar_pos := one_pos
      hlamMin_pos := by norm_num
      hlamDens_pos := by norm_num
      hmuDens_pos := by norm_num
      hX_meas := hX_meas
      hX_iIndep := (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ ρ)).comp
        (fun _ z ↦ (e z.1, z.2)) fun _ ↦ (measurable_of_finite e).prodMap measurable_id
      hX_ident := fun k ↦ (Measure.identDistrib_eval_infinitePi ρ k 0).comp
        ((measurable_of_finite e).prodMap measurable_id)
      ha_bdd := ae_of_all μ fun ω ↦ by simp [X, e, PiLp.norm_single]
      hr_bdd := hX0_r_ae
      hM_lambdaMin := by
        rw [hM_eq, Matrix.isSymm_one.lambdaMin_smul (by norm_num), Matrix.lambdaMin_one, mul_one]
      hdens := fun q hq ↦ by
        have hq_mem := mem_omegaP_iff.mp hq
        have hq_le1 : ∀ i : Fin 2, q i ≤ 1 := fun i ↦ by
          have h := Finset.single_le_sum (fun j _ ↦ hq_mem.1 j) (Finset.mem_univ i)
          have hsum := hq_mem.2; rw [div_one] at hsum; exact h.trans hsum
        filter_upwards [hcd, hae_range] with x hx_cd hx_eq
        rw [hx_cd, Kernel.const_apply, inner_zero_right]
        have hx_in_Icc : ⟪x, q⟫_ℝ ∈ Set.Icc (-1 : ℝ) 1 := by
          rcases hx_eq with rfl | rfl
          · simp only [e, EuclideanSpace.inner_single_left, map_one, one_mul]
            exact ⟨by linarith [hq_mem.1 0], hq_le1 0⟩
          · simp only [e, EuclideanSpace.inner_single_left, map_one, one_mul]
            exact ⟨by linarith [hq_mem.1 1], hq_le1 1⟩
        rw [hν_r_Ioi ⟪x, q⟫_ℝ hx_in_Icc, hν_r_Ioi 0 ⟨by norm_num, by norm_num⟩]
        have habs : |(1 - ⟪x, q⟫_ℝ) / 2 - (1 - 0) / 2| = 1 / 2 * |⟪x, q⟫_ℝ - 0| := by
          rw [show (1 - ⟪x, q⟫_ℝ) / 2 - (1 - 0) / 2 = -(⟪x, q⟫_ℝ / 2) by ring, abs_neg,
            sub_zero, abs_div, abs_two]; ring
        rw [habs]; exact ⟨le_rfl, le_rfl⟩
      hpStar_nn := fun _ ↦ le_rfl
      hpStar_min := fun p hp ↦ by
        have hm0 : Integrable (fun ω ↦ olpH d 0 (X 0 ω).1 (X 0 ω).2) μ := by
          have ha_int : Integrable (fun ω ↦ (X 0 ω).1) μ :=
            Integrable.of_bound hm_a0.aestronglyMeasurable 1
              (ae_of_all μ fun ω ↦ by simp [X, e, PiLp.norm_single])
          have hr_int : Integrable (fun ω ↦ (X 0 ω).2) μ :=
            Integrable.of_bound hm_r0.aestronglyMeasurable 1
              (hX0_r_ae.mono fun _ h ↦ by simpa [Real.norm_eq_abs] using h)
          exact integrable_olpH d 0 ha_int hr_int
        have hmp : Integrable (fun ω ↦ olpH d p (X 0 ω).1 (X 0 ω).2) μ := by
          have ha_int : Integrable (fun ω ↦ (X 0 ω).1) μ :=
            Integrable.of_bound hm_a0.aestronglyMeasurable 1
              (ae_of_all μ fun ω ↦ by simp [X, e, PiLp.norm_single])
          have hr_int : Integrable (fun ω ↦ (X 0 ω).2) μ :=
            Integrable.of_bound hm_r0.aestronglyMeasurable 1
              (hX0_r_ae.mono fun _ h ↦ by simpa [Real.norm_eq_abs] using h)
          exact integrable_olpH d p ha_int hr_int
        refine integral_mono hm0 hmp fun ω ↦ ?_
        simp only [olpH_def, inner_zero_right, sub_zero, zero_add]
        have hdp : ⟪d, p⟫_ℝ = (3 / 2 : ℝ) * (p 0 + p 1) := by
          rw [PiLp.inner_apply, Fin.sum_univ_two]
          simp only [d, RCLike.inner_apply, conj_trivial]; ring
        have hap : ⟪(X 0 ω).1, p⟫_ℝ ≤ p 0 + p 1 := by
          rcases hfin2 (ω 0).1 with h0 | h1
          · simp only [X, h0, e, EuclideanSpace.inner_single_left, map_one, one_mul]
            linarith [hp 1]
          · simp only [X, h1, e, EuclideanSpace.inner_single_left, map_one, one_mul]
            linarith [hp 0]
        have hsum_nn : 0 ≤ p 0 + p 1 := add_nonneg (hp 0) (hp 1)
        exact max_le
          (by linarith [le_max_left ((X 0 ω).2 - ⟪(X 0 ω).1, p⟫_ℝ) 0])
          (add_nonneg (by linarith) (le_max_right _ _))
      hstrict_comp := fun i ↦ by
        refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
        have hpt (ω : Ω) : (1 / 2 : ℝ) ≤ olpSubgrad d 0 (X 0 ω).1 (X 0 ω).2 i := by
          rw [olpSubgrad_apply]
          have hd_eq : d i = 3 / 2 := by fin_cases i <;> rfl
          have he_le1 : (X 0 ω).1 i ≤ 1 := by
            have h1 := (abs_le.mp (by simpa [Real.norm_eq_abs] using
              (PiLp.norm_apply_le (X 0 ω).1 i).trans (by simp [X, e, PiLp.norm_single] :
                ‖(X 0 ω).1‖ ≤ 1))).2
            exact h1
          have he_nn : 0 ≤ (X 0 ω).1 i := by
            rcases hfin2 (ω 0).1 with h0 | h1
            · simp only [X, h0, e, PiLp.single_apply]; split_ifs <;> norm_num
            · simp only [X, h1, e, PiLp.single_apply]; split_ifs <;> norm_num
          rw [hd_eq]
          split_ifs <;> linarith
        have hint : Integrable (fun ω ↦ olpSubgrad d 0 (X 0 ω).1 (X 0 ω).2 i) μ := by
          refine Integrable.of_bound ?_ (3 / 2 + 1) (ae_of_all μ fun ω ↦ ?_)
          · simp_rw [olpSubgrad_apply]
            exact (measurable_const.sub (((PiLp.continuous_apply 2
              (fun _ : Fin 2 ↦ ℝ) i).measurable.comp hm_a0).mul
              (Measurable.ite (measurableSet_lt
                ((continuous_inner.comp (continuous_id.prodMk continuous_const)).measurable.comp
                hm_a0) hm_r0) measurable_const measurable_const))).aestronglyMeasurable
          · rw [olpSubgrad_apply, Real.norm_eq_abs]
            have hd_eq : d i = 3 / 2 := by fin_cases i <;> rfl
            have ha_abs : |(X 0 ω).1 i| ≤ 1 := by
              simpa [Real.norm_eq_abs] using
                (PiLp.norm_apply_le (X 0 ω).1 i).trans (by simp [X, e, PiLp.norm_single] :
                  ‖(X 0 ω).1‖ ≤ 1)
            rw [hd_eq]
            split_ifs <;> exact abs_sub_le_iff.mpr ⟨by linarith [(abs_le.mp ha_abs).1],
              by linarith [(abs_le.mp ha_abs).2]⟩
        have hle := integral_mono (integrable_const (1 / 2 : ℝ)) hint hpt
        rw [integral_const, probReal_univ, one_smul] at hle
        linarith }
  exact ⟨Ω, inferInstance, μ, inferInstance, X, d, 0, hIID⟩

/-- Non-vacuity witness: `IsRegenerativeOLP` is jointly satisfiable in dimension `m = 2` with
`T = 1` via `IsIIDOLP.to_isRegenerativeOLP`. -/
theorem exists_isRegenerativeOLP_dimTwo :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin 2) × ℝ) 1)
      (d pStar : EuclideanSpace ℝ (Fin 2)),
      IsRegenerativeOLP P d pStar 1 2 1 1 (1 / 2) (1 / 2) (1 / 2) := by
  obtain ⟨Ω, _, μ, _, X, d, pStar, hIID⟩ := exists_isIIDOLP_dimTwo
  exact ⟨Ω × (ℕ → ℕ → EuclideanSpace ℝ (Fin 2)), inferInstance,
    iidRegenMeasure μ (X 0) (hIID.hX_meas 0), inferInstance,
    iidRegenProcess X hIID.hX_meas hIID.hX_iIndep hIID.hX_ident, d, pStar,
    hIID.to_isRegenerativeOLP⟩

end NonVacuityDimTwo

end Papers.arxiv_2209_08657

end
end
