module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hisham Husain, Vu Nguyen, Anton van den
   Hengel, "Distributionally Robust Bayesian Optimization with $\varphi$-divergences",
   arXiv:2203.02128 (v1), https://arxiv.org/abs/2203.02128. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02128.LagrangianDuality
public import Mathlib.Probability.Moments.Variance

import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous

/-!
# Canonical $\varphi$-Divergence Examples: $\chi^2$, Total Variation, and KL Duality

Closed-form dual simplifications, exact distributionally robust objectives, domain-validity
conditions, and finite-space counterexamples for $\chi^2$, Total Variation, and KL divergences
from Section 3 and Appendices B–C of *Distributionally Robust Bayesian Optimization with
$\varphi$-divergences* (`arXiv:2203.02128v1`), proved under standard Lean axioms. Divergence-to-TV
comparison bounds and Section 4.1 structural ablations live in `DivergenceComparison.lean`.

## Main declarations

* **Examples 2 & 7 ($\chi^2$-divergence)**: `chiSqMeanVarPenalty`, `iSup_b_chiSq_dual_eq`,
  `iSup_fenchelConjReal_phiChiSq_eq`, `chiSqMeanVarPenalty_le_worstCasePhiExpect`,
  `signedWorstCasePhiExpect_phiChiSq_eq`, `signedDrboObjective_phiChiSq_eq`,
  `worstCasePhiExpect_phiChiSq_eq`, `drboObjective_phiChiSq_eq`, `example2_chiSq_repaired`,
  `drboObjective_phiChiSq_empiricalContextMeasure`, `counterexample_example2_chiSq_large_eps_bool`.
* **Lemma 9 and Examples 3 & 8 (Total Variation)**: `sSup_abs_sub_eq_max`,
  `lemma9_inf_sup_abs_sub`, `lemma9_inf_sup_abs_sub_attained`, `tvRangePenalty`,
  `tvRangePenalty_le_worstCasePhiExpect`, `worstCasePhiExpect_phiTV_eq`, `drboObjective_phiTV_eq`,
  `example3_tv_repaired`, `counterexample_example3_tv_large_eps_bool`,
  `counterexample_example3_tv_singleton_support_bool`.
* **Example 15 (KL-divergence strong duality)**: `klDualTerm`, `klDualPerspective`,
  `sup_drboDualTerm_phiKL_eq_klDualTerm`, `worstCasePhiExpect_phiKL_eq`,
  `example15_kl_strong_duality`, `tendsto_klDualTerm_nhdsWithin_zero`,
  `worstCasePhiExpect_phiKL_eq_iSup_nonneg`, `example15_kl_strong_duality_nonneg`.

## Source correspondence

* Section 3 (`content/theory.tex:31-46`): Examples 2–3.
* Appendices B–C (`content/appendix_August.tex:105-152, 279-303`): Example 7 (Example 2), Lemma 9,
  Example 8 (Example 3), and Example 15.

## Formalization Notes

* `content/theory.tex:31-37` and `content/appendix_August.tex:105-126` (Examples 2 & 7,
  `arXiv:2203.02128v1`): the unrestricted conjugate $(\lambda \varphi)^\star(u) = u^2/(4\lambda)+u$
  corresponds to signed unit-mass densities; over probability measures $\Delta(\mathcal{C})$ the
  mean-variance formula requires small radius (e.g.
  $\varepsilon_t (\sup_c g(c) - \mathbb{E}_{p_t}[g])^2 \le \mathrm{Var}_{p_t}(g)$) and fails for
  larger $\varepsilon_t$ (`counterexample_example2_chiSq_large_eps_bool`).
* `content/theory.tex:40-46` and `content/appendix_August.tex:128-152` (Examples 3 & 8,
  `arXiv:2203.02128v1`): over $\Delta(\mathcal{C})$ the range-penalty formula requires sufficient
  reference mass on $\arg\max g$ ($\varepsilon_t / 2 \le p_t(\{g = \sup g\})$) and positive mass on
  $\arg\min g$ (`counterexample_example3_tv_large_eps_bool`,
  `counterexample_example3_tv_singleton_support_bool`).
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2203_02128

/-! ### Internal integrability and Cauchy–Schwarz helpers -/

private lemma integrable_of_bdd_meas {C : Type*} [MeasurableSpace C] (μ : Measure C)
    [IsFiniteMeasure μ] {h : C → ℝ} (hm : Measurable h) {m M : ℝ}
    (hle : ∀ c, m ≤ h c) (hge : ∀ c, h c ≤ M) : Integrable h μ :=
  Integrable.of_mem_Icc m M hm.aemeasurable (ae_of_all _ fun c ↦ ⟨hle c, hge c⟩)

private lemma abs_le_max_of_bdd {C : Type*} {m M : ℝ} {g : C → ℝ} (hm : ∀ c, m ≤ g c)
    (hM : ∀ c, g c ≤ M) (c : C) : |g c| ≤ max |m| |M| :=
  abs_le.mpr ⟨le_trans (neg_le_neg (le_max_left _ _)) (by linarith [neg_abs_le m, hm c]),
    le_trans (hM c) (le_trans (le_abs_self M) (le_max_right _ _))⟩

private lemma integrable_mul_of_bdd {C : Type*} [MeasurableSpace C] {p : Measure C}
    {r g : C → ℝ} (hr : Integrable r p) (hgm : Measurable g) {m M : ℝ}
    (hm : ∀ c, m ≤ g c) (hM : ∀ c, g c ≤ M) : Integrable (fun c ↦ r c * g c) p :=
  (hr.bdd_mul hgm.aestronglyMeasurable
    (ae_of_all _ fun c ↦ by rw [Real.norm_eq_abs]; exact abs_le_max_of_bdd hm hM c)).congr
    (ae_of_all _ fun c ↦ mul_comm _ _)

private lemma integrable_sub_mean_sq {C : Type*} [MeasurableSpace C] {p : Measure C}
    [IsProbabilityMeasure p] {g : C → ℝ} (hgm : Measurable g) {m M : ℝ}
    (hm : ∀ c, m ≤ g c) (hM : ∀ c, g c ≤ M) :
    Integrable (fun c ↦ (g c - ∫ c', g c' ∂p) ^ 2) p :=
  integrable_of_bdd_meas p ((hgm.sub measurable_const).pow_const 2) (fun _ ↦ sq_nonneg _)
    (fun c ↦ by
      have hbd : |g c - ∫ c', g c' ∂p| ≤ max |m| |M| + |∫ c', g c' ∂p| :=
        (abs_sub _ _).trans (add_le_add (abs_le_max_of_bdd hm hM c) le_rfl)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hbd 2)

private lemma sq_integral_mul_le {C : Type*} [MeasurableSpace C] (p : Measure C) {u v : C → ℝ}
    (hu2 : Integrable (fun c ↦ u c ^ 2) p) (hv2 : Integrable (fun c ↦ v c ^ 2) p)
    (huv : Integrable (fun c ↦ u c * v c) p) :
    (∫ c, u c * v c ∂p) ^ 2 ≤ (∫ c, u c ^ 2 ∂p) * (∫ c, v c ^ 2 ∂p) := by
  set A := ∫ c, u c ^ 2 ∂p
  set B := ∫ c, v c ^ 2 ∂p
  set K := ∫ c, u c * v c ∂p
  rcases (integral_nonneg fun _ ↦ sq_nonneg (v _)).eq_or_lt with hB0 | hB_pos
  · have hv_ae : (fun c ↦ v c ^ 2) =ᵐ[p] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hv2).mp hB0.symm
    have huv_ae : (fun c ↦ u c * v c) =ᵐ[p] 0 :=
      hv_ae.mono fun c hc ↦ by simp [sq_eq_zero_iff.mp hc]
    have hK0 : K = 0 := by dsimp [K]; rw [integral_congr_ae huv_ae]; simp
    dsimp [B]; rw [hK0, ← hB0]; simp
  · have hquad : 0 ≤ B ^ 2 * A - 2 * B * K * K + K ^ 2 * B := by
      have heq : (fun c ↦ (B * u c - K * v c) ^ 2) =
          fun c ↦ B ^ 2 * u c ^ 2 - 2 * B * K * (u c * v c) + K ^ 2 * v c ^ 2 := by ext c; ring
      have h12 : Integrable (fun c ↦ B ^ 2 * u c ^ 2 - 2 * B * K * (u c * v c)) p :=
        (hu2.const_mul (B ^ 2)).sub (huv.const_mul (2 * B * K))
      calc 0 ≤ ∫ c, (B * u c - K * v c) ^ 2 ∂p := integral_nonneg fun _ ↦ sq_nonneg _
        _ = B ^ 2 * A - 2 * B * K * K + K ^ 2 * B := by
          rw [heq, integral_add h12 (hv2.const_mul (K ^ 2)),
            integral_sub (hu2.const_mul (B ^ 2)) (huv.const_mul (2 * B * K)),
            integral_const_mul, integral_const_mul, integral_const_mul]
    have hsub : 0 ≤ A * B - K ^ 2 := nonneg_of_mul_nonneg_right (by linarith) hB_pos
    linarith

/-! ### 1. Examples 2 & 7: $\chi^2$-Divergence and Mean-Variance Regularization -/

section Example2ChiSq

/-- Mean-variance robustness functional `∫ c, g c ∂p - √(ε * Var_p(g))` from Examples 2 & 7. -/
def chiSqMeanVarPenalty {C : Type*} [MeasurableSpace C] (p : Measure C) (ε : ℝ)
    (g : C → ℝ) : ℝ :=
  ∫ c, g c ∂p - Real.sqrt (ε * ProbabilityTheory.variance g p)

theorem chiSqMeanVarPenalty_def {C : Type*} [MeasurableSpace C] (p : Measure C) (ε : ℝ)
    (g : C → ℝ) :
    chiSqMeanVarPenalty p ε g = ∫ c, g c ∂p - Real.sqrt (ε * ProbabilityTheory.variance g p) := by
  rfl

/-- Inner `b`-optimization identity for the unrestricted $\chi^2$ Fenchel dual (`λ > 0`). -/
theorem iSup_b_chiSq_dual_eq {C : Type*} [MeasurableSpace C] {p : Measure C}
    [IsProbabilityMeasure p] {ε lam : ℝ} (hlam : 0 < lam) {g : C → ℝ} (hgm : Measurable g)
    {m M : ℝ} (hm : ∀ c, m ≤ g c) (hM : ∀ c, g c ≤ M) :
    (⨆ b : ℝ, (b - lam * ε - lam * ∫ c, fenchelConjReal phiChiSq ((b - g c) / lam) ∂p)) =
      ∫ c, g c ∂p - lam * ε - ProbabilityTheory.variance g p / (4 * lam) := by
  let μg : ℝ := ∫ c, g c ∂p
  have hg_int : Integrable g p := integrable_of_bdd_meas p hgm hm hM
  have hdev_int : Integrable (fun c ↦ g c - μg) p := hg_int.sub (integrable_const μg)
  have hdev2_int : Integrable (fun c ↦ (g c - μg) ^ 2) p := integrable_sub_mean_sq hgm hm hM
  have hvar : ProbabilityTheory.variance g p = ∫ c, (g c - μg) ^ 2 ∂p :=
    ProbabilityTheory.variance_eq_integral hgm.aemeasurable
  have hterm : ∀ b : ℝ,
      b - lam * ε - lam * ∫ c, fenchelConjReal phiChiSq ((b - g c) / lam) ∂p =
        μg - lam * ε - ProbabilityTheory.variance g p / (4 * lam) -
          (b - μg) ^ 2 / (4 * lam) := fun b ↦ by
    simp_rw [fenchelConjReal_phiChiSq]
    have hbg_eq : (fun c ↦ ((b - g c) / lam) ^ 2 / 4 + (b - g c) / lam) =
        fun c ↦ ((g c - μg) ^ 2 - 2 * (b - μg) * (g c - μg) + (b - μg) ^ 2) /
          (4 * lam ^ 2) + (b - g c) / lam := by
      ext c; field_simp [hlam.ne']; ring
    have hquad_sub : Integrable (fun c ↦ (g c - μg) ^ 2 - 2 * (b - μg) * (g c - μg)) p :=
      hdev2_int.sub (hdev_int.const_mul (2 * (b - μg)))
    have hquad_int : Integrable
        (fun c ↦ (g c - μg) ^ 2 - 2 * (b - μg) * (g c - μg) + (b - μg) ^ 2) p :=
      hquad_sub.add (integrable_const ((b - μg) ^ 2))
    have hlin_int : Integrable (fun c ↦ (b - g c) / lam) p :=
      ((integrable_const b).sub hg_int).div_const lam
    rw [hbg_eq, integral_add (hquad_int.div_const (4 * lam ^ 2)) hlin_int, integral_div,
      integral_div, integral_add hquad_sub (integrable_const ((b - μg) ^ 2)),
      integral_sub hdev2_int (hdev_int.const_mul (2 * (b - μg))), integral_const_mul,
      integral_sub hg_int (integrable_const μg), integral_sub (integrable_const b) hg_int,
      integral_const, integral_const, integral_const, probReal_univ, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, ← hvar]
    dsimp only [μg]
    field_simp [hlam.ne']
    ring
  simp_rw [hterm]
  let val := μg - lam * ε - ProbabilityTheory.variance g p / (4 * lam)
  have hle : ∀ b : ℝ, val - (b - μg) ^ 2 / (4 * lam) ≤ val := fun b ↦ by
    have : 0 ≤ (b - μg) ^ 2 / (4 * lam) := div_nonneg (sq_nonneg _) (by positivity)
    linarith
  refine le_antisymm (ciSup_le hle) ?_
  have hpt := le_ciSup ⟨val, by rintro _ ⟨b, rfl⟩; exact hle b⟩ μg
  dsimp only [val] at hpt
  simpa using hpt

/-- Appendix B dual-simplification identity for $\chi^2$-divergence: optimizing the unrestricted
Fenchel dual over `λ > 0` and `b ∈ ℝ` yields `chiSqMeanVarPenalty p ε g`. -/
theorem iSup_fenchelConjReal_phiChiSq_eq {C : Type*} [MeasurableSpace C] {p : Measure C}
    [IsProbabilityMeasure p] {ε : ℝ} (hε : 0 < ε) {g : C → ℝ} (hgm : Measurable g)
    {m M : ℝ} (hm : ∀ c, m ≤ g c) (hM : ∀ c, g c ≤ M) :
    (⨆ (lam : {l : ℝ // 0 < l}) (b : ℝ),
      (b - lam.1 * ε - lam.1 * ∫ c, fenchelConjReal phiChiSq ((b - g c) / lam.1) ∂p)) =
      chiSqMeanVarPenalty p ε g := by
  have hstep : ∀ lam : {l : ℝ // 0 < l},
      (⨆ b : ℝ, (b - lam.1 * ε - lam.1 * ∫ c, fenchelConjReal phiChiSq ((b - g c) / lam.1) ∂p)) =
        ∫ c, g c ∂p - lam.1 * ε - ProbabilityTheory.variance g p / (4 * lam.1) :=
    fun lam ↦ iSup_b_chiSq_dual_eq lam.2 hgm hm hM
  simp_rw [hstep]
  rw [chiSqMeanVarPenalty_def]
  let μg : ℝ := ∫ c, g c ∂p
  let V : ℝ := ProbabilityTheory.variance g p
  have hV : 0 ≤ V := ProbabilityTheory.variance_nonneg g p
  have hamgm : ∀ lam : {l : ℝ // 0 < l},
      μg - lam.1 * ε - V / (4 * lam.1) ≤ μg - Real.sqrt (ε * V) := fun ⟨l, hl⟩ ↦ by
    have hsq : 0 ≤ (Real.sqrt (l * ε) - Real.sqrt (V / (4 * l))) ^ 2 := sq_nonneg _
    rw [sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), mul_assoc,
      ← Real.sqrt_mul (by positivity : 0 ≤ l * ε)] at hsq
    have hprod : l * ε * (V / (4 * l)) = (ε * V) / 4 := by field_simp [hl.ne']
    rw [hprod, Real.sqrt_div (by positivity : 0 ≤ ε * V),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two] at hsq
    linarith
  have hbdd : BddAbove (Set.range fun lam : {l : ℝ // 0 < l} ↦
      μg - lam.1 * ε - V / (4 * lam.1)) := ⟨μg - Real.sqrt (ε * V), by
    rintro _ ⟨lam, rfl⟩; exact hamgm lam⟩
  have : Nonempty {l : ℝ // 0 < l} := ⟨⟨1, zero_lt_one⟩⟩
  refine le_antisymm (ciSup_le hamgm) ?_
  rcases eq_or_lt_of_le hV with hV0 | hV_pos
  · dsimp only [V] at hV0 hbdd
    simp only [← hV0, mul_zero, Real.sqrt_zero, sub_zero, zero_div] at hbdd ⊢
    by_contra! hlt
    let S := ⨆ lam : {l : ℝ // 0 < l}, (μg - lam.1 * ε)
    have hlt' : S < μg := hlt
    have hδ : 0 < μg - S := sub_pos.mpr hlt'
    let l₀ : {l : ℝ // 0 < l} := ⟨(μg - S) / (2 * ε), div_pos hδ (by positivity)⟩
    have hle := le_ciSup (f := fun lam : {l : ℝ // 0 < l} ↦ μg - lam.1 * ε) hbdd l₀
    have hl₀_eq : l₀.1 * ε = (μg - S) / 2 := by dsimp [l₀]; field_simp [hε.ne']
    change μg - l₀.1 * ε ≤ S at hle
    linarith
  · let lStar : ℝ := Real.sqrt (V / (4 * ε))
    have hlStar_pos : 0 < lStar := Real.sqrt_pos.mpr (div_pos hV_pos (by positivity))
    have hpt := le_ciSup hbdd ⟨lStar, hlStar_pos⟩
    dsimp only at hpt
    have hval : lStar * ε + V / (4 * lStar) = Real.sqrt (ε * V) := by
      have h1 : lStar ^ 2 = V / (4 * ε) := Real.sq_sqrt (by positivity)
      have h2 : (lStar * ε + V / (4 * lStar)) ^ 2 = ε * V := by
        calc (lStar * ε + V / (4 * lStar)) ^ 2
            = (4 * lStar ^ 2 * ε + V) ^ 2 / (16 * lStar ^ 2) := by
                field_simp [hlStar_pos.ne']; ring
          _ = ε * V := by rw [h1]; field_simp [hε.ne', hV_pos.ne']; ring
      rw [← Real.sqrt_sq (by positivity : 0 ≤ lStar * ε + V / (4 * lStar)), h2]
    linarith

private lemma chiSqMeanVarPenalty_le_signed_integral {C : Type*} [MeasurableSpace C]
    {p : Measure C} [IsProbabilityMeasure p] {ε : ℝ} (_hε : 0 ≤ ε) {g r : C → ℝ}
    (hgm : Measurable g) {m M : ℝ} (hm : ∀ c, m ≤ g c) (hM : ∀ c, g c ≤ M)
    (hr : r ∈ signedPhiDroBall phiChiSq p ε) :
    chiSqMeanVarPenalty p ε g ≤ ∫ c, r c * g c ∂p := by
  rw [mem_signedPhiDroBall_iff] at hr
  rcases hr with ⟨hr_int, hφ_int, hr_sum, hdiv⟩
  let μg : ℝ := ∫ c, g c ∂p
  have hg_int : Integrable g p := integrable_of_bdd_meas p hgm hm hM
  have hrg_int : Integrable (fun c ↦ r c * g c) p := integrable_mul_of_bdd hr_int hgm hm hM
  have hu2 : Integrable (fun c ↦ (r c - 1) ^ 2) p := by simpa only [phiChiSq_apply] using hφ_int
  have hv2 : Integrable (fun c ↦ (g c - μg) ^ 2) p := integrable_sub_mean_sq hgm hm hM
  have huv : Integrable (fun c ↦ (r c - 1) * (g c - μg)) p :=
    integrable_mul_of_bdd (hr_int.sub (integrable_const 1)) (hgm.sub measurable_const)
      (fun c ↦ sub_le_sub_right (hm c) μg) (fun c ↦ sub_le_sub_right (hM c) μg)
  have hdiff : ∫ c, (r c - 1) * (g c - μg) ∂p = ∫ c, r c * g c ∂p - μg := by
    have heq : (fun c ↦ (r c - 1) * (g c - μg)) =
        fun c ↦ r c * g c - g c - (r c - 1) * μg := by ext c; ring
    have h12 : Integrable (fun c ↦ r c * g c - g c) p := hrg_int.sub hg_int
    have h3 : Integrable (fun c ↦ (r c - 1) * μg) p :=
      (hr_int.sub (integrable_const 1)).mul_const μg
    rw [heq, integral_sub h12 h3,
      integral_sub hrg_int hg_int, integral_mul_const, integral_sub hr_int (integrable_const 1),
      hr_sum, integral_const, probReal_univ, smul_eq_mul]
    dsimp only [μg]; ring
  have hcs := sq_integral_mul_le p hu2 hv2 huv
  rw [hdiff, ← ProbabilityTheory.variance_eq_integral hgm.aemeasurable] at hcs
  have hdiv' : ∫ c, (r c - 1) ^ 2 ∂p ≤ ε := by
    simpa only [signedPhiDiv_def, phiChiSq_apply] using hdiv
  have hprod : (∫ c, (r c - 1) ^ 2 ∂p) * ProbabilityTheory.variance g p ≤
      ε * ProbabilityTheory.variance g p :=
    mul_le_mul_of_nonneg_right hdiv' (ProbabilityTheory.variance_nonneg g p)
  have habs : |∫ c, r c * g c ∂p - μg| ≤ Real.sqrt (ε * ProbabilityTheory.variance g p) := by
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
    exact Real.sqrt_le_sqrt (hcs.trans hprod)
  rw [chiSqMeanVarPenalty_def]
  linarith [(abs_le.mp habs).1]

/-- Universal mean-variance lower bound: `chiSqMeanVarPenalty p ε g ≤ worstCasePhiExpect ...`
holds for every radius `0 ≤ ε` without upper bounds on `ε`. -/
theorem chiSqMeanVarPenalty_le_worstCasePhiExpect {C : Type*} [MeasurableSpace C]
    {p : Measure C} [IsProbabilityMeasure p] {ε : ℝ} (hε : 0 ≤ ε) {g : C → ℝ}
    (hgm : Measurable g) {m M : ℝ} (hm : ∀ c, m ≤ g c) (hM : ∀ c, g c ≤ M) :
    chiSqMeanVarPenalty p ε g ≤ worstCasePhiExpect phiChiSq p ε g := by
  rw [worstCasePhiExpect_eq_nonnegWorstCasePhiExpect
    (convexOn_phiChiSq.subset (subset_univ _) (convex_Ioi 0)) phiChiSq_one
    (continuous_phiChiSq.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hε hgm hm hM,
    nonnegWorstCasePhiExpect_def]
  refine le_csInf ⟨_, ⟨_, one_mem_nonnegPhiDroBall phiChiSq_one p hε, rfl⟩⟩ ?_
  rintro _ ⟨r, hr, rfl⟩
  exact chiSqMeanVarPenalty_le_signed_integral hε hgm hm hM (mem_nonnegPhiDroBall_iff _ _ _ _ |>.mp
    hr).2

/-- Exact signed-density $\chi^2$ DRO identity for all `0 ≤ ε`. -/
theorem signedWorstCasePhiExpect_phiChiSq_eq {C : Type*} [MeasurableSpace C]
    {p : Measure C} [IsProbabilityMeasure p] {ε : ℝ} (hε : 0 ≤ ε) {g : C → ℝ}
    (hgm : Measurable g) {m M : ℝ} (hm : ∀ c, m ≤ g c) (hM : ∀ c, g c ≤ M) :
    signedWorstCasePhiExpect phiChiSq p ε g = chiSqMeanVarPenalty p ε g := by
  rw [signedWorstCasePhiExpect_def]
  have hmem1 := one_mem_signedPhiDroBall phiChiSq_one p hε
  have hbdd : BddBelow ((fun r ↦ ∫ c, r c * g c ∂p) '' signedPhiDroBall phiChiSq p ε) :=
    ⟨chiSqMeanVarPenalty p ε g, by
      rintro _ ⟨r, hr, rfl⟩; exact chiSqMeanVarPenalty_le_signed_integral hε hgm hm hM hr⟩
  refine le_antisymm ?_
    (le_csInf ⟨_, ⟨_, hmem1, rfl⟩⟩ fun _ ⟨r, hr, hx⟩ ↦
      hx ▸ chiSqMeanVarPenalty_le_signed_integral hε hgm hm hM hr)
  let V := ProbabilityTheory.variance g p
  let μg := ∫ c, g c ∂p
  rcases eq_or_lt_of_le (ProbabilityTheory.variance_nonneg g p) with hV0 | hV_pos
  · have h1 := csInf_le hbdd ⟨fun _ ↦ 1, hmem1, rfl⟩
    simpa [chiSqMeanVarPenalty_def, ← hV0] using h1
  · let α := Real.sqrt (ε / V)
    let rStar : C → ℝ := fun c ↦ 1 - α * (g c - μg)
    have hg_int : Integrable g p := integrable_of_bdd_meas p hgm hm hM
    have hdev_int : Integrable (fun c ↦ g c - μg) p := hg_int.sub (integrable_const μg)
    have hr_int : Integrable rStar p := (integrable_const 1).sub (hdev_int.const_mul α)
    have hdev2_int : Integrable (fun c ↦ (g c - μg) ^ 2) p := integrable_sub_mean_sq hgm hm hM
    have hφ_eq : (fun c ↦ phiChiSq (rStar c)) = fun c ↦ α ^ 2 * (g c - μg) ^ 2 := by
      ext c; simp only [phiChiSq_apply, rStar]; ring
    have hφ_int : Integrable (fun c ↦ phiChiSq (rStar c)) p := by
      rw [hφ_eq]; exact hdev2_int.const_mul (α ^ 2)
    have hr_sum : ∫ c, rStar c ∂p = 1 := by
      dsimp only [rStar]
      rw [integral_sub (integrable_const 1) (hdev_int.const_mul α), integral_const_mul,
        integral_sub hg_int (integrable_const μg), integral_const, integral_const,
        probReal_univ, smul_eq_mul, smul_eq_mul]
      dsimp only [μg]; ring
    have hα_sq : α ^ 2 = ε / V := Real.sq_sqrt (div_nonneg hε hV_pos.le)
    have hvar : V = ∫ c, (g c - μg) ^ 2 ∂p :=
      ProbabilityTheory.variance_eq_integral hgm.aemeasurable
    have hdiv : signedPhiDiv phiChiSq p rStar ≤ ε := by
      rw [signedPhiDiv_def, hφ_eq, integral_const_mul, ← hvar, hα_sq, div_mul_cancel₀ _ hV_pos.ne']
    have hr_mem : rStar ∈ signedPhiDroBall phiChiSq p ε := by
      rw [mem_signedPhiDroBall_iff]
      exact ⟨hr_int, hφ_int, hr_sum, hdiv⟩
    have hval : ∫ c, rStar c * g c ∂p = chiSqMeanVarPenalty p ε g := by
      have hrg_eq : (fun c ↦ rStar c * g c) =
          fun c ↦ g c - α * (g c - μg) ^ 2 - α * μg * (g c - μg) := by
        ext c; dsimp only [rStar]; ring
      have hsub1 : Integrable (fun c ↦ g c - α * (g c - μg) ^ 2) p :=
        hg_int.sub (hdev2_int.const_mul α)
      rw [hrg_eq, integral_sub hsub1 (hdev_int.const_mul (α * μg)),
        integral_sub hg_int (hdev2_int.const_mul α), integral_const_mul, integral_const_mul,
        integral_sub hg_int (integrable_const μg), integral_const, probReal_univ, smul_eq_mul,
        ← hvar, chiSqMeanVarPenalty_def]
      have hαV : α * V = Real.sqrt (ε * V) := by
        dsimp only [α, V]
        nth_rw 2 [← Real.sqrt_sq hV_pos.le]
        rw [← Real.sqrt_mul (div_nonneg hε hV_pos.le),
          show ε / V * V ^ 2 = ε * V by field_simp [hV_pos.ne']]
      dsimp only [μg, V] at hαV ⊢
      linarith
    rw [← hval]
    exact csInf_le hbdd ⟨rStar, hr_mem, rfl⟩

/-- Signed-density DRBO objective equality for $\chi^2$-divergence. -/
theorem signedDrboObjective_phiChiSq_eq {X C : Type*} [MeasurableSpace C]
    {p : Measure C} [IsProbabilityMeasure p] {ε : ℝ} (hε : 0 ≤ ε) {f : X → C → ℝ}
    (hfm : ∀ x, Measurable (f x)) (hf_bdd : ∀ x, ∃ m M : ℝ, ∀ c, m ≤ f x c ∧ f x c ≤ M) :
    signedDrboObjective phiChiSq p ε f = ⨆ x : X, chiSqMeanVarPenalty p ε (f x) := by
  rw [signedDrboObjective_def]
  refine iSup_congr fun x ↦ ?_
  obtain ⟨m, M, hbd⟩ := hf_bdd x
  exact signedWorstCasePhiExpect_phiChiSq_eq hε (hfm x) (fun c ↦ (hbd c).1) (fun c ↦ (hbd c).2)

/-- **Repaired Examples 2 & 7 (expectation form)**: over probability balls
`phiDroBall phiChiSq p ε`, when `0 ≤ ε` and `ε * (M - ∫ c, g c ∂p) ^ 2 ≤ Var_p(g)` (covering both
`Var_p(g) = 0` and positive variance with small radius),
`worstCasePhiExpect phiChiSq p ε g = chiSqMeanVarPenalty p ε g`. -/
theorem worstCasePhiExpect_phiChiSq_eq {C : Type*} [MeasurableSpace C]
    {p : Measure C} [IsProbabilityMeasure p] {ε : ℝ} (hε : 0 ≤ ε) {g : C → ℝ}
    (hgm : Measurable g) {m M : ℝ} (hm : ∀ c, m ≤ g c) (hM : ∀ c, g c ≤ M)
    (hrad : ε * (M - ∫ c, g c ∂p) ^ 2 ≤ ProbabilityTheory.variance g p) :
    worstCasePhiExpect phiChiSq p ε g = chiSqMeanVarPenalty p ε g := by
  refine le_antisymm ?_ (chiSqMeanVarPenalty_le_worstCasePhiExpect hε hgm hm hM)
  rw [worstCasePhiExpect_eq_nonnegWorstCasePhiExpect
    (convexOn_phiChiSq.subset (subset_univ _) (convex_Ioi 0)) phiChiSq_one
    (continuous_phiChiSq.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hε hgm hm hM,
    nonnegWorstCasePhiExpect_def]
  have hmem1 := one_mem_nonnegPhiDroBall phiChiSq_one p hε
  have hbdd : BddBelow ((fun r ↦ ∫ c, r c * g c ∂p) '' nonnegPhiDroBall phiChiSq p ε) :=
    ⟨chiSqMeanVarPenalty p ε g, by
      rintro _ ⟨r, hr, rfl⟩
      rw [mem_nonnegPhiDroBall_iff] at hr
      exact chiSqMeanVarPenalty_le_signed_integral hε hgm hm hM hr.2⟩
  let V := ProbabilityTheory.variance g p
  let μg := ∫ c, g c ∂p
  rcases eq_or_lt_of_le (ProbabilityTheory.variance_nonneg g p) with hV0 | hV_pos
  · have h1 := csInf_le hbdd ⟨fun _ ↦ 1, hmem1, rfl⟩
    simpa [chiSqMeanVarPenalty_def, ← hV0] using h1
  · let α := Real.sqrt (ε / V)
    let rStar : C → ℝ := fun c ↦ 1 - α * (g c - μg)
    have hr_nn : ∀ c, 0 ≤ rStar c := fun c ↦ by
      dsimp only [rStar]
      rcases le_or_gt (g c) μg with hle | hgt
      · have : α * (g c - μg) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (sub_nonpos.mpr hle)
        linarith
      · have hpos : 0 ≤ g c - μg := sub_nonneg.mpr hgt.le
        have hsub_le : g c - μg ≤ M - μg := sub_le_sub_right (hM c) μg
        have hsq_le : (α * (g c - μg)) ^ 2 ≤ 1 := by
          rw [mul_pow, Real.sq_sqrt (div_nonneg hε hV_pos.le), div_mul_eq_mul_div,
            div_le_one hV_pos]
          exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos hsub_le 2) hε).trans hrad
        have hle1 : α * (g c - μg) ≤ 1 := by
          rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hpos)]
          simpa using Real.sqrt_le_sqrt hsq_le
        linarith
    have hg_int : Integrable g p := integrable_of_bdd_meas p hgm hm hM
    have hdev_int : Integrable (fun c ↦ g c - μg) p := hg_int.sub (integrable_const μg)
    have hr_int : Integrable rStar p := (integrable_const 1).sub (hdev_int.const_mul α)
    have hdev2_int : Integrable (fun c ↦ (g c - μg) ^ 2) p := integrable_sub_mean_sq hgm hm hM
    have hφ_eq : (fun c ↦ phiChiSq (rStar c)) = fun c ↦ α ^ 2 * (g c - μg) ^ 2 := by
      ext c; simp only [phiChiSq_apply, rStar]; ring
    have hφ_int : Integrable (fun c ↦ phiChiSq (rStar c)) p := by
      rw [hφ_eq]; exact hdev2_int.const_mul (α ^ 2)
    have hr_sum : ∫ c, rStar c ∂p = 1 := by
      dsimp only [rStar]
      rw [integral_sub (integrable_const 1) (hdev_int.const_mul α), integral_const_mul,
        integral_sub hg_int (integrable_const μg), integral_const, integral_const,
        probReal_univ, smul_eq_mul, smul_eq_mul]
      dsimp only [μg]; ring
    have hα_sq : α ^ 2 = ε / V := Real.sq_sqrt (div_nonneg hε hV_pos.le)
    have hvar : V = ∫ c, (g c - μg) ^ 2 ∂p :=
      ProbabilityTheory.variance_eq_integral hgm.aemeasurable
    have hdiv : signedPhiDiv phiChiSq p rStar ≤ ε := by
      rw [signedPhiDiv_def, hφ_eq, integral_const_mul, ← hvar, hα_sq, div_mul_cancel₀ _ hV_pos.ne']
    have hr_mem : rStar ∈ nonnegPhiDroBall phiChiSq p ε := by
      rw [mem_nonnegPhiDroBall_iff, mem_signedPhiDroBall_iff]
      exact ⟨hr_nn, hr_int, hφ_int, hr_sum, hdiv⟩
    have hval : ∫ c, rStar c * g c ∂p = chiSqMeanVarPenalty p ε g := by
      have hrg_eq : (fun c ↦ rStar c * g c) =
          fun c ↦ g c - α * (g c - μg) ^ 2 - α * μg * (g c - μg) := by
        ext c; dsimp only [rStar]; ring
      have hsub1 : Integrable (fun c ↦ g c - α * (g c - μg) ^ 2) p :=
        hg_int.sub (hdev2_int.const_mul α)
      rw [hrg_eq, integral_sub hsub1 (hdev_int.const_mul (α * μg)),
        integral_sub hg_int (hdev2_int.const_mul α), integral_const_mul, integral_const_mul,
        integral_sub hg_int (integrable_const μg), integral_const, probReal_univ, smul_eq_mul,
        ← hvar, chiSqMeanVarPenalty_def]
      have hαV : α * V = Real.sqrt (ε * V) := by
        dsimp only [α, V]
        nth_rw 2 [← Real.sqrt_sq hV_pos.le]
        rw [← Real.sqrt_mul (div_nonneg hε hV_pos.le),
          show ε / V * V ^ 2 = ε * V by field_simp [hV_pos.ne']]
      dsimp only [μg, V] at hαV ⊢
      linarith
    rw [← hval]
    exact csInf_le hbdd ⟨rStar, hr_mem, rfl⟩

/-- **Repaired Examples 2 & 7 (DRBO objective form)**: under the small-radius density-nonnegativity
condition for each `x : X`, `drboObjective phiChiSq p ε f` equals the mean-variance objective. -/
theorem drboObjective_phiChiSq_eq {X C : Type*} [MeasurableSpace C]
    {p : Measure C} [IsProbabilityMeasure p] {ε : ℝ} (hε : 0 ≤ ε) {f : X → C → ℝ}
    (hfm : ∀ x, Measurable (f x)) {m M : X → ℝ} (hm : ∀ x c, m x ≤ f x c)
    (hM : ∀ x c, f x c ≤ M x)
    (hrad : ∀ x, ε * (M x - ∫ c, f x c ∂p) ^ 2 ≤ ProbabilityTheory.variance (f x) p) :
    drboObjective phiChiSq p ε f = ⨆ x : X, chiSqMeanVarPenalty p ε (f x) := by
  rw [drboObjective_def]
  exact iSup_congr fun x ↦ worstCasePhiExpect_phiChiSq_eq hε (hfm x) (hm x) (hM x) (hrad x)

/-- Alias for `drboObjective_phiChiSq_eq` matching Examples 2 & 7 of the paper. -/
theorem example2_chiSq_repaired {X C : Type*} [MeasurableSpace C]
    {p : Measure C} [IsProbabilityMeasure p] {ε : ℝ} (hε : 0 ≤ ε) {f : X → C → ℝ}
    (hfm : ∀ x, Measurable (f x)) {m M : X → ℝ} (hm : ∀ x c, m x ≤ f x c)
    (hM : ∀ x c, f x c ≤ M x)
    (hrad : ∀ x, ε * (M x - ∫ c, f x c ∂p) ^ 2 ≤ ProbabilityTheory.variance (f x) p) :
    drboObjective phiChiSq p ε f = ⨆ x : X, chiSqMeanVarPenalty p ε (f x) :=
  drboObjective_phiChiSq_eq hε hfm hm hM hrad

/-- Empirical-context specialization of Examples 2 & 7 for `p_t = empiricalContextMeasure c`. -/
theorem drboObjective_phiChiSq_empiricalContextMeasure {X C : Type*} [MeasurableSpace C]
    {t : ℕ} [NeZero t] (c : Fin t → C) {ε : ℝ} (hε : 0 ≤ ε) {f : X → C → ℝ}
    (hfm : ∀ x, Measurable (f x)) {m M : X → ℝ} (hm : ∀ x s, m x ≤ f x (c s))
    (hM : ∀ x s, f x (c s) ≤ M x)
    (hbdd : ∀ x, ∃ m₀ M₀ : ℝ, ∀ y, m₀ ≤ f x y ∧ f x y ≤ M₀)
    (hrad : ∀ x, ε * (M x - ∫ y, f x y ∂(empiricalContextMeasure c)) ^ 2 ≤
      ProbabilityTheory.variance (f x) (empiricalContextMeasure c)) :
    drboObjective phiChiSq (empiricalContextMeasure c) ε f =
      ⨆ x : X, chiSqMeanVarPenalty (empiricalContextMeasure c) ε (f x) := by
  rw [drboObjective_def]
  refine iSup_congr fun x ↦ ?_
  obtain ⟨m₀, M₀, h₀⟩ := hbdd x
  let gClip : C → ℝ := fun y ↦ min (max (f x y) (m x)) (M x)
  have hae : f x =ᵐ[empiricalContextMeasure c] gClip := by
    change ∀ᵐ y ∂empiricalContextMeasure c, f x y = gClip y
    rw [ae_iff, empiricalContextMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      mul_eq_zero]
    right
    have hm_set : MeasurableSet {y : C | ¬f x y = gClip y} := by
      have hgClip_m : Measurable gClip :=
        ((hfm x).max measurable_const).min measurable_const
      convert (measurableSet_lt (hfm x) hgClip_m).union (measurableSet_lt hgClip_m (hfm x)) using 1
      ext y; exact ne_iff_lt_or_gt
    have hsum0 : ∀ T : Finset (Fin t),
        (∀ s ∈ T, gClip (c s) = f x (c s)) →
        (∑ s ∈ T, Measure.dirac (c s)) {y | ¬f x y = gClip y} = 0 := by
      intro T hT
      induction T using Finset.induction_on with
      | empty => simp
      | @insert s T hs ih =>
        rw [Finset.sum_insert hs, add_apply, Measure.dirac_apply' _ hm_set]
        have hnot : c s ∉ {y | ¬f x y = gClip y} := by
          simp [(hT s (Finset.mem_insert_self s T)).symm]
        rw [Set.indicator_of_notMem hnot, zero_add]
        exact ih fun s' hs' ↦ hT s' (Finset.mem_insert_of_mem hs')
    exact hsum0 Finset.univ fun s _ ↦ by
      dsimp only [gClip]; rw [max_eq_left (hm x s), min_eq_left (hM x s)]
  have hmean : ∫ y, gClip y ∂(empiricalContextMeasure c) =
      ∫ y, f x y ∂(empiricalContextMeasure c) := integral_congr_ae hae.symm
  have hvar : ProbabilityTheory.variance gClip (empiricalContextMeasure c) =
      ProbabilityTheory.variance (f x) (empiricalContextMeasure c) :=
    ProbabilityTheory.variance_congr hae.symm
  have hm_le : m x ≤ M x := (hm x 0).trans (hM x 0)
  have hgClip_eq := worstCasePhiExpect_phiChiSq_eq (p := empiricalContextMeasure c) hε
    (((hfm x).max measurable_const).min measurable_const)
    (fun y ↦ le_min (le_max_right _ _) hm_le) (fun y ↦ min_le_right _ _)
    (by rw [hmean, hvar]; exact hrad x)
  have hw_eq : worstCasePhiExpect phiChiSq (empiricalContextMeasure c) ε (f x) =
      worstCasePhiExpect phiChiSq (empiricalContextMeasure c) ε gClip := by
    rw [worstCasePhiExpect_def, worstCasePhiExpect_def]
    congr 1; ext v; simp only [Set.mem_image]
    refine ⟨fun ⟨q, hq, hv⟩ ↦ ⟨q, hq, ?_⟩, fun ⟨q, hq, hv⟩ ↦ ⟨q, hq, ?_⟩⟩
    · rw [mem_phiDroBall_iff] at hq
      have hq_ac : q ≪ empiricalContextMeasure c := by
        by_contra hnac; have hle := hq.2; rw [phiDiv_of_not_ac _ hnac] at hle
        exact absurd hle (not_le_of_gt ENNReal.ofReal_lt_top)
      rw [← hv]; exact integral_congr_ae (Filter.EventuallyEq.symm (hq_ac.ae_eq hae))
    · rw [mem_phiDroBall_iff] at hq
      have hq_ac : q ≪ empiricalContextMeasure c := by
        by_contra hnac; have hle := hq.2; rw [phiDiv_of_not_ac _ hnac] at hle
        exact absurd hle (not_le_of_gt ENNReal.ofReal_lt_top)
      rw [← hv]; exact integral_congr_ae (hq_ac.ae_eq hae)
  rw [hw_eq, hgClip_eq, chiSqMeanVarPenalty_def, chiSqMeanVarPenalty_def, hmean, hvar]

/-- Counterexample on `X = Unit`, `C = Bool` showing that Examples 2 & 7 fail over probability
balls when `ε = 4 > 0`: `drboObjective phiChiSq p 4 f = 0` while the mean-variance formula equals
`-1 / 2`. -/
theorem counterexample_example2_chiSq_large_eps_bool :
    let p : Measure Bool := empiricalContextMeasure ![true, false]
    let f : Unit → Bool → ℝ := fun _ b ↦ if b then 1 else 0
    drboObjective phiChiSq p 4 f = 0 ∧
      (⨆ x : Unit, chiSqMeanVarPenalty p 4 (f x)) = -1 / 2 ∧
      drboObjective phiChiSq p 4 f ≠ ⨆ x : Unit, chiSqMeanVarPenalty p 4 (f x) := by
  intro p f
  let g : Bool → ℝ := f ()
  have hgm : Measurable g := measurable_of_finite g
  have hmean : ∫ b, g b ∂p = 1 / 2 := by
    rw [integral_empiricalContextMeasure ![true, false] hgm, Fin.sum_univ_two]
    norm_num [g, f]
  have hvar : ProbabilityTheory.variance g p = 1 / 4 := by
    rw [ProbabilityTheory.variance_eq_integral hgm.aemeasurable, hmean,
      integral_empiricalContextMeasure ![true, false] (measurable_of_finite _), Fin.sum_univ_two]
    simp [g, f]; norm_num
  have hpen : chiSqMeanVarPenalty p 4 g = -1 / 2 := by
    rw [chiSqMeanVarPenalty_def, hmean, hvar]
    norm_num
  have hsup_pen : (⨆ x : Unit, chiSqMeanVarPenalty p 4 (f x)) = -1 / 2 := by
    rw [ciSup_unique]; exact hpen
  have hw_eq : worstCasePhiExpect phiChiSq p 4 g = 0 := by
    rw [worstCasePhiExpect_eq_nonnegWorstCasePhiExpect
      (convexOn_phiChiSq.subset (subset_univ _) (convex_Ioi 0)) phiChiSq_one
      (continuous_phiChiSq.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (by norm_num) hgm
      (m := 0) (M := 1) (fun b ↦ by cases b <;> simp [g, f])
      (fun b ↦ by cases b <;> simp [g, f]), nonnegWorstCasePhiExpect_def]
    have hbdd : BddBelow ((fun r ↦ ∫ b, r b * g b ∂p) '' nonnegPhiDroBall phiChiSq p 4) :=
      ⟨0, by
        rintro _ ⟨r, hr, rfl⟩
        rw [mem_nonnegPhiDroBall_iff] at hr
        exact integral_nonneg fun b ↦ mul_nonneg (hr.1 b) (by cases b <;> simp [g, f])⟩
    refine le_antisymm ?_ (le_csInf ⟨_, ⟨_, one_mem_nonnegPhiDroBall phiChiSq_one p (by norm_num),
      rfl⟩⟩ fun _ ⟨r, hr, hx⟩ ↦ by
        subst hx
        rw [mem_nonnegPhiDroBall_iff] at hr
        exact integral_nonneg fun b ↦ mul_nonneg (hr.1 b) (by cases b <;> simp [g, f]))
    let r₀ : Bool → ℝ := fun b ↦ if b then 0 else 2
    have hr₀_int : Integrable r₀ p :=
      integrable_of_bdd_meas p (measurable_of_finite r₀)
        (m := 0) (M := 2) (fun b ↦ by cases b <;> simp [r₀]) (fun b ↦ by cases b <;> simp [r₀])
    have hφ₀_int : Integrable (fun b ↦ phiChiSq (r₀ b)) p :=
      integrable_of_bdd_meas p (measurable_of_finite _)
        (m := 0) (M := 1) (fun b ↦ by cases b <;> norm_num [r₀, phiChiSq_apply])
        (fun b ↦ by cases b <;> norm_num [r₀, phiChiSq_apply])
    have hr₀_sum : ∫ b, r₀ b ∂p = 1 := by
      rw [integral_empiricalContextMeasure ![true, false] (measurable_of_finite r₀),
        Fin.sum_univ_two]
      norm_num [r₀]
    have hr₀_div : signedPhiDiv phiChiSq p r₀ ≤ 4 := by
      rw [signedPhiDiv_def,
        integral_empiricalContextMeasure ![true, false] (measurable_of_finite _), Fin.sum_univ_two]
      simp [r₀, phiChiSq_apply]; norm_num
    have hr₀_mem : r₀ ∈ nonnegPhiDroBall phiChiSq p 4 := by
      rw [mem_nonnegPhiDroBall_iff, mem_signedPhiDroBall_iff]
      exact ⟨fun b ↦ by cases b <;> simp [r₀], hr₀_int, hφ₀_int, hr₀_sum, hr₀_div⟩
    have hr₀_val : ∫ b, r₀ b * g b ∂p = 0 := by
      rw [integral_empiricalContextMeasure ![true, false] (measurable_of_finite _),
        Fin.sum_univ_two]
      simp [r₀, g, f]
    simpa [hr₀_val] using csInf_le hbdd ⟨r₀, hr₀_mem, rfl⟩
  have hdrbo : drboObjective phiChiSq p 4 f = 0 := by
    rw [drboObjective_def, ciSup_unique]
    exact hw_eq
  exact ⟨hdrbo, hsup_pen, by rw [hdrbo, hsup_pen]; norm_num⟩

end Example2ChiSq

/-! ### 2. Lemma 9 and Examples 3 & 8: Total Variation and Oscillation Penalty -/

section Example3TV

/-- Inner supremum identity of Lemma 9: for any nonempty bounded `A ⊆ ℝ`,
`sup_{a ∈ A} |b - a| = max |sSup A - b| |sInf A - b|`. -/
theorem sSup_abs_sub_eq_max {A : Set ℝ} (hne : A.Nonempty) (hbdd_below : BddBelow A)
    (hbdd_above : BddAbove A) (b : ℝ) :
    sSup ((fun a ↦ |b - a|) '' A) = max |sSup A - b| |sInf A - b| := by
  let u := sSup A
  let l := sInf A
  have hlu : l ≤ u := csInf_le_csSup hne hbdd_below hbdd_above
  have hpt : ∀ a ∈ A, |b - a| ≤ max |u - b| |l - b| := fun a ha ↦ by
    have hla : l ≤ a := csInf_le hbdd_below ha
    have hau : a ≤ u := le_csSup hbdd_above ha
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have : b - u ≤ b - a := sub_le_sub_left hau b
      linarith [le_abs_self (u - b), le_max_left |u - b| |l - b|]
    · have : b - a ≤ b - l := sub_le_sub_left hla b
      linarith [neg_abs_le (l - b), le_max_right |u - b| |l - b|]
  refine le_antisymm (csSup_le (hne.image _) (by rintro _ ⟨a, ha, rfl⟩; exact hpt a ha)) ?_
  let S := sSup ((fun a ↦ |b - a|) '' A)
  have hbdd_im : BddAbove ((fun a ↦ |b - a|) '' A) :=
    ⟨max |u - b| |l - b|, by rintro _ ⟨a, ha, rfl⟩; exact hpt a ha⟩
  have ha_le : ∀ a ∈ A, a ≤ b + S := fun a ha ↦ by
    have h1 := le_csSup hbdd_im ⟨a, ha, rfl⟩
    dsimp only at h1; linarith [(abs_le.mp h1).1]
  have ha_ge : ∀ a ∈ A, b - S ≤ a := fun a ha ↦ by
    have h1 := le_csSup hbdd_im ⟨a, ha, rfl⟩
    dsimp only at h1; linarith [(abs_le.mp h1).2]
  have hu_le : u ≤ b + S := csSup_le hne ha_le
  have hl_ge : b - S ≤ l := le_csInf hne ha_ge
  exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- **Lemma 9 (general bounded nonempty set form)**:
`inf_{b ∈ ℝ} sup_{a ∈ A} |b - a| = (sSup A - sInf A) / 2`, attained at `(sSup A + sInf A) / 2`. -/
theorem lemma9_inf_sup_abs_sub {A : Set ℝ} (hne : A.Nonempty) (hbdd_below : BddBelow A)
    (hbdd_above : BddAbove A) :
    (⨅ b : ℝ, sSup ((fun a ↦ |b - a|) '' A)) = (sSup A - sInf A) / 2 := by
  simp_rw [sSup_abs_sub_eq_max hne hbdd_below hbdd_above]
  let u := sSup A
  let l := sInf A
  have hlu : l ≤ u := csInf_le_csSup hne hbdd_below hbdd_above
  have hge : ∀ b : ℝ, (u - l) / 2 ≤ max |u - b| |l - b| := fun b ↦ by
    have h1 : u - b ≤ max |u - b| |l - b| := (le_abs_self _).trans (le_max_left _ _)
    have h2 : b - l ≤ max |u - b| |l - b| := by
      have : b - l ≤ |l - b| := by rw [abs_sub_comm]; exact le_abs_self _
      exact this.trans (le_max_right _ _)
    linarith
  have hbdd : BddBelow (Set.range fun b : ℝ ↦ max |u - b| |l - b|) :=
    ⟨(u - l) / 2, by rintro _ ⟨b, rfl⟩; exact hge b⟩
  refine le_antisymm ?_ (le_ciInf hge)
  have hmid := ciInf_le hbdd ((u + l) / 2)
  have heq : max |u - (u + l) / 2| |l - (u + l) / 2| = (u - l) / 2 := by
    rw [show u - (u + l) / 2 = (u - l) / 2 by ring,
      show l - (u + l) / 2 = -((u - l) / 2) by ring, abs_neg, max_self,
      abs_of_nonneg (by linarith)]
  exact hmid.trans_eq heq

/-- **Lemma 9 (attained-extrema form)**: when `a_under, a_bar ∈ A` are the minimum and maximum of
`A`, `(⨅ b : ℝ, ⨆ a : A, |b - a.1|) = |a_bar - a_under| / 2`. -/
theorem lemma9_inf_sup_abs_sub_attained {A : Set ℝ} {a_bar a_under : ℝ}
    (hbar : a_bar ∈ A) (hunder : a_under ∈ A) (hbds : ∀ a ∈ A, a_under ≤ a ∧ a ≤ a_bar) :
    (⨅ b : ℝ, ⨆ a : A, |b - a.1|) = |a_bar - a_under| / 2 := by
  have hne : A.Nonempty := ⟨a_bar, hbar⟩
  have hbb : BddBelow A := ⟨a_under, fun a ha ↦ (hbds a ha).1⟩
  have hba : BddAbove A := ⟨a_bar, fun a ha ↦ (hbds a ha).2⟩
  have hsup : sSup A = a_bar :=
    le_antisymm (csSup_le hne fun a ha ↦ (hbds a ha).2) (le_csSup hba hbar)
  have hinf : sInf A = a_under :=
    le_antisymm (csInf_le hbb hunder) (le_csInf hne fun a ha ↦ (hbds a ha).1)
  have himg : ∀ b : ℝ, (⨆ a : A, |b - a.1|) = sSup ((fun a ↦ |b - a|) '' A) := fun b ↦ by
    rw [sSup_image']
  simp_rw [himg]
  rw [lemma9_inf_sup_abs_sub hne hbb hba, hsup, hinf,
    abs_of_nonneg (sub_nonneg.mpr (hbds a_bar hbar).1)]

/-- Mean-oscillation robustness functional
`∫ c, g c ∂p - (ε / 2) * ((⨆ c, g c) - (⨅ c, g c))` from Examples 3 & 8. -/
def tvRangePenalty {C : Type*} [MeasurableSpace C] (p : Measure C) (ε : ℝ) (g : C → ℝ) : ℝ :=
  ∫ c, g c ∂p - (ε / 2) * ((⨆ c, g c) - (⨅ c, g c))

theorem tvRangePenalty_def {C : Type*} [MeasurableSpace C] (p : Measure C) (ε : ℝ) (g : C → ℝ) :
    tvRangePenalty p ε g = ∫ c, g c ∂p - (ε / 2) * ((⨆ c, g c) - (⨅ c, g c)) := by rfl

/-- Universal TV range-penalty lower bound for bounded measurable `g` and `0 ≤ ε`. -/
theorem tvRangePenalty_le_worstCasePhiExpect {C : Type*} [MeasurableSpace C] [Nonempty C]
    {p : Measure C} [IsProbabilityMeasure p] {ε : ℝ} (hε : 0 ≤ ε) {g : C → ℝ}
    (hgm : Measurable g) (hbdd_below : BddBelow (Set.range g))
    (hbdd_above : BddAbove (Set.range g)) :
    tvRangePenalty p ε g ≤ worstCasePhiExpect phiTV p ε g := by
  rw [worstCasePhiExpect_def, tvRangePenalty_def]
  refine le_csInf ⟨_, ⟨p, self_mem_phiDroBall phiTV_one p ε, rfl⟩⟩ ?_
  rintro _ ⟨q, hq, rfl⟩
  rw [mem_phiDroBall_iff] at hq
  have : IsProbabilityMeasure q := hq.1
  have hq_ac : q ≪ p := by
    by_contra hnac; have hle := hq.2; rw [phiDiv_of_not_ac _ hnac] at hle
    exact absurd hle (not_le_of_gt ENNReal.ofReal_lt_top)
  have htv_le : tvDist q p ≤ ε := by
    have hle := hq.2
    rw [phiDiv_phiTV_of_ac hq_ac] at hle
    exact (ENNReal.ofReal_le_ofReal_iff hε).mp hle
  have hrange_nn : 0 ≤ (⨆ c, g c) - (⨅ c, g c) :=
    sub_nonneg.mpr (ciInf_le_ciSup hbdd_below hbdd_above)
  have hmul : (tvDist q p / 2) * ((⨆ c, g c) - (⨅ c, g c)) ≤
      (ε / 2) * ((⨆ c, g c) - (⨅ c, g c)) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right htv_le zero_le_two) hrange_nn
  have hlo := integral_ge_integral_sub_half_tvDist_mul_range (p := p) (q := q)
    hgm hbdd_below hbdd_above
  dsimp only
  linarith

/-- **Repaired Examples 3 & 8 (expectation form)**: when `g` is constant (`sup g = inf g`) or `p`
assigns mass at least `ε / 2` to `{g = sup g}` and positive mass to `{g = inf g}`,
`worstCasePhiExpect phiTV p ε g = tvRangePenalty p ε g`. -/
theorem worstCasePhiExpect_phiTV_eq {C : Type*} [MeasurableSpace C] [Nonempty C]
    {p : Measure C} [IsProbabilityMeasure p] {ε : ℝ} (hε : 0 ≤ ε) {g : C → ℝ}
    (hgm : Measurable g) (hbdd_below : BddBelow (Set.range g))
    (hbdd_above : BddAbove (Set.range g))
    (hsupp : (⨆ c, g c) = (⨅ c, g c) ∨
      (ε / 2 ≤ p.real {c | g c = ⨆ c', g c'} ∧ 0 < p.real {c | g c = ⨅ c', g c'})) :
    worstCasePhiExpect phiTV p ε g = tvRangePenalty p ε g := by
  refine le_antisymm ?_ (tvRangePenalty_le_worstCasePhiExpect hε hgm hbdd_below hbdd_above)
  let M := ⨆ c, g c
  let m := ⨅ c, g c
  have hm_le : ∀ c, m ≤ g c := fun c ↦ ciInf_le hbdd_below c
  have hM_ge : ∀ c, g c ≤ M := fun c ↦ le_ciSup hbdd_above c
  have hbdd_q : BddBelow ((fun q ↦ ∫ c, g c ∂q) '' phiDroBall phiTV p ε) := ⟨m, by
    rintro _ ⟨q, hq, rfl⟩
    rw [mem_phiDroBall_iff] at hq
    have : IsProbabilityMeasure q := hq.1
    calc m = ∫ _ : C, m ∂q := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      _ ≤ ∫ c, g c ∂q :=
          integral_mono (integrable_const m) (integrable_of_bdd_meas q hgm hm_le hM_ge) hm_le⟩
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · have h1 := worstCasePhiExpect_le_integral (self_mem_phiDroBall phiTV_one p 0) hbdd_q
    simpa [tvRangePenalty_def] using h1
  rcases hsupp with hconst | ⟨hmax_mass, hmin_mass⟩
  · have h1 := worstCasePhiExpect_le_integral (self_mem_phiDroBall phiTV_one p ε) hbdd_q
    simpa [tvRangePenalty_def, hconst] using h1
  rcases eq_or_lt_of_le (ciInf_le_ciSup hbdd_below hbdd_above : m ≤ M) with hconst | hlt
  · have h1 := worstCasePhiExpect_le_integral (self_mem_phiDroBall phiTV_one p ε) hbdd_q
    simpa [tvRangePenalty_def, m, M, ← hconst] using h1
  · rw [worstCasePhiExpect_eq_nonnegWorstCasePhiExpect
      (convexOn_phiTV.subset (subset_univ _) (convex_Ioi 0)) phiTV_one
      (continuous_phiTV.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hε hgm hm_le hM_ge,
      nonnegWorstCasePhiExpect_def]
    let Amax : Set C := {c | g c = M}
    let Amin : Set C := {c | g c = m}
    have hAmax_m : MeasurableSet Amax := hgm (measurableSet_singleton M)
    have hAmin_m : MeasurableSet Amin := hgm (measurableSet_singleton m)
    have hmax_pos : 0 < p.real Amax := lt_of_lt_of_le (half_pos hε_pos) hmax_mass
    have hdisj : Disjoint Amax Amin := Set.disjoint_left.mpr fun c hc1 hc2 ↦ by
      have : M = m := hc1.symm.trans hc2
      linarith
    let aMax := ε / (2 * p.real Amax)
    let aMin := ε / (2 * p.real Amin)
    let indMax : C → ℝ := Amax.indicator 1
    let indMin : C → ℝ := Amin.indicator 1
    let rStar : C → ℝ := fun c ↦ 1 - aMax * indMax c + aMin * indMin c
    have hindMax_int : Integrable indMax p := (integrable_const 1).indicator hAmax_m
    have hindMin_int : Integrable indMin p := (integrable_const 1).indicator hAmin_m
    have hindMax_eq : ∫ c, indMax c ∂p = p.real Amax := by
      simp [indMax, integral_indicator_one hAmax_m]
    have hindMin_eq : ∫ c, indMin c ∂p = p.real Amin := by
      simp [indMin, integral_indicator_one hAmin_m]
    have haMax_le : aMax ≤ 1 := by
      dsimp only [aMax]
      rw [div_le_one (by positivity)]; linarith
    have hr_nn : ∀ c, 0 ≤ rStar c := fun c ↦ by
      dsimp only [rStar, indMax, indMin]
      by_cases h1 : c ∈ Amax
      · have h2 : c ∉ Amin := Set.disjoint_left.mp hdisj h1
        simp only [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, Pi.one_apply, mul_one,
          mul_zero, add_zero]
        linarith
      · simp only [Set.indicator_of_notMem h1, mul_zero, sub_zero]
        have : 0 ≤ aMin * Amin.indicator 1 c :=
          mul_nonneg (by dsimp [aMin]; positivity) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) c)
        linarith
    have hφ_eq : (fun c ↦ phiTV (rStar c)) = fun c ↦ aMax * indMax c + aMin * indMin c := by
      ext c
      rw [phiTV_apply]
      dsimp only [rStar, indMax, indMin]
      by_cases h1 : c ∈ Amax
      · have h2 : c ∉ Amin := Set.disjoint_left.mp hdisj h1
        simp only [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, Pi.one_apply, mul_one,
          mul_zero, add_zero]
        rw [show 1 - aMax - 1 = -aMax by ring, abs_neg,
          abs_of_nonneg (by dsimp only [aMax]; positivity)]
      · by_cases h2 : c ∈ Amin
        · simp only [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, Pi.one_apply, mul_zero,
            sub_zero, mul_one, zero_add]
          rw [add_sub_cancel_left, abs_of_nonneg (by dsimp only [aMin]; positivity)]
        · simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    have hr_int : Integrable rStar p :=
      ((integrable_const 1).sub (hindMax_int.const_mul aMax)).add (hindMin_int.const_mul aMin)
    have hφ_int : Integrable (fun c ↦ phiTV (rStar c)) p := by
      rw [hφ_eq]; exact (hindMax_int.const_mul aMax).add (hindMin_int.const_mul aMin)
    have hsub_r : Integrable (fun c ↦ 1 - aMax * indMax c) p :=
      (integrable_const 1).sub (hindMax_int.const_mul aMax)
    have hprodMax : aMax * p.real Amax = ε / 2 := by
      dsimp only [aMax]; field_simp [hmax_pos.ne']
    have hprodMin : aMin * p.real Amin = ε / 2 := by
      dsimp only [aMin, Amin, m]; field_simp [hmin_mass.ne']
    have hr_sum : ∫ c, rStar c ∂p = 1 := by
      dsimp only [rStar]
      rw [integral_add hsub_r (hindMin_int.const_mul aMin),
        integral_sub (integrable_const 1) (hindMax_int.const_mul aMax),
        integral_const_mul, integral_const_mul, hindMax_eq, hindMin_eq,
        integral_const, probReal_univ, smul_eq_mul, mul_one]
      linarith
    have hdiv : signedPhiDiv phiTV p rStar ≤ ε := by
      rw [signedPhiDiv_def, hφ_eq,
        integral_add (hindMax_int.const_mul aMax) (hindMin_int.const_mul aMin),
        integral_const_mul, integral_const_mul, hindMax_eq, hindMin_eq]
      linarith
    have hr_mem : rStar ∈ nonnegPhiDroBall phiTV p ε := by
      rw [mem_nonnegPhiDroBall_iff, mem_signedPhiDroBall_iff]
      exact ⟨hr_nn, hr_int, hφ_int, hr_sum, hdiv⟩
    have hbdd_r : BddBelow ((fun r ↦ ∫ c, r c * g c ∂p) '' nonnegPhiDroBall phiTV p ε) := ⟨m, by
      rintro _ ⟨r, hr, rfl⟩
      rw [mem_nonnegPhiDroBall_iff, mem_signedPhiDroBall_iff] at hr
      dsimp only
      calc m = ∫ c, r c * m ∂p := by rw [integral_mul_const, hr.2.2.2.1, one_mul]
        _ ≤ ∫ c, r c * g c ∂p := integral_mono (hr.2.1.mul_const m)
            (integrable_mul_of_bdd hr.2.1 hgm hm_le hM_ge)
            fun c ↦ mul_le_mul_of_nonneg_left (hm_le c) (hr.1 c)⟩
    have hval : ∫ c, rStar c * g c ∂p = tvRangePenalty p ε g := by
      have hg_int : Integrable g p := integrable_of_bdd_meas p hgm hm_le hM_ge
      have hrg_eq : (fun c ↦ rStar c * g c) =
          fun c ↦ g c - (aMax * M) * indMax c + (aMin * m) * indMin c := by
        ext c; dsimp only [rStar, indMax, indMin]
        by_cases h1 : c ∈ Amax
        · have h2 : c ∉ Amin := Set.disjoint_left.mp hdisj h1
          have hgc : g c = M := h1
          simp only [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, Pi.one_apply, hgc]; ring
        · by_cases h2 : c ∈ Amin
          · have hgc : g c = m := h2
            simp only [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, Pi.one_apply, hgc]; ring
          · simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
      have hsub_rg : Integrable (fun c ↦ g c - (aMax * M) * indMax c) p :=
        hg_int.sub (hindMax_int.const_mul (aMax * M))
      rw [hrg_eq, integral_add hsub_rg (hindMin_int.const_mul (aMin * m)),
        integral_sub hg_int (hindMax_int.const_mul (aMax * M)),
        integral_const_mul, integral_const_mul, hindMax_eq, hindMin_eq, tvRangePenalty_def]
      rw [show aMax * M * p.real Amax = (aMax * p.real Amax) * M by ring,
        show aMin * m * p.real Amin = (aMin * p.real Amin) * m by ring, hprodMax, hprodMin]
      dsimp only [M, m]; ring
    rw [← hval]
    exact csInf_le hbdd_r ⟨rStar, hr_mem, rfl⟩

/-- **Repaired Examples 3 & 8 (DRBO objective form)** over `phiDroBall phiTV p ε`. -/
theorem drboObjective_phiTV_eq {X C : Type*} [MeasurableSpace C] [Nonempty C]
    {p : Measure C} [IsProbabilityMeasure p] {ε : ℝ} (hε : 0 ≤ ε) {f : X → C → ℝ}
    (hfm : ∀ x, Measurable (f x)) (hbdd_below : ∀ x, BddBelow (Set.range (f x)))
    (hbdd_above : ∀ x, BddAbove (Set.range (f x)))
    (hsupp : ∀ x, (⨆ c, f x c) = (⨅ c, f x c) ∨
      (ε / 2 ≤ p.real {c | f x c = ⨆ c', f x c'} ∧ 0 < p.real {c | f x c = ⨅ c', f x c'})) :
    drboObjective phiTV p ε f = ⨆ x : X, tvRangePenalty p ε (f x) := by
  rw [drboObjective_def]
  exact iSup_congr fun x ↦
    worstCasePhiExpect_phiTV_eq hε (hfm x) (hbdd_below x) (hbdd_above x) (hsupp x)

/-- Alias for `drboObjective_phiTV_eq` matching Examples 3 & 8 of the paper. -/
theorem example3_tv_repaired {X C : Type*} [MeasurableSpace C] [Nonempty C]
    {p : Measure C} [IsProbabilityMeasure p] {ε : ℝ} (hε : 0 ≤ ε) {f : X → C → ℝ}
    (hfm : ∀ x, Measurable (f x)) (hbdd_below : ∀ x, BddBelow (Set.range (f x)))
    (hbdd_above : ∀ x, BddAbove (Set.range (f x)))
    (hsupp : ∀ x, (⨆ c, f x c) = (⨅ c, f x c) ∨
      (ε / 2 ≤ p.real {c | f x c = ⨆ c', f x c'} ∧ 0 < p.real {c | f x c = ⨅ c', f x c'})) :
    drboObjective phiTV p ε f = ⨆ x : X, tvRangePenalty p ε (f x) :=
  drboObjective_phiTV_eq hε hfm hbdd_below hbdd_above hsupp

/-- Counterexample on `Bool` for Examples 3 & 8 when `ε / 2 > p({g = sup g})`: with
`p = empiricalContextMeasure ![true, false, false, false]` (`p({true}) = 1 / 4`),
`g b = if b then 1 else 0`, and `ε = 1`, `worstCasePhiExpect phiTV p 1 g = 0` whereas
`tvRangePenalty p 1 g = -1 / 4`. -/
theorem counterexample_example3_tv_large_eps_bool :
    let p : Measure Bool := empiricalContextMeasure ![true, false, false, false]
    let g : Bool → ℝ := fun b ↦ if b then 1 else 0
    worstCasePhiExpect phiTV p 1 g = 0 ∧
      tvRangePenalty p 1 g = -1 / 4 ∧
      worstCasePhiExpect phiTV p 1 g ≠ tvRangePenalty p 1 g := by
  intro p g
  have hgm : Measurable g := measurable_of_finite g
  have hmean : ∫ b, g b ∂p = 1 / 4 := by
    rw [integral_empiricalContextMeasure ![true, false, false, false] hgm, Fin.sum_univ_four]
    norm_num [g]
  have hsup : (⨆ b : Bool, g b) = 1 :=
    le_antisymm (ciSup_le fun b ↦ by cases b <;> simp [g])
      (le_ciSup (f := g) ⟨1, by rintro _ ⟨b, rfl⟩; cases b <;> simp [g]⟩ true)
  have hinf : (⨅ b : Bool, g b) = 0 :=
    le_antisymm (ciInf_le (f := g) ⟨0, by rintro _ ⟨b, rfl⟩; cases b <;> simp [g]⟩ false)
      (le_ciInf fun b ↦ by cases b <;> simp [g])
  have hpen : tvRangePenalty p 1 g = -1 / 4 := by
    rw [tvRangePenalty_def, hmean, hsup, hinf]; norm_num
  have hw : worstCasePhiExpect phiTV p 1 g = 0 := by
    rw [worstCasePhiExpect_eq_nonnegWorstCasePhiExpect
      (convexOn_phiTV.subset (subset_univ _) (convex_Ioi 0)) phiTV_one
      (continuous_phiTV.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) zero_le_one hgm
      (m := 0) (M := 1) (fun b ↦ by cases b <;> simp [g])
      (fun b ↦ by cases b <;> simp [g]), nonnegWorstCasePhiExpect_def]
    have hbdd : BddBelow ((fun r ↦ ∫ b, r b * g b ∂p) '' nonnegPhiDroBall phiTV p 1) := ⟨0, by
      rintro _ ⟨r, hr, rfl⟩
      rw [mem_nonnegPhiDroBall_iff] at hr
      exact integral_nonneg fun b ↦ mul_nonneg (hr.1 b) (by cases b <;> simp [g])⟩
    refine le_antisymm ?_ (le_csInf ⟨_, ⟨_, one_mem_nonnegPhiDroBall phiTV_one p zero_le_one,
      rfl⟩⟩ fun _ ⟨r, hr, hx⟩ ↦ by
        subst hx
        rw [mem_nonnegPhiDroBall_iff] at hr
        exact integral_nonneg fun b ↦ mul_nonneg (hr.1 b) (by cases b <;> simp [g]))
    let r₀ : Bool → ℝ := fun b ↦ if b then 0 else 4 / 3
    have hr₀_int : Integrable r₀ p :=
      integrable_of_bdd_meas p (measurable_of_finite r₀) (m := 0) (M := 2)
        (fun b ↦ by cases b <;> norm_num [r₀]) (fun b ↦ by cases b <;> norm_num [r₀])
    have hφ₀_int : Integrable (fun b ↦ phiTV (r₀ b)) p :=
      integrable_of_bdd_meas p (measurable_of_finite _) (m := 0) (M := 1)
        (fun b ↦ by cases b <;> norm_num [r₀, phiTV_apply])
        (fun b ↦ by cases b <;> norm_num [r₀, phiTV_apply])
    have hr₀_sum : ∫ b, r₀ b ∂p = 1 := by
      rw [integral_empiricalContextMeasure ![true, false, false, false] (measurable_of_finite r₀),
        Fin.sum_univ_four]
      norm_num [r₀]
    have hr₀_div : signedPhiDiv phiTV p r₀ ≤ 1 := by
      rw [signedPhiDiv_def,
        integral_empiricalContextMeasure ![true, false, false, false] (measurable_of_finite _),
        Fin.sum_univ_four]
      norm_num [r₀, phiTV_apply]
    have hr₀_mem : r₀ ∈ nonnegPhiDroBall phiTV p 1 := by
      rw [mem_nonnegPhiDroBall_iff, mem_signedPhiDroBall_iff]
      exact ⟨fun b ↦ by cases b <;> norm_num [r₀], hr₀_int, hφ₀_int, hr₀_sum, hr₀_div⟩
    have hr₀_val : ∫ b, r₀ b * g b ∂p = 0 := by
      rw [integral_empiricalContextMeasure ![true, false, false, false] (measurable_of_finite _),
        Fin.sum_univ_four]
      simp [r₀, g]
    simpa [hr₀_val] using csInf_le hbdd ⟨r₀, hr₀_mem, rfl⟩
  exact ⟨hw, hpen, by rw [hw, hpen]; norm_num⟩

/-- Counterexample on `Bool` (Examples 3 & 8) at round `t = 1`
(`p₁ = empiricalContextMeasure ![true]`): every measure in `phiDroBall phiTV p₁ (1 / 2)` is
supported on `{true}`, so
`worstCasePhiExpect phiTV p₁ (1 / 2) g = 1 ≠ 3 / 4 = tvRangePenalty p₁ (1 / 2) g`. -/
theorem counterexample_example3_tv_singleton_support_bool :
    let p₁ : Measure Bool := empiricalContextMeasure ![true]
    let g : Bool → ℝ := fun b ↦ if b then 1 else 0
    worstCasePhiExpect phiTV p₁ (1 / 2) g = 1 ∧
      tvRangePenalty p₁ (1 / 2) g = 3 / 4 ∧
      worstCasePhiExpect phiTV p₁ (1 / 2) g ≠ tvRangePenalty p₁ (1 / 2) g := by
  intro p₁ g
  have hgm : Measurable g := measurable_of_finite g
  have hmean : ∫ b, g b ∂p₁ = 1 := by
    rw [integral_empiricalContextMeasure ![true] hgm]; simp [g]
  have hsup : (⨆ b : Bool, g b) = 1 :=
    le_antisymm (ciSup_le fun b ↦ by cases b <;> simp [g])
      (le_ciSup (f := g) ⟨1, by rintro _ ⟨b, rfl⟩; cases b <;> simp [g]⟩ true)
  have hinf : (⨅ b : Bool, g b) = 0 :=
    le_antisymm (ciInf_le (f := g) ⟨0, by rintro _ ⟨b, rfl⟩; cases b <;> simp [g]⟩ false)
      (le_ciInf fun b ↦ by cases b <;> simp [g])
  have hpen : tvRangePenalty p₁ (1 / 2) g = 3 / 4 := by
    rw [tvRangePenalty_def, hmean, hsup, hinf]; norm_num
  have hw : worstCasePhiExpect phiTV p₁ (1 / 2) g = 1 := by
    rw [worstCasePhiExpect_eq_nonnegWorstCasePhiExpect
      (convexOn_phiTV.subset (subset_univ _) (convex_Ioi 0)) phiTV_one
      (continuous_phiTV.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (by norm_num) hgm
      (m := 0) (M := 1) (fun b ↦ by cases b <;> simp [g])
      (fun b ↦ by cases b <;> simp [g]), nonnegWorstCasePhiExpect_def]
    have hconst : ∀ r ∈ nonnegPhiDroBall phiTV p₁ (1 / 2), ∫ b, r b * g b ∂p₁ = 1 := fun r hr ↦ by
      rw [mem_nonnegPhiDroBall_iff, mem_signedPhiDroBall_iff] at hr
      have hr_sum := hr.2.2.2.1
      rw [integral_empiricalContextMeasure ![true] (measurable_of_finite r),
        Fin.sum_univ_one] at hr_sum
      simp only [Nat.cast_one, inv_one, Matrix.cons_val_zero, one_mul] at hr_sum
      rw [integral_empiricalContextMeasure ![true] (measurable_of_finite _), Fin.sum_univ_one]
      simp only [Nat.cast_one, inv_one, Matrix.cons_val_zero, one_mul, g, ↓reduceIte, mul_one]
      exact hr_sum
    have himg : ((fun r ↦ ∫ b, r b * g b ∂p₁) '' nonnegPhiDroBall phiTV p₁ (1 / 2)) = {1} := by
      ext v; simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨r, hr, hv⟩ ↦ hv.symm.trans (hconst r hr), fun hv ↦
        ⟨fun _ ↦ 1, one_mem_nonnegPhiDroBall phiTV_one p₁ (by norm_num),
          (hconst _ (one_mem_nonnegPhiDroBall phiTV_one p₁ (by norm_num))).trans hv.symm⟩⟩
    rw [himg, csInf_singleton]
  exact ⟨hw, hpen, by rw [hw, hpen]; norm_num⟩

end Example3TV

/-! ### 3. Example 15: KL-Divergence Strong Duality -/

section Example15KL

/-- Closed-form KL dual objective `-lam * ε - lam * Real.log (∫ c, Real.exp (-g c / lam) ∂p)`
from Example 15 (`λ > 0`). -/
def klDualTerm {C : Type*} [MeasurableSpace C] (p : Measure C) (ε : ℝ) (g : C → ℝ)
    (lam : ℝ) : ℝ :=
  -lam * ε - lam * Real.log (∫ c, Real.exp (-g c / lam) ∂p)

theorem klDualTerm_def {C : Type*} [MeasurableSpace C] (p : Measure C) (ε : ℝ) (g : C → ℝ)
    (lam : ℝ) :
    klDualTerm p ε g lam = -lam * ε - lam * Real.log (∫ c, Real.exp (-g c / lam) ∂p) := by rfl

/-- Perspective extension of `klDualTerm` to `λ ≥ 0`, mapping `λ = 0` to the `$p$-a.e.` essential
infimum `sSup {a : ℝ | ∀ᵐ c ∂p, a ≤ g c}`. -/
def klDualPerspective {C : Type*} [MeasurableSpace C] (p : Measure C) (ε : ℝ) (g : C → ℝ)
    (lam : ℝ) : ℝ :=
  if lam = 0 then sSup {a : ℝ | ∀ᵐ c ∂p, a ≤ g c} else klDualTerm p ε g lam

theorem klDualPerspective_def {C : Type*} [MeasurableSpace C] (p : Measure C) (ε : ℝ) (g : C → ℝ)
    (lam : ℝ) : klDualPerspective p ε g lam =
      if lam = 0 then sSup {a : ℝ | ∀ᵐ c ∂p, a ≤ g c} else klDualTerm p ε g lam := by rfl

private lemma sub_one_le_phiKL {t : ℝ} (ht : 0 ≤ t) : t - 1 ≤ phiKL t := by
  rw [phiKL_apply]
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp
  · have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
    rw [mul_neg, mul_sub, mul_inv_cancel₀ hpos.ne', mul_one] at hmul
    linarith

private lemma exp_neg_div_int_and_pos {C : Type*} [MeasurableSpace C] (p : Measure C)
    [IsProbabilityMeasure p] {lam : ℝ} (hlam : 0 < lam) {g : C → ℝ} (hgm : Measurable g)
    {m M : ℝ} (hm : ∀ c, m ≤ g c) (hM : ∀ c, g c ≤ M) :
    Integrable (fun c ↦ Real.exp (-g c / lam)) p ∧
      0 < ∫ c, Real.exp (-g c / lam) ∂p := by
  have hlo : ∀ c, Real.exp (-M / lam) ≤ Real.exp (-g c / lam) := fun c ↦
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (hM c)) hlam.le)
  have hhi : ∀ c, Real.exp (-g c / lam) ≤ Real.exp (-m / lam) := fun c ↦
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (hm c)) hlam.le)
  have hint : Integrable (fun c ↦ Real.exp (-g c / lam)) p :=
    integrable_of_bdd_meas p (Real.continuous_exp.measurable.comp (hgm.neg.div_const lam)) hlo hhi
  have hpos : 0 < ∫ c, Real.exp (-g c / lam) ∂p := by
    calc 0 < Real.exp (-M / lam) := Real.exp_pos _
      _ = ∫ _ : C, Real.exp (-M / lam) ∂p := by
          rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      _ ≤ ∫ c, Real.exp (-g c / lam) ∂p := integral_mono (integrable_const _) hint hlo
  exact ⟨hint, hpos⟩

/-- Closed-form inner `b`-optimization for KL divergence (`λ > 0`):
`⨆ b : ℝ, drboDualTerm phiKL p ε g lam b = klDualTerm p ε g lam`. -/
theorem sup_drboDualTerm_phiKL_eq_klDualTerm {C : Type*} [MeasurableSpace C] {p : Measure C}
    [IsProbabilityMeasure p] (ε : ℝ) {lam : ℝ} (hlam : 0 < lam) {g : C → ℝ}
    (hgm : Measurable g) {m M : ℝ} (hm : ∀ c, m ≤ g c) (hM : ∀ c, g c ≤ M) :
    (⨆ b : ℝ, drboDualTerm phiKL p ε g lam b) = klDualTerm p ε g lam := by
  obtain ⟨hexp_int, hZ_pos⟩ := exp_neg_div_int_and_pos p hlam hgm hm hM
  let Z := ∫ c, Real.exp (-g c / lam) ∂p
  have hterm : ∀ b : ℝ, drboDualTerm phiKL p ε g lam b =
      b - lam * ε - lam * Real.exp (b / lam - 1) * Z := fun b ↦ by
    rw [drboDualTerm_def]
    simp_rw [fenchelConjNonnegReal_phiKL]
    have hsplit : (fun c ↦ Real.exp ((b - g c) / lam - 1)) =
        fun c ↦ Real.exp (b / lam - 1) * Real.exp (-g c / lam) := by
      ext c; rw [← Real.exp_add]; congr 1; ring
    rw [hsplit, integral_const_mul]
    dsimp only [Z]; ring
  simp_rw [hterm]
  have hle : ∀ b : ℝ, b - lam * ε - lam * Real.exp (b / lam - 1) * Z ≤
      klDualTerm p ε g lam := fun b ↦ by
    have hu := Real.add_one_le_exp (b / lam - 1 + Real.log Z)
    rw [Real.exp_add, Real.exp_log hZ_pos] at hu
    have hmul := mul_le_mul_of_nonneg_left hu hlam.le
    have h1 : lam * (b / lam - 1 + Real.log Z + 1) = b + lam * Real.log Z := by
      field_simp [hlam.ne']; ring
    rw [h1] at hmul
    rw [klDualTerm_def]; dsimp only [Z] at hmul ⊢; linarith
  have hbdd : BddAbove (Set.range fun b : ℝ ↦
      b - lam * ε - lam * Real.exp (b / lam - 1) * Z) :=
    ⟨klDualTerm p ε g lam, by rintro _ ⟨b, rfl⟩; exact hle b⟩
  refine le_antisymm (ciSup_le hle) ?_
  let bStar := lam * (1 - Real.log Z)
  have hpt := le_ciSup hbdd bStar
  have hb_eq : bStar / lam - 1 = -Real.log Z := by dsimp [bStar]; field_simp [hlam.ne']; ring
  rw [hb_eq, Real.exp_neg, Real.exp_log hZ_pos, mul_assoc, inv_mul_cancel₀ hZ_pos.ne',
    mul_one] at hpt
  rw [klDualTerm_def]
  dsimp only [bStar, Z] at hpt ⊢
  linarith

private lemma klDualTerm_le_worstCasePhiExpect {C : Type*} [MeasurableSpace C] {p : Measure C}
    [IsProbabilityMeasure p] {ε lam : ℝ} (hε : 0 ≤ ε) (hlam : 0 < lam) {g : C → ℝ}
    (hgm : Measurable g) {m M : ℝ} (hm : ∀ c, m ≤ g c) (hM : ∀ c, g c ≤ M) :
    klDualTerm p ε g lam ≤ worstCasePhiExpect phiKL p ε g := by
  rw [← sup_drboDualTerm_phiKL_eq_klDualTerm ε hlam hgm hm hM,
    worstCasePhiExpect_eq_nonnegWorstCasePhiExpect
      (convexOn_phiKL.subset (Ioi_subset_Ici le_rfl) (convex_Ioi 0)) phiKL_one
      (continuous_phiKL.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hε hgm hm hM,
    nonnegWorstCasePhiExpect_def]
  refine ciSup_le fun b ↦ le_csInf ⟨_, ⟨_, one_mem_nonnegPhiDroBall phiKL_one p hε, rfl⟩⟩ ?_
  rintro _ ⟨r, hr, rfl⟩
  have hr' := (mem_nonnegPhiDroBall_iff phiKL p ε r).mp hr
  have hr'' := (mem_signedPhiDroBall_iff phiKL p ε r).mp hr'.2
  refine theorem1_weak_duality_nonneg hlam hr (integrable_mul_of_bdd hr''.1 hgm hm hM)
    (fun c ↦ ⟨Real.exp ((b - g c) / lam - 1), ?_⟩) ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [← fenchelConjNonnegReal_phiKL]
    exact mul_sub_le_fenchelConjNonnegReal ⟨Real.exp ((b - g c) / lam - 1), by
      rintro _ ⟨t, ht, rfl⟩
      dsimp only
      rw [phiKL_apply]
      rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | hpos
      · simp only [zero_mul, Real.log_zero, mul_zero, sub_self]; positivity
      · have hl := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos ((b - g c) / lam - 1)) hpos)
        rw [Real.log_div (Real.exp_pos _).ne' hpos.ne', Real.log_exp] at hl
        have hm1 := mul_le_mul_of_nonneg_left hl hpos.le
        nth_rw 2 [mul_sub] at hm1
        rw [mul_div_cancel₀ _ hpos.ne', mul_one] at hm1; linarith⟩ hx
  · simp_rw [fenchelConjNonnegReal_phiKL]
    obtain ⟨hexp_int, _⟩ := exp_neg_div_int_and_pos p hlam hgm hm hM
    have hsplit : (fun c ↦ Real.exp ((b - g c) / lam - 1)) =
        fun c ↦ Real.exp (b / lam - 1) * Real.exp (-g c / lam) := by
      ext c; rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]; exact hexp_int.const_mul _

/-- **Example 15 (expectation form)**: exact strong duality for KL-divergence DRO balls,
`worstCasePhiExpect phiKL p ε g = ⨆ lam : {l : ℝ // 0 < l}, klDualTerm p ε g lam.1`. -/
theorem worstCasePhiExpect_phiKL_eq {C : Type*} [MeasurableSpace C] {p : Measure C}
    [IsProbabilityMeasure p] {ε : ℝ} (hε : 0 < ε) {g : C → ℝ}
    (hgm : Measurable g) {m M : ℝ} (hm : ∀ c, m ≤ g c) (hM : ∀ c, g c ≤ M) :
    worstCasePhiExpect phiKL p ε g = ⨆ lam : {l : ℝ // 0 < l}, klDualTerm p ε g lam.1 := by
  have hweak : ∀ lam : {l : ℝ // 0 < l},
      klDualTerm p ε g lam.1 ≤ worstCasePhiExpect phiKL p ε g :=
    fun ⟨lam, hlam⟩ ↦ klDualTerm_le_worstCasePhiExpect hε.le hlam hgm hm hM
  have hbdd : BddAbove (Set.range fun lam : {l : ℝ // 0 < l} ↦ klDualTerm p ε g lam.1) :=
    ⟨worstCasePhiExpect phiKL p ε g, by rintro _ ⟨lam, rfl⟩; exact hweak lam⟩
  have : Nonempty {l : ℝ // 0 < l} := ⟨⟨1, zero_lt_one⟩⟩
  refine le_antisymm ?_ (ciSup_le hweak)
  obtain ⟨lamStar, hlam_nn, hpt, _⟩ := theorem1_step1_lagrangian_minimax_nonneg (p := p)
    convexOn_phiKL phiKL_one (continuous_phiKL.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    hε hgm hm hM
  have hgibbs : ∀ (lam : ℝ) (hlam : 0 < lam),
      ∃ rG : C → ℝ, (∀ c, 0 ≤ rG c) ∧ Integrable rG p ∧
        Integrable (fun c ↦ phiKL (rG c)) p ∧ ∫ c, rG c ∂p = 1 ∧
        0 ≤ signedPhiDiv phiKL p rG ∧
        ∫ c, rG c * g c ∂p + lam * (signedPhiDiv phiKL p rG - ε) = klDualTerm p ε g lam := by
    intro lam hlam
    obtain ⟨hexp_int, hZ_pos⟩ := exp_neg_div_int_and_pos p hlam hgm hm hM
    let Z := ∫ c, Real.exp (-g c / lam) ∂p
    let rG : C → ℝ := fun c ↦ Real.exp (-g c / lam) / Z
    have hrG_nn : ∀ c, 0 ≤ rG c := fun c ↦ div_nonneg (Real.exp_pos _).le hZ_pos.le
    have hrG_int : Integrable rG p := hexp_int.div_const Z
    have hrG_sum : ∫ c, rG c ∂p = 1 := by
      dsimp only [rG]; rw [integral_div]; exact div_self hZ_pos.ne'
    have hφ_eq : ∀ c, phiKL (rG c) = rG c * (-g c / lam - Real.log Z) := fun c ↦ by
      rw [phiKL_apply]; congr 1
      dsimp only [rG]
      rw [Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]
    have hφ_int : Integrable (fun c ↦ phiKL (rG c)) p := by
      rw [funext hφ_eq]
      exact integrable_mul_of_bdd hrG_int ((hgm.neg.div_const lam).sub measurable_const)
        (fun c ↦ sub_le_sub_right (div_le_div_of_nonneg_right (neg_le_neg (hM c)) hlam.le) _)
        (fun c ↦ sub_le_sub_right (div_le_div_of_nonneg_right (neg_le_neg (hm c)) hlam.le) _)
    have hdiv_nn : 0 ≤ signedPhiDiv phiKL p rG := by
      have hlin_int : Integrable (fun c ↦ rG c - 1) p := hrG_int.sub (integrable_const 1)
      have h0 : ∫ c, (rG c - 1) ∂p = 0 := by
        rw [integral_sub hrG_int (integrable_const 1), hrG_sum, integral_const, probReal_univ,
          smul_eq_mul, one_mul, sub_self]
      rw [signedPhiDiv_def, ← h0]
      exact integral_mono hlin_int hφ_int fun c ↦ sub_one_le_phiKL (hrG_nn c)
    have hcomb : ∫ c, rG c * g c ∂p + lam * (signedPhiDiv phiKL p rG - ε) =
        klDualTerm p ε g lam := by
      have hrg_int : Integrable (fun c ↦ rG c * g c) p := integrable_mul_of_bdd hrG_int hgm hm hM
      have hpt_eq : (fun c ↦ rG c * g c + lam * phiKL (rG c)) =
          fun c ↦ (-lam * Real.log Z) * rG c := by
        ext c; rw [hφ_eq c]; field_simp [hlam.ne']; ring
      have hsum_int : ∫ c, rG c * g c ∂p + lam * signedPhiDiv phiKL p rG = -lam * Real.log Z := by
        rw [signedPhiDiv_def, ← integral_const_mul, ← integral_add hrg_int (hφ_int.const_mul lam),
          hpt_eq, integral_const_mul, hrG_sum, mul_one]
      rw [klDualTerm_def]
      dsimp only [Z] at hsum_int ⊢; linarith
    exact ⟨rG, hrG_nn, hrG_int, hφ_int, hrG_sum, hdiv_nn, hcomb⟩
  rcases eq_or_lt_of_le hlam_nn with rfl | hlam_pos
  · by_contra! hlt
    let S := ⨆ lam : {l : ℝ // 0 < l}, klDualTerm p ε g lam.1
    let u := worstCasePhiExpect phiKL p ε g
    have hδ : 0 < u - S := sub_pos.mpr hlt
    let l₀ := (u - S) / (2 * ε)
    have hl₀ : 0 < l₀ := div_pos hδ (by positivity)
    obtain ⟨rG, hrG_nn, hrG_int, hφ_int, hrG_sum, hdiv_nn, hcomb⟩ := hgibbs l₀ hl₀
    have hu_le := hpt rG hrG_nn hrG_int hφ_int hrG_sum
    rw [zero_mul, add_zero] at hu_le
    have hkl_le : klDualTerm p ε g l₀ ≤ S := le_ciSup hbdd ⟨l₀, hl₀⟩
    have hl₀_eps : l₀ * ε = (u - S) / 2 := by dsimp [l₀]; field_simp [hε.ne']
    have hnn_term : 0 ≤ l₀ * signedPhiDiv phiKL p rG := mul_nonneg hl₀.le hdiv_nn
    linarith
  · obtain ⟨rG, hrG_nn, hrG_int, hφ_int, hrG_sum, _, hcomb⟩ := hgibbs lamStar hlam_pos
    have hu_le := hpt rG hrG_nn hrG_int hφ_int hrG_sum
    rw [hcomb] at hu_le
    exact hu_le.trans (le_ciSup hbdd ⟨lamStar, hlam_pos⟩)

/-- **Example 15 (DRBO objective form)**: exact strong duality for the KL-divergence DRBO
objective over `X` and `λ > 0`. -/
theorem example15_kl_strong_duality {X C : Type*} [MeasurableSpace C] {p : Measure C}
    [IsProbabilityMeasure p] {ε : ℝ} (hε : 0 < ε) {f : X → C → ℝ}
    (hfm : ∀ x, Measurable (f x)) {m M : X → ℝ} (hm : ∀ x c, m x ≤ f x c)
    (hM : ∀ x c, f x c ≤ M x) :
    drboObjective phiKL p ε f =
      ⨆ (x : X) (lam : {l : ℝ // 0 < l}), klDualTerm p ε (f x) lam.1 := by
  rw [drboObjective_def]
  exact iSup_congr fun x ↦ worstCasePhiExpect_phiKL_eq hε (hfm x) (hm x) (hM x)

/-- Right-hand limit `lim_{λ → 0⁺} klDualTerm p ε g λ = sSup {a | ∀ᵐ c ∂p, a ≤ g c}` justifying
the perspective value `klDualPerspective p ε g 0`. -/
theorem tendsto_klDualTerm_nhdsWithin_zero {C : Type*} [MeasurableSpace C] {p : Measure C}
    [IsProbabilityMeasure p] (ε : ℝ) {g : C → ℝ}
    (hgm : Measurable g) {m M : ℝ} (hm : ∀ c, m ≤ g c) (hM : ∀ c, g c ≤ M) :
    Tendsto (klDualTerm p ε g) (𝓝[>] 0) (𝓝 (sSup {a : ℝ | ∀ᵐ c ∂p, a ≤ g c})) := by
  let S : Set ℝ := {a : ℝ | ∀ᵐ c ∂p, a ≤ g c}
  let L : ℝ := sSup S
  have hS_ne : S.Nonempty := ⟨m, ae_of_all _ hm⟩
  have hS_bdd : BddAbove S := ⟨M, fun a ha ↦ by
    by_contra! hgt
    have hae : ∀ᵐ c ∂p, False := ha.mono fun c hc ↦ not_le_of_gt ( (hM c).trans_lt hgt ) hc
    rw [ae_iff, not_false_eq_true, Set.ofPred_true] at hae
    exact one_ne_zero (measure_univ.symm.trans hae)⟩
  have hL_ae : ∀ᵐ c ∂p, L ≤ g c := by
    have hall : ∀ n : ℕ, ∀ᵐ c ∂p, L - 1 / ((n : ℝ) + 1) ≤ g c := fun n ↦ by
      have hlt : L - 1 / ((n : ℝ) + 1) < L :=
        sub_lt_self L (div_pos zero_lt_one (by positivity))
      obtain ⟨a, haS, ha_gt⟩ := exists_lt_of_lt_csSup hS_ne hlt
      exact haS.mono fun c hc ↦ ha_gt.le.trans hc
    exact (ae_all_iff.mpr hall).mono fun c hc ↦ le_of_forall_pos_le_add fun δ hδ ↦ by
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
      have hinv : 1 / ((n : ℝ) + 1) < δ := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hδ).mp hn; linarith
      linarith [hc n]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  have hnot_mem : L + δ / 2 ∉ S := fun hmem ↦ by
    have := le_csSup hS_bdd hmem; linarith
  let A : Set C := {c | g c < L + δ / 2}
  have hAm : MeasurableSet A := measurableSet_lt hgm measurable_const
  have hpA_ne : p A ≠ 0 := by
    intro h0
    apply hnot_mem
    dsimp only [S]
    rw [Set.mem_ofPred_eq, ae_iff]
    convert h0 using 2; ext c; simp [A]
  have hα_pos : 0 < p.real A := ENNReal.toReal_pos hpA_ne (measure_ne_top p A)
  let r_hi : ℝ := δ / (2 * (|ε| + |Real.log (p.real A)| + 1))
  let r_lo : ℝ := δ / (2 * (|ε| + 1))
  refine ⟨min r_hi r_lo, lt_min (div_pos hδ (by positivity))
    (div_pos hδ (by positivity)), fun lam hlam_pos hlam_dist ↦ ?_⟩
  replace hlam_pos : 0 < lam := mem_Ioi.mp hlam_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos hlam_pos] at hlam_dist
  obtain ⟨hexp_int, hZ_pos⟩ := exp_neg_div_int_and_pos p hlam_pos hgm hm hM
  have hge_L : L - lam * ε ≤ klDualTerm p ε g lam := by
    have hZ_le : ∫ c, Real.exp (-g c / lam) ∂p ≤ Real.exp (-L / lam) := by
      calc ∫ c, Real.exp (-g c / lam) ∂p
          ≤ ∫ _ : C, Real.exp (-L / lam) ∂p := integral_mono_ae hexp_int (integrable_const _)
              (hL_ae.mono fun c hc ↦
                Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hc) hlam_pos.le))
        _ = Real.exp (-L / lam) := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hlog_le := (Real.log_le_log hZ_pos hZ_le).trans_eq (Real.log_exp _)
    have hmul := mul_le_mul_of_nonneg_left hlog_le hlam_pos.le
    have hl : lam * (-L / lam) = -L := by field_simp [hlam_pos.ne']
    rw [klDualTerm_def]; linarith
  have hle_L : klDualTerm p ε g lam ≤ L + δ / 2 - lam * ε - lam * Real.log (p.real A) := by
    let lowerFn : C → ℝ := A.indicator (fun _ ↦ Real.exp (-(L + δ / 2) / lam))
    have hlow_int : Integrable lowerFn p := (integrable_const _).indicator hAm
    have hZ_ge : p.real A * Real.exp (-(L + δ / 2) / lam) ≤ ∫ c, Real.exp (-g c / lam) ∂p := by
      calc p.real A * Real.exp (-(L + δ / 2) / lam)
          = ∫ c, lowerFn c ∂p := by
              dsimp only [lowerFn]
              rw [integral_indicator hAm, setIntegral_const, smul_eq_mul]
        _ ≤ ∫ c, Real.exp (-g c / lam) ∂p := integral_mono hlow_int hexp_int fun c ↦ by
              dsimp only [lowerFn]
              by_cases hc : c ∈ A
              · rw [Set.indicator_of_mem hc]
                exact Real.exp_le_exp.mpr
                  (div_le_div_of_nonneg_right (neg_le_neg (le_of_lt hc)) hlam_pos.le)
              · rw [Set.indicator_of_notMem hc]; exact (Real.exp_pos _).le
    have hlog_ge := Real.log_le_log (mul_pos hα_pos (Real.exp_pos _)) hZ_ge
    rw [Real.log_mul hα_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog_ge
    have hmul := mul_le_mul_of_nonneg_left hlog_ge hlam_pos.le
    have hl : lam * (Real.log (p.real A) + -(L + δ / 2) / lam) =
        lam * Real.log (p.real A) - (L + δ / 2) := by field_simp [hlam_pos.ne']; ring
    rw [hl] at hmul
    rw [klDualTerm_def]; linarith
  have hlt1 : lam * |ε| < δ / 2 := by
    have h1 : lam < r_lo := hlam_dist.trans_le (min_le_right _ _)
    have h2 : r_lo * (|ε| + 1) = δ / 2 := by dsimp [r_lo]; field_simp
    nlinarith [abs_nonneg ε]
  have hlt2 : lam * (|ε| + |Real.log (p.real A)|) < δ / 2 := by
    have h1 : lam < r_hi := hlam_dist.trans_le (min_le_left _ _)
    have h2 : r_hi * (|ε| + |Real.log (p.real A)| + 1) = δ / 2 := by dsimp [r_hi]; field_simp
    nlinarith [abs_nonneg ε, abs_nonneg (Real.log (p.real A))]
  rw [Real.dist_eq, abs_lt]
  refine ⟨?_, ?_⟩
  · have : -lam * ε ≥ -lam * |ε| := by nlinarith [le_abs_self ε, hlam_pos]
    linarith
  · have : -lam * ε - lam * Real.log (p.real A) ≤ lam * (|ε| + |Real.log (p.real A)|) := by
      nlinarith [neg_abs_le ε, neg_abs_le (Real.log (p.real A)), hlam_pos]
    linarith

/-- Guarded `λ ≥ 0` perspective form of Example 15 (expectation form). -/
theorem worstCasePhiExpect_phiKL_eq_iSup_nonneg {C : Type*} [MeasurableSpace C] {p : Measure C}
    [IsProbabilityMeasure p] {ε : ℝ} (hε : 0 < ε) {g : C → ℝ}
    (hgm : Measurable g) {m M : ℝ} (hm : ∀ c, m ≤ g c) (hM : ∀ c, g c ≤ M) :
    worstCasePhiExpect phiKL p ε g =
      ⨆ lam : {l : ℝ // 0 ≤ l}, klDualPerspective p ε g lam.1 := by
  have hpos_eq := worstCasePhiExpect_phiKL_eq (p := p) hε hgm hm hM
  have h0_le : sSup {a : ℝ | ∀ᵐ c ∂p, a ≤ g c} ≤ worstCasePhiExpect phiKL p ε g := by
    refine csSup_le ⟨m, ae_of_all _ hm⟩ fun a ha ↦ ?_
    rw [worstCasePhiExpect_def]
    refine le_csInf ⟨_, ⟨p, self_mem_phiDroBall phiKL_one p ε, rfl⟩⟩ ?_
    rintro _ ⟨q, hq, rfl⟩
    rw [mem_phiDroBall_iff] at hq
    have : IsProbabilityMeasure q := hq.1
    have hq_ac : q ≪ p := by
      by_contra hnac; have hle := hq.2; rw [phiDiv_of_not_ac _ hnac] at hle
      exact absurd hle (not_le_of_gt ENNReal.ofReal_lt_top)
    calc a = ∫ _ : C, a ∂q := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      _ ≤ ∫ c, g c ∂q :=
          integral_mono_ae (integrable_const a) (integrable_of_bdd_meas q hgm hm hM)
            (hq_ac.ae_le ha)
  have hall_le : ∀ lam : {l : ℝ // 0 ≤ l},
      klDualPerspective p ε g lam.1 ≤ worstCasePhiExpect phiKL p ε g := fun ⟨lam, hlam⟩ ↦ by
    rw [klDualPerspective_def]
    split_ifs with h0
    · exact h0_le
    · exact klDualTerm_le_worstCasePhiExpect hε.le (lt_of_le_of_ne hlam (Ne.symm h0)) hgm hm hM
  have hbdd_nn : BddAbove (Set.range fun lam : {l : ℝ // 0 ≤ l} ↦
      klDualPerspective p ε g lam.1) :=
    ⟨worstCasePhiExpect phiKL p ε g, by rintro _ ⟨lam, rfl⟩; exact hall_le lam⟩
  have : Nonempty {l : ℝ // 0 ≤ l} := ⟨⟨0, le_rfl⟩⟩
  refine le_antisymm ?_ (ciSup_le hall_le)
  rw [hpos_eq]
  refine ciSup_le fun ⟨lam, hlam_pos⟩ ↦ ?_
  have hpersp : klDualTerm p ε g lam = klDualPerspective p ε g lam := by
    rw [klDualPerspective_def]
    split_ifs with h0
    · exact absurd h0 hlam_pos.ne'
    · rfl
  rw [hpersp]
  exact le_ciSup hbdd_nn ⟨lam, hlam_pos.le⟩

/-- Guarded `λ ≥ 0` perspective form of **Example 15 (DRBO objective form)**. -/
theorem example15_kl_strong_duality_nonneg {X C : Type*} [MeasurableSpace C] {p : Measure C}
    [IsProbabilityMeasure p] {ε : ℝ} (hε : 0 < ε) {f : X → C → ℝ}
    (hfm : ∀ x, Measurable (f x)) {m M : X → ℝ} (hm : ∀ x c, m x ≤ f x c)
    (hM : ∀ x c, f x c ≤ M x) :
    drboObjective phiKL p ε f =
      ⨆ (x : X) (lam : {l : ℝ // 0 ≤ l}), klDualPerspective p ε (f x) lam.1 := by
  rw [drboObjective_def]
  exact iSup_congr fun x ↦ worstCasePhiExpect_phiKL_eq_iSup_nonneg hε (hfm x) (hm x) (hM x)

end Example15KL

end Papers.arxiv_2203_02128

end
