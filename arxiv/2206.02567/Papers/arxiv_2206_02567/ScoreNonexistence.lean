module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinxing Wu, Zhiyi Zhu, Chuan Chen, Guanrong
   Chen, Peide Liu, "A Monotonous Intuitionistic Fuzzy TOPSIS Method under General Linear Orders
   via Admissible Distance Measures", arXiv:2206.02567 (v3), https://arxiv.org/abs/2206.02567,
   DOI: https://doi.org/10.1109/TFUZZ.2022.3205435. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2206_02567.Orders

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Nonexistence of Continuous Injective Score Functions and Distances for IFVs

This module formalizes Section 4 (`A remark on score functions for IFVs`) of Wu, Zhu, Chen, Chen,
and Liu (`arXiv:2206.02567v3`), proving all results under standard Lean axioms:

1. **Zeng–Chen–Kuo score function $S_{CK}$** (`scoreZCK`, `continuous_scoreZCK`,
   `scoreZCK_strictMono`, `not_injective_scoreZCK`): continuity, strict monotonicity under
   Atanassov's partial order, and the explicit counterexample $\alpha = \langle 0, 0\rangle$,
   $\beta = \langle 99/200, 101/200\rangle$ refuting injectivity.
2. **Nonexistence of continuous injective score functions and distances**
   (`no_continuous_injective_monotone_score`, `no_continuous_injective_real`,
   `no_continuous_distance_separates_all`, `exists_ne_continuous_distance_eq`): the paper's
   intermediate-value-theorem proof for continuous injective monotone functions `IFV → ℝ`, the
   stronger purely topological nonexistence of continuous injections `IFV → ℝ` without
   monotonicity, and the resulting non-separability corollary for continuous distance measures.
3. **Shen et al. distance $d_{\mathrm{Sh}}$ and equidistant fiber** (`shenTildeMem`,
   `shenTildeNonMem`, `distShen`, `continuous_distShen_left`, `not_monotone_one_sub_distShen`,
   `exists_ne_distShen_eq`, `zeroIFV`, `distShen_zero_eq_half_iff`,
   `infinite_distShen_zero_eq_half`): continuity and unconditional non-injectivity of
   $\alpha \mapsto d_{\mathrm{Sh}}(\alpha, \beta)$, a counterexample refuting monotonicity of
   $\alpha \mapsto 1 - d_{\mathrm{Sh}}(\alpha, \beta)$ for general $\beta$, and an infinite
   family of IFVs at $d_{\mathrm{Sh}}$-distance $1/2$ from $\langle 0, 0\rangle$.

## Source correspondence

All references correspond to `TFS-2022-0555R2.tex`
(`arXiv:2206.02567v3`), Section 4 (lines 710–867):

- Eq. (12) (lines 712–717): `scoreZCK`, `continuous_scoreZCK`.
- Theorem `\label{ZCK-Mono-Thm}` (lines 725–729): `scoreZCK_strictMono`.
- Example 4 / disproof of Theorem `\label{ZCK-Thm}` (lines 719–723, 731–742): `zeroIFV`,
  `zckCounterexample`, `zeroIFV_ne_zckCounterexample`, `scoreZCK_zeroIFV`,
  `scoreZCK_zckCounterexample`, `not_injective_scoreZCK`.
- Theorem `\label{No-exist-Thm}` (lines 752–803) and distance corollary (lines 845–847):
  `no_continuous_injective_monotone_score`, `no_continuous_injective_real`,
  `no_continuous_distance_separates_all`, `exists_ne_continuous_distance_eq`.
- Shen et al. distance $d_{\mathrm{Sh}}$ (lines 813–849): `shenTildeMem`, `shenTildeNonMem`,
  `distShen`, `continuous_distShen_left`, `not_monotone_one_sub_distShen_bot`,
  `not_monotone_one_sub_distShen`, `exists_ne_distShen_eq`.
- Example `\label{Exm-SMLXC}` and Eq. `\label{eq-Inf}` (lines 851–867):
  `distShen_zero_eq_half_iff`, `infinite_distShen_zero_eq_half`.
-/

public section

namespace Papers.arxiv_2206_02567

open IntuitionisticFuzzy

/-! ### Special witness IFVs -/

/-- The fully hesitant intuitionistic fuzzy value `⟨0, 0⟩`. -/
def zeroIFV : IFV where
  mem := 0
  nonMem := 0
  mem_nonneg := le_refl 0
  nonMem_nonneg := le_refl 0
  mem_add_nonMem_le_one := by norm_num

/-- Membership degree of `zeroIFV`. -/
@[simp, grind =] lemma mem_zeroIFV : zeroIFV.mem = 0 := by rfl

/-- Non-membership degree of `zeroIFV`. -/
@[simp, grind =] lemma nonMem_zeroIFV : zeroIFV.nonMem = 0 := by rfl

/-! ### Zeng–Chen–Kuo score function -/

/-- Zeng–Chen–Kuo score function
`S_CK(α) = (μ_α - ν_α) - (1 - μ_α - ν_α) * (log₂(2 - μ_α - ν_α) / 100)` on `IFV`. -/
noncomputable def scoreZCK (α : IFV) : ℝ :=
  (α.mem - α.nonMem) - (1 - α.mem - α.nonMem) * (Real.logb 2 (2 - α.mem - α.nonMem) / 100)

/-- Function-level definitional unfolding of `scoreZCK`. -/
lemma scoreZCK_def :
    scoreZCK = fun α ↦
      (α.mem - α.nonMem) - (1 - α.mem - α.nonMem) * (Real.logb 2 (2 - α.mem - α.nonMem) / 100) :=
  by rfl

/-- Pointwise evaluation of `scoreZCK`. -/
@[simp, grind =] lemma scoreZCK_apply (α : IFV) :
    scoreZCK α =
      (α.mem - α.nonMem) - (1 - α.mem - α.nonMem) * (Real.logb 2 (2 - α.mem - α.nonMem) / 100) :=
  by rfl

/-- The Zeng–Chen–Kuo score function `scoreZCK` is continuous on `IFV`. -/
theorem continuous_scoreZCK : Continuous scoreZCK := by
  rw [scoreZCK_def]
  have hlog : Continuous (fun α : IFV ↦ Real.logb 2 (2 - α.mem - α.nonMem)) := by
    have hbase :
        (fun α : IFV ↦ Real.logb 2 (2 - α.mem - α.nonMem)) =
          fun α ↦ Real.log (2 - α.mem - α.nonMem) / Real.log 2 :=
      funext fun _ ↦ Real.log_div_log.symm
    rw [hbase]
    refine Continuous.div_const ?_ (Real.log 2)
    refine Continuous.log ((continuous_const.sub IFV.continuous_mem).sub IFV.continuous_nonMem) ?_
    intro α
    linarith [α.mem_add_nonMem_le_one]
  exact (IFV.continuous_mem.sub IFV.continuous_nonMem).sub
    (((continuous_const.sub IFV.continuous_mem).sub IFV.continuous_nonMem).mul
      (hlog.div_const 100))

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : Real.log (1 / 2 : ℝ) ≤ 1 / 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  rw [one_div, Real.log_inv] at h1
  linarith

private lemma zckPenalty_sub_bounds {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    0 ≤ (1 - a) * Real.logb 2 (2 - a) - (1 - b) * Real.logb 2 (2 - b) ∧
      (1 - a) * Real.logb 2 (2 - a) - (1 - b) * Real.logb 2 (2 - b) ≤ 2 * (b - a) := by
  have hlog2 : 0 < Real.log 2 := lt_of_lt_of_le (by norm_num) half_le_log_two
  have h2b : 0 < 2 - b := by linarith
  have h2a : 0 < 2 - a := by linarith
  have hsplit :
      (1 - a) * Real.logb 2 (2 - a) - (1 - b) * Real.logb 2 (2 - b) =
        (b - a) * Real.logb 2 (2 - a) +
          (1 - b) * (Real.logb 2 (2 - a) - Real.logb 2 (2 - b)) := by ring
  rw [hsplit]
  have hlogb_nonneg : 0 ≤ Real.logb 2 (2 - a) :=
    Real.log_div_log ▸ div_nonneg (Real.log_nonneg (by linarith)) hlog2.le
  have hlogb_le_one : Real.logb 2 (2 - a) ≤ 1 := by
    rw [← Real.log_div_log, div_le_one hlog2]
    exact Real.log_le_log h2a (by linarith)
  have ht1_nonneg : 0 ≤ (b - a) * Real.logb 2 (2 - a) := mul_nonneg (by linarith) hlogb_nonneg
  have ht1_le : (b - a) * Real.logb 2 (2 - a) ≤ b - a := by
    simpa [mul_one] using mul_le_mul_of_nonneg_left hlogb_le_one (by linarith : 0 ≤ b - a)
  have hdiff : Real.logb 2 (2 - a) - Real.logb 2 (2 - b) =
      Real.log ((2 - a) / (2 - b)) / Real.log 2 := by
    rw [← Real.log_div_log, ← Real.log_div_log, ← sub_div, ← Real.log_div h2a.ne' h2b.ne']
  have hlog_ratio_nonneg : 0 ≤ Real.log ((2 - a) / (2 - b)) :=
    Real.log_nonneg ((one_le_div h2b).mpr (by linarith))
  have hlog_ratio_le : Real.log ((2 - a) / (2 - b)) ≤ (b - a) / (2 - b) := by
    have hle := Real.log_le_sub_one_of_pos (div_pos h2a h2b)
    have hsub : (2 - a) / (2 - b) - 1 = (b - a) / (2 - b) := by field_simp [h2b.ne']; ring
    linarith
  have ht2_nonneg : 0 ≤ (1 - b) * (Real.logb 2 (2 - a) - Real.logb 2 (2 - b)) := by
    rw [hdiff]
    exact mul_nonneg (by linarith) (div_nonneg hlog_ratio_nonneg hlog2.le)
  have ht2_le : (1 - b) * (Real.logb 2 (2 - a) - Real.logb 2 (2 - b)) ≤ b - a := by
    rw [hdiff]
    have h1 : (1 - b) * (Real.log ((2 - a) / (2 - b)) / Real.log 2) ≤
        ((1 - b) / (2 - b)) * ((b - a) / Real.log 2) := by
      have hmul := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hlog_ratio_le hlog2.le) (by linarith : 0 ≤ 1 - b)
      have hrew : (1 - b) * (((b - a) / (2 - b)) / Real.log 2) =
          ((1 - b) / (2 - b)) * ((b - a) / Real.log 2) := by ring
      linarith
    have hfrac : (1 - b) / (2 - b) ≤ 1 / 2 :=
      (div_le_div_iff₀ h2b (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
    have hdiv_log : (b - a) / Real.log 2 ≤ 2 * (b - a) := by
      rw [div_le_iff₀ hlog2]
      have hmul := mul_le_mul_of_nonneg_right half_le_log_two (by linarith : 0 ≤ 2 * (b - a))
      linarith
    have h2 : ((1 - b) / (2 - b)) * ((b - a) / Real.log 2) ≤ (1 / 2) * (2 * (b - a)) :=
      mul_le_mul hfrac hdiv_log (div_nonneg (by linarith) hlog2.le) (by norm_num)
    linarith
  exact ⟨by linarith, by linarith⟩

private lemma abs_zckPenalty_sub_le {h₁ h₂ : ℝ} (hh₁ : h₁ ∈ Set.Icc (0 : ℝ) 1)
    (hh₂ : h₂ ∈ Set.Icc (0 : ℝ) 1) :
    |(1 - h₂) * Real.logb 2 (2 - h₂) - (1 - h₁) * Real.logb 2 (2 - h₁)| ≤ 2 * |h₂ - h₁| := by
  rcases le_total h₁ h₂ with hle | hle
  · have hb := zckPenalty_sub_bounds hh₁.1 hle hh₂.2
    rw [abs_sub_comm, abs_of_nonneg hb.1, abs_of_nonneg (by linarith)]
    exact hb.2
  · have hb := zckPenalty_sub_bounds hh₂.1 hle hh₁.2
    rw [abs_of_nonneg hb.1, abs_sub_comm h₂ h₁, abs_of_nonneg (by linarith)]
    exact hb.2

/-- The Zeng–Chen–Kuo score function `scoreZCK` is strictly increasing with respect to Atanassov's
partial order on `IFV`. -/
theorem scoreZCK_strictMono : StrictMono scoreZCK := by
  intro β α hlt
  have hle : β ≤ α := le_of_lt hlt
  have hne : β ≠ α := ne_of_lt hlt
  have hdelta_pos : 0 < (α.mem - β.mem) + (β.nonMem - α.nonMem) := by
    by_contra hle0
    push Not at hle0
    exact hne (IFV.ext (by linarith [hle.1, hle.2]) (by linarith [hle.1, hle.2]))
  set h₁ := β.mem + β.nonMem
  set h₂ := α.mem + α.nonMem
  have hpen := abs_zckPenalty_sub_le
    ⟨by linarith [β.mem_nonneg, β.nonMem_nonneg], β.mem_add_nonMem_le_one⟩
    ⟨by linarith [α.mem_nonneg, α.nonMem_nonneg], α.mem_add_nonMem_le_one⟩
  have hdiff_h : |h₂ - h₁| ≤ (α.mem - β.mem) + (β.nonMem - α.nonMem) :=
    abs_le.mpr ⟨by linarith [hle.1, hle.2], by linarith [hle.1, hle.2]⟩
  have hpen_le :
      (1 - h₂) * Real.logb 2 (2 - h₂) - (1 - h₁) * Real.logb 2 (2 - h₁) ≤
        2 * ((α.mem - β.mem) + (β.nonMem - α.nonMem)) := by
    linarith [(abs_le.mp hpen).2]
  have hscore_diff :
      scoreZCK α - scoreZCK β =
        ((α.mem - β.mem) + (β.nonMem - α.nonMem)) -
          ((1 - h₂) * Real.logb 2 (2 - h₂) - (1 - h₁) * Real.logb 2 (2 - h₁)) / 100 := by
    simp only [scoreZCK_apply, h₁, h₂, sub_sub]
    ring
  linarith

/-- The counterexample IFV `⟨99 / 200, 101 / 200⟩` sharing its Zeng–Chen–Kuo score with
`⟨0, 0⟩`. -/
noncomputable def zckCounterexample : IFV where
  mem := 99 / 200
  nonMem := 101 / 200
  mem_nonneg := by norm_num
  nonMem_nonneg := by norm_num
  mem_add_nonMem_le_one := by norm_num

/-- Membership degree of `zckCounterexample`. -/
@[simp, grind =] lemma mem_zckCounterexample : zckCounterexample.mem = 99 / 200 := by rfl

/-- Non-membership degree of `zckCounterexample`. -/
@[simp, grind =] lemma nonMem_zckCounterexample : zckCounterexample.nonMem = 101 / 200 := by rfl

/-- The two witness IFVs `⟨0, 0⟩` and `⟨99 / 200, 101 / 200⟩` are distinct. -/
theorem zeroIFV_ne_zckCounterexample : zeroIFV ≠ zckCounterexample := by
  intro h
  have hm := congr_arg IFV.mem h
  simp only [mem_zeroIFV, mem_zckCounterexample] at hm
  norm_num at hm

/-- Direct evaluation `S_CK(⟨0, 0⟩) = -1 / 100`. -/
theorem scoreZCK_zeroIFV : scoreZCK zeroIFV = -1 / 100 := by
  simp only [scoreZCK_apply, mem_zeroIFV, nonMem_zeroIFV]
  have hlog : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  norm_num [hlog]

/-- Direct evaluation `S_CK(⟨99 / 200, 101 / 200⟩) = -1 / 100`. -/
theorem scoreZCK_zckCounterexample : scoreZCK zckCounterexample = -1 / 100 := by
  simp only [scoreZCK_apply, mem_zckCounterexample, nonMem_zckCounterexample]
  norm_num

/-- The Zeng–Chen–Kuo score function `scoreZCK` is not injective on `IFV`. -/
theorem not_injective_scoreZCK : ¬ Function.Injective scoreZCK := by
  intro hinj
  exact zeroIFV_ne_zckCounterexample
    (hinj (scoreZCK_zeroIFV.trans scoreZCK_zckCounterexample.symm))

/-! ### Nonexistence of continuous injective functions `IFV → ℝ` -/

private noncomputable def verticalSeg (ν : ℝ) : IFV where
  mem := 1 / 4
  nonMem := max (1 / 4) (min (3 / 4) ν)
  mem_nonneg := by norm_num
  nonMem_nonneg := le_trans (by norm_num) (le_max_left _ _)
  mem_add_nonMem_le_one := by
    have hle : max (1 / 4 : ℝ) (min (3 / 4) ν) ≤ 3 / 4 := max_le (by norm_num) (min_le_left _ _)
    linarith

private lemma continuous_verticalSeg : Continuous verticalSeg :=
  IFV.continuous_iff.mpr
    ⟨continuous_const, continuous_const.max (continuous_const.min continuous_id)⟩

private lemma nonMem_verticalSeg {ν : ℝ} (hν : ν ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) :
    (verticalSeg ν).nonMem = ν := by
  change max (1 / 4) (min (3 / 4) ν) = ν
  rw [min_eq_right hν.2, max_eq_right hν.1]

private noncomputable def horizontalSeg (μ : ℝ) : IFV where
  mem := max 0 (min (1 / 4) μ)
  nonMem := 1 / 4
  mem_nonneg := le_max_left _ _
  nonMem_nonneg := by norm_num
  mem_add_nonMem_le_one := by
    have hle : max (0 : ℝ) (min (1 / 4) μ) ≤ 1 / 4 := max_le (by norm_num) (min_le_left _ _)
    linarith

private lemma continuous_horizontalSeg : Continuous horizontalSeg :=
  IFV.continuous_iff.mpr
    ⟨continuous_const.max (continuous_const.min continuous_id), continuous_const⟩

private lemma mem_horizontalSeg {μ : ℝ} (hμ : μ ∈ Set.Icc (0 : ℝ) (1 / 4)) :
    (horizontalSeg μ).mem = μ := by
  change max 0 (min (1 / 4) μ) = μ
  rw [min_eq_right hμ.2, max_eq_right hμ.1]

/-- There is no continuous, injective, monotone real-valued function on `IFV` (with respect to the
subspace topology of `ℝ²` and Atanassov's partial order). Proved via the intermediate value
theorem along the two segments `ν ↦ ⟨1/4, ν⟩` (`ν ∈ [1/4, 3/4]`) and `μ ↦ ⟨μ, 1/4⟩`
(`μ ∈ [0, 1/4]`). -/
theorem no_continuous_injective_monotone_score :
    ¬ ∃ f : IFV → ℝ, Continuous f ∧ Function.Injective f ∧ Monotone f := by
  rintro ⟨f, hf_cont, hf_inj, hf_mono⟩
  let φ : ℝ → ℝ := fun ν ↦ f (verticalSeg ν)
  let ψ : ℝ → ℝ := fun μ ↦ f (horizontalSeg μ)
  have hφ_cont : Continuous φ := hf_cont.comp continuous_verticalSeg
  have hψ_cont : Continuous ψ := hf_cont.comp continuous_horizontalSeg
  have hcorner : φ (1 / 4) = ψ (1 / 4) :=
    congr_arg f (by ext <;> simp [verticalSeg, horizontalSeg])
  have hφ_anti : StrictAntiOn φ (Set.Icc (1 / 4 : ℝ) (3 / 4)) := by
    intro ν₁ hν₁ ν₂ hν₂ hlt
    have hle : verticalSeg ν₂ ≤ verticalSeg ν₁ := IFV.le_iff.mpr
      ⟨le_refl _, by rw [nonMem_verticalSeg hν₁, nonMem_verticalSeg hν₂]; exact hlt.le⟩
    have hne : verticalSeg ν₂ ≠ verticalSeg ν₁ := fun heq ↦ by
      have := congr_arg IFV.nonMem heq
      rw [nonMem_verticalSeg hν₁, nonMem_verticalSeg hν₂] at this
      linarith
    exact lt_of_le_of_ne (hf_mono hle) fun h ↦ hne (hf_inj h)
  have hψ_mono : StrictMonoOn ψ (Set.Icc (0 : ℝ) (1 / 4)) := by
    intro μ₁ hμ₁ μ₂ hμ₂ hlt
    have hle : horizontalSeg μ₁ ≤ horizontalSeg μ₂ := IFV.le_iff.mpr
      ⟨by rw [mem_horizontalSeg hμ₁, mem_horizontalSeg hμ₂]; exact hlt.le, le_refl _⟩
    have hne : horizontalSeg μ₁ ≠ horizontalSeg μ₂ := fun heq ↦ by
      have := congr_arg IFV.mem heq
      rw [mem_horizontalSeg hμ₁, mem_horizontalSeg hμ₂] at this
      linarith
    exact lt_of_le_of_ne (hf_mono hle) fun h ↦ hne (hf_inj h)
  have hφ_lt : φ (3 / 4) < φ (1 / 4) :=
    hφ_anti ⟨le_refl _, by norm_num⟩ ⟨by norm_num, le_refl _⟩ (by norm_num)
  have hψ_lt : ψ 0 < ψ (1 / 4) :=
    hψ_mono ⟨le_refl _, by norm_num⟩ ⟨by norm_num, le_refl _⟩ (by norm_num)
  set ξ : ℝ := (max (ψ 0) (φ (3 / 4)) + φ (1 / 4)) / 2 with hξ_def
  have hmax_lt : max (ψ 0) (φ (3 / 4)) < φ (1 / 4) := max_lt (hcorner ▸ hψ_lt) hφ_lt
  have hξ_φ : ξ ∈ Set.Icc (φ (3 / 4)) (φ (1 / 4)) :=
    ⟨by linarith [le_max_right (ψ 0) (φ (3 / 4))], by linarith⟩
  have hξ_ψ : ξ ∈ Set.Icc (ψ 0) (ψ (1 / 4)) :=
    ⟨by linarith [le_max_left (ψ 0) (φ (3 / 4))], by linarith⟩
  obtain ⟨ν, -, hφν⟩ :=
    intermediate_value_Icc' (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4) hφ_cont.continuousOn hξ_φ
  obtain ⟨μ, hμ_mem, hψμ⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 4) hψ_cont.continuousOn hξ_ψ
  have hμ_lt : μ < 1 / 4 := lt_of_le_of_ne hμ_mem.2 fun h ↦ by subst h; linarith
  have hmem_eq := congr_arg IFV.mem (hf_inj (hφν.trans hψμ.symm))
  rw [mem_horizontalSeg hμ_mem] at hmem_eq
  change (1 / 4 : ℝ) = μ at hmem_eq
  linarith

private noncomputable def diagPath (t : ℝ) : IFV where
  mem := max 0 (min 1 t) / 2
  nonMem := max 0 (min 1 t) / 2
  mem_nonneg := by linarith [le_max_left (0 : ℝ) (min 1 t)]
  nonMem_nonneg := by linarith [le_max_left (0 : ℝ) (min 1 t)]
  mem_add_nonMem_le_one := by linarith [max_le (by norm_num : (0 : ℝ) ≤ 1) (min_le_left 1 t)]

private lemma continuous_diagPath : Continuous diagPath := by
  have hc : Continuous (fun t : ℝ ↦ max (0 : ℝ) (min 1 t) / 2) :=
    (continuous_const.max (continuous_const.min continuous_id)).div_const 2
  exact IFV.continuous_iff.mpr ⟨hc, hc⟩

private noncomputable def bentPath (t : ℝ) : IFV where
  mem := min (1 / 2) (max 0 t)
  nonMem := max 0 (min (1 / 2) (t - 1 / 2))
  mem_nonneg := le_min (by norm_num) (le_max_left _ _)
  nonMem_nonneg := le_max_left _ _
  mem_add_nonMem_le_one := by
    linarith [min_le_left (1 / 2 : ℝ) (max 0 t),
      max_le (by norm_num : (0 : ℝ) ≤ 1 / 2) (min_le_left (1 / 2) (t - 1 / 2))]

private lemma continuous_bentPath : Continuous bentPath :=
  IFV.continuous_iff.mpr
    ⟨continuous_const.min (continuous_const.max continuous_id),
      continuous_const.max (continuous_const.min (continuous_id.sub continuous_const))⟩

private lemma bentPath_nonMem_lt_mem {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (bentPath t).nonMem < (bentPath t).mem := by
  change max (0 : ℝ) (min (1 / 2) (t - 1 / 2)) < min (1 / 2) (max 0 t)
  rw [max_eq_right ht0.le]
  rcases le_or_gt t (1 / 2) with hle | hgt
  · rw [min_eq_right hle, min_eq_right (by linarith), max_eq_left (by linarith)]
    exact ht0
  · rw [min_eq_left hgt.le, min_eq_right (by linarith), max_eq_right (by linarith)]
    linarith

private lemma not_continuous_injective_lt {f : IFV → ℝ} (hf_cont : Continuous f)
    (hf_inj : Function.Injective f) (hlt : f (diagPath 0) < f (diagPath 1)) : False := by
  have h0 : bentPath 0 = diagPath 0 := by ext <;> simp [bentPath, diagPath]
  have h1 : bentPath 1 = diagPath 1 := by ext <;> simp [bentPath, diagPath] <;> norm_num
  set m : ℝ := (f (diagPath 0) + f (diagPath 1)) / 2 with hm_def
  have hm_diag : m ∈ Set.Icc (f (diagPath 0)) (f (diagPath 1)) := ⟨by linarith, by linarith⟩
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    (hf_cont.comp continuous_diagPath).continuousOn hm_diag
  obtain ⟨t, ht_mem, ht⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    (hf_cont.comp continuous_bentPath).continuousOn (h0 ▸ h1 ▸ hm_diag)
  have ht0 : 0 < t := lt_of_le_of_ne ht_mem.1 fun h ↦ by
    have hval : f (bentPath 0) = m := h ▸ ht
    rw [h0] at hval; linarith
  have ht1 : t < 1 := lt_of_le_of_ne ht_mem.2 fun h ↦ by
    have hval : f (bentPath 1) = m := h ▸ ht
    rw [h1] at hval; linarith
  have heq : diagPath s = bentPath t := hf_inj (hs.trans ht.symm)
  have hdiag_eq : (diagPath s).mem = (diagPath s).nonMem := rfl
  rw [heq] at hdiag_eq
  linarith [bentPath_nonMem_lt_mem ht0 ht1]

/-- Purely topological nonexistence theorem: there is no continuous injective function `IFV → ℝ`,
even without assuming monotonicity. -/
theorem no_continuous_injective_real :
    ¬ ∃ f : IFV → ℝ, Continuous f ∧ Function.Injective f := by
  rintro ⟨f, hf_cont, hf_inj⟩
  have hne_pts : diagPath 0 ≠ diagPath 1 := fun h ↦ by
    have hm := congr_arg IFV.mem h
    change (max (0 : ℝ) (min 1 0) / 2) = max 0 (min 1 1) / 2 at hm
    norm_num at hm
  rcases lt_or_gt_of_ne (fun h ↦ hne_pts (hf_inj h)) with hlt | hgt
  · exact not_continuous_injective_lt hf_cont hf_inj hlt
  · exact not_continuous_injective_lt hf_cont.neg
      (fun α β h ↦ hf_inj (neg_injective h)) (neg_lt_neg hgt)

/-- For any function `D : IFV → IFV → ℝ` and reference value `β : IFV`, if `α ↦ D α β` is
continuous, then it cannot be injective on `IFV`. -/
theorem no_continuous_distance_separates_all (D : IFV → IFV → ℝ) (β : IFV)
    (hcont : Continuous (fun α ↦ D α β)) :
    ¬ Function.Injective (fun α ↦ D α β) :=
  fun hinj ↦ no_continuous_injective_real ⟨fun α ↦ D α β, hcont, hinj⟩

/-- Existential form of `no_continuous_distance_separates_all`: any continuous `α ↦ D α β`
assigns the same value to two distinct IFVs `α₁ ≠ α₂`. -/
theorem exists_ne_continuous_distance_eq (D : IFV → IFV → ℝ) (β : IFV)
    (hcont : Continuous (fun α ↦ D α β)) :
    ∃ α₁ α₂ : IFV, α₁ ≠ α₂ ∧ D α₁ β = D α₂ β := by
  by_contra h
  push Not at h
  exact no_continuous_distance_separates_all D β hcont fun α₁ α₂ heq ↦
    by_contra fun hne ↦ h α₁ α₂ hne heq

/-! ### Shen et al. distance `d_Sh` and equidistant fiber -/

/-- Rescaled membership coordinate `μ̃_α = μ_α (1 + (2/3) π_α (1 + π_α))` in Shen et al.'s
distance `d_Sh`. -/
noncomputable def shenTildeMem (α : IFV) : ℝ :=
  α.mem * (1 + (2 / 3) * α.hesitancy * (1 + α.hesitancy))

/-- Function-level definitional unfolding of `shenTildeMem`. -/
lemma shenTildeMem_def :
    shenTildeMem = fun α ↦ α.mem * (1 + (2 / 3) * α.hesitancy * (1 + α.hesitancy)) := by rfl

/-- Pointwise evaluation of `shenTildeMem`. -/
@[simp, grind =] lemma shenTildeMem_apply (α : IFV) :
    shenTildeMem α = α.mem * (1 + (2 / 3) * α.hesitancy * (1 + α.hesitancy)) := by rfl

/-- Rescaled non-membership coordinate `ν̃_α = ν_α (1 + (2/3) π_α (1 + π_α))` in Shen et al.'s
distance `d_Sh`. -/
noncomputable def shenTildeNonMem (α : IFV) : ℝ :=
  α.nonMem * (1 + (2 / 3) * α.hesitancy * (1 + α.hesitancy))

/-- Function-level definitional unfolding of `shenTildeNonMem`. -/
lemma shenTildeNonMem_def :
    shenTildeNonMem = fun α ↦ α.nonMem * (1 + (2 / 3) * α.hesitancy * (1 + α.hesitancy)) := by rfl

/-- Pointwise evaluation of `shenTildeNonMem`. -/
@[simp, grind =] lemma shenTildeNonMem_apply (α : IFV) :
    shenTildeNonMem α = α.nonMem * (1 + (2 / 3) * α.hesitancy * (1 + α.hesitancy)) := by rfl

/-- Shen et al. distance measure
`d_Sh(α, β) = √(((μ̃_α - μ̃_β)² + (ν̃_α - ν̃_β)²) / 2)` on `IFV`. -/
noncomputable def distShen (α β : IFV) : ℝ :=
  Real.sqrt (((shenTildeMem α - shenTildeMem β) ^ 2 +
    (shenTildeNonMem α - shenTildeNonMem β) ^ 2) / 2)

/-- Function-level definitional unfolding of `distShen`. -/
lemma distShen_def :
    distShen = fun α β ↦
      Real.sqrt (((shenTildeMem α - shenTildeMem β) ^ 2 +
        (shenTildeNonMem α - shenTildeNonMem β) ^ 2) / 2) := by rfl

/-- Pointwise evaluation of `distShen`. -/
@[simp, grind =] lemma distShen_apply (α β : IFV) :
    distShen α β =
      Real.sqrt (((shenTildeMem α - shenTildeMem β) ^ 2 +
        (shenTildeNonMem α - shenTildeNonMem β) ^ 2) / 2) := by rfl

/-- Shen et al.'s distance `distShen` is nonnegative. -/
theorem distShen_nonneg (α β : IFV) : 0 ≤ distShen α β :=
  Real.sqrt_nonneg _

/-- Shen et al.'s distance vanishes on the diagonal. -/
theorem distShen_self (α : IFV) : distShen α α = 0 := by
  simp [distShen_apply]

/-- Shen et al.'s distance is symmetric. -/
theorem distShen_comm (α β : IFV) : distShen α β = distShen β α := by
  simp only [distShen_apply]
  congr 1
  ring

/-- `shenTildeMem` is continuous on `IFV`. -/
theorem continuous_shenTildeMem : Continuous shenTildeMem := by
  rw [shenTildeMem_def]
  exact IFV.continuous_mem.mul
    (continuous_const.add
      ((continuous_const.mul IFV.continuous_hesitancy).mul
        (continuous_const.add IFV.continuous_hesitancy)))

/-- `shenTildeNonMem` is continuous on `IFV`. -/
theorem continuous_shenTildeNonMem : Continuous shenTildeNonMem := by
  rw [shenTildeNonMem_def]
  exact IFV.continuous_nonMem.mul
    (continuous_const.add
      ((continuous_const.mul IFV.continuous_hesitancy).mul
        (continuous_const.add IFV.continuous_hesitancy)))

/-- For every fixed `β : IFV`, the map `α ↦ distShen α β` is continuous on `IFV`. -/
theorem continuous_distShen_left (β : IFV) : Continuous (fun α ↦ distShen α β) := by
  have h : (fun α ↦ distShen α β) = fun α ↦
      Real.sqrt (((shenTildeMem α - shenTildeMem β) ^ 2 +
        (shenTildeNonMem α - shenTildeNonMem β) ^ 2) / 2) :=
    funext fun α ↦ distShen_apply α β
  rw [h]
  exact Real.continuous_sqrt.comp ((((continuous_shenTildeMem.sub continuous_const).pow 2).add
    ((continuous_shenTildeNonMem.sub continuous_const).pow 2)).div_const 2)

/-- Direct evaluation `d_Sh(⊤, ⊥) = 1`. -/
theorem distShen_top_bot : distShen ⊤ ⊥ = 1 := by
  simp only [distShen_apply, shenTildeMem_apply, shenTildeNonMem_apply, IFV.hesitancy_apply,
    IFV.top_mem, IFV.top_nonMem, IFV.bot_mem, IFV.bot_nonMem]
  norm_num

/-- Counterexample to monotonicity of `α ↦ 1 - d_Sh(α, β)` at `β = ⊥`: `⊥ ≤ ⊤` yet
`1 - d_Sh(⊥, ⊥) = 1 > 0 = 1 - d_Sh(⊤, ⊥)`. -/
theorem not_monotone_one_sub_distShen_bot :
    ¬ Monotone (fun α ↦ 1 - distShen α ⊥) := by
  intro hmono
  have hle : 1 - distShen ⊥ ⊥ ≤ 1 - distShen ⊤ ⊥ := hmono bot_le
  rw [distShen_self, distShen_top_bot] at hle
  norm_num at hle

/-- The map `α ↦ 1 - d_Sh(α, β)` is not monotone under Atanassov's order for arbitrary `β : IFV`.
-/
theorem not_monotone_one_sub_distShen :
    ¬ ∀ β : IFV, Monotone (fun α ↦ 1 - distShen α β) :=
  fun h ↦ not_monotone_one_sub_distShen_bot (h ⊥)

/-- Unconditional non-injectivity of `α ↦ d_Sh(α, β)` for every reference value `β : IFV`. -/
theorem exists_ne_distShen_eq (β : IFV) :
    ∃ α₁ α₂ : IFV, α₁ ≠ α₂ ∧ distShen α₁ β = distShen α₂ β :=
  exists_ne_continuous_distance_eq distShen β (continuous_distShen_left β)

/-- Algebraic characterization of the equidistant fiber `{α : IFV | d_Sh(α, ⟨0, 0⟩) = 1 / 2}`. -/
theorem distShen_zero_eq_half_iff (α : IFV) :
    distShen α zeroIFV = 1 / 2 ↔
      (1 + (2 / 3) * (1 - α.mem - α.nonMem) * (2 - α.mem - α.nonMem)) ^ 2 *
        (α.mem ^ 2 + α.nonMem ^ 2) = 1 / 2 := by
  set c : ℝ := 1 + (2 / 3) * (1 - α.mem - α.nonMem) * (2 - α.mem - α.nonMem)
  have hinside :
      ((shenTildeMem α - shenTildeMem zeroIFV) ^ 2 +
        (shenTildeNonMem α - shenTildeNonMem zeroIFV) ^ 2) / 2 =
        c ^ 2 * (α.mem ^ 2 + α.nonMem ^ 2) / 2 := by
    simp only [shenTildeMem_apply, shenTildeNonMem_apply, IFV.hesitancy_apply,
      mem_zeroIFV, nonMem_zeroIFV, c]
    ring
  rw [distShen_apply, hinside]
  have hnonneg : 0 ≤ c ^ 2 * (α.mem ^ 2 + α.nonMem ^ 2) / 2 := by positivity
  constructor
  · intro h
    have hsq := congr_arg (fun x : ℝ ↦ x ^ 2) h
    rw [Real.sq_sqrt hnonneg] at hsq
    linarith
  · intro h
    rw [show c ^ 2 * (α.mem ^ 2 + α.nonMem ^ 2) / 2 = (1 / 2) ^ 2 by linarith,
      Real.sqrt_sq (by norm_num)]

private def rayIFV (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (r : ℝ) : IFV where
  mem := max 0 (min 1 r) * t
  nonMem := max 0 (min 1 r) * (1 - t)
  mem_nonneg := mul_nonneg (le_max_left _ _) ht.1
  nonMem_nonneg := mul_nonneg (le_max_left _ _) (by linarith [ht.2])
  mem_add_nonMem_le_one := by
    linarith [max_le (by norm_num : (0 : ℝ) ≤ 1) (min_le_left 1 r)]

private lemma continuous_rayIFV (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Continuous (rayIFV t ht) := by
  have hu : Continuous (fun r : ℝ ↦ max (0 : ℝ) (min 1 r)) :=
    continuous_const.max (continuous_const.min continuous_id)
  exact IFV.continuous_iff.mpr ⟨hu.mul continuous_const, hu.mul continuous_const⟩

private lemma exists_radius_distShen_zero_eq_half {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ distShen (rayIFV t ht r) zeroIFV = 1 / 2 := by
  let g : ℝ → ℝ := fun r ↦ distShen (rayIFV t ht r) zeroIFV
  have hg_cont : Continuous g :=
    (continuous_distShen_left zeroIFV).comp (continuous_rayIFV t ht)
  have hg0 : g 0 = 0 := by
    have hray0 : rayIFV t ht 0 = zeroIFV := by ext <;> simp [rayIFV]
    simp [g, hray0]
  have hg1 : 1 / 2 ≤ g 1 := by
    have hm : (rayIFV t ht 1).mem = t := by simp [rayIFV]
    have hnm : (rayIFV t ht 1).nonMem = 1 - t := by simp [rayIFV]
    have hhes : (rayIFV t ht 1).hesitancy = 0 := by rw [IFV.hesitancy_apply, hm, hnm]; ring
    have hg1_eq : g 1 = Real.sqrt ((t ^ 2 + (1 - t) ^ 2) / 2) := by
      simp only [g, distShen_apply, shenTildeMem_apply, shenTildeNonMem_apply, hhes, hm, hnm,
        mem_zeroIFV, nonMem_zeroIFV]
      congr 1; ring
    rw [hg1_eq, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (t - 1 / 2)])
  obtain ⟨r, hr_mem, hgr⟩ :=
    intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hg_cont.continuousOn ⟨by linarith, hg1⟩
  exact ⟨r, lt_of_le_of_ne hr_mem.1 fun h ↦ by subst h; linarith, hr_mem.2, hgr⟩

/-- Infinitely many intuitionistic fuzzy values lie at Shen et al. distance `1 / 2` from
`⟨0, 0⟩`. -/
theorem infinite_distShen_zero_eq_half :
    {α : IFV | distShen α zeroIFV = 1 / 2}.Infinite := by
  classical
  let φ : ℝ → IFV := fun t ↦
    if ht : t ∈ Set.Icc (0 : ℝ) 1 then
      rayIFV t ht (exists_radius_distShen_zero_eq_half ht).choose
    else zeroIFV
  have hφ_inj : Set.InjOn φ (Set.Icc (0 : ℝ) 1) := by
    intro t₁ ht₁ t₂ ht₂ heq
    simp only [φ, ht₁, ht₂, ↓reduceDIte] at heq
    set r₁ := (exists_radius_distShen_zero_eq_half ht₁).choose
    set r₂ := (exists_radius_distShen_zero_eq_half ht₂).choose
    have hr₁ := (exists_radius_distShen_zero_eq_half ht₁).choose_spec
    have hr₂ := (exists_radius_distShen_zero_eq_half ht₂).choose_spec
    have hm : r₁ * t₁ = r₂ * t₂ := by
      have h := congr_arg IFV.mem heq
      change max 0 (min 1 r₁) * t₁ = max 0 (min 1 r₂) * t₂ at h
      rwa [min_eq_right hr₁.2.1, max_eq_right hr₁.1.le,
        min_eq_right hr₂.2.1, max_eq_right hr₂.1.le] at h
    have hnm : r₁ * (1 - t₁) = r₂ * (1 - t₂) := by
      have h := congr_arg IFV.nonMem heq
      change max 0 (min 1 r₁) * (1 - t₁) = max 0 (min 1 r₂) * (1 - t₂) at h
      rwa [min_eq_right hr₁.2.1, max_eq_right hr₁.1.le,
        min_eq_right hr₂.2.1, max_eq_right hr₂.1.le] at h
    have hr_eq : r₁ = r₂ := by linarith
    rw [hr_eq] at hm
    exact mul_left_cancel₀ hr₂.1.ne' hm
  refine ((Set.Icc_infinite (by norm_num : (0 : ℝ) < 1)).image hφ_inj).mono ?_
  rintro _ ⟨t, ht, rfl⟩
  change distShen (φ t) zeroIFV = 1 / 2
  simp only [φ, ht, ↓reduceDIte]
  exact (exists_radius_distShen_zero_eq_half ht).choose_spec.2.2

end Papers.arxiv_2206_02567
