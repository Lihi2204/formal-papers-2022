module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafał Kapica, Radosław Zawiski,
   "Conditions for asymptotic stability of first order scalar differential-difference equation
   with complex coefficients", arXiv:2204.08729, https://arxiv.org/abs/2204.08729, DOI:
   https://doi.org/10.24425/acs.2023.146962. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08729.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Preliminaries and Stability Region Geometry

Formalization of the preliminary lemmas and geometric properties of the stability regions
`lambdaNeg`, `lambdaZero`, `lambdaPos`, and `stabilityRegion` for Kapica and Zawiski,
*Conditions for asymptotic stability of first order scalar differential-difference equation with
complex coefficients*, `arXiv:2204.08729` (2022-10-24).

## Main declarations

* `isCharRoot_shift_im_iff`, `lemma3_cMinus`, `lemma3_compl_cPlus`, `lemma3_cPlus`: imaginary
  frequency-shift reduction eliminating the imaginary part of the non-delayed coefficient.
* `auxPhi`, `hasDerivAt_auxPhi`, `strictMonoOn_auxPhi`, `tendsto_auxPhi_atTop`, `lemma4_part1`,
  `lemma4_part2_iff`, `lemma4_part2_bij`, `sublevelSet_lFun_sub_arctan`, `lemma4_part3`,
  `corollary5_unique_solution`: monotonic and bijective analysis of $r / (r^2 + 1) \le \arctan r +
  \beta$ on $[0, \infty)$.
* `abs_arg_eq_arccos`, `abs_arg_conj`, `abs_arg_nonneg`, `abs_arg_le_pi`, `abs_arg_eq_pi_iff`,
  `abs_arg_eq_zero_iff`, conjugation symmetry of all stability regions, exact closed-form
  characterizations `mem_closure_lambdaNeg_iff`, `mem_closure_lambdaZero_iff`,
  `mem_closure_lambdaPos_iff`, `closure_stabilityRegion_of_le`, and delay antitonicity
  `stabilityRegion_anti_tau`.

## Source correspondence

* `Kapica_Zawiski_roots_2022.10.24_arxiv.tex` (`arXiv:2204.08729`):
  - `\label{lem:complex_exponential_poly_equivalent_conditions}` (L172-185):
    `isCharRoot_shift_im_iff`, `lemma3_cMinus`, `lemma3_compl_cPlus`, `lemma3_cPlus`.
  - `\label{lem:rational_trig_eqaution}` (L195-226): `auxPhi`, `hasDerivAt_auxPhi`,
    `strictMonoOn_auxPhi`, `tendsto_auxPhi_atTop`, `lemma4_part1`, `lemma4_part2_iff`,
    `lemma4_part2_bij`, `sublevelSet_lFun_sub_arctan`, `lemma4_part3`.
  - `\label{cor:rational_trig_eqaution_number_of_solutions}` (L227-229):
    `corollary5_unique_solution`.
  - `\label{eq:lambda_tau_a_neg}`-`\label{eq:lambda_tau_a_pos}` (L247-271), Theorem proof points
    5-16: argument symmetry, closure descriptions, and delay monotonicity.
-/

public section

open Filter Metric Set
open scoped ComplexConjugate Topology

namespace Papers.arxiv_2204_08729

/-! ### 1. Imaginary Frequency-Shift Reduction -/

section CharacteristicShift

open Complex (I exp)

/-- Shifting the spectral variable by `-b * I` preserves the characteristic function value when
the delayed coefficient is rotated by `exp (-(b * τ : ℂ) * I)`. -/
theorem charFun_shift_im (a b c d τ : ℝ) (s : ℂ) :
    charFun (a + b * I) (c + d * I) τ s =
      charFun a (exp (-(b * τ : ℂ) * I) * (c + d * I)) τ (s - b * I) := by
  simp only [charFun_apply]
  have hexp :
      exp (-(b * τ : ℂ) * I) * ((c + d * I) * exp (-(s - b * I) * (τ : ℂ))) =
        (c + d * I) * exp (-s * (τ : ℂ)) := by
    calc
      exp (-(b * τ : ℂ) * I) * ((c + d * I) * exp (-(s - b * I) * (τ : ℂ)))
        = (c + d * I) * (exp (-(b * τ : ℂ) * I) * exp (-(s - b * I) * (τ : ℂ))) := by ring
      _ = (c + d * I) * exp (-(b * τ : ℂ) * I + -(s - b * I) * (τ : ℂ)) := by
          rw [← Complex.exp_add]
      _ = (c + d * I) * exp (-s * (τ : ℂ)) := by
          congr 2
          ring
  rw [mul_assoc, hexp]
  ring

/-- Root equivalence under the imaginary shift `s ↦ s - b * I`
(`\label{lem:complex_exponential_poly_equivalent_conditions}`). -/
theorem isCharRoot_shift_im_iff (a b c d τ : ℝ) (s : ℂ) :
    isCharRoot (a + b * I) (c + d * I) τ s ↔
      isCharRoot a (exp (-(b * τ : ℂ) * I) * (c + d * I)) τ (s - b * I) := by
  simp only [isCharRoot_iff, charFun_shift_im]

/-- All characteristic roots lie in `cMinus` before shifting if and only if they do after shifting
(`\label{lem:complex_exponential_poly_equivalent_conditions}`). -/
theorem lemma3_cMinus (a b c d τ : ℝ) :
    (∀ s, isCharRoot (a + b * I) (c + d * I) τ s → s ∈ cMinus) ↔
      (∀ z, isCharRoot a (exp (-(b * τ : ℂ) * I) * (c + d * I)) τ z → z ∈ cMinus) := by
  constructor
  · intro h z hz
    have hs : isCharRoot (a + b * I) (c + d * I) τ (z + b * I) := by
      rw [isCharRoot_shift_im_iff, add_sub_cancel_right]
      exact hz
    have hmem := h (z + b * I) hs
    rw [mem_cMinus_iff] at hmem ⊢
    simpa using hmem
  · intro h s hs
    rw [isCharRoot_shift_im_iff] at hs
    have hmem := h (s - b * I) hs
    rw [mem_cMinus_iff] at hmem ⊢
    simpa using hmem

/-- All characteristic roots lie in `cPlusᶜ` before shifting if and only if they do after
shifting (`\label{lem:complex_exponential_poly_equivalent_conditions}`). -/
theorem lemma3_compl_cPlus (a b c d τ : ℝ) :
    (∀ s, isCharRoot (a + b * I) (c + d * I) τ s → s ∈ cPlusᶜ) ↔
      (∀ z, isCharRoot a (exp (-(b * τ : ℂ) * I) * (c + d * I)) τ z → z ∈ cPlusᶜ) := by
  constructor
  · intro h z hz
    have hs : isCharRoot (a + b * I) (c + d * I) τ (z + b * I) := by
      rw [isCharRoot_shift_im_iff, add_sub_cancel_right]
      exact hz
    have hmem := h (z + b * I) hs
    rw [mem_compl_cPlus_iff] at hmem ⊢
    simpa using hmem
  · intro h s hs
    rw [isCharRoot_shift_im_iff] at hs
    have hmem := h (s - b * I) hs
    rw [mem_compl_cPlus_iff] at hmem ⊢
    simpa using hmem

/-- All characteristic roots lie in `cPlus` before shifting if and only if they do after shifting
(`\label{lem:complex_exponential_poly_equivalent_conditions}`). -/
theorem lemma3_cPlus (a b c d τ : ℝ) :
    (∀ s, isCharRoot (a + b * I) (c + d * I) τ s → s ∈ cPlus) ↔
      (∀ z, isCharRoot a (exp (-(b * τ : ℂ) * I) * (c + d * I)) τ z → z ∈ cPlus) := by
  constructor
  · intro h z hz
    have hs : isCharRoot (a + b * I) (c + d * I) τ (z + b * I) := by
      rw [isCharRoot_shift_im_iff, add_sub_cancel_right]
      exact hz
    have hmem := h (z + b * I) hs
    rw [mem_cPlus_iff] at hmem ⊢
    simpa using hmem
  · intro h s hs
    rw [isCharRoot_shift_im_iff] at hs
    have hmem := h (s - b * I) hs
    rw [mem_cPlus_iff] at hmem ⊢
    simpa using hmem

end CharacteristicShift

/-! ### 2. Analysis of $L(r) \le R(r)$ on $[0, \infty)$ -/

section AuxTrigAnalysis

/-- Auxiliary difference function $\varphi(r) = R(r) - L(r) = \arctan r + \beta - r / (r^2 + 1)$
used to analyze `\label{lem:rational_trig_eqaution}`. -/
noncomputable def auxPhi (β r : ℝ) : ℝ := rFun β r - lFun r

/-- Definitional unfolding of `auxPhi`. -/
theorem auxPhi_def (β : ℝ) : auxPhi β = fun r ↦ rFun β r - lFun r := by
  unfold auxPhi; rfl

/-- Pointwise evaluation of `auxPhi`. -/
@[simp, grind =]
theorem auxPhi_apply (β r : ℝ) : auxPhi β r = rFun β r - lFun r := by
  unfold auxPhi; rfl

/-- Membership in `sublevelSet β` expressed via `auxPhi β`. -/
theorem mem_sublevelSet_iff_auxPhi (β r : ℝ) : r ∈ sublevelSet β ↔ 0 ≤ r ∧ 0 ≤ auxPhi β r := by
  rw [mem_sublevelSet_iff, auxPhi_apply, sub_nonneg]

/-- Evaluation of `auxPhi` at `0`. -/
theorem auxPhi_zero (β : ℝ) : auxPhi β 0 = β := by
  simp [auxPhi_apply, rFun_apply, lFun_apply]

/-- Continuity of `auxPhi β` on `ℝ`. -/
theorem continuous_auxPhi (β : ℝ) : Continuous (auxPhi β) := by
  have hfn : auxPhi β = fun r ↦ Real.arctan r + β - r / (r ^ 2 + 1) := by
    funext r
    simp [auxPhi_apply, rFun_apply, lFun_apply]
  rw [hfn]
  fun_prop (disch := intro r; positivity)

/-- Derivative of `auxPhi β` at `r` is $2r^2 / (r^2 + 1)^2$. -/
theorem hasDerivAt_auxPhi (β r : ℝ) :
    HasDerivAt (auxPhi β) (2 * r ^ 2 / (r ^ 2 + 1) ^ 2) r := by
  have harctan : HasDerivAt (fun x : ℝ ↦ Real.arctan x + β) (1 / (1 + r ^ 2)) r := by
    simpa using (Real.hasDerivAt_arctan r).add_const β
  have hden : r ^ 2 + 1 ≠ 0 := by positivity
  have hl : HasDerivAt (fun x : ℝ ↦ x / (x ^ 2 + 1))
      ((1 * (r ^ 2 + 1) - r * (2 * r ^ 1)) / (r ^ 2 + 1) ^ 2) r :=
    (hasDerivAt_id r).div (((hasDerivAt_pow 2 r).add_const 1).congr_deriv (by simp)) hden
  have hsub := harctan.sub hl
  have hval : 1 / (1 + r ^ 2) - (1 * (r ^ 2 + 1) - r * (2 * r ^ 1)) / (r ^ 2 + 1) ^ 2 =
      2 * r ^ 2 / (r ^ 2 + 1) ^ 2 := by
    field_simp [hden]
    ring
  rw [hval] at hsub
  have hfn : auxPhi β = fun x ↦ Real.arctan x + β - x / (x ^ 2 + 1) := by
    funext x
    simp [auxPhi_apply, rFun_apply, lFun_apply]
  rw [hfn]
  exact hsub

/-- Strict monotonicity of `auxPhi β` on `[0, ∞)`. -/
theorem strictMonoOn_auxPhi (β : ℝ) : StrictMonoOn (auxPhi β) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0) (continuous_auxPhi β).continuousOn
  intro r hr
  rw [interior_Ici] at hr
  have hrpos : 0 < r := hr
  rw [(hasDerivAt_auxPhi β r).deriv]
  positivity

/-- Limit of `auxPhi β r` as $r \to \infty$ is $\beta + \pi / 2$. -/
theorem tendsto_auxPhi_atTop (β : ℝ) :
    Tendsto (auxPhi β) atTop (𝓝 (β + Real.pi / 2)) := by
  have hl_tendsto : Tendsto lFun atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds tendsto_inv_atTop_zero ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      rw [lFun_apply]
      positivity
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr
      rw [lFun_apply, div_le_iff₀ (by positivity)]
      calc
        r = r⁻¹ * r ^ 2 := by field_simp [hrpos.ne']
        _ ≤ r⁻¹ * (r ^ 2 + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
            (inv_nonneg.mpr hrpos.le)
  have harctan : Tendsto (rFun β) atTop (𝓝 (Real.pi / 2 + β)) := by
    have hfn : rFun β = fun r ↦ Real.arctan r + β := by
      funext r; simp [rFun_apply]
    rw [hfn]
    exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).add tendsto_const_nhds
  have hsub := harctan.sub hl_tendsto
  have hfn : auxPhi β = fun r ↦ rFun β r - lFun r := by
    funext r; simp [auxPhi_apply]
  rw [← hfn, sub_zero, add_comm] at hsub
  exact hsub

private theorem auxPhi_lt_limit {β r : ℝ} (hr : 0 ≤ r) :
    auxPhi β r < β + Real.pi / 2 := by
  have h1 : auxPhi β r < auxPhi β (r + 1) :=
    strictMonoOn_auxPhi β hr (mem_Ici.mpr (by linarith)) (lt_add_one r)
  have h2 : auxPhi β (r + 1) ≤ β + Real.pi / 2 := by
    refine ge_of_tendsto (tendsto_auxPhi_atTop β) ?_
    filter_upwards [eventually_ge_atTop (r + 1)] with x hx
    exact (strictMonoOn_auxPhi β).monotoneOn (mem_Ici.mpr (by linarith))
      (mem_Ici.mpr (by linarith)) hx
  exact lt_of_lt_of_le h1 h2

/-- First case of `\label{lem:rational_trig_eqaution}`: `sublevelSet β = Ici 0 ↔ 0 ≤ β`. -/
theorem lemma4_part1 (β : ℝ) : sublevelSet β = Ici 0 ↔ 0 ≤ β := by
  constructor
  · intro h
    have h0 : (0 : ℝ) ∈ sublevelSet β := by rw [h]; exact Set.self_mem_Ici
    rw [mem_sublevelSet_iff_auxPhi, auxPhi_zero] at h0
    exact h0.2
  · intro hβ
    ext r
    rw [mem_sublevelSet_iff_auxPhi, mem_Ici]
    constructor
    · exact fun hr ↦ hr.1
    · intro hr
      refine ⟨hr, ?_⟩
      calc
        0 ≤ β := hβ
        _ = auxPhi β 0 := (auxPhi_zero β).symm
        _ ≤ auxPhi β r := (strictMonoOn_auxPhi β).monotoneOn le_rfl hr hr

/-- Second case of `\label{lem:rational_trig_eqaution}`:
`(∃ r₀ > 0, sublevelSet β = Ici r₀) ↔ β ∈ Ioo (-(Real.pi / 2)) 0`. -/
theorem lemma4_part2_iff (β : ℝ) :
    (∃ r₀ > 0, sublevelSet β = Ici r₀) ↔ β ∈ Ioo (-(Real.pi / 2)) 0 := by
  constructor
  · rintro ⟨r₀, hr₀, hsub⟩
    have h0not : (0 : ℝ) ∉ sublevelSet β := by
      rw [hsub, mem_Ici]
      linarith
    rw [mem_sublevelSet_iff_auxPhi, auxPhi_zero] at h0not
    have hβ_neg : β < 0 := by
      by_contra hge
      push Not at hge
      exact h0not ⟨le_rfl, hge⟩
    have hr₀_mem : r₀ ∈ sublevelSet β := by
      rw [hsub]
      exact Set.self_mem_Ici
    rw [mem_sublevelSet_iff_auxPhi] at hr₀_mem
    have hlim := auxPhi_lt_limit (β := β) hr₀.le
    refine ⟨?_, hβ_neg⟩
    linarith [hr₀_mem.2]
  · intro hβ
    have hlim_pos : 0 < β + Real.pi / 2 := by linarith [hβ.1]
    have hev : ∀ᶠ R in atTop, 0 < auxPhi β R :=
      (tendsto_auxPhi_atTop β).eventually (eventually_gt_nhds hlim_pos)
    obtain ⟨R, hRpos, hR1⟩ := (hev.and (eventually_ge_atTop (1 : ℝ))).exists
    have hIVT : (0 : ℝ) ∈ (auxPhi β) '' Icc 0 R :=
      intermediate_value_Icc (by linarith) (continuous_auxPhi β).continuousOn
        ⟨by rw [auxPhi_zero]; exact hβ.2.le, hRpos.le⟩
    obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := hIVT
    have hr₀_pos : 0 < r₀ := by
      rcases eq_or_lt_of_le hr₀_mem.1 with heq | hlt
      · rw [← heq, auxPhi_zero] at hr₀_eq
        exact absurd hr₀_eq hβ.2.ne
      · exact hlt
    refine ⟨r₀, hr₀_pos, ?_⟩
    ext r
    rw [mem_sublevelSet_iff_auxPhi, mem_Ici]
    constructor
    · rintro ⟨hr_nonneg, hphi⟩
      by_contra hlt
      push Not at hlt
      have hbad := strictMonoOn_auxPhi β hr_nonneg hr₀_pos.le hlt
      linarith
    · intro hr
      refine ⟨hr₀_pos.le.trans hr, ?_⟩
      calc
        0 = auxPhi β r₀ := hr₀_eq.symm
        _ ≤ auxPhi β r := (strictMonoOn_auxPhi β).monotoneOn hr₀_pos.le (hr₀_pos.le.trans hr) hr

/-- For every `r₀ > 0`, choosing `β = lFun r₀ - Real.arctan r₀` yields `sublevelSet β = Ici r₀`.
-/
theorem sublevelSet_lFun_sub_arctan {r₀ : ℝ} (hr₀ : 0 < r₀) :
    sublevelSet (lFun r₀ - Real.arctan r₀) = Ici r₀ := by
  have hroot : auxPhi (lFun r₀ - Real.arctan r₀) r₀ = 0 := by
    simp [auxPhi_apply, rFun_apply]
  ext r
  rw [mem_sublevelSet_iff_auxPhi, mem_Ici]
  constructor
  · rintro ⟨hr_nonneg, hphi⟩
    by_contra hlt
    push Not at hlt
    have hbad := strictMonoOn_auxPhi (lFun r₀ - Real.arctan r₀) hr_nonneg hr₀.le hlt
    linarith
  · intro hr
    refine ⟨hr₀.le.trans hr, ?_⟩
    calc
      0 = auxPhi (lFun r₀ - Real.arctan r₀) r₀ := hroot.symm
      _ ≤ auxPhi (lFun r₀ - Real.arctan r₀) r :=
        (strictMonoOn_auxPhi (lFun r₀ - Real.arctan r₀)).monotoneOn hr₀.le (hr₀.le.trans hr) hr

/-- Bijective correspondence `(0, ∞) ↔ (-π / 2, 0)` given by `r₀ ↦ lFun r₀ - Real.arctan r₀` in
`\label{lem:rational_trig_eqaution}`. -/
theorem lemma4_part2_bij :
    Set.BijOn (fun r₀ ↦ lFun r₀ - Real.arctan r₀) (Ioi 0) (Ioo (-(Real.pi / 2)) 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r₀ hr₀
    have h0 : auxPhi 0 0 < auxPhi 0 r₀ := strictMonoOn_auxPhi 0 le_rfl (le_of_lt hr₀) hr₀
    have hlim := auxPhi_lt_limit (β := 0) (le_of_lt hr₀)
    have hval : auxPhi 0 r₀ = Real.arctan r₀ - lFun r₀ := by
      simp [auxPhi_apply, rFun_apply]
    rw [auxPhi_zero] at h0
    rw [hval] at h0 hlim
    rw [mem_Ioo]
    constructor <;> linarith
  · intro r₁ hr₁ r₂ hr₂ heq
    dsimp only at heq
    have hneg : auxPhi 0 r₁ = auxPhi 0 r₂ := by
      have h1 : auxPhi 0 r₁ = -(lFun r₁ - Real.arctan r₁) := by
        simp [auxPhi_apply, rFun_apply]
      have h2 : auxPhi 0 r₂ = -(lFun r₂ - Real.arctan r₂) := by
        simp [auxPhi_apply, rFun_apply]
      rw [h1, h2, heq]
    exact (strictMonoOn_auxPhi 0).injOn (le_of_lt hr₁) (le_of_lt hr₂) hneg
  · intro β hβ
    obtain ⟨r₀, hr₀, hsub⟩ := (lemma4_part2_iff β).mpr hβ
    have hr₀_mem : r₀ ∈ sublevelSet β := by rw [hsub]; exact Set.self_mem_Ici
    rw [mem_sublevelSet_iff_auxPhi] at hr₀_mem
    have hzero : auxPhi β r₀ = 0 := by
      by_contra hne
      have hpos : 0 < auxPhi β r₀ := lt_of_le_of_ne hr₀_mem.2 (Ne.symm hne)
      have hcont : ContinuousAt (auxPhi β) r₀ := (continuous_auxPhi β).continuousAt
      obtain ⟨δ, hδ, hball⟩ :=
        Metric.eventually_nhds_iff.mp (hcont.eventually (eventually_gt_nhds hpos))
      set r' := max (r₀ / 2) (r₀ - δ / 2)
      have hr'_nonneg : 0 ≤ r' := le_max_of_le_left (by positivity)
      have hr'_lt : r' < r₀ := max_lt (by linarith) (by linarith)
      have hr'_dist : dist r' r₀ < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr'_lt), neg_sub]
        have : r₀ - δ / 2 ≤ r' := le_max_right _ _
        linarith
      have hr'_mem : r' ∈ sublevelSet β := by
        rw [mem_sublevelSet_iff_auxPhi]
        exact ⟨hr'_nonneg, (hball hr'_dist).le⟩
      rw [hsub, mem_Ici] at hr'_mem
      linarith
    refine ⟨r₀, hr₀, ?_⟩
    rw [auxPhi_apply, rFun_apply] at hzero
    linarith

/-- Third case of `\label{lem:rational_trig_eqaution}`:
`sublevelSet β = ∅ ↔ β ≤ -(Real.pi / 2)`. -/
theorem lemma4_part3 (β : ℝ) : sublevelSet β = ∅ ↔ β ≤ -(Real.pi / 2) := by
  constructor
  · intro hempty
    by_contra hgt
    push Not at hgt
    rcases le_or_gt 0 β with hnonneg | hneg
    · have hIci := (lemma4_part1 β).mpr hnonneg
      rw [hempty] at hIci
      exact (Set.nonempty_Ici (a := (0 : ℝ))).ne_empty hIci.symm
    · obtain ⟨r₀, _, hIci⟩ := (lemma4_part2_iff β).mpr ⟨hgt, hneg⟩
      rw [hempty] at hIci
      exact (Set.nonempty_Ici (a := r₀)).ne_empty hIci.symm
  · intro hβ
    ext r
    simp only [mem_empty_iff_false, iff_false, mem_sublevelSet_iff_auxPhi, not_and, not_le]
    intro hr
    linarith [auxPhi_lt_limit (β := β) hr]

/-- Uniqueness criterion (`\label{cor:rational_trig_eqaution_number_of_solutions}`):
`L(r) = R(r)` has a unique solution on `[0, ∞)` if and only if `β ∈ (-π / 2, 0]`. -/
theorem corollary5_unique_solution (β : ℝ) :
    (∃! r : ℝ, 0 ≤ r ∧ lFun r = rFun β r) ↔ β ∈ Ioc (-(Real.pi / 2)) 0 := by
  have heq : ∀ r : ℝ, (0 ≤ r ∧ lFun r = rFun β r) ↔ (0 ≤ r ∧ auxPhi β r = 0) := by
    intro r
    rw [auxPhi_apply, sub_eq_zero, eq_comm]
  simp_rw [heq]
  constructor
  · rintro ⟨r, ⟨hr, hr_eq⟩, _⟩
    have hlt : auxPhi β r < β + Real.pi / 2 := auxPhi_lt_limit hr
    have h1 : -(Real.pi / 2) < β := by linarith
    have h2 : β ≤ 0 := by
      calc
        β = auxPhi β 0 := (auxPhi_zero β).symm
        _ ≤ auxPhi β r := (strictMonoOn_auxPhi β).monotoneOn le_rfl hr hr
        _ = 0 := hr_eq
    exact ⟨h1, h2⟩
  · intro hβ
    rcases eq_or_lt_of_le hβ.2 with rfl | hlt
    · refine ⟨0, ⟨le_rfl, auxPhi_zero 0⟩, ?_⟩
      rintro r ⟨hr, hr_eq⟩
      by_contra hne
      have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hne)
      have hgt := strictMonoOn_auxPhi 0 le_rfl hr hrpos
      rw [auxPhi_zero, hr_eq] at hgt
      exact lt_irrefl (0 : ℝ) hgt
    · obtain ⟨r₀, hr₀_pos, hsub⟩ := (lemma4_part2_iff β).mpr ⟨hβ.1, hlt⟩
      have hr₀_eq : auxPhi β r₀ = 0 := by
        have hmem : r₀ ∈ sublevelSet β := by rw [hsub]; exact Set.self_mem_Ici
        rw [mem_sublevelSet_iff_auxPhi] at hmem
        by_contra hne
        have hpos : 0 < auxPhi β r₀ := lt_of_le_of_ne hmem.2 (Ne.symm hne)
        obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
          ((continuous_auxPhi β).continuousAt.eventually (eventually_gt_nhds hpos))
        set r' := max (r₀ / 2) (r₀ - δ / 2)
        have hr'_nonneg : 0 ≤ r' := le_max_of_le_left (by positivity)
        have hr'_lt : r' < r₀ := max_lt (by linarith) (by linarith)
        have hr'_dist : dist r' r₀ < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr'_lt), neg_sub]
          have : r₀ - δ / 2 ≤ r' := le_max_right _ _
          linarith
        have hr'_mem : r' ∈ sublevelSet β := by
          rw [mem_sublevelSet_iff_auxPhi]
          exact ⟨hr'_nonneg, (hball hr'_dist).le⟩
        rw [hsub, mem_Ici] at hr'_mem
        linarith
      refine ⟨r₀, ⟨hr₀_pos.le, hr₀_eq⟩, ?_⟩
      rintro r ⟨hr, hr_eq⟩
      exact (strictMonoOn_auxPhi β).injOn hr hr₀_pos.le (hr_eq.trans hr₀_eq.symm)

end AuxTrigAnalysis

/-! ### 3. Argument, Conjugation, and Closure Geometry of `stabilityRegion` -/

section ArgumentAndClosure

/-- For `η ≠ 0`, `|η.arg| = Real.arccos (η.re / ‖η‖)`. -/
theorem abs_arg_eq_arccos {η : ℂ} (hη : η ≠ 0) :
    |η.arg| = Real.arccos (η.re / ‖η‖) := by
  have hle : |η.arg| ≤ Real.pi := Complex.abs_arg_le_pi η
  have hcos : Real.cos |η.arg| = η.re / ‖η‖ := by
    rw [Real.cos_abs, Complex.cos_arg hη]
  rw [← hcos, Real.arccos_cos (abs_nonneg _) hle]

/-- Conjugation preserves `|η.arg|`. -/
theorem abs_arg_conj (η : ℂ) : |(starRingEnd ℂ η).arg| = |η.arg| := by
  rw [Complex.arg_conj]
  split_ifs with h
  · simp [h]
  · simp

/-- Nonnegativity of `|η.arg|`. -/
theorem abs_arg_nonneg (η : ℂ) : 0 ≤ |η.arg| :=
  abs_nonneg _

/-- Upper bound `|η.arg| ≤ π`. -/
theorem abs_arg_le_pi (η : ℂ) : |η.arg| ≤ Real.pi :=
  Complex.abs_arg_le_pi η

/-- Characterization of `|η.arg| = π`. -/
theorem abs_arg_eq_pi_iff (η : ℂ) : |η.arg| = Real.pi ↔ η.re < 0 ∧ η.im = 0 := by
  constructor
  · intro h
    rw [abs_eq Real.pi_pos.le] at h
    rcases h with hpi | hneg
    · exact Complex.arg_eq_pi_iff.mp hpi
    · exact absurd hneg (Complex.neg_pi_lt_arg η).ne'
  · intro h
    rw [Complex.arg_eq_pi_iff.mpr h, abs_of_pos Real.pi_pos]

/-- Characterization of `|η.arg| = 0`. -/
theorem abs_arg_eq_zero_iff (η : ℂ) : |η.arg| = 0 ↔ 0 ≤ η.re ∧ η.im = 0 := by
  rw [abs_eq_zero, Complex.arg_eq_zero_iff]

/-- Continuity of `η ↦ |η.arg|` away from `0`. -/
theorem continuousOn_abs_arg : ContinuousOn (fun η : ℂ ↦ |η.arg|) {η : ℂ | η ≠ 0} := by
  have hEq : Set.EqOn (fun η : ℂ ↦ |η.arg|) (fun η : ℂ ↦ Real.arccos (η.re / ‖η‖))
      {η : ℂ | η ≠ 0} :=
    fun η hη ↦ abs_arg_eq_arccos hη
  refine ContinuousOn.congr ?_ hEq
  intro η hη
  refine ContinuousAt.continuousWithinAt ?_
  exact Real.continuous_arccos.continuousAt.comp
    (Complex.continuous_re.continuousAt.div continuous_norm.continuousAt (norm_ne_zero_iff.mpr hη))

/-- Conjugation symmetry of `lambdaNeg τ a`. -/
theorem conj_mem_lambdaNeg_iff (τ a : ℝ) (η : ℂ) :
    starRingEnd ℂ η ∈ lambdaNeg τ a ↔ η ∈ lambdaNeg τ a := by
  simp only [mem_lambdaNeg_iff, Complex.norm_conj, Complex.conj_re, abs_arg_conj]

/-- Conjugation symmetry of `lambdaZero τ`. -/
theorem conj_mem_lambdaZero_iff (τ : ℝ) (η : ℂ) :
    starRingEnd ℂ η ∈ lambdaZero τ ↔ η ∈ lambdaZero τ := by
  simp only [mem_lambdaZero_iff, map_ne_zero, Complex.conj_re, Complex.norm_conj, abs_arg_conj]

/-- Conjugation symmetry of `lambdaPos τ a`. -/
theorem conj_mem_lambdaPos_iff (τ a : ℝ) (η : ℂ) :
    starRingEnd ℂ η ∈ lambdaPos τ a ↔ η ∈ lambdaPos τ a := by
  simp only [mem_lambdaPos_iff, Complex.conj_re, Complex.norm_conj, abs_arg_conj]

/-- Conjugation symmetry of `stabilityRegion τ a`. -/
theorem conj_mem_stabilityRegion_iff (τ a : ℝ) (η : ℂ) :
    starRingEnd ℂ η ∈ stabilityRegion τ a ↔ η ∈ stabilityRegion τ a := by
  rw [stabilityRegion_def]
  split_ifs
  · exact conj_mem_lambdaNeg_iff τ a η
  · exact conj_mem_lambdaZero_iff τ η
  · exact conj_mem_lambdaPos_iff τ a η
  · simp

private theorem conj_mem_closure_of_conj_iff {S : Set ℂ}
    (hS : ∀ ζ : ℂ, starRingEnd ℂ ζ ∈ S ↔ ζ ∈ S) (η : ℂ) :
    starRingEnd ℂ η ∈ closure S ↔ η ∈ closure S := by
  have himp : ∀ w : ℂ, w ∈ closure S → starRingEnd ℂ w ∈ closure S := by
    intro w hw
    rw [Metric.mem_closure_iff] at hw ⊢
    intro ε hε
    obtain ⟨ζ, hζS, hζd⟩ := hw ε hε
    refine ⟨starRingEnd ℂ ζ, (hS ζ).mpr hζS, ?_⟩
    rw [dist_eq_norm, ← map_sub, Complex.norm_conj]
    simpa [dist_eq_norm] using hζd
  refine ⟨fun h ↦ ?_, himp η⟩
  simpa [Complex.conj_conj] using himp (starRingEnd ℂ η) h

/-- Conjugation symmetry of `closure (stabilityRegion τ a)`. -/
theorem conj_mem_closure_stabilityRegion_iff (τ a : ℝ) (η : ℂ) :
    starRingEnd ℂ η ∈ closure (stabilityRegion τ a) ↔ η ∈ closure (stabilityRegion τ a) :=
  conj_mem_closure_of_conj_iff (conj_mem_stabilityRegion_iff τ a) η

private theorem continuous_deltaGammaPosNeg (τ a : ℝ) : Continuous (deltaGammaPosNeg τ a) := by
  have hfn : deltaGammaPosNeg τ a = fun w ↦ argFunNeg τ a (Real.sqrt (w ^ 2 - a ^ 2)) := by
    funext w; simp [deltaGammaPosNeg_apply]
  rw [hfn]
  exact (continuous_argFunNeg τ a).comp (Real.continuous_sqrt.comp (by fun_prop))

private theorem continuous_deltaGammaPosPos (τ a : ℝ) : Continuous (deltaGammaPosPos τ a) := by
  have hfn : deltaGammaPosPos τ a = fun w ↦ deltaGammaPosNeg τ a w + Real.pi := by
    funext w; simp [deltaGammaPosPos_apply, deltaGammaPosNeg_apply]
  rw [hfn]
  exact (continuous_deltaGammaPosNeg τ a).add continuous_const

private theorem mem_closure_of_mul_Ioo_lt_one {S : Set ℂ} {c : ℝ} (hc : c < 1) {η : ℂ}
    (hmem : ∀ t ∈ Ioo c 1, (t : ℂ) * η ∈ S) : η ∈ closure S := by
  have htend : Tendsto (fun t : ℝ ↦ (t : ℂ) * η) (𝓝[<] 1) (𝓝 η) := by
    have hc_cont : Continuous (fun t : ℝ ↦ (t : ℂ) * η) :=
      Complex.continuous_ofReal.mul continuous_const
    simpa using (hc_cont.tendsto 1).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t : ℝ in 𝓝[<] 1, (t : ℂ) * η ∈ S := by
    filter_upwards [Ioo_mem_nhdsLT hc] with t ht
    exact hmem t ht
  exact mem_closure_of_tendsto htend hev

private theorem mem_closure_of_neg_Ioo_gt {S : Set ℂ} {a b : ℝ} (hab : a < b)
    (hmem : ∀ t ∈ Ioo a b, (-t : ℂ) ∈ S) : (-a : ℂ) ∈ closure S := by
  have htend : Tendsto (fun t : ℝ ↦ (-t : ℂ)) (𝓝[>] a) (𝓝 (-a : ℂ)) := by
    have hc_cont : Continuous (fun t : ℝ ↦ (-t : ℂ)) := Complex.continuous_ofReal.neg
    simpa using (hc_cont.tendsto a).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t : ℝ in 𝓝[>] a, (-t : ℂ) ∈ S := by
    filter_upwards [Ioo_mem_nhdsGT hab] with t ht
    exact hmem t ht
  exact mem_closure_of_tendsto htend hev

private theorem mem_closure_of_neg_Ioo_lt {S : Set ℂ} {a b : ℝ} (hab : a < b)
    (hmem : ∀ t ∈ Ioo a b, (-t : ℂ) ∈ S) : (-b : ℂ) ∈ closure S := by
  have htend : Tendsto (fun t : ℝ ↦ (-t : ℂ)) (𝓝[<] b) (𝓝 (-b : ℂ)) := by
    have hc_cont : Continuous (fun t : ℝ ↦ (-t : ℂ)) := Complex.continuous_ofReal.neg
    simpa using (hc_cont.tendsto b).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t : ℝ in 𝓝[<] b, (-t : ℂ) ∈ S := by
    filter_upwards [Ioo_mem_nhdsLT hab] with t ht
    exact hmem t ht
  exact mem_closure_of_tendsto htend hev

private theorem strictMonoOn_deltaGammaPosNeg {τ a : ℝ} (hτ : 0 < τ) (ha : a < 0) :
    StrictMonoOn (deltaGammaPosNeg τ a) (Ici |a|) := by
  intro w₁ hw₁ w₂ hw₂ hlt
  rw [deltaGammaPosNeg_apply, deltaGammaPosNeg_apply]
  refine strictMono_argFunNeg_of_neg hτ ha ?_
  have hsq : w₁ ^ 2 < w₂ ^ 2 := sq_lt_sq' (by linarith [abs_nonneg a, hw₁.out]) hlt
  have hsub_nonneg : 0 ≤ w₁ ^ 2 - a ^ 2 := by
    have : a ^ 2 ≤ w₁ ^ 2 := by
      have : |a| ^ 2 ≤ w₁ ^ 2 := sq_le_sq' (by linarith [abs_nonneg a, hw₁.out]) hw₁
      simpa [sq_abs] using this
    linarith
  exact Real.sqrt_lt_sqrt hsub_nonneg (by linarith)

private theorem abs_arg_of_re_eq_neg_a_neg {a : ℝ} (ha : a < 0) {η : ℂ}
    (hnorm : |a| < ‖η‖) (hre : η.re + a = 0) :
    |η.arg| = Real.arctan (-(1 / a) * Real.sqrt (‖η‖ ^ 2 - a ^ 2)) := by
  have hη : η ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    linarith [abs_nonneg a]
  have hre_eq : η.re = -a := by linarith
  have hsub_pos : 0 < ‖η‖ ^ 2 - a ^ 2 := by
    have hsq : a ^ 2 < ‖η‖ ^ 2 := by
      have : |a| ^ 2 < ‖η‖ ^ 2 := sq_lt_sq' (by linarith [abs_nonneg a]) hnorm
      simpa [sq_abs] using this
    linarith
  have hs_pos : 0 < Real.sqrt (‖η‖ ^ 2 - a ^ 2) := Real.sqrt_pos.mpr hsub_pos
  set x := -(1 / a) * Real.sqrt (‖η‖ ^ 2 - a ^ 2)
  have hx_pos : 0 < x := mul_pos (neg_pos.mpr (one_div_neg.mpr ha)) hs_pos
  rw [abs_arg_eq_arccos hη, Real.arctan_eq_arccos hx_pos.le]
  congr 1
  have hsq_eq : 1 + x ^ 2 = (‖η‖ / (-a)) ^ 2 := by
    dsimp [x]
    rw [mul_pow, Real.sq_sqrt hsub_pos.le]
    have ha_ne : a ≠ 0 := ha.ne
    field_simp [ha_ne]
    ring
  rw [hsq_eq, Real.sqrt_sq (div_nonneg (norm_nonneg _) (by linarith)), inv_div, hre_eq]

/-- Exact closed-form characterization of `closure (lambdaNeg τ a)` for `τ > 0` and `a < 0`. -/
theorem mem_closure_lambdaNeg_iff {τ a : ℝ} (hτ : 0 < τ) (ha : a < 0) (η : ℂ) :
    η ∈ closure (lambdaNeg τ a) ↔
      ‖η‖ ≤ |a| ∨
        (|a| ≤ ‖η‖ ∧ η.re + a ≤ 0 ∧ ‖η‖ ≤ etaPiNormNeg τ a ∧
          deltaGammaPosNeg τ a ‖η‖ ≤ |η.arg|) := by
  set K : Set ℂ := {ζ : ℂ | ‖ζ‖ ≤ |a| ∨
    (|a| ≤ ‖ζ‖ ∧ ζ.re + a ≤ 0 ∧ ‖ζ‖ ≤ etaPiNormNeg τ a ∧
      deltaGammaPosNeg τ a ‖ζ‖ ≤ |ζ.arg|)}
  constructor
  · intro hη
    have hsub : lambdaNeg τ a ⊆ K := by
      intro ζ hζ
      rw [mem_lambdaNeg_iff] at hζ
      rcases hζ with ⟨hnorm, hre, hpi, hdelta⟩ | hball
      · exact Or.inr ⟨hnorm, hre.le, hpi.le, hdelta.le⟩
      · exact Or.inl hball.le
    have hclosed : IsClosed K := by
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro ζ hζ
      simp only [K, mem_compl_iff, mem_ofPred_eq, not_or, not_le, not_and] at hζ
      rcases hζ with ⟨hnorm, hrest⟩
      have hζ0 : ζ ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hnorm
        linarith [abs_nonneg a]
      have h1 : ∀ᶠ w in 𝓝 ζ, |a| < ‖w‖ :=
        continuous_norm.continuousAt.eventually (eventually_gt_nhds hnorm)
      have h2 : ∀ᶠ w in 𝓝 ζ, 0 < w.re + a ∨ etaPiNormNeg τ a < ‖w‖ ∨
          |w.arg| < deltaGammaPosNeg τ a ‖w‖ := by
        rcases lt_or_ge 0 (ζ.re + a) with hre | hre
        · have hev : ∀ᶠ w in 𝓝 ζ, 0 < w.re + a :=
            (Complex.continuous_re.add continuous_const).continuousAt.eventually
              (eventually_gt_nhds hre)
          exact hev.mono fun _ hw ↦ Or.inl hw
        · rcases lt_or_ge (etaPiNormNeg τ a) ‖ζ‖ with hpi | hpi
          · have hev : ∀ᶠ w in 𝓝 ζ, etaPiNormNeg τ a < ‖w‖ :=
              continuous_norm.continuousAt.eventually (eventually_gt_nhds hpi)
            exact hev.mono fun _ hw ↦ Or.inr (Or.inl hw)
          · have hdelta : |ζ.arg| < deltaGammaPosNeg τ a ‖ζ‖ :=
              hrest hnorm.le hre hpi
            have hc_arg : ContinuousAt (fun w : ℂ ↦ |w.arg|) ζ :=
              continuousOn_abs_arg.continuousAt (isOpen_ne.mem_nhds hζ0)
            have hc_dg : ContinuousAt (fun w : ℂ ↦ deltaGammaPosNeg τ a ‖w‖) ζ :=
              ((continuous_deltaGammaPosNeg τ a).comp continuous_norm).continuousAt
            have hdiff : 0 < deltaGammaPosNeg τ a ‖ζ‖ - |ζ.arg| := sub_pos.mpr hdelta
            have hev : ∀ᶠ w in 𝓝 ζ, 0 < deltaGammaPosNeg τ a ‖w‖ - |w.arg| :=
              (hc_dg.sub hc_arg).eventually (eventually_gt_nhds hdiff)
            exact hev.mono fun _ hw ↦ Or.inr (Or.inr (sub_pos.mp hw))
      filter_upwards [h1, h2] with w hw1 hw2
      simp only [K, mem_compl_iff, mem_ofPred_eq, not_or, not_le, not_and]
      refine ⟨hw1, fun _ hwre hwpi ↦ ?_⟩
      rcases hw2 with hbad | hbad | hbad
      · exact absurd hbad (not_lt.mpr hwre)
      · exact absurd hbad (not_lt.mpr hwpi)
      · exact hbad
    exact closure_minimal hsub hclosed hη
  · intro hη
    rcases hη with hle | ⟨hge, hre, hpi, hdelta⟩
    · rcases eq_or_lt_of_le hle with heq | hlt
      · have h0lt : (0 : ℝ) < |a| := abs_pos.mpr ha.ne
        refine mem_closure_of_mul_Ioo_lt_one zero_lt_one fun t ht ↦ ?_
        rw [mem_lambdaNeg_iff]
        refine Or.inr ?_
        rw [norm_mul, Complex.norm_of_nonneg ht.1.le, heq]
        nlinarith [ht.2, h0lt]
      · exact subset_closure (by rw [mem_lambdaNeg_iff]; exact Or.inr hlt)
    · rcases eq_or_lt_of_le hge with heq | hlt
      · have h0lt : (0 : ℝ) < |a| := abs_pos.mpr ha.ne
        refine mem_closure_of_mul_Ioo_lt_one zero_lt_one fun t ht ↦ ?_
        rw [mem_lambdaNeg_iff]
        refine Or.inr ?_
        rw [norm_mul, Complex.norm_of_nonneg ht.1.le, ← heq]
        nlinarith [ht.2, h0lt]
      · have hre_lt : η.re + a < 0 := by
          rcases eq_or_lt_of_le hre with heq | hstrict
          · have harg_eq := abs_arg_of_re_eq_neg_a_neg ha hlt heq
            have hs_pos : 0 < Real.sqrt (‖η‖ ^ 2 - a ^ 2) := by
              refine Real.sqrt_pos.mpr ?_
              have : a ^ 2 < ‖η‖ ^ 2 := by
                have h2 : |a| ^ 2 < ‖η‖ ^ 2 := sq_lt_sq' (by linarith [abs_nonneg a]) hlt
                simpa [sq_abs] using h2
              linarith
            rw [deltaGammaPosNeg_apply, argFunNeg_apply, ← harg_eq] at hdelta
            linarith [mul_pos hτ hs_pos]
          · exact hstrict
        set c := |a| / ‖η‖
        have hc_pos : 0 < c := div_pos (abs_pos.mpr ha.ne) (lt_of_le_of_lt (abs_nonneg a) hlt)
        have hc_lt : c < 1 := (div_lt_one (lt_of_le_of_lt (abs_nonneg a) hlt)).mpr hlt
        refine mem_closure_of_mul_Ioo_lt_one hc_lt fun t ht ↦ ?_
        have ht_pos : 0 < t := hc_pos.trans ht.1
        have hnorm_t : ‖(t : ℂ) * η‖ = t * ‖η‖ := by
          rw [norm_mul, Complex.norm_of_nonneg ht_pos.le]
        have hnorm_ge : |a| ≤ ‖(t : ℂ) * η‖ := by
          rw [hnorm_t]
          have := mul_le_mul_of_nonneg_right ht.1.le (lt_of_le_of_lt (abs_nonneg a) hlt).le
          simpa [c, div_mul_cancel₀ _ (lt_of_le_of_lt (abs_nonneg a) hlt).ne'] using this
        have hnorm_lt : ‖(t : ℂ) * η‖ < ‖η‖ := by
          rw [hnorm_t]
          exact mul_lt_of_lt_one_left (lt_of_le_of_lt (abs_nonneg a) hlt) ht.2
        have hre_t : ((t : ℂ) * η).re + a < 0 := by
          rw [Complex.re_ofReal_mul]
          rcases le_or_gt η.re 0 with hnonpos | hpos
          · have : t * η.re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hnonpos
            linarith
          · nlinarith [ht.2]
        have harg_t : |((t : ℂ) * η).arg| = |η.arg| := by
          rw [Complex.arg_real_mul η ht_pos]
        have hdelta_t : deltaGammaPosNeg τ a ‖(t : ℂ) * η‖ < |((t : ℂ) * η).arg| := by
          rw [harg_t]
          exact lt_of_lt_of_le
            (strictMonoOn_deltaGammaPosNeg hτ ha hnorm_ge hlt.le hnorm_lt) hdelta
        rw [mem_lambdaNeg_iff]
        exact Or.inl ⟨hnorm_ge, hre_t, lt_of_lt_of_le hnorm_lt hpi, hdelta_t⟩

/-- Exact closed-form characterization of `closure (lambdaZero τ)` for `τ > 0`. -/
theorem mem_closure_lambdaZero_iff {τ : ℝ} (hτ : 0 < τ) (η : ℂ) :
    η ∈ closure (lambdaZero τ) ↔
      η = 0 ∨
        (η ≠ 0 ∧ η.re ≤ 0 ∧ ‖η‖ ≤ Real.pi / (2 * τ) ∧
          τ * ‖η‖ + Real.pi / 2 ≤ |η.arg|) := by
  set K : Set ℂ := {ζ : ℂ | ζ = 0 ∨
    (ζ ≠ 0 ∧ ζ.re ≤ 0 ∧ ‖ζ‖ ≤ Real.pi / (2 * τ) ∧
      τ * ‖ζ‖ + Real.pi / 2 ≤ |ζ.arg|)}
  constructor
  · intro hη
    have hsub : lambdaZero τ ⊆ K := by
      intro ζ hζ
      rw [mem_lambdaZero_iff] at hζ
      exact Or.inr ⟨hζ.1, hζ.2.1.le, hζ.2.2.1.le, hζ.2.2.2.le⟩
    have hclosed : IsClosed K := by
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro ζ hζ
      simp only [K, mem_compl_iff, mem_ofPred_eq, not_or, not_and, not_le] at hζ
      rcases hζ with ⟨hζ0, hrest⟩
      have h1 : ∀ᶠ w in 𝓝 ζ, w ≠ 0 := isOpen_ne.eventually_mem hζ0
      have h2 : ∀ᶠ w in 𝓝 ζ, 0 < w.re ∨ Real.pi / (2 * τ) < ‖w‖ ∨
          |w.arg| < τ * ‖w‖ + Real.pi / 2 := by
        rcases lt_or_ge 0 ζ.re with hre | hre
        · have hev : ∀ᶠ w in 𝓝 ζ, 0 < w.re :=
            Complex.continuous_re.continuousAt.eventually (eventually_gt_nhds hre)
          exact hev.mono fun _ hw ↦ Or.inl hw
        · rcases lt_or_ge (Real.pi / (2 * τ)) ‖ζ‖ with hpi | hpi
          · have hev : ∀ᶠ w in 𝓝 ζ, Real.pi / (2 * τ) < ‖w‖ :=
              continuous_norm.continuousAt.eventually (eventually_gt_nhds hpi)
            exact hev.mono fun _ hw ↦ Or.inr (Or.inl hw)
          · have hdelta : |ζ.arg| < τ * ‖ζ‖ + Real.pi / 2 :=
              hrest hζ0 hre hpi
            have hc_arg : ContinuousAt (fun w : ℂ ↦ |w.arg|) ζ :=
              continuousOn_abs_arg.continuousAt (isOpen_ne.mem_nhds hζ0)
            have hc_rhs : ContinuousAt (fun w : ℂ ↦ τ * ‖w‖ + Real.pi / 2) ζ :=
              ((continuous_const.mul continuous_norm).add continuous_const).continuousAt
            have hdiff : 0 < τ * ‖ζ‖ + Real.pi / 2 - |ζ.arg| := sub_pos.mpr hdelta
            have hev : ∀ᶠ w in 𝓝 ζ, 0 < τ * ‖w‖ + Real.pi / 2 - |w.arg| :=
              (hc_rhs.sub hc_arg).eventually (eventually_gt_nhds hdiff)
            exact hev.mono fun _ hw ↦ Or.inr (Or.inr (sub_pos.mp hw))
      filter_upwards [h1, h2] with w hw1 hw2
      simp only [K, mem_compl_iff, mem_ofPred_eq, not_or, not_and, not_le]
      refine ⟨hw1, fun _ hwre hwpi ↦ ?_⟩
      rcases hw2 with hbad | hbad | hbad
      · exact absurd hbad (not_lt.mpr hwre)
      · exact absurd hbad (not_lt.mpr hwpi)
      · exact hbad
    exact closure_minimal hsub hclosed hη
  · intro hη
    rcases hη with rfl | ⟨hη0, hre, hpi, hdelta⟩
    · have hpos : (0 : ℝ) < Real.pi / (2 * τ) := div_pos Real.pi_pos (by positivity)
      simpa using mem_closure_of_neg_Ioo_gt hpos fun t ht ↦ by
        rw [mem_lambdaZero_iff]
        have hre_neg : (-t : ℂ).re < 0 := by
          rw [Complex.neg_re, Complex.ofReal_re, neg_lt_zero]
          exact ht.1
        have hne : (-t : ℂ) ≠ 0 := by
          intro h0
          rw [h0] at hre_neg
          simp at hre_neg
        have hnorm : ‖(-t : ℂ)‖ = t := by
          rw [norm_neg, Complex.norm_of_nonneg ht.1.le]
        have harg : |(-t : ℂ).arg| = Real.pi := by
          rw [abs_arg_eq_pi_iff]
          exact ⟨by simpa using hre_neg, by simp⟩
        refine ⟨hne, hre_neg, by rw [hnorm]; exact ht.2, ?_⟩
        rw [hnorm, harg]
        have hmul : τ * t < Real.pi / 2 := by
          calc
            τ * t < τ * (Real.pi / (2 * τ)) := mul_lt_mul_of_pos_left ht.2 hτ
            _ = Real.pi / 2 := by field_simp [hτ.ne']
        linarith
    · have hre_lt : η.re < 0 := by
        have hpi2 : Real.pi / 2 < |η.arg| := by
          have : 0 < τ * ‖η‖ := mul_pos hτ (norm_pos_iff.mpr hη0)
          linarith
        by_contra hge
        push Not at hge
        have harg_le := Complex.abs_arg_le_pi_div_two_iff.mpr hge
        linarith
      refine mem_closure_of_mul_Ioo_lt_one zero_lt_one fun t ht ↦ ?_
      have ht_pos : 0 < t := ht.1
      rw [mem_lambdaZero_iff]
      refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr ht_pos.ne') hη0, ?_, ?_, ?_⟩
      · rw [Complex.re_ofReal_mul]
        exact mul_neg_of_pos_of_neg ht_pos hre_lt
      · rw [norm_mul, Complex.norm_of_nonneg ht_pos.le]
        have hnorm_lt : t * ‖η‖ < ‖η‖ := mul_lt_of_lt_one_left (norm_pos_iff.mpr hη0) ht.2
        exact lt_of_lt_of_le hnorm_lt hpi
      · rw [norm_mul, Complex.norm_of_nonneg ht_pos.le, Complex.arg_real_mul η ht_pos]
        have hnorm_lt : t * ‖η‖ < ‖η‖ := mul_lt_of_lt_one_left (norm_pos_iff.mpr hη0) ht.2
        linarith [mul_lt_mul_of_pos_left hnorm_lt hτ]

private theorem deltaGammaPosPos_lt_pi_of_mem_Ioo {τ a t : ℝ}
    (hτ : 0 < τ) (ha : 0 < a) (hat : a < 1 / τ)
    (ht1 : a < t) (ht2 : t < etaPiNormPos τ a) :
    deltaGammaPosPos τ a t < Real.pi := by
  obtain ⟨hsPi_pos, hsPi_eq⟩ := sPiPos_spec hτ ha hat
  obtain ⟨hanti, hmono⟩ := argFunNeg_strictAnti_strictMono_of_pos hτ ha hat
  set sₘ := Real.sqrt (a / τ - a ^ 2)
  have h0 : argFunNeg τ a 0 = 0 := by simp [argFunNeg_apply]
  have hsₘ_lt_sPi : sₘ < sPiPos τ a := by
    by_contra hle
    push Not at hle
    have hneg := hanti ⟨le_rfl, Real.sqrt_nonneg _⟩ ⟨hsPi_pos.le, hle⟩ hsPi_pos
    linarith
  have hpi_def : etaPiNormPos τ a = Real.sqrt (sPiPos τ a ^ 2 + a ^ 2) := by
    rw [etaPiNormPos_def]
    split_ifs
    rfl
  have hs_pos : 0 < Real.sqrt (t ^ 2 - a ^ 2) := by
    refine Real.sqrt_pos.mpr ?_
    nlinarith
  have hs_lt_sPi : Real.sqrt (t ^ 2 - a ^ 2) < sPiPos τ a := by
    have hsq_lt : t ^ 2 < etaPiNormPos τ a ^ 2 := sq_lt_sq' (by linarith) ht2
    rw [hpi_def, Real.sq_sqrt (by positivity)] at hsq_lt
    rw [← Real.sqrt_sq hsPi_pos.le]
    exact Real.sqrt_lt_sqrt (by nlinarith) (by linarith)
  have hneg : argFunNeg τ a (Real.sqrt (t ^ 2 - a ^ 2)) < 0 := by
    rcases le_or_gt (Real.sqrt (t ^ 2 - a ^ 2)) sₘ with hle | hgt
    · rw [← h0]
      exact hanti ⟨le_rfl, Real.sqrt_nonneg _⟩ ⟨hs_pos.le, hle⟩ hs_pos
    · rw [← hsPi_eq]
      exact hmono hgt.le hsₘ_lt_sPi.le hs_lt_sPi
  rw [deltaGammaPosPos_apply]
  linarith

/-- Exact closed-form characterization of `closure (lambdaPos τ a)` for `τ > 0` and
`0 < a < 1 / τ`. -/
theorem mem_closure_lambdaPos_iff {τ a : ℝ} (hτ : 0 < τ) (ha : 0 < a) (hat : a < 1 / τ) (η : ℂ) :
    η ∈ closure (lambdaPos τ a) ↔
      η.re + a ≤ 0 ∧ ‖η‖ ≤ etaPiNormPos τ a ∧ deltaGammaPosPos τ a ‖η‖ ≤ |η.arg| := by
  set K : Set ℂ := {ζ : ℂ | ζ.re + a ≤ 0 ∧ ‖ζ‖ ≤ etaPiNormPos τ a ∧
    deltaGammaPosPos τ a ‖ζ‖ ≤ |ζ.arg|}
  constructor
  · intro hη
    have hsub : lambdaPos τ a ⊆ K := by
      intro ζ hζ
      rw [mem_lambdaPos_iff] at hζ
      exact ⟨hζ.1.le, hζ.2.1.le, hζ.2.2.le⟩
    have hclosed : IsClosed K := by
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro ζ hζ
      simp only [K, mem_compl_iff, mem_ofPred_eq, not_and, not_le] at hζ
      have hev : ∀ᶠ w in 𝓝 ζ, 0 < w.re + a ∨ etaPiNormPos τ a < ‖w‖ ∨
          |w.arg| < deltaGammaPosPos τ a ‖w‖ := by
        rcases lt_or_ge 0 (ζ.re + a) with hre | hre
        · have h1 : ∀ᶠ w in 𝓝 ζ, 0 < w.re + a :=
            (Complex.continuous_re.add continuous_const).continuousAt.eventually
              (eventually_gt_nhds hre)
          exact h1.mono fun _ hw ↦ Or.inl hw
        · rcases lt_or_ge (etaPiNormPos τ a) ‖ζ‖ with hpi | hpi
          · have h1 : ∀ᶠ w in 𝓝 ζ, etaPiNormPos τ a < ‖w‖ :=
              continuous_norm.continuousAt.eventually (eventually_gt_nhds hpi)
            exact h1.mono fun _ hw ↦ Or.inr (Or.inl hw)
          · have hdelta : |ζ.arg| < deltaGammaPosPos τ a ‖ζ‖ := hζ hre hpi
            have hζ0 : ζ ≠ 0 := by
              intro h0
              rw [h0, Complex.zero_re, zero_add] at hre
              linarith
            have hc_arg : ContinuousAt (fun w : ℂ ↦ |w.arg|) ζ :=
              continuousOn_abs_arg.continuousAt (isOpen_ne.mem_nhds hζ0)
            have hc_dg : ContinuousAt (fun w : ℂ ↦ deltaGammaPosPos τ a ‖w‖) ζ :=
              ((continuous_deltaGammaPosPos τ a).comp continuous_norm).continuousAt
            have hdiff : 0 < deltaGammaPosPos τ a ‖ζ‖ - |ζ.arg| := sub_pos.mpr hdelta
            have h1 : ∀ᶠ w in 𝓝 ζ, 0 < deltaGammaPosPos τ a ‖w‖ - |w.arg| :=
              (hc_dg.sub hc_arg).eventually (eventually_gt_nhds hdiff)
            exact h1.mono fun _ hw ↦ Or.inr (Or.inr (sub_pos.mp hw))
      filter_upwards [hev] with w hw
      simp only [K, mem_compl_iff, mem_ofPred_eq, not_and, not_le]
      intro hwre hwpi
      rcases hw with hbad | hbad | hbad
      · exact absurd hbad (not_lt.mpr hwre)
      · exact absurd hbad (not_lt.mpr hwpi)
      · exact hbad
    exact closure_minimal hsub hclosed hη
  · suffices h_nonneg_im :
        ∀ ζ : ℂ, 0 ≤ ζ.im → ζ ∈ K → ζ ∈ closure (lambdaPos τ a) by
      intro hη
      rcases le_or_gt 0 η.im with him | him
      · exact h_nonneg_im η him hη
      · have hconj : starRingEnd ℂ η ∈ K := by
          simpa [K, Complex.conj_re, Complex.norm_conj, abs_arg_conj] using hη
        have hcl := h_nonneg_im (starRingEnd ℂ η) (by simp; linarith) hconj
        exact (conj_mem_closure_of_conj_iff (conj_mem_lambdaPos_iff τ a) η).mp hcl
    intro ζ hζim hζ
    rcases hζ with ⟨hre, hpi, hdelta⟩
    have hnorm_ge : a ≤ ‖ζ‖ := by
      have habs : a ≤ |ζ.re| := by
        rw [abs_of_neg (by linarith)]
        linarith
      exact habs.trans (Complex.abs_re_le_norm ζ)
    have hpi_gt : a < etaPiNormPos τ a := (etaPiNormPos_spec hτ ha hat).1
    have hseg : ∀ t ∈ Ioo a (etaPiNormPos τ a), (-t : ℂ) ∈ lambdaPos τ a := by
      intro t ht
      rw [mem_lambdaPos_iff]
      have htpos : 0 < t := ha.trans ht.1
      have hnormt : ‖(-t : ℂ)‖ = t := by
        rw [norm_neg, Complex.norm_of_nonneg htpos.le]
      have hargt : |(-t : ℂ).arg| = Real.pi := by
        rw [abs_arg_eq_pi_iff]
        refine ⟨?_, by simp⟩
        rw [Complex.neg_re, Complex.ofReal_re, neg_lt_zero]
        exact htpos
      refine ⟨?_, by rw [hnormt]; exact ht.2, ?_⟩
      · rw [Complex.neg_re, Complex.ofReal_re]
        linarith [ht.1]
      rw [hnormt, hargt]
      exact deltaGammaPosPos_lt_pi_of_mem_Ioo hτ ha hat ht.1 ht.2
    rcases eq_or_lt_of_le hnorm_ge with hnorm_eq_a | ha_lt_norm
    · have hre_eq : ζ.re = -a := by
        have : -ζ.re ≤ ‖ζ‖ := (neg_le_abs ζ.re).trans (Complex.abs_re_le_norm ζ)
        linarith
      have him_eq : ζ.im = 0 := by
        have hsq : ζ.re ^ 2 + ζ.im ^ 2 = a ^ 2 := by
          have := Complex.normSq_apply ζ
          rw [← Complex.sq_norm] at this
          nlinarith [hnorm_eq_a]
        rw [hre_eq] at hsq
        nlinarith [sq_nonneg ζ.im]
      have hζ_eq : ζ = (-a : ℂ) := Complex.ext (by simpa using hre_eq) (by simpa using him_eq)
      rw [hζ_eq]
      exact mem_closure_of_neg_Ioo_gt hpi_gt hseg
    · rcases eq_or_lt_of_le hpi with hnorm_eq_pi | hnorm_lt_pi
      · have hdelta_pi : deltaGammaPosPos τ a ‖ζ‖ = Real.pi := by
          rw [hnorm_eq_pi]
          exact (etaPiNormPos_spec hτ ha hat).2
        have harg_pi : |ζ.arg| = Real.pi :=
          le_antisymm (abs_arg_le_pi ζ) (by linarith)
        obtain ⟨hζre_neg, hζim_zero⟩ := (abs_arg_eq_pi_iff ζ).mp harg_pi
        have hζre_eq : ζ.re = -etaPiNormPos τ a := by
          have hsq : ζ.re ^ 2 = ‖ζ‖ ^ 2 := by
            have := Complex.normSq_apply ζ
            rw [← Complex.sq_norm, hζim_zero] at this
            nlinarith
          nlinarith [hnorm_eq_pi, hζre_neg]
        have hζ_eq : ζ = -(etaPiNormPos τ a : ℂ) :=
          Complex.ext (by simpa using hζre_eq) (by simpa using hζim_zero)
        rw [hζ_eq]
        exact mem_closure_of_neg_Ioo_lt hpi_gt hseg
      · rcases eq_or_lt_of_le (abs_arg_le_pi ζ) with harg_pi | harg_lt_pi
        · obtain ⟨_, hζim_zero⟩ := (abs_arg_eq_pi_iff ζ).mp harg_pi
          have hζre_eq : ζ.re = -‖ζ‖ := by
            have hsq : ζ.re ^ 2 = ‖ζ‖ ^ 2 := by
              have := Complex.normSq_apply ζ
              rw [← Complex.sq_norm, hζim_zero] at this
              nlinarith
            nlinarith [ha_lt_norm]
          have hre_lt : ζ.re + a < 0 := by linarith
          have hdelta_lt : deltaGammaPosPos τ a ‖ζ‖ < |ζ.arg| := by
            rw [harg_pi]
            exact deltaGammaPosPos_lt_pi_of_mem_Ioo hτ ha hat ha_lt_norm hnorm_lt_pi
          exact subset_closure (by rw [mem_lambdaPos_iff]; exact ⟨hre_lt, hnorm_lt_pi, hdelta_lt⟩)
        · have harg_nonneg : 0 ≤ ζ.arg := Complex.arg_nonneg_iff.mpr hζim
          have harg_abs : |ζ.arg| = ζ.arg := abs_of_nonneg harg_nonneg
          have harg_lt : ζ.arg < Real.pi := by rwa [← harg_abs]
          have hζ_nz : ζ ≠ 0 := by
            intro h0
            rw [h0, norm_zero] at ha_lt_norm
            linarith
          have hmem : ∀ ε ∈ Ioo (0 : ℝ) (Real.pi - ζ.arg),
              ζ * Complex.exp ((ε : ℂ) * Complex.I) ∈ lambdaPos τ a := by
            intro ε hε
            set w := ζ * Complex.exp ((ε : ℂ) * Complex.I)
            have hnormw : ‖w‖ = ‖ζ‖ := by
              dsimp [w]
              rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
            have hw_eq : w = (‖ζ‖ : ℂ) *
                (Complex.cos ((ζ.arg + ε : ℝ) : ℂ) +
                  Complex.sin ((ζ.arg + ε : ℝ) : ℂ) * Complex.I) := by
              dsimp [w]
              conv_lhs =>
                arg 1
                rw [← Complex.norm_mul_exp_arg_mul_I ζ]
              rw [mul_assoc, ← Complex.exp_add]
              have harg_mul : (ζ.arg : ℂ) * Complex.I + (ε : ℂ) * Complex.I =
                  ((ζ.arg + ε : ℝ) : ℂ) * Complex.I := by
                push_cast
                ring
              rw [harg_mul, Complex.exp_mul_I]
            have hmem_Ioc : ζ.arg + ε ∈ Ioc (-Real.pi) Real.pi := by
              constructor
              · linarith [Real.pi_pos, harg_nonneg, hε.1]
              · linarith [hε.2]
            have hw_arg : w.arg = ζ.arg + ε := by
              rw [hw_eq]
              exact Complex.arg_mul_cos_add_sin_mul_I (norm_pos_iff.mpr hζ_nz) hmem_Ioc
            have hw_abs_arg : |w.arg| = ζ.arg + ε := by
              rw [hw_arg, abs_of_nonneg (by linarith [harg_nonneg, hε.1])]
            have hw_re : w.re = ‖ζ‖ * Real.cos (ζ.arg + ε) := by
              rw [← Complex.norm_mul_cos_arg w, hnormw, hw_arg]
            have hζ_re : ζ.re = ‖ζ‖ * Real.cos ζ.arg := (Complex.norm_mul_cos_arg ζ).symm
            have hcos_lt : Real.cos (ζ.arg + ε) < Real.cos ζ.arg :=
              Real.strictAntiOn_cos ⟨harg_nonneg, harg_lt.le⟩
                ⟨by linarith [harg_nonneg, hε.1], by linarith [hε.2]⟩ (by linarith [hε.1])
            have hw_re_lt : w.re + a < 0 := by
              rw [hw_re]
              have : ‖ζ‖ * Real.cos (ζ.arg + ε) < ‖ζ‖ * Real.cos ζ.arg :=
                mul_lt_mul_of_pos_left hcos_lt (norm_pos_iff.mpr hζ_nz)
              linarith [hζ_re]
            have hdelta_lt : deltaGammaPosPos τ a ‖w‖ < |w.arg| := by
              rw [hnormw, hw_abs_arg]
              linarith [harg_abs, hε.1]
            rw [mem_lambdaPos_iff]
            exact ⟨hw_re_lt, by rw [hnormw]; exact hnorm_lt_pi, hdelta_lt⟩
          have htend :
              Tendsto (fun ε : ℝ ↦ ζ * Complex.exp ((ε : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 ζ) := by
            have hc : Continuous (fun ε : ℝ ↦ ζ * Complex.exp ((ε : ℂ) * Complex.I)) :=
              continuous_const.mul (Complex.continuous_exp.comp
                (Complex.continuous_ofReal.mul continuous_const))
            simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
          have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
              ζ * Complex.exp ((ε : ℂ) * Complex.I) ∈ lambdaPos τ a := by
            filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr harg_lt)] with ε hε
            exact hmem ε hε
          exact mem_closure_of_tendsto htend hev

/-- For `τ > 0` and `1 / τ ≤ a`, `closure (stabilityRegion τ a) = ∅`. -/
theorem closure_stabilityRegion_of_le {τ a : ℝ} (hτ : 0 < τ) (hat : 1 / τ ≤ a) :
    closure (stabilityRegion τ a) = ∅ := by
  rw [stabilityRegion_of_le hτ hat, closure_empty]

/-- For `a < 0` and `0 < τ₁ ≤ τ₂`, `lambdaNeg τ₂ a ⊆ lambdaNeg τ₁ a`. -/
theorem lambdaNeg_anti_tau {τ₁ τ₂ a : ℝ} (hτ₁ : 0 < τ₁) (hτ : τ₁ ≤ τ₂) (ha : a < 0) :
    lambdaNeg τ₂ a ⊆ lambdaNeg τ₁ a := by
  have hτ₂ : 0 < τ₂ := lt_of_lt_of_le hτ₁ hτ
  have hs_le : sPiNeg τ₂ a ≤ sPiNeg τ₁ a := by
    obtain ⟨_, hs₁_eq⟩ := sPiNeg_spec hτ₁ ha
    obtain ⟨hs₂_pos, hs₂_eq⟩ := sPiNeg_spec hτ₂ ha
    by_contra hlt
    push Not at hlt
    have h1 : argFunNeg τ₁ a (sPiNeg τ₁ a) < argFunNeg τ₁ a (sPiNeg τ₂ a) :=
      strictMono_argFunNeg_of_neg hτ₁ ha hlt
    have h2 : argFunNeg τ₁ a (sPiNeg τ₂ a) ≤ argFunNeg τ₂ a (sPiNeg τ₂ a) := by
      simp only [argFunNeg_apply]
      nlinarith [hs₂_pos]
    linarith [hs₁_eq, hs₂_eq]
  have heta_le : etaPiNormNeg τ₂ a ≤ etaPiNormNeg τ₁ a := by
    rw [etaPiNormNeg_def, etaPiNormNeg_def]
    refine Real.sqrt_le_sqrt ?_
    obtain ⟨hs₁_pos, _⟩ := sPiNeg_spec hτ₁ ha
    obtain ⟨hs₂_pos, _⟩ := sPiNeg_spec hτ₂ ha
    nlinarith [sq_le_sq' (by linarith) hs_le]
  intro η hη
  rw [mem_lambdaNeg_iff] at hη ⊢
  rcases hη with ⟨hnorm, hre, hpi, hdelta⟩ | hball
  · refine Or.inl ⟨hnorm, hre, lt_of_lt_of_le hpi heta_le, ?_⟩
    have hdg : deltaGammaPosNeg τ₁ a ‖η‖ ≤ deltaGammaPosNeg τ₂ a ‖η‖ := by
      simp only [deltaGammaPosNeg_apply, argFunNeg_apply]
      nlinarith [Real.sqrt_nonneg (‖η‖ ^ 2 - a ^ 2)]
    exact lt_of_le_of_lt hdg hdelta
  · exact Or.inr hball

/-- For `0 < τ₁ ≤ τ₂`, `lambdaZero τ₂ ⊆ lambdaZero τ₁`. -/
theorem lambdaZero_anti_tau {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ : τ₁ ≤ τ₂) :
    lambdaZero τ₂ ⊆ lambdaZero τ₁ := by
  intro η hη
  rw [mem_lambdaZero_iff] at hη ⊢
  refine ⟨hη.1, hη.2.1, ?_, ?_⟩
  · have hpi : Real.pi / (2 * τ₂) ≤ Real.pi / (2 * τ₁) :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
    exact lt_of_lt_of_le hη.2.2.1 hpi
  · nlinarith [norm_nonneg η, hη.2.2.2]

/-- For `0 < a < 1 / τ₂` and `0 < τ₁ ≤ τ₂`, `lambdaPos τ₂ a ⊆ lambdaPos τ₁ a`. -/
theorem lambdaPos_anti_tau {τ₁ τ₂ a : ℝ} (hτ₁ : 0 < τ₁) (hτ : τ₁ ≤ τ₂)
    (ha : 0 < a) (hat₂ : a < 1 / τ₂) :
    lambdaPos τ₂ a ⊆ lambdaPos τ₁ a := by
  have hτ₂ : 0 < τ₂ := lt_of_lt_of_le hτ₁ hτ
  have hat₁ : a < 1 / τ₁ := by
    have hdiv : 1 / τ₂ ≤ 1 / τ₁ := one_div_le_one_div_of_le hτ₁ hτ
    exact lt_of_lt_of_le hat₂ hdiv
  have hs_le : sPiPos τ₂ a ≤ sPiPos τ₁ a := by
    obtain ⟨hs₁_pos, hs₁_eq⟩ := sPiPos_spec hτ₁ ha hat₁
    obtain ⟨hs₂_pos, hs₂_eq⟩ := sPiPos_spec hτ₂ ha hat₂
    obtain ⟨hanti₁, hmono₁⟩ := argFunNeg_strictAnti_strictMono_of_pos hτ₁ ha hat₁
    set sₘ := Real.sqrt (a / τ₁ - a ^ 2)
    have hsₘ_lt_s₁ : sₘ < sPiPos τ₁ a := by
      by_contra hle
      push Not at hle
      have h0 : argFunNeg τ₁ a 0 = 0 := by simp [argFunNeg_apply]
      have hneg := hanti₁ ⟨le_rfl, Real.sqrt_nonneg _⟩ ⟨hs₁_pos.le, hle⟩ hs₁_pos
      linarith
    by_contra hlt
    push Not at hlt
    have h1 : argFunNeg τ₁ a (sPiPos τ₁ a) < argFunNeg τ₁ a (sPiPos τ₂ a) :=
      hmono₁ hsₘ_lt_s₁.le (hsₘ_lt_s₁.le.trans hlt.le) hlt
    have h2 : argFunNeg τ₁ a (sPiPos τ₂ a) ≤ argFunNeg τ₂ a (sPiPos τ₂ a) := by
      simp only [argFunNeg_apply]
      nlinarith [hs₂_pos]
    linarith [hs₁_eq, hs₂_eq]
  have heta_le : etaPiNormPos τ₂ a ≤ etaPiNormPos τ₁ a := by
    rw [etaPiNormPos_def, etaPiNormPos_def]
    split_ifs
    refine Real.sqrt_le_sqrt ?_
    obtain ⟨hs₁_pos, _⟩ := sPiPos_spec hτ₁ ha hat₁
    obtain ⟨hs₂_pos, _⟩ := sPiPos_spec hτ₂ ha hat₂
    nlinarith [sq_le_sq' (by linarith) hs_le]
  intro η hη
  rw [mem_lambdaPos_iff] at hη ⊢
  refine ⟨hη.1, lt_of_lt_of_le hη.2.1 heta_le, ?_⟩
  have hdg : deltaGammaPosPos τ₁ a ‖η‖ ≤ deltaGammaPosPos τ₂ a ‖η‖ := by
    simp only [deltaGammaPosPos_apply, argFunNeg_apply]
    nlinarith [Real.sqrt_nonneg (‖η‖ ^ 2 - a ^ 2)]
  exact lt_of_le_of_lt hdg hη.2.2

/-- Delay antitonicity of `stabilityRegion`: for `0 < τ₁ ≤ τ₂`,
`stabilityRegion τ₂ a ⊆ stabilityRegion τ₁ a`. -/
theorem stabilityRegion_anti_tau {τ₁ τ₂ a : ℝ} (hτ₁ : 0 < τ₁) (hτ : τ₁ ≤ τ₂) :
    stabilityRegion τ₂ a ⊆ stabilityRegion τ₁ a := by
  have hτ₂ : 0 < τ₂ := lt_of_lt_of_le hτ₁ hτ
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [stabilityRegion_of_neg ha, stabilityRegion_of_neg ha]
    exact lambdaNeg_anti_tau hτ₁ hτ ha
  · rw [stabilityRegion_zero, stabilityRegion_zero]
    exact lambdaZero_anti_tau hτ₁ hτ
  · by_cases hat₂ : a < 1 / τ₂
    · have hat₁ : a < 1 / τ₁ := lt_of_lt_of_le hat₂ (one_div_le_one_div_of_le hτ₁ hτ)
      rw [stabilityRegion_of_pos_of_lt ha hat₂, stabilityRegion_of_pos_of_lt ha hat₁]
      exact lambdaPos_anti_tau hτ₁ hτ ha hat₂
    · push Not at hat₂
      rw [stabilityRegion_of_le hτ₂ hat₂]
      exact empty_subset _

end ArgumentAndClosure

end Papers.arxiv_2204_08729
