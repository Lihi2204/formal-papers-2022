module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wuchen Li, Hansol Park, "Mean field
   Kuramoto models on graphs", arXiv:2203.00142v1, https://arxiv.org/abs/2203.00142. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00142.TwoPointAction
public import PaperLib.InformationTheory.Entropy.Tsallis
public import PaperLib.InformationTheory.Renyi.Entropy

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Entropy Potentials, Example 4.1, and Induced Edge Weights

Formalization of Example 4.1 (, Shannon, Rényi, and Tsallis entropies, limiting
laws `α → 1`, `α → ∞`, and `q ↘ 1`, and Dirac minimization characterizations), two-point entropy
potentials `\eqref{z-5}`, and induced edge weights `\eqref{z-6}` from Section 4 of
`arXiv:2203.00142v1` (*Mean field Kuramoto models on graphs* by Wuchen Li and Hansol Park) under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2203_00142.example_4_1_shannon`,
  `Papers.arxiv_2203_00142.example_4_1_renyi_formula`,
  `Papers.arxiv_2203_00142.example_4_1_renyi_tendsto_one`,
  `Papers.arxiv_2203_00142.example_4_1_renyi_tendsto_top`,
  `Papers.arxiv_2203_00142.example_4_1_renyi_min_dirac`,
  `Papers.arxiv_2203_00142.example_4_1_tsallis_tendsto_one`,
  `Papers.arxiv_2203_00142.example_4_1_tsallis_min_dirac`: Example 4.1.
* `Papers.arxiv_2203_00142.shannonTwoPointPotential`,
  `Papers.arxiv_2203_00142.renyiTwoPointPotential`,
  `Papers.arxiv_2203_00142.tsallisTwoPointPotential`: two-point entropy potentials `\eqref{z-5}`.
* `Papers.arxiv_2203_00142.inducedWeightOfPotential`,
  `Papers.arxiv_2203_00142.inducedWeightOfPotential_eq_xCoord`,
  `Papers.arxiv_2203_00142.shannonInducedWeight`,
  `Papers.arxiv_2203_00142.renyiInducedWeight`,
  `Papers.arxiv_2203_00142.tsallisInducedWeight`,
  `Papers.arxiv_2203_00142.shannonInducedWeight_spec`,
  `Papers.arxiv_2203_00142.renyiInducedWeight_spec`,
  `Papers.arxiv_2203_00142.tsallisInducedWeight_spec`: induced edge weights `\eqref{z-6}` and
  reconstructed Euclidean coordinates `\eqref{z-4-0}`.

## Source correspondence

- Source file: `perturbation_220301_.tex` (`arXiv:2203.00142v1`).
- Section 4, Example 4.1 (, lines 1151–1242, `\eqref{z-5}`, `\eqref{z-6}`).
-/

public section

namespace Papers.arxiv_2203_00142

open Set Filter Topology ProbabilityTheory InformationTheory MeasureTheory
open scoped BigOperators ENNReal

section EntropyExamples

variable {X : Type*}

private lemma isProbDist_toPMF_eq_pure_iff [Fintype X] [DecidableEq X] {ρ : X → ℝ}
    (hρ : IsProbDist ρ) (a : X) : hρ.toPMF = PMF.pure a ↔ ρ = Pi.single a (1 : ℝ) := by
  constructor
  · intro h; ext x
    have hx := congrArg (fun p : PMF X ↦ (p x).toReal) h
    rw [hρ.toReal_toPMF_apply] at hx
    by_cases hxa : x = a <;> simpa [PMF.pure_apply, Pi.single_apply, hxa] using hx
  · intro h; subst h; ext x
    by_cases hx : x = a <;> simp [hρ.toPMF_apply, PMF.pure_apply, hx]

private lemma hasDerivAt_rpow_one_nonneg {a : ℝ} (ha : 0 ≤ a) :
    HasDerivAt (fun α : ℝ ↦ a ^ α) (a * Real.log a) 1 := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · simp only [zero_mul]
    refine (hasDerivAt_const (1 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds zero_lt_one] with α hα
    exact Real.zero_rpow (ne_of_gt hα)
  · simpa [Real.rpow_one] using (Real.hasStrictDerivAt_const_rpow hpos 1).hasDerivAt

private lemma sum_rpow_pos_of_isProbDist [Fintype X] {ρ : X → ℝ} (hρ : IsProbDist ρ) (α : ℝ) :
    0 < ∑ x : X, ρ x ^ α := by
  obtain ⟨x₀, hx₀⟩ := hρ.exists_pos
  exact (Real.rpow_pos_of_pos hx₀ α).trans_le
    (Finset.single_le_sum (fun x _ ↦ Real.rpow_nonneg (hρ.nonneg x) α) (Finset.mem_univ x₀))

private lemma one_sub_inv_log_sum_rpow_nonneg [Fintype X] {ρ : X → ℝ} (hρ : IsProbDist ρ)
    {α : ℝ} (hα1 : α ≠ 1) : 0 ≤ (1 - α)⁻¹ * Real.log (∑ x : X, ρ x ^ α) := by
  have hsum_pos := sum_rpow_pos_of_isProbDist hρ α
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · have hsum_ge : 1 ≤ ∑ x : X, ρ x ^ α :=
      hρ.sum_eq_one ▸ Finset.sum_le_sum fun x _ ↦
        Real.self_le_rpow_of_le_one (hρ.nonneg x) (hρ.le_one x) hlt.le
    exact mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hlt.le)) (Real.log_nonneg hsum_ge)
  · have hsum_le : ∑ x : X, ρ x ^ α ≤ 1 :=
      hρ.sum_eq_one ▸ Finset.sum_le_sum fun x _ ↦
        Real.rpow_le_self_of_le_one (hρ.nonneg x) (hρ.le_one x) hgt.le
    exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (sub_nonpos.mpr hgt.le))
      (Real.log_nonpos hsum_pos.le hsum_le)

/-- **Example 4.1(1) (, Shannon entropy)**: `finiteShannonEntropy` satisfies
`H(ρ) = -∑ x, ρ x * log (ρ x) ≥ 0`, with equality `H(ρ) = 0` iff `ρ` is a Dirac mass. -/
theorem example_4_1_shannon [Fintype X] [DecidableEq X] {ρ : X → ℝ} (hρ : IsProbDist ρ) :
    finiteShannonEntropy ρ = -∑ x : X, ρ x * Real.log (ρ x) ∧
    0 ≤ finiteShannonEntropy ρ ∧
    (finiteShannonEntropy ρ = 0 ↔ ∃ a : X, ρ = Pi.single a (1 : ℝ)) := by
  refine ⟨finiteShannonEntropy_def ρ, finiteShannonEntropy_nonneg hρ, ?_⟩
  rw [hρ.finiteShannonEntropy_eq_pmfShannonEntropyReal, pmfShannonEntropyReal_eq_zero_iff]
  exact exists_congr fun a ↦ isProbDist_toPMF_eq_pure_iff hρ a

/-- **Example 4.1(2a) (, Rényi entropy formula)**: for `α > 0`, `α ≠ 1`, and a
finite probability distribution `ρ`, `pmfRenyiEntropy` agrees with
`((1 - α)⁻¹ * log ∑ x, ρ(x)^α)`. -/
theorem example_4_1_renyi_formula [Fintype X] {ρ : X → ℝ} (hρ : IsProbDist ρ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) :
    pmfRenyiEntropy (ENNReal.ofReal α) hρ.toPMF =
      ENNReal.ofReal ((1 - α)⁻¹ * Real.log (∑ x : X, ρ x ^ α)) ∧
    (pmfRenyiEntropy (ENNReal.ofReal α) hρ.toPMF).toReal =
      (1 - α)⁻¹ * Real.log (∑ x : X, ρ x ^ α) := by
  have h0' : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα0).ne'
  have h1' : ENNReal.ofReal α ≠ 1 := fun h ↦
    hα1 (by simpa [ENNReal.toReal_ofReal hα0.le] using congrArg ENNReal.toReal h)
  have hEq : pmfRenyiEntropy (ENNReal.ofReal α) hρ.toPMF =
      ENNReal.ofReal ((1 - α)⁻¹ * Real.log (∑ x : X, ρ x ^ α)) := by
    rw [pmfRenyiEntropy_fintype h0' h1' ENNReal.ofReal_ne_top hρ.toPMF,
      ENNReal.toReal_ofReal hα0.le]
    simp_rw [hρ.toReal_toPMF_apply]
  exact ⟨hEq, hEq ▸ ENNReal.toReal_ofReal (one_sub_inv_log_sum_rpow_nonneg hρ hα1)⟩

/-- **Example 4.1(2b) (, Rényi-to-Shannon limit `α → 1`)**: for every finite
probability distribution `ρ`, `lim_{α → 1} H_α(ρ) = H(ρ)`. -/
theorem example_4_1_renyi_tendsto_one [Fintype X] {ρ : X → ℝ} (hρ : IsProbDist ρ) :
    Tendsto (fun α : ℝ ↦ (1 - α)⁻¹ * Real.log (∑ x : X, ρ x ^ α)) (𝓝[≠] 1)
      (𝓝 (finiteShannonEntropy ρ)) ∧
    Tendsto (fun α : ℝ ↦ pmfRenyiEntropy (ENNReal.ofReal α) hρ.toPMF) (𝓝 1)
      (𝓝 (pmfShannonEntropy hρ.toPMF)) := by
  have hg_d : HasDerivAt (fun α : ℝ ↦ ∑ x : X, ρ x ^ α) (∑ x : X, ρ x * Real.log (ρ x)) 1 :=
    HasDerivAt.fun_sum fun x _ ↦ hasDerivAt_rpow_one_nonneg (hρ.nonneg x)
  have hg1 : ∑ x : X, ρ x ^ (1 : ℝ) = 1 := by simp only [Real.rpow_one]; exact hρ.sum_eq_one
  have hlog_d : HasDerivAt (fun α : ℝ ↦ Real.log (∑ x : X, ρ x ^ α))
      (-finiteShannonEntropy ρ) 1 := by
    have hcomp := (Real.hasDerivAt_log (by rw [hg1]; exact one_ne_zero :
      ∑ x : X, ρ x ^ (1 : ℝ) ≠ 0)).comp 1 hg_d
    rw [hg1, inv_one, one_mul] at hcomp; rwa [finiteShannonEntropy_def, neg_neg]
  have hreal : Tendsto (fun α : ℝ ↦ (1 - α)⁻¹ * Real.log (∑ x : X, ρ x ^ α)) (𝓝[≠] 1)
      (𝓝 (finiteShannonEntropy ρ)) := by
    have hslope := hlog_d.tendsto_slope.neg
    rw [neg_neg] at hslope
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : α ≠ 1)
    rw [slope_def_field, hg1, Real.log_one, sub_zero, show 1 - α = -(α - 1) by ring,
      inv_neg, neg_mul, neg_inj, div_eq_inv_mul]
  refine ⟨hreal, ?_⟩
  have hwithin : ContinuousWithinAt (fun α : ℝ ↦ pmfRenyiEntropy (ENNReal.ofReal α) hρ.toPMF)
      {1}ᶜ 1 := by
    rw [ContinuousWithinAt, ENNReal.ofReal_one, pmfRenyiEntropy_one,
      pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal,
      ← hρ.finiteShannonEntropy_eq_pmfShannonEntropyReal]
    refine (ENNReal.tendsto_ofReal hreal).congr' ?_
    filter_upwards [inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one))
      self_mem_nhdsWithin] with α ⟨hα0, hα1⟩
    exact ((example_4_1_renyi_formula hρ hα0 hα1).1).symm
  simpa [ContinuousAt, ENNReal.ofReal_one, pmfRenyiEntropy_one] using
    continuousWithinAt_compl_self.mp hwithin

/-- **Example 4.1(2c) (, Rényi-to-min-entropy limit `α → ∞`)**:
for every finite probability distribution `ρ`, `lim_{α → ∞} H_α(ρ) = H_∞(ρ) = -log(max_x ρ_x)`. -/
theorem example_4_1_renyi_tendsto_top [Fintype X] {ρ : X → ℝ} (hρ : IsProbDist ρ) :
    pmfMinEntropy hρ.toPMF = ENNReal.ofReal (-Real.log (⨆ x : X, ρ x)) ∧
    Tendsto (fun α : ℝ ↦ pmfRenyiEntropy (ENNReal.ofReal α) hρ.toPMF) atTop
      (𝓝 (pmfMinEntropy hρ.toPMF)) ∧
    Tendsto (fun α : ℝ ↦ (1 - α)⁻¹ * Real.log (∑ x : X, ρ x ^ α)) atTop
      (𝓝 (-Real.log (⨆ x : X, ρ x))) := by
  have _ : Nonempty X := hρ.nonempty
  obtain ⟨xm, hxm⟩ := Finite.exists_max ρ
  have hsup_real : (⨆ x : X, ρ x) = ρ xm :=
    le_antisymm (ciSup_le hxm) (le_ciSup (Finite.bddAbove_range ρ) xm)
  have hsup_pmf : (⨆ x : X, hρ.toPMF x) = ENNReal.ofReal (⨆ x : X, ρ x) := by
    rw [hsup_real]
    exact le_antisymm (iSup_le fun x ↦ hρ.toPMF_apply x ▸ ENNReal.ofReal_le_ofReal (hxm x))
      (hρ.toPMF_apply xm ▸ le_iSup (fun x ↦ hρ.toPMF x) xm)
  have hxm_pos : 0 < ρ xm := by
    obtain ⟨x₀, hx₀⟩ := hρ.exists_pos; exact hx₀.trans_le (hxm x₀)
  have hmin_eq : pmfMinEntropy hρ.toPMF = ENNReal.ofReal (-Real.log (⨆ x : X, ρ x)) := by
    rw [pmfMinEntropy_def, hsup_pmf, ENNReal.log_ofReal_of_pos (by rwa [hsup_real]),
      ← EReal.coe_neg, EReal.real_coe_toENNReal]
  have htop_enn : Tendsto (fun α : ℝ ↦ pmfRenyiEntropy (ENNReal.ofReal α) hρ.toPMF) atTop
      (𝓝 (pmfMinEntropy hρ.toPMF)) := by
    have hcoeff : Tendsto (fun α : ℝ ↦ α / (α - 1)) atTop (𝓝 1) := by
      have hid : Tendsto (fun α : ℝ ↦ (1 - α⁻¹)⁻¹) atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds.sub tendsto_inv_atTop_zero).inv₀
          (by norm_num : (1 : ℝ) - 0 ≠ 0))
      refine hid.congr' ?_
      filter_upwards [Ioi_mem_atTop (1 : ℝ)] with α hα
      field_simp [(zero_lt_one.trans hα).ne', (sub_pos.mpr hα).ne']
    have hmul : Tendsto (fun α : ℝ ↦ ENNReal.ofReal (α / (α - 1)) * pmfMinEntropy hρ.toPMF)
        atTop (𝓝 (pmfMinEntropy hρ.toPMF)) := by
      simpa [ENNReal.ofReal_one, one_mul] using ENNReal.Tendsto.mul_const
        (ENNReal.tendsto_ofReal hcoeff) (Or.inr (pmfMinEntropy_ne_top hρ.toPMF))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul
      (by filter_upwards [Ioi_mem_atTop (1 : ℝ)] with α hα
          exact pmfMinEntropy_le_pmfRenyiEntropy_ofReal hα hρ.toPMF)
      (by filter_upwards [Ioi_mem_atTop (1 : ℝ)] with α hα
          exact pmfRenyiEntropy_ofReal_le_mul_pmfMinEntropy hα hρ.toPMF)
  refine ⟨hmin_eq, htop_enn, ?_⟩
  have htoReal : Tendsto (fun α : ℝ ↦ (pmfRenyiEntropy (ENNReal.ofReal α) hρ.toPMF).toReal)
      atTop (𝓝 (pmfMinEntropy hρ.toPMF).toReal) :=
    (ENNReal.tendsto_toReal (pmfMinEntropy_ne_top hρ.toPMF)).comp htop_enn
  have hmin_nn : 0 ≤ -Real.log (⨆ x : X, ρ x) := by
    rw [hsup_real]; exact neg_nonneg.mpr (Real.log_nonpos hxm_pos.le (hρ.le_one xm))
  rw [hmin_eq, ENNReal.toReal_ofReal hmin_nn] at htoReal
  refine htoReal.congr' ?_
  filter_upwards [Ioi_mem_atTop (1 : ℝ)] with α hα
  exact (example_4_1_renyi_formula hρ (zero_lt_one.trans hα) (ne_of_gt hα)).2

/-- **Example 4.1(2d) (, Rényi entropy minimization at Dirac distributions)**:
for every order `α : ℝ≥0∞`, `H_α(ρ) = 0` iff `ρ` is a Dirac distribution. -/
theorem example_4_1_renyi_min_dirac [Fintype X] [DecidableEq X] {ρ : X → ℝ} (hρ : IsProbDist ρ)
    (α : ℝ≥0∞) :
    0 ≤ pmfRenyiEntropy α hρ.toPMF ∧
    (pmfRenyiEntropy α hρ.toPMF = 0 ↔ ∃ a : X, ρ = Pi.single a (1 : ℝ)) := by
  refine ⟨zero_le, ?_⟩
  rw [pmfRenyiEntropy_eq_zero_iff]
  exact exists_congr fun a ↦ isProbDist_toPMF_eq_pure_iff hρ a

/-- **Example 4.1(3a) (, Tsallis-to-Shannon limit `q ↘ 1`)**:
`lim_{q ↘ 1} S_q(ρ) = H(ρ)`. -/
theorem example_4_1_tsallis_tendsto_one [Fintype X] {ρ : X → ℝ} (hρ : IsProbDist ρ) :
    Tendsto (fun q : ℝ ↦ tsallisEntropy q ρ) (𝓝[>] 1) (𝓝 (finiteShannonEntropy ρ)) ∧
    Tendsto (fun q : ℝ ↦ (q - 1)⁻¹ * (1 - ∑ x : X, ρ x ^ q)) (𝓝[>] 1)
      (𝓝 (finiteShannonEntropy ρ)) := by
  have h1 : Tendsto (fun q : ℝ ↦ tsallisEntropy q ρ) (𝓝[>] 1) (𝓝 (finiteShannonEntropy ρ)) :=
    (tendsto_tsallisEntropy_one hρ).mono_left nhdsWithin_le_nhds
  refine ⟨h1, h1.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with q (hq : 1 < q)
  rw [tsallisEntropy_of_ne_one hq.ne', div_eq_inv_mul]

private lemma isProbDist_eq_pi_single_of_sum_rpow_eq_one [Fintype X] [DecidableEq X] {ρ : X → ℝ}
    (hρ : IsProbDist ρ) {q : ℝ} (hq1 : q ≠ 1) (hsum : ∑ x : X, ρ x ^ q = 1) :
    ∃ a : X, ρ = Pi.single a (1 : ℝ) := by
  have h01 : ∀ x : X, ρ x = 0 ∨ ρ x = 1 := fun x ↦ by
    rcases eq_or_lt_of_le (hρ.nonneg x) with hx0 | hxpos
    · exact Or.inl hx0.symm
    · rcases eq_or_lt_of_le (hρ.le_one x) with hx1 | hxlt1
      · exact Or.inr hx1
      · exfalso
        rcases lt_or_gt_of_ne hq1 with hlt | hgt
        · exact (Finset.sum_lt_sum (fun y _ ↦ Real.self_le_rpow_of_le_one (hρ.nonneg y)
              (hρ.le_one y) hlt.le) ⟨x, Finset.mem_univ x,
              Real.self_lt_rpow_of_lt_one hxpos hxlt1 hlt⟩).ne (by rw [hρ.sum_eq_one, hsum])
        · exact (Finset.sum_lt_sum (fun y _ ↦ Real.rpow_le_self_of_le_one (hρ.nonneg y)
              (hρ.le_one y) hgt.le) ⟨x, Finset.mem_univ x,
              Real.rpow_lt_self_of_lt_one hxpos hxlt1 hgt⟩).ne (by rw [hρ.sum_eq_one, hsum])
  obtain ⟨a, ha_pos⟩ := hρ.exists_pos
  have ha1 : ρ a = 1 := (h01 a).resolve_left ha_pos.ne'
  refine ⟨a, funext fun x ↦ ?_⟩
  by_cases hxa : x = a
  · subst hxa; simp [ha1]
  · simp only [Pi.single_apply, hxa, ↓reduceIte]
    by_contra hx0
    have hx1 : ρ x = 1 := (h01 x).resolve_left hx0
    have hpair : ρ a + ρ x ≤ ∑ y : X, ρ y := by
      calc ρ a + ρ x = ∑ y ∈ ({a, x} : Finset X), ρ y := (Finset.sum_pair (Ne.symm hxa)).symm
        _ ≤ ∑ y : X, ρ y :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ ↦ hρ.nonneg y
    linarith [hρ.sum_eq_one]

/-- **Example 4.1(3b) (, Tsallis minimization at Dirac distributions)**:
for every `q > 0` (in particular `q ≥ 1`), `S_q(ρ) ≥ 0` with `S_q(ρ) = 0` iff `ρ` is Dirac. -/
theorem example_4_1_tsallis_min_dirac [Fintype X] [DecidableEq X] {ρ : X → ℝ} (hρ : IsProbDist ρ)
    {q : ℝ} (hq : 0 < q) :
    0 ≤ tsallisEntropy q ρ ∧
    (tsallisEntropy q ρ = 0 ↔ ∃ a : X, ρ = Pi.single a (1 : ℝ)) := by
  refine ⟨tsallisEntropy_nonneg hq hρ, ⟨fun h0 ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩⟩
  · by_cases hq1 : q = 1
    · subst hq1; rw [tsallisEntropy_one] at h0; exact (example_4_1_shannon hρ).2.2.mp h0
    · have hsum : ∑ x : X, ρ x ^ q = 1 := by
        have h := mul_tsallisEntropy_of_ne_one hq1 ρ; rw [h0, mul_zero] at h; linarith
      exact isProbDist_eq_pi_single_of_sum_rpow_eq_one hρ hq1 hsum
  · subst ha; exact tsallisEntropy_pi_single hq a

/-- Two-point Shannon entropy potential `\eqref{z-5}`:
`ℱ_Sh(r) = log 2 + r log r + (1 - r) log(1 - r) = -(H(ρ(r)) - H(ρ(1/2)))`. -/
noncomputable def shannonTwoPointPotential (r : ℝ) : ℝ :=
  Real.log 2 + r * Real.log r + (1 - r) * Real.log (1 - r)

lemma shannonTwoPointPotential_def (r : ℝ) :
    shannonTwoPointPotential r = Real.log 2 + r * Real.log r + (1 - r) * Real.log (1 - r) := by
  rfl

/-- Two-point Rényi entropy potential `\eqref{z-5}`:
`ℱ_{Ren,α}(r) = log 2 - (1 - α)⁻¹ log(r^α + (1 - r)^α) = -(H_α(ρ(r)) - H_α(ρ(1/2)))`. -/
noncomputable def renyiTwoPointPotential (α r : ℝ) : ℝ :=
  Real.log 2 - (1 - α)⁻¹ * Real.log (r ^ α + (1 - r) ^ α)

lemma renyiTwoPointPotential_def (α r : ℝ) :
    renyiTwoPointPotential α r = Real.log 2 - (1 - α)⁻¹ * Real.log (r ^ α + (1 - r) ^ α) := by
  rfl

/-- Two-point Tsallis entropy potential `\eqref{z-5}`:
`ℱ_{Ts,q}(r) = (r^q + (1 - r)^q - 2^(1 - q)) / (q - 1) = -(S_q(ρ(r)) - S_q(ρ(1/2)))`. -/
noncomputable def tsallisTwoPointPotential (q r : ℝ) : ℝ :=
  (r ^ q + (1 - r) ^ q - (2 : ℝ) ^ (1 - q)) / (q - 1)

lemma tsallisTwoPointPotential_def (q r : ℝ) :
    tsallisTwoPointPotential q r = (r ^ q + (1 - r) ^ q - (2 : ℝ) ^ (1 - q)) / (q - 1) := by
  rfl

private lemma binaryPrior_sum_rpow (α r : ℝ) :
    ∑ ω : Fin 2, binaryPrior r ω ^ α = r ^ α + (1 - r) ^ α := by
  simp [Fin.sum_univ_two, binaryPrior_zero, binaryPrior_one]

private lemma half_rpow_add_half_rpow (α : ℝ) :
    (1 / 2 : ℝ) ^ α + (1 - 1 / 2 : ℝ) ^ α = (2 : ℝ) ^ (1 - α) := by
  rw [show (1 - 1 / 2 : ℝ) = (1 / 2 : ℝ) by norm_num, ← two_mul,
    show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
    ← Real.rpow_neg (by norm_num), show (1 : ℝ) - α = 1 + (-α) by ring,
    Real.rpow_add two_pos, Real.rpow_one]

private lemma binaryPrior_eq_unif_iff (r : ℝ) :
    (∀ i : Fin 2, binaryPrior r i = (Fintype.card (Fin 2) : ℝ)⁻¹) ↔ r = 1 / 2 :=
  ⟨fun h ↦ by simpa [binaryPrior_zero] using h 0,
    fun hr i ↦ by fin_cases i <;> simp [binaryPrior_apply, hr]; norm_num⟩

theorem shannonTwoPointPotential_eq_neg_sub (r : ℝ) :
    shannonTwoPointPotential r =
      -(finiteShannonEntropy (binaryPrior r) - finiteShannonEntropy (binaryPrior (1 / 2))) := by
  rw [shannonTwoPointPotential_def, finiteShannonEntropy_def, finiteShannonEntropy_def,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [binaryPrior_zero, binaryPrior_one]
  rw [show (1 - 1 / 2 : ℝ) = (1 / 2 : ℝ) by norm_num, Real.log_div one_ne_zero two_ne_zero,
    Real.log_one, zero_sub]
  ring

theorem shannonTwoPointPotential_nonneg_and_eq_zero_iff {r : ℝ} (hr : r ∈ Icc 0 1) :
    0 ≤ shannonTwoPointPotential r ∧ (shannonTwoPointPotential r = 0 ↔ r = 1 / 2) := by
  have hprob := isProbDist_binaryPrior hr.1 hr.2
  have hunif : finiteShannonEntropy (binaryPrior (1 / 2)) = Real.log (Fintype.card (Fin 2)) := by
    have hbp : binaryPrior (1 / 2) = fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by
      ext i; fin_cases i <;> simp [binaryPrior_apply]; norm_num
    rw [Fintype.card_fin, hbp, finiteShannonEntropy_uniform_fin_two]; simp
  rw [shannonTwoPointPotential_eq_neg_sub, hunif, neg_sub]
  refine ⟨sub_nonneg.mpr (finiteShannonEntropy_le_log_card hprob), ?_⟩
  rw [sub_eq_zero, eq_comm, finiteShannonEntropy_eq_log_card_iff hprob]
  exact binaryPrior_eq_unif_iff r

theorem renyiTwoPointPotential_eq_neg_sub {α r : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1)
    (hr : r ∈ Icc 0 1) :
    renyiTwoPointPotential α r =
      -((pmfRenyiEntropy (ENNReal.ofReal α) (isProbDist_binaryPrior hr.1 hr.2).toPMF).toReal -
        (pmfRenyiEntropy (ENNReal.ofReal α)
          (isProbDist_binaryPrior (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) ≤ 1)).toPMF).toReal) := by
  have h1 := (example_4_1_renyi_formula (isProbDist_binaryPrior hr.1 hr.2) hα0 hα1).2
  have h2 := (example_4_1_renyi_formula
    (isProbDist_binaryPrior (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1))
    hα0 hα1).2
  rw [h1, h2, binaryPrior_sum_rpow, binaryPrior_sum_rpow, half_rpow_add_half_rpow,
    Real.log_rpow two_pos,
    show (1 - α)⁻¹ * ((1 - α) * Real.log 2) = Real.log 2 by
      field_simp [sub_ne_zero.mpr hα1.symm],
    renyiTwoPointPotential_def]
  ring

theorem tsallisTwoPointPotential_eq_neg_sub {q : ℝ} (hq : q ≠ 1) (r : ℝ) :
    tsallisTwoPointPotential q r =
      -(tsallisEntropy q (binaryPrior r) - tsallisEntropy q (binaryPrior (1 / 2))) := by
  rw [tsallisEntropy_of_ne_one hq, tsallisEntropy_of_ne_one hq, binaryPrior_sum_rpow,
    binaryPrior_sum_rpow, half_rpow_add_half_rpow, tsallisTwoPointPotential_def]
  ring

theorem tsallisTwoPointPotential_nonneg_and_eq_zero_iff {q r : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1)
    (hr : r ∈ Icc 0 1) :
    0 ≤ tsallisTwoPointPotential q r ∧ (tsallisTwoPointPotential q r = 0 ↔ r = 1 / 2) := by
  have hprob := isProbDist_binaryPrior hr.1 hr.2
  have hbin_half : binaryPrior (1 / 2) = fun _ : Fin 2 ↦ ((Fintype.card (Fin 2) : ℝ)⁻¹) := by
    ext i; fin_cases i <;> simp [binaryPrior_apply]; norm_num
  rw [tsallisTwoPointPotential_eq_neg_sub hq1, hbin_half, neg_sub]
  rcases lt_or_gt_of_ne hq1 with hlt | hgt
  · have hunif : tsallisEntropy q (fun _ : Fin 2 ↦ (Fintype.card (Fin 2) : ℝ)⁻¹) =
        ((Fintype.card (Fin 2) : ℝ) ^ (1 - q) - 1) / (1 - q) := by
      rw [tsallisEntropy_uniform hq1, div_eq_div_iff (sub_ne_zero.mpr hq1)
        (sub_ne_zero.mpr hq1.symm)]
      ring
    rw [hunif]
    refine ⟨sub_nonneg.mpr (tsallisEntropy_le_uniform_of_lt_one hq0 hlt hprob), ?_⟩
    rw [sub_eq_zero, eq_comm, tsallisEntropy_eq_uniform_of_lt_one_iff hq0 hlt hprob]
    exact binaryPrior_eq_unif_iff r
  · rw [tsallisEntropy_uniform hq1]
    refine ⟨sub_nonneg.mpr (tsallisEntropy_le_uniform_of_one_lt hgt hprob), ?_⟩
    rw [sub_eq_zero, eq_comm, tsallisEntropy_eq_uniform_of_one_lt_iff hgt hprob]
    exact binaryPrior_eq_unif_iff r

theorem renyiTwoPointPotential_nonneg_and_eq_zero_iff {α r : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1)
    (hr : r ∈ Icc 0 1) :
    0 ≤ renyiTwoPointPotential α r ∧ (renyiTwoPointPotential α r = 0 ↔ r = 1 / 2) := by
  obtain ⟨hts_nn, hts_eq⟩ := tsallisTwoPointPotential_nonneg_and_eq_zero_iff hα0 hα1 hr
  have hsum_pos : 0 < r ^ α + (1 - r) ^ α :=
    binaryPrior_sum_rpow α r ▸ sum_rpow_pos_of_isProbDist (isProbDist_binaryPrior hr.1 hr.2) α
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos two_pos _
  have hlog2 : Real.log 2 = (1 - α)⁻¹ * Real.log ((2 : ℝ) ^ (1 - α)) := by
    rw [Real.log_rpow two_pos]; field_simp [sub_ne_zero.mpr hα1.symm]
  have hrpow_eq : r ^ α + (1 - r) ^ α = (2 : ℝ) ^ (1 - α) ↔ r = 1 / 2 := by
    rw [← hts_eq, tsallisTwoPointPotential_def, div_eq_zero_iff,
      or_iff_left (sub_ne_zero.mpr hα1), sub_eq_zero]
  rw [renyiTwoPointPotential_def, hlog2, ← mul_sub]
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · have h1α : 0 < 1 - α := sub_pos.mpr hlt
    have hrpow_le : r ^ α + (1 - r) ^ α ≤ (2 : ℝ) ^ (1 - α) := by
      rw [tsallisTwoPointPotential_def, div_nonneg_iff] at hts_nn
      rcases hts_nn with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    refine ⟨mul_nonneg (inv_nonneg.mpr h1α.le)
      (sub_nonneg.mpr (Real.log_le_log hsum_pos hrpow_le)), ?_⟩
    rw [mul_eq_zero, or_iff_right (inv_ne_zero h1α.ne'), sub_eq_zero,
      Real.log_injOn_pos.eq_iff h2_pos hsum_pos, eq_comm]
    exact hrpow_eq
  · have h1α : 1 - α < 0 := sub_neg.mpr hgt
    have hrpow_ge : (2 : ℝ) ^ (1 - α) ≤ r ^ α + (1 - r) ^ α := by
      rw [tsallisTwoPointPotential_def, div_nonneg_iff] at hts_nn
      rcases hts_nn with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    refine ⟨mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr h1α.le)
      (sub_nonpos.mpr (Real.log_le_log h2_pos hrpow_ge)), ?_⟩
    rw [mul_eq_zero, or_iff_right (inv_ne_zero h1α.ne), sub_eq_zero,
      Real.log_injOn_pos.eq_iff h2_pos hsum_pos, eq_comm]
    exact hrpow_eq

/-- Induced edge weight `\eqref{z-6}`: `θ(r) = 2 F(r) / (F'(r))^2`. -/
noncomputable def inducedWeightOfPotential (F : ℝ → ℝ) (r : ℝ) : ℝ :=
  2 * F r / deriv F r ^ 2

lemma inducedWeightOfPotential_def (F : ℝ → ℝ) (r : ℝ) :
    inducedWeightOfPotential F r = 2 * F r / deriv F r ^ 2 := by rfl

/-- **Induced edge weight reconstruction `\eqref{z-6}` (L1197–1242)**:
for any continuous `F` on convex `I ∋ 1/2` with `F(1/2) = 0`, `F > 0` on `I \ {1/2}`,
differentiable on `I \ {1/2}`, `F' < 0` on `I ∩ (-∞, 1/2)`, and `F' > 0` on `I ∩ (1/2, ∞)`, the
weight `θ(r) = 2 F(r) / (F'(r))^2` satisfies `d/dr (±√(2 F(r))) = θ(r)^{-1/2}`,
`xCoord θ r = ±√(2 F(r))`, `F(r) = (1/2) (∫_{1/2}^r θ(s)^{-1/2} ds)^2`, and the piecewise minimum
action formula of L1233–1241. -/
theorem inducedWeightOfPotential_eq_xCoord {I : Set ℝ} {F : ℝ → ℝ}
    (hI_conv : Convex ℝ I) (hhalf : (1 / 2 : ℝ) ∈ I) (hF_cont : ContinuousOn F I)
    (hF_half : F (1 / 2) = 0) (hF_pos : ∀ r ∈ I \ {1 / 2}, 0 < F r)
    (hF_diff : ∀ r ∈ I \ {1 / 2}, DifferentiableAt ℝ F r)
    (hF'_neg : ∀ r ∈ I ∩ Iio (1 / 2), deriv F r < 0)
    (hF'_pos : ∀ r ∈ I ∩ Ioi (1 / 2), 0 < deriv F r) :
    let θ := inducedWeightOfPotential F
    (∀ r ∈ I \ {1 / 2}, 0 < θ r) ∧
    (∀ r ∈ I ∩ Iio (1 / 2), HasDerivAt (fun u ↦ -Real.sqrt (2 * F u)) ((Real.sqrt (θ r))⁻¹) r) ∧
    (∀ r ∈ I ∩ Ioi (1 / 2), HasDerivAt (fun u ↦ Real.sqrt (2 * F u)) ((Real.sqrt (θ r))⁻¹) r) ∧
    (∀ r ∈ I, xCoord θ r = if r ≤ 1 / 2 then -Real.sqrt (2 * F r) else Real.sqrt (2 * F r)) ∧
    (∀ r ∈ I, F r = (1 / 2 : ℝ) * xCoord θ r ^ 2) ∧
    (∀ r₀ ∈ I, ∀ r₁ ∈ I, twoPointActionTrue (xCoord θ r₀) (xCoord θ r₁) =
      (Real.cosh 1 / Real.sinh 1) * (F r₀ + F r₁) +
        if (r₀ ≤ 1 / 2 ∧ 1 / 2 ≤ r₁) ∨ (r₁ ≤ 1 / 2 ∧ 1 / 2 ≤ r₀) then
          (2 / Real.sinh 1) * Real.sqrt (F r₀ * F r₁)
        else -(2 / Real.sinh 1) * Real.sqrt (F r₀ * F r₁)) := by
  intro θ
  have hθ_pos : ∀ r ∈ I \ {1 / 2}, 0 < θ r := fun r hr ↦ by
    have hdne : deriv F r ≠ 0 := by
      rcases lt_or_gt_of_ne (hr.2 : r ≠ 1 / 2) with hlt | hgt
      · exact (hF'_neg r ⟨hr.1, hlt⟩).ne
      · exact (hF'_pos r ⟨hr.1, hgt⟩).ne'
    dsimp only [θ]; rw [inducedWeightOfPotential_def]
    exact div_pos (mul_pos two_pos (hF_pos r hr)) (sq_pos_of_ne_zero hdne)
  have hsqrt_d : ∀ r ∈ I \ {1 / 2},
      HasDerivAt (fun u ↦ Real.sqrt (2 * F u)) (deriv F r / Real.sqrt (2 * F r)) r :=
    fun r hr ↦ (((hF_diff r hr).hasDerivAt.const_mul 2).sqrt
      (mul_pos two_pos (hF_pos r hr)).ne').congr_deriv (by ring)
  have hd_left : ∀ r ∈ I ∩ Iio (1 / 2),
      HasDerivAt (fun u ↦ -Real.sqrt (2 * F u)) ((Real.sqrt (θ r))⁻¹) r := fun r hr ↦ by
    have hθ_sq : Real.sqrt (θ r) = Real.sqrt (2 * F r) / (-deriv F r) := by
      dsimp only [θ]
      rw [inducedWeightOfPotential_def, Real.sqrt_div
        (mul_pos two_pos (hF_pos r ⟨hr.1, ne_of_lt hr.2⟩)).le,
        show deriv F r ^ 2 = (-deriv F r) ^ 2 by ring,
        Real.sqrt_sq (neg_nonneg.mpr (hF'_neg r hr).le)]
    refine (hsqrt_d r ⟨hr.1, ne_of_lt hr.2⟩).neg.congr_deriv ?_
    rw [hθ_sq, inv_div]; ring
  have hd_right : ∀ r ∈ I ∩ Ioi (1 / 2),
      HasDerivAt (fun u ↦ Real.sqrt (2 * F u)) ((Real.sqrt (θ r))⁻¹) r := fun r hr ↦ by
    have hθ_sq : Real.sqrt (θ r) = Real.sqrt (2 * F r) / deriv F r := by
      dsimp only [θ]
      rw [inducedWeightOfPotential_def, Real.sqrt_div
        (mul_pos two_pos (hF_pos r ⟨hr.1, ne_of_gt hr.2⟩)).le,
        Real.sqrt_sq (hF'_pos r hr).le]
    refine (hsqrt_d r ⟨hr.1, ne_of_gt hr.2⟩).congr_deriv ?_
    rw [hθ_sq, inv_div]
  let g : ℝ → ℝ := fun u ↦ if u ≤ 1 / 2 then -Real.sqrt (2 * F u) else Real.sqrt (2 * F u)
  have hd_g : ∀ u ∈ I \ {1 / 2}, HasDerivAt g ((Real.sqrt (θ u))⁻¹) u := fun u hu ↦ by
    rcases lt_or_gt_of_ne (hu.2 : u ≠ 1 / 2) with hlt | hgt
    · exact (hd_left u ⟨hu.1, hlt⟩).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun w (hw : w < 1 / 2) ↦
          ite_eq_left_iff.mpr fun h ↦ absurd hw.le h)
    · exact (hd_right u ⟨hu.1, hgt⟩).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun w (hw : 1 / 2 < w) ↦
          ite_eq_right_iff.mpr fun h ↦ absurd hw (not_lt_of_ge h))
  have hg_half : g (1 / 2) = 0 := by
    dsimp [g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, hF_half, mul_zero,
      Real.sqrt_zero, neg_zero]
  have hg_cont : ContinuousOn g I := fun u hu ↦ by
    by_cases hu_half : u = 1 / 2
    · subst hu_half
      have hsq_cont : ContinuousWithinAt (fun w ↦ Real.sqrt (2 * F w)) I (1 / 2) :=
        ((continuousOn_const.mul hF_cont).sqrt) (1 / 2) hhalf
      have hsq0 : Real.sqrt (2 * F (1 / 2)) = 0 := by rw [hF_half, mul_zero, Real.sqrt_zero]
      have hnorm : (fun w ↦ ‖g w‖) = fun w ↦ Real.sqrt (2 * F w) := funext fun w ↦ by
        dsimp [g]; split_ifs <;> simp [abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [ContinuousWithinAt, hg_half, tendsto_zero_iff_norm_tendsto_zero, hnorm, ← hsq0]
      exact hsq_cont.tendsto
    · exact (hd_g u ⟨hu, hu_half⟩).continuousAt.continuousWithinAt
  have h_ftc : ∀ {a b : ℝ}, a ≤ b → a ∈ I → b ∈ I → (1 / 2 : ℝ) ∉ Ioo a b →
      ∫ u in a..b, (Real.sqrt (θ u))⁻¹ = g b - g a := fun {a b} hab ha hb hno ↦ by
    have hsub : Icc a b ⊆ I := hI_conv.ordConnected.out ha hb
    have hd_oo : ∀ u ∈ Ioo a b, HasDerivAt g ((Real.sqrt (θ u))⁻¹) u := fun u hu ↦
      hd_g u ⟨hsub (Ioo_subset_Icc_self hu), fun h ↦ hno (h ▸ hu)⟩
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hg_cont.mono hsub) hd_oo
      (intervalIntegral.intervalIntegrable_deriv_of_nonneg
        (by rw [Set.uIcc_of_le hab]; exact hg_cont.mono hsub)
        (by rw [min_eq_left hab, max_eq_right hab]; exact hd_oo)
        fun _ _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hx_eq : ∀ r ∈ I, xCoord θ r = g r := fun r hr ↦ by
    rcases le_total r (1 / 2) with hle | hge
    · rw [xCoord_def, intervalIntegral.integral_symm,
        h_ftc hle hr hhalf fun h ↦ (lt_irrefl _ h.2), hg_half]; ring
    · rw [xCoord_def, h_ftc hge hhalf hr fun h ↦ (lt_irrefl _ h.1), hg_half]; ring
  have hF_sq : ∀ r ∈ I, F r = (1 / 2 : ℝ) * xCoord θ r ^ 2 := fun r hr ↦ by
    have hFr_nn : 0 ≤ F r := by
      by_cases hrh : r = 1 / 2
      · rw [hrh, hF_half]
      · exact (hF_pos r ⟨hr, hrh⟩).le
    rw [hx_eq r hr]; dsimp [g]
    split_ifs
    · rw [neg_sq, Real.sq_sqrt (mul_nonneg two_pos.le hFr_nn)]; ring
    · rw [Real.sq_sqrt (mul_nonneg two_pos.le hFr_nn)]; ring
  refine ⟨hθ_pos, hd_left, hd_right, hx_eq, hF_sq, fun r₀ hr₀ r₁ hr₁ ↦ ?_⟩
  have hpot := twoPointActionTrue_potential_form (xCoord θ r₀) (xCoord θ r₁)
  dsimp only at hpot; rw [← hF_sq r₀ hr₀, ← hF_sq r₁ hr₁] at hpot; rw [hpot]; congr 1
  by_cases h0 : r₀ = 1 / 2
  · subst h0
    have hz : xCoord θ (1 / 2) = 0 := by rw [xCoord_def, intervalIntegral.integral_same]
    rw [hz, zero_mul, hF_half, zero_mul, Real.sqrt_zero]; split_ifs <;> ring
  by_cases h1 : r₁ = 1 / 2
  · subst h1
    have hz : xCoord θ (1 / 2) = 0 := by rw [xCoord_def, intervalIntegral.integral_same]
    rw [hz, mul_zero, hF_half, mul_zero, Real.sqrt_zero]; split_ifs <;> ring
  have hsq0 : 0 < Real.sqrt (2 * F r₀) := Real.sqrt_pos.mpr (mul_pos two_pos (hF_pos r₀ ⟨hr₀, h0⟩))
  have hsq1 : 0 < Real.sqrt (2 * F r₁) := Real.sqrt_pos.mpr (mul_pos two_pos (hF_pos r₁ ⟨hr₁, h1⟩))
  have hiff : xCoord θ r₀ * xCoord θ r₁ ≤ 0 ↔
      (r₀ ≤ 1 / 2 ∧ 1 / 2 ≤ r₁) ∨ (r₁ ≤ 1 / 2 ∧ 1 / 2 ≤ r₀) := by
    rw [hx_eq r₀ hr₀, hx_eq r₁ hr₁]; dsimp [g]
    rcases lt_or_gt_of_ne h0 with hlt0 | hgt0 <;> rcases lt_or_gt_of_ne h1 with hlt1 | hgt1
    · simp only [ite_eq_left_iff.mpr (fun h ↦ absurd hlt0.le h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hlt1.le h)]
      exact ⟨fun h ↦ absurd h (not_le_of_gt (by nlinarith [mul_pos hsq0 hsq1])),
        fun h ↦ by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith⟩
    · simp only [ite_eq_left_iff.mpr (fun h ↦ absurd hlt0.le h),
        ite_eq_right_iff.mpr (fun h ↦ absurd hgt1 (not_lt_of_ge h))]
      exact ⟨fun _ ↦ Or.inl ⟨hlt0.le, hgt1.le⟩, fun _ ↦ by nlinarith⟩
    · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd hgt0 (not_lt_of_ge h)),
        ite_eq_left_iff.mpr (fun h ↦ absurd hlt1.le h)]
      exact ⟨fun _ ↦ Or.inr ⟨hlt1.le, hgt0.le⟩, fun _ ↦ by nlinarith⟩
    · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd hgt0 (not_lt_of_ge h)),
        ite_eq_right_iff.mpr (fun h ↦ absurd hgt1 (not_lt_of_ge h))]
      exact ⟨fun h ↦ absurd h (not_le_of_gt (mul_pos hsq0 hsq1)),
        fun h ↦ by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith⟩
  simp only [hiff]

/-- Explicit induced edge weight `\eqref{z-6}` for Shannon entropy (L1222). -/
noncomputable def shannonInducedWeight (r : ℝ) : ℝ :=
  2 * (Real.log 2 + r * Real.log r + (1 - r) * Real.log (1 - r)) /
    (Real.log r - Real.log (1 - r)) ^ 2

lemma shannonInducedWeight_def (r : ℝ) :
    shannonInducedWeight r =
      2 * (Real.log 2 + r * Real.log r + (1 - r) * Real.log (1 - r)) /
        (Real.log r - Real.log (1 - r)) ^ 2 := by rfl

/-- Explicit induced edge weight `\eqref{z-6}` for Rényi entropy (L1223–1225). -/
noncomputable def renyiInducedWeight (α r : ℝ) : ℝ :=
  2 * (1 - α) ^ 2 * (r ^ α + (1 - r) ^ α) ^ 2 *
      (Real.log 2 - (1 - α)⁻¹ * Real.log (r ^ α + (1 - r) ^ α)) /
    (α ^ 2 * (r ^ (α - 1) - (1 - r) ^ (α - 1)) ^ 2)

lemma renyiInducedWeight_def (α r : ℝ) :
    renyiInducedWeight α r =
      2 * (1 - α) ^ 2 * (r ^ α + (1 - r) ^ α) ^ 2 *
          (Real.log 2 - (1 - α)⁻¹ * Real.log (r ^ α + (1 - r) ^ α)) /
        (α ^ 2 * (r ^ (α - 1) - (1 - r) ^ (α - 1)) ^ 2) := by rfl

/-- Explicit induced edge weight `\eqref{z-6}` for Tsallis entropy (L1226–1228). -/
noncomputable def tsallisInducedWeight (q r : ℝ) : ℝ :=
  2 * (q - 1) * (r ^ q + (1 - r) ^ q - (2 : ℝ) ^ (1 - q)) /
    (q ^ 2 * (r ^ (q - 1) - (1 - r) ^ (q - 1)) ^ 2)

lemma tsallisInducedWeight_def (q r : ℝ) :
    tsallisInducedWeight q r =
      2 * (q - 1) * (r ^ q + (1 - r) ^ q - (2 : ℝ) ^ (1 - q)) /
        (q ^ 2 * (r ^ (q - 1) - (1 - r) ^ (q - 1)) ^ 2) := by rfl

private lemma hasDerivAt_binary_rpow_sum (p : ℝ) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    HasDerivAt (fun u ↦ u ^ p + (1 - u) ^ p) (p * (r ^ (p - 1) - (1 - r) ^ (p - 1))) r :=
  (((hasDerivAt_id r).rpow_const (Or.inl hr.1.ne')).fun_add
    (((hasDerivAt_id r).const_sub 1).rpow_const (Or.inl (sub_pos.mpr hr.2).ne'))).congr_deriv
    (by simp; ring)

private lemma binary_rpow_sub_sign {p r : ℝ} (hp1 : p ≠ 1) (hr : r ∈ Ioo 0 1) :
    (r < 1 / 2 → (r ^ (p - 1) - (1 - r) ^ (p - 1)) / (p - 1) < 0) ∧
    (1 / 2 < r → 0 < (r ^ (p - 1) - (1 - r) ^ (p - 1)) / (p - 1)) := by
  have hr1 : 0 < 1 - r := sub_pos.mpr hr.2
  rcases lt_or_gt_of_ne hp1 with hlt | hgt
  · have hp_neg : p - 1 < 0 := sub_neg.mpr hlt
    exact ⟨fun h ↦ div_neg_of_pos_of_neg
        (sub_pos.mpr (Real.rpow_lt_rpow_of_neg hr.1 (by linarith) hp_neg)) hp_neg,
      fun h ↦ div_pos_of_neg_of_neg
        (sub_neg.mpr (Real.rpow_lt_rpow_of_neg hr1 (by linarith) hp_neg)) hp_neg⟩
  · have hp_pos : 0 < p - 1 := sub_pos.mpr hgt
    exact ⟨fun h ↦ div_neg_of_neg_of_pos
        (sub_neg.mpr (Real.rpow_lt_rpow hr.1.le (by linarith) hp_pos)) hp_pos,
      fun h ↦ div_pos (sub_pos.mpr (Real.rpow_lt_rpow hr1.le (by linarith) hp_pos)) hp_pos⟩

private lemma inducedWeight_bridge {F F' θ : ℝ → ℝ}
    (hchar : ∀ r ∈ Icc 0 1, 0 ≤ F r ∧ (F r = 0 ↔ r = 1 / 2))
    (hd : ∀ r ∈ Ioo 0 1, HasDerivAt F (F' r) r)
    (hd_neg : ∀ r ∈ Ioo 0 1 ∩ Iio (1 / 2), F' r < 0)
    (hd_pos : ∀ r ∈ Ioo 0 1 ∩ Ioi (1 / 2), 0 < F' r)
    (heq : ∀ r ∈ Ioo 0 1, 2 * F r / F' r ^ 2 = θ r) :
    (∀ r ∈ Ioo 0 1, inducedWeightOfPotential F r = θ r) ∧
    (∀ r ∈ Ioo 0 1 \ {1 / 2}, 0 < θ r) ∧
    (∀ r ∈ Ioo 0 (1 / 2), HasDerivAt (fun u ↦ -Real.sqrt (2 * F u)) (Real.sqrt (θ r))⁻¹ r) ∧
    (∀ r ∈ Ioo (1 / 2) 1, HasDerivAt (fun u ↦ Real.sqrt (2 * F u)) (Real.sqrt (θ r))⁻¹ r) ∧
    (∀ r ∈ Ioo 0 1, F r = (1 / 2 : ℝ) * xCoord θ r ^ 2) := by
  have heq' : ∀ r ∈ Ioo 0 1, inducedWeightOfPotential F r = θ r := fun r hr ↦ by
    rw [inducedWeightOfPotential_def, (hd r hr).deriv]; exact heq r hr
  obtain ⟨hθ_pos, hdl, hdr, _, hF_sq, _⟩ := inducedWeightOfPotential_eq_xCoord
    (convex_Ioo 0 1) (by norm_num) (fun r hr ↦ (hd r hr).continuousAt.continuousWithinAt)
    ((hchar (1 / 2) (by norm_num)).2.mpr rfl)
    (fun r hr ↦ by
      obtain ⟨hnn, hz⟩ := hchar r ⟨hr.1.1.le, hr.1.2.le⟩
      exact lt_of_le_of_ne hnn (Ne.symm (mt hz.mp hr.2)))
    (fun r hr ↦ (hd r hr.1).differentiableAt)
    (fun r hr ↦ (hd r hr.1).deriv.symm ▸ hd_neg r hr)
    (fun r hr ↦ (hd r hr.1).deriv.symm ▸ hd_pos r hr)
  have hx_eq : ∀ r ∈ Ioo 0 1, xCoord (inducedWeightOfPotential F) r = xCoord θ r := fun r hr ↦ by
    rw [xCoord_def, xCoord_def]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [heq' u ((convex_Ioo (0 : ℝ) 1).ordConnected.uIcc_subset (by norm_num) hr hu)]
  refine ⟨heq', fun r hr ↦ heq' r hr.1 ▸ hθ_pos r hr,
    fun r hr ↦ by
      have hr01 : r ∈ Ioo 0 1 := ⟨hr.1, hr.2.trans (by norm_num)⟩
      rw [← heq' r hr01]; exact hdl r ⟨hr01, hr.2⟩,
    fun r hr ↦ by
      have hr01 : r ∈ Ioo 0 1 := ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans hr.1, hr.2⟩
      rw [← heq' r hr01]; exact hdr r ⟨hr01, hr.1⟩,
    fun r hr ↦ by rw [← hx_eq r hr]; exact hF_sq r hr⟩

/-- **Induced edge weight `\eqref{z-6}` for Shannon entropy (L1222)**:
`shannonInducedWeight` agrees with `inducedWeightOfPotential shannonTwoPointPotential` on
`(0, 1)`, is positive on `(0, 1) \ {1/2}`, and reconstructs `shannonTwoPointPotential` via
`\eqref{z-4-0}`. -/
theorem shannonInducedWeight_spec :
    (∀ r ∈ Ioo 0 1,
      inducedWeightOfPotential shannonTwoPointPotential r = shannonInducedWeight r) ∧
    (∀ r ∈ Ioo 0 1 \ {1 / 2}, 0 < shannonInducedWeight r) ∧
    (∀ r ∈ Ioo 0 (1 / 2), HasDerivAt (fun u ↦ -Real.sqrt (2 * shannonTwoPointPotential u))
      (Real.sqrt (shannonInducedWeight r))⁻¹ r) ∧
    (∀ r ∈ Ioo (1 / 2) 1, HasDerivAt (fun u ↦ Real.sqrt (2 * shannonTwoPointPotential u))
      (Real.sqrt (shannonInducedWeight r))⁻¹ r) ∧
    (∀ r ∈ Ioo 0 1,
      shannonTwoPointPotential r = (1 / 2 : ℝ) * xCoord shannonInducedWeight r ^ 2) := by
  refine inducedWeight_bridge (fun _ hr ↦ shannonTwoPointPotential_nonneg_and_eq_zero_iff hr)
    (fun r hr ↦ by
      have hr1 : 1 - r ≠ 0 := (sub_pos.mpr hr.2).ne'
      rw [show shannonTwoPointPotential =
          fun u ↦ Real.log 2 + u * Real.log u + (1 - u) * Real.log (1 - u) from
        funext shannonTwoPointPotential_def]
      have h1 := (hasDerivAt_id r).fun_mul (Real.hasDerivAt_log hr.1.ne')
      have h2 : HasDerivAt (fun u ↦ (1 - u) * Real.log (1 - u))
          (-1 * Real.log (1 - r) + (1 - r) * ((1 - r)⁻¹ * -1)) r :=
        ((hasDerivAt_id r).const_sub 1).fun_mul
          ((Real.hasDerivAt_log hr1).comp r ((hasDerivAt_id r).const_sub 1))
      exact ((h1.const_add (Real.log 2)).fun_add h2).congr_deriv
        (by simp only [id_eq]; field_simp [hr.1.ne', hr1]; ring))
    (fun r hr ↦ sub_neg.mpr (Real.log_lt_log hr.1.1 (by linarith [mem_Iio.mp hr.2])))
    (fun r hr ↦ sub_pos.mpr
      (Real.log_lt_log (sub_pos.mpr hr.1.2) (by linarith [mem_Ioi.mp hr.2])))
    (fun r _ ↦ by rw [shannonTwoPointPotential_def, shannonInducedWeight_def])

/-- **Induced edge weight `\eqref{z-6}` for Rényi entropy (L1223–1225)**:
for `α > 0, α ≠ 1`, `renyiInducedWeight α` agrees with
`inducedWeightOfPotential (renyiTwoPointPotential α)` on `(0, 1)`, is positive on
`(0, 1) \ {1/2}`, and reconstructs `renyiTwoPointPotential α` via `\eqref{z-4-0}`. -/
theorem renyiInducedWeight_spec {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) :
    (∀ r ∈ Ioo 0 1,
      inducedWeightOfPotential (renyiTwoPointPotential α) r = renyiInducedWeight α r) ∧
    (∀ r ∈ Ioo 0 1 \ {1 / 2}, 0 < renyiInducedWeight α r) ∧
    (∀ r ∈ Ioo 0 (1 / 2), HasDerivAt (fun u ↦ -Real.sqrt (2 * renyiTwoPointPotential α u))
      (Real.sqrt (renyiInducedWeight α r))⁻¹ r) ∧
    (∀ r ∈ Ioo (1 / 2) 1, HasDerivAt (fun u ↦ Real.sqrt (2 * renyiTwoPointPotential α u))
      (Real.sqrt (renyiInducedWeight α r))⁻¹ r) ∧
    (∀ r ∈ Ioo 0 1,
      renyiTwoPointPotential α r = (1 / 2 : ℝ) * xCoord (renyiInducedWeight α) r ^ 2) := by
  have hsum : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < r ^ α + (1 - r) ^ α := fun r hr ↦
    add_pos (Real.rpow_pos_of_pos hr.1 α) (Real.rpow_pos_of_pos (sub_pos.mpr hr.2) α)
  refine inducedWeight_bridge
    (fun _ hr ↦ renyiTwoPointPotential_nonneg_and_eq_zero_iff hα0 hα1 hr)
    (fun r hr ↦ by
      rw [show renyiTwoPointPotential α =
          fun u ↦ Real.log 2 - (1 - α)⁻¹ * Real.log (u ^ α + (1 - u) ^ α) from
        funext (renyiTwoPointPotential_def α)]
      have hlog := (Real.hasDerivAt_log (hsum r hr).ne').comp r (hasDerivAt_binary_rpow_sum α hr)
      refine ((hlog.const_mul (1 - α)⁻¹).const_sub (Real.log 2)).congr_deriv ?_
      field_simp [sub_ne_zero.mpr hα1, sub_ne_zero.mpr hα1.symm, (hsum r hr).ne']; ring)
    (fun r hr ↦ mul_neg_of_pos_of_neg (div_pos hα0 (hsum r hr.1))
      ((binary_rpow_sub_sign hα1 hr.1).1 hr.2))
    (fun r hr ↦ mul_pos (div_pos hα0 (hsum r hr.1)) ((binary_rpow_sub_sign hα1 hr.1).2 hr.2))
    fun r hr ↦ by
      rw [renyiTwoPointPotential_def, renyiInducedWeight_def]
      field_simp [hα0.ne', sub_ne_zero.mpr hα1, sub_ne_zero.mpr hα1.symm, (hsum r hr).ne']; ring

/-- **Induced edge weight `\eqref{z-6}` for Tsallis entropy (L1226–1228)**:
for `q > 1` (and indeed `q > 0, q ≠ 1`), `tsallisInducedWeight q` agrees with
`inducedWeightOfPotential (tsallisTwoPointPotential q)` on `(0, 1)`, is positive on
`(0, 1) \ {1/2}`, and reconstructs `tsallisTwoPointPotential q` via `\eqref{z-4-0}`. -/
theorem tsallisInducedWeight_spec {q : ℝ} (hq : 1 < q) :
    (∀ r ∈ Ioo 0 1,
      inducedWeightOfPotential (tsallisTwoPointPotential q) r = tsallisInducedWeight q r) ∧
    (∀ r ∈ Ioo 0 1 \ {1 / 2}, 0 < tsallisInducedWeight q r) ∧
    (∀ r ∈ Ioo 0 (1 / 2), HasDerivAt (fun u ↦ -Real.sqrt (2 * tsallisTwoPointPotential q u))
      (Real.sqrt (tsallisInducedWeight q r))⁻¹ r) ∧
    (∀ r ∈ Ioo (1 / 2) 1, HasDerivAt (fun u ↦ Real.sqrt (2 * tsallisTwoPointPotential q u))
      (Real.sqrt (tsallisInducedWeight q r))⁻¹ r) ∧
    (∀ r ∈ Ioo 0 1,
      tsallisTwoPointPotential q r = (1 / 2 : ℝ) * xCoord (tsallisInducedWeight q) r ^ 2) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : q ≠ 1 := hq.ne'
  refine inducedWeight_bridge
    (fun _ hr ↦ tsallisTwoPointPotential_nonneg_and_eq_zero_iff hq0 hq1 hr)
    (fun r hr ↦ by
      rw [show tsallisTwoPointPotential q =
          fun u ↦ (u ^ q + (1 - u) ^ q - (2 : ℝ) ^ (1 - q)) / (q - 1) from
        funext (tsallisTwoPointPotential_def q)]
      refine (((hasDerivAt_binary_rpow_sum q hr).sub_const _).div_const (q - 1)).congr_deriv ?_
      ring)
    (fun r hr ↦ mul_neg_of_pos_of_neg hq0 ((binary_rpow_sub_sign hq1 hr.1).1 hr.2))
    (fun r hr ↦ mul_pos hq0 ((binary_rpow_sub_sign hq1 hr.1).2 hr.2))
    fun r _ ↦ by
      rw [tsallisTwoPointPotential_def, tsallisInducedWeight_def]
      field_simp [hq0.ne', sub_ne_zero.mpr hq1]

end EntropyExamples

end Papers.arxiv_2203_00142
