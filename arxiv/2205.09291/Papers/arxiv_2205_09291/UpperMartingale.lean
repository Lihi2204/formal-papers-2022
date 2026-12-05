module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amarjit Budhiraja, Adam Waterbury, "Empirical Measure Large Deviations for Reinforced Chains on
Finite Spaces", arXiv:2205.09291 (v1), https://arxiv.org/abs/2205.09291. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.RandomMeasure.VagueConvergence
public import Papers.arxiv_2205_09291.LowerConstruction

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Ramp Test Functions and Martingale $L^2$ Estimate (`lemchar`)

This module formalizes the smoothed cutoff test functions and the martingale-difference $L^2$
distance estimate needed for Lemma 7 of Budhiraja and Waterbury
(`arXiv:2205.09291v1`):

1. **Piecewise-linear ramp test functions and Fubini layer identities**:
   `rampFun`, `rampSumCc`, `rampProdBCF`, `rampProdCc`, `rampExpProdCc`, together with the layer
   formula `integral_rampProdBCF_eq_layer` and dominated convergence lemmas
   `tendsto_integral_rampProdBCF_prob` and `tendsto_integral_rampProdCc_locallyFinite`.
2. **Martingale-difference $L^2$ bound (`eq:squaredistmartdiff1`)**:
   `integral_sq_sub_gammaMeasure_betaMeasure_le` and `integral_sq_rampProd_gamma_sub_beta_le`,
   proving `E[(γ^n({x} × [0, t]) - β^n({x} × [0, t]))^2] ≤ 4 / n` and its ramp-smoothed version.

## Main declarations

- `Papers.arxiv_2205_09291.rampFun`, `rampSumCc`, `rampProdBCF`, `rampProdCc`, `rampExpProdCc`
- `Papers.arxiv_2205_09291.integral_rampProdBCF_eq_layer`,
  `Papers.arxiv_2205_09291.tendsto_integral_rampProdBCF_prob`,
  `Papers.arxiv_2205_09291.tendsto_integral_rampProdCc_locallyFinite`
- `Papers.arxiv_2205_09291.integral_sq_sub_gammaMeasure_betaMeasure_le`,
  `Papers.arxiv_2205_09291.integral_sq_rampProd_gamma_sub_beta_le`

## Source correspondence

- Section 2.1 ( (c)–(e), , ):
  `integral_sq_sub_gammaMeasure_betaMeasure_le`, `integral_sq_rampProd_gamma_sub_beta_le`, and the
  `rampProdBCF` / `rampProdCc` / `rampExpProdCc` test-function lemmas.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal BoundedContinuousFunction CompactlySupported

namespace Papers.arxiv_2205_09291

/-! ### 1. Piecewise-Linear Ramp Test Functions and Fubini Layer Identities -/

section RampTestFunctions

variable {d : ℕ}

/-- Piecewise-linear cutoff function equal to `1` on `[0, q]`, `0` on `[q + (m + 1)⁻¹, ∞)`,
and decreasing linearly on `[q, q + (m + 1)⁻¹]`. -/
@[expose] noncomputable def rampFun (q : ℚ≥0) (m : ℕ) (s : ℝ≥0) : ℝ :=
  max 0 (min 1 (1 - ((s : ℝ) - (q : ℝ)) * ((m : ℝ) + 1)))

/-- Unfolding formula for `rampFun`. -/
lemma rampFun_def (q : ℚ≥0) (m : ℕ) (s : ℝ≥0) :
    rampFun q m s = max 0 (min 1 (1 - ((s : ℝ) - (q : ℝ)) * ((m : ℝ) + 1))) :=
  rfl

/-- `rampFun` is everywhere nonnegative. -/
lemma rampFun_nonneg (q : ℚ≥0) (m : ℕ) (s : ℝ≥0) : 0 ≤ rampFun q m s :=
  le_max_left _ _

/-- `rampFun` never exceeds `1`. -/
lemma rampFun_le_one (q : ℚ≥0) (m : ℕ) (s : ℝ≥0) : rampFun q m s ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

/-- `rampFun q m` equals `1` on `[0, q]`. -/
lemma rampFun_eq_one_of_le (q : ℚ≥0) (m : ℕ) {s : ℝ≥0} (hs : s ≤ (q : ℝ≥0)) :
    rampFun q m s = 1 := by
  have hs' : (s : ℝ) ≤ (q : ℝ) := by exact_mod_cast hs
  have h1 : 1 ≤ 1 - ((s : ℝ) - (q : ℝ)) * ((m : ℝ) + 1) := by
    have hm : 0 ≤ ((m : ℝ) + 1) := by positivity
    nlinarith
  simp [rampFun_def, min_eq_left h1]

/-- `rampFun q m` vanishes on `[q + (m + 1)⁻¹, ∞)`. -/
lemma rampFun_eq_zero_of_ge (q : ℚ≥0) (m : ℕ) {s : ℝ≥0}
    (hs : (q : ℝ) + ((m : ℝ) + 1)⁻¹ ≤ (s : ℝ)) : rampFun q m s = 0 := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hle : 1 - ((s : ℝ) - (q : ℝ)) * ((m : ℝ) + 1) ≤ 0 := by
    have hmul : 1 ≤ ((s : ℝ) - (q : ℝ)) * ((m : ℝ) + 1) := by
      have : ((m : ℝ) + 1)⁻¹ ≤ (s : ℝ) - (q : ℝ) := by linarith
      calc
        (1 : ℝ) = ((m : ℝ) + 1)⁻¹ * ((m : ℝ) + 1) := (inv_mul_cancel₀ hm.ne').symm
        _ ≤ ((s : ℝ) - (q : ℝ)) * ((m : ℝ) + 1) := mul_le_mul_of_nonneg_right this hm.le
    linarith
  simp [rampFun_def, min_eq_right (hle.trans zero_le_one), max_eq_left hle]

/-- Layer-cake identity expressing `rampFun q m s` as the average of `1_{s ≤ u}` over
`u ∈ [q, q + (m + 1)⁻¹]`. -/
theorem rampFun_eq_integral_Iic (q : ℚ≥0) (m : ℕ) (s : ℝ≥0) :
    rampFun q m s =
      ((m : ℝ) + 1) *
        ∫ u in (q : ℝ)..((q : ℝ) + ((m : ℝ) + 1)⁻¹), if (s : ℝ) ≤ u then (1 : ℝ) else 0 := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hq_le : (q : ℝ) ≤ (q : ℝ) + ((m : ℝ) + 1)⁻¹ := by linarith [inv_pos.mpr hm]
  have hint_ind (a b : ℝ) :
      IntervalIntegrable (fun u : ℝ ↦ if (s : ℝ) ≤ u then (1 : ℝ) else 0) volume a b :=
    intervalIntegrable_of_bound_on
      (measurable_const.ite measurableSet_Ici measurable_const) (C := 1) fun _ _ ↦ by
      split_ifs <;> norm_num
  rcases le_or_gt (s : ℝ) (q : ℝ) with hsq | hqs
  · have hcongr :
        ∫ u in (q : ℝ)..((q : ℝ) + ((m : ℝ) + 1)⁻¹), (if (s : ℝ) ≤ u then (1 : ℝ) else 0) =
          ∫ _ in (q : ℝ)..((q : ℝ) + ((m : ℝ) + 1)⁻¹), (1 : ℝ) :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [Set.uIcc_of_le hq_le] at hu
        exact ite_eq_left_iff.mpr fun h ↦ (h (hsq.trans hu.1)).elim
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one, add_sub_cancel_left,
      mul_inv_cancel₀ hm.ne', rampFun_eq_one_of_le q m (by exact_mod_cast hsq)]
  · rcases lt_or_ge (s : ℝ) ((q : ℝ) + ((m : ℝ) + 1)⁻¹) with hsb | hbs
    · have hleft :
          ∫ u in (q : ℝ)..(s : ℝ), (if (s : ℝ) ≤ u then (1 : ℝ) else 0) = 0 := by
        rw [intervalIntegral.integral_of_le hqs.le]
        have hae : ∀ᵐ u ∂volume, u ≠ (s : ℝ) := by rw [ae_iff]; simp
        have hzero : ∫ u in Set.Ioc (q : ℝ) (s : ℝ), (if (s : ℝ) ≤ u then (1 : ℝ) else 0) =
            ∫ _ in Set.Ioc (q : ℝ) (s : ℝ), (0 : ℝ) := by
          refine setIntegral_congr_ae measurableSet_Ioc ?_
          filter_upwards [hae] with u hus hu
          exact ite_eq_right_iff.mpr fun h ↦ (not_le.mpr (lt_of_le_of_ne hu.2 hus) h).elim
        rw [hzero, integral_zero]
      have hright :
          ∫ u in (s : ℝ)..((q : ℝ) + ((m : ℝ) + 1)⁻¹), (if (s : ℝ) ≤ u then (1 : ℝ) else 0) =
            (q : ℝ) + ((m : ℝ) + 1)⁻¹ - (s : ℝ) := by
        have hcongr :
            ∫ u in (s : ℝ)..((q : ℝ) + ((m : ℝ) + 1)⁻¹), (if (s : ℝ) ≤ u then (1 : ℝ) else 0) =
              ∫ _ in (s : ℝ)..((q : ℝ) + ((m : ℝ) + 1)⁻¹), (1 : ℝ) :=
          intervalIntegral.integral_congr fun u hu ↦ by
            rw [Set.uIcc_of_le hsb.le] at hu
            exact ite_eq_left_iff.mpr fun h ↦ (h hu.1).elim
        rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint_ind _ _) (hint_ind _ _),
        hleft, zero_add, hright]
      have hlin : ((m : ℝ) + 1) * ((q : ℝ) + ((m : ℝ) + 1)⁻¹ - (s : ℝ)) =
          1 - ((s : ℝ) - (q : ℝ)) * ((m : ℝ) + 1) := by
        calc
          ((m : ℝ) + 1) * ((q : ℝ) + ((m : ℝ) + 1)⁻¹ - (s : ℝ))
              = ((m : ℝ) + 1) * ((m : ℝ) + 1)⁻¹ - ((s : ℝ) - (q : ℝ)) * ((m : ℝ) + 1) := by ring
          _ = 1 - ((s : ℝ) - (q : ℝ)) * ((m : ℝ) + 1) := by rw [mul_inv_cancel₀ hm.ne']
      have hbd1 : 1 - ((s : ℝ) - (q : ℝ)) * ((m : ℝ) + 1) ≤ 1 := by
        have : 0 ≤ ((s : ℝ) - (q : ℝ)) * ((m : ℝ) + 1) := mul_nonneg (by linarith) hm.le
        linarith
      have hbd0 : 0 ≤ 1 - ((s : ℝ) - (q : ℝ)) * ((m : ℝ) + 1) := by
        have hlt : ((s : ℝ) - (q : ℝ)) < ((m : ℝ) + 1)⁻¹ := by linarith
        have hmul : ((s : ℝ) - (q : ℝ)) * ((m : ℝ) + 1) ≤ ((m : ℝ) + 1)⁻¹ * ((m : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hlt.le hm.le
        rw [inv_mul_cancel₀ hm.ne'] at hmul
        linarith
      rw [hlin, rampFun_def, min_eq_right hbd1, max_eq_right hbd0]
    · have hcongr :
          ∫ u in (q : ℝ)..((q : ℝ) + ((m : ℝ) + 1)⁻¹), (if (s : ℝ) ≤ u then (1 : ℝ) else 0) =
            ∫ _ in (q : ℝ)..((q : ℝ) + ((m : ℝ) + 1)⁻¹), (0 : ℝ) := by
        rw [intervalIntegral.integral_of_le hq_le, intervalIntegral.integral_of_le hq_le]
        have hae : ∀ᵐ u ∂volume, u ≠ (q : ℝ) + ((m : ℝ) + 1)⁻¹ := by rw [ae_iff]; simp
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        filter_upwards [hae] with u hub hu
        have hlt : u < (s : ℝ) := (lt_of_le_of_ne hu.2 hub).trans_le hbs
        exact ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hlt h).elim
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_zero, mul_zero,
        rampFun_eq_zero_of_ge q m hbs]

/-- Continuity of `rampFun q m`. -/
lemma continuous_rampFun (q : ℚ≥0) (m : ℕ) : Continuous (rampFun q m) :=
  continuous_const.max (continuous_const.min (continuous_const.sub
    (((NNReal.continuous_coe.sub continuous_const).mul continuous_const))))

/-- Pointwise convergence `rampFun q m s → 1_{s ≤ q}` as `m → ∞`. -/
lemma tendsto_rampFun_atTop (q : ℚ≥0) (s : ℝ≥0) :
    Tendsto (fun m : ℕ ↦ rampFun q m s) atTop (𝓝 (if s ≤ (q : ℝ≥0) then (1 : ℝ) else 0)) := by
  by_cases hs : s ≤ (q : ℝ≥0)
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hs).elim]
    exact tendsto_const_nhds.congr fun m ↦ (rampFun_eq_one_of_le q m hs).symm
  · rw [ite_eq_right_iff.mpr fun h ↦ (hs h).elim]
    have hgt : (q : ℝ) < (s : ℝ) := by exact_mod_cast (not_le.mp hs)
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop M] with m hmM
    have hge : (q : ℝ) + ((m : ℝ) + 1)⁻¹ ≤ (s : ℝ) := by
      have hinv : ((m : ℝ) + 1)⁻¹ ≤ 1 / ((M : ℝ) + 1) := by
        rw [one_div]; exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmM 1)
      linarith
    exact (rampFun_eq_zero_of_ge q m hge).symm

/-- Compactly supported continuous test function `(x, s) ↦ rampFun q m s` on `Fin d × ℝ≥0`
(summing over all states `x`). -/
@[expose] noncomputable def rampSumCc (q : ℚ≥0) (m : ℕ) : C_c(Fin d × ℝ≥0, ℝ) where
  toFun p := rampFun q m p.2
  continuous_toFun := (continuous_rampFun q m).comp continuous_snd
  hasCompactSupport' := by
    let T : ℝ≥0 := (q : ℝ≥0) + 1
    have hIic : Set.Iic T = Set.Icc (0 : ℝ≥0) T := by ext s; simp
    have hcpt : IsCompact ((Set.univ : Set (Fin d)) ×ˢ Set.Iic T) := by
      rw [hIic]; exact isCompact_univ.prod isCompact_Icc
    refine HasCompactSupport.of_support_subset_isCompact hcpt fun ⟨x, s⟩ hs ↦ ?_
    refine ⟨Set.mem_univ x, Set.mem_Iic.mpr ?_⟩
    by_contra hnot
    push Not at hnot
    have hT_coe : (T : ℝ) = (q : ℝ) + 1 := by
      change (((q : ℝ≥0) + 1 : ℝ≥0) : ℝ) = (q : ℝ) + 1
      push_cast; rfl
    have hs' : (q : ℝ) + 1 < (s : ℝ) := hT_coe ▸ NNReal.coe_lt_coe.mpr hnot
    have hinv : ((m : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hge : (q : ℝ) + ((m : ℝ) + 1)⁻¹ ≤ (s : ℝ) := by linarith
    exact hs (rampFun_eq_zero_of_ge q m hge)

@[simp]
lemma rampSumCc_apply (q : ℚ≥0) (m : ℕ) (p : Fin d × ℝ≥0) :
    rampSumCc (d := d) q m p = rampFun q m p.2 := rfl

/-- Bounded continuous coordinate ramp test function `(y, s) ↦ 1_{y = x} * rampFun q m s`. -/
@[expose] noncomputable def rampProdBCF (x : Fin d) (q : ℚ≥0) (m : ℕ) :
    BoundedContinuousFunction (Fin d × ℝ≥0) ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun p ↦ (if p.1 = x then (1 : ℝ) else 0) * rampFun q m p.2,
      ((continuous_of_discreteTopology (f := fun y : Fin d ↦ if y = x then (1 : ℝ) else 0)).comp
        continuous_fst).mul ((continuous_rampFun q m).comp continuous_snd)⟩
    1
    fun p r ↦ by
      have hbd (z : Fin d × ℝ≥0) :
          0 ≤ (if z.1 = x then (1 : ℝ) else 0) * rampFun q m z.2 ∧
          (if z.1 = x then (1 : ℝ) else 0) * rampFun q m z.2 ≤ 1 := by
        by_cases hzx : z.1 = x
        · simp only [hzx, ↓reduceIte, one_mul]
          exact ⟨rampFun_nonneg q m z.2, rampFun_le_one q m z.2⟩
        · simp only [hzx, ↓reduceIte, zero_mul]
          exact ⟨le_rfl, zero_le_one⟩
      change dist ((if p.1 = x then (1 : ℝ) else 0) * rampFun q m p.2)
        ((if r.1 = x then (1 : ℝ) else 0) * rampFun q m r.2) ≤ 1
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [(hbd p).1, (hbd r).2], by linarith [(hbd p).2, (hbd r).1]⟩

@[simp]
lemma rampProdBCF_apply (x : Fin d) (q : ℚ≥0) (m : ℕ) (p : Fin d × ℝ≥0) :
    rampProdBCF x q m p = (if p.1 = x then (1 : ℝ) else 0) * rampFun q m p.2 := rfl

/-- Compactly supported coordinate ramp test function `(y, s) ↦ 1_{y = x} * rampFun q m s`. -/
@[expose] noncomputable def rampProdCc (x : Fin d) (q : ℚ≥0) (m : ℕ) : C_c(Fin d × ℝ≥0, ℝ) where
  toFun p := (if p.1 = x then (1 : ℝ) else 0) * rampFun q m p.2
  continuous_toFun :=
    ((continuous_of_discreteTopology (f := fun y : Fin d ↦ if y = x then (1 : ℝ) else 0)).comp
      continuous_fst).mul ((continuous_rampFun q m).comp continuous_snd)
  hasCompactSupport' := by
    let T : ℝ≥0 := (q : ℝ≥0) + 1
    have hIic : Set.Iic T = Set.Icc (0 : ℝ≥0) T := by ext s; simp
    have hcpt : IsCompact ((Set.univ : Set (Fin d)) ×ˢ Set.Iic T) := by
      rw [hIic]; exact isCompact_univ.prod isCompact_Icc
    refine HasCompactSupport.of_support_subset_isCompact hcpt fun ⟨y, s⟩ hs ↦ ?_
    refine ⟨Set.mem_univ y, Set.mem_Iic.mpr ?_⟩
    by_contra hnot
    push Not at hnot
    have hT_coe : (T : ℝ) = (q : ℝ) + 1 := by
      change (((q : ℝ≥0) + 1 : ℝ≥0) : ℝ) = (q : ℝ) + 1
      push_cast; rfl
    have hs' : (q : ℝ) + 1 < (s : ℝ) := hT_coe ▸ NNReal.coe_lt_coe.mpr hnot
    have hinv : ((m : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hge : (q : ℝ) + ((m : ℝ) + 1)⁻¹ ≤ (s : ℝ) := by linarith
    exact hs (by simp [rampFun_eq_zero_of_ge q m hge])

@[simp]
lemma rampProdCc_apply (x : Fin d) (q : ℚ≥0) (m : ℕ) (p : Fin d × ℝ≥0) :
    rampProdCc x q m p = (if p.1 = x then (1 : ℝ) else 0) * rampFun q m p.2 := rfl

/-- Compactly supported exponentially weighted coordinate ramp test function
`(y, s) ↦ 1_{y = x} * exp (-s) * rampFun q m s`. -/
@[expose] noncomputable def rampExpProdCc (x : Fin d) (q : ℚ≥0) (m : ℕ) :
    C_c(Fin d × ℝ≥0, ℝ) where
  toFun p := (if p.1 = x then (1 : ℝ) else 0) * (Real.exp (-(p.2 : ℝ)) * rampFun q m p.2)
  continuous_toFun :=
    ((continuous_of_discreteTopology (f := fun y : Fin d ↦ if y = x then (1 : ℝ) else 0)).comp
      continuous_fst).mul ((Real.continuous_exp.comp (NNReal.continuous_coe.comp
      continuous_snd).neg).mul ((continuous_rampFun q m).comp continuous_snd))
  hasCompactSupport' := by
    let T : ℝ≥0 := (q : ℝ≥0) + 1
    have hIic : Set.Iic T = Set.Icc (0 : ℝ≥0) T := by ext s; simp
    have hcpt : IsCompact ((Set.univ : Set (Fin d)) ×ˢ Set.Iic T) := by
      rw [hIic]; exact isCompact_univ.prod isCompact_Icc
    refine HasCompactSupport.of_support_subset_isCompact hcpt fun ⟨y, s⟩ hs ↦ ?_
    refine ⟨Set.mem_univ y, Set.mem_Iic.mpr ?_⟩
    by_contra hnot
    push Not at hnot
    have hT_coe : (T : ℝ) = (q : ℝ) + 1 := by
      change (((q : ℝ≥0) + 1 : ℝ≥0) : ℝ) = (q : ℝ) + 1
      push_cast; rfl
    have hs' : (q : ℝ) + 1 < (s : ℝ) := hT_coe ▸ NNReal.coe_lt_coe.mpr hnot
    have hinv : ((m : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hge : (q : ℝ) + ((m : ℝ) + 1)⁻¹ ≤ (s : ℝ) := by linarith
    exact hs (by simp [rampFun_eq_zero_of_ge q m hge])

@[simp]
lemma rampExpProdCc_apply (x : Fin d) (q : ℚ≥0) (m : ℕ) (p : Fin d × ℝ≥0) :
    rampExpProdCc x q m p =
      (if p.1 = x then (1 : ℝ) else 0) * (Real.exp (-(p.2 : ℝ)) * rampFun q m p.2) := rfl

/-- Fubini layer identity for any probability measure `μ : ProbabilityMeasure (Fin d × ℝ≥0)`:
`∫ rampProdBCF x q m dμ = (m + 1) * ∫ u in q..q + (m + 1)⁻¹, μ.real ({x} ×ˢ Iic u.toNNReal)`. -/
theorem integral_rampProdBCF_eq_layer (μ : ProbabilityMeasure (Fin d × ℝ≥0))
    (x : Fin d) (q : ℚ≥0) (m : ℕ) :
    ∫ p, rampProdBCF x q m p ∂(μ : Measure (Fin d × ℝ≥0)) =
      ((m : ℝ) + 1) *
        ∫ u in (q : ℝ)..((q : ℝ) + ((m : ℝ) + 1)⁻¹),
          (μ : Measure (Fin d × ℝ≥0)).real ({x} ×ˢ Set.Iic u.toNNReal) := by
  let a : ℝ := (q : ℝ)
  let b : ℝ := (q : ℝ) + ((m : ℝ) + 1)⁻¹
  have hab : a ≤ b := by
    dsimp only [a, b]; linarith [show (0 : ℝ) < ((m : ℝ) + 1)⁻¹ by positivity]
  let ν : Measure ℝ := volume.restrict (Set.Ioc a b)
  have hν_fin : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  let g : (Fin d × ℝ≥0) → ℝ → ℝ :=
    fun p u ↦ if p.1 = x ∧ (p.2 : ℝ) ≤ u then (1 : ℝ) else 0
  have hm_g : Measurable (Function.uncurry g) := by
    have hs : MeasurableSet {z : (Fin d × ℝ≥0) × ℝ | z.1.1 = x ∧ (z.1.2 : ℝ) ≤ z.2} :=
      ((measurableSet_singleton x).preimage (measurable_fst.comp measurable_fst)).inter
        (measurableSet_le (measurable_subtype_coe.comp (measurable_snd.comp measurable_fst))
          measurable_snd)
    exact measurable_const.ite hs measurable_const
  have hint_g : Integrable (Function.uncurry g) ((μ : Measure (Fin d × ℝ≥0)).prod ν) :=
    Integrable.of_bound hm_g.aestronglyMeasurable 1 (Eventually.of_forall fun _ ↦ by
      dsimp only [Function.uncurry, g]; split_ifs <;> norm_num)
  have hfub := MeasureTheory.integral_integral_swap hint_g
  have hL : ∫ p : Fin d × ℝ≥0, ∫ u : ℝ, g p u ∂ν ∂(μ : Measure (Fin d × ℝ≥0)) =
      ((m : ℝ) + 1)⁻¹ * ∫ p, rampProdBCF x q m p ∂(μ : Measure (Fin d × ℝ≥0)) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hinner (p : Fin d × ℝ≥0) :
        ∫ u : ℝ, g p u ∂ν = ((m : ℝ) + 1)⁻¹ * rampProdBCF x q m p := by
      by_cases hpx : p.1 = x
      · simp only [g, hpx, true_and, rampProdBCF_apply, ↓reduceIte, one_mul,
          rampFun_eq_integral_Iic, ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
        rw [← intervalIntegral.integral_of_le hab]
      · have h0 : (fun u : ℝ ↦ g p u) = 0 := funext fun u ↦
          ite_eq_right_iff.mpr fun h ↦ (hpx h.1).elim
        simp [h0, rampProdBCF_apply, hpx]
    simp_rw [hinner, integral_const_mul]
  have hR : ∫ u : ℝ, ∫ p : Fin d × ℝ≥0, g p u ∂(μ : Measure (Fin d × ℝ≥0)) ∂ν =
      ∫ u in (a)..(b), (μ : Measure (Fin d × ℝ≥0)).real ({x} ×ˢ Set.Iic u.toNNReal) := by
    have hinner (u : ℝ) (hu : u ∈ Set.Ioc a b) :
        ∫ p : Fin d × ℝ≥0, g p u ∂(μ : Measure (Fin d × ℝ≥0)) =
          (μ : Measure (Fin d × ℝ≥0)).real ({x} ×ˢ Set.Iic u.toNNReal) := by
      have hu0 : 0 ≤ u := (NNReal.coe_nonneg q).trans hu.1.le
      have hset : {p : Fin d × ℝ≥0 | p.1 = x ∧ (p.2 : ℝ) ≤ u} = {x} ×ˢ Set.Iic u.toNNReal := by
        ext ⟨y, s⟩
        simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Iic,
          ← NNReal.coe_le_coe, Real.coe_toNNReal u hu0]
      have hg_ind : (fun p ↦ g p u) = Set.indicator ({x} ×ˢ Set.Iic u.toNNReal) (fun _ ↦ 1) := by
        ext p; simp only [g, Set.indicator_apply, ← hset]; rfl
      rw [hg_ind, integral_indicator ((measurableSet_singleton x).prod measurableSet_Iic),
        setIntegral_const, smul_eq_mul, mul_one]
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_congr_fun measurableSet_Ioc hinner
  have hfub' : ((m : ℝ) + 1)⁻¹ * ∫ p, rampProdBCF x q m p ∂(μ : Measure (Fin d × ℝ≥0)) =
      ∫ u in (a)..(b), (μ : Measure (Fin d × ℝ≥0)).real ({x} ×ˢ Set.Iic u.toNNReal) := by
    rw [← hL, ← hR, hfub]
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  calc
    ∫ p, rampProdBCF x q m p ∂(μ : Measure (Fin d × ℝ≥0))
        = ((m : ℝ) + 1) *
            (((m : ℝ) + 1)⁻¹ * ∫ p, rampProdBCF x q m p ∂(μ : Measure (Fin d × ℝ≥0))) := by
          rw [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul]
    _ = ((m : ℝ) + 1) * ∫ u in (a)..(b),
          (μ : Measure (Fin d × ℝ≥0)).real ({x} ×ˢ Set.Iic u.toNNReal) := by rw [hfub']

/-- Dominated convergence for `rampProdBCF` under any probability measure on `Fin d × ℝ≥0`:
`∫ rampProdBCF x q m dμ → μ.real ({x} ×ˢ Set.Iic q)` as `m → ∞`. -/
theorem tendsto_integral_rampProdBCF_prob (μ : ProbabilityMeasure (Fin d × ℝ≥0))
    (x : Fin d) (q : ℚ≥0) :
    Tendsto (fun m : ℕ ↦ ∫ p, rampProdBCF x q m p ∂(μ : Measure (Fin d × ℝ≥0))) atTop
      (𝓝 ((μ : Measure (Fin d × ℝ≥0)).real ({x} ×ˢ Set.Iic (q : ℝ≥0)))) := by
  have hind : (μ : Measure (Fin d × ℝ≥0)).real ({x} ×ˢ Set.Iic (q : ℝ≥0)) =
      ∫ p : Fin d × ℝ≥0,
        (if p.1 = x ∧ p.2 ≤ (q : ℝ≥0) then (1 : ℝ) else 0) ∂(μ : Measure (Fin d × ℝ≥0)) := by
    have heq : (fun p : Fin d × ℝ≥0 ↦ if p.1 = x ∧ p.2 ≤ (q : ℝ≥0) then (1 : ℝ) else 0) =
        Set.indicator ({x} ×ˢ Set.Iic (q : ℝ≥0)) (fun _ ↦ 1) := by
      ext ⟨y, s⟩; simp [Set.indicator_apply]
    rw [heq, integral_indicator ((measurableSet_singleton x).prod measurableSet_Iic),
      setIntegral_const, smul_eq_mul, mul_one]
  rw [hind]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ (integrable_const 1) ?_ ?_
  · exact fun m ↦ (rampProdBCF x q m).continuous.measurable.aestronglyMeasurable
  · refine fun m ↦ Eventually.of_forall fun p ↦ ?_
    rw [Real.norm_eq_abs, abs_le]
    by_cases hpx : p.1 = x
    · simp only [rampProdBCF_apply, hpx, ↓reduceIte, one_mul]
      exact ⟨by linarith [rampFun_nonneg q m p.2], rampFun_le_one q m p.2⟩
    · simp [rampProdBCF_apply, hpx]
  · refine Eventually.of_forall fun ⟨y, s⟩ ↦ ?_
    by_cases hyx : y = x
    · simp only [rampProdBCF_apply, hyx, ↓reduceIte, one_mul, true_and]
      exact tendsto_rampFun_atTop q s
    · simp [rampProdBCF_apply, hyx]

/-- Dominated convergence for `rampProdCc` under any locally finite measure `Λ` finite on
`Set.univ ×ˢ Set.Iic (q + 1)`. -/
theorem tendsto_integral_rampProdCc_locallyFinite (Λ : LocallyFiniteMeasure (Fin d × ℝ≥0))
    (x : Fin d) (q : ℚ≥0)
    (hfin : (Λ : Measure (Fin d × ℝ≥0)) (Set.univ ×ˢ Set.Iic ((q : ℝ≥0) + 1)) ≠ ∞) :
    Tendsto (fun m : ℕ ↦ ∫ p, rampProdCc x q m p ∂(Λ : Measure (Fin d × ℝ≥0))) atTop
      (𝓝 ((Λ : Measure (Fin d × ℝ≥0)).real ({x} ×ˢ Set.Iic (q : ℝ≥0)))) := by
  let T : ℝ≥0 := (q : ℝ≥0) + 1
  have hlt_top : (Λ : Measure (Fin d × ℝ≥0)) (Set.univ ×ˢ Set.Iic T) < ∞ :=
    lt_top_iff_ne_top.mpr hfin
  let dom : Fin d × ℝ≥0 → ℝ := Set.indicator (Set.univ ×ˢ Set.Iic T) (fun _ ↦ 1)
  have hdom_int : Integrable dom (Λ : Measure (Fin d × ℝ≥0)) :=
    (integrableOn_const hlt_top.ne).integrable_indicator
      (MeasurableSet.univ.prod measurableSet_Iic)
  have hind : (Λ : Measure (Fin d × ℝ≥0)).real ({x} ×ˢ Set.Iic (q : ℝ≥0)) =
      ∫ p : Fin d × ℝ≥0,
        (if p.1 = x ∧ p.2 ≤ (q : ℝ≥0) then (1 : ℝ) else 0) ∂(Λ : Measure (Fin d × ℝ≥0)) := by
    have heq : (fun p : Fin d × ℝ≥0 ↦ if p.1 = x ∧ p.2 ≤ (q : ℝ≥0) then (1 : ℝ) else 0) =
        Set.indicator ({x} ×ˢ Set.Iic (q : ℝ≥0)) (fun _ ↦ 1) := by
      ext ⟨y, s⟩; simp [Set.indicator_apply]
    rw [heq, integral_indicator ((measurableSet_singleton x).prod measurableSet_Iic),
      setIntegral_const, smul_eq_mul, mul_one]
  rw [hind]
  refine tendsto_integral_of_dominated_convergence dom ?_ hdom_int ?_ ?_
  · exact fun m ↦ (rampProdCc x q m).continuous_toFun.measurable.aestronglyMeasurable
  · refine fun m ↦ Eventually.of_forall fun ⟨y, s⟩ ↦ ?_
    have hinv_le : ((m : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    by_cases hs : s ≤ T
    · rw [Real.norm_eq_abs, abs_le]
      simp only [dom, Set.indicator_of_mem (Set.mk_mem_prod (Set.mem_univ y) (Set.mem_Iic.mpr hs)),
        rampProdCc_apply]
      by_cases hyx : y = x
      · simp only [hyx, ↓reduceIte, one_mul]
        exact ⟨by linarith [rampFun_nonneg q m s], rampFun_le_one q m s⟩
      · simp [hyx]
    · simp only [not_le] at hs
      have hT_coe : (T : ℝ) = (q : ℝ) + 1 := by
        change (((q : ℝ≥0) + 1 : ℝ≥0) : ℝ) = (q : ℝ) + 1
        push_cast; rfl
      have hs' : (q : ℝ) + 1 < (s : ℝ) := hT_coe ▸ NNReal.coe_lt_coe.mpr hs
      have hcoe : (q : ℝ) + ((m : ℝ) + 1)⁻¹ ≤ (s : ℝ) := by linarith
      have hnot : (y, s) ∉ (Set.univ : Set (Fin d)) ×ˢ Set.Iic T := by
        simp [not_le_of_gt hs]
      rw [Real.norm_eq_abs, rampProdCc_apply, rampFun_eq_zero_of_ge q m hcoe, mul_zero, abs_zero]
      dsimp only [dom]
      rw [Set.indicator_of_notMem hnot]
  · refine Eventually.of_forall fun ⟨y, s⟩ ↦ ?_
    by_cases hyx : y = x
    · simp only [rampProdCc_apply, hyx, ↓reduceIte, one_mul, true_and]
      exact tendsto_rampFun_atTop q s
    · simp [rampProdCc_apply, hyx]

end RampTestFunctions

/-! ### 2. Martingale-Difference $L^2$ Bound (`eq:squaredistmartdiff1`) -/

section MartingaleL2Bound

variable {d : ℕ}

private lemma sq_integral_le_sub_mul_integral_sq {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b)
    (hf2 : IntervalIntegrable (fun u ↦ (f u) ^ 2) volume a b) :
    (∫ u in a..b, f u) ^ 2 ≤ (b - a) * ∫ u in a..b, (f u) ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · let m : ℝ := (b - a)⁻¹ * ∫ u in a..b, f u
    have hba : 0 < b - a := sub_pos.mpr hlt
    have hnn : 0 ≤ ∫ u in a..b, (f u - m) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    have hexp :
        (fun u : ℝ ↦ (f u - m) ^ 2) = fun u ↦ (f u) ^ 2 - (2 * m) * f u + m ^ 2 := by
      ext u; ring
    have hint1 : IntervalIntegrable (fun u ↦ (f u) ^ 2 - (2 * m) * f u) volume a b :=
      hf2.sub (hf.const_mul (2 * m))
    rw [hexp, intervalIntegral.integral_add hint1 intervalIntegrable_const,
      intervalIntegral.integral_sub hf2 (hf.const_mul (2 * m)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hnn
    have hm_eq : 2 * m * (∫ u in a..b, f u) - m ^ 2 * (b - a) =
        (b - a)⁻¹ * (∫ u in a..b, f u) ^ 2 := by
      dsimp only [m]
      field_simp [hba.ne']
      ring
    have hbound : (b - a)⁻¹ * (∫ u in a..b, f u) ^ 2 ≤ ∫ u in a..b, (f u) ^ 2 := by linarith
    calc
      (∫ u in a..b, f u) ^ 2 = (b - a) * ((b - a)⁻¹ * (∫ u in a..b, f u) ^ 2) := by
        rw [← mul_assoc, mul_inv_cancel₀ hba.ne', one_mul]
      _ ≤ (b - a) * ∫ u in a..b, (f u) ^ 2 := mul_le_mul_of_nonneg_left hbound hba.le

/-- Martingale-difference $L^2$ distance estimate (`eq:squaredistmartdiff1`): for every `n ≥ 1`,
feedback policy `π : FeedbackPolicy d n`, `x : Fin d`, and `t : ℝ≥0`,
`E[(γ^n({x} × [0, t]) - β^n({x} × [0, t]))^2] ≤ 4 / n`. -/
theorem integral_sq_sub_gammaMeasure_betaMeasure_le (x₀ : Fin d) {n : ℕ} (hn : 1 ≤ n)
    (π : FeedbackPolicy d n) (x : Fin d) (t : ℝ≥0) :
    ∫ w : Fin (n + 1) → Fin d,
        ((gammaMeasure n hn w : Measure (Fin d × ℝ≥0)).real ({x} ×ˢ Set.Iic t) -
          (betaMeasure n hn (fun k ↦ π k (pathPrefix w k.1 k.2.le)) :
            Measure (Fin d × ℝ≥0)).real ({x} ×ˢ Set.Iic t)) ^ 2
        ∂(controlledPathLaw x₀ n π) ≤
      4 * (n : ℝ)⁻¹ := by
  let P := controlledPathLaw x₀ n π
  have hProb : IsProbabilityMeasure P := (isControlledChain_controlledPathLaw x₀ n π).1
  let T : ℝ := min (t : ℝ) (timeNode n)
  have hT0 : 0 ≤ T := le_min (NNReal.coe_nonneg t) (timeNode_nonneg n)
  have hTn : T ≤ timeNode n := min_le_right _ _
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rcases eq_or_lt_of_le hT0 with hT_eq0 | hT_pos
  · have hzero (w : Fin (n + 1) → Fin d) :
        (gammaMeasure n hn w : Measure (Fin d × ℝ≥0)).real ({x} ×ˢ Set.Iic t) -
          (betaMeasure n hn (fun k ↦ π k (pathPrefix w k.1 k.2.le)) :
            Measure (Fin d × ℝ≥0)).real ({x} ×ˢ Set.Iic t) = 0 := by
      rw [gammaMeasure_real_singleton_Iic, betaMeasure_real_singleton_Iic,
        show min (t : ℝ) (timeNode n) = T from rfl, ← hT_eq0]
      simp
    simp_rw [hzero, sq, mul_zero, integral_zero]
    positivity
  · set l : ℕ := timeIndex (timeNode n - T)
    have hdiff_nn : 0 ≤ timeNode n - T := sub_nonneg.mpr hTn
    have hdiff_lt : timeNode n - T < timeNode n := by linarith
    have hl_lt : l < n := by
      by_contra hnl; push Not at hnl
      exact hdiff_lt.not_ge
        ((strictMono_timeNode.monotone hnl).trans (timeNode_timeIndex_le hdiff_nn))
    have hl1_le : l + 1 ≤ n := Nat.succ_le_of_lt hl_lt
    have hl_le_diff : timeNode l ≤ timeNode n - T := timeNode_timeIndex_le hdiff_nn
    have hdiff_lt_l1 : timeNode n - T < timeNode (l + 1) := lt_timeNode_timeIndex_succ hdiff_nn
    let Δ (k : ℕ) (w : Fin (n + 1) → Fin d) : ℝ :=
      if hk : k < n then martingaleDiff π ⟨k, hk⟩ x w else 0
    let coeff : Fin n → ℝ := fun k ↦ if l + 1 ≤ k.1 then (n : ℝ)⁻¹ else 0
    have hΔ_bd (k : ℕ) (w : Fin (n + 1) → Fin d) : |Δ k w| ≤ 1 := by
      dsimp only [Δ]; split_ifs with hk
      · rw [martingaleDiff_def]
        have h0 := probVec_nonneg (π ⟨k, hk⟩ (pathPrefix w k hk.le)) x
        have h1 := probVec_le_one (π ⟨k, hk⟩ (pathPrefix w k hk.le)) x
        split_ifs <;> rw [abs_le] <;> constructor <;> linarith
      · norm_num
    have hm_d (w' : Fin (n + 1) → Fin d) :
        Measurable (fun r : ℝ ↦ stepWeight r * Δ (timeIndex r) w') :=
      measurable_stepWeight.mul ((measurable_from_nat (f := fun k ↦ Δ k w')).comp
        measurable_timeIndex)
    have hint_d (a b : ℝ) (w' : Fin (n + 1) → Fin d) :
        IntervalIntegrable (fun r : ℝ ↦ stepWeight r * Δ (timeIndex r) w') volume a b := by
      refine intervalIntegrable_of_bound_on (hm_d w')
        (C := stepWeight (max a b)) fun r hr ↦ ?_
      rw [abs_mul, abs_of_nonneg (stepWeight_nonneg _)]
      have hrmax : r ≤ max a b := by
        rcases le_total a b with hab | hba
        · rw [Set.uIcc_of_le hab] at hr; exact hr.2.trans (le_max_right a b)
        · rw [Set.uIcc_of_ge hba] at hr; exact hr.2.trans (le_max_left a b)
      have hmono : stepWeight r ≤ stepWeight (max a b) := by
        rw [stepWeight_def, stepWeight_def]
        have := monotone_timeIndex hrmax
        gcongr
      exact ((mul_le_mul_of_nonneg_left (hΔ_bd _ _) (stepWeight_nonneg _)).trans_eq
        (mul_one _)).trans hmono
    have hdiff_eq (w : Fin (n + 1) → Fin d) :
        (gammaMeasure n hn w : Measure (Fin d × ℝ≥0)).real ({x} ×ˢ Set.Iic t) -
          (betaMeasure n hn (fun k ↦ π k (pathPrefix w k.1 k.2.le)) :
            Measure (Fin d × ℝ≥0)).real ({x} ×ˢ Set.Iic t) =
          (n : ℝ)⁻¹ * (∫ r in (timeNode n - T)..(timeNode (l + 1)),
            stepWeight r * Δ (timeIndex r) w) +
          weightedMartingale π coeff x n w := by
      rw [gammaMeasure_real_singleton_Iic, betaMeasure_real_singleton_Iic,
        show min (t : ℝ) (timeNode n) = T from rfl]
      have hm_g : Measurable (fun s : ℝ ↦
          stepWeight (timeNode n - s) *
            (if w ⟨min (timeIndex (timeNode n - s) + 1) n,
              Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ = x then (1 : ℝ) else 0)) :=
        (measurable_stepWeight.comp (measurable_const.sub measurable_id)).mul
          ((measurable_from_nat (f := fun k ↦ if w ⟨min (k + 1) n,
            Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ = x then (1 : ℝ) else 0)).comp
            (measurable_timeIndex.comp (measurable_const.sub measurable_id)))
      have hint_g :
          IntervalIntegrable (fun s : ℝ ↦
            stepWeight (timeNode n - s) *
              (if w ⟨min (timeIndex (timeNode n - s) + 1) n,
                Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ = x then (1 : ℝ) else 0))
            volume 0 T :=
        intervalIntegrable_of_bound_on hm_g (C := stepWeight (timeNode n)) fun s hs ↦ by
          rw [Set.uIcc_of_le hT0] at hs
          rw [abs_mul, abs_of_nonneg (stepWeight_nonneg _)]
          have h1 : |(if w ⟨min (timeIndex (timeNode n - s) + 1) n,
              Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ = x then (1 : ℝ) else 0)| ≤ 1 := by
            split_ifs <;> norm_num
          have hmono : stepWeight (timeNode n - s) ≤ stepWeight (timeNode n) := by
            rw [stepWeight_def, stepWeight_def]
            have := monotone_timeIndex (show timeNode n - s ≤ timeNode n by linarith [hs.1])
            gcongr
          exact ((mul_le_mul_of_nonneg_left h1 (stepWeight_nonneg _)).trans_eq
            (mul_one _)).trans hmono
      let u : Fin n → ProbabilityMeasure (Fin d) := fun k ↦ π k (pathPrefix w k.1 k.2.le)
      have hm_b : Measurable (fun s : ℝ ↦
          stepWeight (timeNode n - s) *
            probVec (u ⟨min (timeIndex (timeNode n - s)) (n - 1),
              Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hn zero_lt_one)⟩) x) :=
        (measurable_stepWeight.comp (measurable_const.sub measurable_id)).mul
          ((measurable_from_nat (f := fun k ↦
            probVec (u ⟨min k (n - 1),
              Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hn zero_lt_one)⟩) x)).comp
            (measurable_timeIndex.comp (measurable_const.sub measurable_id)))
      have hint_b :
          IntervalIntegrable (fun s : ℝ ↦
            stepWeight (timeNode n - s) *
              probVec (u ⟨min (timeIndex (timeNode n - s)) (n - 1),
                Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hn zero_lt_one)⟩) x)
            volume 0 T :=
        intervalIntegrable_of_bound_on hm_b (C := stepWeight (timeNode n)) fun s hs ↦ by
          rw [Set.uIcc_of_le hT0] at hs
          rw [abs_mul, abs_of_nonneg (stepWeight_nonneg _), abs_of_nonneg (probVec_nonneg _ _)]
          have hmono : stepWeight (timeNode n - s) ≤ stepWeight (timeNode n) := by
            rw [stepWeight_def, stepWeight_def]
            have := monotone_timeIndex (show timeNode n - s ≤ timeNode n by linarith [hs.1])
            gcongr
          exact (mul_le_of_le_one_right (stepWeight_nonneg _) (probVec_le_one _ _)).trans hmono
      have hsub_s :
          (n : ℝ)⁻¹ * (∫ s in (0 : ℝ)..T,
              stepWeight (timeNode n - s) *
                (if w ⟨min (timeIndex (timeNode n - s) + 1) n,
                  Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ = x then (1 : ℝ) else 0)) -
            (n : ℝ)⁻¹ * (∫ s in (0 : ℝ)..T,
              stepWeight (timeNode n - s) *
                probVec (u ⟨min (timeIndex (timeNode n - s)) (n - 1),
                  Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hn zero_lt_one)⟩) x) =
            (n : ℝ)⁻¹ * ∫ s in (0 : ℝ)..T, stepWeight (timeNode n - s) *
              Δ (timeIndex (timeNode n - s)) w := by
        rw [← mul_sub, ← intervalIntegral.integral_sub hint_g hint_b]
        congr 1
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
        rw [Set.uIoc_of_le hT0] at hs
        have hlt_tn : timeNode n - s < timeNode n := by linarith [hs.1]
        have hnn_sub : 0 ≤ timeNode n - s := sub_nonneg.mpr (hs.2.trans hTn)
        have hk_lt : timeIndex (timeNode n - s) < n := by
          by_contra hnk; push Not at hnk
          exact hlt_tn.not_ge
            ((strictMono_timeNode.monotone hnk).trans (timeNode_timeIndex_le hnn_sub))
        have hmin1 : min (timeIndex (timeNode n - s) + 1) n = timeIndex (timeNode n - s) + 1 :=
          Nat.min_eq_left hk_lt
        have hmin2 : min (timeIndex (timeNode n - s)) (n - 1) = timeIndex (timeNode n - s) :=
          Nat.min_eq_left (Nat.le_pred_of_lt hk_lt)
        have hidx1 : (⟨min (timeIndex (timeNode n - s) + 1) n,
            Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (n + 1)) =
            (⟨timeIndex (timeNode n - s), hk_lt⟩ : Fin n).succ := Fin.ext hmin1
        have hπ_eq :
            u ⟨min (timeIndex (timeNode n - s)) (n - 1),
                Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hn zero_lt_one)⟩ =
              π ⟨timeIndex (timeNode n - s), hk_lt⟩
                (pathPrefix w (timeIndex (timeNode n - s)) hk_lt.le) := by
          change u _ = u ⟨timeIndex (timeNode n - s), hk_lt⟩
          exact congrArg u (Fin.ext hmin2)
        rw [hidx1, hπ_eq, ← mul_sub]
        congr 1
        dsimp only [Δ]
        simp only [hk_lt, ↓reduceDIte, martingaleDiff_def]
      have hcomp := intervalIntegral.integral_comp_sub_left
        (fun r : ℝ ↦ stepWeight r * Δ (timeIndex r) w) (timeNode n) (a := (0 : ℝ)) (b := T)
      simp only [sub_zero] at hcomp
      rw [hsub_s, hcomp,
        ← intervalIntegral.integral_add_adjacent_intervals
          (hint_d (timeNode n - T) (timeNode (l + 1)) w)
          (hint_d (timeNode (l + 1)) (timeNode n) w),
        mul_add]
      congr 1
      have hpiece := integral_stepWeight_mul_piecewise (fun k ↦ Δ k w) hl1_le
      rw [hpiece, weightedMartingale_def, Finset.mul_sum]
      have hfilter :
          (∑ k : Fin n, if k.1 < n then coeff k * martingaleDiff π k x w else 0) =
            ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ l + 1 ≤ k.1),
              (n : ℝ)⁻¹ * martingaleDiff π k x w := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [k.2, ↓reduceIte, coeff]
        split_ifs <;> simp
      rw [hfilter]
      refine Finset.sum_bij (fun k hk ↦ ⟨k, (Finset.mem_Ico.mp hk).2⟩)
        (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hk).1⟩)
        (fun _ _ _ _ h ↦ Fin.val_eq_of_eq h)
        (fun k hk ↦ ⟨k.1, Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hk).2, k.2⟩, rfl⟩)
        (fun k hk ↦ ?_)
      have hlt_n : k < n := (Finset.mem_Ico.mp hk).2
      dsimp only [Δ]
      simp only [hlt_n, ↓reduceDIte]
    let P1 (w : Fin (n + 1) → Fin d) : ℝ :=
      (n : ℝ)⁻¹ * (∫ r in (timeNode n - T)..(timeNode (l + 1)), stepWeight r * Δ (timeIndex r) w)
    let P2 (w : Fin (n + 1) → Fin d) : ℝ := weightedMartingale π coeff x n w
    have hP1_bound (w : Fin (n + 1) → Fin d) : (P1 w) ^ 2 ≤ (n : ℝ)⁻¹ := by
      have hlen : timeNode (l + 1) - (timeNode n - T) ≤ ((l + 2 : ℕ) : ℝ)⁻¹ := by
        rw [timeNode_succ l]
        linarith
      have hint_abs :
          IntervalIntegrable (fun r : ℝ ↦ |stepWeight r * Δ (timeIndex r) w|)
            volume (timeNode n - T) (timeNode (l + 1)) :=
        (hint_d (timeNode n - T) (timeNode (l + 1)) w).abs
      have hmono_int :
          ∫ r in (timeNode n - T)..(timeNode (l + 1)), |stepWeight r * Δ (timeIndex r) w| ≤
            ∫ _ in (timeNode n - T)..(timeNode (l + 1)), ((l + 2 : ℕ) : ℝ) := by
        refine intervalIntegral.integral_mono_ae_restrict hdiff_lt_l1.le hint_abs
          intervalIntegrable_const ?_
        have hne : ∀ᵐ r ∂volume, r ≠ timeNode (l + 1) := by rw [ae_iff]; simp
        filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Icc] with r hr_ne hr
        have hr_lt : r < timeNode (l + 1) := lt_of_le_of_ne hr.2 hr_ne
        have hr_nn : 0 ≤ r := hdiff_nn.trans hr.1
        have hidx_le : timeIndex r ≤ l := (timeIndex_le_iff hr_nn).mpr hr_lt
        have hstep_le : stepWeight r ≤ ((l + 2 : ℕ) : ℝ) := by
          rw [stepWeight_def]
          have : (timeIndex r : ℝ) ≤ (l : ℝ) := by exact_mod_cast hidx_le
          push_cast; linarith
        rw [abs_mul, abs_of_nonneg (stepWeight_nonneg _)]
        exact ((mul_le_mul_of_nonneg_left (hΔ_bd _ _) (stepWeight_nonneg _)).trans_eq
          (mul_one _)).trans hstep_le
      have hconst_int :
          ∫ _ in (timeNode n - T)..(timeNode (l + 1)), ((l + 2 : ℕ) : ℝ) ≤ 1 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        have hl2_pos : (0 : ℝ) < ((l + 2 : ℕ) : ℝ) := by positivity
        calc
          (timeNode (l + 1) - (timeNode n - T)) * ((l + 2 : ℕ) : ℝ)
              ≤ ((l + 2 : ℕ) : ℝ)⁻¹ * ((l + 2 : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_right hlen hl2_pos.le
          _ = 1 := inv_mul_cancel₀ hl2_pos.ne'
      have habs_int :
          |∫ r in (timeNode n - T)..(timeNode (l + 1)), stepWeight r * Δ (timeIndex r) w| ≤ 1 :=
        (intervalIntegral.abs_integral_le_integral_abs hdiff_lt_l1.le).trans
          (hmono_int.trans hconst_int)
      have habs_P1 : |P1 w| ≤ (n : ℝ)⁻¹ := by
        dsimp only [P1]
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
        exact (mul_le_of_le_one_right (inv_nonneg.mpr hn_pos.le) habs_int)
      have hsq_le : (P1 w) ^ 2 ≤ ((n : ℝ)⁻¹) ^ 2 := by
        rw [← sq_abs (P1 w)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs_P1 2
      have hinv_le1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
      have hsq_inv : ((n : ℝ)⁻¹) ^ 2 ≤ (n : ℝ)⁻¹ := by
        nlinarith [inv_nonneg.mpr hn_pos.le]
      exact hsq_le.trans hsq_inv
    have hP1_int : ∫ w, (P1 w) ^ 2 ∂P ≤ (n : ℝ)⁻¹ := by
      calc
        ∫ w, (P1 w) ^ 2 ∂P ≤ ∫ _ : Fin (n + 1) → Fin d, (n : ℝ)⁻¹ ∂P :=
          integral_mono Integrable.of_finite Integrable.of_finite hP1_bound
        _ = (n : ℝ)⁻¹ := by simp
    have hP2_int : ∫ w, (P2 w) ^ 2 ∂P ≤ (n : ℝ)⁻¹ := by
      have hmart := integral_sq_weightedMartingale_le x₀ π coeff x n le_rfl
      have hcard : (Finset.univ.filter fun k : Fin n ↦ l + 1 ≤ k.1).card ≤ n :=
        (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)
      have hsum_le : (∑ k : Fin n, if k.1 < n then (coeff k) ^ 2 else 0) ≤ (n : ℝ)⁻¹ := by
        calc
          (∑ k : Fin n, if k.1 < n then (coeff k) ^ 2 else 0)
              = ∑ k : Fin n, if l + 1 ≤ k.1 then ((n : ℝ)⁻¹) ^ 2 else 0 := by
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                simp only [k.2, ↓reduceIte, coeff]
                split_ifs <;> simp
          _ = ((Finset.univ.filter fun k : Fin n ↦ l + 1 ≤ k.1).card : ℝ) * ((n : ℝ)⁻¹) ^ 2 := by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          _ ≤ (n : ℝ) * ((n : ℝ)⁻¹) ^ 2 :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
          _ = (n : ℝ)⁻¹ := by field_simp [hn_pos.ne']
      exact hmart.trans hsum_le
    have hpt_sq (w : Fin (n + 1) → Fin d) :
        ((gammaMeasure n hn w : Measure (Fin d × ℝ≥0)).real ({x} ×ˢ Set.Iic t) -
          (betaMeasure n hn (fun k ↦ π k (pathPrefix w k.1 k.2.le)) :
            Measure (Fin d × ℝ≥0)).real ({x} ×ˢ Set.Iic t)) ^ 2 ≤
          2 * (P1 w) ^ 2 + 2 * (P2 w) ^ 2 := by
      have heq_p :
          (gammaMeasure n hn w : Measure (Fin d × ℝ≥0)).real ({x} ×ˢ Set.Iic t) -
            (betaMeasure n hn (fun k ↦ π k (pathPrefix w k.1 k.2.le)) :
              Measure (Fin d × ℝ≥0)).real ({x} ×ˢ Set.Iic t) =
            P1 w + P2 w := hdiff_eq w
      rw [heq_p]
      nlinarith [sq_nonneg (P1 w - P2 w)]
    calc
      ∫ w, ((gammaMeasure n hn w : Measure (Fin d × ℝ≥0)).real ({x} ×ˢ Set.Iic t) -
            (betaMeasure n hn (fun k ↦ π k (pathPrefix w k.1 k.2.le)) :
              Measure (Fin d × ℝ≥0)).real ({x} ×ˢ Set.Iic t)) ^ 2 ∂P
          ≤ ∫ w, (2 * (P1 w) ^ 2 + 2 * (P2 w) ^ 2) ∂P :=
            integral_mono Integrable.of_finite Integrable.of_finite hpt_sq
      _ = 2 * ∫ w, (P1 w) ^ 2 ∂P + 2 * ∫ w, (P2 w) ^ 2 ∂P := by
            rw [integral_add Integrable.of_finite Integrable.of_finite,
              integral_const_mul, integral_const_mul]
      _ ≤ 2 * (n : ℝ)⁻¹ + 2 * (n : ℝ)⁻¹ := add_le_add (mul_le_mul_of_nonneg_left hP1_int
            (by norm_num)) (mul_le_mul_of_nonneg_left hP2_int (by norm_num))
      _ = 4 * (n : ℝ)⁻¹ := by ring

/-- Smoothed martingale-difference $L^2$ estimate for `rampProdBCF`: for every `n ≥ 1`,
`π : FeedbackPolicy d n`, `x : Fin d`, `q : ℚ≥0`, and `m : ℕ`,
`E[(∫ rampProdBCF x q m dγ^n - ∫ rampProdBCF x q m dβ^n)^2] ≤ 4 / n` (`lemchar` (c)). -/
theorem integral_sq_rampProd_gamma_sub_beta_le (x₀ : Fin d) {n : ℕ} (hn : 1 ≤ n)
    (π : FeedbackPolicy d n) (x : Fin d) (q : ℚ≥0) (m : ℕ) :
    ∫ w : Fin (n + 1) → Fin d,
        ((∫ p, rampProdBCF x q m p ∂(gammaMeasure n hn w : Measure (Fin d × ℝ≥0))) -
          ∫ p, rampProdBCF x q m p ∂(betaMeasure n hn
            (fun k ↦ π k (pathPrefix w k.1 k.2.le)) : Measure (Fin d × ℝ≥0))) ^ 2
        ∂(controlledPathLaw x₀ n π) ≤
      4 * (n : ℝ)⁻¹ := by
  let P := controlledPathLaw x₀ n π
  have hProb : IsProbabilityMeasure P := (isControlledChain_controlledPathLaw x₀ n π).1
  let a : ℝ := (q : ℝ)
  let b : ℝ := (q : ℝ) + ((m : ℝ) + 1)⁻¹
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hab : a ≤ b := by dsimp only [a, b]; linarith [inv_pos.mpr hm_pos]
  have hm_cdf (μ : ProbabilityMeasure (Fin d × ℝ≥0)) :
      Measurable (fun u : ℝ ↦ (μ : Measure (Fin d × ℝ≥0)).real ({x} ×ˢ Set.Iic u.toNNReal)) :=
    (show Monotone fun u : ℝ ↦ (μ : Measure (Fin d × ℝ≥0)).real ({x} ×ˢ Set.Iic u.toNNReal) from
      fun u v huv ↦ measureReal_mono
        (Set.prod_mono_right (Set.Iic_subset_Iic.mpr (Real.toNNReal_le_toNNReal huv)))).measurable
  let F : (Fin (n + 1) → Fin d) → ℝ → ℝ := fun w u ↦
    (gammaMeasure n hn w : Measure (Fin d × ℝ≥0)).real ({x} ×ˢ Set.Iic u.toNNReal) -
      (betaMeasure n hn (fun k ↦ π k (pathPrefix w k.1 k.2.le)) :
        Measure (Fin d × ℝ≥0)).real ({x} ×ˢ Set.Iic u.toNNReal)
  have hm_F (w : Fin (n + 1) → Fin d) : Measurable (F w) :=
    (hm_cdf (gammaMeasure n hn w)).sub
      (hm_cdf (betaMeasure n hn (fun k ↦ π k (pathPrefix w k.1 k.2.le))))
  have hbd_F (w : Fin (n + 1) → Fin d) (u : ℝ) : |F w u| ≤ 1 := by
    have hg0 : 0 ≤ (gammaMeasure n hn w : Measure (Fin d × ℝ≥0)).real ({x} ×ˢ Set.Iic u.toNNReal) :=
      measureReal_nonneg
    have hg1 : (gammaMeasure n hn w : Measure (Fin d × ℝ≥0)).real ({x} ×ˢ Set.Iic u.toNNReal) ≤ 1 :=
      measureReal_le_one
    have hb0 : 0 ≤ (betaMeasure n hn (fun k ↦ π k (pathPrefix w k.1 k.2.le)) :
        Measure (Fin d × ℝ≥0)).real ({x} ×ˢ Set.Iic u.toNNReal) := measureReal_nonneg
    have hb1 : (betaMeasure n hn (fun k ↦ π k (pathPrefix w k.1 k.2.le)) :
        Measure (Fin d × ℝ≥0)).real ({x} ×ˢ Set.Iic u.toNNReal) ≤ 1 := measureReal_le_one
    rw [abs_le]; constructor <;> linarith
  have hint_F (w : Fin (n + 1) → Fin d) : IntervalIntegrable (F w) volume a b :=
    intervalIntegrable_of_bound_on (hm_F w) (C := 1) fun u _ ↦ hbd_F w u
  have hint_F2 (w : Fin (n + 1) → Fin d) :
      IntervalIntegrable (fun u ↦ (F w u) ^ 2) volume a b :=
    intervalIntegrable_of_bound_on ((hm_F w).pow_const 2) (C := 1) fun u _ ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (hbd_F w u) 2).trans_eq (one_pow 2)
  have hpt (w : Fin (n + 1) → Fin d) :
      ((∫ p, rampProdBCF x q m p ∂(gammaMeasure n hn w : Measure (Fin d × ℝ≥0))) -
        ∫ p, rampProdBCF x q m p ∂(betaMeasure n hn
          (fun k ↦ π k (pathPrefix w k.1 k.2.le)) : Measure (Fin d × ℝ≥0))) ^ 2 ≤
        ((m : ℝ) + 1) * ∫ u in a..b, (F w u) ^ 2 := by
    rw [integral_rampProdBCF_eq_layer, integral_rampProdBCF_eq_layer, ← mul_sub]
    have hdiff_F :
        (∫ u in a..b, (gammaMeasure n hn w : Measure (Fin d × ℝ≥0)).real
            ({x} ×ˢ Set.Iic u.toNNReal)) -
          (∫ u in a..b, (betaMeasure n hn (fun k ↦ π k (pathPrefix w k.1 k.2.le)) :
            Measure (Fin d × ℝ≥0)).real ({x} ×ˢ Set.Iic u.toNNReal)) =
          ∫ u in a..b, F w u := by
      refine (intervalIntegral.integral_sub ?_ ?_).symm
      · exact intervalIntegrable_of_bound_on (hm_cdf _) (C := 1) fun _ _ ↦ by
          rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
      · exact intervalIntegrable_of_bound_on (hm_cdf _) (C := 1) fun _ _ ↦ by
          rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
    rw [hdiff_F, mul_pow]
    have hcs := sq_integral_le_sub_mul_integral_sq hab (hint_F w) (hint_F2 w)
    have hlen : b - a = ((m : ℝ) + 1)⁻¹ := by dsimp only [a, b]; ring
    rw [hlen] at hcs
    calc
      ((m : ℝ) + 1) ^ 2 * (∫ u in a..b, F w u) ^ 2
          ≤ ((m : ℝ) + 1) ^ 2 * (((m : ℝ) + 1)⁻¹ * ∫ u in a..b, (F w u) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = ((m : ℝ) + 1) * ∫ u in a..b, (F w u) ^ 2 := by
            field_simp [hm_pos.ne']
  have hm_u : Measurable (Function.uncurry fun u (w : Fin (n + 1) → Fin d) ↦ (F w u) ^ 2) := by
    have heq : (Function.uncurry fun u (w : Fin (n + 1) → Fin d) ↦ (F w u) ^ 2) =
        fun z : ℝ × (Fin (n + 1) → Fin d) ↦
          ∑ w : Fin (n + 1) → Fin d, (if z.2 = w then (1 : ℝ) else 0) * (F w z.1) ^ 2 := by
      ext ⟨u, w⟩; simp
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun w _ ↦
      ((measurable_of_countable (fun w' : Fin (n + 1) → Fin d ↦
        if w' = w then (1 : ℝ) else 0)).comp measurable_snd).mul
        (((hm_F w).pow_const 2).comp measurable_fst)
  have hint_prod :
      Integrable (Function.uncurry fun u (w : Fin (n + 1) → Fin d) ↦ (F w u) ^ 2)
        ((volume.restrict (Set.uIoc a b)).prod P) := by
    have _hfin_vol : Fact (volume (Set.uIoc a b) < ∞) := ⟨measure_Ioc_lt_top⟩
    have _hfin_m : IsFiniteMeasure ((volume.restrict (Set.uIoc a b)).prod P) := inferInstance
    exact Integrable.of_bound hm_u.aestronglyMeasurable 1 (Eventually.of_forall fun z ↦ by
      dsimp only [Function.uncurry]
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (hbd_F z.2 z.1) 2).trans_eq (one_pow 2))
  have hswap := MeasureTheory.intervalIntegral_integral_swap hint_prod
  have hint_exp : IntervalIntegrable (fun u : ℝ ↦ ∫ w, (F w u) ^ 2 ∂P) volume a b := by
    have heq_fn : (fun u : ℝ ↦ ∫ w, (F w u) ^ 2 ∂P) =
        fun u ↦ ∑ w : Fin (n + 1) → Fin d, P.real {w} * (F w u) ^ 2 := by
      ext u
      rw [integral_fintype Integrable.of_finite]
      simp [smul_eq_mul]
    rw [heq_fn]
    have hm_sum : Measurable (fun u : ℝ ↦ ∑ w : Fin (n + 1) → Fin d, P.real {w} * (F w u) ^ 2) :=
      Finset.measurable_sum Finset.univ fun w _ ↦ measurable_const.mul ((hm_F w).pow_const 2)
    refine intervalIntegrable_of_bound_on hm_sum (C := 1) fun u _ ↦ ?_
    have hnn_sum : 0 ≤ ∑ w : Fin (n + 1) → Fin d, P.real {w} * (F w u) ^ 2 :=
      Finset.sum_nonneg fun w _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _)
    rw [abs_of_nonneg hnn_sum]
    calc
      ∑ w : Fin (n + 1) → Fin d, P.real {w} * (F w u) ^ 2
          ≤ ∑ w : Fin (n + 1) → Fin d, P.real {w} * 1 := by
            refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
            rw [← sq_abs]
            exact (pow_le_pow_left₀ (abs_nonneg _) (hbd_F w u) 2).trans_eq (one_pow 2)
      _ = 1 := by simp
  calc
    ∫ w, ((∫ p, rampProdBCF x q m p ∂(gammaMeasure n hn w : Measure (Fin d × ℝ≥0))) -
          ∫ p, rampProdBCF x q m p ∂(betaMeasure n hn
            (fun k ↦ π k (pathPrefix w k.1 k.2.le)) : Measure (Fin d × ℝ≥0))) ^ 2 ∂P
        ≤ ∫ w, (((m : ℝ) + 1) * ∫ u in a..b, (F w u) ^ 2) ∂P :=
          integral_mono Integrable.of_finite Integrable.of_finite hpt
    _ = ((m : ℝ) + 1) * ∫ w, (∫ u in a..b, (F w u) ^ 2) ∂P := integral_const_mul _ _
    _ = ((m : ℝ) + 1) * ∫ u in a..b, ∫ w, (F w u) ^ 2 ∂P := by rw [← hswap]
    _ ≤ ((m : ℝ) + 1) * ∫ _ in a..b, (4 * (n : ℝ)⁻¹) := by
          refine mul_le_mul_of_nonneg_left ?_ hm_pos.le
          exact intervalIntegral.integral_mono_on hab hint_exp intervalIntegrable_const fun u _ ↦
            integral_sq_sub_gammaMeasure_betaMeasure_le x₀ hn π x u.toNNReal
    _ = 4 * (n : ℝ)⁻¹ := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          have hlen : b - a = ((m : ℝ) + 1)⁻¹ := by dsimp only [a, b]; ring
          rw [hlen, ← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul]

end MartingaleL2Bound

end Papers.arxiv_2205_09291
