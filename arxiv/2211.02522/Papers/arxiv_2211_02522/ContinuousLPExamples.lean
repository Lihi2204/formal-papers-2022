module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Dimou, "Duality theory and
   characterizations of optimal solutions for a class of conic linear problems",
   arXiv:2211.02522 (v1), https://arxiv.org/abs/2211.02522. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02522.ContinuousLPDuality

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexample and Non-Degenerate Witness for Continuous Linear Programming Strong Duality

This module complements `ContinuousLPDuality.lean` under standard Lean axioms with two concrete
constructions on `[0, 1]`:

1. A genuine-carrier counterexample showing that if `B(t)` in `Theorem 5.1` (`arXiv:2211.02522v1`,
   `main.tex` lines 484–485) is merely almost-everywhere continuous on `[0, 1]` rather than
   continuous everywhere on `[0, 1]` (as assumed in both cited sources, Levinson 1966 Theorem 3 and
   Grinold 1970 Theorem 3.4), a strict infinite duality gap `primalVal = ⊤ > dualVal` occurs even
   when `K = 0` and `b, c` are continuous everywhere on `[0, 1]`.
2. A concrete non-degenerate witness with time-varying positive Volterra kernel `K(s, t) = s t`
   satisfying all hypotheses of `continuousLP_strong_duality_of_continuous`.

## Main declarations

- `Papers.arxiv_2211_02522.continuousLP_errata_ae_continuous_B_duality_gap`: counterexample on
  `[0, 1]` (`B(0) = 1`, `B(t) = t` for `t > 0`, `K = 0`, `b(t) = √t`, `c(t) = 1`) where `(5.1)`,
  `(5.2)`, and almost-everywhere continuity hold while `primalFeasible = ∅` (`primalVal = ⊤`) and
  `0 ≤ dualVal ≤ 3 < ⊤`.
- `Papers.arxiv_2211_02522.continuousLP_strong_duality_witness`: non-degenerate witness on
  `[0, 1]` with `B ≠ 0`, `K ≠ 0`, `b ≠ 0`, and `c ≠ 0` jointly satisfying all hypotheses of
  `continuousLP_strong_duality_of_continuous`.

## Source correspondence

- `Theorem 5.1` (`arXiv:2211.02522v1`, `main.tex` lines 476–485):
  `continuousLP_errata_ae_continuous_B_duality_gap`, `continuousLP_strong_duality_witness`.

## Formalization Notes

- `Theorem 5.1` (`main.tex` lines 484–485) states that strong duality `v(P^*) = v(D^*)` holds when
  `(5.1)` and `(5.2)` hold and `B(t), b(t), c(t), K(s, t)` are almost-everywhere continuous on
  `[0, T]` and `[0, T]^2`. Both cited theorems (Levinson 1966 Theorem 3; Grinold 1970 Theorem 3.4)
  require `B(t)` to be continuous *everywhere* on `[0, T]`, and
  `continuousLP_errata_ae_continuous_B_duality_gap` demonstrates that a single point of
  discontinuity of `B` at `t = 0` creates an infinite duality gap (`primalVal = ⊤`,
  `dualVal ≤ 3 < ⊤`). See `README.md#formalization-notes`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal Matrix

namespace Papers.arxiv_2211_02522

section ContinuousLPErrataAndWitness

private lemma ae_ne_zero_intervalMeasure_one :
    ∀ᵐ t ∂(intervalMeasure 1), t ≠ (0 : ℝ) := by
  rw [eventually_iff, mem_ae_iff]
  have hsub : {t : ℝ | t ≠ 0}ᶜ = ({0} : Set ℝ) := by ext t; simp
  rw [hsub, intervalMeasure_def, Measure.restrict_apply (measurableSet_singleton 0)]
  exact measure_mono_null Set.inter_subset_left (measure_singleton 0)

private lemma integral_inv_sqrt_Icc {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) :
    (∫ t in Set.Icc δ 1, (1 / Real.sqrt t)) = 2 - 2 * Real.sqrt δ := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hδ_le]
  have hcont : ContinuousOn (fun t : ℝ ↦ 1 / Real.sqrt t) (Set.uIcc δ 1) := by
    rw [Set.uIcc_of_le hδ_le]
    exact continuousOn_const.div Real.continuous_sqrt.continuousOn fun t ht ↦
      (Real.sqrt_pos.mpr (lt_of_lt_of_le hδ_pos ht.1)).ne'
  have hderiv : ∀ t ∈ Set.uIcc δ 1,
      HasDerivAt (fun u : ℝ ↦ 2 * Real.sqrt u) (1 / Real.sqrt t) t := by
    rw [Set.uIcc_of_le hδ_le]
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hδ_pos ht.1
    convert HasDerivAt.const_mul 2 (Real.hasDerivAt_sqrt ht_pos.ne') using 1
    have hsq_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
    field_simp [hsq_ne]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
    Real.sqrt_one, mul_one]

/-- Counterexample showing that if `B` is merely almost-everywhere continuous on `[0, 1]` rather
than continuous everywhere on `[0, 1]`, a strict duality gap `primalVal ≠ dualVal` occurs even when
`{z ≥ 0 | B t *ᵥ z ≤ 0} = {0}` and `B ≥ 0`, `K ≥ 0`, `c ≥ 0` hold for every `s, t ∈ [0, 1]` and
`b, c, K` are continuous everywhere on `[0, 1]` (`B 0 = 1`, `B t = t` for `t ≠ 0`, `K = 0`,
`b t = √t`, `c t = 1`). -/
theorem continuousLP_errata_ae_continuous_B_duality_gap :
    ∃ (B : ℝ → Matrix (Fin 1) (Fin 1) ℝ) (K : ℝ → ℝ → Matrix (Fin 1) (Fin 1) ℝ)
      (hB_meas : ∀ i j, AEStronglyMeasurable (fun t ↦ B t i j) (intervalMeasure 1))
      (hB_bdd : ∃ M_B : ℝ, ∀ t ∈ Set.Icc 0 1, ∀ i j, |B t i j| ≤ M_B)
      (hK_meas : ∀ i j, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.1 p.2 i j)
        ((intervalMeasure 1).prod (intervalMeasure 1)))
      (hK_bdd : ∃ M_K : ℝ, ∀ s ∈ Set.Icc 0 1, ∀ t ∈ Set.Icc 0 1, ∀ i j, |K s t i j| ≤ M_K)
      (bFn cFn : ℝ → Fin 1 → ℝ)
      (hb_meas : ∀ j, AEStronglyMeasurable (fun t ↦ bFn t j) (intervalMeasure 1))
      (hb_bdd : ∃ M_b : ℝ, ∀ t ∈ Set.Icc 0 1, ∀ j, |bFn t j| ≤ M_b)
      (hc_meas : ∀ i, AEStronglyMeasurable (fun t ↦ cFn t i) (intervalMeasure 1))
      (hc_bdd : ∃ M_c : ℝ, ∀ t ∈ Set.Icc 0 1, ∀ i, |cFn t i| ≤ M_c),
      (∀ t ∈ Set.Icc 0 1, ∀ z : Fin 1 → ℝ,
        (∀ i, (B t *ᵥ z) i ≤ 0) → (∀ j, 0 ≤ z j) → z = 0) ∧
      (∀ t ∈ Set.Icc 0 1, ∀ i j, 0 ≤ B t i j) ∧
      (∀ s ∈ Set.Icc 0 1, ∀ t ∈ Set.Icc 0 1, ∀ i j, 0 ≤ K s t i j) ∧
      (∀ t ∈ Set.Icc 0 1, ∀ i, 0 ≤ cFn t i) ∧
      (∀ i j, ∀ᵐ t ∂(intervalMeasure 1),
        ContinuousWithinAt (fun s ↦ B s i j) (Set.Icc 0 1) t) ∧
      (∀ j, ContinuousOn (fun t ↦ bFn t j) (Set.Icc 0 1)) ∧
      (∀ i, ContinuousOn (fun t ↦ cFn t i) (Set.Icc 0 1)) ∧
      (∀ i j, ContinuousOn (fun p : ℝ × ℝ ↦ K p.1 p.2 i j) (Set.Icc 0 1 ×ˢ Set.Icc 0 1)) ∧
      let bVec := lpVecOfBound (fun j t ↦ bFn t j) hb_meas hb_bdd
      let cVec := lpVecOfBound (fun i t ↦ cFn t i) hc_meas hc_bdd
      primalFeasible (nonnegLInfCone 1 1) (nonnegLInfCone 1 1) (continuousBilin 1 1)
          (continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd) bVec = ∅ ∧
        primalVal (nonnegLInfCone 1 1) (nonnegLInfCone 1 1)
          (continuousBilin 1 1) (continuousBilin 1 1)
          (continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd) bVec cVec = ⊤ ∧
        (0 : EReal) ≤ dualVal (nonnegLInfCone 1 1) (nonnegLInfCone 1 1)
          (continuousBilin 1 1) (continuousBilin 1 1)
          (continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd) bVec cVec ∧
        dualVal (nonnegLInfCone 1 1) (nonnegLInfCone 1 1)
          (continuousBilin 1 1) (continuousBilin 1 1)
          (continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd) bVec cVec ≤ (3 : EReal) ∧
        primalVal (nonnegLInfCone 1 1) (nonnegLInfCone 1 1)
          (continuousBilin 1 1) (continuousBilin 1 1)
          (continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd) bVec cVec ≠
        dualVal (nonnegLInfCone 1 1) (nonnegLInfCone 1 1)
          (continuousBilin 1 1) (continuousBilin 1 1)
          (continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd) bVec cVec := by
  let B : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun t _ _ ↦ if t = 0 then 1 else t
  let K : ℝ → ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ _ ↦ 0
  let bFn : ℝ → Fin 1 → ℝ := fun t _ ↦ Real.sqrt t
  let cFn : ℝ → Fin 1 → ℝ := fun _ _ ↦ 1
  have hB_ae_id : ∀ i j, (fun t ↦ B t i j) =ᵐ[intervalMeasure 1] (fun t : ℝ ↦ t) := fun i j ↦ by
    filter_upwards [ae_ne_zero_intervalMeasure_one] with t ht
    simp [B, ht]
  have hB_meas : ∀ i j, AEStronglyMeasurable (fun t ↦ B t i j) (intervalMeasure 1) :=
    fun i j ↦ continuous_id.aestronglyMeasurable.congr (hB_ae_id i j).symm
  have hB_bdd : ∃ M_B : ℝ, ∀ t ∈ Set.Icc 0 1, ∀ i j, |B t i j| ≤ M_B := by
    refine ⟨1, fun t ht _ _ ↦ ?_⟩
    dsimp [B]
    split_ifs with ht0
    · norm_num
    · exact abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
  have hK_meas : ∀ i j, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.1 p.2 i j)
      ((intervalMeasure 1).prod (intervalMeasure 1)) :=
    fun _ _ ↦ aestronglyMeasurable_const
  have hK_bdd : ∃ M_K : ℝ, ∀ s ∈ Set.Icc 0 1, ∀ t ∈ Set.Icc 0 1, ∀ i j, |K s t i j| ≤ M_K :=
    ⟨0, fun _ _ _ _ _ _ ↦ by norm_num [K]⟩
  have hb_meas : ∀ j, AEStronglyMeasurable (fun t ↦ bFn t j) (intervalMeasure 1) :=
    fun _ ↦ Real.continuous_sqrt.aestronglyMeasurable
  have hb_bdd : ∃ M_b : ℝ, ∀ t ∈ Set.Icc 0 1, ∀ j, |bFn t j| ≤ M_b :=
    ⟨1, fun t ht _ ↦ by
      dsimp [bFn]
      rw [abs_of_nonneg (Real.sqrt_nonneg t)]
      exact Real.sqrt_le_one.mpr ht.2⟩
  have hc_meas : ∀ i, AEStronglyMeasurable (fun t ↦ cFn t i) (intervalMeasure 1) :=
    fun _ ↦ aestronglyMeasurable_const
  have hc_bdd : ∃ M_c : ℝ, ∀ t ∈ Set.Icc 0 1, ∀ i, |cFn t i| ≤ M_c :=
    ⟨1, fun _ _ _ ↦ by norm_num [cFn]⟩
  let bVec := lpVecOfBound (fun j t ↦ bFn t j) hb_meas hb_bdd
  let cVec := lpVecOfBound (fun i t ↦ cFn t i) hc_meas hc_bdd
  have h51 : ∀ t ∈ Set.Icc 0 1, ∀ z : Fin 1 → ℝ,
      (∀ i, (B t *ᵥ z) i ≤ 0) → (∀ j, 0 ≤ z j) → z = 0 := by
    intro t ht z hBz hz
    funext j
    obtain rfl : j = 0 := Subsingleton.elim j 0
    have h0 := hBz 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, B] at h0
    have hB_pos : 0 < (if t = 0 then (1 : ℝ) else t) := by
      split_ifs with ht0
      · norm_num
      · exact lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have hz0 := hz 0
    exact le_antisymm (nonpos_of_mul_nonpos_right h0 hB_pos) hz0
  have hB_nn : ∀ t ∈ Set.Icc 0 1, ∀ i j, 0 ≤ B t i j := fun t ht _ _ ↦ by
    dsimp [B]; split_ifs <;> linarith [ht.1]
  have hB_ae_cont : ∀ i j, ∀ᵐ t ∂(intervalMeasure 1),
      ContinuousWithinAt (fun s ↦ B s i j) (Set.Icc 0 1) t := fun i j ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_ne_zero_intervalMeasure_one] with
      t ht ht0
    have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have heq : (fun s ↦ B s i j) =ᶠ[𝓝[Set.Icc 0 1] t] (fun s : ℝ ↦ s) := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht_pos)] with s hs
      have hs_ne : s ≠ 0 := ( Set.mem_Ioi.mp hs ).ne'
      simp [B, hs_ne]
    exact continuous_id.continuousWithinAt.congr_of_eventuallyEq heq (by simp [B, ht0])
  have hP_empty : primalFeasible (nonnegLInfCone 1 1) (nonnegLInfCone 1 1) (continuousBilin 1 1)
      (continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd) bVec = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    obtain ⟨Cx, hCx_nn, hCx⟩ := lpTop_ae_bound (x 0)
    have hsub_nn : 0 ≤ᵐ[intervalMeasure 1]
        (continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd x 0 - bVec 0) :=
      (mem_posDualCone_nonnegLInfCone_iff.mp hx.2) 0
    have hae_ineq : ∀ᵐ t ∂(intervalMeasure 1), Real.sqrt t ≤ (Cx + 1) * t := by
      filter_upwards [hCx, hsub_nn,
        Lp.coeFn_sub (continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd x 0) (bVec 0),
        continuousLPPrimalOp_ae B K hB_meas hB_bdd hK_meas hK_bdd x 0,
        lpVecOfBound_ae (fun j t ↦ bFn t j) hb_meas hb_bdd 0,
        ae_restrict_mem measurableSet_Icc, ae_ne_zero_intervalMeasure_one] with
          t hxt hdiff hsub hop hbt ht ht0
      have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      change 0 ≤ ((continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd x 0 - bVec 0 :
        LInfSpace 1) : ℝ → ℝ) t at hdiff
      change ((continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd x 0 - bVec 0 :
        LInfSpace 1) : ℝ → ℝ) t = _ at hsub
      rw [hsub, Pi.sub_apply, hop, hbt] at hdiff
      simp only [Fin.sum_univ_one, B, ht0, ↓reduceIte, K, mul_zero, ite_self, integral_zero,
        sub_zero, bFn] at hdiff
      have hx_le : (x 0 : ℝ → ℝ) t ≤ Cx + 1 := by linarith [(abs_le.mp hxt).2]
      have hmul : (x 0 : ℝ → ℝ) t * t ≤ (Cx + 1) * t :=
        mul_le_mul_of_nonneg_right hx_le ht_pos.le
      linarith
    let r : ℝ := min (1 / 2) (1 / ((Cx + 1) ^ 2 * 2))
    have hr_pos : 0 < r := by
      dsimp [r]
      exact lt_min (by norm_num) (by positivity)
    have hr_le : r ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hmeas_pos : intervalMeasure 1 (Set.Ioo 0 r) ≠ 0 := by
      rw [intervalMeasure_def, Measure.restrict_apply measurableSet_Ioo]
      have hinter : Set.Ioo 0 r ∩ Set.Icc 0 1 = Set.Ioo 0 r :=
        Set.inter_eq_left.mpr fun s hs ↦ ⟨hs.1.le, hs.2.le.trans hr_le⟩
      rw [hinter, Real.volume_Ioo, sub_zero]
      exact (ENNReal.ofReal_pos.mpr hr_pos).ne'
    have hex : ∃ t₀ ∈ Set.Ioo 0 r, Real.sqrt t₀ ≤ (Cx + 1) * t₀ := by
      by_contra hnone
      push Not at hnone
      apply hmeas_pos
      refine measure_mono_null (fun t ht ↦ ?_) (ae_iff.mp hae_ineq)
      exact not_le.mpr (hnone t ht)
    obtain ⟨t₀, ⟨ht₀_pos, ht₀_lt⟩, ht₀_ineq⟩ := hex
    have hsq : t₀ ≤ (Cx + 1) ^ 2 * t₀ ^ 2 := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg t₀) ht₀_ineq 2
      rwa [Real.sq_sqrt ht₀_pos.le, mul_pow] at h1
    have ht₀_ub : t₀ < 1 / ((Cx + 1) ^ 2 * 2) := lt_of_lt_of_le ht₀_lt (min_le_right _ _)
    have hprod_lt : (Cx + 1) ^ 2 * 2 * t₀ < 1 :=
      (lt_div_iff₀' (by positivity)).mp ht₀_ub
    nlinarith
  have hP_val : primalVal (nonnegLInfCone 1 1) (nonnegLInfCone 1 1)
      (continuousBilin 1 1) (continuousBilin 1 1)
      (continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd) bVec cVec = ⊤ := by
    simp [primalVal_def, hP_empty]
  have h0_dual : (0 : LInfVec 1 1) ∈ dualFeasible (nonnegLInfCone 1 1) (nonnegLInfCone 1 1)
      (continuousBilin 1 1) (continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd) cVec := by
    refine ⟨(nonnegLInfCone 1 1).zero_mem, ?_⟩
    rw [map_zero, neg_zero, zero_add]
    refine mem_posDualCone_nonnegLInfCone_iff.mpr fun i ↦ ?_
    filter_upwards [lpVecOfBound_ae (fun i t ↦ cFn t i) hc_meas hc_bdd i] with t hct
    simp only [Pi.zero_apply]; rw [hct]; norm_num [cFn]
  have hD_ge : (0 : EReal) ≤ dualVal (nonnegLInfCone 1 1) (nonnegLInfCone 1 1)
      (continuousBilin 1 1) (continuousBilin 1 1)
      (continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd) bVec cVec := by
    rw [dualVal_def]
    exact le_sSup ⟨0, h0_dual, by simp⟩
  have hD_le : dualVal (nonnegLInfCone 1 1) (nonnegLInfCone 1 1)
      (continuousBilin 1 1) (continuousBilin 1 1)
      (continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd) bVec cVec ≤ (3 : EReal) := by
    rw [dualVal_def]
    refine sSup_le ?_
    rintro _ ⟨y, hy, rfl⟩
    dsimp only
    rw [show (3 : EReal) = ((3 : ℝ) : EReal) by rfl, EReal.coe_le_coe_iff,
      continuousBilin_apply, Fin.sum_univ_one]
    obtain ⟨Cy, hCy_nn, hCy⟩ := lpTop_ae_bound (y 0)
    let δ : ℝ := 1 / (Cy + 1)
    have hCy1_pos : 0 < Cy + 1 := by linarith
    have hδ_pos : 0 < δ := div_pos zero_lt_one hCy1_pos
    have hδ_le : δ ≤ 1 := (div_le_one hCy1_pos).mpr (by linarith)
    let g₁ : ℝ → ℝ := Set.indicator (Set.Icc 0 δ) (fun _ ↦ Cy + 1)
    let g₂ : ℝ → ℝ := Set.indicator (Set.Icc δ 1) (fun t ↦ 1 / Real.sqrt t)
    have hg₁_int : Integrable g₁ (intervalMeasure 1) :=
      (integrable_const (Cy + 1)).indicator measurableSet_Icc
    have hg₂_int : Integrable g₂ (intervalMeasure 1) := by
      rw [intervalMeasure_def]
      have hcont : ContinuousOn (fun t : ℝ ↦ 1 / Real.sqrt t) (Set.Icc δ 1) :=
        continuousOn_const.div Real.continuous_sqrt.continuousOn fun t ht ↦
          (Real.sqrt_pos.mpr (lt_of_lt_of_le hδ_pos ht.1)).ne'
      have hintOn : IntegrableOn (fun t : ℝ ↦ 1 / Real.sqrt t) (Set.Icc δ 1) volume :=
        hcont.integrableOn_Icc
      exact (integrable_indicator_iff measurableSet_Icc).mpr
        (hintOn.mono_measure Measure.restrict_le_self)
    have hsub_nn : 0 ≤ᵐ[intervalMeasure 1]
        (-continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd y 0 + cVec 0) :=
      (mem_posDualCone_nonnegLInfCone_iff.mp hy.2) 0
    have hle_ae : ∀ᵐ t ∂(intervalMeasure 1),
        (y 0 : ℝ → ℝ) t * (bVec 0 : ℝ → ℝ) t ≤ g₁ t + g₂ t := by
      filter_upwards [hy.1 0, hCy, hsub_nn,
        Lp.coeFn_add (-continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd y 0) (cVec 0),
        Lp.coeFn_neg (continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd y 0),
        continuousLPDualOp_ae B K hB_meas hB_bdd hK_meas hK_bdd y 0,
        lpVecOfBound_ae (fun j t ↦ bFn t j) hb_meas hb_bdd 0,
        lpVecOfBound_ae (fun i t ↦ cFn t i) hc_meas hc_bdd 0,
        ae_restrict_mem measurableSet_Icc, ae_ne_zero_intervalMeasure_one] with
          t hy_nn hyt hdual hadd hneg hop hbt hct ht ht0
      change 0 ≤ (y 0 : ℝ → ℝ) t at hy_nn
      change 0 ≤ ((-continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd y 0 + cVec 0 :
        LInfSpace 1) : ℝ → ℝ) t at hdual
      change ((-continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd y 0 + cVec 0 :
        LInfSpace 1) : ℝ → ℝ) t = _ at hadd
      change ((-continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd y 0 :
        LInfSpace 1) : ℝ → ℝ) t = _ at hneg
      rw [hadd, Pi.add_apply, hneg, Pi.neg_apply, hop, hct] at hdual
      simp only [Fin.sum_univ_one, B, ht0, ↓reduceIte, K, zero_mul, ite_self, integral_zero,
        sub_zero, cFn] at hdual
      rw [hbt]
      dsimp [bFn]
      by_cases htδ : t ≤ δ
      · have hg₁_val : g₁ t = Cy + 1 :=
          Set.indicator_of_mem (show t ∈ Set.Icc 0 δ from ⟨ht.1, htδ⟩) _
        have hg₂_nn : 0 ≤ g₂ t :=
          Set.indicator_nonneg (fun s _ ↦ div_nonneg zero_le_one (Real.sqrt_nonneg s)) t
        have hy_le : (y 0 : ℝ → ℝ) t ≤ Cy + 1 := by linarith [(abs_le.mp hyt).2]
        have hsq_le : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht.2
        have hprod : (y 0 : ℝ → ℝ) t * Real.sqrt t ≤ (Cy + 1) * 1 :=
          mul_le_mul hy_le hsq_le (Real.sqrt_nonneg t) hCy1_pos.le
        linarith
      · push Not at htδ
        have hg₁_nn : 0 ≤ g₁ t := Set.indicator_nonneg (fun _ _ ↦ hCy1_pos.le) t
        have hg₂_val : g₂ t = 1 / Real.sqrt t :=
          Set.indicator_of_mem (show t ∈ Set.Icc δ 1 from ⟨htδ.le, ht.2⟩) _
        have ht_pos : 0 < t := lt_trans hδ_pos htδ
        have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
        have hmul_le : (y 0 : ℝ → ℝ) t * Real.sqrt t * Real.sqrt t ≤ 1 := by
          rw [mul_assoc, Real.mul_self_sqrt ht_pos.le, mul_comm]
          linarith
        have hdiv : (y 0 : ℝ → ℝ) t * Real.sqrt t ≤ 1 / Real.sqrt t :=
          (le_div_iff₀ hsq_pos).mpr hmul_le
        linarith
    have hint_le := integral_mono_ae (lpTop_mul_integrable (y 0) (bVec 0))
      (show Integrable (fun t ↦ g₁ t + g₂ t) (intervalMeasure 1) from hg₁_int.add hg₂_int) hle_ae
    have hint_g₁ : ∫ t, g₁ t ∂(intervalMeasure 1) = 1 := by
      dsimp [g₁]
      rw [intervalMeasure_def, integral_indicator measurableSet_Icc,
        Measure.restrict_restrict measurableSet_Icc]
      have hinter : Set.Icc 0 δ ∩ Set.Icc 0 1 = Set.Icc 0 δ :=
        Set.inter_eq_left.mpr fun s hs ↦ ⟨hs.1, hs.2.trans hδ_le⟩
      rw [hinter, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal hδ_pos.le]
      dsimp [δ]
      exact div_mul_cancel₀ 1 hCy1_pos.ne'
    have hint_g₂ : ∫ t, g₂ t ∂(intervalMeasure 1) = 2 - 2 * Real.sqrt δ := by
      dsimp [g₂]
      rw [intervalMeasure_def, integral_indicator measurableSet_Icc,
        Measure.restrict_restrict measurableSet_Icc]
      have hinter : Set.Icc δ 1 ∩ Set.Icc 0 1 = Set.Icc δ 1 :=
        Set.inter_eq_left.mpr fun s hs ↦ ⟨hδ_pos.le.trans hs.1, hs.2⟩
      rw [hinter, integral_inv_sqrt_Icc hδ_pos hδ_le]
    rw [integral_add hg₁_int hg₂_int, hint_g₁, hint_g₂] at hint_le
    linarith [Real.sqrt_nonneg δ]
  refine ⟨B, K, hB_meas, hB_bdd, hK_meas, hK_bdd, bFn, cFn, hb_meas, hb_bdd, hc_meas, hc_bdd,
    h51, hB_nn, fun _ _ _ _ _ _ ↦ le_rfl, fun _ _ _ ↦ zero_le_one, hB_ae_cont,
    fun _ ↦ Real.continuous_sqrt.continuousOn, fun _ ↦ continuousOn_const,
    fun _ _ ↦ continuousOn_const, hP_empty, hP_val, hD_ge, hD_le, ?_⟩
  intro heq
  rw [hP_val] at heq
  have hlt : (⊤ : EReal) < ⊤ := by
    calc (⊤ : EReal) = dualVal (nonnegLInfCone 1 1) (nonnegLInfCone 1 1)
          (continuousBilin 1 1) (continuousBilin 1 1)
          (continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd) bVec cVec := heq
      _ ≤ (3 : EReal) := hD_le
      _ < ⊤ := EReal.coe_lt_top 3
  exact lt_irrefl _ hlt

/-- Non-degenerate joint witness on `[0, 1]` satisfying all hypotheses of
`continuousLP_strong_duality_of_continuous` with `0 < T`, `B ≠ 0`, `K ≠ 0`, `bFn ≠ 0`, and
`cFn ≠ 0` (`B t = 1`, `K s t = s * t`, `bFn t = t`, `cFn t = 1 + t`). -/
theorem continuousLP_strong_duality_witness :
    ∃ (T : ℝ), 0 < T ∧
      ∃ (B : ℝ → Matrix (Fin 1) (Fin 1) ℝ) (K : ℝ → ℝ → Matrix (Fin 1) (Fin 1) ℝ)
        (bFn cFn : ℝ → Fin 1 → ℝ),
        B 0 ≠ 0 ∧ K 1 1 ≠ 0 ∧ bFn 1 ≠ 0 ∧ cFn 0 ≠ 0 ∧
        (∀ i j, ContinuousOn (fun t ↦ B t i j) (Set.Icc 0 T)) ∧
        (∀ i j, ContinuousOn (fun p : ℝ × ℝ ↦ K p.1 p.2 i j) (Set.Icc 0 T ×ˢ Set.Icc 0 T)) ∧
        (∀ j, ContinuousOn (fun t ↦ bFn t j) (Set.Icc 0 T)) ∧
        (∀ i, ContinuousOn (fun t ↦ cFn t i) (Set.Icc 0 T)) ∧
        (∀ t ∈ Set.Icc 0 T, ∀ z : Fin 1 → ℝ,
          (∀ i, (B t *ᵥ z) i ≤ 0) → (∀ j, 0 ≤ z j) → z = 0) ∧
        (∀ t ∈ Set.Icc 0 T, ∀ i j, 0 ≤ B t i j) ∧
        (∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ i j, 0 ≤ K s t i j) ∧
        (∀ t ∈ Set.Icc 0 T, ∀ i, 0 ≤ cFn t i) := by
  let B : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ ↦ 1
  let K : ℝ → ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun s t _ _ ↦ s * t
  let bFn : ℝ → Fin 1 → ℝ := fun t _ ↦ t
  let cFn : ℝ → Fin 1 → ℝ := fun t _ ↦ 1 + t
  refine ⟨1, zero_lt_one, B, K, bFn, cFn,
    fun h ↦ by have h1 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) h; norm_num [B] at h1,
    fun h ↦ by have h1 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) h; norm_num [K] at h1,
    fun h ↦ by have h1 := congrFun h 0; norm_num [bFn] at h1,
    fun h ↦ by have h1 := congrFun h 0; norm_num [cFn] at h1,
    fun _ _ ↦ continuousOn_const,
    fun _ _ ↦ (continuous_fst.mul continuous_snd).continuousOn,
    fun _ ↦ continuous_id.continuousOn,
    fun _ ↦ (continuous_const.add continuous_id).continuousOn,
    fun t _ z hBz hz ↦ funext fun j ↦ ?_,
    fun _ _ _ _ ↦ zero_le_one,
    fun s hs t ht _ _ ↦ mul_nonneg hs.1 ht.1,
    fun t ht _ ↦ by dsimp [cFn]; linarith [ht.1]⟩
  obtain rfl : j = 0 := Subsingleton.elim j 0
  have h0 := hBz 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, B, one_mul] at h0
  exact le_antisymm h0 (hz 0)

end ContinuousLPErrataAndWitness

end Papers.arxiv_2211_02522
