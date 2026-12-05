module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Lang, Aleš Nekvinda, "Embedding between
   Lebesgue and weak Lebesgue sequence spaces is strictly singular", arXiv:2203.07299 (v1),
   https://arxiv.org/abs/2203.07299. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.CalderonNormability
public import Papers.arxiv_2203_07299.Preliminaries

import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
import PaperLib.MeasureTheory.Function.LorentzDecomposition
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Weak Lebesgue Sequence Space `ℓ_{p,∞}`, Calderón's Norm, and the Natural Embedding

This module formalizes the weak Lebesgue sequence space `WeakLpSeq p` (`ℓ_{p,∞}`), Calderón's
equivalent maximal function norm `weakLpSeqMaxENorm p`, the failure of the triangle inequality for
the quasi-norm `weakLpSeqQuasiNorm p`, the continuous linear embedding
`lpToWeakLpCLM : ℓ_p ↪ ℓ_{p,∞}`, strictness of the inclusion `ℓ_p ⊂ ℓ_{p,∞}`, and exact
`D_p = 1` from Section 2 of Jan Lang and Aleš Nekvinda, *Embedding between Lebesgue and weak
Lebesgue sequence spaces is strictly singular* (`arXiv:2203.07299v1`), in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2203_07299.lpSeqENorm`, `Papers.arxiv_2203_07299.weakLpSeqENorm`,
  `Papers.arxiv_2203_07299.weakLpSeqQuasiNorm`,
  `Papers.arxiv_2203_07299.exists_weakLpSeqQuasiNorm_add_gt`
* `Papers.arxiv_2203_07299.weakLpSeqMaxENorm`,
  `Papers.arxiv_2203_07299.isSeqFunctionNorm_lpSeqENorm`,
  `Papers.arxiv_2203_07299.fact_isSeqFunctionNorm_lpSeqENorm`,
  `Papers.arxiv_2203_07299.isSeqFunctionNorm_weakLpSeqMaxENorm`,
  `Papers.arxiv_2203_07299.fact_isSeqFunctionNorm_weakLpSeqMaxENorm`
* `Papers.arxiv_2203_07299.WeakLpSeq`,
  `Papers.arxiv_2203_07299.WeakLpSeq.equivSeqBanachFunctionSpace`,
  `Papers.arxiv_2203_07299.weakLpSeqQuasiNorm_le_norm`,
  `Papers.arxiv_2203_07299.norm_le_mul_weakLpSeqQuasiNorm`
* `Papers.arxiv_2203_07299.lpToWeakLpCLM`,
  `Papers.arxiv_2203_07299.exists_mem_weakLpSeq_not_memℓp`,
  `Papers.arxiv_2203_07299.embeddingQuasiNormConst`,
  `Papers.arxiv_2203_07299.embeddingQuasiNormConst_eq_one`

## Source correspondence

Corresponds to `arXiv:2203.07299v1`, Section 2: Definition 2.7, Lemma 2.8 (`\label{vnor}`), and
equation (2.2) (`\label{dcehoiefroir}`).
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal lp

namespace Papers.arxiv_2203_07299

@[expose] public section

/-! ### 1. Lebesgue and Weak Lebesgue Sequence Functionals -/

/-- Extended-real `ℓ_p` sequence functional via `seqERearrangement` for `0 < p < ∞`. -/
noncomputable def lpSeqENorm (p : ℝ≥0∞) (u : ℕ → ℝ) : ℝ≥0∞ :=
  if p = 0 ∨ p = ∞ then MeasureTheory.eLpNorm u p Measure.count
  else (∑' j : ℕ, seqERearrangement u j ^ p.toReal) ^ (1 / p.toReal)

/-- Definitional unfolding of `lpSeqENorm`. -/
theorem lpSeqENorm_def (p : ℝ≥0∞) (u : ℕ → ℝ) :
    lpSeqENorm p u =
      if p = 0 ∨ p = ∞ then MeasureTheory.eLpNorm u p Measure.count
      else (∑' j : ℕ, seqERearrangement u j ^ p.toReal) ^ (1 / p.toReal) := rfl

/-- Rearrangement series formula for `lpSeqENorm p u` when `0 < p < ∞`. -/
theorem lpSeqENorm_of_ne {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) (u : ℕ → ℝ) :
    lpSeqENorm p u = (∑' j : ℕ, seqERearrangement u j ^ p.toReal) ^ (1 / p.toReal) := by
  simp [lpSeqENorm, hp0, hp]

/-- Equality of `lpSeqENorm p u` and `eLpNorm u p Measure.count` for all `p : ℝ≥0∞`. -/
theorem lpSeqENorm_eq_eLpNorm (p : ℝ≥0∞) (u : ℕ → ℝ) :
    lpSeqENorm p u = MeasureTheory.eLpNorm u p Measure.count := by
  by_cases hp : p = 0 ∨ p = ∞
  · simp [lpSeqENorm, hp]
  push Not at hp; rcases hp with ⟨hp0, hptop⟩
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hu_meas : AEStronglyMeasurable u Measure.count := Measurable.of_discrete.aestronglyMeasurable
  rw [lpSeqENorm_of_ne hp0 hptop u,
    MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hu_meas,
    ← Measure.count.lintegral_rpow_decreasingRearrangement hu_meas.eNorm hp_pos]
  congr 1
  let A : ℕ → Set ℝ := fun j ↦ Set.Ico (j : ℝ) ((j : ℝ) + 1) ∩ Set.Ioi 0
  have hA_meas : ∀ j, MeasurableSet (A j) := fun _ ↦ measurableSet_Ico.inter measurableSet_Ioi
  have hA_disj : Pairwise (fun i j ↦ Disjoint (A i) (A j)) := fun i j hij ↦ by
    refine Set.disjoint_left.mpr fun s hsi hsj ↦ ?_
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · linarith [hsi.1.2, hsj.1.1, (show (i : ℝ) + 1 ≤ j by exact_mod_cast Nat.succ_le_of_lt hlt)]
    · linarith [hsj.1.2, hsi.1.1, (show (j : ℝ) + 1 ≤ i by exact_mod_cast Nat.succ_le_of_lt hgt)]
  have hA_union : (⋃ j : ℕ, A j) = Set.Ioi (0 : ℝ) := by
    ext s; simp only [mem_iUnion, A, mem_inter_iff, mem_Ico, mem_Ioi]
    exact ⟨fun ⟨_, _, hs⟩ ↦ hs, fun hs ↦ ⟨⌊s⌋₊, ⟨Nat.floor_le hs.le, Nat.lt_floor_add_one s⟩, hs⟩⟩
  have hA_vol : ∀ j : ℕ, volume (A j) = 1 := fun j ↦ by
    cases j with
    | zero =>
      have h0 : A 0 = Set.Ioo (0 : ℝ) 1 := by
        ext s; simp only [A, Nat.cast_zero, zero_add, mem_inter_iff, mem_Ico, mem_Ioi, mem_Ioo]
        exact ⟨fun ⟨⟨_, h1⟩, h0⟩ ↦ ⟨h0, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨⟨h0.le, h1⟩, h0⟩⟩
      rw [h0, Real.volume_Ioo]; norm_num
    | succ j =>
      rw [show A (j + 1) = Set.Ico ((j + 1 : ℕ) : ℝ) (((j + 1 : ℕ) : ℝ) + 1) from
        inter_eq_left.mpr fun s hs ↦ (by positivity : (0 : ℝ) < (j + 1 : ℕ)).trans_le hs.1,
        Real.volume_Ico]; simp
  rw [← hA_union, lintegral_iUnion hA_meas hA_disj]
  refine tsum_congr fun j ↦ ?_
  rw [setLIntegral_congr_fun (hA_meas j) fun s hs ↦ by
    rw [count_decreasingRearrangement_eq_seqERearrangement u j hs.1],
    setLIntegral_const, hA_vol j, mul_one]

/-- Equality of `lpSeqENorm p u` and the diagonal Lorentz norm `eLorentzNorm u p p Measure.count`.
-/
theorem lpSeqENorm_eq_eLorentzNorm (p : ℝ≥0∞) (u : ℕ → ℝ) :
    lpSeqENorm p u = MeasureTheory.eLorentzNorm u p p Measure.count := by
  rw [lpSeqENorm_eq_eLpNorm,
    MeasureTheory.eLorentzNorm_same_eq_eLpNorm Measurable.of_discrete.aestronglyMeasurable]

/-- For `0 < p < ∞`, finiteness of `lpSeqENorm p u` is equivalent to `Memℓp u p`. -/
theorem lpSeqENorm_lt_top_iff_memℓp {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) (u : ℕ → ℝ) :
    lpSeqENorm p u < ∞ ↔ Memℓp u p := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [lpSeqENorm_eq_eLpNorm, MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp
    Measurable.of_discrete.aestronglyMeasurable, lintegral_count,
    ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hp_pos),
    memℓp_gen_iff hp_pos, lt_top_iff_ne_top]
  rw [show (fun i : ℕ ↦ ‖u i‖ₑ ^ p.toReal) = fun i ↦ ENNReal.ofReal (‖u i‖ ^ p.toReal) by
    ext i; rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]]
  exact ⟨fun h ↦ by simpa only [ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)] using
    ENNReal.summable_toReal h, Summable.tsum_ofReal_ne_top⟩

/-- Compatibility of Mathlib's `lp` norm with `(lpSeqENorm p x).toReal` for `1 ≤ p < ∞`. -/
theorem norm_lp_eq_lpSeqENorm_toReal {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (x : lp (fun _ : ℕ ↦ ℝ) p) : ‖x‖ = (lpSeqENorm p x).toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [lp.norm_eq_tsum_rpow hp_pos x, lpSeqENorm_eq_eLpNorm,
    MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp
      Measurable.of_discrete.aestronglyMeasurable, lintegral_count, ← ENNReal.toReal_rpow]
  congr 1
  rw [show (fun i : ℕ ↦ ‖x i‖ₑ ^ p.toReal) = fun i ↦ ENNReal.ofReal (‖x i‖ ^ p.toReal) by
      ext i; rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le],
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) ((lp.memℓp x).summable hp_pos),
    ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]

/-- Rearrangement formula `‖x‖ = (∑' j, x*(j)^p)^{1/p}` for `x ∈ ℓ_p` (`1 ≤ p < ∞`). -/
theorem norm_lp_eq_tsum_seqRearrangement {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (x : lp (fun _ : ℕ ↦ ℝ) p) :
    ‖x‖ = (∑' j : ℕ, seqRearrangement x j ^ p.toReal) ^ (1 / p.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hsum : Summable (fun i : ℕ ↦ |x i| ^ p.toReal) := by
    simpa only [Real.norm_eq_abs] using (lp.memℓp x).summable hp_pos
  have hnull : Tendsto (fun i : ℕ ↦ |x i|) cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop]
    have hcomp := ((Real.continuous_rpow_const (one_div_nonneg.mpr hp_pos.le)).tendsto 0).comp
      hsum.tendsto_atTop_zero
    rw [Function.comp_def, Real.zero_rpow (one_div_ne_zero hp_pos.ne')] at hcomp
    refine hcomp.congr' (Eventually.of_forall fun i ↦ ?_)
    rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  have htsum_enorm :=
    TauCeti.tsum_ofReal_decreasingRearrangement_rpow (fun i ↦ abs_nonneg (x i)) hnull hp_pos
  change ∑' j : ℕ, ENNReal.ofReal (seqRearrangement x j) ^ p.toReal =
    ∑' i : ℕ, ENNReal.ofReal |x i| ^ p.toReal at htsum_enorm
  rw [show (fun j : ℕ ↦ ENNReal.ofReal (seqRearrangement x j) ^ p.toReal) =
      fun j ↦ ENNReal.ofReal (seqRearrangement x j ^ p.toReal) by
        ext j; exact ENNReal.ofReal_rpow_of_nonneg (seqRearrangement_nonneg x j) hp_pos.le,
    show (fun i : ℕ ↦ ENNReal.ofReal |x i| ^ p.toReal) =
      fun i ↦ ENNReal.ofReal (|x i| ^ p.toReal) by
        ext i; exact ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hsum] at htsum_enorm
  have hsum_rearr : Summable (fun j : ℕ ↦ seqRearrangement x j ^ p.toReal) := by
    have hne : (∑' j : ℕ, ENNReal.ofReal (seqRearrangement x j ^ p.toReal)) ≠ ∞ := by
      rw [htsum_enorm]; exact ENNReal.ofReal_ne_top
    simpa only [ENNReal.toReal_ofReal (Real.rpow_nonneg (seqRearrangement_nonneg x _) _)] using
      ENNReal.summable_toReal hne
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun _ ↦ Real.rpow_nonneg (seqRearrangement_nonneg x _) _) hsum_rearr] at htsum_enorm
  have htsum_eq : (∑' j : ℕ, seqRearrangement x j ^ p.toReal) = ∑' i : ℕ, |x i| ^ p.toReal :=
    (ENNReal.ofReal_eq_ofReal_iff
      (tsum_nonneg fun _ ↦ Real.rpow_nonneg (seqRearrangement_nonneg x _) _)
      (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).mp htsum_enorm
  rw [lp.norm_eq_tsum_rpow hp_pos x, htsum_eq]; simp only [Real.norm_eq_abs]

private lemma eLpNorm_top_count_eq_iSup (w : ℕ → ℝ) :
    MeasureTheory.eLpNorm w ∞ Measure.count = ⨆ i : ℕ, ‖w i‖ₑ := by
  rw [MeasureTheory.eLpNorm_exponent_top Measurable.of_discrete.aestronglyMeasurable]
  refine le_antisymm ?_ ?_
  · exact eLpNormEssSup_le_of_ae_eNorm_bound
      (Eventually.of_forall fun i ↦ le_iSup (fun k ↦ ‖w k‖ₑ) i)
  · exact iSup_le (Measure.ae_count_iff.mp (eNorm_ae_le_eLpNormEssSup w Measure.count))

/-- For `1 ≤ p`, `lpSeqENorm p` satisfies `IsSeqFunctionNorm`. -/
theorem isSeqFunctionNorm_lpSeqENorm {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    IsSeqFunctionNorm (lpSeqENorm p) where
  map_add_le _ _ := by
    simp only [lpSeqENorm_eq_eLpNorm]; exact MeasureTheory.eLpNorm_add_le Fact.out
  map_smul c u := by
    simp only [lpSeqENorm_eq_eLpNorm]
    rw [MeasureTheory.eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs]
  eq_zero_iff u := by
    rw [lpSeqENorm_eq_eLpNorm,
      MeasureTheory.eLpNorm_eq_zero_iff (zero_lt_one.trans_le Fact.out).ne',
      EventuallyEq, Measure.ae_count_iff]
    exact ⟨fun h ↦ funext h, fun h i ↦ congrFun h i⟩
  map_abs u := by
    simp only [lpSeqENorm_eq_eLpNorm]
    exact (MeasureTheory.eLpNorm_norm u Measurable.of_discrete.aestronglyMeasurable).symm
  mono_abs u v huv := by
    simp only [lpSeqENorm_eq_eLpNorm]
    exact MeasureTheory.eLpNorm_mono Measurable.of_discrete.aestronglyMeasurable fun i ↦ by
      have hi : |u i| ≤ |v i| := huv i; simpa only [Real.norm_eq_abs] using hi
  tendsto_of_monotone u v hu0 hmono hlim := by
    have hun_nn : ∀ n i, 0 ≤ u n i := fun n i ↦ (hu0 i).trans (hmono (Nat.zero_le n) i)
    rcases eq_or_ne p ∞ with rfl | hp
    · simp_rw [lpSeqENorm_eq_eLpNorm, eLpNorm_top_count_eq_iSup]
      have hcoord_mono : ∀ i, Monotone (fun n ↦ ‖u n i‖ₑ) := fun i n m hnm ↦ by
        change ‖u n i‖ₑ ≤ ‖u m i‖ₑ
        rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (hun_nn n i), abs_of_nonneg (hun_nn m i)]
        exact ENNReal.ofReal_le_ofReal (hmono hnm i)
      have hcoord_sup : ∀ i, (⨆ n, ‖u n i‖ₑ) = ‖v i‖ₑ := fun i ↦
        tendsto_nhds_unique (tendsto_atTop_iSup (hcoord_mono i))
          ((continuous_eNorm.tendsto _).comp (hlim i))
      have hsup_eq : (⨆ i, ‖v i‖ₑ) = ⨆ n, ⨆ i, ‖u n i‖ₑ := by
        simp_rw [← hcoord_sup]; exact iSup_comm
      rw [hsup_eq]
      exact tendsto_atTop_iSup fun n m hnm ↦ iSup_mono fun i ↦ hcoord_mono i hnm
    · have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
      have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
      simp_rw [show ∀ w : ℕ → ℝ, lpSeqENorm p w =
          (∫⁻ i : ℕ, ‖w i‖ₑ ^ p.toReal ∂Measure.count) ^ (1 / p.toReal) from fun w ↦ by
        rw [lpSeqENorm_eq_eLpNorm, MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp
          Measurable.of_discrete.aestronglyMeasurable]]
      refine ((ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto _).comp ?_
      refine lintegral_tendsto_of_tendsto_of_monotone (fun _ ↦ Measurable.of_discrete.aemeasurable)
        (Eventually.of_forall fun i n m hnm ↦ ?_) (Eventually.of_forall fun i ↦ ?_)
      · refine ENNReal.rpow_le_rpow ?_ hp_pos.le
        rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (hun_nn n i), abs_of_nonneg (hun_nn m i)]
        exact ENNReal.ofReal_le_ofReal (hmono hnm i)
      · exact ((ENNReal.continuous_rpow_const (y := p.toReal)).tendsto _).comp
          ((continuous_eNorm.tendsto _).comp (hlim i))
  lt_top_of_finite_support u hfin := by
    rcases eq_or_ne p ∞ with rfl | hp
    · rw [lpSeqENorm_eq_eLpNorm, eLpNorm_top_count_eq_iSup]
      by_cases hne : hfin.toFinset.Nonempty
      · refine (iSup_le fun i ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r :=
            max 0 (hfin.toFinset.sup' hne (|u ·|))))
        rw [← ofReal_norm, Real.norm_eq_abs]
        refine ENNReal.ofReal_le_ofReal ?_
        by_cases hi : i ∈ hfin.toFinset
        · exact (Finset.le_sup' (|u ·|) hi).trans (le_max_right _ _)
        · simp [Function.notMem_support.mp fun h ↦ hi (hfin.mem_toFinset.mpr h)]
      · refine (iSup_le fun i ↦ ?_).trans_lt ENNReal.zero_lt_top
        simp [Function.notMem_support.mp fun h ↦ hne ⟨i, hfin.mem_toFinset.mpr h⟩]
    · have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
      rw [lpSeqENorm_lt_top_iff_memℓp hp0 hp, memℓp_gen_iff (ENNReal.toReal_pos hp0 hp)]
      exact summable_of_ne_finset_zero (s := hfin.toFinset) fun i hi ↦ by
        have hu0 : u i = 0 := Function.notMem_support.mp fun h ↦ hi (hfin.mem_toFinset.mpr h)
        simp [hu0, Real.zero_rpow (ENNReal.toReal_pos hp0 hp).ne']

/-- Scoped `Fact` instance equipping `SeqBanachFunctionSpace (lpSeqENorm p)` (`1 ≤ p`) with its
sequence Banach function norm structure. -/
scoped instance fact_isSeqFunctionNorm_lpSeqENorm {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    Fact (IsSeqFunctionNorm (lpSeqENorm p)) :=
  ⟨by exact isSeqFunctionNorm_lpSeqENorm⟩

/-- Extended-real weak Lebesgue sequence functional
`‖u‖_{p,∞} = sup_{j ≥ 0} (j + 1)^{1/p} u*(j)`. -/
noncomputable def weakLpSeqENorm (p : ℝ≥0∞) (u : ℕ → ℝ) : ℝ≥0∞ :=
  if p = 0 then 0
  else ⨆ j : ℕ, ENNReal.ofReal (j + 1 : ℝ) ^ (p⁻¹).toReal * seqERearrangement u j

/-- Definitional unfolding of `weakLpSeqENorm`. -/
theorem weakLpSeqENorm_def (p : ℝ≥0∞) (u : ℕ → ℝ) :
    weakLpSeqENorm p u =
      if p = 0 then 0
      else ⨆ j : ℕ, ENNReal.ofReal (j + 1 : ℝ) ^ (p⁻¹).toReal * seqERearrangement u j := rfl

/-- Supremum formula for `weakLpSeqENorm p u` when `p ≠ 0`. -/
theorem weakLpSeqENorm_of_ne_zero {p : ℝ≥0∞} (hp0 : p ≠ 0) (u : ℕ → ℝ) :
    weakLpSeqENorm p u =
      ⨆ j : ℕ, ENNReal.ofReal (j + 1 : ℝ) ^ (p⁻¹).toReal * seqERearrangement u j :=
  ite_eq_right_iff.mpr fun h ↦ (hp0 h).elim

/-- Equality of `weakLpSeqENorm p u` and `eLorentzNorm u p ∞ Measure.count`. -/
theorem weakLpSeqENorm_eq_eLorentzNorm (p : ℝ≥0∞) (u : ℕ → ℝ) :
    weakLpSeqENorm p u = MeasureTheory.eLorentzNorm u p ∞ Measure.count := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [weakLpSeqENorm]
  rw [weakLpSeqENorm_of_ne_zero hp0, MeasureTheory.eLorentzNorm_top_right u hp0 Measure.count]
  refine le_antisymm (iSup_le fun j ↦ ?_) (iSup₂_le fun s (hs : 0 < s) ↦ ?_)
  · rcases eq_or_ne (seqERearrangement u j) ∞ with htop | hntop
    · refine le_iSup₂_of_le ((j : ℝ) + 1 / 2) (show (0 : ℝ) < (j : ℝ) + 1 / 2 by positivity) ?_
      rw [count_decreasingRearrangement_eq_seqERearrangement u j ⟨by linarith, by linarith⟩, htop,
        ENNReal.mul_top (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity))
          ENNReal.ofReal_ne_top).ne',
        ENNReal.mul_top (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity))
          ENNReal.ofReal_ne_top).ne']
    · have hcont : ContinuousAt
          (fun t : ℝ ↦ ENNReal.ofReal t ^ (p⁻¹).toReal * seqERearrangement u j) ((j : ℝ) + 1) :=
        ENNReal.Tendsto.mul_const
          (((ENNReal.continuous_rpow_const (y := (p⁻¹).toReal)).tendsto _).comp
            (ENNReal.continuous_ofReal.tendsto _)) (Or.inr hntop)
      have hten : Tendsto
          (fun k : ℕ ↦
            ENNReal.ofReal ((j : ℝ) + 1 - 1 / ((k : ℝ) + 2)) ^ (p⁻¹).toReal *
              seqERearrangement u j)
          atTop (𝓝 (ENNReal.ofReal (j + 1 : ℝ) ^ (p⁻¹).toReal * seqERearrangement u j)) := by
        refine hcont.tendsto.comp ?_
        simpa only [sub_zero] using tendsto_const_nhds.sub
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.comp (tendsto_add_atTop_nat 1)
            |>.congr fun k ↦ by dsimp only [Function.comp_def]; push_cast; ring_nf)
      refine le_of_tendsto hten (Eventually.of_forall fun k ↦ ?_)
      have hk_gt : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      have hk_lt : 1 / ((k : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      have hs_mem : (j : ℝ) + 1 - 1 / ((k : ℝ) + 2) ∈ Set.Ico (j : ℝ) ((j : ℝ) + 1) :=
        ⟨by linarith, by linarith⟩
      refine le_iSup₂_of_le ((j : ℝ) + 1 - 1 / ((k : ℝ) + 2))
        ((Nat.cast_nonneg (α := ℝ) j).trans_lt (by linarith)) ?_
      rw [count_decreasingRearrangement_eq_seqERearrangement u j hs_mem]
  · let j : ℕ := ⌊s⌋₊
    have hs_Ico : s ∈ Set.Ico (j : ℝ) ((j : ℝ) + 1) := ⟨Nat.floor_le hs.le, Nat.lt_floor_add_one s⟩
    rw [count_decreasingRearrangement_eq_seqERearrangement u j hs_Ico]
    exact le_iSup_of_le j (mul_le_mul_left
      (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hs_Ico.2.le) ENNReal.toReal_nonneg) _)

/-- Real-valued weak Lebesgue quasi-norm `‖u‖_{p,∞} = (weakLpSeqENorm p u).toReal`. -/
noncomputable def weakLpSeqQuasiNorm (p : ℝ≥0∞) (u : ℕ → ℝ) : ℝ := (weakLpSeqENorm p u).toReal

/-- Definitional unfolding of `weakLpSeqQuasiNorm`. -/
theorem weakLpSeqQuasiNorm_def (p : ℝ≥0∞) (u : ℕ → ℝ) :
    weakLpSeqQuasiNorm p u = (weakLpSeqENorm p u).toReal := rfl

/-- Every sequence `u` with `weakLpSeqENorm p u < ∞` (`0 < p < ∞`) converges to `0`. -/
theorem tendsto_zero_of_weakLpSeqENorm_lt_top {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {u : ℕ → ℝ} (hu : weakLpSeqENorm p u < ∞) : Tendsto u atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]; intro ε hε
  have hfin_count : Measure.count {i : ℕ | ENNReal.ofReal (ε / 2) < ‖u i‖ₑ} < ∞ := by
    refine (MeasureTheory.meas_enorm_gt_le_div_eLorentzNorm_top u hp0 hp (half_pos hε)
      Measure.count).trans_lt ?_
    rw [← weakLpSeqENorm_eq_eLorentzNorm]
    exact ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg
      (ENNReal.div_ne_top hu.ne (ENNReal.ofReal_pos.mpr (half_pos hε)).ne')
  have hfin : {i : ℕ | ε / 2 < |u i|}.Finite :=
    ((Measure.count_apply_lt_top (s := {i : ℕ | ENNReal.ofReal (ε / 2) < ‖u i‖ₑ})).mp
      hfin_count).subset fun i (hi : ε / 2 < |u i|) ↦ by
        rw [mem_ofPred_eq, ← ofReal_norm, Real.norm_eq_abs]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (half_pos hε).le).mpr hi
  refine eventually_atTop.mpr ⟨hfin.toFinset.sup (fun k : ℕ ↦ k) + 1, fun i hi ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, Real.norm_eq_abs, abs_abs]
  have hnot : ¬ ε / 2 < |u i| := fun hlt ↦ by
    have hle := Finset.le_sup (f := fun k : ℕ ↦ k) (hfin.mem_toFinset.mpr hlt); omega
  linarith

/-- Pointwise rearrangement estimate `(j + 1)^{1/p} u*(j) ≤ weakLpSeqQuasiNorm p u` (`0 < p < ∞`).
-/
theorem mul_seqRearrangement_le_weakLpSeqQuasiNorm {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {u : ℕ → ℝ} (hu : weakLpSeqENorm p u < ∞) (j : ℕ) :
    (j + 1 : ℝ) ^ (1 / p.toReal) * seqRearrangement u j ≤ weakLpSeqQuasiNorm p u := by
  have h1 : ENNReal.ofReal (j + 1 : ℝ) ^ (p⁻¹).toReal * seqERearrangement u j ≤
      weakLpSeqENorm p u := by
    rw [weakLpSeqENorm_of_ne_zero hp0]
    exact le_iSup
      (fun k : ℕ ↦ ENNReal.ofReal ((k : ℝ) + 1) ^ (p⁻¹).toReal * seqERearrangement u k) j
  have hbdd : BddAbove (Set.range fun i ↦ |u i|) := by
    have hnull : Tendsto (fun i ↦ |u i|) cofinite (𝓝 0) := by
      rw [Nat.cofinite_eq_atTop]
      exact tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_zero_of_weakLpSeqENorm_lt_top hp0 hp hu)
    exact hnull.bddAbove_range_of_cofinite
  rw [seqERearrangement_eq_ofReal hbdd j, ENNReal.toReal_inv, ← one_div,
    ENNReal.ofReal_rpow_of_pos (by positivity),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)] at h1
  have h2 := ENNReal.toReal_mono hu.ne h1
  rwa [ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (seqRearrangement_nonneg u j)), ← weakLpSeqQuasiNorm_def] at h2

/-- Real supremum formula `weakLpSeqQuasiNorm p u = ⨆ j, (j + 1)^{1/p} u*(j)` for `u ∈ ℓ_{p,∞}`
(`0 < p < ∞`). -/
theorem weakLpSeqQuasiNorm_eq_iSup {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {u : ℕ → ℝ} (hu : weakLpSeqENorm p u < ∞) :
    weakLpSeqQuasiNorm p u = ⨆ j : ℕ, (j + 1 : ℝ) ^ (1 / p.toReal) * seqRearrangement u j := by
  have hbdd : BddAbove (Set.range fun i ↦ |u i|) := by
    have hnull : Tendsto (fun i ↦ |u i|) cofinite (𝓝 0) := by
      rw [Nat.cofinite_eq_atTop]
      exact tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_zero_of_weakLpSeqENorm_lt_top hp0 hp hu)
    exact hnull.bddAbove_range_of_cofinite
  have hle_each := mul_seqRearrangement_le_weakLpSeqQuasiNorm hp0 hp hu
  have hbdd_sup : BddAbove (Set.range fun j : ℕ ↦
      (j + 1 : ℝ) ^ (1 / p.toReal) * seqRearrangement u j) :=
    ⟨weakLpSeqQuasiNorm p u, by rintro _ ⟨j, rfl⟩; exact hle_each j⟩
  refine le_antisymm ?_ (ciSup_le hle_each)
  have hsup_nn : 0 ≤ ⨆ j : ℕ, (j + 1 : ℝ) ^ (1 / p.toReal) * seqRearrangement u j :=
    (mul_nonneg (Real.rpow_nonneg (by positivity) _) (seqRearrangement_nonneg u 0)).trans
      (le_ciSup hbdd_sup 0)
  have h_enorm : weakLpSeqENorm p u ≤
      ENNReal.ofReal (⨆ j : ℕ, (j + 1 : ℝ) ^ (1 / p.toReal) * seqRearrangement u j) := by
    rw [weakLpSeqENorm_of_ne_zero hp0]; refine iSup_le fun j ↦ ?_
    rw [seqERearrangement_eq_ofReal hbdd j, ENNReal.toReal_inv, ← one_div,
      ENNReal.ofReal_rpow_of_pos (by positivity),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
    exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd_sup j)
  have hmono := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_enorm
  rwa [ENNReal.toReal_ofReal hsup_nn, ← weakLpSeqQuasiNorm_def] at hmono

/-- Failure of the triangle inequality for `weakLpSeqQuasiNorm p` (`0 < p < ∞`). -/
theorem exists_weakLpSeqQuasiNorm_add_gt {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) :
    let r : ℝ := p.toReal
    let u : ℕ → ℝ := fun i ↦ if i = 0 then 1 else if i = 1 then (2 : ℝ) ^ (-1 / r) else 0
    let v : ℕ → ℝ := fun i ↦ if i = 0 then (2 : ℝ) ^ (-1 / r) else if i = 1 then 1 else 0
    weakLpSeqENorm p u < ∞ ∧ weakLpSeqENorm p v < ∞ ∧
      weakLpSeqQuasiNorm p u + weakLpSeqQuasiNorm p v < weakLpSeqQuasiNorm p (u + v) := by
  intro r u v
  have hr : 0 < r := ENNReal.toReal_pos hp0 hp
  have hneg : -1 / r < 0 := by rw [neg_div]; exact neg_lt_zero.mpr (div_pos one_pos hr)
  have h2pow_lt : (2 : ℝ) ^ (-1 / r) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hneg
  have h2pow_pos : 0 < (2 : ℝ) ^ (-1 / r) := Real.rpow_pos_of_pos two_pos _
  have hw_le : ∀ w : ℕ → ℝ, (∀ i, 0 ≤ w i) → (∀ i, w i ≤ 1) →
      (∀ i, i ≠ 1 → i ≠ 0 → w i = 0) →
      (∃ i₀ : ℕ, ∀ i, i ≠ i₀ → w i ≤ (2 : ℝ) ^ (-1 / r)) → weakLpSeqENorm p w ≤ 1 := by
    rintro w hw0 hw1 hsupp ⟨i₀, hi₀⟩
    have hbdd : BddAbove (Set.range fun i ↦ |w i|) :=
      ⟨1, by rintro _ ⟨i, rfl⟩; dsimp only; rw [abs_of_nonneg (hw0 i)]; exact hw1 i⟩
    rw [weakLpSeqENorm_of_ne_zero hp0]; refine iSup_le fun j ↦ ?_
    rw [seqERearrangement_eq_ofReal hbdd j]
    rcases j with _ | _ | j
    · have h0 : seqRearrangement w 0 ≤ 1 :=
        TauCeti.decreasingRearrangement_le_of_card_le zero_le_one (s := ∅) (by simp) fun i _ ↦ by
          rw [abs_of_nonneg (hw0 i)]; exact hw1 i
      simpa using ENNReal.ofReal_le_ofReal h0
    · have h1 : seqRearrangement w 1 ≤ (2 : ℝ) ^ (-1 / r) :=
        TauCeti.decreasingRearrangement_le_of_card_le h2pow_pos.le (s := {i₀}) (by simp)
          fun i hi ↦ by rw [abs_of_nonneg (hw0 i)]; exact hi₀ i (Finset.notMem_singleton.mp hi)
      calc ENNReal.ofReal ((1 : ℕ) + 1 : ℝ) ^ (p⁻¹).toReal * ENNReal.ofReal (seqRearrangement w 1)
          ≤ ENNReal.ofReal 2 ^ (1 / r) * ENNReal.ofReal ((2 : ℝ) ^ (-1 / r)) := by
            rw [ENNReal.toReal_inv, ← one_div, show ((1 : ℕ) + 1 : ℝ) = 2 by norm_num]
            exact mul_le_mul_right (ENNReal.ofReal_le_ofReal h1) _
        _ = 1 := by
            rw [ENNReal.ofReal_rpow_of_pos two_pos, ← ENNReal.ofReal_mul (by positivity),
              ← Real.rpow_add two_pos, show 1 / r + -1 / r = 0 by ring, Real.rpow_zero,
              ENNReal.ofReal_one]
    · have h2 : seqRearrangement w (j + 2) = 0 :=
        seqRearrangement_eq_zero_of_support_subset (s := {0, 1})
          (fun i hi ↦ by
            by_contra hmem
            simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
              Set.mem_singleton_iff, not_or] at hmem
            exact hi (hsupp i hmem.2 hmem.1))
          ((by decide : ({0, 1} : Finset ℕ).card ≤ 2).trans (Nat.le_add_left 2 j))
      simp [h2]
  have hu_le : weakLpSeqENorm p u ≤ 1 := hw_le u
    (by rintro (_ | _ | i) <;> simp [u, h2pow_pos.le])
    (by rintro (_ | _ | i) <;> simp [u, h2pow_lt.le])
    (fun i hi1 hi0 ↦ by simp [u, hi0, hi1])
    ⟨0, by rintro (_ | _ | i) hi <;> simp [u, h2pow_pos.le] at hi ⊢⟩
  have hv_le : weakLpSeqENorm p v ≤ 1 := hw_le v
    (by rintro (_ | _ | i) <;> simp [v, h2pow_pos.le])
    (by rintro (_ | _ | i) <;> simp [v, h2pow_lt.le])
    (fun i hi1 hi0 ↦ by simp [v, hi0, hi1])
    ⟨1, by rintro (_ | _ | i) hi <;> simp [v, h2pow_pos.le] at hi ⊢⟩
  have huv_eq : u + v = ({0, 1} : Set ℕ).indicator (fun _ ↦ (1 + (2 : ℝ) ^ (-1 / r))) := by
    ext (_ | _ | i) <;> simp [u, v, add_comm]
  have huv_enorm : weakLpSeqENorm p (u + v) = ENNReal.ofReal ((2 : ℝ) ^ (1 / r) + 1) := by
    rw [weakLpSeqENorm_eq_eLorentzNorm, huv_eq,
      MeasureTheory.eLorentzNorm_indicator_top_right _ _ hp0 hp Measure.count]
    have hcount : Measure.count ({0, 1} : Set ℕ) = 2 := by
      rw [show ({0, 1} : Set ℕ) = (({0, 1} : Finset ℕ) : Set ℕ) by simp,
        Measure.count_apply_finset]; norm_num
    rw [hcount, ← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_rpow_of_pos two_pos,
      ENNReal.toReal_inv, ← one_div, ← ofReal_norm, Real.norm_eq_abs,
      abs_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_add, mul_one, ← Real.rpow_add two_pos, show 1 / r + -1 / r = 0 by ring, Real.rpow_zero]
  refine ⟨hu_le.trans_lt ENNReal.one_lt_top, hv_le.trans_lt ENNReal.one_ne_top.lt_top, ?_⟩
  have hu_q : weakLpSeqQuasiNorm p u ≤ 1 := by
    rw [weakLpSeqQuasiNorm_def]; simpa using ENNReal.toReal_mono ENNReal.one_ne_top hu_le
  have hv_q : weakLpSeqQuasiNorm p v ≤ 1 := by
    rw [weakLpSeqQuasiNorm_def]; simpa using ENNReal.toReal_mono ENNReal.one_ne_top hv_le
  have huv_q : weakLpSeqQuasiNorm p (u + v) = (2 : ℝ) ^ (1 / r) + 1 := by
    rw [weakLpSeqQuasiNorm_def, huv_enorm, ENNReal.toReal_ofReal (by positivity)]
  linarith [Real.one_lt_rpow one_lt_two (one_div_pos.mpr hr)]

/-! ### 2. Calderón's Maximal Norm `weakLpSeqMaxENorm` -/

/-- Calderón maximal weak Lebesgue sequence functional. -/
noncomputable def weakLpSeqMaxENorm (p : ℝ≥0∞) (u : ℕ → ℝ) : ℝ≥0∞ :=
  MeasureTheory.eMaximalLorentzNorm u p ∞ Measure.count

/-- Definitional unfolding of `weakLpSeqMaxENorm`. -/
theorem weakLpSeqMaxENorm_def (p : ℝ≥0∞) (u : ℕ → ℝ) :
    weakLpSeqMaxENorm p u = MeasureTheory.eMaximalLorentzNorm u p ∞ Measure.count := rfl

/-- Pointwise bound `weakLpSeqENorm p u ≤ weakLpSeqMaxENorm p u`. -/
theorem weakLpSeqENorm_le_weakLpSeqMaxENorm (p : ℝ≥0∞) (u : ℕ → ℝ) :
    weakLpSeqENorm p u ≤ weakLpSeqMaxENorm p u := by
  rw [weakLpSeqENorm_eq_eLorentzNorm, weakLpSeqMaxENorm_def]
  exact MeasureTheory.eLorentzNorm_le_eMaximalLorentzNorm u p ∞ Measure.count

/-- Hardy-type maximal bound comparing `weakLpSeqMaxENorm p u` to `weakLpSeqENorm p u` (`1 < p`). -/
theorem weakLpSeqMaxENorm_le_const_mul_weakLpSeqENorm {p : ℝ≥0∞} [Fact (1 < p)] (u : ℕ → ℝ) :
    weakLpSeqMaxENorm p u ≤
      (if p = ∞ then 1 else ENNReal.ofReal (p.toReal / (p.toReal - 1))) *
        weakLpSeqENorm p u := by
  rw [weakLpSeqENorm_eq_eLorentzNorm, weakLpSeqMaxENorm_def]
  exact MeasureTheory.eMaximalLorentzNorm_le_const_mul_eLorentzNorm Fact.out le_top u Measure.count

private lemma enorm_le_of_nonneg_le {a b : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hab : ∀ i, a i ≤ b i) : (‖a ·‖ₑ) ≤ (‖b ·‖ₑ) := fun i ↦ by
  change ‖a i‖ₑ ≤ ‖b i‖ₑ
  rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (ha i), abs_of_nonneg (hb i)]
  exact ENNReal.ofReal_le_ofReal (hab i)

/-- For `1 < p`, Calderón's maximal functional `weakLpSeqMaxENorm p` satisfies
`IsSeqFunctionNorm`. -/
theorem isSeqFunctionNorm_weakLpSeqMaxENorm {p : ℝ≥0∞} [Fact (1 < p)] :
    IsSeqFunctionNorm (weakLpSeqMaxENorm p) where
  map_add_le _ _ :=
    MeasureTheory.eMaximalLorentzNorm_add_le (zero_lt_one.trans Fact.out).ne' le_top
      Measurable.of_discrete.aestronglyMeasurable Measurable.of_discrete.aestronglyMeasurable
  map_smul c u := by
    have hp0 : p ≠ 0 := (zero_lt_one.trans Fact.out).ne'
    rw [weakLpSeqMaxENorm_def, weakLpSeqMaxENorm_def,
      MeasureTheory.eMaximalLorentzNorm_top_right _ hp0 Measure.count,
      MeasureTheory.eMaximalLorentzNorm_top_right _ hp0 Measure.count]
    have hsmul : ∀ s : ℝ, Measure.count.maximalRearrangement (‖(c • u) ·‖ₑ) s =
        ENNReal.ofReal |c| * Measure.count.maximalRearrangement (‖u ·‖ₑ) s := fun s ↦ by
      rw [show (‖(c • u) ·‖ₑ) = fun i ↦ ENNReal.ofReal |c| * ‖u i‖ₑ by
        ext i; simp [← ofReal_norm, Real.norm_eq_abs], Measure.count.maximalRearrangement_const_mul]
    simp_rw [hsmul, mul_left_comm _ (ENNReal.ofReal |c|), ← ENNReal.mul_iSup]
  eq_zero_iff u := by
    refine ⟨fun h0 ↦ ?_, fun hu ↦ by subst hu; simp [weakLpSeqMaxENorm]⟩
    have hp0 : p ≠ 0 := (zero_lt_one.trans Fact.out).ne'
    have hlor0 : MeasureTheory.eLorentzNorm u p ∞ Measure.count = 0 :=
      le_antisymm ((MeasureTheory.eLorentzNorm_le_eMaximalLorentzNorm u p ∞ Measure.count).trans_eq
        h0) zero_le
    rcases eq_or_ne p ∞ with rfl | hp
    · rw [MeasureTheory.eLorentzNorm_top_top_eq_eLpNormEssSup, eLpNormEssSup_eq_zero_iff,
        EventuallyEq, Measure.ae_count_iff] at hlor0
      exact funext hlor0
    · have hae := MeasureTheory.ae_enorm_eq_zero_of_eLorentzNorm_top_right_eq_zero hp0 hp hlor0
      rw [Measure.ae_count_iff] at hae; exact funext fun i ↦ eNorm_eq_zero.mp (hae i)
  map_abs u :=
    MeasureTheory.EquimeasurableENorm.eMaximalLorentzNorm_eq
      (MeasureTheory.equimeasurableENorm_iff.mpr fun _ ↦ by simp) p ∞
  mono_abs u v huv := by
    have hp0 : p ≠ 0 := (zero_lt_one.trans Fact.out).ne'
    rw [weakLpSeqMaxENorm_def, weakLpSeqMaxENorm_def,
      MeasureTheory.eMaximalLorentzNorm_top_right _ hp0 Measure.count,
      MeasureTheory.eMaximalLorentzNorm_top_right _ hp0 Measure.count]
    have hle : (‖u ·‖ₑ) ≤ (‖v ·‖ₑ) := fun i ↦ by
      have hi : |u i| ≤ |v i| := huv i
      simpa only [← ofReal_norm, Real.norm_eq_abs] using ENNReal.ofReal_le_ofReal hi
    exact iSup₂_mono fun s _ ↦ mul_le_mul_right (Measure.count.maximalRearrangement_mono hle s) _
  tendsto_of_monotone u v hu0 hmono hlim := by
    have hp0 : p ≠ 0 := (zero_lt_one.trans Fact.out).ne'
    have hun_nn : ∀ n i, 0 ≤ u n i := fun n i ↦ (hu0 i).trans (hmono (Nat.zero_le n) i)
    have huv_le : ∀ n i, u n i ≤ v i := fun n i ↦
      ge_of_tendsto (hlim i) (eventually_atTop.mpr ⟨n, fun m hnm ↦ hmono hnm i⟩)
    have hv_nn : ∀ i, 0 ≤ v i := fun i ↦ (hu0 i).trans (huv_le 0 i)
    have hmono_max : ∀ {a b : ℕ → ℝ}, (‖a ·‖ₑ) ≤ (‖b ·‖ₑ) →
        weakLpSeqMaxENorm p a ≤ weakLpSeqMaxENorm p b := fun hab ↦ by
      rw [weakLpSeqMaxENorm_def, weakLpSeqMaxENorm_def,
        MeasureTheory.eMaximalLorentzNorm_top_right _ hp0 Measure.count,
        MeasureTheory.eMaximalLorentzNorm_top_right _ hp0 Measure.count]
      exact iSup₂_mono fun s _ ↦ mul_le_mul_right (Measure.count.maximalRearrangement_mono hab s) _
    have hnorm_mono : Monotone (fun n ↦ weakLpSeqMaxENorm p (u n)) := fun n m hnm ↦
      hmono_max (enorm_le_of_nonneg_le (hun_nn n) (hun_nn m) (hmono hnm))
    have hle_top : (⨆ n, weakLpSeqMaxENorm p (u n)) ≤ weakLpSeqMaxENorm p v :=
      iSup_le fun n ↦ hmono_max (enorm_le_of_nonneg_le (hun_nn n) hv_nn (huv_le n))
    have hrearr_le : ∀ s : ℝ, Measure.count.decreasingRearrangement (‖v ·‖ₑ) s ≤
        ⨆ n, Measure.count.decreasingRearrangement (‖u n ·‖ₑ) s := fun s ↦ by
      refine le_of_forall_lt fun c hc ↦ ?_
      rw [Measure.lt_decreasingRearrangement_iff] at hc
      have hunion : {i : ℕ | c < ‖v i‖ₑ} = ⋃ n : ℕ, {i : ℕ | c < ‖u n i‖ₑ} := by
        ext i; simp only [mem_ofPred_eq, mem_iUnion]
        refine ⟨fun hci ↦ (((continuous_eNorm.tendsto (v i)).comp (hlim i)).eventually
            (isOpen_Ioi.mem_nhds hci)).exists,
          fun ⟨n, hn⟩ ↦ hn.trans_le (enorm_le_of_nonneg_le (hun_nn n) hv_nn (huv_le n) i)⟩
      have hset_mono : Monotone (fun n : ℕ ↦ {i : ℕ | c < ‖u n i‖ₑ}) := fun n m hnm i hi ↦
        lt_of_lt_of_le hi (enorm_le_of_nonneg_le (hun_nn n) (hun_nn m) (hmono hnm) i)
      rw [hunion, hset_mono.measure_iUnion, lt_iSup_iff] at hc; obtain ⟨n, hn⟩ := hc
      exact (Measure.count.lt_decreasingRearrangement_iff.mpr hn).trans_le
        (le_iSup (fun k ↦ Measure.count.decreasingRearrangement (‖u k ·‖ₑ) s) n)
    have hge_top : weakLpSeqMaxENorm p v ≤ ⨆ n, weakLpSeqMaxENorm p (u n) := by
      rw [weakLpSeqMaxENorm_def, MeasureTheory.eMaximalLorentzNorm_top_right _ hp0 Measure.count]
      refine iSup₂_le fun t (ht : 0 < t) ↦ ?_
      rw [Measure.count.maximalRearrangement_of_pos _ ht]
      have hint : ∫⁻ s in Set.Ioc 0 t, Measure.count.decreasingRearrangement (‖v ·‖ₑ) s ≤
          ⨆ n, ∫⁻ s in Set.Ioc 0 t, Measure.count.decreasingRearrangement (‖u n ·‖ₑ) s :=
        (lintegral_mono hrearr_le).trans_eq <|
          lintegral_iSup (fun _ ↦ Measure.count.measurable_decreasingRearrangement _)
            fun n m hnm s ↦ Measure.count.decreasingRearrangement_mono
              (enorm_le_of_nonneg_le (hun_nn n) (hun_nn m) (hmono hnm)) s
      calc ENNReal.ofReal t ^ (p⁻¹).toReal *
              ((ENNReal.ofReal t)⁻¹ *
                ∫⁻ s in Set.Ioc 0 t, Measure.count.decreasingRearrangement (‖v ·‖ₑ) s)
          ≤ ENNReal.ofReal t ^ (p⁻¹).toReal *
              ((ENNReal.ofReal t)⁻¹ *
                ⨆ n, ∫⁻ s in Set.Ioc 0 t, Measure.count.decreasingRearrangement (‖u n ·‖ₑ) s) :=
            mul_le_mul_right (mul_le_mul_right hint _) _
        _ = ⨆ n, ENNReal.ofReal t ^ (p⁻¹).toReal *
              Measure.count.maximalRearrangement (‖u n ·‖ₑ) t := by
            rw [ENNReal.mul_iSup, ENNReal.mul_iSup]
            exact iSup_congr fun _ ↦ by rw [Measure.count.maximalRearrangement_of_pos _ ht]
        _ ≤ ⨆ n, weakLpSeqMaxENorm p (u n) := iSup_mono fun n ↦ by
            rw [weakLpSeqMaxENorm_def,
              MeasureTheory.eMaximalLorentzNorm_top_right _ hp0 Measure.count]
            exact le_iSup₂_of_le t ht le_rfl
    rw [le_antisymm hge_top hle_top]; exact tendsto_atTop_iSup hnorm_mono
  lt_top_of_finite_support u hfin := by
    refine (weakLpSeqMaxENorm_le_const_mul_weakLpSeqENorm u).trans_lt
      (ENNReal.mul_lt_top (by split_ifs <;> simp) ?_)
    rw [weakLpSeqENorm_eq_eLorentzNorm]
    exact (MeasureTheory.eLorentzNorm_top_right_le_same u p Measure.count).trans_lt <| by
      rw [← lpSeqENorm_eq_eLorentzNorm]
      exact isSeqFunctionNorm_lpSeqENorm.lt_top_of_finite_support u hfin

/-- Scoped `Fact` instance equipping `SeqBanachFunctionSpace (weakLpSeqMaxENorm p)` (`1 < p`) with
its sequence Banach function norm structure. -/
scoped instance fact_isSeqFunctionNorm_weakLpSeqMaxENorm {p : ℝ≥0∞} [Fact (1 < p)] :
    Fact (IsSeqFunctionNorm (weakLpSeqMaxENorm p)) :=
  ⟨by exact isSeqFunctionNorm_weakLpSeqMaxENorm⟩

/-! ### 3. The Weak Lebesgue Space `WeakLpSeq p`, Embedding `ℓ_p ↪ ℓ_{p,∞}`, and `D_p = 1` -/

/-- Weak Lebesgue sequence space `ℓ_{p,∞} = {u : ℕ → ℝ | weakLpSeqENorm p u < ∞}`. -/
@[ext]
structure WeakLpSeq (p : ℝ≥0∞) where
  /-- Underlying real sequence. -/
  toSeq : ℕ → ℝ
  /-- Finiteness of `weakLpSeqENorm p`. -/
  eNorm_lt_top : weakLpSeqENorm p toSeq < ∞

namespace WeakLpSeq

variable {p : ℝ≥0∞}

/-- Coercion of elements of `WeakLpSeq p` to sequences `ℕ → ℝ`. -/
instance instFunLike : FunLike (WeakLpSeq p) ℕ ℝ where
  coe := WeakLpSeq.toSeq
  coe_injective _ _ h := by exact WeakLpSeq.ext h

@[simp, grind =] theorem coe_mk (u : ℕ → ℝ) (hu : weakLpSeqENorm p u < ∞) :
    ((⟨u, hu⟩ : WeakLpSeq p) : ℕ → ℝ) = u := rfl
@[simp, grind =] theorem mk_apply (u : ℕ → ℝ) (hu : weakLpSeqENorm p u < ∞) (i : ℕ) :
    (⟨u, hu⟩ : WeakLpSeq p) i = u i := rfl

/-- Coordinatewise partial order on `WeakLpSeq p`. -/
instance instPartialOrder : PartialOrder (WeakLpSeq p) :=
  PartialOrder.lift (⇑) DFunLike.coe_injective

/-- Coordinatewise characterization of `≤` on `WeakLpSeq p`. -/
theorem le_def {u v : WeakLpSeq p} : u ≤ v ↔ ∀ i, u i ≤ v i := Iff.rfl

private lemma weakLpSeqENorm_mono_abs {u v : ℕ → ℝ} (huv : |u| ≤ |v|) :
    weakLpSeqENorm p u ≤ weakLpSeqENorm p v := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [weakLpSeqENorm]
  rw [weakLpSeqENorm_eq_eLorentzNorm, weakLpSeqENorm_eq_eLorentzNorm,
    MeasureTheory.eLorentzNorm_top_right _ hp0 Measure.count,
    MeasureTheory.eLorentzNorm_top_right _ hp0 Measure.count]
  have hle : (‖u ·‖ₑ) ≤ (‖v ·‖ₑ) := fun i ↦ by
    have hi : |u i| ≤ |v i| := huv i
    simpa only [← ofReal_norm, Real.norm_eq_abs] using ENNReal.ofReal_le_ofReal hi
  exact iSup₂_mono fun s _ ↦ mul_le_mul_right (Measure.count.decreasingRearrangement_mono hle s) _

private lemma weakLpSeqENorm_add_lt_top (u v : WeakLpSeq p) :
    weakLpSeqENorm p (u + v) < ∞ := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [weakLpSeqENorm]
  rw [weakLpSeqENorm_eq_eLorentzNorm]
  refine (MeasureTheory.eLorentzNorm_add_le (u : ℕ → ℝ) (v : ℕ → ℝ) hp0 ENNReal.top_ne_zero
    Measure.count).trans_lt ?_
  rw [← weakLpSeqENorm_eq_eLorentzNorm, ← weakLpSeqENorm_eq_eLorentzNorm]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.mpr ⟨u.eNorm_lt_top, v.eNorm_lt_top⟩)

private lemma weakLpSeqENorm_neg_eq (u : ℕ → ℝ) :
    weakLpSeqENorm p (-u) = weakLpSeqENorm p u := by
  rw [weakLpSeqENorm_eq_eLorentzNorm, weakLpSeqENorm_eq_eLorentzNorm,
    MeasureTheory.eLorentzNorm_neg]

/-- Zero element of `WeakLpSeq p`. -/
instance instZero : Zero (WeakLpSeq p) := ⟨⟨0, by rw [weakLpSeqENorm_eq_eLorentzNorm]; simp⟩⟩
/-- Coordinatewise addition on `WeakLpSeq p`. -/
instance instAdd : Add (WeakLpSeq p) := ⟨fun u v ↦ ⟨u + v, by exact weakLpSeqENorm_add_lt_top u v⟩⟩
/-- Coordinatewise negation on `WeakLpSeq p`. -/
instance instNeg : Neg (WeakLpSeq p) :=
  ⟨fun u ↦ ⟨-u, by exact (weakLpSeqENorm_neg_eq u).trans_lt u.eNorm_lt_top⟩⟩
/-- Coordinatewise subtraction on `WeakLpSeq p`. -/
instance instSub : Sub (WeakLpSeq p) :=
  ⟨fun u v ↦ ⟨u - v, by
    rw [sub_eq_add_neg]
    exact weakLpSeqENorm_add_lt_top u ⟨-v, (weakLpSeqENorm_neg_eq v).trans_lt v.eNorm_lt_top⟩⟩⟩
/-- Real scalar multiplication on `WeakLpSeq p`. -/
instance instSMulReal : SMul ℝ (WeakLpSeq p) :=
  ⟨fun c u ↦ ⟨c • (u : ℕ → ℝ), by
    rw [weakLpSeqENorm_eq_eLorentzNorm, MeasureTheory.eLorentzNorm_const_smul,
      ← weakLpSeqENorm_eq_eLorentzNorm]
    exact ENNReal.mul_lt_top (by simp) u.eNorm_lt_top⟩⟩
/-- Natural-number scalar multiplication on `WeakLpSeq p`. -/
instance instSMulNat : SMul ℕ (WeakLpSeq p) :=
  ⟨fun n u ↦ ⟨n • (u : ℕ → ℝ), by
    rw [← Nat.cast_smul_eq_nsmul ℝ, weakLpSeqENorm_eq_eLorentzNorm,
      MeasureTheory.eLorentzNorm_const_smul, ← weakLpSeqENorm_eq_eLorentzNorm]
    exact ENNReal.mul_lt_top (by simp) u.eNorm_lt_top⟩⟩
/-- Integer scalar multiplication on `WeakLpSeq p`. -/
instance instSMulInt : SMul ℤ (WeakLpSeq p) :=
  ⟨fun z u ↦ ⟨z • (u : ℕ → ℝ), by
    rw [← Int.cast_smul_eq_zsmul ℝ, weakLpSeqENorm_eq_eLorentzNorm,
      MeasureTheory.eLorentzNorm_const_smul, ← weakLpSeqENorm_eq_eLorentzNorm]
    exact ENNReal.mul_lt_top (by simp) u.eNorm_lt_top⟩⟩

@[simp, grind =] theorem coe_zero : ((0 : WeakLpSeq p) : ℕ → ℝ) = 0 := rfl
@[simp, grind =] theorem coe_add (u v : WeakLpSeq p) :
    ((u + v : WeakLpSeq p) : ℕ → ℝ) = u + v := rfl
@[simp, grind =] theorem coe_neg (u : WeakLpSeq p) : ((-u : WeakLpSeq p) : ℕ → ℝ) = -u := rfl
@[simp, grind =] theorem coe_sub (u v : WeakLpSeq p) :
    ((u - v : WeakLpSeq p) : ℕ → ℝ) = u - v := rfl
@[simp, grind =] theorem coe_smul (c : ℝ) (u : WeakLpSeq p) :
    ((c • u : WeakLpSeq p) : ℕ → ℝ) = c • (u : ℕ → ℝ) := rfl
@[simp, grind =] theorem zero_apply (i : ℕ) : (0 : WeakLpSeq p) i = 0 := rfl
@[simp, grind =] theorem add_apply (u v : WeakLpSeq p) (i : ℕ) : (u + v) i = u i + v i := rfl
@[simp, grind =] theorem neg_apply (u : WeakLpSeq p) (i : ℕ) : (-u) i = -u i := rfl
@[simp, grind =] theorem sub_apply (u v : WeakLpSeq p) (i : ℕ) : (u - v) i = u i - v i := rfl
@[simp, grind =] theorem smul_apply (c : ℝ) (u : WeakLpSeq p) (i : ℕ) : (c • u) i = c * u i := rfl

/-- Additive commutative group structure on `WeakLpSeq p`. -/
instance instAddCommGroup : AddCommGroup (WeakLpSeq p) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- Real vector space structure on `WeakLpSeq p`. -/
instance instModuleReal : Module ℝ (WeakLpSeq p) :=
  DFunLike.coe_injective.module ℝ
    { toFun := (⇑), map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)

private lemma abs_add_abs_lt_top (u v : WeakLpSeq p) :
    weakLpSeqENorm p (|(u : ℕ → ℝ)| + |(v : ℕ → ℝ)|) < ∞ :=
  weakLpSeqENorm_add_lt_top
    ⟨|(u : ℕ → ℝ)|,
      (weakLpSeqENorm_mono_abs fun i ↦ le_of_eq (abs_abs (u i))).trans_lt u.eNorm_lt_top⟩
    ⟨|(v : ℕ → ℝ)|,
      (weakLpSeqENorm_mono_abs fun i ↦ le_of_eq (abs_abs (v i))).trans_lt v.eNorm_lt_top⟩

/-- Coordinatewise lattice structure on `WeakLpSeq p`. -/
instance instLattice : Lattice (WeakLpSeq p) where
  sup u v := ⟨fun i ↦ u i ⊔ v i, by
    refine (weakLpSeqENorm_mono_abs fun i ↦ ?_).trans_lt (abs_add_abs_lt_top u v)
    refine (?_ : |u i ⊔ v i| ≤ |u i| + |v i|).trans (le_abs_self _)
    rcases le_total (u i) (v i) with h | h
    · rw [sup_eq_right.mpr h]; linarith [abs_nonneg (u i)]
    · rw [sup_eq_left.mpr h]; linarith [abs_nonneg (v i)]⟩
  inf u v := ⟨fun i ↦ u i ⊓ v i, by
    refine (weakLpSeqENorm_mono_abs fun i ↦ ?_).trans_lt (abs_add_abs_lt_top u v)
    refine (?_ : |u i ⊓ v i| ≤ |u i| + |v i|).trans (le_abs_self _)
    rcases le_total (u i) (v i) with h | h
    · rw [inf_eq_left.mpr h]; linarith [abs_nonneg (v i)]
    · rw [inf_eq_right.mpr h]; linarith [abs_nonneg (u i)]⟩
  le_sup_left _ _ _ := by exact le_sup_left
  le_sup_right _ _ _ := by exact le_sup_right
  sup_le _ _ _ h₁ h₂ i := by exact sup_le (h₁ i) (h₂ i)
  inf_le_left _ _ _ := by exact inf_le_left
  inf_le_right _ _ _ := by exact inf_le_right
  le_inf _ _ _ h₁ h₂ i := by exact le_inf (h₁ i) (h₂ i)

@[simp, grind =] theorem sup_apply (u v : WeakLpSeq p) (i : ℕ) : (u ⊔ v) i = u i ⊔ v i := rfl
@[simp, grind =] theorem inf_apply (u v : WeakLpSeq p) (i : ℕ) : (u ⊓ v) i = u i ⊓ v i := rfl
@[simp, grind =] theorem abs_apply (u : WeakLpSeq p) (i : ℕ) : |u| i = |u i| := by
  change (u ⊔ -u) i = |u i|; rw [sup_apply, neg_apply, abs_eq_max_neg]

/-- Translation-invariant order on `WeakLpSeq p`. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid (WeakLpSeq p) where
  add_le_add_left _ _ huv w i := by exact add_le_add_left (huv i) (w i)

/-- Monotonicity of nonnegative scalar multiplication on `WeakLpSeq p`. -/
instance instPosSMulMono : PosSMulMono ℝ (WeakLpSeq p) where
  smul_le_smul_of_nonneg_left _ hc _ _ huv i := by exact mul_le_mul_of_nonneg_left (huv i) hc

section Normed

variable [Fact (1 < p)]

/-- Finiteness of `weakLpSeqMaxENorm p u` for every `u : WeakLpSeq p` (`1 < p`). -/
theorem maxENorm_lt_top (u : WeakLpSeq p) : weakLpSeqMaxENorm p u < ∞ :=
  (weakLpSeqMaxENorm_le_const_mul_weakLpSeqENorm u).trans_lt
    (ENNReal.mul_lt_top (by split_ifs <;> simp) u.eNorm_lt_top)

/-- Linear equivalence between `WeakLpSeq p` and
`SeqBanachFunctionSpace (weakLpSeqMaxENorm p)` for `1 < p`. -/
noncomputable def linearEquivSeqBanach :
    WeakLpSeq p ≃ₗ[ℝ] SeqBanachFunctionSpace (weakLpSeqMaxENorm p) where
  toFun u := ⟨u, by exact maxENorm_lt_top u⟩
  invFun v := ⟨v, by exact (weakLpSeqENorm_le_weakLpSeqMaxENorm p v).trans_lt v.eNorm_lt_top⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

/-- Real norm on `WeakLpSeq p` induced by Calderón's maximal functional (`1 < p`). -/
noncomputable instance instNorm : Norm (WeakLpSeq p) := ⟨fun u ↦ (weakLpSeqMaxENorm p u).toReal⟩

/-- Normed space core axioms for `WeakLpSeq p` (`1 < p`). -/
theorem normedSpaceCore : NormedSpace.Core ℝ (WeakLpSeq p) where
  norm_nonneg _ := ENNReal.toReal_nonneg
  norm_smul c u := by
    change (weakLpSeqMaxENorm p (c • (u : ℕ → ℝ))).toReal = ‖c‖ * (weakLpSeqMaxENorm p u).toReal
    rw [Real.norm_eq_abs, isSeqFunctionNorm_weakLpSeqMaxENorm.map_smul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg c)]
  norm_triangle u v := by
    change (weakLpSeqMaxENorm p ((u : ℕ → ℝ) + v)).toReal ≤
      (weakLpSeqMaxENorm p u).toReal + (weakLpSeqMaxENorm p v).toReal
    rw [← ENNReal.toReal_add (maxENorm_lt_top u).ne (maxENorm_lt_top v).ne]
    exact ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨(maxENorm_lt_top u).ne, (maxENorm_lt_top v).ne⟩)
      (isSeqFunctionNorm_weakLpSeqMaxENorm.map_add_le u v)
  norm_eq_zero_iff u := by
    change (weakLpSeqMaxENorm p u).toReal = 0 ↔ u = 0
    rw [ENNReal.toReal_eq_zero_iff, or_iff_left (maxENorm_lt_top u).ne,
      isSeqFunctionNorm_weakLpSeqMaxENorm.eq_zero_iff]
    exact ⟨fun h ↦ DFunLike.coe_injective h, fun h ↦ congrArg DFunLike.coe h⟩

/-- Normed additive commutative group structure on `WeakLpSeq p` (`1 < p`). -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (WeakLpSeq p) :=
  NormedAddCommGroup.ofCore normedSpaceCore

omit [Fact (1 < p)] in
/-- Definitional unfolding of the norm on `WeakLpSeq p`. -/
theorem norm_def (u : WeakLpSeq p) : ‖u‖ = (weakLpSeqMaxENorm p u).toReal :=
  rfl

/-- Real normed space structure on `WeakLpSeq p` (`1 < p`). -/
noncomputable instance instNormedSpace : NormedSpace ℝ (WeakLpSeq p) :=
  NormedSpace.ofCore normedSpaceCore

/-- Solidity of the norm on `WeakLpSeq p` (`1 < p`). -/
instance instHasSolidNorm : HasSolidNorm (WeakLpSeq p) where
  solid u v huv := by
    rw [norm_def, norm_def]
    refine ENNReal.toReal_mono (maxENorm_lt_top v).ne
      (isSeqFunctionNorm_weakLpSeqMaxENorm.mono_abs u v fun i ↦ ?_)
    have hi : |u| i ≤ |v| i := huv i
    simpa only [abs_apply, Pi.abs_apply] using hi

/-- Isometric linear equivalence between `WeakLpSeq p` and
`SeqBanachFunctionSpace (weakLpSeqMaxENorm p)` for `1 < p`. -/
noncomputable def equivSeqBanachFunctionSpace :
    WeakLpSeq p ≃ₗᵢ[ℝ] SeqBanachFunctionSpace (weakLpSeqMaxENorm p) :=
  { linearEquivSeqBanach with norm_map' := fun _ ↦ rfl }

/-- Completeness of `WeakLpSeq p` (`1 < p`) as a Banach space. -/
instance instCompleteSpace : CompleteSpace (WeakLpSeq p) :=
  (equivSeqBanachFunctionSpace (p := p)).toIsometryEquiv.completeSpace

end Normed
end WeakLpSeq

/-- Lower norm-equivalence bound `weakLpSeqQuasiNorm p u ≤ ‖u‖` on `WeakLpSeq p` (`1 < p`). -/
theorem weakLpSeqQuasiNorm_le_norm {p : ℝ≥0∞} [Fact (1 < p)] (u : WeakLpSeq p) :
    weakLpSeqQuasiNorm p u ≤ ‖u‖ := by
  rw [weakLpSeqQuasiNorm_def, WeakLpSeq.norm_def]
  exact ENNReal.toReal_mono (WeakLpSeq.maxENorm_lt_top u).ne
    (weakLpSeqENorm_le_weakLpSeqMaxENorm p u)

/-- Upper Calderón norm-equivalence bound on `WeakLpSeq p` (`1 < p < ∞`). -/
theorem norm_le_mul_weakLpSeqQuasiNorm {p : ℝ≥0∞} [Fact (1 < p)] (hp : p ≠ ∞) (u : WeakLpSeq p) :
    ‖u‖ ≤ (p.toReal / (p.toReal - 1)) * weakLpSeqQuasiNorm p u := by
  have hp_gt : 1 < p.toReal :=
    ENNReal.toReal_one ▸ (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).mpr Fact.out
  have hc_pos : 0 < p.toReal / (p.toReal - 1) := div_pos (zero_lt_one.trans hp_gt) (by linarith)
  have h1 := weakLpSeqMaxENorm_le_const_mul_weakLpSeqENorm (p := p) u
  rw [ite_eq_right_iff.mpr fun h ↦ (hp h).elim] at h1
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top u.eNorm_lt_top.ne) h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_pos.le, ← WeakLpSeq.norm_def,
    ← weakLpSeqQuasiNorm_def] at h2

/-- Boundedness of coordinate evaluations on `WeakLpSeq p` (`1 < p`): `|u i| ≤ ‖u‖`. -/
theorem abs_apply_le_norm_weakLpSeq {p : ℝ≥0∞} [Fact (1 < p)] (u : WeakLpSeq p) (i : ℕ) :
    |u i| ≤ ‖u‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans Fact.out).ne'
  have h0 : ‖u i‖ₑ ≤ seqERearrangement u 0 := by
    by_contra! hlt
    have hone : (1 : ℝ≥0∞) ≤ Measure.count {k : ℕ | seqERearrangement u 0 < ‖u k‖ₑ} := by
      rw [← Measure.count_singleton i]; exact measure_mono (Set.singleton_subset_iff.mpr hlt)
    have hzero : Measure.count {k : ℕ | seqERearrangement u 0 < ‖u k‖ₑ} ≤ 0 := by
      simpa [seqERearrangement_def] using
        Measure.count.measure_setOf_decreasingRearrangement_lt_le (‖(u : ℕ → ℝ) ·‖ₑ) 0
    exact zero_lt_one.not_ge (hone.trans hzero)
  have h1 : ‖u i‖ₑ ≤ weakLpSeqENorm p u := h0.trans <| by
    rw [weakLpSeqENorm_of_ne_zero hp0]
    simpa using le_iSup
      (fun j : ℕ ↦ ENNReal.ofReal ((j : ℝ) + 1) ^ (p⁻¹).toReal * seqERearrangement u j) 0
  have h2 := ENNReal.toReal_mono u.eNorm_lt_top.ne h1
  rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at h2
  exact h2.trans (weakLpSeqQuasiNorm_le_norm u)

/-- Chebyshev-Lorentz bound `weakLpSeqQuasiNorm p u ≤ ‖u‖` on `lp` (`1 ≤ p < ∞`). -/
theorem weakLpSeqQuasiNorm_lp_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (u : lp (fun _ : ℕ ↦ ℝ) p) : weakLpSeqQuasiNorm p u ≤ ‖u‖ := by
  have hlt : lpSeqENorm p u < ∞ :=
    (lpSeqENorm_lt_top_iff_memℓp (zero_lt_one.trans_le Fact.out).ne' hp u).mpr (lp.memℓp u)
  rw [norm_lp_eq_lpSeqENorm_toReal hp u, weakLpSeqQuasiNorm_def]
  exact ENNReal.toReal_mono hlt.ne <| by
    rw [weakLpSeqENorm_eq_eLorentzNorm, lpSeqENorm_eq_eLorentzNorm]
    exact MeasureTheory.eLorentzNorm_top_right_le_same u p Measure.count

/-- Canonical continuous linear embedding `ℓ_p ↪ ℓ_{p,∞}` for `1 < p < ∞`. -/
noncomputable def lpToWeakLpCLM (p : ℝ≥0∞) [Fact (1 < p)] (hp : p ≠ ∞) :
    lp (fun _ : ℕ ↦ ℝ) p →L[ℝ] WeakLpSeq p :=
  LinearMap.mkContinuous
    ({ toFun := fun u ↦ ⟨u, by
        rw [weakLpSeqENorm_eq_eLorentzNorm]
        refine (MeasureTheory.eLorentzNorm_top_right_le_same u p Measure.count).trans_lt ?_
        rw [← lpSeqENorm_eq_eLorentzNorm]
        exact (lpSeqENorm_lt_top_iff_memℓp (zero_lt_one.trans Fact.out).ne' hp u).mpr (lp.memℓp u)⟩
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : lp (fun _ : ℕ ↦ ℝ) p →ₗ[ℝ] WeakLpSeq p)
    (p.toReal / (p.toReal - 1))
    (by
      have hp_gt : 1 < p.toReal :=
        ENNReal.toReal_one ▸ (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).mpr Fact.out
      exact fun u ↦ (norm_le_mul_weakLpSeqQuasiNorm hp _).trans
        (mul_le_mul_of_nonneg_left (weakLpSeqQuasiNorm_lp_le hp u)
          (div_nonneg (zero_lt_one.trans hp_gt).le (by linarith))))

@[simp, grind =] theorem lpToWeakLpCLM_apply_coe {p : ℝ≥0∞} [Fact (1 < p)] (hp : p ≠ ∞)
    (u : lp (fun _ : ℕ ↦ ℝ) p) : ((lpToWeakLpCLM p hp u : WeakLpSeq p) : ℕ → ℝ) = u := rfl

@[simp, grind =] theorem lpToWeakLpCLM_apply {p : ℝ≥0∞} [Fact (1 < p)] (hp : p ≠ ∞)
    (u : lp (fun _ : ℕ ↦ ℝ) p) (i : ℕ) : lpToWeakLpCLM p hp u i = u i := rfl

/-- Injectivity of the natural embedding `lpToWeakLpCLM p hp`. -/
theorem lpToWeakLpCLM_injective {p : ℝ≥0∞} [Fact (1 < p)] (hp : p ≠ ∞) :
    Function.Injective (lpToWeakLpCLM p hp) := fun _ _ h ↦
  lp.ext (congrArg (fun w : WeakLpSeq p ↦ (w : ℕ → ℝ)) h)

/-- Strictness of `ℓ_p ⊂ ℓ_{p,∞}` (`0 < p < ∞`) witnessed by `u j = (j + 1) ^ (-1 / p)`. -/
theorem exists_mem_weakLpSeq_not_memℓp {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) :
    let u : ℕ → ℝ := fun j ↦ (j + 1 : ℝ) ^ (-1 / p.toReal)
    ∃ w : WeakLpSeq p, (w : ℕ → ℝ) = u ∧ weakLpSeqQuasiNorm p u = 1 ∧ ¬ Memℓp u p := by
  intro u
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hneg : -1 / p.toReal ≤ 0 := by
    rw [neg_div]; exact neg_nonpos.mpr (div_nonneg zero_le_one hp_pos.le)
  have hu0 : ∀ j, 0 ≤ u j := fun _ ↦ Real.rpow_nonneg (by positivity) _
  have hu_anti : Antitone u := fun _ _ hij ↦ Real.rpow_le_rpow_of_nonpos (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hij 1) hneg
  have hu_rearr : ∀ j, seqRearrangement u j = u j :=
    seqRearrangement_eq_self_of_antitone hu0 hu_anti
  have hu_bdd : BddAbove (Set.range fun i ↦ |u i|) := by
    refine ⟨u 0, ?_⟩; rintro _ ⟨i, rfl⟩; dsimp only; rw [abs_of_nonneg (hu0 i)]
    exact hu_anti (Nat.zero_le i)
  have hu_enorm : weakLpSeqENorm p u = 1 := by
    rw [weakLpSeqENorm_of_ne_zero hp0]
    have h1 : ∀ j : ℕ,
        ENNReal.ofReal (j + 1 : ℝ) ^ (p⁻¹).toReal * seqERearrangement u j = 1 := fun j ↦ by
      rw [seqERearrangement_eq_ofReal hu_bdd j, hu_rearr j, ENNReal.toReal_inv, ← one_div,
        ENNReal.ofReal_rpow_of_pos (by positivity),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
      dsimp only [u]
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < (j : ℝ) + 1),
        show 1 / p.toReal + -1 / p.toReal = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one]
    simp_rw [h1, ciSup_const]
  have hnot_lp : ¬ Memℓp u p := by
    rw [memℓp_gen_iff hp_pos]
    have hcongr : (fun j : ℕ ↦ ‖u j‖ ^ p.toReal) = fun j : ℕ ↦ 1 / |(j : ℝ) + 1| ^ (1 : ℝ) := by
      ext j
      rw [Real.norm_eq_abs, abs_of_nonneg (hu0 j), abs_of_pos (by positivity : (0 : ℝ) < j + 1)]
      dsimp only [u]
      rw [← Real.rpow_mul (by positivity), show -1 / p.toReal * p.toReal = -1 by field_simp,
        Real.rpow_neg_one, Real.rpow_one, one_div]
    rw [hcongr, Real.summable_one_div_nat_add_rpow]; norm_num
  exact ⟨⟨u, by rw [hu_enorm]; exact ENNReal.one_lt_top⟩, rfl,
    by simp [weakLpSeqQuasiNorm_def, hu_enorm], hnot_lp⟩

/-- Quasi-norm constant `D_p = sup {‖a‖_{p,∞} | a ∈ ℓ_p, ‖a‖_p ≤ 1}` of `ℓ_p ↪ ℓ_{p,∞}`. -/
noncomputable def embeddingQuasiNormConst (p : ℝ≥0∞) : ℝ :=
  sSup {y : ℝ | ∃ a : lp (fun _ : ℕ ↦ ℝ) p, ‖a‖ ≤ 1 ∧ y = weakLpSeqQuasiNorm p a}

/-- Definitional unfolding of `embeddingQuasiNormConst`. -/
theorem embeddingQuasiNormConst_def (p : ℝ≥0∞) :
    embeddingQuasiNormConst p =
      sSup {y : ℝ | ∃ a : lp (fun _ : ℕ ↦ ℝ) p, ‖a‖ ≤ 1 ∧ y = weakLpSeqQuasiNorm p a} := rfl

/-- The unit-ball weak-`ℓ_p` quasi-norm values attain maximum `1` at `lp.single p 0 1`. -/
theorem isGreatest_embeddingQuasiNormSet {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    IsGreatest {y : ℝ | ∃ a : lp (fun _ : ℕ ↦ ℝ) p, ‖a‖ ≤ 1 ∧ y = weakLpSeqQuasiNorm p a} 1 := by
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  refine ⟨⟨lp.single p 0 (1 : ℝ), ?_, ?_⟩, ?_⟩
  · rw [lp.norm_single (E := fun _ : ℕ ↦ ℝ) hp0 0 (1 : ℝ), norm_one]
  · have hcoe : ((lp.single p 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) p) : ℕ → ℝ) =
        ({0} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) := by
      ext i; by_cases hi : i = 0 <;> simp [hi]
    rw [weakLpSeqQuasiNorm_def, weakLpSeqENorm_eq_eLorentzNorm, hcoe,
      MeasureTheory.eLorentzNorm_indicator_top_right _ _ hp0.ne' hp Measure.count,
      Measure.count_singleton]
    simp
  · rintro _ ⟨a, ha, rfl⟩; exact (weakLpSeqQuasiNorm_lp_le hp a).trans ha

/-- Exact evaluation `D_p = embeddingQuasiNormConst p = 1` for `1 ≤ p < ∞`. -/
@[simp, grind =] theorem embeddingQuasiNormConst_eq_one {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    embeddingQuasiNormConst p = 1 := (isGreatest_embeddingQuasiNormSet hp).csSup_eq

end
end Papers.arxiv_2203_07299
