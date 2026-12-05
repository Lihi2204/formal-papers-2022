module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. A. Pechersky, E. L. Presman, A. A.
   Yambartsev, "Sojourn times of Markov symmetric processes in continuous time",
   arXiv:2212.01975, https://arxiv.org/abs/2212.01975. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01975.Defs
public import PaperLib.Probability.SkorokhodSpace.HalfLine

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Càdlàg Sample Paths and Skorokhod Measurability for `arxiv-2212.01975`

Almost-sure càdlàg regularity of finite-state Markov jump processes on `Fin N`, piecewise-linear
dyadic Skorokhod $J_1$ approximation, canonical embedding `toSkorokhodPath` into
`ProbabilityTheory.SkorokhodSpace ℝ`, and `AEMeasurable` measurability of `toSkorokhodPath X`.

## Main declarations

* `ae_isCadlag_of_isMarkovJumpProcess`: every `IsMarkovJumpProcess P X ν Q` on `Fin N` (`1 ≤ N`)
  has `P`-almost surely càdlàg sample paths.
* `toSkorokhodPath`, `toSkorokhodPath_def`: canonical lift of `X · ω` into
  `ProbabilityTheory.SkorokhodSpace ℝ` via `scaledState` (defaulting to `0` off càdlàg paths).
* `aemeasurable_toSkorokhodPath`: `AEMeasurable (toSkorokhodPath X) P` for every
  `IsMarkovJumpProcess P X ν Q` on `Fin N` (`1 ≤ N`).

## Source correspondence

Path-space regularity and Skorokhod $J_1$ measurability supporting Section 4 (Theorem 4.3) of
Pechersky, Presman, and Yambartsev (`arXiv:2212.01975`, `1DCase_v20_2nd_revision.tex`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2212_01975

private def dyadicGrid (T : ℝ≥0) (k : ℕ) (i : Fin (2 ^ k + 1)) : ℝ≥0 :=
  ((i : ℕ) : ℝ≥0) * (T / (2 ^ k : ℝ≥0))

private lemma one_sub_exp_smul_diag_le {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {h : ℝ} (hh : 0 ≤ h) (i : S) :
    1 - NormedSpace.exp (h • Q) i i ≤ Matrix.maxDepartureRate Q * h := by
  have hexp := congr_fun (congr_fun (Matrix.exp_smul_sub_eq_matrixIntervalIntegral Q 0 h) i) i
  rw [zero_smul, NormedSpace.exp_zero, Matrix.sub_apply, Matrix.one_apply_eq,
    Matrix.matrixIntervalIntegral_apply] at hexp
  have hsub : 1 - NormedSpace.exp (h • Q) i i =
      ∫ s in (0 : ℝ)..h, -(NormedSpace.exp (s • Q) * Q) i i := by
    rw [intervalIntegral.integral_neg, ← hexp]; ring
  have hint : IntervalIntegrable (fun s ↦ -(NormedSpace.exp (s • Q) * Q) i i) volume 0 h :=
    (((continuous_apply_apply i i).comp
      ((Matrix.continuous_exp_smul Q).matrix_mul continuous_const)).neg).intervalIntegrable 0 h
  rw [hsub]
  refine (intervalIntegral.integral_mono_on hh hint
    (intervalIntegrable_const (c := Matrix.maxDepartureRate Q)) fun s hs ↦ ?_).trans_eq
    (by simp [mul_comm])
  have hP := Matrix.isStochasticMatrix_exp_smul hQ hs.1
  have hrow : (NormedSpace.exp (s • Q) * Q) i i = NormedSpace.exp (s • Q) i i * Q i i +
      ∑ k ∈ Finset.univ.erase i, NormedSpace.exp (s • Q) i k * Q k i := by
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.univ.erase i, NormedSpace.exp (s • Q) i k * Q k i :=
    Finset.sum_nonneg fun k hk ↦ mul_nonneg (hP.nonneg i k)
      (hQ.offDiag (Finset.ne_of_mem_erase hk))
  have hPii : NormedSpace.exp (s • Q) i i ≤ 1 := by
    rw [← hP.row_sum i]
    exact Finset.single_le_sum (fun j _ ↦ hP.nonneg i j) (Finset.mem_univ i)
  have hdep : -Q i i ≤ Matrix.maxDepartureRate Q := by
    rw [← hQ.departureRate_eq_neg_diag i]
    exact Matrix.departureRate_le_maxDepartureRate Q i
  calc -(NormedSpace.exp (s • Q) * Q) i i
      ≤ -(NormedSpace.exp (s • Q) i i * Q i i) := by linarith
    _ = NormedSpace.exp (s • Q) i i * (-Q i i) := by ring
    _ ≤ 1 * Matrix.maxDepartureRate Q := mul_le_mul hPii hdep
        (by rw [← hQ.departureRate_eq_neg_diag i]
            exact Matrix.departureRate_nonneg hQ.isMetzler i)
        zero_le_one
    _ = Matrix.maxDepartureRate Q := one_mul _

private lemma probReal_eval_ne_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (hN : 1 ≤ N) {X : ℝ≥0 → Ω → Fin N} {ν : Measure (Fin N)}
    {Q : Matrix (Fin N) (Fin N) ℝ} (hX : IsMarkovJumpProcess P X ν Q) {s t : ℝ≥0} (hst : s ≤ t) :
    P.real {ω | X t ω ≠ X s ω} ≤
      @Matrix.maxDepartureRate (Fin N) _ _ ⟨⟨0, hN⟩⟩ Q * ((t : ℝ) - s) := by
  let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hpair (i : Fin N) : P.real {ω | X s ω = i ∧ X t ω = i} =
      P.real {ω | X s ω = i} * NormedSpace.exp (((t : ℝ) - s) • Q) i i := by
    have hcyl := hX.prob_cylinder_eq 1 ![s, t]
      (Fin.monotone_iff_le_succ.mpr fun j ↦ by fin_cases j; exact hst) ![i, i]
    have hset : {ω | ∀ k : Fin 2, X (![s, t] k) ω = ![i, i] k} =
        {ω | X s ω = i ∧ X t ω = i} := by
      ext ω; simp [Fin.forall_fin_two]
    rw [hset, ctmcCylinderMass_def, Fin.prod_univ_one] at hcyl
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.castSucc_zero,
      Fin.succ_zero_eq_one] at hcyl
    rw [measureReal_def, hcyl, ENNReal.toReal_mul, ← hX.prob_eval_eq s i, ← measureReal_def,
      ENNReal.toReal_ofReal ((Matrix.isStochasticMatrix_exp_smul hX.isMarkovGenerator
        (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))).nonneg i i)]
  have hsame : P.real {ω | X s ω = X t ω} =
      ∑ i : Fin N, P.real {ω | X s ω = i} * NormedSpace.exp (((t : ℝ) - s) • Q) i i := by
    have hu : {ω | X s ω = X t ω} = ⋃ i ∈ (Finset.univ : Finset (Fin N)),
        {ω | X s ω = i ∧ X t ω = i} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_true_left]
      exact ⟨fun h ↦ ⟨X s ω, rfl, h.symm⟩, fun ⟨i, hi1, hi2⟩ ↦ hi1.trans hi2.symm⟩
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin N))
        (fun i ↦ {ω | X s ω = i ∧ X t ω = i}) := fun i _ j _ hij ↦
      Set.disjoint_left.mpr fun ω h1 h2 ↦ hij (h1.1.symm.trans h2.1)
    rw [measureReal_def, hu, measure_biUnion_finset (s := (Finset.univ : Finset (Fin N))) hdisj
        fun i _ ↦ ((hX.measurable_eval s) (measurableSet_singleton i)).inter
          ((hX.measurable_eval t) (measurableSet_singleton i)),
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
    exact Finset.sum_congr rfl fun i _ ↦ hpair i
  have hsum_p : ∑ i : Fin N, P.real {ω | X s ω = i} = 1 := by
    have hu : (⋃ i ∈ (Finset.univ : Finset (Fin N)), {ω | X s ω = i}) = Set.univ := by
      ext ω; simp
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin N))
        (fun i ↦ {ω | X s ω = i}) := fun i _ j _ hij ↦
      Set.disjoint_left.mpr fun ω h1 h2 ↦ hij (h1.symm.trans h2)
    rw [← ENNReal.toReal_one, ← measure_univ (μ := P), ← hu,
      measure_biUnion_finset (s := (Finset.univ : Finset (Fin N))) hdisj
        fun i _ ↦ (hX.measurable_eval s) (measurableSet_singleton i),
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]; rfl
  have hcompl : {ω | X t ω ≠ X s ω} = ({ω | X s ω = X t ω})ᶜ := by ext ω; simp [eq_comm]
  rw [hcompl, measureReal_compl (measurableSet_eq_fun (hX.measurable_eval s)
      (hX.measurable_eval t)), probReal_univ, hsame, ← hsum_p, ← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq (by rw [← Finset.sum_mul, hsum_p, one_mul])
  rw [← mul_one_sub]
  exact mul_le_mul_of_nonneg_left (one_sub_exp_smul_diag_le hX.isMarkovGenerator
    (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)) i) measureReal_nonneg

private def dyadicJumpCount {Ω : Type*} {N : ℕ} (T : ℝ≥0) (X : ℝ≥0 → Ω → Fin N)
    (k : ℕ) (ω : Ω) : ℕ :=
  ∑ i : Fin (2 ^ k),
    if X (dyadicGrid T k i.succ) ω ≠ X (dyadicGrid T k i.castSucc) ω then 1 else 0

private lemma monotone_dyadicJumpCount {Ω : Type*} {N : ℕ} (T : ℝ≥0) (X : ℝ≥0 → Ω → Fin N)
    (ω : Ω) : Monotone (fun k ↦ dyadicJumpCount T X k ω) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  let e : Fin (2 ^ k) × Fin 2 ≃ Fin (2 ^ (k + 1)) :=
    { toFun := fun p ↦ ⟨2 * p.1.1 + p.2.1, by
        have := p.1.isLt; have := p.2.isLt; rw [pow_succ']; omega⟩
      invFun := fun i ↦
        (⟨i.1 / 2, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact i.isLt)⟩,
        ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩)
      left_inv := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ by ext <;> [dsimp; dsimp] <;> omega
      right_inv := fun ⟨i, hi⟩ ↦ by ext; dsimp; omega }
  rw [dyadicJumpCount, dyadicJumpCount, ← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Fin.sum_univ_two]
  have hv0 : ((e (i, 0)).castSucc : ℕ) = 2 * i.1 := by simp [e]
  have hv1 : ((e (i, 0)).succ : ℕ) = 2 * i.1 + 1 := by simp [e]
  have hv1' : ((e (i, 1)).castSucc : ℕ) = 2 * i.1 + 1 := by simp [e]
  have hv2 : ((e (i, 1)).succ : ℕ) = 2 * (i.1 + 1) := by simp [e]; omega
  have hg0 : dyadicGrid T (k + 1) (e (i, 0)).castSucc = dyadicGrid T k i.castSucc := by
    apply NNReal.coe_injective
    dsimp only [dyadicGrid]; rw [hv0, Fin.val_castSucc]; push_cast; rw [pow_succ']; field_simp
  have hg1 : dyadicGrid T (k + 1) (e (i, 0)).succ = dyadicGrid T (k + 1) (e (i, 1)).castSucc := by
    dsimp only [dyadicGrid]; rw [hv1, hv1']
  have hg2 : dyadicGrid T (k + 1) (e (i, 1)).succ = dyadicGrid T k i.succ := by
    apply NNReal.coe_injective
    dsimp only [dyadicGrid]; rw [hv2, Fin.val_succ]; push_cast; rw [pow_succ']; field_simp
  rw [hg0, hg1, hg2]
  by_cases h1 : X (dyadicGrid T (k + 1) (e (i, 1)).castSucc) ω = X (dyadicGrid T k i.castSucc) ω
  · by_cases h2 : X (dyadicGrid T k i.succ) ω = X (dyadicGrid T (k + 1) (e (i, 1)).castSucc) ω
    · simp [h1, h2]
    · simp [h1]
  · simp [h1]; split_ifs <;> omega

/-- Every finite-state Markov jump process on `Fin N` (`1 ≤ N`) has almost surely càdlàg sample
paths. -/
theorem ae_isCadlag_of_isMarkovJumpProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (hN : 1 ≤ N) {X : ℝ≥0 → Ω → Fin N} {ν : Measure (Fin N)}
    {Q : Matrix (Fin N) (Fin N) ℝ} (hX : IsMarkovJumpProcess P X ν Q) :
    ∀ᵐ ω ∂P, IsCadlag (X · ω) := by
  let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hbound (n : ℕ) : ∀ᵐ ω ∂P, ∃ M : ℕ, ∀ k, dyadicJumpCount n X k ω ≤ M := by
    have hmeas (k : ℕ) : Measurable (fun ω ↦ (dyadicJumpCount n X k ω : ℝ≥0∞)) :=
      Measurable.of_discrete.comp (Finset.measurable_sum _ fun i _ ↦ Measurable.ite
        ((measurableSet_eq_fun (hX.measurable_eval _) (hX.measurable_eval _)).compl)
        measurable_const measurable_const)
    have hmono : Monotone (fun k ω ↦ (dyadicJumpCount n X k ω : ℝ≥0∞)) :=
      fun a b hab ω ↦ Nat.cast_le.mpr (monotone_dyadicJumpCount n X ω hab)
    have hlin (k : ℕ) : ∫⁻ ω, (dyadicJumpCount n X k ω : ℝ≥0∞) ∂P ≤
        ENNReal.ofReal (Matrix.maxDepartureRate Q * n) := by
      have hmeas_set (i : Fin (2 ^ k)) : MeasurableSet
          {ω' | X (dyadicGrid n k i.succ) ω' ≠ X (dyadicGrid n k i.castSucc) ω'} :=
        (measurableSet_eq_fun (hX.measurable_eval _) (hX.measurable_eval _)).compl
      have hmeas_ind (i : Fin (2 ^ k)) : Measurable (fun ω ↦
          ({ω' | X (dyadicGrid n k i.succ) ω' ≠
            X (dyadicGrid n k i.castSucc) ω'}).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) :=
        Measurable.indicator measurable_const (hmeas_set i)
      have hsum : (fun ω ↦ (dyadicJumpCount n X k ω : ℝ≥0∞)) = fun ω ↦ ∑ i : Fin (2 ^ k),
          ({ω' | X (dyadicGrid n k i.succ) ω' ≠
              X (dyadicGrid n k i.castSucc) ω'}).indicator (fun _ ↦ 1) ω := by
        ext ω; simp [dyadicJumpCount, Set.indicator_apply]
      rw [hsum, lintegral_finsetSum Finset.univ fun i _ ↦ hmeas_ind i]
      calc ∑ i : Fin (2 ^ k), ∫⁻ ω, ({ω' | X (dyadicGrid n k i.succ) ω' ≠
              X (dyadicGrid n k i.castSucc) ω'}).indicator (fun _ ↦ 1) ω ∂P
          = ∑ i : Fin (2 ^ k),
              P {ω | X (dyadicGrid n k i.succ) ω ≠ X (dyadicGrid n k i.castSucc) ω} :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [lintegral_indicator (hmeas_set i), setLIntegral_one]
        _ ≤ ∑ _ : Fin (2 ^ k),
              ENNReal.ofReal (Matrix.maxDepartureRate Q * ((n : ℝ) / 2 ^ k)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hle := probReal_eval_ne_le hN hX (s := dyadicGrid n k i.castSucc)
              (t := dyadicGrid n k i.succ) (mul_le_mul_of_nonneg_right
                (by exact_mod_cast i.castSucc_le_succ) zero_le)
            have hsub : (dyadicGrid (n : ℝ≥0) k i.succ : ℝ) - dyadicGrid n k i.castSucc =
                (n : ℝ) / 2 ^ k := by
              dsimp only [dyadicGrid]; rw [Fin.val_succ, Fin.val_castSucc]; push_cast; ring
            have : IsProbabilityMeasure P := hX.isProbabilityMeasure
            rw [measureReal_def, hsub] at hle
            rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
            exact ENNReal.ofReal_le_ofReal hle
        _ = ENNReal.ofReal (Matrix.maxDepartureRate Q * n) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            congr 1; push_cast; field_simp
    have hsup : ∫⁻ ω, ⨆ k, (dyadicJumpCount n X k ω : ℝ≥0∞) ∂P < ⊤ := by
      rw [lintegral_iSup hmeas hmono]; exact (iSup_le hlin).trans_lt ENNReal.ofReal_lt_top
    filter_upwards [ae_lt_top (Measurable.iSup hmeas) hsup.ne] with ω hω
    refine ⟨⌊(⨆ k, (dyadicJumpCount n X k ω : ℝ≥0∞)).toReal⌋₊, fun k ↦ ?_⟩
    exact Nat.le_floor <| by
      simpa only [ENNReal.toReal_natCast] using ENNReal.toReal_mono hω.ne
        (le_iSup (fun r ↦ (dyadicJumpCount n X r ω : ℝ≥0∞)) k)
  filter_upwards [hX.ae_isRightConstantPath, ae_all_iff.mpr hbound] with ω hrc hbdd
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · obtain ⟨δ, hδ, hconst⟩ := hrc t
    exact tendsto_const_nhds.congr' (eventually_of_mem (Ioo_mem_nhdsGT (lt_add_of_pos_right t hδ))
      fun s hs ↦ (hconst s ⟨hs.1.le, hs.2⟩).symm)
  · rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
    · refine ⟨X 0 ω, ?_⟩
      rw [show Iio (0 : ℝ≥0) = ∅ by ext; simp, nhdsWithin_empty]
      exact tendsto_bot
    · obtain ⟨n, hn⟩ := exists_nat_ge t; obtain ⟨M, hM⟩ := hbdd n
      by_contra! hnot
      have hstep : ∀ l : Fin N, ∀ a < t, ∃ s ∈ Set.Ioo a t, X s ω ≠ l := fun l a ha ↦ by
        by_contra! hc
        exact hnot l (tendsto_const_nhds.congr' (eventually_of_mem (Ioo_mem_nhdsLT ha)
          fun s hs ↦ (hc s hs).symm))
      let seq : ℕ → ℝ≥0 := Nat.rec (t / 2) fun _ s ↦
        if hs : s < t then (hstep (X s ω) s hs).choose else t
      have hseq (j : ℕ) : 0 < seq j ∧ seq j < t ∧
          seq j < seq (j + 1) ∧ X (seq (j + 1)) ω ≠ X (seq j) ω := by
        induction j with
        | zero =>
          have h0 : 0 < t / 2 ∧ t / 2 < t := ⟨half_pos ht, half_lt_self ht⟩
          have hc := (hstep (X (t / 2) ω) (t / 2) h0.2).choose_spec
          refine ⟨h0.1, h0.2, ?_⟩; simpa [seq, h0.2] using ⟨hc.1.1, hc.2⟩
        | succ j ih =>
          have hc := (hstep (X (seq j) ω) (seq j) ih.2.1).choose_spec
          have hj1 : seq (j + 1) = (hstep (X (seq j) ω) (seq j) ih.2.1).choose := by
            simp only [seq, ih.2.1, ↓reduceDIte]
          have hjt1 : seq (j + 1) < t := hj1 ▸ hc.1.2
          have hc' := (hstep (X (seq (j + 1)) ω) (seq (j + 1)) hjt1).choose_spec
          refine ⟨ih.1.trans (hj1 ▸ hc.1.1), hjt1, ?_⟩
          have hj2 : seq (j + 2) = (hstep (X (seq (j + 1)) ω) (seq (j + 1)) hjt1).choose := by
            simp only [seq, hjt1, ↓reduceDIte]
          rw [hj2]; exact ⟨hc'.1.1, hc'.2⟩
      choose δ hδ_pos hδ_const using fun j ↦ hrc (seq j)
      let η : ℝ≥0 := min ((Finset.range (M + 2)).inf' ⟨0, by simp⟩ δ)
        ((Finset.range (M + 1)).inf' ⟨0, by simp⟩ fun j ↦ seq (j + 1) - seq j)
      have hη : 0 < η := lt_min ((Finset.lt_inf'_iff _).mpr fun j _ ↦ hδ_pos j)
        ((Finset.lt_inf'_iff _).mpr fun j _ ↦ tsub_pos_of_lt (hseq j).2.2.1)
      have htend : Tendsto (fun k : ℕ ↦ (n : ℝ≥0) / (2 ^ k : ℝ≥0)) atTop (𝓝 0) := by
        simpa only [mul_zero, div_eq_mul_inv, inv_pow] using tendsto_const_nhds.mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ≥0) ≤ 2⁻¹) (by norm_num))
      obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hη)).exists
      set h : ℝ≥0 := (n : ℝ≥0) / (2 ^ k : ℝ≥0)
      have hh : 0 < h := div_pos (ht.trans_le hn) (by positivity)
      let m (j : ℕ) : ℕ := ⌊seq j / h⌋₊ + 1
      have hm_lt (j : ℕ) : m j ≤ 2 ^ k := Nat.succ_le_of_lt ((Nat.floor_lt zero_le).mpr <| by
        rw [div_lt_iff₀ hh, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ (n : ℝ≥0) (by positivity)]
        exact (hseq j).2.1.trans_le hn)
      have hgrid_mem (j : ℕ) (hj : j ≤ M + 1) :
          dyadicGrid (n : ℝ≥0) k ⟨m j, Nat.lt_succ_of_le (hm_lt j)⟩ ∈
            Set.Ico (seq j) (seq j + δ j) := by
        refine ⟨(div_le_iff₀ hh).mp (by exact_mod_cast (Nat.lt_floor_add_one _).le), ?_⟩
        dsimp only [dyadicGrid, m]; push_cast; rw [add_mul, one_mul]
        have h1 : (⌊seq j / h⌋₊ : ℝ≥0) * h ≤ seq j :=
          (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg zero_le hh.le))
        have hlt_δ : h < δ j := hk.trans_le ((min_le_left _ _).trans
          (Finset.inf'_le δ (b := j) (Finset.mem_range.mpr (by omega))))
        exact (by gcongr : (⌊seq j / h⌋₊ : ℝ≥0) * h + h ≤ seq j + h).trans_lt
          (by gcongr : seq j + h < seq j + δ j)
      have hm_strict (j : ℕ) (hj : j ≤ M) : m j < m (j + 1) := by
        have h1 : ((m j : ℕ) : ℝ≥0) * h ≤ seq j + h := by
          dsimp only [m]; push_cast; rw [add_mul, one_mul]
          have hfl : (⌊seq j / h⌋₊ : ℝ≥0) * h ≤ seq j :=
            (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg zero_le hh.le))
          gcongr
        have h2 : seq j + h < seq (j + 1) := lt_tsub_iff_left.mp (hk.trans_le
          ((min_le_right _ _).trans
            (Finset.inf'_le (fun r ↦ seq (r + 1) - seq r) (b := j)
              (Finset.mem_range.mpr (by omega)))))
        have h3 : seq (j + 1) ≤ ((m (j + 1) : ℕ) : ℝ≥0) * h :=
          (div_le_iff₀ hh).mp (by exact_mod_cast (Nat.lt_floor_add_one (seq (j + 1) / h)).le)
        exact_mod_cast lt_of_mul_lt_mul_right ((h1.trans_lt h2).trans_le h3) hh.le
      have hm_mono : Monotone m := monotone_nat_of_le_succ fun r ↦ Nat.add_le_add_right
        (Nat.floor_mono (div_le_div_of_nonneg_right (hseq r).2.2.1.le hh.le)) 1
      let ind (r : ℕ) : ℕ := if hr : r < 2 ^ k then
        (if X (dyadicGrid n k (⟨r, hr⟩ : Fin (2 ^ k)).succ) ω ≠
            X (dyadicGrid n k (⟨r, hr⟩ : Fin (2 ^ k)).castSucc) ω then 1 else 0) else 0
      have hex_ge (j : ℕ) (hj : j ≤ M) : 1 ≤ ∑ r ∈ Finset.Ico (m j) (m (j + 1)), ind r := by
        by_contra! h0; have h0' : ∑ r ∈ Finset.Ico (m j) (m (j + 1)), ind r = 0 := by omega
        rw [Finset.sum_eq_zero_iff] at h0'
        have hsame : ∀ d (hd : m j + d ≤ m (j + 1)),
            X (dyadicGrid n k ⟨m j + d,
                Nat.lt_succ_of_le (le_trans (by omega) (hm_lt (j + 1)))⟩) ω =
              X (dyadicGrid n k ⟨m j, Nat.lt_succ_of_le (hm_lt j)⟩) ω := by
          intro d hd; induction d with
          | zero => rfl
          | succ d ih =>
            have hr : m j + d < 2 ^ k := lt_of_lt_of_le (by omega) (hm_lt (j + 1))
            have hstep' := h0' (m j + d) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
            simp only [ind, hr, ↓reduceDIte] at hstep'
            have hne : X (dyadicGrid n k ⟨m j + d + 1, Nat.lt_succ_of_le
                (le_trans (by omega) (hm_lt (j + 1)))⟩) ω =
                X (dyadicGrid n k ⟨m j + d,
                  Nat.lt_succ_of_le (le_trans (by omega) (hm_lt (j + 1)))⟩) ω := by
              by_contra hc; simp [hc] at hstep'
            exact hne.trans (ih (by omega))
        have hme : m j + (m (j + 1) - m j) = m (j + 1) := Nat.add_sub_of_le (hm_strict j hj).le
        have heq0 := hsame (m (j + 1) - m j) (by omega)
        have hgrid_eq : dyadicGrid (n : ℝ≥0) k
            ⟨m j + (m (j + 1) - m j),
              Nat.lt_succ_of_le (le_trans (by omega) (hm_lt (j + 1)))⟩ =
            dyadicGrid n k ⟨m (j + 1), Nat.lt_succ_of_le (hm_lt (j + 1))⟩ :=
          congrArg (dyadicGrid (n : ℝ≥0) k) (Fin.ext (by dsimp; exact hme))
        have heq : X (dyadicGrid n k ⟨m (j + 1), Nat.lt_succ_of_le (hm_lt (j + 1))⟩) ω =
            X (dyadicGrid n k ⟨m j, Nat.lt_succ_of_le (hm_lt j)⟩) ω := hgrid_eq ▸ heq0
        have hL := hδ_const j _ (hgrid_mem j (by omega))
        have hR := hδ_const (j + 1) _ (hgrid_mem (j + 1) (by omega))
        exact (hseq j).2.2.2 (hR.symm.trans (heq.trans hL))
      have hdisj : (Finset.range (M + 1) : Set ℕ).PairwiseDisjoint
          (fun j ↦ Finset.Ico (m j) (m (j + 1))) := fun i _ j _ hij ↦ by
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro r hri hrj
        rcases lt_or_gt_of_ne hij with h | h
        · have := hm_mono (by omega : i + 1 ≤ j); rw [Finset.mem_Ico] at hri hrj; omega
        · have := hm_mono (by omega : j + 1 ≤ i); rw [Finset.mem_Ico] at hri hrj; omega
      have hsub : (Finset.range (M + 1)).biUnion (fun j ↦ Finset.Ico (m j) (m (j + 1))) ⊆
          Finset.range (2 ^ k) := by
        intro r hr; obtain ⟨j, hj, hrj⟩ := Finset.mem_biUnion.mp hr
        have := (Finset.mem_Ico.mp hrj).2.trans_le (hm_lt (j + 1))
        exact Finset.mem_range.mpr this
      have hcard : M + 1 ≤ dyadicJumpCount n X k ω := by
        have hsum_eq : dyadicJumpCount n X k ω = ∑ r ∈ Finset.range (2 ^ k), ind r := by
          rw [dyadicJumpCount]
          have hcongr : (∑ i : Fin (2 ^ k),
              if X (dyadicGrid n k i.succ) ω ≠ X (dyadicGrid n k i.castSucc) ω then 1 else 0) =
              ∑ i : Fin (2 ^ k), ind i.1 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [ind, i.isLt, ↓reduceDIte]
          rw [hcongr, Fin.sum_univ_eq_sum_range]
        calc M + 1 = ∑ _ ∈ Finset.range (M + 1), 1 := by simp
          _ ≤ ∑ j ∈ Finset.range (M + 1), ∑ r ∈ Finset.Ico (m j) (m (j + 1)), ind r :=
              Finset.sum_le_sum fun j hj ↦ hex_ge j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
          _ = ∑ r ∈ (Finset.range (M + 1)).biUnion (fun j ↦ Finset.Ico (m j) (m (j + 1))),
                ind r := (Finset.sum_biUnion hdisj).symm
          _ ≤ ∑ r ∈ Finset.range (2 ^ k), ind r := Finset.sum_le_sum_of_subset hsub
          _ = dyadicJumpCount n X k ω := hsum_eq.symm
      exact absurd (hcard.trans (hM k)) (by omega)

private lemma exists_const_partition_Iic {N : ℕ} {f : ℝ≥0 → Fin N} (hf_cad : IsCadlag f)
    (hf_rc : IsRightConstantPath f) (T : ℝ≥0) :
    ∃ (k : ℕ) (p : Fin (k + 1) → ℝ≥0), 1 ≤ k ∧ StrictMono p ∧ p 0 = 0 ∧ T + 1 < p (Fin.last k) ∧
      ∀ j : Fin k, ∀ t ∈ Set.Ico (p j.castSucc) (p j.succ), f t = f (p j.castSucc) := by
  classical
  have hnb (x : ℝ≥0) : ∃ l r : ℝ≥0, (x = 0 → l = 0) ∧ (0 < x → l < x) ∧ x < r ∧
      (0 < x → ∀ s ∈ Set.Ioo l x, ∀ u ∈ Set.Ioo l x, f s = f u) ∧
      (∀ s ∈ Set.Ico x r, f s = f x) := by
    obtain ⟨δR, hδR, hR⟩ := hf_rc x
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ x) with rfl | hx
    · exact ⟨0, δR, fun _ ↦ rfl, fun h ↦ absurd h (lt_irrefl 0), by simpa using hδR,
        fun h ↦ absurd h (lt_irrefl 0), fun s hs ↦ hR s (by simpa using hs)⟩
    · obtain ⟨L, hL⟩ := hf_cad.tendsto_nhdsLT x
      have hev : {s : ℝ≥0 | f s = L} ∈ 𝓝[<] x :=
        hL ((isOpen_discrete ({L} : Set (Fin N))).mem_nhds rfl)
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hev
      obtain ⟨V, hVx, hVsub⟩ := hev
      obtain ⟨δL, hδL, hball⟩ := Metric.mem_nhds_iff.mp hVx
      let l : ℝ≥0 := x - Real.toNNReal (min (x : ℝ) δL / 2)
      have hlx : l < x := by
        have hp : 0 < Real.toNNReal (min (x : ℝ) δL / 2) :=
          Real.toNNReal_pos.mpr (half_pos (lt_min hx hδL))
        exact tsub_lt_self hx hp
      refine ⟨l, x + δR, fun h ↦ absurd h hx.ne', fun _ ↦ hlx, lt_add_of_pos_right x hδR,
        fun _ s hs u hu ↦ ?_, fun s hs ↦ hR s hs⟩
      have hV (z : ℝ≥0) (hz : z ∈ Set.Ioo l x) : f z = L := by
        refine hVsub ⟨hball ?_, hz.2⟩
        rw [Metric.mem_ball, NNReal.dist_eq,
          abs_of_neg (sub_neg.mpr (NNReal.coe_lt_coe.mpr hz.2)), neg_sub]
        have hl' : (x : ℝ) - min (x : ℝ) δL / 2 ≤ z := by
          have : (l : ℝ) = (x : ℝ) - min (x : ℝ) δL / 2 := by
            dsimp only [l]; rw [NNReal.coe_sub (by
              rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
              linarith [min_le_left (x : ℝ) δL, NNReal.coe_nonneg x]),
              Real.coe_toNNReal _ (by positivity)]
          linarith [NNReal.coe_lt_coe.mpr hz.1]
        linarith [min_le_right (x : ℝ) δL]
      exact (hV s hs).trans (hV u hu).symm
  choose l r hl0 hl_lt hr_gt hconstL hconstR using hnb
  let U (x : ℝ≥0) : Set ℝ≥0 := if x = 0 then Set.Iio (r 0) else Set.Ioo (l x) (r x)
  have hU_open (x : ℝ≥0) : IsOpen (U x) := by
    dsimp only [U]
    split_ifs
    · exact isOpen_Iio
    · exact isOpen_Ioo
  have hxU (x : ℝ≥0) (_ : x ∈ Set.Icc (0 : ℝ≥0) (T + 2)) : x ∈ U x := by
    dsimp only [U]; split_ifs with h0
    · simpa [h0] using hr_gt 0
    · exact ⟨hl_lt x (pos_iff_ne_zero.mpr h0), hr_gt x⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T + 2)).elim_finite_subcover U hU_open
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨x, hxU x hx⟩)
  let S₀ : Finset ℝ≥0 := ({0, T + 2} ∪ C ∪ C.image l ∪ C.image r)
  let S : Finset ℝ≥0 := S₀.filter (· ≤ T + 2)
  have h0S : (0 : ℝ≥0) ∈ S := Finset.mem_filter.mpr ⟨by simp [S₀], zero_le⟩
  have hTS : T + 2 ∈ S := Finset.mem_filter.mpr ⟨by simp [S₀], le_rfl⟩
  have hcard2 : 2 ≤ S.card := by
    have h0ne : (0 : ℝ≥0) ≠ T + 2 := by
      intro h; have := congrArg NNReal.toReal h; simp at this; linarith [T.coe_nonneg]
    have hsub : ({0, T + 2} : Finset ℝ≥0) ⊆ S := fun z hz ↦ by
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact h0S
      · rw [Finset.mem_singleton.mp hz]; exact hTS
    calc 2 = ({0, T + 2} : Finset ℝ≥0).card := (Finset.card_pair h0ne).symm
      _ ≤ S.card := Finset.card_le_card hsub
  let k : ℕ := S.card - 1
  have hk1 : 1 ≤ k := by omega
  have hSk : S.card = k + 1 := by omega
  let p : Fin (k + 1) → ℝ≥0 := S.orderEmbOfFin hSk
  have hp_strict : StrictMono p := (S.orderEmbOfFin hSk).strictMono
  have hp0 : p 0 = 0 := by
    change S.orderEmbOfFin hSk ⟨0, Nat.succ_pos k⟩ = 0
    rw [Finset.orderEmbOfFin_zero hSk (Nat.succ_pos k)]
    exact (Finset.min'_eq_iff S ⟨0, h0S⟩ 0).mpr ⟨h0S, fun _ _ ↦ zero_le⟩
  have hpLast : p (Fin.last k) = T + 2 := by
    have hlast : (Fin.last k : Fin (k + 1)) =
        ⟨k + 1 - 1, Nat.sub_lt (Nat.succ_pos k) Nat.zero_lt_one⟩ := Fin.ext (by simp)
    dsimp only [p]; rw [hlast, Finset.orderEmbOfFin_last hSk (Nat.succ_pos k)]
    exact (Finset.max'_eq_iff S ⟨T + 2, hTS⟩ (T + 2)).mpr
      ⟨hTS, fun b hb ↦ (Finset.mem_filter.mp hb).2⟩
  refine ⟨k, p, hk1, hp_strict, hp0, ?_, fun j t ht ↦ ?_⟩
  · rw [hpLast, ← NNReal.coe_lt_coe]; push_cast; linarith
  · have hno (z : ℝ≥0) (hz : z ∈ S₀) : ¬ (p j.castSucc < z ∧ z < p j.succ) := by
      rintro ⟨h1, h2⟩
      have hzT : z ≤ T + 2 := h2.le.trans (hpLast ▸ hp_strict.monotone (Fin.le_last j.succ))
      have hzS : z ∈ S := Finset.mem_filter.mpr ⟨hz, hzT⟩
      have hmem : z ∈ Set.range p := by rw [Finset.range_orderEmbOfFin]; exact hzS
      obtain ⟨i, hi⟩ := hmem; subst hi
      have := hp_strict.lt_iff_lt.mp h1; have := hp_strict.lt_iff_lt.mp h2
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at *; omega
    have hlt_j : p j.castSucc < p j.succ := hp_strict j.castSucc_lt_succ
    let mid : ℝ≥0 := (p j.castSucc + p j.succ) / 2
    have hmid_mem : mid ∈ Set.Ioo (p j.castSucc) (p j.succ) := by
      refine ⟨?_, ?_⟩
      · rw [← NNReal.coe_lt_coe]; dsimp only [mid]; rw [NNReal.coe_div, NNReal.coe_add]
        push_cast; linarith [NNReal.coe_lt_coe.mpr hlt_j]
      · rw [← NNReal.coe_lt_coe]; dsimp only [mid]; rw [NNReal.coe_div, NNReal.coe_add]
        push_cast; linarith [NNReal.coe_lt_coe.mpr hlt_j]
    have hmid_Icc : mid ∈ Set.Icc (0 : ℝ≥0) (T + 2) :=
      ⟨zero_le, hmid_mem.2.le.trans (hpLast ▸ hp_strict.monotone (Fin.le_last j.succ))⟩
    obtain ⟨c, hcC, hmidU⟩ := Set.mem_iUnion₂.mp (hC hmid_Icc)
    have hconst_open : ∀ s ∈ Set.Ioo (p j.castSucc) (p j.succ),
        ∀ u ∈ Set.Ioo (p j.castSucc) (p j.succ), f s = f u := by
      have hc0 : c ∈ S₀ := by simp [S₀, hcC]
      have hl0' : l c ∈ S₀ := Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inr (Finset.mem_image_of_mem l hcC))))
      have hr0' : r c ∈ S₀ := Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem r hcC))
      dsimp only [U] at hmidU; split_ifs at hmidU with hc_zero
      · subst hc_zero
        have hpr : p j.succ ≤ r 0 := by
          by_contra! hlt; exact hno (r 0) hr0' ⟨hmid_mem.1.trans hmidU, hlt⟩
        intro s hs u hu
        exact (hconstR 0 s ⟨zero_le, hs.2.trans_le hpr⟩).trans
          (hconstR 0 u ⟨zero_le, hu.2.trans_le hpr⟩).symm
      · have hlp : l c ≤ p j.castSucc := by
          by_contra! hlt; exact hno (l c) hl0' ⟨hlt, hmidU.1.trans hmid_mem.2⟩
        have hpr : p j.succ ≤ r c := by
          by_contra! hlt; exact hno (r c) hr0' ⟨hmid_mem.1.trans hmidU.2, hlt⟩
        have hnotc := hno c hc0
        rcases le_or_gt c (p j.castSucc) with hc_le | hlt_c
        · intro s hs u hu
          exact (hconstR c s ⟨hc_le.trans hs.1.le, hs.2.trans_le hpr⟩).trans
            (hconstR c u ⟨hc_le.trans hu.1.le, hu.2.trans_le hpr⟩).symm
        · have hpc : p j.succ ≤ c := by
            by_contra! hlt; exact hnotc ⟨hlt_c, hlt⟩
          intro s hs u hu
          exact hconstL c (pos_iff_ne_zero.mpr hc_zero) s ⟨hlp.trans_lt hs.1, hs.2.trans_le hpc⟩
            u ⟨hlp.trans_lt hu.1, hu.2.trans_le hpc⟩
    obtain ⟨δp, hδp, hp_const⟩ := hf_rc (p j.castSucc)
    let s₀ : ℝ≥0 := min (p j.castSucc + δp / 2) mid
    have hs₀_open : s₀ ∈ Set.Ioo (p j.castSucc) (p j.succ) :=
      ⟨lt_min (lt_add_of_pos_right _ (half_pos hδp)) hmid_mem.1,
        (min_le_right _ _).trans_lt hmid_mem.2⟩
    have hs₀_rc : s₀ ∈ Set.Ico (p j.castSucc) (p j.castSucc + δp) :=
      ⟨le_min (le_add_of_nonneg_right (half_pos hδp).le) hmid_mem.1.le,
        (min_le_left _ _).trans_lt (by gcongr; exact half_lt_self hδp)⟩
    rcases eq_or_lt_of_le ht.1 with rfl | htp
    · rfl
    · exact (hconst_open t ⟨htp, ht.2⟩ s₀ hs₀_open).trans (hp_const s₀ hs₀_rc)

private def pwIdx {k : ℕ} (p : Fin (k + 1) → ℝ≥0) (hp0 : p 0 = 0) (t : ℝ≥0) : Fin (k + 1) :=
  (Finset.univ.filter fun j : Fin (k + 1) ↦ p j ≤ t).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp0 ▸ zero_le⟩⟩

private lemma le_pwIdx_iff {k : ℕ} {p : Fin (k + 1) → ℝ≥0} (hp : StrictMono p) (hp0 : p 0 = 0)
    (t : ℝ≥0) (j : Fin (k + 1)) : j ≤ pwIdx p hp0 t ↔ p j ≤ t := by
  refine ⟨fun h ↦ (hp.monotone h).trans ?_, fun h ↦
    Finset.le_max' ((Finset.univ : Finset (Fin (k + 1))).filter fun i ↦ p i ≤ t) j
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)⟩
  exact (Finset.mem_filter.mp
    (Finset.max'_mem ((Finset.univ : Finset (Fin (k + 1))).filter fun i ↦ p i ≤ t) _)).2

private def pwLinear {k : ℕ} (p q : Fin (k + 1) → ℝ≥0) (hp0 : p 0 = 0) (t : ℝ≥0) : ℝ≥0 :=
  let j := pwIdx p hp0 t
  if hj : j.1 < k then
    let j' : Fin (k + 1) := ⟨j.1 + 1, by omega⟩
    q j + (t - p j) * (q j' - q j) / (p j' - p j)
  else q (Fin.last k) + (t - p (Fin.last k))

private lemma pwIdx_eq_of_Ico {k : ℕ} {p : Fin (k + 1) → ℝ≥0} (hp : StrictMono p) (hp0 : p 0 = 0)
    (j : Fin k) {t : ℝ≥0} (h1 : p j.castSucc ≤ t) (h2 : t < p j.succ) :
    pwIdx p hp0 t = j.castSucc :=
  le_antisymm (by
    by_contra! hlt
    have hle : j.succ ≤ pwIdx p hp0 t :=
      Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hlt))
    exact absurd ((le_pwIdx_iff hp hp0 t j.succ).mp hle) (not_le.mpr h2))
    ((le_pwIdx_iff hp hp0 t j.castSucc).mpr h1)

private lemma pwLinear_apply_Ico {k : ℕ} {p q : Fin (k + 1) → ℝ≥0} (hp : StrictMono p)
    (hq : StrictMono q) (hp0 : p 0 = 0) (j : Fin k) {t : ℝ≥0} (h1 : p j.castSucc ≤ t)
    (h2 : t < p j.succ) :
    pwLinear p q hp0 t =
        q j.castSucc + (t - p j.castSucc) * (q j.succ - q j.castSucc) /
          (p j.succ - p j.castSucc) ∧
      q j.castSucc ≤ pwLinear p q hp0 t ∧ pwLinear p q hp0 t < q j.succ := by
  have hj : pwIdx p hp0 t = j.castSucc := pwIdx_eq_of_Ico hp hp0 j h1 h2
  have hjlt : j.castSucc.1 < k := j.isLt
  have hval : pwLinear p q hp0 t =
      q j.castSucc + (t - p j.castSucc) * (q j.succ - q j.castSucc) /
        (p j.succ - p j.castSucc) := by
    dsimp only [pwLinear]; simp only [hj, hjlt, ↓reduceDIte]; rfl
  refine ⟨hval, hval ▸ le_self_add, ?_⟩
  rw [hval, ← NNReal.coe_lt_coe]
  have hp_pos : (0 : ℝ) < (p j.succ : ℝ) - p j.castSucc :=
    sub_pos.mpr (NNReal.coe_lt_coe.mpr (hp j.castSucc_lt_succ))
  have hq_pos : (0 : ℝ) < (q j.succ : ℝ) - q j.castSucc :=
    sub_pos.mpr (NNReal.coe_lt_coe.mpr (hq j.castSucc_lt_succ))
  rw [NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_sub h1,
    NNReal.coe_sub (hq j.castSucc_lt_succ).le, NNReal.coe_sub (hp j.castSucc_lt_succ).le]
  have hlt1 : ((t : ℝ) - p j.castSucc) / ((p j.succ : ℝ) - p j.castSucc) < 1 :=
    (div_lt_one hp_pos).mpr (by linarith [NNReal.coe_lt_coe.mpr h2])
  rw [div_eq_mul_inv, mul_comm ((t : ℝ) - p j.castSucc) _, mul_assoc, ← div_eq_mul_inv]
  have hmul := mul_lt_mul_of_pos_left hlt1 hq_pos
  rw [mul_one] at hmul
  linarith

private lemma pwLinear_apply_last {k : ℕ} {p q : Fin (k + 1) → ℝ≥0} (hp : StrictMono p)
    (hp0 : p 0 = 0) {t : ℝ≥0} (ht : p (Fin.last k) ≤ t) :
    pwLinear p q hp0 t = q (Fin.last k) + (t - p (Fin.last k)) ∧
      q (Fin.last k) ≤ pwLinear p q hp0 t := by
  have hj : pwIdx p hp0 t = Fin.last k :=
    le_antisymm (Fin.le_last _) ((le_pwIdx_iff hp hp0 t (Fin.last k)).mpr ht)
  have hval : pwLinear p q hp0 t = q (Fin.last k) + (t - p (Fin.last k)) := by
    dsimp only [pwLinear]; simp only [hj, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
  exact ⟨hval, hval ▸ le_self_add⟩

private lemma pwLinear_strictMono {k : ℕ} {p q : Fin (k + 1) → ℝ≥0} (hp : StrictMono p)
    (hq : StrictMono q) (hp0 : p 0 = 0) : StrictMono (pwLinear p q hp0) := by
  intro a b hab
  have ha_le := (le_pwIdx_iff hp hp0 a (pwIdx p hp0 a)).mp le_rfl
  have hb_le := (le_pwIdx_iff hp hp0 b (pwIdx p hp0 b)).mp le_rfl
  have hij : pwIdx p hp0 a ≤ pwIdx p hp0 b :=
    (le_pwIdx_iff hp hp0 b (pwIdx p hp0 a)).mpr (ha_le.trans hab.le)
  rcases eq_or_lt_of_le hij with heq | hlt
  · by_cases hja : (pwIdx p hp0 a).1 < k
    · let j : Fin k := ⟨(pwIdx p hp0 a).1, hja⟩
      have hpa : p j.castSucc ≤ a := ha_le
      have hpb : p j.castSucc ≤ b := by
        change p (pwIdx p hp0 a) ≤ b; rw [heq]; exact hb_le
      have ha2 : a < p j.succ := by
        by_contra! hle
        exact absurd ((le_pwIdx_iff hp hp0 a j.succ).mpr hle) (not_le.mpr j.castSucc_lt_succ)
      have hb2 : b < p j.succ := by
        by_contra! hle
        have := (le_pwIdx_iff hp hp0 b j.succ).mpr hle
        rw [← heq] at this; exact absurd this (not_le.mpr j.castSucc_lt_succ)
      have hA := (pwLinear_apply_Ico hp hq hp0 j hpa ha2).1
      have hB := (pwLinear_apply_Ico hp hq hp0 j hpb hb2).1
      rw [hA, hB, ← NNReal.coe_lt_coe]
      have hp_pos : (0 : ℝ) < (p j.succ : ℝ) - p j.castSucc :=
        sub_pos.mpr (NNReal.coe_lt_coe.mpr (hp j.castSucc_lt_succ))
      have hq_pos : (0 : ℝ) < (q j.succ : ℝ) - q j.castSucc :=
        sub_pos.mpr (NNReal.coe_lt_coe.mpr (hq j.castSucc_lt_succ))
      simp only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_sub hpa,
        NNReal.coe_sub hpb, NNReal.coe_sub (hq j.castSucc_lt_succ).le,
        NNReal.coe_sub (hp j.castSucc_lt_succ).le]
      have : (a : ℝ) < b := NNReal.coe_lt_coe.mpr hab
      gcongr
    · have hja' : pwIdx p hp0 a = Fin.last k := Fin.ext (by rw [Fin.val_last]; omega)
      have hpa : p (Fin.last k) ≤ a := hja' ▸ ha_le
      have hpb : p (Fin.last k) ≤ b := (heq ▸ hja') ▸ hb_le
      have hA := (pwLinear_apply_last (q := q) hp hp0 hpa).1
      have hB := (pwLinear_apply_last (q := q) hp hp0 hpb).1
      rw [hA, hB, ← NNReal.coe_lt_coe, NNReal.coe_add, NNReal.coe_add,
        NNReal.coe_sub hpa, NNReal.coe_sub hpb]
      linarith [NNReal.coe_lt_coe.mpr hab]
  · have hja : (pwIdx p hp0 a).1 < k := Nat.lt_of_lt_of_le hlt (Fin.is_le _)
    let j : Fin k := ⟨(pwIdx p hp0 a).1, hja⟩
    have ha2 : a < p j.succ := by
      by_contra! hle
      exact absurd ((le_pwIdx_iff hp hp0 a j.succ).mpr hle) (not_le.mpr j.castSucc_lt_succ)
    have hA := (pwLinear_apply_Ico hp hq hp0 j ha_le ha2).2.2
    have hj_le : j.succ ≤ pwIdx p hp0 b :=
      Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hlt))
    have hq_le : q j.succ ≤ q (pwIdx p hp0 b) := hq.monotone hj_le
    have hB : q (pwIdx p hp0 b) ≤ pwLinear p q hp0 b := by
      by_cases hjb : (pwIdx p hp0 b).1 < k
      · let j2 : Fin k := ⟨(pwIdx p hp0 b).1, hjb⟩
        have hb2 : b < p j2.succ := by
          by_contra! hle
          exact absurd ((le_pwIdx_iff hp hp0 b j2.succ).mpr hle) (not_le.mpr j2.castSucc_lt_succ)
        exact (pwLinear_apply_Ico hp hq hp0 j2 hb_le hb2).2.1
      · have hjb' : pwIdx p hp0 b = Fin.last k := Fin.ext (by rw [Fin.val_last]; omega)
        rw [hjb']; exact (pwLinear_apply_last hp hp0 (hjb' ▸ hb_le)).2
    exact hA.trans_le (hq_le.trans hB)

private lemma pwLinear_comp_eq {k : ℕ} {p q : Fin (k + 1) → ℝ≥0} (hp : StrictMono p)
    (hq : StrictMono q) (hp0 : p 0 = 0) (hq0 : q 0 = 0) (t : ℝ≥0) :
    pwLinear q p hq0 (pwLinear p q hp0 t) = t := by
  have ht_le := (le_pwIdx_iff hp hp0 t (pwIdx p hp0 t)).mp le_rfl
  by_cases hj : (pwIdx p hp0 t).1 < k
  · let j : Fin k := ⟨(pwIdx p hp0 t).1, hj⟩
    have hpt : p j.castSucc ≤ t := ht_le
    have ht2 : t < p j.succ := by
      by_contra! hle
      exact absurd ((le_pwIdx_iff hp hp0 t j.succ).mpr hle) (not_le.mpr j.castSucc_lt_succ)
    obtain ⟨hf, hf1, hf2⟩ := pwLinear_apply_Ico hp hq hp0 j hpt ht2
    have hg := (pwLinear_apply_Ico hq hp hq0 j hf1 hf2).1
    apply NNReal.coe_injective
    have hp_pos : ((p j.succ : ℝ) - p j.castSucc) ≠ 0 :=
      (sub_pos.mpr (NNReal.coe_lt_coe.mpr (hp j.castSucc_lt_succ))).ne'
    have hq_pos : ((q j.succ : ℝ) - q j.castSucc) ≠ 0 :=
      (sub_pos.mpr (NNReal.coe_lt_coe.mpr (hq j.castSucc_lt_succ))).ne'
    rw [hg, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_sub hf1,
      NNReal.coe_sub (hp j.castSucc_lt_succ).le, NNReal.coe_sub (hq j.castSucc_lt_succ).le,
      hf, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_sub hpt,
      NNReal.coe_sub (hq j.castSucc_lt_succ).le, NNReal.coe_sub (hp j.castSucc_lt_succ).le]
    field_simp [hp_pos, hq_pos]; ring
  · have hj' : pwIdx p hp0 t = Fin.last k := Fin.ext (by rw [Fin.val_last]; omega)
    have hpt : p (Fin.last k) ≤ t := hj' ▸ ht_le
    obtain ⟨hf, hf1⟩ := pwLinear_apply_last hp hp0 hpt
    have hg := (pwLinear_apply_last (q := p) hq hq0 hf1).1
    apply NNReal.coe_injective
    rw [hg, NNReal.coe_add, NNReal.coe_sub hf1, hf, NNReal.coe_add, NNReal.coe_sub hpt]
    ring

private def pwTimeChange {k : ℕ} {p q : Fin (k + 1) → ℝ≥0} (hp : StrictMono p)
    (hq : StrictMono q) (hp0 : p 0 = 0) (hq0 : q 0 = 0) :
    ProbabilityTheory.SkorokhodSpace.TimeChange :=
  RelIso.mk
    ⟨pwLinear p q hp0, pwLinear q p hq0, pwLinear_comp_eq hp hq hp0 hq0,
      pwLinear_comp_eq hq hp hq0 hp0⟩
    (pwLinear_strictMono hp hq hp0).le_iff_le

private lemma abs_pwTimeChange_sub_le {k : ℕ} {p q : Fin (k + 1) → ℝ≥0} (hp : StrictMono p)
    (hq : StrictMono q) (hp0 : p 0 = 0) (hq0 : q 0 = 0) {δ : ℝ} (_hδ : 0 ≤ δ)
    (hdiff : ∀ i : Fin (k + 1), |(q i : ℝ) - p i| ≤ δ) {t : ℝ≥0} (ht : t < p (Fin.last k)) :
    |((pwTimeChange hp hq hp0 hq0 t : ℝ≥0) : ℝ) - t| ≤ δ := by
  have hj : (pwIdx p hp0 t).1 < k := by
    by_contra! hge
    have hj' : pwIdx p hp0 t = Fin.last k := Fin.ext (by rw [Fin.val_last]; omega)
    have hle := (le_pwIdx_iff hp hp0 t (Fin.last k)).mp (hj' ▸ le_rfl)
    exact not_le.mpr ht hle
  let j : Fin k := ⟨(pwIdx p hp0 t).1, hj⟩
  have ht1 : p j.castSucc ≤ t := (le_pwIdx_iff hp hp0 t (pwIdx p hp0 t)).mp le_rfl
  have ht2 : t < p j.succ := by
    by_contra! hle
    exact absurd ((le_pwIdx_iff hp hp0 t j.succ).mpr hle) (not_le.mpr j.castSucc_lt_succ)
  have hf := (pwLinear_apply_Ico hp hq hp0 j ht1 ht2).1
  change |((pwLinear p q hp0 t : ℝ≥0) : ℝ) - t| ≤ δ
  rw [hf, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_sub ht1,
    NNReal.coe_sub (hq j.castSucc_lt_succ).le, NNReal.coe_sub (hp j.castSucc_lt_succ).le]
  let θ : ℝ := ((t : ℝ) - p j.castSucc) / ((p j.succ : ℝ) - p j.castSucc)
  have hp_pos : (0 : ℝ) < (p j.succ : ℝ) - p j.castSucc :=
    sub_pos.mpr (NNReal.coe_lt_coe.mpr (hp j.castSucc_lt_succ))
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht1)) hp_pos.le
  have hθ1 : θ ≤ 1 := (div_le_one hp_pos).mpr (by linarith [NNReal.coe_lt_coe.mpr ht2])
  have heq : (q j.castSucc : ℝ) + ((t : ℝ) - p j.castSucc) * ((q j.succ : ℝ) - q j.castSucc) /
      ((p j.succ : ℝ) - p j.castSucc) - t =
      (1 - θ) * ((q j.castSucc : ℝ) - p j.castSucc) + θ * ((q j.succ : ℝ) - p j.succ) := by
    dsimp only [θ]; field_simp [hp_pos.ne']; ring
  rw [heq]
  calc |(1 - θ) * ((q j.castSucc : ℝ) - p j.castSucc) + θ * ((q j.succ : ℝ) - p j.succ)|
      ≤ |(1 - θ) * ((q j.castSucc : ℝ) - p j.castSucc)| +
          |θ * ((q j.succ : ℝ) - p j.succ)| := abs_add_le _ _
    _ = (1 - θ) * |(q j.castSucc : ℝ) - p j.castSucc| +
          θ * |(q j.succ : ℝ) - p j.succ| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ1), abs_of_nonneg hθ0]
    _ ≤ (1 - θ) * δ + θ * δ := by
        gcongr
        · exact hdiff j.castSucc
        · exact hdiff j.succ
    _ = δ := by ring

/-- Measurable canonical lift of a càdlàg path `X · ω` into `ProbabilityTheory.SkorokhodSpace ℝ`
(equal to `0` on non-càdlàg paths). -/
def toSkorokhodPath {Ω : Type*} {N : ℕ} (X : ℝ≥0 → Ω → Fin N) (ω : Ω) :
    ProbabilityTheory.SkorokhodSpace ℝ :=
  let _ := Classical.propDecidable
  if h : IsCadlag (X · ω) then
    ⟨fun t ↦ scaledState (X t ω), h.continuous_comp continuous_of_discreteTopology⟩
  else 0

/-- Definitional expansion of `toSkorokhodPath`. -/
theorem toSkorokhodPath_def {Ω : Type*} {N : ℕ} (X : ℝ≥0 → Ω → Fin N) (ω : Ω) :
    toSkorokhodPath X ω =
      let _ := Classical.propDecidable
      if h : IsCadlag (X · ω) then
        ⟨fun t ↦ scaledState (X t ω), h.continuous_comp continuous_of_discreteTopology⟩
      else 0 := by rfl

/-- `toSkorokhodPath X` is `AEMeasurable` into `ProbabilityTheory.SkorokhodSpace ℝ` whenever
`1 ≤ N` and `X` is a Markov jump process. -/
theorem aemeasurable_toSkorokhodPath {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (hN : 1 ≤ N) {X : ℝ≥0 → Ω → Fin N} {ν : Measure (Fin N)}
    {Q : Matrix (Fin N) (Fin N) ℝ} (hX : IsMarkovJumpProcess P X ν Q) :
    AEMeasurable (toSkorokhodPath X) P := by
  let Φ (m : ℕ) (a : ℕ → ℝ) : ProbabilityTheory.SkorokhodSpace ℝ :=
    ⟨fun t ↦ a ⌊(2 : ℝ) ^ m * (t : ℝ)⌋₊, isCadlag_floor_mul a (by positivity)⟩
  have hΦ_cont (m : ℕ) : Continuous (Φ m) := by
    rw [continuous_iff_seqContinuous]; intro aₙ a ha
    refine ProbabilityTheory.SkorokhodSpace.tendsto_of_uniformOn_Iic fun T ε hε ↦ ?_
    let K : ℕ := ⌊(2 : ℝ) ^ m * (T : ℝ)⌋₊
    have hev : ∀ᶠ n in atTop, ∀ r ∈ Finset.range (K + 1), dist (aₙ n r) (a r) < ε :=
      (Filter.eventually_all_finset _).mpr fun r _ ↦
        Metric.tendsto_nhds.mp (tendsto_pi_nhds.mp ha r) ε hε
    filter_upwards [hev] with n hn t ht
    refine hn _ (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono ?_)))
    exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) (by positivity)
  let Ym (m : ℕ) (ω : Ω) : ProbabilityTheory.SkorokhodSpace ℝ :=
    Φ m fun r ↦ scaledState (X ((r : ℝ≥0) / (2 : ℝ≥0) ^ m) ω)
  have hYm_meas (m : ℕ) : AEMeasurable (Ym m) P := by
    have hcoord : Measurable (fun ω (r : ℕ) ↦ scaledState (X ((r : ℝ≥0) / (2 : ℝ≥0) ^ m) ω)) :=
      measurable_pi_iff.mpr fun r ↦ Measurable.of_discrete.comp (hX.measurable_eval _)
    exact (hΦ_cont m).measurable.comp_aemeasurable hcoord.aemeasurable
  refine aemeasurable_of_tendsto_metrizable_ae' hYm_meas ?_
  filter_upwards [ae_isCadlag_of_isMarkovJumpProcess hN hX, hX.ae_isRightConstantPath]
    with ω hcad hrc
  rw [ProbabilityTheory.SkorokhodSpace.tendsto_iff_forall_skorokhodCostAt]
  intro T ε hε
  obtain ⟨k, p, hk1, hp_strict, hp0, hpLast, hp_const⟩ := exists_const_partition_Iic hcad hrc T
  let _ : Nonempty (Fin k) := ⟨⟨0, hk1⟩⟩
  let gmin : ℝ :=
    Finset.univ.inf' Finset.univ_nonempty fun j : Fin k ↦ (p j.succ : ℝ) - p j.castSucc
  have hgmin : 0 < gmin := (Finset.lt_inf'_iff _).mpr fun j _ ↦
    sub_pos.mpr (NNReal.coe_lt_coe.mpr (hp_strict j.castSucc_lt_succ))
  have htend : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ m) atTop (𝓝 0) := by
    simpa only [one_div, inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)
  filter_upwards [htend.eventually (gt_mem_nhds (lt_min hgmin (half_pos hε)))] with m hm
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  let q : Fin (k + 1) → ℝ≥0 := fun i ↦
    (⌈(2 : ℝ) ^ m * (p i : ℝ)⌉₊ : ℝ≥0) / (2 : ℝ≥0) ^ m
  have hq_diff (i : Fin (k + 1)) : (p i : ℝ) ≤ q i ∧ (q i : ℝ) < p i + 1 / (2 : ℝ) ^ m := by
    have hq_coe : (q i : ℝ) = (⌈(2 : ℝ) ^ m * (p i : ℝ)⌉₊ : ℝ) / (2 : ℝ) ^ m := by
      dsimp only [q]; push_cast; rfl
    rw [hq_coe]; refine ⟨(le_div_iff₀ h2m_pos).mpr ?_, (div_lt_iff₀ h2m_pos).mpr ?_⟩
    · rw [mul_comm]; exact Nat.le_ceil _
    · rw [add_mul, one_div, inv_mul_cancel₀ h2m_pos.ne', mul_comm (p i : ℝ) ((2 : ℝ) ^ m)]
      exact Nat.ceil_lt_add_one (a := (2 : ℝ) ^ m * (p i : ℝ)) (by positivity)
  have hq0 : q 0 = 0 := by simp [q, hp0]
  have hq_strict : StrictMono q := fun a b hab ↦ by
    have hgap : (p a : ℝ) + gmin ≤ p b := by
      have ha' : (a : ℕ) < k := Nat.lt_of_lt_of_le hab (Fin.is_le _)
      let j : Fin k := ⟨a.1, ha'⟩
      have hj1 : j.succ ≤ b :=
        Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hab))
      have hg : gmin ≤ (p j.succ : ℝ) - p a :=
        Finset.inf'_le (fun r : Fin k ↦ (p r.succ : ℝ) - p r.castSucc) (Finset.mem_univ j)
      have hb : (p j.succ : ℝ) ≤ p b := NNReal.coe_le_coe.mpr (hp_strict.monotone hj1)
      linarith
    rw [← NNReal.coe_lt_coe]
    have h1 := (hq_diff a).2
    have h2 := (hq_diff b).1
    have h3 : 1 / (2 : ℝ) ^ m < gmin := hm.trans_le (min_le_left _ _)
    linarith
  let γ := pwTimeChange hq_strict hp_strict hq0 hp0
  have hdist_le : ProbabilityTheory.SkorokhodSpace.timeDistortion γ T ≤ 1 / (2 : ℝ) ^ m := by
    refine ProbabilityTheory.SkorokhodSpace.timeDistortion_le fun t ht ↦ ?_
    have hTlt : t < q (Fin.last k) := by
      have h1 : (T : ℝ) < p (Fin.last k) := by
        have : (T : ℝ) + 1 < p (Fin.last k) := NNReal.coe_lt_coe.mpr hpLast
        linarith
      have h2 := (hq_diff (Fin.last k)).1
      rw [← NNReal.coe_lt_coe]; linarith [NNReal.coe_le_coe.mpr ht]
    refine abs_pwTimeChange_sub_le hq_strict hp_strict hq0 hp0 (by positivity) (fun i ↦ ?_) hTlt
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hq_diff i).1)]; linarith [(hq_diff i).2]
  have hsup0 : ProbabilityTheory.SkorokhodSpace.distSupAt
      (toSkorokhodPath X ω) (Ym m ω) γ T = 0 := by
    refine le_antisymm (ProbabilityTheory.SkorokhodSpace.distSupAt_le fun t ht ↦ ?_)
      (ProbabilityTheory.SkorokhodSpace.distSupAt_nonneg _ _ _ _)
    have hTlt : t < q (Fin.last k) := by
      have : (T : ℝ) + 1 < p (Fin.last k) := NNReal.coe_lt_coe.mpr hpLast
      rw [← NNReal.coe_lt_coe]; linarith [NNReal.coe_le_coe.mpr ht, (hq_diff (Fin.last k)).1]
    have hj_lt : (pwIdx q hq0 t).1 < k := by
      by_contra! hge
      have hj' : pwIdx q hq0 t = Fin.last k := Fin.ext (by rw [Fin.val_last]; omega)
      exact not_le.mpr hTlt ((le_pwIdx_iff hq_strict hq0 t (Fin.last k)).mp (hj' ▸ le_rfl))
    let j : Fin k := ⟨(pwIdx q hq0 t).1, hj_lt⟩
    have hqt1 : q j.castSucc ≤ t := (le_pwIdx_iff hq_strict hq0 t (pwIdx q hq0 t)).mp le_rfl
    have hqt2 : t < q j.succ := by
      by_contra! hle
      exact absurd ((le_pwIdx_iff hq_strict hq0 t j.succ).mpr hle) (not_le.mpr j.castSucc_lt_succ)
    have hγ_mem : γ t ∈ Set.Ico (p j.castSucc) (p j.succ) := by
      have h' := pwLinear_apply_Ico hq_strict hp_strict hq0 j hqt1 hqt2
      exact ⟨h'.2.1, h'.2.2⟩
    have hiff (i : Fin (k + 1)) : p i ≤ (⌊(2 : ℝ) ^ m * (t : ℝ)⌋₊ : ℝ≥0) / (2 : ℝ≥0) ^ m ↔
        q i ≤ t := by
      rw [← NNReal.coe_le_coe, ← NNReal.coe_le_coe]
      have hqi_coe : (q i : ℝ) = (⌈(2 : ℝ) ^ m * (p i : ℝ)⌉₊ : ℝ) / (2 : ℝ) ^ m := by
        dsimp only [q]; push_cast; rfl
      have hfl_coe : (((⌊(2 : ℝ) ^ m * (t : ℝ)⌋₊ : ℝ≥0) / (2 : ℝ≥0) ^ m : ℝ≥0) : ℝ) =
          (⌊(2 : ℝ) ^ m * (t : ℝ)⌋₊ : ℝ) / (2 : ℝ) ^ m := by push_cast; rfl
      rw [hqi_coe, hfl_coe, le_div_iff₀ h2m_pos, div_le_iff₀ h2m_pos, mul_comm (p i : ℝ),
        ← Nat.ceil_le, Nat.le_floor_iff (by positivity), mul_comm ((2 : ℝ) ^ m) (t : ℝ)]
    have hdy_mem : ((⌊(2 : ℝ) ^ m * (t : ℝ)⌋₊ : ℝ≥0) / (2 : ℝ≥0) ^ m) ∈
        Set.Ico (p j.castSucc) (p j.succ) :=
      ⟨(hiff j.castSucc).mpr hqt1, not_le.mp (fun h ↦ not_le.mpr hqt2 ((hiff j.succ).mp h))⟩
    have hX_eq : X (γ t) ω = X ((⌊(2 : ℝ) ^ m * (t : ℝ)⌋₊ : ℝ≥0) / (2 : ℝ≥0) ^ m) ω :=
      (hp_const j _ hγ_mem).trans (hp_const j _ hdy_mem).symm
    have hY_eq : toSkorokhodPath X ω (γ t) = Ym m ω t := by
      dsimp only [toSkorokhodPath, Ym, Φ]; simp only [hcad, ↓reduceDIte]
      exact congrArg scaledState hX_eq
    rw [hY_eq, dist_self]
  refine ⟨γ, max_lt (hdist_le.trans_lt
    ((hm.trans_le (min_le_right _ _)).trans (half_lt_self hε))) (hsup0 ▸ hε)⟩

end Papers.arxiv_2212_01975

end
