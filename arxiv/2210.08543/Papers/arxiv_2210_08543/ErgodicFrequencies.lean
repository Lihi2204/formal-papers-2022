module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. M. Vershik, "One-dimensional central measures on numberings of ordered sets",
arXiv:2210.08543 (v1), https://arxiv.org/abs/2210.08543. Original paper copyright (c) 2022
A. M. Vershik, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2210_08543.LatticeWordLowerBound
public import Papers.arxiv_2210_08543.HypergeometricTailBound
public import Papers.arxiv_2210_08543.PrefixChebyshevBound

import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Probability.DeFinetti.EmpiricalMeasure

/-!
# Tail-Ergodic Empirical Frequencies (`arXiv:2210.08543`)

Lean 4 formalization of the derivation of almost-sure empirical frequencies (`HasEmpiricalFreqs`)
from centrality and tail ergodicity (`IsTailErgodic`) in A. M. Vershik, *One-dimensional central
measures on numberings of ordered sets* (`arXiv:2210.08543v1`,
`main.tex`, Section 2, line 156, before `\end{document}`), under
standard Lean axioms.

## Main declarations
- **Section 1 (Tail-ergodic `liminf`/`limsup` empirical frequencies)**:
  `measurable_liminf_prefixCount_div`, `measurable_limsup_prefixCount_div`,
  `exists_ae_liminf_limsup_prefixCount_div_eq_const`, `hasEmpiricalFreqs_of_ae_liminf_eq_limsup`.
- **Section 2 (Ergodic `IsSeqCentral` empirical frequencies)**:
  `exists_hasEmpiricalFreqs_of_isSeqCentral_isTailErgodic`.
- **Section 3 (Universal a.s. convergence and ergodic `IsOffsetLatticeCentral` /
  `IsLatticeCentral` empirical frequencies)**:
  `ae_exists_tendsto_prefixCount_div_of_isOffsetLatticeCentral`, `empiricalFreq`,
  `empiricalFreq_eq_of_hasEmpiricalFreqs`,
  `hasEmpiricalFreqs_empiricalFreq_of_isOffsetLatticeCentral_isTailErgodic`,
  `exists_hasEmpiricalFreqs_of_isOffsetLatticeCentral_isTailErgodic`,
  `hasEmpiricalFreqs_empiricalFreq_of_isLatticeCentral_isTailErgodic`,
  `exists_hasEmpiricalFreqs_of_isLatticeCentral_isTailErgodic`,
  `isProbabilityVector_empiricalFreq_of_isOffsetLatticeCentral`,
  `isProbabilityVector_empiricalFreq_of_isLatticeCentral`,
  `le_of_lt_empiricalFreq_of_isOffsetLatticeCentral`.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_08543

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal Topology

/-! ### 1. Tail-ergodic `liminf`/`limsup` empirical frequencies -/

section TailErgodicLiminfLimsup

private theorem prefixCount_add_eq {P : Type*} (x : ℕ → P) (k m : ℕ) (p : P) :
    prefixCount x (k + m) p = prefixCount x k p + prefixCount (shiftTail k x) m p := by
  classical
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, prefixCount_succ, ih, prefixCount_succ, shiftTail_apply, Nat.add_assoc]

private theorem prefixCount_div_nonneg {P : Type*} (x : ℕ → P) (n : ℕ) (p : P) :
    (0 : ℝ) ≤ (prefixCount x n p : ℝ) / n :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem prefixCount_div_le_one {P : Type*} (x : ℕ → P) (n : ℕ) (p : P) :
    (prefixCount x n p : ℝ) / n ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact (div_le_one hn_pos).mpr (Nat.cast_le.mpr (prefixCount_le x n p))

private theorem isBoundedUnder_le_prefixCount_div {P : Type*} (x : ℕ → P) (p : P) :
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ (prefixCount x n p : ℝ) / n) :=
  ⟨1, Filter.eventually_map.mpr
    (Filter.Eventually.of_forall fun n : ℕ ↦ prefixCount_div_le_one x n p)⟩

private theorem isBoundedUnder_ge_prefixCount_div {P : Type*} (x : ℕ → P) (p : P) :
    IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ (prefixCount x n p : ℝ) / n) :=
  ⟨0, Filter.eventually_map.mpr
    (Filter.Eventually.of_forall fun n : ℕ ↦ prefixCount_div_nonneg x n p)⟩

private theorem isBoundedUnder_le_add_const {b : ℕ → ℝ}
    (hb : IsBoundedUnder (· ≤ ·) atTop b) (ε : ℝ) :
    IsBoundedUnder (· ≤ ·) atTop (fun m ↦ b m + ε) := by
  rcases hb with ⟨M, hM⟩
  refine ⟨M + ε, Filter.eventually_map.mpr ?_⟩
  rw [Filter.eventually_map] at hM
  exact hM.mono fun m hm ↦ by dsimp at hm ⊢; linarith

private theorem isBoundedUnder_ge_add_const {b : ℕ → ℝ}
    (hb : IsBoundedUnder (· ≥ ·) atTop b) (ε : ℝ) :
    IsBoundedUnder (· ≥ ·) atTop (fun m ↦ b m + ε) := by
  rcases hb with ⟨M, hM⟩
  refine ⟨M + ε, Filter.eventually_map.mpr ?_⟩
  rw [Filter.eventually_map] at hM
  exact hM.mono fun m hm ↦ by dsimp at hm ⊢; linarith

private theorem tendsto_prefixCount_add_sub {P : Type*} (x : ℕ → P) (k : ℕ) (p : P) :
    Tendsto
      (fun m : ℕ ↦
        (prefixCount x (k + m) p : ℝ) / ((k + m : ℕ) : ℝ) -
          (prefixCount (shiftTail k x) m p : ℝ) / (m : ℝ))
      atTop (𝓝 0) := by
  let C : ℝ := (prefixCount x k p : ℝ) + (k : ℝ)
  have hbound : ∀ m : ℕ, 1 ≤ m →
      ‖(prefixCount x (k + m) p : ℝ) / ((k + m : ℕ) : ℝ) -
        (prefixCount (shiftTail k x) m p : ℝ) / (m : ℝ)‖ ≤ C / (m : ℝ) := by
    intro m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hkm_pos : (0 : ℝ) < (k : ℝ) + (m : ℝ) := by positivity
    rw [Real.norm_eq_abs, prefixCount_add_eq x k m p, Nat.cast_add, Nat.cast_add]
    have hdiff :
        ((prefixCount x k p : ℝ) + (prefixCount (shiftTail k x) m p : ℝ)) / ((k : ℝ) + (m : ℝ)) -
          (prefixCount (shiftTail k x) m p : ℝ) / (m : ℝ) =
        ((prefixCount x k p : ℝ) -
          (k : ℝ) * ((prefixCount (shiftTail k x) m p : ℝ) / (m : ℝ))) / ((k : ℝ) + (m : ℝ)) := by
      field_simp; ring
    rw [hdiff, abs_div, abs_of_pos hkm_pos]
    have hu_le : (prefixCount (shiftTail k x) m p : ℝ) / (m : ℝ) ≤ 1 :=
      prefixCount_div_le_one (shiftTail k x) m p
    have hu_nn : 0 ≤ (prefixCount (shiftTail k x) m p : ℝ) / (m : ℝ) :=
      prefixCount_div_nonneg (shiftTail k x) m p
    have hnum :
        |(prefixCount x k p : ℝ) -
          (k : ℝ) * ((prefixCount (shiftTail k x) m p : ℝ) / (m : ℝ))| ≤ C := by
      rw [abs_le]
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hck_nn : (0 : ℝ) ≤ (prefixCount x k p : ℝ) := Nat.cast_nonneg _
      constructor <;> dsimp [C] <;> nlinarith
    exact (div_le_div_of_nonneg_right hnum hkm_pos.le).trans
      (div_le_div_of_nonneg_left (by positivity) hm_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  refine squeeze_zero_norm' (a := fun m : ℕ ↦ C / (m : ℝ)) ?_
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 1] with m hm
  exact hbound m hm

private theorem liminf_add_const_le {b : ℕ → ℝ}
    (hb_le : IsBoundedUnder (· ≤ ·) atTop b) (hb_ge : IsBoundedUnder (· ≥ ·) atTop b) (ε : ℝ) :
    Filter.liminf (fun m ↦ b m + ε) atTop ≤ Filter.liminf b atTop + ε := by
  have hbe_ge := isBoundedUnder_ge_add_const hb_ge ε
  refine Filter.liminf_le_of_le hbe_ge fun y hy ↦ ?_
  have hy' : ∀ᶠ m in atTop, y - ε ≤ b m := hy.mono fun m hm ↦ by linarith
  have hle : y - ε ≤ Filter.liminf b atTop :=
    Filter.le_liminf_of_le hb_le.isCoboundedUnder_ge hy'
  linarith

private theorem limsup_add_const_le {b : ℕ → ℝ}
    (hb_le : IsBoundedUnder (· ≤ ·) atTop b) (hb_ge : IsBoundedUnder (· ≥ ·) atTop b) (ε : ℝ) :
    Filter.limsup (fun m ↦ b m + ε) atTop ≤ Filter.limsup b atTop + ε := by
  have hbe_ge := isBoundedUnder_ge_add_const hb_ge ε
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hlt : Filter.limsup b atTop < Filter.limsup b atTop + δ := by linarith
  have hev : ∀ᶠ m in atTop, b m < Filter.limsup b atTop + δ :=
    Filter.eventually_lt_of_limsup_lt hlt hb_le
  have h1 : Filter.limsup (fun m ↦ b m + ε) atTop ≤ Filter.limsup b atTop + δ + ε :=
    Filter.limsup_le_of_le hbe_ge.isCoboundedUnder_le (hev.mono fun m hm ↦ by linarith)
  rwa [add_right_comm] at h1

private theorem liminf_eq_of_tendsto_sub_zero {u v : ℕ → ℝ}
    (hu_le : IsBoundedUnder (· ≤ ·) atTop u) (hu_ge : IsBoundedUnder (· ≥ ·) atTop u)
    (hv_le : IsBoundedUnder (· ≤ ·) atTop v) (hv_ge : IsBoundedUnder (· ≥ ·) atTop v)
    (hsub : Tendsto (fun m ↦ v m - u m) atTop (𝓝 0)) :
    Filter.liminf v atTop = Filter.liminf u atTop := by
  have hle_of_eps : ∀ {a b : ℕ → ℝ},
      IsBoundedUnder (· ≤ ·) atTop a → IsBoundedUnder (· ≥ ·) atTop a →
      IsBoundedUnder (· ≤ ·) atTop b → IsBoundedUnder (· ≥ ·) atTop b →
      Tendsto (fun m ↦ a m - b m) atTop (𝓝 0) →
      Filter.liminf a atTop ≤ Filter.liminf b atTop := by
    intro a b ha_le ha_ge hb_le hb_ge hab
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev : ∀ᶠ m in atTop, a m ≤ b m + ε := by
      filter_upwards [(Metric.tendsto_nhds.mp hab ε hε)] with m hm
      rw [Real.dist_eq, sub_zero] at hm
      linarith [(abs_lt.mp hm).2]
    have h1 :=
      Filter.liminf_le_liminf hev ha_ge (isBoundedUnder_le_add_const hb_le ε).isCoboundedUnder_ge
    exact h1.trans (liminf_add_const_le hb_le hb_ge ε)
  refine le_antisymm (hle_of_eps hv_le hv_ge hu_le hu_ge hsub)
    (hle_of_eps hu_le hu_ge hv_le hv_ge ?_)
  simpa using hsub.neg

private theorem limsup_eq_of_tendsto_sub_zero {u v : ℕ → ℝ}
    (hu_le : IsBoundedUnder (· ≤ ·) atTop u) (hu_ge : IsBoundedUnder (· ≥ ·) atTop u)
    (hv_le : IsBoundedUnder (· ≤ ·) atTop v) (hv_ge : IsBoundedUnder (· ≥ ·) atTop v)
    (hsub : Tendsto (fun m ↦ v m - u m) atTop (𝓝 0)) :
    Filter.limsup v atTop = Filter.limsup u atTop := by
  have hle_of_eps : ∀ {a b : ℕ → ℝ},
      IsBoundedUnder (· ≤ ·) atTop a → IsBoundedUnder (· ≥ ·) atTop a →
      IsBoundedUnder (· ≤ ·) atTop b → IsBoundedUnder (· ≥ ·) atTop b →
      Tendsto (fun m ↦ a m - b m) atTop (𝓝 0) →
      Filter.limsup a atTop ≤ Filter.limsup b atTop := by
    intro a b ha_le ha_ge hb_le hb_ge hab
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev : ∀ᶠ m in atTop, a m ≤ b m + ε := by
      filter_upwards [(Metric.tendsto_nhds.mp hab ε hε)] with m hm
      rw [Real.dist_eq, sub_zero] at hm
      linarith [(abs_lt.mp hm).2]
    have h1 :=
      Filter.limsup_le_limsup hev ha_ge.isCoboundedUnder_le (isBoundedUnder_le_add_const hb_le ε)
    exact h1.trans (limsup_add_const_le hb_le hb_ge ε)
  refine le_antisymm (hle_of_eps hv_le hv_ge hu_le hu_ge hsub)
    (hle_of_eps hu_le hu_ge hv_le hv_ge ?_)
  simpa using hsub.neg

private theorem liminf_prefixCount_div_shiftTail {P : Type*} (x : ℕ → P) (k : ℕ) (p : P) :
    Filter.liminf (fun n : ℕ ↦ (prefixCount x n p : ℝ) / n) atTop =
      Filter.liminf (fun m : ℕ ↦ (prefixCount (shiftTail k x) m p : ℝ) / m) atTop := by
  have hshift :
      Filter.liminf (fun n : ℕ ↦ (prefixCount x n p : ℝ) / n) atTop =
        Filter.liminf (fun m : ℕ ↦ (prefixCount x (k + m) p : ℝ) / ((k + m : ℕ) : ℝ)) atTop := by
    simpa only [Nat.add_comm] using
      (Filter.liminf_nat_add (fun n : ℕ ↦ (prefixCount x n p : ℝ) / n) k).symm
  rw [hshift]
  refine liminf_eq_of_tendsto_sub_zero
    (isBoundedUnder_le_prefixCount_div (shiftTail k x) p)
    (isBoundedUnder_ge_prefixCount_div (shiftTail k x) p)
    ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun m : ℕ ↦
      prefixCount_div_le_one x (k + m) p)⟩
    ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun m : ℕ ↦
      prefixCount_div_nonneg x (k + m) p)⟩
    (tendsto_prefixCount_add_sub x k p)

private theorem limsup_prefixCount_div_shiftTail {P : Type*} (x : ℕ → P) (k : ℕ) (p : P) :
    Filter.limsup (fun n : ℕ ↦ (prefixCount x n p : ℝ) / n) atTop =
      Filter.limsup (fun m : ℕ ↦ (prefixCount (shiftTail k x) m p : ℝ) / m) atTop := by
  have hshift :
      Filter.limsup (fun n : ℕ ↦ (prefixCount x n p : ℝ) / n) atTop =
        Filter.limsup (fun m : ℕ ↦ (prefixCount x (k + m) p : ℝ) / ((k + m : ℕ) : ℝ)) atTop := by
    simpa only [Nat.add_comm] using
      (Filter.limsup_nat_add (fun n : ℕ ↦ (prefixCount x n p : ℝ) / n) k).symm
  rw [hshift]
  refine limsup_eq_of_tendsto_sub_zero
    (isBoundedUnder_le_prefixCount_div (shiftTail k x) p)
    (isBoundedUnder_ge_prefixCount_div (shiftTail k x) p)
    ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun m : ℕ ↦
      prefixCount_div_le_one x (k + m) p)⟩
    ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun m : ℕ ↦
      prefixCount_div_nonneg x (k + m) p)⟩
    (tendsto_prefixCount_add_sub x k p)

private theorem measurable_liminf_prefixCount_div_ambient {P : Type*} [MeasurableSpace P]
    [MeasurableSingletonClass P] (p : P) :
    Measurable
      (fun x : ℕ → P ↦ Filter.liminf (fun n : ℕ ↦ (prefixCount x n p : ℝ) / n) atTop) := by
  refine Measurable.liminf fun n ↦ ?_
  have hcnt : Measurable fun x : ℕ → P ↦ (prefixCount x n p : ℝ) :=
    (measurable_from_top (α := ℕ) (β := ℝ)).comp (measurable_prefixCount' n p)
  exact hcnt.div_const _

private theorem measurable_limsup_prefixCount_div_ambient {P : Type*} [MeasurableSpace P]
    [MeasurableSingletonClass P] (p : P) :
    Measurable
      (fun x : ℕ → P ↦ Filter.limsup (fun n : ℕ ↦ (prefixCount x n p : ℝ) / n) atTop) := by
  refine Measurable.limsup fun n ↦ ?_
  have hcnt : Measurable fun x : ℕ → P ↦ (prefixCount x n p : ℝ) :=
    (measurable_from_top (α := ℕ) (β := ℝ)).comp (measurable_prefixCount' n p)
  exact hcnt.div_const _

/-- For every `p : P`, the `liminf` of the empirical frequencies `(prefixCount x n p : ℝ) / n` is
measurable with respect to the tail σ-algebra `tailSigma P`. -/
theorem measurable_liminf_prefixCount_div {P : Type*} [MeasurableSpace P]
    [MeasurableSingletonClass P] (p : P) :
    Measurable[tailSigma P]
      (fun x : ℕ → P ↦ Filter.liminf (fun n : ℕ ↦ (prefixCount x n p : ℝ) / n) atTop) := by
  let f : (ℕ → P) → ℝ :=
    fun x ↦ Filter.liminf (fun n : ℕ ↦ (prefixCount x n p : ℝ) / n) atTop
  intro s hs
  rw [tailSigma_def, MeasurableSpace.measurableSet_iInf]
  intro k
  refine ⟨f ⁻¹' s, measurable_liminf_prefixCount_div_ambient p hs, ?_⟩
  ext x
  simp only [Set.mem_preimage, f, liminf_prefixCount_div_shiftTail x k p]

/-- For every `p : P`, the `limsup` of the empirical frequencies `(prefixCount x n p : ℝ) / n` is
measurable with respect to the tail σ-algebra `tailSigma P`. -/
theorem measurable_limsup_prefixCount_div {P : Type*} [MeasurableSpace P]
    [MeasurableSingletonClass P] (p : P) :
    Measurable[tailSigma P]
      (fun x : ℕ → P ↦ Filter.limsup (fun n : ℕ ↦ (prefixCount x n p : ℝ) / n) atTop) := by
  let g : (ℕ → P) → ℝ :=
    fun x ↦ Filter.limsup (fun n : ℕ ↦ (prefixCount x n p : ℝ) / n) atTop
  intro s hs
  rw [tailSigma_def, MeasurableSpace.measurableSet_iInf]
  intro k
  refine ⟨g ⁻¹' s, measurable_limsup_prefixCount_div_ambient p hs, ?_⟩
  ext x
  simp only [Set.mem_preimage, g, limsup_prefixCount_div_shiftTail x k p]

private theorem exists_ae_eq_const_of_tailMeasurable_Icc {P : Type*} [MeasurableSpace P]
    {μ : Measure (ℕ → P)} [IsProbabilityMeasure μ] (herg : IsTailErgodic μ)
    {f : (ℕ → P) → ℝ} (hf_tail : Measurable[tailSigma P] f)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_le_one : ∀ x, f x ≤ 1) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ ∀ᵐ x ∂μ, f x = c := by
  let S : Set ℝ := { r : ℝ | μ { x | r ≤ f x } = 1 }
  have h0_mem : (0 : ℝ) ∈ S := by
    have huniv : { x : ℕ → P | (0 : ℝ) ≤ f x } = Set.univ := by
      ext x; simp [hf_nonneg x]
    simp [S, huniv]
  have hS_ne : S.Nonempty := ⟨0, h0_mem⟩
  have hS_bdd : BddAbove S := by
    refine ⟨1, fun r hr ↦ ?_⟩
    by_contra! hgt
    have hemp : { x : ℕ → P | r ≤ f x } = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact (hf_le_one x).trans_lt hgt
    have hzero : μ { x | r ≤ f x } = 0 := by rw [hemp, measure_empty]
    exact zero_ne_one (hzero.symm.trans hr)
  let c : ℝ := sSup S
  have hc0 : 0 ≤ c := le_csSup hS_bdd h0_mem
  have hc1 : c ≤ 1 := csSup_le hS_ne fun r hr ↦ by
    by_contra! hgt
    have hemp : { x : ℕ → P | r ≤ f x } = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact (hf_le_one x).trans_lt hgt
    exact zero_ne_one ((by rw [hemp, measure_empty] : μ { x | r ≤ f x } = 0).symm.trans hr)
  have h_ge_ae : ∀ k : ℕ, ∀ᵐ x ∂μ, c - 1 / ((k : ℝ) + 1) ≤ f x := by
    intro k
    let r_k : ℝ := c - 1 / ((k : ℝ) + 1)
    have hlt : r_k < c := by
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      dsimp [r_k]; linarith
    obtain ⟨r', hr'S, hr'_gt⟩ := exists_lt_of_lt_csSup hS_ne hlt
    have hsub : { x : ℕ → P | r' ≤ f x } ⊆ { x : ℕ → P | r_k ≤ f x } :=
      fun x hx ↦ hr'_gt.le.trans hx
    have hmeas_k : MeasurableSet (f ⁻¹' Set.Ici r_k) := by
      have h0 : MeasurableSet[MeasurableSpace.comap (shiftTail 0) inferInstance]
          (f ⁻¹' Set.Ici r_k) := by
        rw [tailSigma_def] at hf_tail
        exact (iInf_le (fun n ↦ MeasurableSpace.comap (shiftTail n) inferInstance) 0) _
          (hf_tail (measurableSet_Ici : MeasurableSet (Set.Ici r_k)))
      exact (measurable_shiftTail 0).comap_le _ h0
    rw [ae_iff]
    have hfull : μ (f ⁻¹' Set.Ici r_k) = 1 :=
      le_antisymm prob_le_one (hr'S ▸ measure_mono hsub)
    have hadd := measure_add_measure_compl (μ := μ) hmeas_k
    rw [hfull, measure_univ] at hadd
    have hcompl_zero : μ (f ⁻¹' Set.Ici r_k)ᶜ = 0 := by
      have htr := congrArg ENNReal.toReal hadd
      rw [ENNReal.toReal_add ENNReal.one_ne_top (measure_ne_top μ _), ENNReal.toReal_one] at htr
      have hz : (μ (f ⁻¹' Set.Ici r_k)ᶜ).toReal = 0 := by linarith
      exact (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm.trans (by rw [hz,
        ENNReal.ofReal_zero])
    exact hcompl_zero
  have h_lt_ae : ∀ k : ℕ, ∀ᵐ x ∂μ, f x < c + 1 / ((k : ℝ) + 1) := by
    intro k
    let s : ℝ := c + 1 / ((k : ℝ) + 1)
    have hs_gt : c < s := by
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      dsimp [s]; linarith
    have hs_not : s ∉ S := fun hsS ↦ not_le_of_gt hs_gt (le_csSup hS_bdd hsS)
    have hs_tail : MeasurableSet[tailSigma P] { x : ℕ → P | s ≤ f x } :=
      hf_tail (measurableSet_Ici : MeasurableSet (Set.Ici s))
    have hs_zero : μ { x : ℕ → P | s ≤ f x } = 0 :=
      ((isTailErgodic_iff μ).mp herg { x : ℕ → P | s ≤ f x } hs_tail).resolve_right hs_not
    rw [ae_iff]
    simpa [s, not_lt] using hs_zero
  refine ⟨c, hc0, hc1, ?_⟩
  filter_upwards [ae_all_iff.mpr h_ge_ae, ae_all_iff.mpr h_lt_ae] with x hx_ge hx_lt
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h1 : 1 / ((k : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ hk_pos]
      have h1' : 1 < ε * (k : ℝ) := (div_lt_iff₀' hε).mp hk
      nlinarith
    linarith [hx_lt k]
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h1 : 1 / ((k : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ hk_pos]
      have h1' : 1 < ε * (k : ℝ) := (div_lt_iff₀' hε).mp hk
      nlinarith
    linarith [hx_ge k]

/-- Under any tail-ergodic probability measure `μ`, the `liminf` and `limsup` of
`(prefixCount x n p : ℝ) / n` are `μ`-almost surely equal to constants `0 ≤ a ≤ b ≤ 1`. -/
theorem exists_ae_liminf_limsup_prefixCount_div_eq_const {P : Type*} [MeasurableSpace P]
    [MeasurableSingletonClass P] {μ : Measure (ℕ → P)} [IsProbabilityMeasure μ]
    (herg : IsTailErgodic μ) (p : P) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧
      (∀ᵐ x ∂μ,
        Filter.liminf (fun n : ℕ ↦ (prefixCount x n p : ℝ) / n) atTop = a) ∧
      (∀ᵐ x ∂μ,
        Filter.limsup (fun n : ℕ ↦ (prefixCount x n p : ℝ) / n) atTop = b) := by
  let f : (ℕ → P) → ℝ :=
    fun x ↦ Filter.liminf (fun n : ℕ ↦ (prefixCount x n p : ℝ) / n) atTop
  let g : (ℕ → P) → ℝ :=
    fun x ↦ Filter.limsup (fun n : ℕ ↦ (prefixCount x n p : ℝ) / n) atTop
  have hf_le_g : ∀ x : ℕ → P, f x ≤ g x := fun x ↦
    Filter.liminf_le_limsup (isBoundedUnder_le_prefixCount_div x p)
      (isBoundedUnder_ge_prefixCount_div x p)
  have hf_nonneg : ∀ x : ℕ → P, 0 ≤ f x := fun x ↦
    Filter.le_liminf_of_le (isBoundedUnder_le_prefixCount_div x p).isCoboundedUnder_ge
      (Filter.Eventually.of_forall fun n : ℕ ↦ prefixCount_div_nonneg x n p)
  have hg_le_one : ∀ x : ℕ → P, g x ≤ 1 := fun x ↦
    Filter.limsup_le_of_le (isBoundedUnder_ge_prefixCount_div x p).isCoboundedUnder_le
      (Filter.Eventually.of_forall fun n : ℕ ↦ prefixCount_div_le_one x n p)
  obtain ⟨a, ha0, _, ha_ae⟩ :=
    exists_ae_eq_const_of_tailMeasurable_Icc herg (measurable_liminf_prefixCount_div p)
      hf_nonneg fun x ↦ (hf_le_g x).trans (hg_le_one x)
  obtain ⟨b, _, hb1, hb_ae⟩ :=
    exists_ae_eq_const_of_tailMeasurable_Icc herg (measurable_limsup_prefixCount_div p)
      (fun x ↦ (hf_nonneg x).trans (hf_le_g x)) hg_le_one
  obtain ⟨x₀, hxa, hxb⟩ := (ha_ae.and hb_ae).exists
  exact ⟨a, b, ha0, hxa ▸ hxb ▸ hf_le_g x₀, hb1, ha_ae, hb_ae⟩

/-- If for every `p : P` the `liminf` and `limsup` of `(prefixCount x n p : ℝ) / n` both equal
`Λ p` `μ`-almost surely, then `HasEmpiricalFreqs μ Λ`. -/
theorem hasEmpiricalFreqs_of_ae_liminf_eq_limsup {P : Type*} [MeasurableSpace P]
    {μ : Measure (ℕ → P)} {Λ : P → ℝ}
    (hinf : ∀ p : P, ∀ᵐ x ∂μ,
      Filter.liminf (fun n : ℕ ↦ (prefixCount x n p : ℝ) / n) atTop = Λ p)
    (hsup : ∀ p : P, ∀ᵐ x ∂μ,
      Filter.limsup (fun n : ℕ ↦ (prefixCount x n p : ℝ) / n) atTop = Λ p) :
    HasEmpiricalFreqs μ Λ := by
  rw [hasEmpiricalFreqs_iff]
  intro p
  filter_upwards [hinf p, hsup p] with x h1 h2
  have := isBoundedUnder_le_prefixCount_div x p
  have := isBoundedUnder_ge_prefixCount_div x p
  exact tendsto_of_liminf_eq_limsup h1 h2

end TailErgodicLiminfLimsup

/-! ### 2. Empirical frequencies for ergodic `IsSeqCentral` measures -/

section SeqCentralEmpiricalFreqs

/-- Every tail-ergodic `IsSeqCentral` probability measure on a countable discrete space admits
almost-sure empirical frequencies `Λ`. -/
theorem exists_hasEmpiricalFreqs_of_isSeqCentral_isTailErgodic {P : Type*}
    [Countable P] [MeasurableSpace P] [DiscreteMeasurableSpace P]
    {μ : Measure (ℕ → P)} [IsProbabilityMeasure μ]
    (hcent : IsSeqCentral μ) (herg : IsTailErgodic μ) :
    ∃ Λ : P → ℝ, HasEmpiricalFreqs μ Λ := by
  obtain ⟨Q, rfl⟩ := isSeqCentral_and_isTailErgodic_iff_infinitePi.mp ⟨hcent, herg⟩
  exact ⟨fun a ↦ (Q : Measure P).real {a}, hasEmpiricalFreqs_infinitePi Q⟩

end SeqCentralEmpiricalFreqs

/-! ### 3. Universal a.s. convergence and ergodic offset/standard lattice empirical frequencies -/

section OffsetLatticeEmpiricalFreqs

private theorem isOffsetLatticePrefix_of_mem_offsetLatticeSequences {P : Type*} [PartialOrder P]
    {k₀ : P → ℕ} {x : ℕ → P} (hx : x ∈ offsetLatticeSequences P k₀) (N : ℕ) :
    IsOffsetLatticePrefix k₀ (fun i : Fin N ↦ x i) := by
  classical
  rw [isOffsetLatticePrefix_iff]
  intro a b hba k hk
  have hx' := (isOffsetLatticeSeq_iff k₀ x).mp (mem_offsetLatticeSequences.mp hx) hba k
  have hcnt : ∀ q : P,
      prefixCount x k q =
        (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < k ∧ x i = q).card := fun q ↦ by
    rw [prefixCount_def]
    exact Finset.card_bij
      (fun j hj ↦ ⟨j, lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) hk⟩)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_range.mp (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ congrArg Fin.val h)
      (fun i hi ↦ ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Finset.mem_filter.mp hi).2.1,
        (Finset.mem_filter.mp hi).2.2⟩, Fin.eta _ _⟩)
  rwa [← hcnt b, ← hcnt a]

private theorem prefixCount_eq_castLE_card {P : Type*} [DecidableEq P] {m N : ℕ} (hmN : m ≤ N)
    (x : ℕ → P) (p : P) :
    prefixCount x m p =
      (Finset.univ.filter fun i : Fin m ↦ x (Fin.castLE hmN i) = p).card := by
  rw [prefixCount_def]
  exact Finset.card_bij
    (fun j hj ↦ ⟨j, Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩)
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ _ _ h ↦ congrArg Fin.val h)
    (fun i hi ↦ ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt,
      (Finset.mem_filter.mp hi).2⟩, Fin.eta _ _⟩)

private theorem measure_prefixCount_sub_gt_le {P : Type*} [PartialOrder P] [Fintype P]
    [MeasurableSpace P] [DiscreteMeasurableSpace P]
    {k₀ : P → ℕ} (hk₀ : ∀ ⦃a b : P⦄, b < a → k₀ b ≤ k₀ a)
    {μ : Measure (ℕ → P)} [IsProbabilityMeasure μ]
    (hcent : IsOffsetLatticeCentral P k₀ μ) (p : P)
    {m N : ℕ} (hm16 : 16 ≤ m) (hN_lb : 2 * m ^ 2 ≤ N) (hN_ub : N ≤ 8 * m ^ 4) :
    let r := Fintype.card P
    let D := r * r + r * (∑ q : P, k₀ q)
    let C₁ : ℝ := 4 * (9 + (r : ℝ)) ^ D
    μ { x : ℕ → P | 1 / Real.sqrt (Real.sqrt (m : ℝ)) <
        |(prefixCount x m p : ℝ) / m - (prefixCount x N p : ℝ) / N| } ≤
      ENNReal.ofReal (C₁ * ((m + 1 : ℝ) ^ (4 * D)) * Real.exp (-(Real.sqrt (m : ℝ) / 4))) := by
  classical
  intro r D C₁
  have hm : 1 ≤ m := by omega
  have hmN : m ≤ N := by nlinarith
  let ε : ℝ := 1 / Real.sqrt (Real.sqrt (m : ℝ))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm1_le : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hsqrt_ge : 1 ≤ Real.sqrt (m : ℝ) := Real.one_le_sqrt.mpr hm1_le
  have h4rt_ge : 1 ≤ Real.sqrt (Real.sqrt (m : ℝ)) := Real.one_le_sqrt.mpr hsqrt_ge
  have h4rt_pos : 0 < Real.sqrt (Real.sqrt (m : ℝ)) := lt_of_lt_of_le zero_lt_one h4rt_ge
  have hε0 : 0 < ε := one_div_pos.mpr h4rt_pos
  have hε2 : ε ≤ 2 := (one_div_le_one_div_of_le zero_lt_one h4rt_ge).trans (by norm_num)
  have hexp_arg : ε ^ 2 * (m : ℝ) = Real.sqrt (m : ℝ) := by
    dsimp [ε]
    rw [one_div, inv_pow, Real.sq_sqrt (Real.sqrt_nonneg _), inv_mul_eq_div,
      Real.div_sqrt]
  let badEvent : Set (ℕ → P) :=
    { x | ε < |(prefixCount x m p : ℝ) / m - (prefixCount x N p : ℝ) / N| }
  change μ badEvent ≤ _
  let C_all : Finset (P → ℕ) := Finset.univ.image fun w : Fin N → P ↦ wordCount w
  let C : Finset (P → ℕ) := C_all.filter fun c ↦ (goodWordsOfCount k₀ N c).Nonempty
  have hcompl : μ (offsetLatticeSequences P k₀)ᶜ = 0 := (isOffsetLatticeCentral_iff.mp hcent).1
  have hcov : badEvent ∩ offsetLatticeSequences P k₀ ⊆
      ⋃ c ∈ C, badEvent ∩ offsetLatticeSequences P k₀ ∩ countEvent N c := by
    intro x ⟨hx_bad, hx_lat⟩
    let w : Fin N → P := fun i ↦ x i
    let c : P → ℕ := wordCount w
    have hw_good : w ∈ goodWordsOfCount k₀ N c :=
      mem_goodWordsOfCount.mpr ⟨fun _ ↦ rfl,
        isOffsetLatticePrefix_of_mem_offsetLatticeSequences hx_lat N⟩
    have hcC : c ∈ C := Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩, ⟨w, hw_good⟩⟩
    have hxc : x ∈ countEvent N c := mem_countEvent.mpr fun q ↦ prefixCount_eq_wordCount x N q
    exact Set.mem_biUnion hcC ⟨⟨hx_bad, hx_lat⟩, hxc⟩
  let M_m : ℝ := C₁ * ((m + 1 : ℝ) ^ (4 * D)) * Real.exp (-(Real.sqrt (m : ℝ) / 4))
  have hM_nn : 0 ≤ M_m := by positivity
  have hpiece : ∀ c ∈ C,
      μ (badEvent ∩ offsetLatticeSequences P k₀ ∩ countEvent N c) ≤
        ENNReal.ofReal M_m * μ (countEvent N c) := by
    intro c hc
    rcases Finset.mem_filter.mp hc with ⟨hc_all, ⟨u₀, hu₀⟩⟩
    rcases Finset.mem_image.mp hc_all with ⟨w₀, _, rfl⟩
    have hsum : ∑ q : P, wordCount w₀ q = N := sum_wordCount w₀
    have hc_mono : ∀ ⦃a b : P⦄, b < a →
        k₀ b + wordCount w₀ b ≤ k₀ a + wordCount w₀ a := by
      intro a b hba
      have hpref :=
        (isOffsetLatticePrefix_iff k₀ u₀).mp (mem_goodWordsOfCount.mp hu₀).2 hba N le_rfl
      have hcnt : ∀ q : P,
          (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < N ∧ u₀ i = q).card =
            wordCount w₀ q := fun q ↦ by
        rw [← (mem_goodWordsOfCount.mp hu₀).1 q, wordCount_def, count_prefixMultiset]
        congr 1; ext i; simp
      rw [hcnt b, hcnt a] at hpref
      omega
    let badGood : Finset (Fin N → P) :=
      (goodWordsOfCount k₀ N (wordCount w₀)).filter fun v ↦
        ε < |((Finset.univ.filter fun i : Fin m ↦ v (Fin.castLE hmN i) = p).card : ℝ) / m -
          (wordCount w₀ p : ℝ) / N|
    have hsub_cyl : badEvent ∩ offsetLatticeSequences P k₀ ∩ countEvent N (wordCount w₀) ⊆
        ⋃ v ∈ badGood, prefixCyl v := by
      rintro x ⟨⟨hx_bad, hx_lat⟩, hx_cnt⟩
      let v : Fin N → P := fun i ↦ x i
      have hv_good : v ∈ goodWordsOfCount k₀ N (wordCount w₀) :=
        mem_goodWordsOfCount.mpr ⟨fun q ↦ (prefixCount_eq_wordCount x N q).symm.trans
          (mem_countEvent.mp hx_cnt q),
          isOffsetLatticePrefix_of_mem_offsetLatticeSequences hx_lat N⟩
      have hv_bad : v ∈ badGood := by
        refine Finset.mem_filter.mpr ⟨hv_good, ?_⟩
        have h1 : (Finset.univ.filter fun i : Fin m ↦ v (Fin.castLE hmN i) = p).card =
            prefixCount x m p := (prefixCount_eq_castLE_card hmN x p).symm
        have h2 : wordCount w₀ p = prefixCount x N p := (mem_countEvent.mp hx_cnt p).symm
        rw [h1, h2]
        exact hx_bad
      exact Set.mem_biUnion hv_bad (mem_prefixCyl.mpr fun _ ↦ rfl)
    have hcyl_eq : ∀ v ∈ goodWordsOfCount k₀ N (wordCount w₀),
        μ (prefixCyl v) = μ (prefixCyl u₀) := fun v hv ↦ by
      have hmult : prefixMultiset v = prefixMultiset u₀ :=
        prefixMultiset_eq_of_wordCount fun q ↦
          (mem_goodWordsOfCount.mp hv).1 q |>.trans ((mem_goodWordsOfCount.mp hu₀).1 q).symm
      simpa using (isOffsetLatticeCentral_iff.mp hcent).2 N v u₀
        (mem_goodWordsOfCount.mp hv).2 (mem_goodWordsOfCount.mp hu₀).2 hmult MeasurableSet.univ
    have hbad_meas : μ (badEvent ∩ offsetLatticeSequences P k₀ ∩ countEvent N (wordCount w₀)) ≤
        (badGood.card : ℝ≥0∞) * μ (prefixCyl u₀) := by
      refine (measure_mono hsub_cyl).trans ((measure_biUnion_finset_le badGood prefixCyl).trans ?_)
      rw [Finset.sum_congr rfl fun v hv ↦ hcyl_eq v (Finset.filter_subset _ _ hv),
        Finset.sum_const, nsmul_eq_mul]
    have hgood_meas : ((goodWordsOfCount k₀ N (wordCount w₀)).card : ℝ≥0∞) * μ (prefixCyl u₀) ≤
        μ (countEvent N (wordCount w₀)) := by
      have hsub_cnt : (⋃ v ∈ goodWordsOfCount k₀ N (wordCount w₀), prefixCyl v) ⊆
          countEvent N (wordCount w₀) := by
        intro x hx
        rcases Set.mem_iUnion₂.mp hx with ⟨v, hv, hxv⟩
        exact mem_countEvent.mpr fun q ↦
          (prefixCount_of_mem_prefixCyl hxv q).trans ((mem_goodWordsOfCount.mp hv).1 q)
      have hbi : μ (⋃ v ∈ goodWordsOfCount k₀ N (wordCount w₀), prefixCyl v) =
          ((goodWordsOfCount k₀ N (wordCount w₀)).card : ℝ≥0∞) * μ (prefixCyl u₀) := by
        rw [measure_biUnion_finset
            (prefixCyl_pairwiseDisjoint N (goodWordsOfCount k₀ N (wordCount w₀) : Set (Fin N → P)))
            fun v _ ↦ measurableSet_prefixCyl v,
          Finset.sum_congr rfl hcyl_eq, Finset.sum_const, nsmul_eq_mul]
      exact hbi ▸ measure_mono hsub_cnt
    have htail_hyp := hypergeom_wordCount_tail_le hm hN_lb (wordCount w₀) hsum p hε0 hε2
    dsimp only at htail_hyp
    have hbad_le_hyp : badGood.card ≤
        (((Finset.univ : Finset (Fin N →
          P)).filter fun v ↦ ∀ q, wordCount v q = wordCount w₀ q).filter
          fun v ↦ ε < |((Finset.univ.filter fun i : Fin m ↦ v (Fin.castLE hmN i) =
            p).card : ℝ) / m -
            (wordCount w₀ p : ℝ) / N|).card :=
      Finset.card_le_card_of_injOn (fun v ↦ v)
        (fun v hv ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (mem_goodWordsOfCount.mp (Finset.filter_subset _ _ hv)).1⟩,
            (Finset.mem_filter.mp hv).2⟩)
        (fun _ _ _ _ h ↦ h)
    have hpoly_hyp :=
      card_wordsOfCount_le_poly_mul_card_offsetLatticePrefix hk₀ (wordCount w₀) hsum hc_mono
    dsimp only at hpoly_hyp
    have hwords_card :
        ((Finset.univ : Finset (Fin N → P)).filter fun v ↦
          ∀ q, wordCount v q = wordCount w₀ q).card =
          (wordsOfCount N (wordCount w₀)).card :=
      Finset.card_bij (fun v _ ↦ v)
        (fun v hv ↦ mem_wordsOfCount.mpr (Finset.mem_filter.mp hv).2)
        (fun _ _ _ _ h ↦ h)
        (fun v hv ↦ ⟨v, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, mem_wordsOfCount.mp hv⟩, rfl⟩)
    have hgood_card :
        (let _ := Classical.decPred (@IsOffsetLatticePrefix P _ k₀ N)
        ((Finset.univ : Finset (Fin N → P)).filter fun v ↦
          IsOffsetLatticePrefix k₀ v ∧ ∀ q, wordCount v q = wordCount w₀ q).card) =
          (goodWordsOfCount k₀ N (wordCount w₀)).card := by
      let _ := Classical.decPred (@IsOffsetLatticePrefix P _ k₀ N)
      exact Finset.card_bij (fun v _ ↦ v)
        (fun v hv ↦ mem_goodWordsOfCount.mpr
          ⟨(Finset.mem_filter.mp hv).2.2, (Finset.mem_filter.mp hv).2.1⟩)
        (fun _ _ _ _ h ↦ h)
        (fun v hv ↦ ⟨v, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (mem_goodWordsOfCount.mp hv).2,
            (mem_goodWordsOfCount.mp hv).1⟩, rfl⟩)
    rw [congrArg (Nat.cast : ℕ → ℝ) hwords_card] at htail_hyp
    rw [hwords_card, congrArg (Nat.cast : ℕ → ℝ) hgood_card] at hpoly_hyp
    have hbase_le : (N + r + 1 : ℝ) ^ D ≤ (9 + (r : ℝ)) ^ D * (m + 1 : ℝ) ^ (4 * D) := by
      have hm1_pos : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hpow1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 4 := one_le_pow₀ hm1_pos
      have hN_real : (N : ℝ) ≤ 8 * ((m : ℝ) + 1) ^ 4 := by
        have h1 : (N : ℝ) ≤ 8 * (m : ℝ) ^ 4 := by exact_mod_cast hN_ub
        have h2 : (m : ℝ) ^ 4 ≤ ((m : ℝ) + 1) ^ 4 :=
          pow_le_pow_left₀ (Nat.cast_nonneg m) (by linarith) 4
        linarith
      have hr_real : (r : ℝ) ≤ (r : ℝ) * ((m : ℝ) + 1) ^ 4 :=
        le_mul_of_one_le_right (Nat.cast_nonneg r) hpow1
      have hsum_le : (N : ℝ) + (r : ℝ) + 1 ≤ (9 + (r : ℝ)) * ((m : ℝ) + 1) ^ 4 := by
        linarith
      calc (N + r + 1 : ℝ) ^ D
          ≤ ((9 + (r : ℝ)) * ((m : ℝ) + 1) ^ 4) ^ D :=
            pow_le_pow_left₀ (by positivity) hsum_le D
        _ = (9 + (r : ℝ)) ^ D * (m + 1 : ℝ) ^ (4 * D) := by
            rw [mul_pow, ← pow_mul, mul_comm 4 D]
    have hcard_real :
        (badGood.card : ℝ) ≤ M_m * ((goodWordsOfCount k₀ N (wordCount w₀)).card : ℝ) := by
      have hb1 : (badGood.card : ℝ) ≤
          4 * Real.exp (-(Real.sqrt (m : ℝ) / 4)) * ((wordsOfCount N (wordCount w₀)).card : ℝ) := by
        have hle := (Nat.cast_le (α := ℝ).mpr hbad_le_hyp).trans htail_hyp
        rwa [hexp_arg] at hle
      calc (badGood.card : ℝ)
          ≤ 4 * Real.exp (-(Real.sqrt (m : ℝ) / 4)) *
              ((wordsOfCount N (wordCount w₀)).card : ℝ) := hb1
        _ ≤ 4 * Real.exp (-(Real.sqrt (m : ℝ) / 4)) *
              (((N + r + 1 : ℝ) ^ D) *
                ((goodWordsOfCount k₀ N (wordCount w₀)).card : ℝ)) :=
            mul_le_mul_of_nonneg_left hpoly_hyp (by positivity)
        _ ≤ 4 * Real.exp (-(Real.sqrt (m : ℝ) / 4)) *
              (((9 + (r : ℝ)) ^ D * (m + 1 : ℝ) ^ (4 * D)) *
                ((goodWordsOfCount k₀ N (wordCount w₀)).card : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hbase_le (Nat.cast_nonneg _)) (by positivity)
        _ = M_m * ((goodWordsOfCount k₀ N (wordCount w₀)).card : ℝ) := by
            dsimp [M_m, C₁]; ring
    have hcard_enn :
        (badGood.card : ℝ≥0∞) ≤
          ENNReal.ofReal M_m * ((goodWordsOfCount k₀ N (wordCount w₀)).card : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul hM_nn]
      exact ENNReal.ofReal_le_ofReal hcard_real
    calc μ (badEvent ∩ offsetLatticeSequences P k₀ ∩ countEvent N (wordCount w₀))
        ≤ (badGood.card : ℝ≥0∞) * μ (prefixCyl u₀) := hbad_meas
      _ ≤ (ENNReal.ofReal M_m * ((goodWordsOfCount k₀ N (wordCount w₀)).card : ℝ≥0∞)) *
            μ (prefixCyl u₀) := mul_le_mul_of_nonneg_right hcard_enn zero_le
      _ = ENNReal.ofReal M_m *
            (((goodWordsOfCount k₀ N (wordCount w₀)).card : ℝ≥0∞) * μ (prefixCyl u₀)) := by
          ring
      _ ≤ ENNReal.ofReal M_m * μ (countEvent N (wordCount w₀)) :=
          mul_le_mul_of_nonneg_left hgood_meas zero_le
  have hdisj_C : (C : Set (P → ℕ)).PairwiseDisjoint (countEvent N) :=
    (pairwiseDisjoint_countEvent N C_all).subset (Finset.filter_subset _ _)
  calc μ badEvent
      = μ (badEvent ∩ offsetLatticeSequences P k₀) := (measure_inter_conull hcompl).symm
    _ ≤ μ (⋃ c ∈ C, badEvent ∩ offsetLatticeSequences P k₀ ∩ countEvent N c) :=
        measure_mono hcov
    _ ≤ ∑ c ∈ C, μ (badEvent ∩ offsetLatticeSequences P k₀ ∩ countEvent N c) :=
        measure_biUnion_finset_le C _
    _ ≤ ∑ c ∈ C, ENNReal.ofReal M_m * μ (countEvent N c) := Finset.sum_le_sum hpiece
    _ = ENNReal.ofReal M_m * ∑ c ∈ C, μ (countEvent N c) := (Finset.mul_sum _ _ _).symm
    _ = ENNReal.ofReal M_m * μ (⋃ c ∈ C, countEvent N c) := by
        rw [measure_biUnion_finset hdisj_C fun c _ ↦ measurableSet_countEvent N c]
    _ ≤ ENNReal.ofReal M_m * μ Set.univ :=
        mul_le_mul_of_nonneg_left (measure_mono (Set.subset_univ _)) zero_le
    _ = ENNReal.ofReal M_m := by rw [measure_univ, mul_one]

/-- **Universal a.s. convergence of empirical frequencies for offset lattice central measures**:
for any finite discrete poset `P`, monotone offset `k₀ : P → ℕ`, and `k₀`-offset lattice central
probability measure `μ` on `ℕ → P`, the relative prefix counts `(prefixCount x n p : ℝ) / n`
converge `μ`-almost surely for every `p : P`. -/
theorem ae_exists_tendsto_prefixCount_div_of_isOffsetLatticeCentral {P : Type*}
    [PartialOrder P] [Finite P] [MeasurableSpace P] [DiscreteMeasurableSpace P]
    {k₀ : P → ℕ} (hk₀ : ∀ ⦃a b : P⦄, b < a → k₀ b ≤ k₀ a)
    {μ : Measure (ℕ → P)} [IsProbabilityMeasure μ]
    (hcent : IsOffsetLatticeCentral P k₀ μ) (p : P) :
    ∀ᵐ x ∂μ, ∃ L : ℝ,
      Tendsto (fun n : ℕ ↦ (prefixCount x n p : ℝ) / n) atTop (𝓝 L) := by
  classical
  let _ := Fintype.ofFinite P
  let r := Fintype.card P
  let D := r * r + r * (∑ q : P, k₀ q)
  let C₁ : ℝ := 4 * (9 + (r : ℝ)) ^ D
  let C₂ : ℝ := 9 * C₁
  have hC₂_nn : 0 ≤ C₂ := by positivity
  let badEvent : ℕ → ℕ → Set (ℕ → P) := fun m N ↦
    { x | 1 / Real.sqrt (Real.sqrt (m : ℝ)) <
      |(prefixCount x m p : ℝ) / m - (prefixCount x N p : ℝ) / N| }
  let A : ℕ → Set (ℕ → P) := fun m ↦
    if 16 ≤ m then ⋃ N ∈ Finset.Icc (2 * m ^ 2) (8 * m ^ 4), badEvent m N else ∅
  let f : ℕ → ℝ := fun m ↦ C₂ * ((m + 1 : ℝ) ^ (4 * D + 4)) * Real.exp (-(Real.sqrt (m : ℝ) / 4))
  have hf_nn : ∀ m : ℕ, 0 ≤ f m := fun m ↦ by positivity
  have hA_le : ∀ m : ℕ, μ (A m) ≤ ENNReal.ofReal (f m) := by
    intro m
    by_cases hm16 : 16 ≤ m
    · simp only [A, hm16, ↓reduceIte]
      have hcard_Icc : ((Finset.Icc (2 * m ^ 2) (8 * m ^ 4)).card : ℝ) ≤
          9 * (m + 1 : ℝ) ^ 4 := by
        have hsub : Finset.Icc (2 * m ^ 2) (8 * m ^ 4) ⊆ Finset.range (8 * m ^ 4 + 1) :=
          fun N hN ↦ Finset.mem_range.mpr (by linarith [(Finset.mem_Icc.mp hN).2])
        have hle_nat : (Finset.Icc (2 * m ^ 2) (8 * m ^ 4)).card ≤ 8 * m ^ 4 + 1 :=
          (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
        have hle_real : ((Finset.Icc (2 * m ^ 2) (8 * m ^ 4)).card : ℝ) ≤ 8 * (m : ℝ) ^ 4 + 1 := by
          exact_mod_cast hle_nat
        have hm1_pos : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        have hpow1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 4 := one_le_pow₀ hm1_pos
        have hpow_m : (m : ℝ) ^ 4 ≤ ((m : ℝ) + 1) ^ 4 :=
          pow_le_pow_left₀ (Nat.cast_nonneg m) (by linarith) 4
        linarith
      let M_m : ℝ := C₁ * ((m + 1 : ℝ) ^ (4 * D)) * Real.exp (-(Real.sqrt (m : ℝ) / 4))
      have hM_nn : 0 ≤ M_m := by positivity
      calc μ (⋃ N ∈ Finset.Icc (2 * m ^ 2) (8 * m ^ 4), badEvent m N)
          ≤ ∑ N ∈ Finset.Icc (2 * m ^ 2) (8 * m ^ 4), μ (badEvent m N) :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ _N ∈ Finset.Icc (2 * m ^ 2) (8 * m ^ 4), ENNReal.ofReal M_m :=
            Finset.sum_le_sum fun N hN ↦
              measure_prefixCount_sub_gt_le hk₀ hcent p hm16
                (Finset.mem_Icc.mp hN).1 (Finset.mem_Icc.mp hN).2
        _ = ((Finset.Icc (2 * m ^ 2) (8 * m ^ 4)).card : ℝ≥0∞) * ENNReal.ofReal M_m := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ENNReal.ofReal (9 * (m + 1 : ℝ) ^ 4) * ENNReal.ofReal M_m := by
            rw [← ENNReal.ofReal_natCast]
            exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hcard_Icc) zero_le
        _ = ENNReal.ofReal (f m) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            dsimp [f, C₂, M_m]
            rw [pow_add]
            ring
    · simp only [A, hm16, ↓reduceIte, measure_empty]
      exact zero_le
  have hsum_f : Summable f := summable_poly_mul_exp_neg_sqrt (4 * D + 4) hC₂_nn
  have htsum_ne_top : (∑' m : ℕ, μ (A m)) ≠ ⊤ :=
    ((tsum_le_tsum hA_le).trans_eq
      (ENNReal.ofReal_tsum_of_nonneg hf_nn hsum_f).symm).trans_lt ENNReal.ofReal_lt_top |>.ne
  filter_upwards [ae_eventually_notMem htsum_ne_top] with x hx_ev
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp hx_ev
  refine exists_tendsto_of_eventually_pow_diff_le ⟨max 16 M₁, le_max_left 16 M₁, ?_⟩
  intro m hm n hn_lb hn_ub
  have hm16 : 16 ≤ m := (le_max_left 16 M₁).trans hm
  have hmM₁ : M₁ ≤ m := (le_max_right 16 M₁).trans hm
  have hx_not_mem : x ∉ A m := hM₁ m hmM₁
  simp only [A, hm16, ↓reduceIte, Set.mem_iUnion, Finset.mem_Icc, not_exists] at hx_not_mem
  exact not_lt.mp fun hlt ↦ hx_not_mem n ⟨hn_lb, hn_ub⟩ hlt

/-- Canonical empirical frequency vector of a measure `μ` on `ℕ → P` (equal to `Λ` whenever
`HasEmpiricalFreqs μ Λ` and `[IsProbabilityMeasure μ]`). -/
def empiricalFreq {P : Type*} [MeasurableSpace P] (μ : Measure (ℕ → P)) : P → ℝ :=
  let _ := Classical.propDecidable (∃ Λ : P → ℝ, HasEmpiricalFreqs μ Λ)
  if h : ∃ Λ : P → ℝ, HasEmpiricalFreqs μ Λ then h.choose else 0

/-- If `[IsProbabilityMeasure μ]` and `HasEmpiricalFreqs μ Λ`, then `empiricalFreq μ = Λ`. -/
theorem empiricalFreq_eq_of_hasEmpiricalFreqs {P : Type*} [MeasurableSpace P]
    {μ : Measure (ℕ → P)} [IsProbabilityMeasure μ] {Λ : P → ℝ}
    (hΛ : HasEmpiricalFreqs μ Λ) :
    empiricalFreq μ = Λ := by
  classical
  have hex : ∃ Λ' : P → ℝ, HasEmpiricalFreqs μ Λ' := ⟨Λ, hΛ⟩
  rw [empiricalFreq, dite_eq_left hex]
  funext p
  obtain ⟨x, hx1, hx2⟩ :=
    ((hasEmpiricalFreqs_iff μ _).mp hex.choose_spec p).and
      ((hasEmpiricalFreqs_iff μ Λ).mp hΛ p) |>.exists
  exact tendsto_nhds_unique hx1 hx2

/-- Every tail-ergodic `IsOffsetLatticeCentral` probability measure on a finite discrete poset `P`
admits almost-sure empirical frequencies equal to `empiricalFreq μ`. -/
theorem hasEmpiricalFreqs_empiricalFreq_of_isOffsetLatticeCentral_isTailErgodic {P : Type*}
    [PartialOrder P] [Finite P] [MeasurableSpace P] [DiscreteMeasurableSpace P]
    {k₀ : P → ℕ} (hk₀ : ∀ ⦃a b : P⦄, b < a → k₀ b ≤ k₀ a)
    {μ : Measure (ℕ → P)} [IsProbabilityMeasure μ]
    (hcent : IsOffsetLatticeCentral P k₀ μ) (herg : IsTailErgodic μ) :
    HasEmpiricalFreqs μ (empiricalFreq μ) := by
  classical
  have hex : ∃ Λ : P → ℝ, HasEmpiricalFreqs μ Λ := by
    have hconst : ∀ p : P, ∃ c : ℝ,
        (∀ᵐ x ∂μ, Filter.liminf (fun n : ℕ ↦ (prefixCount x n p : ℝ) / n) atTop = c) ∧
        (∀ᵐ x ∂μ, Filter.limsup (fun n : ℕ ↦ (prefixCount x n p : ℝ) / n) atTop = c) := by
      intro p
      obtain ⟨a, b, _, _, _, ha, hb⟩ := exists_ae_liminf_limsup_prefixCount_div_eq_const herg p
      obtain ⟨x, ⟨hxa, hxb⟩, L, hxL⟩ :=
        (ha.and hb).and (ae_exists_tendsto_prefixCount_div_of_isOffsetLatticeCentral hk₀ hcent p)
          |>.exists
      have hab : a = b := (hxa.symm.trans hxL.liminf_eq).trans (hxL.limsup_eq.symm.trans hxb)
      exact ⟨a, ha, hab ▸ hb⟩
    choose Λ hinf hsup using hconst
    exact ⟨Λ, hasEmpiricalFreqs_of_ae_liminf_eq_limsup hinf hsup⟩
  rw [empiricalFreq, dite_eq_left hex]
  exact hex.choose_spec

/-- Existence of almost-sure empirical frequencies `Λ` for any tail-ergodic
`IsOffsetLatticeCentral` probability measure on a finite discrete poset `P`. -/
theorem exists_hasEmpiricalFreqs_of_isOffsetLatticeCentral_isTailErgodic {P : Type*}
    [PartialOrder P] [Finite P] [MeasurableSpace P] [DiscreteMeasurableSpace P]
    {k₀ : P → ℕ} (hk₀ : ∀ ⦃a b : P⦄, b < a → k₀ b ≤ k₀ a)
    {μ : Measure (ℕ → P)} [IsProbabilityMeasure μ]
    (hcent : IsOffsetLatticeCentral P k₀ μ) (herg : IsTailErgodic μ) :
    ∃ Λ : P → ℝ, HasEmpiricalFreqs μ Λ :=
  ⟨empiricalFreq μ,
    hasEmpiricalFreqs_empiricalFreq_of_isOffsetLatticeCentral_isTailErgodic hk₀ hcent herg⟩

/-- Every tail-ergodic `IsLatticeCentral` probability measure on a finite discrete poset `P`
admits almost-sure empirical frequencies equal to `empiricalFreq μ`. -/
theorem hasEmpiricalFreqs_empiricalFreq_of_isLatticeCentral_isTailErgodic {P : Type*}
    [PartialOrder P] [Finite P] [MeasurableSpace P] [DiscreteMeasurableSpace P]
    {μ : Measure (ℕ → P)} [IsProbabilityMeasure μ]
    (hcent : IsLatticeCentral P μ) (herg : IsTailErgodic μ) :
    HasEmpiricalFreqs μ (empiricalFreq μ) :=
  hasEmpiricalFreqs_empiricalFreq_of_isOffsetLatticeCentral_isTailErgodic
    (k₀ := fun _ ↦ 0) (fun _ _ _ ↦ le_rfl)
    (isLatticeCentral_eq_offset_zero P μ ▸ hcent) herg

/-- Existence of almost-sure empirical frequencies `Λ` for any tail-ergodic `IsLatticeCentral`
probability measure on a finite discrete poset `P`. -/
theorem exists_hasEmpiricalFreqs_of_isLatticeCentral_isTailErgodic {P : Type*}
    [PartialOrder P] [Finite P] [MeasurableSpace P] [DiscreteMeasurableSpace P]
    {μ : Measure (ℕ → P)} [IsProbabilityMeasure μ]
    (hcent : IsLatticeCentral P μ) (herg : IsTailErgodic μ) :
    ∃ Λ : P → ℝ, HasEmpiricalFreqs μ Λ :=
  ⟨empiricalFreq μ, hasEmpiricalFreqs_empiricalFreq_of_isLatticeCentral_isTailErgodic hcent herg⟩

/-- For any tail-ergodic `IsOffsetLatticeCentral` probability measure `μ`, `empiricalFreq μ` is a
probability vector. -/
theorem isProbabilityVector_empiricalFreq_of_isOffsetLatticeCentral {P : Type*}
    [PartialOrder P] [Fintype P] [MeasurableSpace P] [DiscreteMeasurableSpace P]
    {k₀ : P → ℕ} (hk₀ : ∀ ⦃a b : P⦄, b < a → k₀ b ≤ k₀ a)
    {μ : Measure (ℕ → P)} [IsProbabilityMeasure μ]
    (hcent : IsOffsetLatticeCentral P k₀ μ) (herg : IsTailErgodic μ) :
    IsProbabilityVector (empiricalFreq μ) :=
  isProbabilityVector_of_hasEmpiricalFreqs
    (hasEmpiricalFreqs_empiricalFreq_of_isOffsetLatticeCentral_isTailErgodic hk₀ hcent herg)

/-- For any tail-ergodic `IsLatticeCentral` probability measure `μ`, `empiricalFreq μ` is a
probability vector. -/
theorem isProbabilityVector_empiricalFreq_of_isLatticeCentral {P : Type*}
    [PartialOrder P] [Fintype P] [MeasurableSpace P] [DiscreteMeasurableSpace P]
    {μ : Measure (ℕ → P)} [IsProbabilityMeasure μ]
    (hcent : IsLatticeCentral P μ) (herg : IsTailErgodic μ) :
    IsProbabilityVector (empiricalFreq μ) :=
  isProbabilityVector_of_hasEmpiricalFreqs
    (hasEmpiricalFreqs_empiricalFreq_of_isLatticeCentral_isTailErgodic hcent herg)

/-- For any tail-ergodic `IsOffsetLatticeCentral` probability measure `μ`, `empiricalFreq μ` is
monotone along `P` (`b < a → empiricalFreq μ b ≤ empiricalFreq μ a`). -/
theorem le_of_lt_empiricalFreq_of_isOffsetLatticeCentral {P : Type*}
    [PartialOrder P] [Finite P] [MeasurableSpace P] [DiscreteMeasurableSpace P]
    {k₀ : P → ℕ} (hk₀ : ∀ ⦃a b : P⦄, b < a → k₀ b ≤ k₀ a)
    {μ : Measure (ℕ → P)} [IsProbabilityMeasure μ]
    (hcent : IsOffsetLatticeCentral P k₀ μ) (herg : IsTailErgodic μ)
    ⦃a b : P⦄ (hba : b < a) :
    empiricalFreq μ b ≤ empiricalFreq μ a :=
  le_of_lt_of_offsetLatticeCentral_hasEmpiricalFreqs hcent
    (hasEmpiricalFreqs_empiricalFreq_of_isOffsetLatticeCentral_isTailErgodic hk₀ hcent herg) hba

end OffsetLatticeEmpiricalFreqs

end Papers.arxiv_2210_08543
