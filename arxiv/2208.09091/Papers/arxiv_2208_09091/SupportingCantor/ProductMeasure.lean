module

/- Source paper attribution (adapted work):
   Adapted from: Mumtaz Hussain, Bixuan Li, and Nikita Shulga, "A Hausdorff dimension analysis
   of sets with the product of consecutive vs single partial quotients in continued fractions",
   arXiv:2208.09091 (v1), https://arxiv.org/abs/2208.09091. Copyright (c) 2022 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization; no endorsement by the authors is implied.
-/

public import Papers.arxiv_2208_09091.CriticalExponents.Defs
public import Papers.arxiv_2208_09091.SupportingCantor.CantorSet

import Mathlib.Probability.ProductMeasure

/-!
# Block-Product and Dual Word Probability Measures (`arXiv:2208.09091v1`)

Construction of the unified block-product probability measure `sparseBlockMeasure` on
`SparseBlockSpace`, its pushforward `sparsePushforwardMeasure` supported on `sparseCantorSet`,
exact basic-cylinder identities (`\eqref{ff7}`, `\eqref{ff777}`, `\eqref{ff11}`, `\eqref{ff2}`),
and the dual word measures `wordMeasureOne` ($\mu_1$), `wordMeasureTwo` ($\mu_2$), and
`sparseDualMeasure` for `arXiv:2208.09091v1` (Section 3.3, lines 1231–1283).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2208_09091

open GenContFract

/-! ### Section 1: Unified Block-Product Probability Measure on `SparseBlockSpace` -/

section ProductMeasure

/-- Uniform measure on a finite subset `S : Finset ℕ`, scaled by `(S.card : ℝ≥0∞)⁻¹`. -/
noncomputable def uniformFinsetMeasure (S : Finset ℕ) : Measure S :=
  (S.card : ℝ≥0∞)⁻¹ • Measure.count

theorem uniformFinsetMeasure_def (S : Finset ℕ) :
    uniformFinsetMeasure S = (S.card : ℝ≥0∞)⁻¹ • Measure.count := rfl

/-- Singleton evaluation of `uniformFinsetMeasure S`. -/
@[simp] theorem uniformFinsetMeasure_singleton (S : Finset ℕ) (d : S) :
    uniformFinsetMeasure S {d} = (S.card : ℝ≥0∞)⁻¹ := by
  simp [uniformFinsetMeasure_def]

/-- `uniformFinsetMeasure S` is a probability measure whenever `S` is nonempty. -/
theorem isProbabilityMeasure_uniformFinsetMeasure {S : Finset ℕ} (hS : S.Nonempty) :
    IsProbabilityMeasure (uniformFinsetMeasure S) := by
  refine ⟨?_⟩
  rw [uniformFinsetMeasure_def, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_coe, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hS.card_pos.ne') (ENNReal.natCast_ne_top _)

/-- Per-block factor measure on the `k`-th coordinate of `SparseBlockSpace`. -/
noncomputable def sparseBlockFactorMeasure (nSeq : ℕ → ℕ) (N M : ℕ) (c₁ c₂ A₁ A₂ : ℝ)
    (ν : Measure {u : Fin N → ℕ // ∀ i, u i ∈ Set.Icc 1 M}) (k : ℕ) :
    Measure ((Fin (sparseWordCount nSeq N k) → {u : Fin N → ℕ // ∀ i, u i ∈ Set.Icc 1 M}) ×
      sparseBurstRange c₁ A₁ (nSeq k) × sparseBurstRange c₂ A₂ (nSeq k)) :=
  (Measure.pi fun _ : Fin (sparseWordCount nSeq N k) ↦ ν).prod
    ((uniformFinsetMeasure (sparseBurstRange c₁ A₁ (nSeq k))).prod
      (uniformFinsetMeasure (sparseBurstRange c₂ A₂ (nSeq k))))

theorem sparseBlockFactorMeasure_def (nSeq : ℕ → ℕ) (N M : ℕ) (c₁ c₂ A₁ A₂ : ℝ)
    (ν : Measure {u : Fin N → ℕ // ∀ i, u i ∈ Set.Icc 1 M}) (k : ℕ) :
    sparseBlockFactorMeasure nSeq N M c₁ c₂ A₁ A₂ ν k =
      (Measure.pi fun _ : Fin (sparseWordCount nSeq N k) ↦ ν).prod
        ((uniformFinsetMeasure (sparseBurstRange c₁ A₁ (nSeq k))).prod
          (uniformFinsetMeasure (sparseBurstRange c₂ A₂ (nSeq k)))) := rfl

/-- Each factor measure `sparseBlockFactorMeasure ... k` is a probability measure. -/
theorem isProbabilityMeasure_sparseBlockFactorMeasure (nSeq : ℕ → ℕ) (N M : ℕ) {c₁ c₂ A₁ A₂ : ℝ}
    (hc₁ : ∀ k, 1 ≤ c₁ * A₁ ^ nSeq k) (hc₂ : ∀ k, 1 ≤ c₂ * A₂ ^ nSeq k)
    (ν : Measure {u : Fin N → ℕ // ∀ i, u i ∈ Set.Icc 1 M}) [IsProbabilityMeasure ν] (k : ℕ) :
    IsProbabilityMeasure (sparseBlockFactorMeasure nSeq N M c₁ c₂ A₁ A₂ ν k) := by
  have := isProbabilityMeasure_uniformFinsetMeasure (sparseBurstRange_nonempty (hc₁ k))
  have := isProbabilityMeasure_uniformFinsetMeasure (sparseBurstRange_nonempty (hc₂ k))
  rw [sparseBlockFactorMeasure_def]
  infer_instance

/-- Infinite product probability measure on `SparseBlockSpace`. -/
noncomputable def sparseBlockMeasure (nSeq : ℕ → ℕ) (N M : ℕ) (c₁ c₂ A₁ A₂ : ℝ)
    (ν : Measure {u : Fin N → ℕ // ∀ i, u i ∈ Set.Icc 1 M}) :
    Measure (SparseBlockSpace nSeq N M c₁ c₂ A₁ A₂) :=
  Measure.infinitePi (sparseBlockFactorMeasure nSeq N M c₁ c₂ A₁ A₂ ν)

/-- `sparseBlockMeasure` is a probability measure. -/
theorem isProbabilityMeasure_sparseBlockMeasure (nSeq : ℕ → ℕ) (N M : ℕ) {c₁ c₂ A₁ A₂ : ℝ}
    (hc₁ : ∀ k, 1 ≤ c₁ * A₁ ^ nSeq k) (hc₂ : ∀ k, 1 ≤ c₂ * A₂ ^ nSeq k)
    (ν : Measure {u : Fin N → ℕ // ∀ i, u i ∈ Set.Icc 1 M}) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (sparseBlockMeasure nSeq N M c₁ c₂ A₁ A₂ ν) := by
  have := fun k ↦ isProbabilityMeasure_sparseBlockFactorMeasure nSeq N M hc₁ hc₂ ν k
  unfold sparseBlockMeasure
  infer_instance

/-- Pushforward probability measure on `ℝ` supported on `sparseCantorSet`. -/
noncomputable def sparsePushforwardMeasure (nSeq : ℕ → ℕ) (N M : ℕ) (c₁ c₂ A₁ A₂ : ℝ)
    (ν : Measure {u : Fin N → ℕ // ∀ i, u i ∈ Set.Icc 1 M}) : Measure ℝ :=
  (sparseBlockMeasure nSeq N M c₁ c₂ A₁ A₂ ν).map (sparseBlockEval nSeq N)

theorem sparsePushforwardMeasure_def (nSeq : ℕ → ℕ) (N M : ℕ) (c₁ c₂ A₁ A₂ : ℝ)
    (ν : Measure {u : Fin N → ℕ // ∀ i, u i ∈ Set.Icc 1 M}) :
    sparsePushforwardMeasure nSeq N M c₁ c₂ A₁ A₂ ν =
      (sparseBlockMeasure nSeq N M c₁ c₂ A₁ A₂ ν).map (sparseBlockEval nSeq N) := rfl

/-- `sparsePushforwardMeasure` is a probability measure. -/
theorem isProbabilityMeasure_sparsePushforwardMeasure (nSeq : ℕ → ℕ) (N M : ℕ) {c₁ c₂ A₁ A₂ : ℝ}
    (hc₁ : ∀ k, 1 ≤ c₁ * A₁ ^ nSeq k) (hc₂ : ∀ k, 1 ≤ c₂ * A₂ ^ nSeq k)
    (ν : Measure {u : Fin N → ℕ // ∀ i, u i ∈ Set.Icc 1 M}) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (sparsePushforwardMeasure nSeq N M c₁ c₂ A₁ A₂ ν) := by
  have := isProbabilityMeasure_sparseBlockMeasure nSeq N M hc₁ hc₂ ν
  exact ⟨by
    rw [sparsePushforwardMeasure_def, Measure.map_apply
      (measurable_sparseBlockEval nSeq N M c₁ c₂ A₁ A₂) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- `sparsePushforwardMeasure` gives full measure `1` to `sparseCantorSet`. -/
theorem sparsePushforwardMeasure_sparseCantorSet {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) {N : ℕ} (hN : 1 ≤ N) (M : ℕ) {c₁ c₂ A₁ A₂ : ℝ}
    (hc₁ : ∀ k, 1 ≤ c₁ * A₁ ^ nSeq k) (hc₂ : ∀ k, 1 ≤ c₂ * A₂ ^ nSeq k)
    (ν : Measure {u : Fin N → ℕ // ∀ i, u i ∈ Set.Icc 1 M}) [IsProbabilityMeasure ν] :
    sparsePushforwardMeasure nSeq N M c₁ c₂ A₁ A₂ ν (sparseCantorSet nSeq N M c₁ c₂ A₁ A₂) = 1 := by
  have := isProbabilityMeasure_sparseBlockMeasure nSeq N M hc₁ hc₂ ν
  rw [sparsePushforwardMeasure_def, Measure.map_apply
    (measurable_sparseBlockEval nSeq N M c₁ c₂ A₁ A₂)
    (measurableSet_sparseCantorSet nSeq N M c₁ c₂ A₁ A₂)]
  have hpre : (sparseBlockEval nSeq N (M := M) (c₁ := c₁) (c₂ := c₂) (A₁ := A₁) (A₂ := A₂)) ⁻¹'
      sparseCantorSet nSeq N M c₁ c₂ A₁ A₂ = Set.univ :=
    Set.eq_univ_of_forall fun ω ↦ sparseBlockEval_mem_sparseCantorSet h0 hstep hN ω
  rw [hpre, measure_univ]

/-- `sparsePushforwardMeasure` assigns measure `0` to `(sparseCantorSet)ᶜ`. -/
theorem sparsePushforwardMeasure_compl_sparseCantorSet {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) {N : ℕ} (hN : 1 ≤ N) (M : ℕ) {c₁ c₂ A₁ A₂ : ℝ}
    (hc₁ : ∀ k, 1 ≤ c₁ * A₁ ^ nSeq k) (hc₂ : ∀ k, 1 ≤ c₂ * A₂ ^ nSeq k)
    (ν : Measure {u : Fin N → ℕ // ∀ i, u i ∈ Set.Icc 1 M}) [IsProbabilityMeasure ν] :
    sparsePushforwardMeasure nSeq N M c₁ c₂ A₁ A₂ ν
        (sparseCantorSet nSeq N M c₁ c₂ A₁ A₂)ᶜ = 0 := by
  have := isProbabilityMeasure_sparsePushforwardMeasure nSeq N M hc₁ hc₂ ν
  rw [prob_compl_eq_zero_iff (measurableSet_sparseCantorSet nSeq N M c₁ c₂ A₁ A₂)]
  exact sparsePushforwardMeasure_sparseCantorSet h0 hstep hN M hc₁ hc₂ ν

/-- Monotonicity of `sparsePushforwardMeasure` along basic-cylinder levels `m ≤ n`. -/
theorem sparsePushforwardMeasure_basicCylinder_mono {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) {N : ℕ} (hN : 1 ≤ N) (M : ℕ) {c₁ c₂ A₁ A₂ : ℝ}
    (ν : Measure {u : Fin N → ℕ // ∀ i, u i ∈ Set.Icc 1 M})
    (a : ℕ → ℕ) {m n : ℕ} (hmn : m ≤ n) :
    sparsePushforwardMeasure nSeq N M c₁ c₂ A₁ A₂ ν
        (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a n) ≤
      sparsePushforwardMeasure nSeq N M c₁ c₂ A₁ A₂ ν
        (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a m) := by
  rw [sparsePushforwardMeasure_def,
    Measure.map_apply (measurable_sparseBlockEval nSeq N M c₁ c₂ A₁ A₂)
      (measurableSet_sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a n),
    Measure.map_apply (measurable_sparseBlockEval nSeq N M c₁ c₂ A₁ A₂)
      (measurableSet_sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a m),
    preimage_sparseBlockEval_sparseBasicCylinder h0 hstep hN M c₁ c₂ A₁ A₂ a n,
    preimage_sparseBlockEval_sparseBasicCylinder h0 hstep hN M c₁ c₂ A₁ A₂ a m]
  exact measure_mono fun ω h j hj1 hjm ↦ h j hj1 (hjm.trans hmn)

private lemma strictMono_of_step_two' {nSeq : ℕ → ℕ} (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) :
    StrictMono nSeq :=
  strictMono_nat_of_lt_succ fun k ↦ by have := hstep k; omega

/-- Extracted `i`-th truncated word in block `k` as a subtype element in `{1, …, M}^N`. -/
def sparseExtractedTruncWord {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) {N M : ℕ} {c₁ c₂ A₁ A₂ : ℝ} {a : ℕ → ℕ} {n k : ℕ}
    (ha : a ∈ sparsePrefixSet nSeq N M c₁ c₂ A₁ A₂ n) (i : Fin (sparseWordCount nSeq N k))
    (hi : sparseBlockStart nSeq k + (i.1 + 1) * N ≤ n) :
    {u : Fin N → ℕ // ∀ j, u j ∈ Set.Icc 1 M} :=
  ⟨sparseExtractedWord a nSeq N k i, fun j ↦ by
    have hlo : sparseBlockStart nSeq k < sparseBlockStart nSeq k + i.1 * N + j.1 + 1 := by omega
    have hij : i.1 * N + j.1 + 1 ≤ (i.1 + 1) * N := by
      have := j.2; calc i.1 * N + j.1 + 1 ≤ i.1 * N + N := by omega
        _ = (i.1 + 1) * N := by ring
    have hhi_pad : sparseBlockStart nSeq k + i.1 * N + j.1 + 1 ≤ sparsePadStart nSeq N k := by
      rw [sparsePadStart_def]
      have : (i.1 + 1) * N ≤ sparseWordCount nSeq N k * N :=
        Nat.mul_le_mul_right N (Nat.succ_le_of_lt i.2)
      omega
    have hm := ha (sparseBlockStart nSeq k + i.1 * N + j.1 + 1) (by omega) (by omega)
    rw [sparseDigitFinset_of_word h0 hstep N M c₁ c₂ A₁ A₂ hlo hhi_pad, Finset.mem_Icc] at hm
    exact hm⟩

private def blockPrefixSet (nSeq : ℕ → ℕ) (N M : ℕ) (c₁ c₂ A₁ A₂ : ℝ) (a : ℕ → ℕ) (j n : ℕ) :
    Set ((Fin (sparseWordCount nSeq N j) → {u : Fin N → ℕ // ∀ i, u i ∈ Set.Icc 1 M}) ×
      sparseBurstRange c₁ A₁ (nSeq j) × sparseBurstRange c₂ A₂ (nSeq j)) :=
  {b | ∀ m, sparseBlockStart nSeq j < m → m ≤ n → sparseCodeBlockAt nSeq N j b m = a m}

private lemma measurableSet_of_countable_factor (nSeq : ℕ → ℕ) (N M : ℕ) (c₁ c₂ A₁ A₂ : ℝ)
    (j : ℕ) (S : Set ((Fin (sparseWordCount nSeq N j) →
      {u : Fin N → ℕ // ∀ i, u i ∈ Set.Icc 1 M}) ×
      sparseBurstRange c₁ A₁ (nSeq j) × sparseBurstRange c₂ A₂ (nSeq j))) :
    MeasurableSet S :=
  Set.to_countable S |>.measurableSet

private lemma blockIdx_lt_of_le_blockStart {nSeq : ℕ → ℕ} (hn : StrictMono nSeq) {m k : ℕ}
    (hm1 : 1 ≤ m) (hle : m ≤ sparseBlockStart nSeq k) : sparseBlockIdx nSeq m < k := by
  have hblk := sparseBlockIdx_spec hn hm1
  cases k with
  | zero => simp at hle; omega
  | succ k' =>
    rw [sparseBlockStart_succ] at hle
    by_contra hge; push Not at hge
    have hstart := (strictMono_sparseBlockStart hn).monotone hge
    rw [sparseBlockStart_succ] at hstart; omega

private lemma nSeq_succ_le_blockStart {nSeq : ℕ → ℕ} (hn : StrictMono nSeq) {j k : ℕ} (h : j < k) :
    nSeq j + 1 ≤ sparseBlockStart nSeq k := by
  cases k with
  | zero => omega
  | succ k' =>
    rw [sparseBlockStart_succ]
    exact Nat.add_le_add_right (hn.monotone (Nat.lt_succ_iff.mp h)) 1

private lemma sparseCodeBlockAt_eq_of_eq_blockIdx {nSeq : ℕ → ℕ} (hn : StrictMono nSeq) {N M : ℕ}
    {c₁ c₂ A₁ A₂ : ℝ} (ω : SparseBlockSpace nSeq N M c₁ c₂ A₁ A₂) {j m : ℕ}
    (hlo : sparseBlockStart nSeq j < m) (hhi : m ≤ nSeq j + 1) :
    sparseCodeDigits nSeq N ω m = sparseCodeBlockAt nSeq N j (ω j) m := by
  have hm1 : 1 ≤ m := by omega
  have hidx := (sparseBlockIdx_eq_iff hn hm1 j).mpr ⟨hlo, hhi⟩
  rw [sparseCodeDigits_def, ite_eq_right_iff.mpr (by omega), hidx]

private lemma sparsePushforwardMeasure_blockStart {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) {N M : ℕ} (hN : 1 ≤ N) {c₁ c₂ A₁ A₂ : ℝ}
    (hc₁ : ∀ k, 1 ≤ c₁ * A₁ ^ nSeq k) (hc₂ : ∀ k, 1 ≤ c₂ * A₂ ^ nSeq k)
    (ν : Measure {u : Fin N → ℕ // ∀ i, u i ∈ Set.Icc 1 M}) [IsProbabilityMeasure ν]
    (a : ℕ → ℕ) (k : ℕ) :
    sparsePushforwardMeasure nSeq N M c₁ c₂ A₁ A₂ ν
        (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (sparseBlockStart nSeq k)) =
      ∏ j ∈ Finset.range k,
        sparseBlockFactorMeasure nSeq N M c₁ c₂ A₁ A₂ ν j
          (blockPrefixSet nSeq N M c₁ c₂ A₁ A₂ a j (nSeq j + 1)) := by
  have hn := strictMono_of_step_two' hstep
  have := fun j ↦ isProbabilityMeasure_sparseBlockFactorMeasure nSeq N M hc₁ hc₂ ν j
  have hpre : (sparseBlockEval nSeq N (M := M) (c₁ := c₁) (c₂ := c₂) (A₁ := A₁) (A₂ := A₂)) ⁻¹'
      sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (sparseBlockStart nSeq k) =
      Set.pi (Finset.range k) (fun j ↦ blockPrefixSet nSeq N M c₁ c₂ A₁ A₂ a j (nSeq j + 1)) := by
    rw [preimage_sparseBlockEval_sparseBasicCylinder h0 hstep hN M c₁ c₂ A₁ A₂ a]
    ext ω; simp only [mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range, blockPrefixSet]
    refine ⟨fun h j hj m hlo hhi ↦ ?_, fun h m hm1 hle ↦ ?_⟩
    · rw [← sparseCodeBlockAt_eq_of_eq_blockIdx hn ω hlo hhi]
      exact h m (by omega) (hhi.trans (nSeq_succ_le_blockStart hn hj))
    · have hblk := sparseBlockIdx_spec hn hm1
      rw [sparseCodeBlockAt_eq_of_eq_blockIdx hn ω hblk.1 hblk.2]
      exact h (sparseBlockIdx nSeq m) (blockIdx_lt_of_le_blockStart hn hm1 hle) m hblk.1 hblk.2
  rw [sparsePushforwardMeasure_def, Measure.map_apply
    (measurable_sparseBlockEval nSeq N M c₁ c₂ A₁ A₂)
    (measurableSet_sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a _), hpre]
  unfold sparseBlockMeasure
  exact Measure.infinitePi_pi _ fun j _ ↦ measurableSet_of_countable_factor nSeq N M c₁ c₂ A₁ A₂ j _

private lemma sparsePushforwardMeasure_in_block {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) {N M : ℕ} (hN : 1 ≤ N) {c₁ c₂ A₁ A₂ : ℝ}
    (hc₁ : ∀ k, 1 ≤ c₁ * A₁ ^ nSeq k) (hc₂ : ∀ k, 1 ≤ c₂ * A₂ ^ nSeq k)
    (ν : Measure {u : Fin N → ℕ // ∀ i, u i ∈ Set.Icc 1 M}) [IsProbabilityMeasure ν]
    (a : ℕ → ℕ) {k n : ℕ} (hlo : sparseBlockStart nSeq k ≤ n) (hhi : n ≤ nSeq k + 1) :
    sparsePushforwardMeasure nSeq N M c₁ c₂ A₁ A₂ ν
        (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a n) =
      sparsePushforwardMeasure nSeq N M c₁ c₂ A₁ A₂ ν
          (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (sparseBlockStart nSeq k)) *
        sparseBlockFactorMeasure nSeq N M c₁ c₂ A₁ A₂ ν k
          (blockPrefixSet nSeq N M c₁ c₂ A₁ A₂ a k n) := by
  have hn := strictMono_of_step_two' hstep
  have := fun j ↦ isProbabilityMeasure_sparseBlockFactorMeasure nSeq N M hc₁ hc₂ ν j
  let t := Function.update
    (fun j ↦ blockPrefixSet nSeq N M c₁ c₂ A₁ A₂ a j (nSeq j + 1)) k
    (blockPrefixSet nSeq N M c₁ c₂ A₁ A₂ a k n)
  have hpre : (sparseBlockEval nSeq N (M := M) (c₁ := c₁) (c₂ := c₂) (A₁ := A₁) (A₂ := A₂)) ⁻¹'
      sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a n = Set.pi (Finset.range (k + 1)) t := by
    rw [preimage_sparseBlockEval_sparseBasicCylinder h0 hstep hN M c₁ c₂ A₁ A₂ a]
    ext ω; simp only [mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
    refine ⟨fun h j hj ↦ ?_, fun h m hm1 hle ↦ ?_⟩
    · by_cases hjk : j = k
      · subst hjk; dsimp [t]; rw [Function.update_self]
        intro m hm_lo hm_hi
        rw [← sparseCodeBlockAt_eq_of_eq_blockIdx hn ω hm_lo (hm_hi.trans hhi)]
        exact h m (by omega) hm_hi
      · dsimp [t]; rw [Function.update_of_ne hjk]
        intro m hm_lo hm_hi
        rw [← sparseCodeBlockAt_eq_of_eq_blockIdx hn ω hm_lo hm_hi]
        exact h m (by omega) (hm_hi.trans ((nSeq_succ_le_blockStart hn (by omega)).trans hlo))
    · rcases le_or_gt m (sparseBlockStart nSeq k) with hpre_m | hcur_m
      · have hblk := sparseBlockIdx_spec hn hm1
        have hlt := blockIdx_lt_of_le_blockStart hn hm1 hpre_m
        have hj := h (sparseBlockIdx nSeq m) (by omega)
        dsimp [t] at hj; rw [Function.update_of_ne (by omega)] at hj
        rw [sparseCodeBlockAt_eq_of_eq_blockIdx hn ω hblk.1 hblk.2]
        exact hj m hblk.1 hblk.2
      · have hk := h k (Nat.lt_succ_self k)
        dsimp [t] at hk; rw [Function.update_self] at hk
        rw [sparseCodeBlockAt_eq_of_eq_blockIdx hn ω hcur_m (hle.trans hhi)]
        exact hk m hcur_m hle
  rw [sparsePushforwardMeasure_blockStart h0 hstep hN hc₁ hc₂ ν a k,
    sparsePushforwardMeasure_def, Measure.map_apply
      (measurable_sparseBlockEval nSeq N M c₁ c₂ A₁ A₂)
      (measurableSet_sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a n), hpre]
  unfold sparseBlockMeasure
  rw [Measure.infinitePi_pi _ fun j _ ↦ measurableSet_of_countable_factor nSeq N M c₁ c₂ A₁ A₂ j _,
    Finset.prod_range_succ]
  dsimp [t]; rw [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [Function.update_of_ne (by omega)]

private lemma sparseCodeBlockAt_nSeq {nSeq : ℕ → ℕ} {N M k : ℕ} {c₁ c₂ A₁ A₂ : ℝ}
    (b : (Fin (sparseWordCount nSeq N k) → {u : Fin N → ℕ // ∀ i, u i ∈ Set.Icc 1 M}) ×
      sparseBurstRange c₁ A₁ (nSeq k) × sparseBurstRange c₂ A₂ (nSeq k)) :
    sparseCodeBlockAt nSeq N k b (nSeq k) = b.2.1.1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

private lemma sparseCodeBlockAt_nSeq_add_one {nSeq : ℕ → ℕ} {N M k : ℕ} {c₁ c₂ A₁ A₂ : ℝ}
    (b : (Fin (sparseWordCount nSeq N k) → {u : Fin N → ℕ // ∀ i, u i ∈ Set.Icc 1 M}) ×
      sparseBurstRange c₁ A₁ (nSeq k) × sparseBurstRange c₂ A₂ (nSeq k)) :
    sparseCodeBlockAt nSeq N k b (nSeq k + 1) = b.2.2.1 :=
  (ite_eq_right_iff.mpr fun h ↦ by omega).trans (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)

private lemma sparseCodeBlockAt_word {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) {N M : ℕ} (hN : 1 ≤ N) {c₁ c₂ A₁ A₂ : ℝ} {k : ℕ}
    (b : (Fin (sparseWordCount nSeq N k) → {u : Fin N → ℕ // ∀ i, u i ∈ Set.Icc 1 M}) ×
      sparseBurstRange c₁ A₁ (nSeq k) × sparseBurstRange c₂ A₂ (nSeq k))
    (i : Fin (sparseWordCount nSeq N k)) (r : Fin N) :
    sparseCodeBlockAt nSeq N k b (sparseBlockStart nSeq k + i.1 * N + r.1 + 1) = (b.1 i).1 r := by
  have hij : i.1 * N + r.1 < sparseWordCount nSeq N k * N := by
    calc i.1 * N + r.1 < i.1 * N + N := Nat.add_lt_add_left r.2 _
      _ = (i.1 + 1) * N := by ring
      _ ≤ sparseWordCount nSeq N k * N := Nat.mul_le_mul_right N (Nat.succ_le_of_lt i.2)
  have hpad := sparsePadStart_lt_nSeq h0 hstep N k
  rw [sparsePadStart_def] at hpad
  have hdiv : (i.1 * N + r.1) / N = i.1 := by
    rw [mul_comm, Nat.mul_add_div hN, Nat.div_eq_zero_iff.mpr (Or.inr r.2), add_zero]
  have hmod : (i.1 * N + r.1) % N = r.1 := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
  have hsub : sparseBlockStart nSeq k + i.1 * N + r.1 + 1 - (sparseBlockStart nSeq k + 1) =
      i.1 * N + r.1 := by omega
  have hne1 : sparseBlockStart nSeq k + i.1 * N + r.1 + 1 ≠ nSeq k := by omega
  have hne2 : sparseBlockStart nSeq k + i.1 * N + r.1 + 1 ≠ nSeq k + 1 := by omega
  have hcond : (sparseBlockStart nSeq k + i.1 * N + r.1 + 1 - (sparseBlockStart nSeq k + 1)) / N <
      sparseWordCount nSeq N k ∧
      (sparseBlockStart nSeq k + i.1 * N + r.1 + 1 - (sparseBlockStart nSeq k + 1)) % N < N := by
    rw [hsub, hdiv, hmod]; exact ⟨i.2, r.2⟩
  refine (ite_eq_right_iff.mpr fun h ↦ absurd h hne1).trans
    ((ite_eq_right_iff.mpr fun h ↦ absurd h hne2).trans
      ((dite_eq_left_of_eq_true (eq_true hcond)).trans ?_))
  have h1 : (⟨_, hcond.1⟩ : Fin (sparseWordCount nSeq N k)) = i :=
    Fin.ext (by dsimp; rw [hsub, hdiv])
  have h2 : (⟨_, hcond.2⟩ : Fin N) = r := Fin.ext (by dsimp; rw [hsub, hmod])
  rw [h1, h2]

private lemma sparseCodeBlockAt_of_pad {nSeq : ℕ → ℕ} {N M : ℕ} (hN : 1 ≤ N) {c₁ c₂ A₁ A₂ : ℝ}
    {k m : ℕ}
    (b : (Fin (sparseWordCount nSeq N k) → {u : Fin N → ℕ // ∀ i, u i ∈ Set.Icc 1 M}) ×
      sparseBurstRange c₁ A₁ (nSeq k) × sparseBurstRange c₂ A₂ (nSeq k))
    (hlo : sparsePadStart nSeq N k < m) (hhi : m < nSeq k) :
    sparseCodeBlockAt nSeq N k b m = 2 := by
  have hge : sparseWordCount nSeq N k * N ≤ m - (sparseBlockStart nSeq k + 1) := by
    rw [sparsePadStart_def] at hlo; omega
  have hdiv : sparseWordCount nSeq N k ≤ (m - (sparseBlockStart nSeq k + 1)) / N :=
    (Nat.le_div_iff_mul_le hN).mpr hge
  exact (ite_eq_right_iff.mpr fun h ↦ by omega).trans
    ((ite_eq_right_iff.mpr fun h ↦ by omega).trans (dite_eq_right_iff.mpr fun h ↦ by omega))

/-- Word-boundary measure identity: for `ℓ ≤ sparseWordCount` and
`a ∈ sparsePrefixSet ... (sparseBlockStart nSeq k + ℓ * N)`,
`μ (J_{sparseBlockStart nSeq k + ℓ * N}) =
  μ (J_{sparseBlockStart nSeq k}) * ∏ i : Fin ℓ, ν {word_i}`. -/
theorem sparsePushforwardMeasure_wordBoundary {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) {N M : ℕ} (hN : 1 ≤ N) {c₁ c₂ A₁ A₂ : ℝ}
    (hc₁ : ∀ k, 1 ≤ c₁ * A₁ ^ nSeq k) (hc₂ : ∀ k, 1 ≤ c₂ * A₂ ^ nSeq k)
    (ν : Measure {u : Fin N → ℕ // ∀ i, u i ∈ Set.Icc 1 M}) [IsProbabilityMeasure ν]
    {k ℓ : ℕ} (hℓ : ℓ ≤ sparseWordCount nSeq N k) {a : ℕ → ℕ}
    (ha : a ∈ sparsePrefixSet nSeq N M c₁ c₂ A₁ A₂ (sparseBlockStart nSeq k + ℓ * N)) :
    sparsePushforwardMeasure nSeq N M c₁ c₂ A₁ A₂ ν
        (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (sparseBlockStart nSeq k + ℓ * N)) =
      sparsePushforwardMeasure nSeq N M c₁ c₂ A₁ A₂ ν
          (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (sparseBlockStart nSeq k)) *
        ∏ i : Fin ℓ, ν (singleton (sparseExtractedTruncWord h0 hstep ha ⟨i.1, i.2.trans_le hℓ⟩
          (Nat.add_le_add_left (Nat.mul_le_mul_right N (Nat.succ_le_of_lt i.2)) _))) := by
  have := isProbabilityMeasure_uniformFinsetMeasure (sparseBurstRange_nonempty (hc₁ k))
  have := isProbabilityMeasure_uniformFinsetMeasure (sparseBurstRange_nonempty (hc₂ k))
  have hpad := sparsePadStart_lt_nSeq h0 hstep N k
  have hhi : sparseBlockStart nSeq k + ℓ * N ≤ nSeq k + 1 := by
    rw [sparsePadStart_def] at hpad
    have : ℓ * N ≤ sparseWordCount nSeq N k * N := Nat.mul_le_mul_right N hℓ
    omega
  rw [sparsePushforwardMeasure_in_block h0 hstep hN hc₁ hc₂ ν a (Nat.le_add_right _ _) hhi]
  congr 1
  let idxSet : Finset (Fin (sparseWordCount nSeq N k)) := Finset.univ.filter fun i ↦ i.1 < ℓ
  let target : Fin (sparseWordCount nSeq N k) → Set {u : Fin N → ℕ // ∀ j, u j ∈ Set.Icc 1 M} :=
    fun i ↦ if hi : i.1 < ℓ then
      singleton (sparseExtractedTruncWord h0 hstep ha i
        (Nat.add_le_add_left (Nat.mul_le_mul_right N (Nat.succ_le_of_lt hi)) _))
    else Set.univ
  have hset : blockPrefixSet nSeq N M c₁ c₂ A₁ A₂ a k (sparseBlockStart nSeq k + ℓ * N) =
      (Set.pi (idxSet : Set (Fin (sparseWordCount nSeq N k))) target) ×ˢ
        (Set.univ ×ˢ Set.univ) := by
    ext b; simp only [blockPrefixSet, mem_ofPred_eq, Set.mem_prod, Set.mem_pi, Finset.mem_coe,
      Set.mem_univ, and_true]
    refine ⟨fun h i hi ↦ ?_, fun h m hm_lo hm_hi ↦ ?_⟩
    · have hi_lt : i.1 < ℓ := (Finset.mem_filter.mp hi).2
      simp only [target, hi_lt, ↓reduceDIte, Set.mem_singleton_iff]
      refine Subtype.ext (funext fun r ↦ ?_)
      have hr : i.1 * N + r.1 + 1 ≤ ℓ * N := by
        have := r.2
        have : (i.1 + 1) * N ≤ ℓ * N := Nat.mul_le_mul_right N (Nat.succ_le_of_lt hi_lt)
        calc i.1 * N + r.1 + 1 ≤ i.1 * N + N := by omega
          _ = (i.1 + 1) * N := by ring
          _ ≤ ℓ * N := this
      simpa [sparseCodeBlockAt_word h0 hstep hN b i r, sparseExtractedTruncWord,
        sparseExtractedWord_def] using
        h (sparseBlockStart nSeq k + i.1 * N + r.1 + 1) (by omega) (by omega)
    · let pos := m - (sparseBlockStart nSeq k + 1)
      have hpos_lt : pos < ℓ * N := by dsimp [pos]; omega
      have hi_lt : pos / N < ℓ := (Nat.div_lt_iff_lt_mul hN).mpr hpos_lt
      let i : Fin (sparseWordCount nSeq N k) := ⟨pos / N, hi_lt.trans_le hℓ⟩
      let r : Fin N := ⟨pos % N, Nat.mod_lt _ hN⟩
      have hm_eq : m = sparseBlockStart nSeq k + i.1 * N + r.1 + 1 := by
        have hdiv := Nat.div_add_mod pos N
        dsimp [i, r, pos] at hdiv ⊢; rw [mul_comm] at hdiv; omega
      have hwi := h i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_lt⟩)
      dsimp only [target, i] at hwi
      simp only [hi_lt, ↓reduceDIte, Set.mem_singleton_iff] at hwi
      have hwi' : b.1 i = sparseExtractedTruncWord h0 hstep ha i
          (Nat.add_le_add_left (Nat.mul_le_mul_right N (Nat.succ_le_of_lt hi_lt)) _) := hwi
      rw [hm_eq, sparseCodeBlockAt_word h0 hstep hN b i r, hwi']; rfl
  rw [hset, sparseBlockFactorMeasure_def, Measure.prod_prod, Measure.prod_prod, measure_univ,
    measure_univ, mul_one, mul_one, Measure.pi_pi_finset]
  refine Finset.prod_bij (fun (i : Fin (sparseWordCount nSeq N k)) (hi : i ∈ idxSet) ↦
      (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin ℓ))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun j _ ↦ ⟨⟨j.1, j.2.trans_le hℓ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
    fun i hi ↦ ?_
  have hi_lt : i.1 < ℓ := (Finset.mem_filter.mp hi).2
  simp only [target, hi_lt, ↓reduceDIte]

/-- Upper bound `μ (J_{sparseBlockStart k + ℓ * N}) ≤ ∏ i : Fin ℓ, ν {word_i}`. -/
theorem sparsePushforwardMeasure_wordBoundary_le {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) {N M : ℕ} (hN : 1 ≤ N) {c₁ c₂ A₁ A₂ : ℝ}
    (hc₁ : ∀ k, 1 ≤ c₁ * A₁ ^ nSeq k) (hc₂ : ∀ k, 1 ≤ c₂ * A₂ ^ nSeq k)
    (ν : Measure {u : Fin N → ℕ // ∀ i, u i ∈ Set.Icc 1 M}) [IsProbabilityMeasure ν]
    {k ℓ : ℕ} (hℓ : ℓ ≤ sparseWordCount nSeq N k) {a : ℕ → ℕ}
    (ha : a ∈ sparsePrefixSet nSeq N M c₁ c₂ A₁ A₂ (sparseBlockStart nSeq k + ℓ * N)) :
    sparsePushforwardMeasure nSeq N M c₁ c₂ A₁ A₂ ν
        (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (sparseBlockStart nSeq k + ℓ * N)) ≤
      ∏ i : Fin ℓ, ν (singleton (sparseExtractedTruncWord h0 hstep ha ⟨i.1, i.2.trans_le hℓ⟩
        (Nat.add_le_add_left (Nat.mul_le_mul_right N (Nat.succ_le_of_lt i.2)) _))) := by
  have := isProbabilityMeasure_sparsePushforwardMeasure nSeq N M hc₁ hc₂ ν
  rw [sparsePushforwardMeasure_wordBoundary h0 hstep hN hc₁ hc₂ ν hℓ ha]
  have h1 : sparsePushforwardMeasure nSeq N M c₁ c₂ A₁ A₂ ν
      (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (sparseBlockStart nSeq k)) ≤ 1 := prob_le_one
  exact (mul_le_mul_left h1 _).trans_eq (one_mul _)

/-- Padding invariance: for `sparsePadStart nSeq N k ≤ n < nSeq k` and `a ∈ sparsePrefixSet n`,
`μ (J_n) = μ (J_{sparsePadStart nSeq N k})`. -/
theorem sparsePushforwardMeasure_of_pad {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) {N M : ℕ} (hN : 1 ≤ N) {c₁ c₂ A₁ A₂ : ℝ}
    (ν : Measure {u : Fin N → ℕ // ∀ i, u i ∈ Set.Icc 1 M})
    {k n : ℕ} (hlo : sparsePadStart nSeq N k ≤ n) (hhi : n < nSeq k) {a : ℕ → ℕ}
    (ha : a ∈ sparsePrefixSet nSeq N M c₁ c₂ A₁ A₂ n) :
    sparsePushforwardMeasure nSeq N M c₁ c₂ A₁ A₂ ν
        (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a n) =
      sparsePushforwardMeasure nSeq N M c₁ c₂ A₁ A₂ ν
        (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (sparsePadStart nSeq N k)) := by
  rw [sparsePushforwardMeasure_def,
    Measure.map_apply (measurable_sparseBlockEval nSeq N M c₁ c₂ A₁ A₂)
      (measurableSet_sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a n),
    Measure.map_apply (measurable_sparseBlockEval nSeq N M c₁ c₂ A₁ A₂)
      (measurableSet_sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a _),
    preimage_sparseBlockEval_eq_of_pad h0 hstep hN M c₁ c₂ A₁ A₂ hlo hhi ha]

/-- Pre-burst measure identity: `μ (J_{nSeq k - 1}) = μ (J_{sparsePadStart nSeq N k})`. -/
theorem sparsePushforwardMeasure_pred_nSeq {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) {N M : ℕ} (hN : 1 ≤ N) {c₁ c₂ A₁ A₂ : ℝ}
    (ν : Measure {u : Fin N → ℕ // ∀ i, u i ∈ Set.Icc 1 M})
    {k : ℕ} {a : ℕ → ℕ} (ha : a ∈ sparsePrefixSet nSeq N M c₁ c₂ A₁ A₂ (nSeq k - 1)) :
    sparsePushforwardMeasure nSeq N M c₁ c₂ A₁ A₂ ν
        (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (nSeq k - 1)) =
      sparsePushforwardMeasure nSeq N M c₁ c₂ A₁ A₂ ν
        (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (sparsePadStart nSeq N k)) := by
  have hpad := sparsePadStart_lt_nSeq h0 hstep N k
  exact sparsePushforwardMeasure_of_pad h0 hstep hN ν (by omega) (by omega) ha

private lemma blockPrefixSet_pred_nSeq_iff {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) {N M : ℕ} (hN : 1 ≤ N) {c₁ c₂ A₁ A₂ : ℝ}
    {k : ℕ} {a : ℕ → ℕ} (ha : a ∈ sparsePrefixSet nSeq N M c₁ c₂ A₁ A₂ (nSeq k - 1))
    (b : (Fin (sparseWordCount nSeq N k) → {u : Fin N → ℕ // ∀ i, u i ∈ Set.Icc 1 M}) ×
      sparseBurstRange c₁ A₁ (nSeq k) × sparseBurstRange c₂ A₂ (nSeq k)) :
    b ∈ blockPrefixSet nSeq N M c₁ c₂ A₁ A₂ a k (nSeq k - 1) ↔
      b.1 = fun i ↦ sparseExtractedTruncWord h0 hstep ha i (by
        have h1 : (i.1 + 1) * N ≤ sparseWordCount nSeq N k * N :=
          Nat.mul_le_mul_right N (Nat.succ_le_of_lt i.2)
        have hpad := sparsePadStart_lt_nSeq h0 hstep N k
        rw [sparsePadStart_def] at hpad; omega) := by
  have hpad := sparsePadStart_lt_nSeq h0 hstep N k
  refine ⟨fun h ↦ funext fun i ↦ Subtype.ext (funext fun r ↦ ?_), fun hw m hm_lo hm_hi ↦ ?_⟩
  · have hr : i.1 * N + r.1 + 1 ≤ sparseWordCount nSeq N k * N := by
      have := r.2
      have : (i.1 + 1) * N ≤ sparseWordCount nSeq N k * N :=
        Nat.mul_le_mul_right N (Nat.succ_le_of_lt i.2)
      calc i.1 * N + r.1 + 1 ≤ i.1 * N + N := by omega
        _ = (i.1 + 1) * N := by ring
        _ ≤ sparseWordCount nSeq N k * N := this
    rw [sparsePadStart_def] at hpad
    simpa [sparseCodeBlockAt_word h0 hstep hN b i r, sparseExtractedTruncWord,
      sparseExtractedWord_def] using
      h (sparseBlockStart nSeq k + i.1 * N + r.1 + 1) (by omega) (by omega)
  · rcases le_or_gt m (sparsePadStart nSeq N k) with hword | hgt
    · let pos := m - (sparseBlockStart nSeq k + 1)
      have hpos_lt : pos < sparseWordCount nSeq N k * N := by
        rw [sparsePadStart_def] at hword; dsimp [pos]; omega
      let i : Fin (sparseWordCount nSeq N k) :=
        ⟨pos / N, (Nat.div_lt_iff_lt_mul hN).mpr hpos_lt⟩
      let r : Fin N := ⟨pos % N, Nat.mod_lt _ hN⟩
      have hm_eq : m = sparseBlockStart nSeq k + i.1 * N + r.1 + 1 := by
        have hdiv := Nat.div_add_mod pos N
        dsimp [i, r, pos] at hdiv ⊢; rw [mul_comm] at hdiv; omega
      rw [hm_eq, sparseCodeBlockAt_word h0 hstep hN b i r, hw]; rfl
    · have hlt_nk : m < nSeq k := by
        have := sparseBlockStart_lt_nSeq h0 hstep k; omega
      rw [sparseCodeBlockAt_of_pad hN b hgt hlt_nk]
      have ham := ha m (by omega) hm_hi
      rw [sparseDigitFinset_of_pad h0 hstep N M c₁ c₂ A₁ A₂ hgt hlt_nk,
        Finset.mem_singleton] at ham
      exact ham.symm

/-- First burst-step measure identity: for `a ∈ sparsePrefixSet ... (nSeq k)`,
`μ (J_{nSeq k}) = ((sparseBurstRange c₁ A₁ (nSeq k)).card : ℝ≥0∞)⁻¹ * μ (J_{nSeq k - 1})`. -/
theorem sparsePushforwardMeasure_nSeq {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) {N M : ℕ} (hN : 1 ≤ N) {c₁ c₂ A₁ A₂ : ℝ}
    (hc₁ : ∀ k, 1 ≤ c₁ * A₁ ^ nSeq k) (hc₂ : ∀ k, 1 ≤ c₂ * A₂ ^ nSeq k)
    (ν : Measure {u : Fin N → ℕ // ∀ i, u i ∈ Set.Icc 1 M}) [IsProbabilityMeasure ν]
    {k : ℕ} {a : ℕ → ℕ} (ha : a ∈ sparsePrefixSet nSeq N M c₁ c₂ A₁ A₂ (nSeq k)) :
    sparsePushforwardMeasure nSeq N M c₁ c₂ A₁ A₂ ν
        (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (nSeq k)) =
      ((sparseBurstRange c₁ A₁ (nSeq k)).card : ℝ≥0∞)⁻¹ *
        sparsePushforwardMeasure nSeq N M c₁ c₂ A₁ A₂ ν
          (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (nSeq k - 1)) := by
  have hn := strictMono_of_step_two' hstep
  have hnk1 : 1 ≤ nSeq k := h0.trans (hn.monotone (Nat.zero_le k))
  have hpad_lt := sparsePadStart_lt_nSeq h0 hstep N k
  have := isProbabilityMeasure_uniformFinsetMeasure (sparseBurstRange_nonempty (hc₁ k))
  have := isProbabilityMeasure_uniformFinsetMeasure (sparseBurstRange_nonempty (hc₂ k))
  have ha_pred : a ∈ sparsePrefixSet nSeq N M c₁ c₂ A₁ A₂ (nSeq k - 1) :=
    fun m h1 h2 ↦ ha m h1 (by omega)
  let wAll : Fin (sparseWordCount nSeq N k) → {u : Fin N → ℕ // ∀ j, u j ∈ Set.Icc 1 M} :=
    fun i ↦ sparseExtractedTruncWord h0 hstep ha_pred i (by
      have h1 : (i.1 + 1) * N ≤ sparseWordCount nSeq N k * N :=
        Nat.mul_le_mul_right N (Nat.succ_le_of_lt i.2)
      rw [sparsePadStart_def] at hpad_lt; omega)
  let d₁ : sparseBurstRange c₁ A₁ (nSeq k) := ⟨a (nSeq k), by
    have hm := ha (nSeq k) hnk1 le_rfl; rwa [sparseDigitFinset_nSeq] at hm⟩
  have hset : blockPrefixSet nSeq N M c₁ c₂ A₁ A₂ a k (nSeq k) =
      ({wAll} : Set _) ×ˢ (({d₁} : Set _) ×ˢ Set.univ) := by
    ext b; simp only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true]
    rw [← blockPrefixSet_pred_nSeq_iff h0 hstep hN ha_pred b]
    refine ⟨fun h ↦ ⟨fun m h1 h2 ↦ h m h1 (by omega), Subtype.ext ?_⟩,
      fun ⟨hpred, hd₁⟩ m h1 h2 ↦ ?_⟩
    · simpa [sparseCodeBlockAt_nSeq, d₁] using
        h (nSeq k) (sparseBlockStart_lt_nSeq h0 hstep k) le_rfl
    · rcases eq_or_lt_of_le h2 with rfl | hlt
      · simp [sparseCodeBlockAt_nSeq, hd₁, d₁]
      · exact hpred m h1 (by omega)
  have hset_pred : blockPrefixSet nSeq N M c₁ c₂ A₁ A₂ a k (nSeq k - 1) =
      ({wAll} : Set _) ×ˢ (Set.univ ×ˢ Set.univ) := by
    ext b; simp only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true]
    exact blockPrefixSet_pred_nSeq_iff h0 hstep hN ha_pred b
  have hstart_lt := sparseBlockStart_lt_nSeq h0 hstep k
  rw [sparsePushforwardMeasure_in_block (k := k) (n := nSeq k) h0 hstep hN hc₁ hc₂ ν a
      hstart_lt.le (Nat.le_succ _),
    sparsePushforwardMeasure_in_block (k := k) (n := nSeq k - 1) h0 hstep hN hc₁ hc₂ ν a
      (by omega) (by omega),
    hset, hset_pred, sparseBlockFactorMeasure_def, Measure.prod_prod, Measure.prod_prod,
    Measure.prod_prod, Measure.prod_prod, uniformFinsetMeasure_singleton]
  simp only [measure_univ, mul_one]
  ring

/-- Second burst-step measure identity: for `a ∈ sparsePrefixSet ... (nSeq k + 1)`,
`μ (J_{nSeq k + 1}) = ((sparseBurstRange c₂ A₂ (nSeq k)).card : ℝ≥0∞)⁻¹ * μ (J_{nSeq k})`. -/
theorem sparsePushforwardMeasure_nSeq_add_one {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) {N M : ℕ} (hN : 1 ≤ N) {c₁ c₂ A₁ A₂ : ℝ}
    (hc₁ : ∀ k, 1 ≤ c₁ * A₁ ^ nSeq k) (hc₂ : ∀ k, 1 ≤ c₂ * A₂ ^ nSeq k)
    (ν : Measure {u : Fin N → ℕ // ∀ i, u i ∈ Set.Icc 1 M}) [IsProbabilityMeasure ν]
    {k : ℕ} {a : ℕ → ℕ} (ha : a ∈ sparsePrefixSet nSeq N M c₁ c₂ A₁ A₂ (nSeq k + 1)) :
    sparsePushforwardMeasure nSeq N M c₁ c₂ A₁ A₂ ν
        (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (nSeq k + 1)) =
      ((sparseBurstRange c₂ A₂ (nSeq k)).card : ℝ≥0∞)⁻¹ *
        sparsePushforwardMeasure nSeq N M c₁ c₂ A₁ A₂ ν
          (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (nSeq k)) := by
  have hn := strictMono_of_step_two' hstep
  have hnk1 : 1 ≤ nSeq k := h0.trans (hn.monotone (Nat.zero_le k))
  have hpad_lt := sparsePadStart_lt_nSeq h0 hstep N k
  have := isProbabilityMeasure_uniformFinsetMeasure (sparseBurstRange_nonempty (hc₁ k))
  have := isProbabilityMeasure_uniformFinsetMeasure (sparseBurstRange_nonempty (hc₂ k))
  have ha_pred : a ∈ sparsePrefixSet nSeq N M c₁ c₂ A₁ A₂ (nSeq k - 1) :=
    fun m h1 h2 ↦ ha m h1 (by omega)
  let wAll : Fin (sparseWordCount nSeq N k) → {u : Fin N → ℕ // ∀ j, u j ∈ Set.Icc 1 M} :=
    fun i ↦ sparseExtractedTruncWord h0 hstep ha_pred i (by
      have h1 : (i.1 + 1) * N ≤ sparseWordCount nSeq N k * N :=
        Nat.mul_le_mul_right N (Nat.succ_le_of_lt i.2)
      rw [sparsePadStart_def] at hpad_lt; omega)
  let d₁ : sparseBurstRange c₁ A₁ (nSeq k) := ⟨a (nSeq k), by
    have hm := ha (nSeq k) hnk1 (Nat.le_succ _); rwa [sparseDigitFinset_nSeq] at hm⟩
  let d₂ : sparseBurstRange c₂ A₂ (nSeq k) := ⟨a (nSeq k + 1), by
    have hm := ha (nSeq k + 1) (by omega) le_rfl
    rwa [sparseDigitFinset_nSeq_add_one h0 hstep] at hm⟩
  have hstart_lt := sparseBlockStart_lt_nSeq h0 hstep k
  have hset1 : blockPrefixSet nSeq N M c₁ c₂ A₁ A₂ a k (nSeq k) =
      ({wAll} : Set _) ×ˢ (({d₁} : Set _) ×ˢ Set.univ) := by
    ext b; simp only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true]
    rw [← blockPrefixSet_pred_nSeq_iff h0 hstep hN ha_pred b]
    refine ⟨fun h ↦ ⟨fun m h1 h2 ↦ h m h1 (by omega), Subtype.ext ?_⟩,
      fun ⟨hpred, hd₁⟩ m h1 h2 ↦ ?_⟩
    · simpa [sparseCodeBlockAt_nSeq, d₁] using h (nSeq k) hstart_lt le_rfl
    · rcases eq_or_lt_of_le h2 with rfl | hlt
      · simp [sparseCodeBlockAt_nSeq, hd₁, d₁]
      · exact hpred m h1 (by omega)
  have hset2 : blockPrefixSet nSeq N M c₁ c₂ A₁ A₂ a k (nSeq k + 1) =
      ({wAll} : Set _) ×ˢ (({d₁} : Set _) ×ˢ ({d₂} : Set _)) := by
    ext b; simp only [Set.mem_prod, Set.mem_singleton_iff]
    rw [← blockPrefixSet_pred_nSeq_iff h0 hstep hN ha_pred b]
    refine ⟨fun h ↦ ⟨fun m h1 h2 ↦ h m h1 (by omega), Subtype.ext ?_, Subtype.ext ?_⟩,
      fun ⟨hpred, hd₁, hd₂⟩ m h1 h2 ↦ ?_⟩
    · simpa [sparseCodeBlockAt_nSeq, d₁] using h (nSeq k) hstart_lt (Nat.le_succ _)
    · simpa [sparseCodeBlockAt_nSeq_add_one, d₂] using
        h (nSeq k + 1) (hstart_lt.trans (Nat.lt_succ_self _)) le_rfl
    · rcases eq_or_lt_of_le h2 with rfl | hlt1
      · simp [sparseCodeBlockAt_nSeq_add_one, hd₂, d₂]
      · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt1) with rfl | hlt2
        · simp [sparseCodeBlockAt_nSeq, hd₁, d₁]
        · exact hpred m h1 (by omega)
  rw [sparsePushforwardMeasure_in_block (k := k) (n := nSeq k + 1) h0 hstep hN hc₁ hc₂ ν a
      (hstart_lt.le.trans (Nat.le_succ _)) le_rfl,
    sparsePushforwardMeasure_in_block (k := k) (n := nSeq k) h0 hstep hN hc₁ hc₂ ν a
      hstart_lt.le (Nat.le_succ _),
    hset2, hset1, sparseBlockFactorMeasure_def, Measure.prod_prod, Measure.prod_prod,
    Measure.prod_prod, Measure.prod_prod, uniformFinsetMeasure_singleton,
    uniformFinsetMeasure_singleton, measure_univ, mul_one]
  ring

/-- Equal measure across all first-burst children `d ∈ sparseBurstRange c₁ A₁ (nSeq k)`. -/
theorem sparsePushforwardMeasure_nSeq_update {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) {N M : ℕ} (hN : 1 ≤ N) {c₁ c₂ A₁ A₂ : ℝ}
    (hc₁ : ∀ k, 1 ≤ c₁ * A₁ ^ nSeq k) (hc₂ : ∀ k, 1 ≤ c₂ * A₂ ^ nSeq k)
    (ν : Measure {u : Fin N → ℕ // ∀ i, u i ∈ Set.Icc 1 M}) [IsProbabilityMeasure ν]
    {k d : ℕ} {a : ℕ → ℕ} (ha : a ∈ sparsePrefixSet nSeq N M c₁ c₂ A₁ A₂ (nSeq k - 1))
    (hd : d ∈ sparseBurstRange c₁ A₁ (nSeq k)) :
    sparsePushforwardMeasure nSeq N M c₁ c₂ A₁ A₂ ν
        (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ (Function.update a (nSeq k) d) (nSeq k)) =
      ((sparseBurstRange c₁ A₁ (nSeq k)).card : ℝ≥0∞)⁻¹ *
        sparsePushforwardMeasure nSeq N M c₁ c₂ A₁ A₂ ν
          (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (nSeq k - 1)) := by
  have ha' : Function.update a (nSeq k) d ∈ sparsePrefixSet nSeq N M c₁ c₂ A₁ A₂ (nSeq k) := by
    intro m hm1 hm_le
    rcases eq_or_lt_of_le hm_le with rfl | hlt
    · simpa [sparseDigitFinset_nSeq] using hd
    · rw [Function.update_of_ne (by omega)]; exact ha m hm1 (by omega)
  rw [sparsePushforwardMeasure_nSeq h0 hstep hN hc₁ hc₂ ν ha',
    sparseBasicCylinder_congr fun j _ hj ↦ Function.update_of_ne (by omega) _ _]

/-- Equal measure across all second-burst children `d ∈ sparseBurstRange c₂ A₂ (nSeq k)`. -/
theorem sparsePushforwardMeasure_nSeq_add_one_update {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) {N M : ℕ} (hN : 1 ≤ N) {c₁ c₂ A₁ A₂ : ℝ}
    (hc₁ : ∀ k, 1 ≤ c₁ * A₁ ^ nSeq k) (hc₂ : ∀ k, 1 ≤ c₂ * A₂ ^ nSeq k)
    (ν : Measure {u : Fin N → ℕ // ∀ i, u i ∈ Set.Icc 1 M}) [IsProbabilityMeasure ν]
    {k d : ℕ} {a : ℕ → ℕ} (ha : a ∈ sparsePrefixSet nSeq N M c₁ c₂ A₁ A₂ (nSeq k))
    (hd : d ∈ sparseBurstRange c₂ A₂ (nSeq k)) :
    sparsePushforwardMeasure nSeq N M c₁ c₂ A₁ A₂ ν
        (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂
          (Function.update a (nSeq k + 1) d) (nSeq k + 1)) =
      ((sparseBurstRange c₂ A₂ (nSeq k)).card : ℝ≥0∞)⁻¹ *
        sparsePushforwardMeasure nSeq N M c₁ c₂ A₁ A₂ ν
          (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (nSeq k)) := by
  have ha' : Function.update a (nSeq k + 1) d ∈
      sparsePrefixSet nSeq N M c₁ c₂ A₁ A₂ (nSeq k + 1) := by
    intro m hm1 hm_le
    rcases eq_or_lt_of_le hm_le with rfl | hlt
    · simpa [sparseDigitFinset_nSeq_add_one h0 hstep] using hd
    · rw [Function.update_of_ne (by omega)]; exact ha m hm1 (by omega)
  rw [sparsePushforwardMeasure_nSeq_add_one h0 hstep hN hc₁ hc₂ ν ha',
    sparseBasicCylinder_congr fun j _ hj ↦ Function.update_of_ne (by omega) _ _]

/-- Non-burst one-step lower bound: if `∀ w, c_min ≤ ν {w}` and `n + 1` is neither `nSeq k` nor
`nSeq k + 1`, then `c_min * μ (J_n) ≤ μ (J_{n + 1})`. -/
theorem mul_le_sparsePushforwardMeasure_succ_of_nonburst {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) {c₁ c₂ A₁ A₂ : ℝ}
    (hc₁ : ∀ k, 1 ≤ c₁ * A₁ ^ nSeq k) (hc₂ : ∀ k, 1 ≤ c₂ * A₂ ^ nSeq k)
    (ν : Measure {u : Fin N → ℕ // ∀ i, u i ∈ Set.Icc 1 M}) [IsProbabilityMeasure ν]
    {c_min : ℝ≥0∞} (hcmin : ∀ w, c_min ≤ ν {w}) {a : ℕ → ℕ} {n : ℕ}
    (hnot1 : ∀ k, n + 1 ≠ nSeq k) (hnot2 : ∀ k, n + 1 ≠ nSeq k + 1)
    (ha : a ∈ sparsePrefixSet nSeq N M c₁ c₂ A₁ A₂ (n + 1)) :
    c_min * sparsePushforwardMeasure nSeq N M c₁ c₂ A₁ A₂ ν
        (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a n) ≤
      sparsePushforwardMeasure nSeq N M c₁ c₂ A₁ A₂ ν
        (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (n + 1)) := by
  have hcmin_le1 : c_min ≤ 1 := by
    let w₀ : {u : Fin N → ℕ // ∀ i, u i ∈ Set.Icc 1 M} := ⟨fun _ ↦ 1, fun _ ↦ ⟨le_rfl, hM⟩⟩
    exact (hcmin w₀).trans prob_le_one
  have hcases := sparseIndex_four_cases h0 hstep N (m := n + 1) (by omega)
  generalize sparseBlockIdx nSeq (n + 1) = k at hcases
  rcases hcases with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | hm1 | hm2
  · let pos := n - sparseBlockStart nSeq k
    have hpos_lt : pos < sparseWordCount nSeq N k * N := by
      rw [sparsePadStart_def] at hhi; dsimp [pos]; omega
    let ℓ := pos / N
    have hℓ_lt : ℓ < sparseWordCount nSeq N k := (Nat.div_lt_iff_lt_mul hN).mpr hpos_lt
    have hdiv : ℓ * N + pos % N = pos := by
      have := Nat.div_add_mod pos N; dsimp [ℓ]; rw [mul_comm] at this; exact this
    have hmod_lt : pos % N < N := Nat.mod_lt _ hN
    have hm_lo : sparseBlockStart nSeq k + ℓ * N ≤ n := by dsimp [pos] at hdiv; omega
    have hm_hi : n + 1 ≤ sparseBlockStart nSeq k + (ℓ + 1) * N := by
      have hsucc : (ℓ + 1) * N = ℓ * N + N := by ring
      dsimp [pos] at hdiv hmod_lt; omega
    let a' : ℕ → ℕ := fun m ↦ if m ≤ n + 1 then a m else 1
    have ha'_pre : a' ∈ sparsePrefixSet nSeq N M c₁ c₂ A₁ A₂
        (sparseBlockStart nSeq k + (ℓ + 1) * N) := by
      intro m hm1 hm_le
      dsimp [a']; split_ifs with hle
      · exact ha m hm1 hle
      · have hpad_le : m ≤ sparsePadStart nSeq N k := by
          rw [sparsePadStart_def]
          have : (ℓ + 1) * N ≤ sparseWordCount nSeq N k * N :=
            Nat.mul_le_mul_right N (Nat.succ_le_of_lt hℓ_lt)
          omega
        rw [sparseDigitFinset_of_word h0 hstep N M c₁ c₂ A₁ A₂ (by omega) hpad_le, Finset.mem_Icc]
        exact ⟨le_rfl, hM⟩
    have ha'_lo : a' ∈ sparsePrefixSet nSeq N M c₁ c₂ A₁ A₂ (sparseBlockStart nSeq k + ℓ * N) :=
      fun m h1 h2 ↦ ha'_pre m h1 (h2.trans (by nlinarith))
    have hcongr_n : sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a n =
        sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a' n :=
      sparseBasicCylinder_congr fun j _ hj ↦ by dsimp [a']; simp [show j ≤ n + 1 by omega]
    have hcongr_n1 : sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (n + 1) =
        sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a' (n + 1) :=
      sparseBasicCylinder_congr fun j _ hj ↦ by dsimp [a']; simp [hj]
    rw [hcongr_n, hcongr_n1]
    set μ := sparsePushforwardMeasure nSeq N M c₁ c₂ A₁ A₂ ν
    have hmono1 : μ (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a' n) ≤
        μ (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a' (sparseBlockStart nSeq k + ℓ * N)) :=
      sparsePushforwardMeasure_basicCylinder_mono h0 hstep hN M ν a' hm_lo
    have hmono2 : μ (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a'
          (sparseBlockStart nSeq k + (ℓ + 1) * N)) ≤
        μ (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a' (n + 1)) :=
      sparsePushforwardMeasure_basicCylinder_mono h0 hstep hN M ν a' hm_hi
    have hwb1 := sparsePushforwardMeasure_wordBoundary h0 hstep hN hc₁ hc₂ ν hℓ_lt.le ha'_lo
    have hwb2 := sparsePushforwardMeasure_wordBoundary h0 hstep hN hc₁ hc₂ ν
      (Nat.succ_le_of_lt hℓ_lt) ha'_pre
    have hstep_prod :
        (∏ i : Fin (ℓ + 1), ν (singleton (sparseExtractedTruncWord h0 hstep ha'_pre
          ⟨i.1, i.2.trans_le (Nat.succ_le_of_lt hℓ_lt)⟩
          (Nat.add_le_add_left (Nat.mul_le_mul_right N (Nat.succ_le_of_lt i.2)) _)))) =
        (∏ i : Fin ℓ, ν (singleton (sparseExtractedTruncWord h0 hstep ha'_lo
          ⟨i.1, i.2.trans_le hℓ_lt.le⟩
          (Nat.add_le_add_left (Nat.mul_le_mul_right N (Nat.succ_le_of_lt i.2)) _)))) *
        ν (singleton (sparseExtractedTruncWord h0 hstep ha'_pre ⟨ℓ, hℓ_lt⟩ le_rfl)) := by
      rw [Fin.prod_univ_castSucc]; rfl
    calc c_min * μ (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a' n)
        ≤ c_min * μ (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a'
            (sparseBlockStart nSeq k + ℓ * N)) := mul_le_mul_right hmono1 c_min
      _ ≤ ν (singleton (sparseExtractedTruncWord h0 hstep ha'_pre ⟨ℓ, hℓ_lt⟩ le_rfl)) *
            μ (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a'
              (sparseBlockStart nSeq k + ℓ * N)) := mul_le_mul_left (hcmin _) _
      _ = μ (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a'
            (sparseBlockStart nSeq k + (ℓ + 1) * N)) := by
            dsimp [μ]; rw [hwb1, hwb2, hstep_prod]; ring
      _ ≤ μ (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a' (n + 1)) := hmono2
  · have ha_n : a ∈ sparsePrefixSet nSeq N M c₁ c₂ A₁ A₂ n :=
      fun m h1 h2 ↦ ha m h1 (h2.trans (Nat.le_succ _))
    rw [sparsePushforwardMeasure_of_pad (k := k) h0 hstep hN ν (by omega) (by omega) ha_n,
      sparsePushforwardMeasure_of_pad (k := k) h0 hstep hN ν (by omega) hhi ha]
    exact (mul_le_mul_left hcmin_le1 _).trans_eq (one_mul _)
  · exact absurd hm1 (hnot1 k)
  · exact absurd hm2 (hnot2 k)

end ProductMeasure

/-! ### Section 2: Dual Word Measures `wordMeasureOne` ($\mu_1$) and `wordMeasureTwo` ($\mu_2$) -/

section DualWordMeasures

/-- Single-quotient word weight `(A₁ ^ N * q_N(w) ^ 2) ^ (-s_{N, A₁}(M))` in `ℝ≥0∞`. -/
noncomputable def wordWeightOne (N M : ℕ) (A₁ : ℝ)
    (w : {u : Fin N → ℕ // ∀ i, u i ∈ Set.Icc 1 M}) : ℝ≥0∞ :=
  ENNReal.ofReal ((A₁ ^ N * (cfDenSeq (gaussWordSeq w.1) N : ℝ) ^ 2) ^
    (-singleTruncStageExp N M A₁))

theorem wordWeightOne_def (N M : ℕ) (A₁ : ℝ)
    (w : {u : Fin N → ℕ // ∀ i, u i ∈ Set.Icc 1 M}) :
    wordWeightOne N M A₁ w =
      ENNReal.ofReal ((A₁ ^ N * (cfDenSeq (gaussWordSeq w.1) N : ℝ) ^ 2) ^
        (-singleTruncStageExp N M A₁)) := rfl

/-- First word probability measure $\nu_1$ on $\{1, \dots, M\}^N$. -/
noncomputable def wordMeasureOne (N M : ℕ) (A₁ : ℝ) :
    Measure {u : Fin N → ℕ // ∀ i, u i ∈ Set.Icc 1 M} :=
  Measure.sum fun w ↦ wordWeightOne N M A₁ w • Measure.dirac w

theorem wordMeasureOne_def (N M : ℕ) (A₁ : ℝ) :
    wordMeasureOne N M A₁ = Measure.sum fun w ↦ wordWeightOne N M A₁ w • Measure.dirac w := rfl

/-- Singleton evaluation `wordMeasureOne N M A₁ {w} = wordWeightOne N M A₁ w`. -/
@[simp] theorem wordMeasureOne_singleton (N M : ℕ) (A₁ : ℝ)
    (w : {u : Fin N → ℕ // ∀ i, u i ∈ Set.Icc 1 M}) :
    wordMeasureOne N M A₁ {w} = wordWeightOne N M A₁ w := by
  rw [wordMeasureOne_def, Measure.sum_apply _ (measurableSet_singleton w)]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton w)]
  rw [tsum_eq_single w]
  · simp
  · intro u hu; simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hu)]

/-- `wordMeasureOne N M A₁` is a probability measure for `1 ≤ M` and `1 < A₁`. -/
theorem isProbabilityMeasure_wordMeasureOne (N : ℕ) {M : ℕ} (hM : 1 ≤ M) {A₁ : ℝ} (hA₁ : 1 < A₁) :
    IsProbabilityMeasure (wordMeasureOne N M A₁) := by
  refine ⟨?_⟩
  rw [wordMeasureOne_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one, wordWeightOne_def]
  exact singleStageSum_singleTruncStageExp_eq_one N hM hA₁

private lemma cfDenSeq_gaussWordSeq_le_pow {N M : ℕ}
    (w : {u : Fin N → ℕ // ∀ i, u i ∈ Set.Icc 1 M}) :
    (cfDenSeq (gaussWordSeq w.1) N : ℝ) ≤ ((M : ℝ) + 1) ^ N := by
  have hnat : cfDenSeq (gaussWordSeq w.1) N ≤ (M + 1) ^ N := by
    refine (cfDenSeq_le_prod_Icc_add_one _ N).trans ?_
    calc ∏ i ∈ Finset.Icc 1 N, (gaussWordSeq w.1 i + 1)
        ≤ ∏ _i ∈ Finset.Icc 1 N, (M + 1) :=
          Finset.prod_le_prod fun i hi ↦ by
            obtain ⟨hi1, hiN⟩ := Finset.mem_Icc.mp hi
            rw [gaussWordSeq_of_mem w.1 hi1 hiN]
            have := (Set.mem_Icc.mp (w.2 ⟨i - 1, by omega⟩)).2; omega
      _ = (M + 1) ^ N := by rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
  exact_mod_cast hnat

/-- Uniform positive lower bound on singletons of `wordMeasureOne N M A₁`. -/
theorem exists_pos_le_wordMeasureOne_singleton (N : ℕ) {M : ℕ} (hM : 1 ≤ M) {A₁ : ℝ}
    (hA₁ : 1 < A₁) :
    ∃ c_min : ℝ≥0∞, 0 < c_min ∧ ∀ w, c_min ≤ wordMeasureOne N M A₁ {w} := by
  have hA₁0 : 0 < A₁ := zero_lt_one.trans hA₁
  let s := singleTruncStageExp N M A₁
  have hs0 : 0 ≤ s := singleTruncStageExp_nonneg N M A₁
  let baseMax : ℝ := A₁ ^ N * (((M : ℝ) + 1) ^ N) ^ 2
  have hbaseMax_pos : 0 < baseMax := by positivity
  refine ⟨ENNReal.ofReal (baseMax ^ (-s)),
    ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hbaseMax_pos _), fun w ↦ ?_⟩
  rw [wordMeasureOne_singleton, wordWeightOne_def]
  refine ENNReal.ofReal_le_ofReal ?_
  have hw1 : ∀ j, 1 ≤ j → j ≤ N → 1 ≤ gaussWordSeq w.1 j := fun j _ _ ↦
    one_le_gaussWordSeq (fun i ↦ (Set.mem_Icc.mp (w.2 i)).1) j
  have hq_pos : (0 : ℝ) < cfDenSeq (gaussWordSeq w.1) N := Nat.cast_pos.mpr (cfDenSeq_pos hw1)
  have hbase_le : A₁ ^ N * (cfDenSeq (gaussWordSeq w.1) N : ℝ) ^ 2 ≤ baseMax :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq_pos.le (cfDenSeq_gaussWordSeq_le_pow w) 2)
      (pow_nonneg hA₁0.le N)
  rw [Real.rpow_neg hbaseMax_pos.le, Real.rpow_neg (by positivity)]
  exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) s)
    (Real.rpow_le_rpow (by positivity) hbase_le hs0)

/-- Mixed word weight `A₁ ^ N / (((A₁ ^ 2 * A₂) ^ N * q_N(w) ^ 2) ^ g_{N, A₁ A₂, A₁}(M))`
in `ℝ≥0∞`. -/
noncomputable def wordWeightTwo (N M : ℕ) (A₁ A₂ : ℝ)
    (w : {u : Fin N → ℕ // ∀ i, u i ∈ Set.Icc 1 M}) : ℝ≥0∞ :=
  ENNReal.ofReal (A₁ ^ N / (((A₁ ^ 2 * A₂) ^ N * (cfDenSeq (gaussWordSeq w.1) N : ℝ) ^ 2) ^
    mixedTruncStageExp N M (A₁ * A₂) A₁))

theorem wordWeightTwo_def (N M : ℕ) (A₁ A₂ : ℝ)
    (w : {u : Fin N → ℕ // ∀ i, u i ∈ Set.Icc 1 M}) :
    wordWeightTwo N M A₁ A₂ w =
      ENNReal.ofReal (A₁ ^ N / (((A₁ ^ 2 * A₂) ^ N * (cfDenSeq (gaussWordSeq w.1) N : ℝ) ^ 2) ^
        mixedTruncStageExp N M (A₁ * A₂) A₁)) := rfl

/-- Second word probability measure $\nu_2$ on $\{1, \dots, M\}^N$. -/
noncomputable def wordMeasureTwo (N M : ℕ) (A₁ A₂ : ℝ) :
    Measure {u : Fin N → ℕ // ∀ i, u i ∈ Set.Icc 1 M} :=
  Measure.sum fun w ↦ wordWeightTwo N M A₁ A₂ w • Measure.dirac w

theorem wordMeasureTwo_def (N M : ℕ) (A₁ A₂ : ℝ) :
    wordMeasureTwo N M A₁ A₂ =
      Measure.sum fun w ↦ wordWeightTwo N M A₁ A₂ w • Measure.dirac w := rfl

/-- Singleton evaluation `wordMeasureTwo N M A₁ A₂ {w} = wordWeightTwo N M A₁ A₂ w`. -/
@[simp] theorem wordMeasureTwo_singleton (N M : ℕ) (A₁ A₂ : ℝ)
    (w : {u : Fin N → ℕ // ∀ i, u i ∈ Set.Icc 1 M}) :
    wordMeasureTwo N M A₁ A₂ {w} = wordWeightTwo N M A₁ A₂ w := by
  rw [wordMeasureTwo_def, Measure.sum_apply _ (measurableSet_singleton w)]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton w)]
  rw [tsum_eq_single w]
  · simp
  · intro u hu; simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hu)]

/-- `wordMeasureTwo N M A₁ A₂` is a probability measure for `1 ≤ M`, `1 < A₁`, and `1 ≤ A₂`. -/
theorem isProbabilityMeasure_wordMeasureTwo (N : ℕ) {M : ℕ} (hM : 1 ≤ M) {A₁ A₂ : ℝ}
    (hA₁ : 1 < A₁) (hA₂ : 1 ≤ A₂) :
    IsProbabilityMeasure (wordMeasureTwo N M A₁ A₂) := by
  have hA₁0 : 0 < A₁ := zero_lt_one.trans hA₁
  have hA₂0 : 0 < A₂ := zero_lt_one.trans_le hA₂
  have h12 : 1 < A₁ * A₂ := one_lt_mul_of_lt_of_le hA₁ hA₂
  refine ⟨?_⟩
  rw [wordMeasureTwo_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one, wordWeightTwo_def]
  rw [← mixedStageSum_mul_self_eq (Set.Icc 1 M) hA₁0 hA₂0 N (mixedTruncStageExp N M (A₁ * A₂) A₁)]
  exact mixedStageSum_mixedTruncStageExp_eq_one N hM (mul_pos hA₁0 hA₂0) hA₁.le
    (one_lt_mul_of_lt_of_le h12 hA₁.le)

/-- Uniform positive lower bound on singletons of `wordMeasureTwo N M A₁ A₂`. -/
theorem exists_pos_le_wordMeasureTwo_singleton (N : ℕ) {M : ℕ} (hM : 1 ≤ M) {A₁ A₂ : ℝ}
    (hA₁ : 1 < A₁) (hA₂ : 1 ≤ A₂) :
    ∃ c_min : ℝ≥0∞, 0 < c_min ∧ ∀ w, c_min ≤ wordMeasureTwo N M A₁ A₂ {w} := by
  have hA₁0 : 0 < A₁ := zero_lt_one.trans hA₁
  have hA₂0 : 0 < A₂ := zero_lt_one.trans_le hA₂
  let g := mixedTruncStageExp N M (A₁ * A₂) A₁
  have hg0 : 0 ≤ g := mixedTruncStageExp_nonneg N M (A₁ * A₂) A₁
  let baseMax : ℝ := (A₁ ^ 2 * A₂) ^ N * (((M : ℝ) + 1) ^ N) ^ 2
  have hbaseMax_pos : 0 < baseMax := by positivity
  refine ⟨ENNReal.ofReal (A₁ ^ N / baseMax ^ g),
    ENNReal.ofReal_pos.mpr (div_pos (pow_pos hA₁0 N) (Real.rpow_pos_of_pos hbaseMax_pos _)),
    fun w ↦ ?_⟩
  rw [wordMeasureTwo_singleton, wordWeightTwo_def]
  refine ENNReal.ofReal_le_ofReal ?_
  have hw1 : ∀ j, 1 ≤ j → j ≤ N → 1 ≤ gaussWordSeq w.1 j := fun j _ _ ↦
    one_le_gaussWordSeq (fun i ↦ (Set.mem_Icc.mp (w.2 i)).1) j
  have hq_pos : (0 : ℝ) < cfDenSeq (gaussWordSeq w.1) N := Nat.cast_pos.mpr (cfDenSeq_pos hw1)
  have hbase_le : (A₁ ^ 2 * A₂) ^ N * (cfDenSeq (gaussWordSeq w.1) N : ℝ) ^ 2 ≤ baseMax :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq_pos.le (cfDenSeq_gaussWordSeq_le_pow w) 2)
      (by positivity)
  exact div_le_div_of_nonneg_left (pow_nonneg hA₁0.le N)
    (Real.rpow_pos_of_pos (by positivity) g)
    (Real.rpow_le_rpow (by positivity) hbase_le hg0)

/-- First supporting probability measure $\mu_1$ on `sparseCantorSet`. -/
noncomputable def sparseMeasureOne (nSeq : ℕ → ℕ) (N M : ℕ) (c₁ c₂ A₁ A₂ : ℝ) : Measure ℝ :=
  sparsePushforwardMeasure nSeq N M c₁ c₂ A₁ A₂ (wordMeasureOne N M A₁)

theorem sparseMeasureOne_def (nSeq : ℕ → ℕ) (N M : ℕ) (c₁ c₂ A₁ A₂ : ℝ) :
    sparseMeasureOne nSeq N M c₁ c₂ A₁ A₂ =
      sparsePushforwardMeasure nSeq N M c₁ c₂ A₁ A₂ (wordMeasureOne N M A₁) := rfl

/-- Second supporting probability measure $\mu_2$ on `sparseCantorSet`. -/
noncomputable def sparseMeasureTwo (nSeq : ℕ → ℕ) (N M : ℕ) (c₁ c₂ A₁ A₂ : ℝ) : Measure ℝ :=
  sparsePushforwardMeasure nSeq N M c₁ c₂ A₁ A₂ (wordMeasureTwo N M A₁ A₂)

theorem sparseMeasureTwo_def (nSeq : ℕ → ℕ) (N M : ℕ) (c₁ c₂ A₁ A₂ : ℝ) :
    sparseMeasureTwo nSeq N M c₁ c₂ A₁ A₂ =
      sparsePushforwardMeasure nSeq N M c₁ c₂ A₁ A₂ (wordMeasureTwo N M A₁ A₂) := rfl

/-- Selected dual probability measure: $\mu_1$ when `singleTruncStageExp ≤ mixedTruncStageExp`,
and $\mu_2$ otherwise. -/
noncomputable def sparseDualMeasure (nSeq : ℕ → ℕ) (N M : ℕ) (c₁ c₂ A₁ A₂ : ℝ) : Measure ℝ :=
  if singleTruncStageExp N M A₁ ≤ mixedTruncStageExp N M (A₁ * A₂) A₁ then
    sparseMeasureOne nSeq N M c₁ c₂ A₁ A₂
  else
    sparseMeasureTwo nSeq N M c₁ c₂ A₁ A₂

theorem sparseDualMeasure_def (nSeq : ℕ → ℕ) (N M : ℕ) (c₁ c₂ A₁ A₂ : ℝ) :
    sparseDualMeasure nSeq N M c₁ c₂ A₁ A₂ =
      if singleTruncStageExp N M A₁ ≤ mixedTruncStageExp N M (A₁ * A₂) A₁ then
        sparseMeasureOne nSeq N M c₁ c₂ A₁ A₂
      else
        sparseMeasureTwo nSeq N M c₁ c₂ A₁ A₂ := rfl

/-- `sparseDualMeasure` is a probability measure. -/
theorem isProbabilityMeasure_sparseDualMeasure (nSeq : ℕ → ℕ) (N : ℕ) {M : ℕ} (hM : 1 ≤ M)
    {c₁ c₂ A₁ A₂ : ℝ} (hA₁ : 1 < A₁) (hA₂ : 1 ≤ A₂) (hc₁ : ∀ k, 1 ≤ c₁ * A₁ ^ nSeq k)
    (hc₂ : ∀ k, 1 ≤ c₂ * A₂ ^ nSeq k) :
    IsProbabilityMeasure (sparseDualMeasure nSeq N M c₁ c₂ A₁ A₂) := by
  unfold sparseDualMeasure sparseMeasureOne sparseMeasureTwo
  split_ifs
  · have := isProbabilityMeasure_wordMeasureOne N hM hA₁
    exact isProbabilityMeasure_sparsePushforwardMeasure nSeq N M hc₁ hc₂ _
  · have := isProbabilityMeasure_wordMeasureTwo N hM hA₁ hA₂
    exact isProbabilityMeasure_sparsePushforwardMeasure nSeq N M hc₁ hc₂ _

/-- `sparseDualMeasure` assigns measure `0` to `(sparseCantorSet)ᶜ`. -/
theorem sparseDualMeasure_compl_sparseCantorSet {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    {c₁ c₂ A₁ A₂ : ℝ} (hA₁ : 1 < A₁) (hA₂ : 1 ≤ A₂) (hc₁ : ∀ k, 1 ≤ c₁ * A₁ ^ nSeq k)
    (hc₂ : ∀ k, 1 ≤ c₂ * A₂ ^ nSeq k) :
    sparseDualMeasure nSeq N M c₁ c₂ A₁ A₂ (sparseCantorSet nSeq N M c₁ c₂ A₁ A₂)ᶜ = 0 := by
  unfold sparseDualMeasure sparseMeasureOne sparseMeasureTwo
  split_ifs
  · have := isProbabilityMeasure_wordMeasureOne N hM hA₁
    exact sparsePushforwardMeasure_compl_sparseCantorSet h0 hstep hN M hc₁ hc₂ _
  · have := isProbabilityMeasure_wordMeasureTwo N hM hA₁ hA₂
    exact sparsePushforwardMeasure_compl_sparseCantorSet h0 hstep hN M hc₁ hc₂ _

end DualWordMeasures

end Papers.arxiv_2208_09091
