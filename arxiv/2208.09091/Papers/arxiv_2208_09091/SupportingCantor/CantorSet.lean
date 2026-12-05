module

/- Source paper attribution (adapted work):
   Adapted from: Mumtaz Hussain, Bixuan Li, and Nikita Shulga, "A Hausdorff dimension analysis
   of sets with the product of consecutive vs single partial quotients in continued fractions",
   arXiv:2208.09091 (v1), https://arxiv.org/abs/2208.09091. Copyright (c) 2022 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization; no endorsement by the authors is implied.
-/

public import Papers.arxiv_2208_09091.Preliminaries

import PaperLib.Algebra.ContinuedFractions.Pressure

/-!
# Supporting Sparse Cantor Set, Basic Cylinders, and Block Coding (`arXiv:2208.09091v1`)

Unified symbolic and metric construction of the supporting Cantor sets $E$ (Section 3.2, when
$N \mid \text{gap length}$) and $\widetilde{E}$ (Section 5, padding remainder `< N` slots with `2`)
for `arXiv:2208.09091v1`:

1. **Sparse block indexing and allowed digit ranges**: 0-indexed block starts `sparseBlockStart`,
   inter-burst gap lengths `sparseGapLen`, full `N`-word counts `sparseWordCount`, remainder padding
   lengths `sparseRemLen`, word-end indices `sparsePadStart`, computable unique block assignment
   `sparseBlockIdx`, dyadic integer burst ranges `sparseBurstRange`, and unified per-slot finite
   alphabets `sparseDigitFinset` (`= Finset.Icc sparseDigitLower sparseDigitUpper`).
2. **Contiguous child-cylinder union engine**: `digitCylinderRange a n v V` uniting
   `digitCylinder (Function.update a (n + 1) d) (n + 1)` over `d ∈ Finset.Icc v V`, exact Möbius
   endpoints `digitCylinderRangeLeft` and `digitCylinderRangeRight`, irrational membership, closure,
   Lebesgue measure, metric diameter, and universal two-sided diameter bounds valid across both
   `V > v` and `V = v`.
3. **Symbolic prefixes, basic cylinders, Cantor set, and measurable block coding**:
   `sparsePrefixSet` ($D_n$), `sparseBasicCylinder` ($J_n$), `sparseCantorSet` ($\widetilde{E}$ and
   $E$), Cantor-level intersection `sparseCantorSet_eq_iInter_biUnion`, inclusion into
   `consecBandSet`, word extraction `sparseExtractedWord`, and the measurable coding bijection
   `sparseBlockEquiv` (`sparseBlockEval`) from the infinite product space `SparseBlockSpace` onto
   `sparseCantorSet` with cylinder preimage characterizations for `Measure.infinitePi`.

Length estimation (`\eqref{ff8}`–`\eqref{ff13}`), gap estimation (`\label{l3}`), burst
child-cylinder ball-counting, and compiling counterexamples are developed in
`Papers.arxiv_2208_09091.SupportingCantor.Gaps`.

## Main declarations

- Block & slot indexing: `sparseBlockStart`, `sparseGapLen`,
  `sparseWordCount`, `sparseRemLen`, `sparsePadStart`,
  `sparseBlockIdx`, `sparseBurstRange`, `sparseDigitFinset`,
  `sparseDigitLower`, `sparseDigitUpper`,
  `sparseDigitFinset_eq_Icc`.
- Contiguous child-cylinder unions: `digitCylinderRange`,
  `digitCylinderRangeLeft`, `digitCylinderRangeRight`,
  `mem_digitCylinderRange_of_irrational`, `closure_digitCylinderRange`,
  `volume_digitCylinderRange`, `diam_digitCylinderRange`,
  `one_div_eight_mul_le_diam_digitCylinderRange`,
  `diam_digitCylinderRange_le`.
- Cantor set & block coding: `sparsePrefixSet`, `sparseBasicCylinder`,
  `sparseCantorSet`, `sparseCantorSet_eq_iInter_biUnion`,
  `sparseCantorSet_subset_consecBandSet`, `SparseBlockSpace`,
  `sparseCodeDigits`, `sparseBlockEval`,
  `measurable_sparseBlockEval`, `sparseBlockEquiv`,
  `preimage_sparseBlockEval_sparseBasicCylinder`,
  `preimage_sparseBlockEval_eq_of_pad`, `sparseExtractedWord`.

## Source correspondence

- `arXiv:2208.09091v1`, Section 3.2 (`\eqref{mainsubset}`, lines 1126–1228): `sparseDigitFinset`,
  `sparsePrefixSet`, `sparseBasicCylinder`, `sparseCantorSet`, `sparseCantorSet_eq_iInter_biUnion`,
  `sparseCantorSet_subset_consecBandSet`, `SparseBlockSpace`, `sparseBlockEquiv`.
- `arXiv:2208.09091v1`, Section 5 (lines 1612–1635): `sparsePadStart`, `sparseRemLen`,
  `sparseDigitFinset_of_pad`, `preimage_sparseBlockEval_eq_of_pad`.

## Formalization Notes

See `Papers.arxiv_2208_09091.SupportingCantor.Gaps` for the gap-bound formalization notes.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2208_09091

open GenContFract

/-! ### Section 1: Sparse Block Indexing and Allowed Digit Ranges -/

section BlockAndDigitIndexing

/-- Start index of the `k`-th inter-burst block (`0` at `k = 0`, and `nSeq k + 1` at `k + 1`). -/
def sparseBlockStart (nSeq : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => nSeq k + 1

theorem sparseBlockStart_def (nSeq : ℕ → ℕ) (k : ℕ) :
    sparseBlockStart nSeq k = match k with | 0 => 0 | j + 1 => nSeq j + 1 := by
  cases k <;> rfl
@[simp, grind =] theorem sparseBlockStart_zero (nSeq : ℕ → ℕ) : sparseBlockStart nSeq 0 = 0 := rfl
@[simp, grind =] theorem sparseBlockStart_succ (nSeq : ℕ → ℕ) (k : ℕ) :
    sparseBlockStart nSeq (k + 1) = nSeq k + 1 := rfl

/-- Strict monotonicity of `sparseBlockStart nSeq` when `nSeq` is strictly monotone. -/
theorem strictMono_sparseBlockStart {nSeq : ℕ → ℕ} (hn : StrictMono nSeq) :
    StrictMono (sparseBlockStart nSeq) :=
  strictMono_nat_of_lt_succ fun
    | 0 => Nat.succ_pos _
    | j + 1 => Nat.succ_lt_succ (hn (Nat.lt_succ_self j))

/-- Number of non-burst indices in block `k`, strictly between `sparseBlockStart nSeq k` and
`nSeq k`. -/
def sparseGapLen (nSeq : ℕ → ℕ) (k : ℕ) : ℕ := (nSeq k - 1) - sparseBlockStart nSeq k

theorem sparseGapLen_def (nSeq : ℕ → ℕ) (k : ℕ) :
    sparseGapLen nSeq k = (nSeq k - 1) - sparseBlockStart nSeq k := rfl
@[simp, grind =] theorem sparseGapLen_zero (nSeq : ℕ → ℕ) : sparseGapLen nSeq 0 = nSeq 0 - 1 := by
  simp [sparseGapLen_def]
theorem sparseGapLen_succ (nSeq : ℕ → ℕ) (k : ℕ) :
    sparseGapLen nSeq (k + 1) = (nSeq (k + 1) - 1) - (nSeq k + 1) := rfl

/-- Number of full length-`N` words in block `k`. -/
def sparseWordCount (nSeq : ℕ → ℕ) (N k : ℕ) : ℕ := sparseGapLen nSeq k / N
theorem sparseWordCount_def (nSeq : ℕ → ℕ) (N k : ℕ) :
    sparseWordCount nSeq N k = sparseGapLen nSeq k / N := rfl

/-- Remainder padding length `< N` in block `k`. -/
def sparseRemLen (nSeq : ℕ → ℕ) (N k : ℕ) : ℕ := sparseGapLen nSeq k % N
theorem sparseRemLen_def (nSeq : ℕ → ℕ) (N k : ℕ) :
    sparseRemLen nSeq N k = sparseGapLen nSeq k % N := rfl

/-- Last index of the full length-`N` words in block `k`. -/
def sparsePadStart (nSeq : ℕ → ℕ) (N k : ℕ) : ℕ :=
  sparseBlockStart nSeq k + sparseWordCount nSeq N k * N
theorem sparsePadStart_def (nSeq : ℕ → ℕ) (N k : ℕ) :
    sparsePadStart nSeq N k = sparseBlockStart nSeq k + sparseWordCount nSeq N k * N := rfl

/-- Euclidean division decomposition `sparseWordCount * N + sparseRemLen = sparseGapLen`. -/
theorem sparseWordCount_mul_add_sparseRemLen (nSeq : ℕ → ℕ) (N k : ℕ) :
    sparseWordCount nSeq N k * N + sparseRemLen nSeq N k = sparseGapLen nSeq k := by
  rw [sparseWordCount_def, sparseRemLen_def, mul_comm, Nat.div_add_mod]

/-- Strict remainder bound `sparseRemLen nSeq N k < N` for `1 ≤ N`. -/
theorem sparseRemLen_lt (nSeq : ℕ → ℕ) {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    sparseRemLen nSeq N k < N := Nat.mod_lt _ hN

private lemma strictMono_of_step_two {nSeq : ℕ → ℕ} (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) :
    StrictMono nSeq :=
  strictMono_nat_of_lt_succ fun k ↦ by have := hstep k; omega

/-- Strict inequality `sparseBlockStart nSeq k < nSeq k`. -/
theorem sparseBlockStart_lt_nSeq {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) (k : ℕ) :
    sparseBlockStart nSeq k < nSeq k := by
  cases k with
  | zero => simp; omega
  | succ j => have := hstep j; simp; omega

/-- Reconstruction identity `sparseBlockStart nSeq k + sparseGapLen nSeq k + 1 = nSeq k`. -/
theorem sparseBlockStart_add_sparseGapLen_add_one {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) (k : ℕ) :
    sparseBlockStart nSeq k + sparseGapLen nSeq k + 1 = nSeq k := by
  have := sparseBlockStart_lt_nSeq h0 hstep k; rw [sparseGapLen_def]; omega

/-- Reconstruction identity `sparsePadStart nSeq N k + sparseRemLen nSeq N k + 1 = nSeq k`. -/
theorem sparsePadStart_add_sparseRemLen_add_one {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) (N k : ℕ) :
    sparsePadStart nSeq N k + sparseRemLen nSeq N k + 1 = nSeq k := by
  rw [sparsePadStart_def, add_assoc (sparseBlockStart nSeq k),
    sparseWordCount_mul_add_sparseRemLen, sparseBlockStart_add_sparseGapLen_add_one h0 hstep]

/-- Every block contains at least one full `N`-word when `1 ≤ N`, `N + 1 ≤ nSeq 0`, and
`∀ k, nSeq k + N + 2 ≤ nSeq (k + 1)`. -/
theorem one_le_sparseWordCount {nSeq : ℕ → ℕ} {N : ℕ} (hN : 1 ≤ N) (h0 : N + 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + N + 2 ≤ nSeq (k + 1)) (k : ℕ) :
    1 ≤ sparseWordCount nSeq N k := by
  rw [sparseWordCount_def, Nat.one_le_div_iff hN]
  cases k with
  | zero => simp; omega
  | succ j => rw [sparseGapLen_succ]; have := hstep j; omega

/-- Ordering `sparseBlockStart nSeq k ≤ sparsePadStart nSeq N k`. -/
theorem sparseBlockStart_le_sparsePadStart (nSeq : ℕ → ℕ) (N k : ℕ) :
    sparseBlockStart nSeq k ≤ sparsePadStart nSeq N k := Nat.le_add_right _ _

/-- Strict inequality `sparsePadStart nSeq N k < nSeq k`. -/
theorem sparsePadStart_lt_nSeq {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) (N k : ℕ) :
    sparsePadStart nSeq N k < nSeq k := by
  have := sparsePadStart_add_sparseRemLen_add_one h0 hstep N k; omega

/-- Exact criterion `sparsePadStart nSeq N k = nSeq k - 1 ↔ N ∣ sparseGapLen nSeq k`. -/
theorem sparsePadStart_eq_sub_one_iff_dvd {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) (N k : ℕ) :
    sparsePadStart nSeq N k = nSeq k - 1 ↔ N ∣ sparseGapLen nSeq k := by
  have := sparsePadStart_add_sparseRemLen_add_one h0 hstep N k
  rw [Nat.dvd_iff_mod_eq_zero, ← sparseRemLen_def]; omega

/-- Computable block index assigning each `m ≥ 1` to the unique `k` with
`sparseBlockStart nSeq k < m ≤ nSeq k + 1`. -/
def sparseBlockIdx (nSeq : ℕ → ℕ) (m : ℕ) : ℕ :=
  ((Finset.range m).filter (fun k ↦ sparseBlockStart nSeq k < m)).sup id

theorem sparseBlockIdx_def (nSeq : ℕ → ℕ) (m : ℕ) :
    sparseBlockIdx nSeq m =
      ((Finset.range m).filter (fun k ↦ sparseBlockStart nSeq k < m)).sup id := rfl

/-- Unique block-enclosure specification of `sparseBlockIdx nSeq m` for `StrictMono nSeq` and
`1 ≤ m`. -/
theorem sparseBlockIdx_spec {nSeq : ℕ → ℕ} (hn : StrictMono nSeq) {m : ℕ} (hm : 1 ≤ m) :
    sparseBlockStart nSeq (sparseBlockIdx nSeq m) < m ∧
      m ≤ nSeq (sparseBlockIdx nSeq m) + 1 := by
  have hsm := strictMono_sparseBlockStart hn
  let s := (Finset.range m).filter (fun k ↦ sparseBlockStart nSeq k < m)
  have h0 : 0 ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp; omega⟩
  obtain ⟨j, hj, hsup⟩ := Finset.exists_mem_eq_sup s ⟨0, h0⟩ id
  have hk_eq : sparseBlockIdx nSeq m = j := hsup
  rw [hk_eq]
  refine ⟨(Finset.mem_filter.mp hj).2, ?_⟩
  by_contra hgt; push Not at hgt
  have hj1_lt : sparseBlockStart nSeq (j + 1) < m := by simpa using hgt
  have hj1_mem : j + 1 ∈ s := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr ((hsm.id_le (j + 1)).trans_lt hj1_lt), hj1_lt⟩
  have hle : j + 1 ≤ j := hsup.symm.trans_ge (Finset.le_sup (f := id) hj1_mem)
  omega

/-- Exact uniqueness characterization of `sparseBlockIdx nSeq m` for `StrictMono nSeq` and
`1 ≤ m`. -/
theorem sparseBlockIdx_eq_iff {nSeq : ℕ → ℕ} (hn : StrictMono nSeq) {m : ℕ} (hm : 1 ≤ m)
    (k : ℕ) :
    sparseBlockIdx nSeq m = k ↔ sparseBlockStart nSeq k < m ∧ m ≤ nSeq k + 1 := by
  refine ⟨fun h ↦ h ▸ sparseBlockIdx_spec hn hm, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  have hspec := sparseBlockIdx_spec hn hm
  have hsm := strictMono_sparseBlockStart hn
  rcases lt_trichotomy (sparseBlockIdx nSeq m) k with hlt | heq | hgt
  · have h1 := hsm.monotone (Nat.succ_le_of_lt hlt)
    rw [sparseBlockStart_succ] at h1; omega
  · exact heq
  · have h1 := hsm.monotone (Nat.succ_le_of_lt hgt)
    rw [sparseBlockStart_succ] at h1; omega

/-- Dyadic integer burst range `Finset.Ico ⌈c * A ^ m⌉₊ ⌈2 * c * A ^ m⌉₊`. -/
noncomputable def sparseBurstRange (c A : ℝ) (m : ℕ) : Finset ℕ :=
  Finset.Ico ⌈c * A ^ m⌉₊ ⌈2 * c * A ^ m⌉₊

theorem sparseBurstRange_def (c A : ℝ) (m : ℕ) :
    sparseBurstRange c A m = Finset.Ico ⌈c * A ^ m⌉₊ ⌈2 * c * A ^ m⌉₊ := rfl

/-- Exact real-band membership equivalence for `sparseBurstRange c A m`. -/
@[simp, grind =] theorem mem_sparseBurstRange_iff {c A : ℝ} {m d : ℕ} :
    d ∈ sparseBurstRange c A m ↔ c * A ^ m ≤ (d : ℝ) ∧ (d : ℝ) < 2 * c * A ^ m := by
  rw [sparseBurstRange_def, Finset.mem_Ico, Nat.ceil_le]
  rcases le_or_gt (2 * c * A ^ m) 0 with hle | hpos
  · rw [Nat.ceil_eq_zero.mpr hle]
    exact ⟨fun ⟨_, h⟩ ↦ absurd h (Nat.not_lt_zero d),
      fun ⟨_, h⟩ ↦ by linarith [Nat.cast_nonneg (α := ℝ) d]⟩
  · rw [Nat.lt_ceil]

/-- Every digit in `sparseBurstRange c A m` is at least `1`. -/
theorem one_le_of_mem_sparseBurstRange {c A : ℝ} {m d : ℕ} (hd : d ∈ sparseBurstRange c A m) :
    1 ≤ d := by
  rw [mem_sparseBurstRange_iff] at hd
  have hpos : (0 : ℝ) < d := by rw [mul_assoc] at hd; linarith
  exact Nat.succ_le_of_lt (Nat.cast_pos.mp hpos)

/-- Every digit in `sparseBurstRange c A m` is at least `2` when `1 < c * A ^ m`. -/
theorem two_le_of_mem_sparseBurstRange {c A : ℝ} {m d : ℕ} (hgt : 1 < c * A ^ m)
    (hd : d ∈ sparseBurstRange c A m) : 2 ≤ d := by
  rw [mem_sparseBurstRange_iff] at hd
  exact Nat.succ_le_of_lt (by exact_mod_cast hgt.trans_le hd.1)

/-- Closed-interval representation of `sparseBurstRange c A m` when `1 ≤ c * A ^ m`. -/
theorem sparseBurstRange_eq_Icc {c A : ℝ} {m : ℕ} (hge : 1 ≤ c * A ^ m) :
    sparseBurstRange c A m = Finset.Icc ⌈c * A ^ m⌉₊ (⌈2 * c * A ^ m⌉₊ - 1) := by
  have hpos2 : 1 ≤ ⌈2 * c * A ^ m⌉₊ := Nat.ceil_pos.mpr (by rw [mul_assoc]; linarith)
  ext d; rw [sparseBurstRange_def, Finset.mem_Ico, Finset.mem_Icc]; omega

/-- Nonemptiness of `sparseBurstRange c A m` when `1 ≤ c * A ^ m`. -/
theorem sparseBurstRange_nonempty {c A : ℝ} {m : ℕ} (hge : 1 ≤ c * A ^ m) :
    (sparseBurstRange c A m).Nonempty :=
  ⟨⌈c * A ^ m⌉₊, mem_sparseBurstRange_iff.mpr ⟨Nat.le_ceil _, by
    rw [mul_assoc]; linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ c * A ^ m)]⟩⟩

/-- Lower cardinality bound `c * A ^ m / 2 ≤ (sparseBurstRange c A m).card` when
`1 ≤ c * A ^ m`. -/
theorem div_two_le_card_sparseBurstRange {c A : ℝ} {m : ℕ} (hge : 1 ≤ c * A ^ m) :
    c * A ^ m / 2 ≤ ((sparseBurstRange c A m).card : ℝ) := by
  have hcard1 : 1 ≤ (sparseBurstRange c A m).card :=
    Finset.card_pos.mpr (sparseBurstRange_nonempty hge)
  rcases le_or_gt (c * A ^ m) 2 with hX2 | hX2
  · have : (1 : ℝ) ≤ (sparseBurstRange c A m).card := by exact_mod_cast hcard1
    linarith
  · rw [sparseBurstRange_def, Nat.card_Ico, mul_assoc]
    have hle : ⌈c * A ^ m⌉₊ ≤ ⌈2 * (c * A ^ m)⌉₊ := Nat.ceil_mono (by linarith)
    rw [Nat.cast_sub hle]
    linarith [Nat.le_ceil (2 * (c * A ^ m)), Nat.ceil_lt_add_one (by linarith : 0 ≤ c * A ^ m)]

/-- Upper cardinality bound `(sparseBurstRange c A m).card ≤ 2 * c * A ^ m` when
`1 ≤ c * A ^ m`. -/
theorem card_sparseBurstRange_le_two_mul {c A : ℝ} {m : ℕ} (hge : 1 ≤ c * A ^ m) :
    ((sparseBurstRange c A m).card : ℝ) ≤ 2 * c * A ^ m := by
  rw [sparseBurstRange_def, Nat.card_Ico, mul_assoc]
  have hle : ⌈c * A ^ m⌉₊ ≤ ⌈2 * (c * A ^ m)⌉₊ := Nat.ceil_mono (by linarith)
  rw [Nat.cast_sub hle]
  linarith [Nat.le_ceil (c * A ^ m), Nat.ceil_lt_add_one (by linarith : 0 ≤ 2 * (c * A ^ m))]

/-- Level-`m` allowed partial-quotient `Finset ℕ` unifying $E$ and $\widetilde{E}$. -/
noncomputable def sparseDigitFinset (nSeq : ℕ → ℕ) (N M : ℕ) (c₁ c₂ A₁ A₂ : ℝ) (m : ℕ) :
    Finset ℕ :=
  @ite _ (∃ k, m = nSeq k) (Classical.propDecidable _) (sparseBurstRange c₁ A₁ m)
    (@ite _ (∃ k, m = nSeq k + 1) (Classical.propDecidable _) (sparseBurstRange c₂ A₂ (m - 1))
      (@ite _ (∃ k, sparsePadStart nSeq N k < m ∧ m < nSeq k) (Classical.propDecidable _) {2}
        (Finset.Icc 1 M)))

theorem sparseDigitFinset_def (nSeq : ℕ → ℕ) (N M : ℕ) (c₁ c₂ A₁ A₂ : ℝ) (m : ℕ) :
    sparseDigitFinset nSeq N M c₁ c₂ A₁ A₂ m =
      @ite _ (∃ k, m = nSeq k) (Classical.propDecidable _) (sparseBurstRange c₁ A₁ m)
        (@ite _ (∃ k, m = nSeq k + 1) (Classical.propDecidable _)
          (sparseBurstRange c₂ A₂ (m - 1))
          (@ite _ (∃ k, sparsePadStart nSeq N k < m ∧ m < nSeq k) (Classical.propDecidable _) {2}
            (Finset.Icc 1 M))) := rfl

/-- Lower integer endpoint of `sparseDigitFinset nSeq N M c₁ c₂ A₁ A₂ m`. -/
noncomputable def sparseDigitLower (nSeq : ℕ → ℕ) (N : ℕ) (c₁ c₂ A₁ A₂ : ℝ) (m : ℕ) : ℕ :=
  @ite _ (∃ k, m = nSeq k) (Classical.propDecidable _) ⌈c₁ * A₁ ^ m⌉₊
    (@ite _ (∃ k, m = nSeq k + 1) (Classical.propDecidable _) ⌈c₂ * A₂ ^ (m - 1)⌉₊
      (@ite _ (∃ k, sparsePadStart nSeq N k < m ∧ m < nSeq k) (Classical.propDecidable _) 2 1))

theorem sparseDigitLower_def (nSeq : ℕ → ℕ) (N : ℕ) (c₁ c₂ A₁ A₂ : ℝ) (m : ℕ) :
    sparseDigitLower nSeq N c₁ c₂ A₁ A₂ m =
      @ite _ (∃ k, m = nSeq k) (Classical.propDecidable _) ⌈c₁ * A₁ ^ m⌉₊
        (@ite _ (∃ k, m = nSeq k + 1) (Classical.propDecidable _) ⌈c₂ * A₂ ^ (m - 1)⌉₊
          (@ite _ (∃ k, sparsePadStart nSeq N k < m ∧ m < nSeq k) (Classical.propDecidable _)
            2 1)) := rfl

/-- Upper integer endpoint of `sparseDigitFinset nSeq N M c₁ c₂ A₁ A₂ m`. -/
noncomputable def sparseDigitUpper (nSeq : ℕ → ℕ) (N M : ℕ) (c₁ c₂ A₁ A₂ : ℝ) (m : ℕ) : ℕ :=
  @ite _ (∃ k, m = nSeq k) (Classical.propDecidable _) (⌈2 * c₁ * A₁ ^ m⌉₊ - 1)
    (@ite _ (∃ k, m = nSeq k + 1) (Classical.propDecidable _) (⌈2 * c₂ * A₂ ^ (m - 1)⌉₊ - 1)
      (@ite _ (∃ k, sparsePadStart nSeq N k < m ∧ m < nSeq k) (Classical.propDecidable _) 2 M))

theorem sparseDigitUpper_def (nSeq : ℕ → ℕ) (N M : ℕ) (c₁ c₂ A₁ A₂ : ℝ) (m : ℕ) :
    sparseDigitUpper nSeq N M c₁ c₂ A₁ A₂ m =
      @ite _ (∃ k, m = nSeq k) (Classical.propDecidable _) (⌈2 * c₁ * A₁ ^ m⌉₊ - 1)
        (@ite _ (∃ k, m = nSeq k + 1) (Classical.propDecidable _) (⌈2 * c₂ * A₂ ^ (m - 1)⌉₊ - 1)
          (@ite _ (∃ k, sparsePadStart nSeq N k < m ∧ m < nSeq k) (Classical.propDecidable _)
            2 M)) := rfl

/-- Every allowed digit in `sparseDigitFinset nSeq N M c₁ c₂ A₁ A₂ m` is at least `1`. -/
theorem one_le_of_mem_sparseDigitFinset {nSeq : ℕ → ℕ} {N M : ℕ} {c₁ c₂ A₁ A₂ : ℝ} {m d : ℕ}
    (hd : d ∈ sparseDigitFinset nSeq N M c₁ c₂ A₁ A₂ m) : 1 ≤ d := by
  rw [sparseDigitFinset_def] at hd
  split_ifs at hd
  · exact one_le_of_mem_sparseBurstRange hd
  · exact one_le_of_mem_sparseBurstRange hd
  · rw [Finset.mem_singleton] at hd; omega
  · exact (Finset.mem_Icc.mp hd).1

private lemma not_exists_nSeq_of_ne_block {nSeq : ℕ → ℕ} {N : ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) {m k : ℕ}
    (hblk : sparseBlockStart nSeq k < m ∧ m ≤ nSeq k + 1) :
    ((∃ j, m = nSeq j) ↔ m = nSeq k) ∧
      ((∃ j, m = nSeq j + 1) ↔ m = nSeq k + 1) ∧
      ((∃ j, sparsePadStart nSeq N j < m ∧ m < nSeq j) ↔
        sparsePadStart nSeq N k < m ∧ m < nSeq k) := by
  have hn := strictMono_of_step_two hstep
  have hm1 : 1 ≤ m := by omega
  have hk_idx : sparseBlockIdx nSeq m = k := (sparseBlockIdx_eq_iff hn hm1 k).mpr hblk
  refine ⟨⟨fun ⟨j, hj⟩ ↦ ?_, fun h ↦ ⟨k, h⟩⟩, ⟨fun ⟨j, hj⟩ ↦ ?_, fun h ↦ ⟨k, h⟩⟩,
    ⟨fun ⟨j, h1, h2⟩ ↦ ?_, fun h ↦ ⟨k, h⟩⟩⟩
  · have hj_blk : sparseBlockStart nSeq j < m ∧ m ≤ nSeq j + 1 :=
      ⟨hj ▸ sparseBlockStart_lt_nSeq h0 hstep j, by omega⟩
    exact (hk_idx ▸ ((sparseBlockIdx_eq_iff hn hm1 j).mpr hj_blk).symm) ▸ hj
  · have hj_blk : sparseBlockStart nSeq j < m ∧ m ≤ nSeq j + 1 := by
      have := sparseBlockStart_lt_nSeq h0 hstep j; omega
    exact (hk_idx ▸ ((sparseBlockIdx_eq_iff hn hm1 j).mpr hj_blk).symm) ▸ hj
  · have hj_blk : sparseBlockStart nSeq j < m ∧ m ≤ nSeq j + 1 :=
      ⟨(sparseBlockStart_le_sparsePadStart nSeq N j).trans_lt h1, by omega⟩
    exact (hk_idx ▸ ((sparseBlockIdx_eq_iff hn hm1 j).mpr hj_blk).symm) ▸ ⟨h1, h2⟩

/-- Evaluation of `sparseDigitFinset` at the first burst index `nSeq k`. -/
@[simp] theorem sparseDigitFinset_nSeq {nSeq : ℕ → ℕ} (N M : ℕ) (c₁ c₂ A₁ A₂ : ℝ) (k : ℕ) :
    sparseDigitFinset nSeq N M c₁ c₂ A₁ A₂ (nSeq k) = sparseBurstRange c₁ A₁ (nSeq k) := by
  have hex : ∃ j, nSeq k = nSeq j := ⟨k, rfl⟩
  simp [sparseDigitFinset_def, hex]

/-- Evaluation of `sparseDigitFinset` at the second burst index `nSeq k + 1`. -/
theorem sparseDigitFinset_nSeq_add_one {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) (N M : ℕ) (c₁ c₂ A₁ A₂ : ℝ) (k : ℕ) :
    sparseDigitFinset nSeq N M c₁ c₂ A₁ A₂ (nSeq k + 1) = sparseBurstRange c₂ A₂ (nSeq k) := by
  have hblk : sparseBlockStart nSeq k < nSeq k + 1 ∧ nSeq k + 1 ≤ nSeq k + 1 :=
    ⟨(sparseBlockStart_lt_nSeq h0 hstep k).trans (Nat.lt_succ_self _), le_rfl⟩
  obtain ⟨h1, _, _⟩ := not_exists_nSeq_of_ne_block (N := N) h0 hstep hblk
  have hnot1 : ¬ ∃ j, nSeq k + 1 = nSeq j := fun h ↦ by have := h1.mp h; omega
  simp [sparseDigitFinset_def, hnot1]

/-- Evaluation of `sparseDigitFinset` on padding indices `sparsePadStart nSeq N k < m < nSeq k`. -/
theorem sparseDigitFinset_of_pad {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) (N M : ℕ) (c₁ c₂ A₁ A₂ : ℝ) {k m : ℕ}
    (hlo : sparsePadStart nSeq N k < m) (hhi : m < nSeq k) :
    sparseDigitFinset nSeq N M c₁ c₂ A₁ A₂ m = {2} := by
  have hblk : sparseBlockStart nSeq k < m ∧ m ≤ nSeq k + 1 :=
    ⟨(sparseBlockStart_le_sparsePadStart nSeq N k).trans_lt hlo, by omega⟩
  obtain ⟨h1, h2, _⟩ := not_exists_nSeq_of_ne_block (N := N) h0 hstep hblk
  have hnot1 : ¬ ∃ j, m = nSeq j := fun h ↦ by have := h1.mp h; omega
  have hnot2 : ¬ ∃ j, m = nSeq j + 1 := fun h ↦ by have := h2.mp h; omega
  have hex3 : ∃ j, sparsePadStart nSeq N j < m ∧ m < nSeq j := ⟨k, hlo, hhi⟩
  simp [sparseDigitFinset_def, hnot1, hnot2, hex3]

/-- Evaluation of `sparseDigitFinset` on word indices
`sparseBlockStart nSeq k < m ≤ sparsePadStart nSeq N k`. -/
theorem sparseDigitFinset_of_word {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) (N M : ℕ) (c₁ c₂ A₁ A₂ : ℝ) {k m : ℕ}
    (hlo : sparseBlockStart nSeq k < m) (hhi : m ≤ sparsePadStart nSeq N k) :
    sparseDigitFinset nSeq N M c₁ c₂ A₁ A₂ m = Finset.Icc 1 M := by
  have hlt_n := sparsePadStart_lt_nSeq h0 hstep N k
  have hblk : sparseBlockStart nSeq k < m ∧ m ≤ nSeq k + 1 := ⟨hlo, by omega⟩
  obtain ⟨h1, h2, h3⟩ := not_exists_nSeq_of_ne_block (N := N) h0 hstep hblk
  have hnot1 : ¬ ∃ j, m = nSeq j := fun h ↦ by have := h1.mp h; omega
  have hnot2 : ¬ ∃ j, m = nSeq j + 1 := fun h ↦ by have := h2.mp h; omega
  have hnot3 : ¬ ∃ j, sparsePadStart nSeq N j < m ∧ m < nSeq j :=
    fun h ↦ by have := (h3.mp h).1; omega
  simp [sparseDigitFinset_def, hnot1, hnot2, hnot3]

/-- Clean four-way block partition of `{m : ℕ | 1 ≤ m}` via `sparseBlockIdx nSeq m`. -/
theorem sparseIndex_four_cases {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) (N : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (sparseBlockStart nSeq (sparseBlockIdx nSeq m) < m ∧
        m ≤ sparsePadStart nSeq N (sparseBlockIdx nSeq m)) ∨
      (sparsePadStart nSeq N (sparseBlockIdx nSeq m) < m ∧
        m < nSeq (sparseBlockIdx nSeq m)) ∨
      m = nSeq (sparseBlockIdx nSeq m) ∨
      m = nSeq (sparseBlockIdx nSeq m) + 1 := by
  have hblk := sparseBlockIdx_spec (strictMono_of_step_two hstep) hm
  have hpad := sparsePadStart_lt_nSeq h0 hstep N (sparseBlockIdx nSeq m)
  omega

/-- Contiguous interval representation `sparseDigitFinset = Finset.Icc lower upper` together with
`1 ≤ lower ≤ upper` at every `m ≥ 1`. -/
theorem sparseDigitFinset_eq_Icc {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) (N : ℕ) {M : ℕ} (hM : 1 ≤ M) {c₁ c₂ A₁ A₂ : ℝ}
    (hc₁ : ∀ k, 1 ≤ c₁ * A₁ ^ nSeq k) (hc₂ : ∀ k, 1 ≤ c₂ * A₂ ^ nSeq k) {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ sparseDigitLower nSeq N c₁ c₂ A₁ A₂ m ∧
      sparseDigitLower nSeq N c₁ c₂ A₁ A₂ m ≤ sparseDigitUpper nSeq N M c₁ c₂ A₁ A₂ m ∧
      sparseDigitFinset nSeq N M c₁ c₂ A₁ A₂ m =
        Finset.Icc (sparseDigitLower nSeq N c₁ c₂ A₁ A₂ m)
          (sparseDigitUpper nSeq N M c₁ c₂ A₁ A₂ m) := by
  have hcases := sparseIndex_four_cases h0 hstep N hm
  have hblk := sparseBlockIdx_spec (strictMono_of_step_two hstep) hm
  generalize hk : sparseBlockIdx nSeq m = k at hcases hblk
  obtain ⟨h1, h2, h3⟩ := not_exists_nSeq_of_ne_block (N := N) h0 hstep hblk
  rcases hcases with ⟨hlo, hhi⟩ | hpad | hm_eq1 | hm_eq2
  · have hlt_n := sparsePadStart_lt_nSeq h0 hstep N k
    have hn1 : ¬ ∃ j, m = nSeq j := fun h ↦ by have := h1.mp h; omega
    have hn2 : ¬ ∃ j, m = nSeq j + 1 := fun h ↦ by have := h2.mp h; omega
    have hn3 : ¬ ∃ j, sparsePadStart nSeq N j < m ∧ m < nSeq j := fun h ↦ by
      have := (h3.mp h).1; omega
    simp [sparseDigitFinset_def, sparseDigitLower_def, sparseDigitUpper_def, hn1, hn2, hn3, hM]
  · have hn1 : ¬ ∃ j, m = nSeq j := fun h ↦ by have := h1.mp h; omega
    have hn2 : ¬ ∃ j, m = nSeq j + 1 := fun h ↦ by have := h2.mp h; omega
    have hx3 : ∃ j, sparsePadStart nSeq N j < m ∧ m < nSeq j := ⟨k, hpad⟩
    simp [sparseDigitFinset_def, sparseDigitLower_def, sparseDigitUpper_def, hn1, hn2, hx3]
  · subst hm_eq1
    have hx1 : ∃ j, nSeq k = nSeq j := ⟨k, rfl⟩
    obtain ⟨d, hd⟩ := sparseBurstRange_nonempty (hc₁ k)
    rw [sparseBurstRange_eq_Icc (hc₁ k), Finset.mem_Icc] at hd
    have hpos : 1 ≤ ⌈c₁ * A₁ ^ nSeq k⌉₊ := Nat.ceil_pos.mpr (by linarith [hc₁ k])
    simp only [sparseDigitFinset_def, sparseDigitLower_def, sparseDigitUpper_def, hx1, ↓reduceIte]
    exact ⟨hpos, by omega, sparseBurstRange_eq_Icc (hc₁ k)⟩
  · subst hm_eq2
    have hn1 : ¬ ∃ j, nSeq k + 1 = nSeq j := fun h ↦ by have := h1.mp h; omega
    have hx2 : ∃ j, nSeq k + 1 = nSeq j + 1 := ⟨k, rfl⟩
    obtain ⟨d, hd⟩ := sparseBurstRange_nonempty (hc₂ k)
    rw [sparseBurstRange_eq_Icc (hc₂ k), Finset.mem_Icc] at hd
    have hpos : 1 ≤ ⌈c₂ * A₂ ^ nSeq k⌉₊ := Nat.ceil_pos.mpr (by linarith [hc₂ k])
    simp only [sparseDigitFinset_def, sparseDigitLower_def, sparseDigitUpper_def, hn1, hx2,
      ↓reduceIte, Nat.add_sub_cancel]
    exact ⟨hpos, by omega, sparseBurstRange_eq_Icc (hc₂ k)⟩

/-- Nonemptiness of `sparseDigitFinset` at every level `m ≥ 1`. -/
theorem sparseDigitFinset_nonempty {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) (N : ℕ) {M : ℕ} (hM : 1 ≤ M) {c₁ c₂ A₁ A₂ : ℝ}
    (hc₁ : ∀ k, 1 ≤ c₁ * A₁ ^ nSeq k) (hc₂ : ∀ k, 1 ≤ c₂ * A₂ ^ nSeq k) {m : ℕ} (hm : 1 ≤ m) :
    (sparseDigitFinset nSeq N M c₁ c₂ A₁ A₂ m).Nonempty := by
  obtain ⟨_, hle, heq⟩ := sparseDigitFinset_eq_Icc h0 hstep N hM hc₁ hc₂ hm
  exact heq ▸ Finset.nonempty_Icc.mpr hle

end BlockAndDigitIndexing

/-! ### Section 2: Contiguous Child-Cylinder Union Engine -/

section DigitCylinderRange

/-- Union of child symbolic cylinders `digitCylinder (Function.update a (n + 1) d) (n + 1)` over a
contiguous integer interval `d ∈ Finset.Icc v V`. -/
def digitCylinderRange (a : ℕ → ℕ) (n v V : ℕ) : Set ℝ :=
  ⋃ d ∈ Finset.Icc v V, digitCylinder (Function.update a (n + 1) d) (n + 1)

theorem digitCylinderRange_def (a : ℕ → ℕ) (n v V : ℕ) :
    digitCylinderRange a n v V =
      ⋃ d ∈ Finset.Icc v V, digitCylinder (Function.update a (n + 1) d) (n + 1) := rfl

/-- Symbolic membership equivalence for `digitCylinderRange a n v V`. -/
@[simp, grind =] theorem mem_digitCylinderRange_iff {a : ℕ → ℕ} {n v V : ℕ} {x : ℝ} :
    x ∈ digitCylinderRange a n v V ↔
      x ∈ digitCylinder a n ∧ v ≤ cfDigit x (n + 1) ∧ cfDigit x (n + 1) ≤ V := by
  rw [digitCylinderRange_def, mem_iUnion₂]
  simp only [Finset.mem_Icc, mem_digitCylinder_iff]
  refine ⟨fun ⟨d, ⟨hd1, hd2⟩, hx01, hdig⟩ ↦ ⟨⟨hx01, fun k hk1 hkn ↦ ?_⟩, ?_⟩,
    fun ⟨⟨hx01, hdig⟩, hv1, hv2⟩ ↦ ⟨cfDigit x (n + 1), ⟨hv1, hv2⟩, hx01, fun k hk1 hkn1 ↦ ?_⟩⟩
  · simpa [show k ≠ n + 1 by omega] using hdig k hk1 (by omega)
  · have h := hdig (n + 1) (by omega) le_rfl
    rw [Function.update_self] at h; omega
  · rcases eq_or_lt_of_le hkn1 with rfl | _
    · simp
    · rw [Function.update_of_ne (by omega)]; exact hdig k hk1 (by omega)

/-- Prefix congruence of `digitCylinderRange a n v V` on `{1, …, n}`. -/
theorem digitCylinderRange_congr {a b : ℕ → ℕ} {n v V : ℕ}
    (h : ∀ j, 1 ≤ j → j ≤ n → a j = b j) :
    digitCylinderRange a n v V = digitCylinderRange b n v V := by
  ext x; simp only [mem_digitCylinderRange_iff, digitCylinder_congr h]

/-- Inclusion `digitCylinderRange a n v V ⊆ digitCylinder a n`. -/
theorem digitCylinderRange_subset_digitCylinder (a : ℕ → ℕ) (n v V : ℕ) :
    digitCylinderRange a n v V ⊆ digitCylinder a n :=
  fun _ hx ↦ (mem_digitCylinderRange_iff.mp hx).1

/-- Borel measurability of `digitCylinderRange a n v V`. -/
theorem measurableSet_digitCylinderRange (a : ℕ → ℕ) (n v V : ℕ) :
    MeasurableSet (digitCylinderRange a n v V) :=
  (Finset.Icc v V).measurableSet_biUnion fun _ _ ↦ measurableSet_digitCylinder _ _

/-- Left endpoint of `digitCylinderRange a n v V`. -/
noncomputable def digitCylinderRangeLeft (a : ℕ → ℕ) (n v V : ℕ) : ℝ :=
  if Even n then
    (((V : ℝ) + 1) * (cfNumSeqInt 0 a n : ℝ) + (cfNumZeroPrev a n : ℝ)) /
      (((V : ℝ) + 1) * (cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ))
  else
    ((v : ℝ) * (cfNumSeqInt 0 a n : ℝ) + (cfNumZeroPrev a n : ℝ)) /
      ((v : ℝ) * (cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ))
theorem digitCylinderRangeLeft_def (a : ℕ → ℕ) (n v V : ℕ) :
    digitCylinderRangeLeft a n v V =
      if Even n then
        (((V : ℝ) + 1) * (cfNumSeqInt 0 a n : ℝ) + (cfNumZeroPrev a n : ℝ)) /
          (((V : ℝ) + 1) * (cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ))
      else
        ((v : ℝ) * (cfNumSeqInt 0 a n : ℝ) + (cfNumZeroPrev a n : ℝ)) /
          ((v : ℝ) * (cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)) := rfl

/-- Right endpoint of `digitCylinderRange a n v V`. -/
noncomputable def digitCylinderRangeRight (a : ℕ → ℕ) (n v V : ℕ) : ℝ :=
  if Even n then
    ((v : ℝ) * (cfNumSeqInt 0 a n : ℝ) + (cfNumZeroPrev a n : ℝ)) /
      ((v : ℝ) * (cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ))
  else
    (((V : ℝ) + 1) * (cfNumSeqInt 0 a n : ℝ) + (cfNumZeroPrev a n : ℝ)) /
      (((V : ℝ) + 1) * (cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ))
theorem digitCylinderRangeRight_def (a : ℕ → ℕ) (n v V : ℕ) :
    digitCylinderRangeRight a n v V =
      if Even n then
        ((v : ℝ) * (cfNumSeqInt 0 a n : ℝ) + (cfNumZeroPrev a n : ℝ)) /
          ((v : ℝ) * (cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ))
      else
        (((V : ℝ) + 1) * (cfNumSeqInt 0 a n : ℝ) + (cfNumZeroPrev a n : ℝ)) /
          (((V : ℝ) + 1) * (cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)) := rfl

private lemma cylinderParamEval_inv_eq {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) {z : ℝ} (hz : 0 < z) :
    cylinderParamEval a n (1 / z) =
      (z * (cfNumSeqInt 0 a n : ℝ) + (cfNumZeroPrev a n : ℝ)) /
        (z * (cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)) := by
  have hq : (0 : ℝ) < cfDenSeq a n := Nat.cast_pos.mpr (cfDenSeq_pos ha)
  have hqp : (0 : ℝ) ≤ cfDenPrev a n := Nat.cast_nonneg _
  rw [cylinderParamEval_def, div_eq_div_iff (cylinderParamEval_den_pos ha (by positivity)).ne'
    (by positivity)]; field_simp [hz.ne']

/-- Parametrization bridge for `digitCylinderRangeLeft`. -/
theorem digitCylinderRangeLeft_eq_param {a : ℕ → ℕ} {n v V : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hv : 1 ≤ v) :
    digitCylinderRangeLeft a n v V =
      if Even n then cylinderParamEval a n (1 / ((V : ℝ) + 1))
      else cylinderParamEval a n (1 / (v : ℝ)) := by
  rw [digitCylinderRangeLeft_def, cylinderParamEval_inv_eq ha (by positivity : (0 : ℝ) < V + 1),
    cylinderParamEval_inv_eq ha (Nat.cast_pos.mpr hv)]

/-- Parametrization bridge for `digitCylinderRangeRight`. -/
theorem digitCylinderRangeRight_eq_param {a : ℕ → ℕ} {n v V : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hv : 1 ≤ v) :
    digitCylinderRangeRight a n v V =
      if Even n then cylinderParamEval a n (1 / (v : ℝ))
      else cylinderParamEval a n (1 / ((V : ℝ) + 1)) := by
  rw [digitCylinderRangeRight_def, cylinderParamEval_inv_eq ha (Nat.cast_pos.mpr hv),
    cylinderParamEval_inv_eq ha (by positivity : (0 : ℝ) < V + 1)]

/-- Exact length formula for `digitCylinderRangeRight - digitCylinderRangeLeft`. -/
theorem digitCylinderRangeRight_sub_left {a : ℕ → ℕ} {n v V : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hv : 1 ≤ v) :
    digitCylinderRangeRight a n v V - digitCylinderRangeLeft a n v V =
      ((V : ℝ) + 1 - (v : ℝ)) /
        (((v : ℝ) * (cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)) *
          (((V : ℝ) + 1) * (cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ))) := by
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hV_pos : (0 : ℝ) < (V : ℝ) + 1 := by positivity
  have hq : (0 : ℝ) < cfDenSeq a n := Nat.cast_pos.mpr (cfDenSeq_pos ha)
  have hqp : (0 : ℝ) ≤ cfDenPrev a n := Nat.cast_nonneg _
  rw [digitCylinderRangeRight_eq_param ha hv, digitCylinderRangeLeft_eq_param ha hv]
  rcases Nat.even_or_odd n with he | ho
  · simp only [he, ↓reduceIte]
    rw [cylinderParamEval_sub ha (by positivity) (by positivity), he.neg_one_pow, one_mul,
      div_eq_div_iff (mul_pos (cylinderParamEval_den_pos ha (by positivity))
        (cylinderParamEval_den_pos ha (by positivity))).ne' (by positivity)]
    field_simp [hv_pos.ne', hV_pos.ne']
  · simp only [Nat.not_even_iff_odd.mpr ho, ↓reduceIte]
    rw [cylinderParamEval_sub ha (by positivity) (by positivity), ho.neg_one_pow, neg_one_mul,
      div_eq_div_iff (mul_pos (cylinderParamEval_den_pos ha (by positivity))
        (cylinderParamEval_den_pos ha (by positivity))).ne' (by positivity)]
    field_simp [hv_pos.ne', hV_pos.ne']; ring

/-- Strict inequality `digitCylinderRangeLeft a n v V < digitCylinderRangeRight a n v V` for
`1 ≤ v ≤ V`. -/
theorem digitCylinderRangeLeft_lt_right {a : ℕ → ℕ} {n v V : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hv : 1 ≤ v) (hvV : v ≤ V) :
    digitCylinderRangeLeft a n v V < digitCylinderRangeRight a n v V := by
  have hq : (0 : ℝ) < cfDenSeq a n := Nat.cast_pos.mpr (cfDenSeq_pos ha)
  have hqp : (0 : ℝ) ≤ cfDenPrev a n := Nat.cast_nonneg _
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hvV_r : (v : ℝ) < (V : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hvV
  have hdiff : 0 < digitCylinderRangeRight a n v V - digitCylinderRangeLeft a n v V := by
    rw [digitCylinderRangeRight_sub_left ha hv]
    exact div_pos (sub_pos.mpr hvV_r) (by positivity)
  linarith

private lemma child_param_step {a : ℕ → ℕ} (n d : ℕ) {t : ℝ} (ht : 0 < (d : ℝ) + t) :
    cylinderParamEval (Function.update a (n + 1) d) (n + 1) t =
      cylinderParamEval a n (((d : ℝ) + t)⁻¹) := by
  have hpos : 0 < (Function.update a (n + 1) d (n + 1) : ℝ) + t := by simpa using ht
  rw [cylinderParamEval_succ _ n hpos, Function.update_self,
    cylinderParamEval_congr (b := a) (fun j _ h2 ↦ by simp [show j ≠ n + 1 by omega]),
    gaussBranch_eq_inv]

private lemma child_cylinder_eq_image_Ioc {a : ℕ → ℕ} {n d : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hd : 1 ≤ d) :
    cylinder (Function.update a (n + 1) d) (n + 1) =
      cylinderParamEval a n '' Set.Ioc (1 / ((d : ℝ) + 1)) (1 / (d : ℝ)) := by
  have had : ∀ j, 1 ≤ j → j ≤ n + 1 → 1 ≤ Function.update a (n + 1) d j := fun j h1 h2 ↦ by
    rcases eq_or_lt_of_le h2 with rfl | _
    · simpa using hd
    · simpa [show j ≠ n + 1 by omega] using ha j h1 (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [cylinder_eq_image had]
  ext x; constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    rw [child_param_step n d (by linarith)]
    exact ⟨((d : ℝ) + t)⁻¹, ⟨by rw [one_div]; exact inv_strictAnti₀ (by linarith) (by linarith),
      by rw [one_div]; exact inv_anti₀ hd_pos (by linarith)⟩, rfl⟩
  · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
    have hu_pos : 0 < u := lt_trans (by positivity) hu1
    have hu2' : u ≤ ((d : ℝ))⁻¹ := by rwa [one_div] at hu2
    have hu1' : (((d : ℝ) + 1))⁻¹ < u := by rwa [one_div] at hu1
    let t : ℝ := u⁻¹ - (d : ℝ)
    refine ⟨t, ⟨sub_nonneg.mpr ((le_inv_comm₀ hd_pos hu_pos).mpr hu2'),
      by have := (inv_lt_comm₀ (by positivity) hu_pos).mp hu1'; dsimp [t]; linarith⟩, ?_⟩
    rw [child_param_step n d (by dsimp [t]; linarith [inv_pos.mpr hu_pos])]
    congr 1; dsimp [t]; rw [add_sub_cancel, inv_inv]

private lemma child_openCylinder_eq_image_Ioo {a : ℕ → ℕ} {n d : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hd : 1 ≤ d) :
    openCylinder (Function.update a (n + 1) d) (n + 1) =
      cylinderParamEval a n '' Set.Ioo (1 / ((d : ℝ) + 1)) (1 / (d : ℝ)) := by
  have had : ∀ j, 1 ≤ j → j ≤ n + 1 → 1 ≤ Function.update a (n + 1) d j := fun j h1 h2 ↦ by
    rcases eq_or_lt_of_le h2 with rfl | _
    · simpa using hd
    · simpa [show j ≠ n + 1 by omega] using ha j h1 (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [openCylinder_eq_image had]
  ext x; constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    rw [child_param_step n d (by linarith)]
    exact ⟨((d : ℝ) + t)⁻¹, ⟨by rw [one_div]; exact inv_strictAnti₀ (by linarith) (by linarith),
      by rw [one_div]; exact inv_strictAnti₀ hd_pos (by linarith)⟩, rfl⟩
  · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
    have hu_pos : 0 < u := lt_trans (by positivity) hu1
    have hu2' : u < ((d : ℝ))⁻¹ := by rwa [one_div] at hu2
    have hu1' : (((d : ℝ) + 1))⁻¹ < u := by rwa [one_div] at hu1
    let t : ℝ := u⁻¹ - (d : ℝ)
    refine ⟨t, ⟨sub_pos.mpr ((lt_inv_comm₀ hd_pos hu_pos).mpr hu2'),
      by have := (inv_lt_comm₀ (by positivity) hu_pos).mp hu1'; dsimp [t]; linarith⟩, ?_⟩
    rw [child_param_step n d (by dsimp [t]; linarith [inv_pos.mpr hu_pos])]
    congr 1; dsimp [t]; rw [add_sub_cancel, inv_inv]

private lemma biUnion_Ioc_inv_eq {v : ℕ} (hv : 1 ≤ v) (V : ℕ) :
    (⋃ d ∈ Finset.Icc v V, Set.Ioc (1 / ((d : ℝ) + 1)) (1 / (d : ℝ))) =
      Set.Ioc (1 / ((V : ℝ) + 1)) (1 / (v : ℝ)) := by
  ext u; simp only [mem_iUnion, Finset.mem_Icc, mem_Ioc, exists_prop]; constructor
  · rintro ⟨d, ⟨hd1, hd2⟩, hu1, hu2⟩
    exact ⟨lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hd2 1)) hu1,
      hu2.trans (one_div_le_one_div_of_le (Nat.cast_pos.mpr hv) (by exact_mod_cast hd1))⟩
  · rintro ⟨hu1, hu2⟩
    have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
    have hu_pos : 0 < u := lt_trans (by positivity) hu1
    have hu2' : u ≤ ((v : ℝ))⁻¹ := by rwa [one_div] at hu2
    have hu1' : (((V : ℝ) + 1))⁻¹ < u := by rwa [one_div] at hu1
    let d : ℕ := ⌊u⁻¹⌋₊
    have hd_ge : v ≤ d := Nat.le_floor ((le_inv_comm₀ hv_pos hu_pos).mpr hu2')
    have hu_inv_lt : u⁻¹ < (V : ℝ) + 1 := (inv_lt_comm₀ (by positivity) hu_pos).mp hu1'
    have hd_le : d ≤ V := by
      have : (d : ℝ) < (V : ℝ) + 1 := (Nat.floor_le (inv_nonneg.mpr hu_pos.le)).trans_lt hu_inv_lt
      have : d < V + 1 := by exact_mod_cast this
      omega
    refine ⟨d, ⟨hd_ge, hd_le⟩, ?_, ?_⟩
    · rw [one_div, inv_lt_comm₀ (by positivity) hu_pos]; exact Nat.lt_floor_add_one u⁻¹
    · rw [one_div, le_inv_comm₀ hu_pos (Nat.cast_pos.mpr (hv.trans hd_ge))]
      exact Nat.floor_le (inv_nonneg.mpr hu_pos.le)

/-- Open-interval inclusion `Set.Ioo L R ⊆ digitCylinderRange a n v V` for `1 ≤ v ≤ V`. -/
theorem Ioo_subset_digitCylinderRange {a : ℕ → ℕ} {n v V : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hv : 1 ≤ v) (hvV : v ≤ V) :
    Set.Ioo (digitCylinderRangeLeft a n v V) (digitCylinderRangeRight a n v V) ⊆
      digitCylinderRange a n v V := by
  intro x hx
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hV_nn : (0 : ℝ) ∈ Ici (0 : ℝ) := le_rfl
  have hV_mem : 1 / ((V : ℝ) + 1) ∈ Ici (0 : ℝ) := show 0 ≤ _ by positivity
  have hv_mem : 1 / (v : ℝ) ∈ Ici (0 : ℝ) := show 0 ≤ _ by positivity
  have h1_mem : (1 : ℝ) ∈ Ici (0 : ℝ) := zero_le_one
  have hv1 : 1 / (v : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hv) hv_pos.le
  rw [digitCylinderRangeLeft_eq_param ha hv, digitCylinderRangeRight_eq_param ha hv] at hx
  have hx_param : ∃ u ∈ Set.Ioo (1 / ((V : ℝ) + 1)) (1 / (v : ℝ)),
      cylinderParamEval a n u = x := by
    rcases Nat.even_or_odd n with he | ho
    · simp only [he, ↓reduceIte, mem_Ioo] at hx
      have hm := strictMonoOn_cylinderParamEval_of_even ha he
      have hsub : x ∈ closedCylinder a n := by
        rw [closedCylinder_def, cylinderLeft_def, cylinderRight_def]
        simp only [he, ↓reduceIte, mem_Icc]
        exact ⟨(hm.monotoneOn hV_nn hV_mem hV_mem).trans hx.1.le,
          hx.2.le.trans (hm.monotoneOn hv_mem h1_mem hv1)⟩
      rw [closedCylinder_eq_image ha] at hsub
      obtain ⟨u, ⟨hu0, _⟩, rfl⟩ := hsub
      exact ⟨u, ⟨by_contra fun h ↦ hx.1.not_ge (hm.monotoneOn hu0 hV_mem (not_lt.mp h)),
        by_contra fun h ↦ hx.2.not_ge (hm.monotoneOn hv_mem hu0 (not_lt.mp h))⟩, rfl⟩
    · simp only [Nat.not_even_iff_odd.mpr ho, ↓reduceIte, mem_Ioo] at hx
      have hm := strictAntiOn_cylinderParamEval_of_odd ha ho
      have hsub : x ∈ closedCylinder a n := by
        rw [closedCylinder_def, cylinderLeft_def, cylinderRight_def]
        simp only [Nat.not_even_iff_odd.mpr ho, ↓reduceIte, mem_Icc]
        exact ⟨(hm.antitoneOn hv_mem h1_mem hv1).trans hx.1.le,
          hx.2.le.trans (hm.antitoneOn hV_nn hV_mem hV_mem)⟩
      rw [closedCylinder_eq_image ha] at hsub
      obtain ⟨u, ⟨hu0, _⟩, rfl⟩ := hsub
      exact ⟨u, ⟨by_contra fun h ↦ hx.2.not_ge (hm.antitoneOn hu0 hV_mem (not_lt.mp h)),
        by_contra fun h ↦ hx.1.not_ge (hm.antitoneOn hv_mem hu0 (not_lt.mp h))⟩, rfl⟩
  obtain ⟨u, hu, rfl⟩ := hx_param
  have hu_ioc : u ∈ Set.Ioc (1 / ((V : ℝ) + 1)) (1 / (v : ℝ)) := ⟨hu.1, hu.2.le⟩
  rw [← biUnion_Ioc_inv_eq hv V, mem_iUnion₂] at hu_ioc
  obtain ⟨d, hd_mem, hdu⟩ := hu_ioc
  have hd1 : 1 ≤ d := hv.trans (Finset.mem_Icc.mp hd_mem).1
  have had : ∀ j, 1 ≤ j → j ≤ n + 1 → 1 ≤ Function.update a (n + 1) d j := fun j h1 h2 ↦ by
    rcases eq_or_lt_of_le h2 with rfl | _
    · simpa using hd1
    · simpa [show j ≠ n + 1 by omega] using ha j h1 (by omega)
  rw [digitCylinderRange_def]
  refine mem_iUnion₂.mpr ⟨d, hd_mem, ?_⟩
  rcases eq_or_lt_of_le hd1 with hd_eq1 | hd_ge2
  · subst hd_eq1
    have hv_eq1 : v = 1 := le_antisymm ((Finset.mem_Icc.mp hd_mem).1) hv
    subst hv_eq1
    rw [digitCylinder_eq_openCylinder_of_eq_one (by omega) had (by simp),
      child_openCylinder_eq_image_Ioo ha le_rfl]
    exact ⟨u, ⟨hdu.1, hu.2⟩, rfl⟩
  · rw [digitCylinder_eq_cylinder_of_two_le (by omega) had (by simp; omega),
      child_cylinder_eq_image_Ioc ha hd1]
    exact ⟨u, hdu, rfl⟩

/-- Closed-interval enclosure `digitCylinderRange a n v V ⊆ Set.Icc L R` for `1 ≤ v ≤ V`. -/
theorem digitCylinderRange_subset_Icc {a : ℕ → ℕ} {n v V : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hv : 1 ≤ v) :
    digitCylinderRange a n v V ⊆
      Set.Icc (digitCylinderRangeLeft a n v V) (digitCylinderRangeRight a n v V) := by
  rw [digitCylinderRange_def]
  refine iUnion₂_subset fun d hd_mem x hx ↦ ?_
  obtain ⟨hdv, hdV⟩ := Finset.mem_Icc.mp hd_mem
  have hd1 : 1 ≤ d := hv.trans hdv
  have had : ∀ j, 1 ≤ j → j ≤ n + 1 → 1 ≤ Function.update a (n + 1) d j := fun j h1 h2 ↦ by
    rcases eq_or_lt_of_le h2 with rfl | _
    · simpa using hd1
    · simpa [show j ≠ n + 1 by omega] using ha j h1 (by omega)
  have hxc := digitCylinder_subset_cylinder had hx
  rw [child_cylinder_eq_image_Ioc ha hd1] at hxc
  obtain ⟨u, ⟨hu1, hu2⟩, rfl⟩ := hxc
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hu_lo : 1 / ((V : ℝ) + 1) ≤ u :=
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hdV 1)).trans
      hu1.le
  have hu_hi : u ≤ 1 / (v : ℝ) :=
    hu2.trans (one_div_le_one_div_of_le hv_pos (by exact_mod_cast hdv))
  have hV_mem : 1 / ((V : ℝ) + 1) ∈ Ici (0 : ℝ) := show 0 ≤ _ by positivity
  have hv_mem : 1 / (v : ℝ) ∈ Ici (0 : ℝ) := show 0 ≤ _ by positivity
  have hu_mem : u ∈ Ici (0 : ℝ) := hV_mem.trans hu_lo
  rw [digitCylinderRangeLeft_eq_param ha hv, digitCylinderRangeRight_eq_param ha hv]
  rcases Nat.even_or_odd n with he | ho
  · simp only [he, ↓reduceIte, mem_Icc]
    have hm := (strictMonoOn_cylinderParamEval_of_even ha he).monotoneOn
    exact ⟨hm hV_mem hu_mem hu_lo, hm hu_mem hv_mem hu_hi⟩
  · simp only [Nat.not_even_iff_odd.mpr ho, ↓reduceIte, mem_Icc]
    have hm := (strictAntiOn_cylinderParamEval_of_odd ha ho).antitoneOn
    exact ⟨hm hu_mem hv_mem hu_hi, hm hV_mem hu_mem hu_lo⟩

private lemma not_irrational_nat_mobius (a : ℕ → ℕ) (n z : ℕ) :
    ¬ Irrational
      (((z : ℝ) * (cfNumSeqInt 0 a n : ℝ) + (cfNumZeroPrev a n : ℝ)) /
        ((z : ℝ) * (cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ))) := by
  let q : ℚ := ((z : ℚ) * (cfNumSeqInt 0 a n : ℚ) + (cfNumZeroPrev a n : ℚ)) /
    ((z : ℚ) * (cfDenSeq a n : ℚ) + (cfDenPrev a n : ℚ))
  exact fun hirr ↦ hirr ⟨q, by push_cast [q]; rfl⟩

section PosRange
variable {a : ℕ → ℕ} {n v V : ℕ} (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hv : 1 ≤ v) (hvV : v ≤ V)
include ha hv hvV

/-- Every irrational `x` in `[digitCylinderRangeLeft, digitCylinderRangeRight]` belongs to
`digitCylinderRange a n v V`. -/
theorem mem_digitCylinderRange_of_irrational {x : ℝ} (hirr : Irrational x)
    (hx : x ∈ Set.Icc (digitCylinderRangeLeft a n v V) (digitCylinderRangeRight a n v V)) :
    x ∈ digitCylinderRange a n v V := by
  have hneL : x ≠ digitCylinderRangeLeft a n v V := fun h ↦ by
    rw [h, digitCylinderRangeLeft_def] at hirr; split_ifs at hirr
    · exact not_irrational_nat_mobius a n (V + 1) (by push_cast; exact hirr)
    · exact not_irrational_nat_mobius a n v hirr
  have hneR : x ≠ digitCylinderRangeRight a n v V := fun h ↦ by
    rw [h, digitCylinderRangeRight_def] at hirr; split_ifs at hirr
    · exact not_irrational_nat_mobius a n v hirr
    · exact not_irrational_nat_mobius a n (V + 1) (by push_cast; exact hirr)
  exact Ioo_subset_digitCylinderRange ha hv hvV
    ⟨lt_of_le_of_ne hx.1 hneL.symm, lt_of_le_of_ne hx.2 hneR⟩

/-- Exact closure `closure (digitCylinderRange a n v V) = Set.Icc L R`. -/
theorem closure_digitCylinderRange :
    closure (digitCylinderRange a n v V) =
      Set.Icc (digitCylinderRangeLeft a n v V) (digitCylinderRangeRight a n v V) :=
  Subset.antisymm (closure_minimal (digitCylinderRange_subset_Icc ha hv) isClosed_Icc)
    ((closure_Ioo (digitCylinderRangeLeft_lt_right ha hv hvV).ne).symm.trans_subset
      (closure_mono (Ioo_subset_digitCylinderRange ha hv hvV)))

/-- Exact Lebesgue measure of `digitCylinderRange a n v V`. -/
theorem volume_digitCylinderRange :
    volume (digitCylinderRange a n v V) = ENNReal.ofReal (((V : ℝ) + 1 - (v : ℝ)) /
      (((v : ℝ) * (cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)) *
        (((V : ℝ) + 1) * (cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)))) := by
  rw [← digitCylinderRangeRight_sub_left ha hv]
  exact le_antisymm ((measure_mono (digitCylinderRange_subset_Icc ha hv)).trans_eq Real.volume_Icc)
    (Real.volume_Ioo.symm.trans_le (measure_mono (Ioo_subset_digitCylinderRange ha hv hvV)))

/-- Exact extended diameter of `digitCylinderRange a n v V`. -/
theorem ediam_digitCylinderRange :
    Metric.ediam (digitCylinderRange a n v V) = ENNReal.ofReal (((V : ℝ) + 1 - (v : ℝ)) /
      (((v : ℝ) * (cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)) *
        (((V : ℝ) + 1) * (cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)))) := by
  rw [← digitCylinderRangeRight_sub_left ha hv]
  exact le_antisymm
    ((Metric.ediam_mono (digitCylinderRange_subset_Icc ha hv)).trans_eq (Real.ediam_Icc _ _))
    ((Real.ediam_Ioo _ _).symm.trans_le
      (Metric.ediam_mono (Ioo_subset_digitCylinderRange ha hv hvV)))

/-- Exact metric diameter of `digitCylinderRange a n v V`. -/
theorem diam_digitCylinderRange :
    Metric.diam (digitCylinderRange a n v V) = ((V : ℝ) + 1 - (v : ℝ)) /
      (((v : ℝ) * (cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)) *
        (((V : ℝ) + 1) * (cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ))) := by
  have hlt := digitCylinderRangeLeft_lt_right ha hv hvV
  rw [Metric.diam, ediam_digitCylinderRange ha hv hvV, ← digitCylinderRangeRight_sub_left ha hv,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hlt.le)]

/-- Universal lower diameter bound valid for all `1 ≤ v ≤ V` (including `V = v`):
`(1 / 8) * ((V + 1 - v) / (v * V * q_n ^ 2)) ≤ Metric.diam (digitCylinderRange a n v V)`. -/
theorem one_div_eight_mul_le_diam_digitCylinderRange :
    (1 / 8 : ℝ) * (((V : ℝ) + 1 - (v : ℝ)) / ((v : ℝ) * (V : ℝ) * (cfDenSeq a n : ℝ) ^ 2)) ≤
      Metric.diam (digitCylinderRange a n v V) := by
  rw [diam_digitCylinderRange ha hv hvV]
  set q : ℝ := (cfDenSeq a n : ℝ); set q' : ℝ := (cfDenPrev a n : ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr (cfDenSeq_pos ha)
  have hq' : 0 ≤ q' := Nat.cast_nonneg _
  have hq_le : q' ≤ q := Nat.cast_le.mpr (cfDenPrev_le_cfDenSeq ha)
  have hv1 : (1 : ℝ) ≤ v := Nat.one_le_cast.mpr hv
  have hV1 : (1 : ℝ) ≤ V := Nat.one_le_cast.mpr (hv.trans hvV)
  have hvV_r : (v : ℝ) < (V : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hvV
  have hden : ((v : ℝ) * q + q') * (((V : ℝ) + 1) * q + q') ≤
      8 * (v : ℝ) * (V : ℝ) * q ^ 2 :=
    (mul_le_mul (show (v : ℝ) * q + q' ≤ 2 * (v : ℝ) * q by nlinarith)
      (show ((V : ℝ) + 1) * q + q' ≤ 4 * (V : ℝ) * q by nlinarith)
      (by positivity) (by positivity)).trans_eq (by ring)
  rw [one_div_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hden (sub_pos.mpr hvV_r).le]

/-- Universal upper diameter bounds for `digitCylinderRange a n v V` (`1 ≤ v ≤ V`). -/
theorem diam_digitCylinderRange_le :
    Metric.diam (digitCylinderRange a n v V) ≤
        ((V : ℝ) + 1 - (v : ℝ)) / ((v : ℝ) * (V : ℝ) * (cfDenSeq a n : ℝ) ^ 2) ∧
      Metric.diam (digitCylinderRange a n v V) < 1 / ((v : ℝ) * (cfDenSeq a n : ℝ) ^ 2) := by
  rw [diam_digitCylinderRange ha hv hvV]
  set q : ℝ := (cfDenSeq a n : ℝ); set q' : ℝ := (cfDenPrev a n : ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr (cfDenSeq_pos ha)
  have hq' : 0 ≤ q' := Nat.cast_nonneg _
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hv1 : (1 : ℝ) ≤ v := Nat.one_le_cast.mpr hv
  have hV1 : (1 : ℝ) ≤ V := Nat.one_le_cast.mpr (hv.trans hvV)
  have hvV_r : (v : ℝ) < (V : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hvV
  have hden_ge : (v : ℝ) * ((V : ℝ) + 1) * q ^ 2 ≤
      ((v : ℝ) * q + q') * (((V : ℝ) + 1) * q + q') := by
    nlinarith [mul_nonneg (show 0 ≤ (v : ℝ) * q by positivity) hq',
      mul_nonneg hq' (show 0 ≤ ((V : ℝ) + 1) * q + q' by positivity)]
  refine ⟨?_, ?_⟩
  · have hden_ge' : (v : ℝ) * (V : ℝ) * q ^ 2 ≤ ((v : ℝ) * q + q') * (((V : ℝ) + 1) * q + q') :=
      (by nlinarith [mul_pos hv_pos (sq_pos_of_pos hq)] :
        (v : ℝ) * (V : ℝ) * q ^ 2 ≤ (v : ℝ) * ((V : ℝ) + 1) * q ^ 2).trans hden_ge
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hden_ge' (sub_pos.mpr hvV_r).le]
  · rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
    exact (by nlinarith [mul_pos hv_pos (sq_pos_of_pos hq)] :
      ((V : ℝ) + 1 - (v : ℝ)) * ((v : ℝ) * q ^ 2) < (v : ℝ) * ((V : ℝ) + 1) * q ^ 2).trans_le
      hden_ge
end PosRange

end DigitCylinderRange

/-! ### Section 3: Symbolic Prefixes, Basic Cylinders, Cantor Set, and Block Coding -/

section CantorSetAndCoding

/-- Symbolic prefix set $D_n$ of sequences whose first `n` partial quotients lie in
`sparseDigitFinset`. -/
def sparsePrefixSet (nSeq : ℕ → ℕ) (N M : ℕ) (c₁ c₂ A₁ A₂ : ℝ) (n : ℕ) : Set (ℕ → ℕ) :=
  {a : ℕ → ℕ | ∀ m, 1 ≤ m → m ≤ n → a m ∈ sparseDigitFinset nSeq N M c₁ c₂ A₁ A₂ m}

theorem sparsePrefixSet_def (nSeq : ℕ → ℕ) (N M : ℕ) (c₁ c₂ A₁ A₂ : ℝ) (n : ℕ) :
    sparsePrefixSet nSeq N M c₁ c₂ A₁ A₂ n =
      {a : ℕ → ℕ | ∀ m, 1 ≤ m → m ≤ n → a m ∈ sparseDigitFinset nSeq N M c₁ c₂ A₁ A₂ m} := rfl
@[simp, grind =] theorem mem_sparsePrefixSet_iff {nSeq : ℕ → ℕ} {N M : ℕ} {c₁ c₂ A₁ A₂ : ℝ}
    {n : ℕ} {a : ℕ → ℕ} :
    a ∈ sparsePrefixSet nSeq N M c₁ c₂ A₁ A₂ n ↔
      ∀ m, 1 ≤ m → m ≤ n → a m ∈ sparseDigitFinset nSeq N M c₁ c₂ A₁ A₂ m := Iff.rfl
@[simp, grind =] theorem sparsePrefixSet_zero (nSeq : ℕ → ℕ) (N M : ℕ) (c₁ c₂ A₁ A₂ : ℝ) :
    sparsePrefixSet nSeq N M c₁ c₂ A₁ A₂ 0 = Set.univ := by
  ext a; simp only [mem_sparsePrefixSet_iff, mem_univ, iff_true]; intro _ h1 h0; omega

/-- Every sequence in `sparsePrefixSet` has positive partial quotients on `{1, …, n}`. -/
theorem one_le_of_mem_sparsePrefixSet {nSeq : ℕ → ℕ} {N M : ℕ} {c₁ c₂ A₁ A₂ : ℝ} {n : ℕ}
    {a : ℕ → ℕ} (ha : a ∈ sparsePrefixSet nSeq N M c₁ c₂ A₁ A₂ n) :
    ∀ m, 1 ≤ m → m ≤ n → 1 ≤ a m :=
  fun m hm1 hmn ↦ one_le_of_mem_sparseDigitFinset (ha m hm1 hmn)

/-- Order-`n` basic cylinder $J_n(a_1, \dots, a_n)$ uniting child `digitCylinder`s over
`d ∈ sparseDigitFinset nSeq N M c₁ c₂ A₁ A₂ (n + 1)`. -/
def sparseBasicCylinder (nSeq : ℕ → ℕ) (N M : ℕ) (c₁ c₂ A₁ A₂ : ℝ) (a : ℕ → ℕ) (n : ℕ) :
    Set ℝ :=
  ⋃ d ∈ sparseDigitFinset nSeq N M c₁ c₂ A₁ A₂ (n + 1),
    digitCylinder (Function.update a (n + 1) d) (n + 1)

theorem sparseBasicCylinder_def (nSeq : ℕ → ℕ) (N M : ℕ) (c₁ c₂ A₁ A₂ : ℝ) (a : ℕ → ℕ)
    (n : ℕ) :
    sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a n =
      ⋃ d ∈ sparseDigitFinset nSeq N M c₁ c₂ A₁ A₂ (n + 1),
        digitCylinder (Function.update a (n + 1) d) (n + 1) := rfl

/-- Symbolic membership equivalence for `sparseBasicCylinder`. -/
@[simp, grind =] theorem mem_sparseBasicCylinder_iff {nSeq : ℕ → ℕ} {N M : ℕ}
    {c₁ c₂ A₁ A₂ : ℝ} {a : ℕ → ℕ} {n : ℕ} {x : ℝ} :
    x ∈ sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a n ↔
      x ∈ digitCylinder a n ∧
        cfDigit x (n + 1) ∈ sparseDigitFinset nSeq N M c₁ c₂ A₁ A₂ (n + 1) := by
  rw [sparseBasicCylinder_def, mem_iUnion₂]
  simp only [mem_digitCylinder_iff]
  refine ⟨fun ⟨d, hd, hx01, hdig⟩ ↦ ⟨⟨hx01, fun k hk1 hkn ↦ ?_⟩, ?_⟩,
    fun ⟨⟨hx01, hdig⟩, hd⟩ ↦ ⟨cfDigit x (n + 1), hd, hx01, fun k hk1 hkn1 ↦ ?_⟩⟩
  · simpa [show k ≠ n + 1 by omega] using hdig k hk1 (by omega)
  · have h := hdig (n + 1) (by omega) le_rfl
    rw [Function.update_self] at h; exact h ▸ hd
  · rcases eq_or_lt_of_le hkn1 with rfl | _
    · simp
    · rw [Function.update_of_ne (by omega)]; exact hdig k hk1 (by omega)

/-- Prefix congruence of `sparseBasicCylinder` on `{1, …, n}`. -/
theorem sparseBasicCylinder_congr {nSeq : ℕ → ℕ} {N M : ℕ} {c₁ c₂ A₁ A₂ : ℝ} {a b : ℕ → ℕ}
    {n : ℕ} (h : ∀ j, 1 ≤ j → j ≤ n → a j = b j) :
    sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a n =
      sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ b n := by
  ext x; simp only [mem_sparseBasicCylinder_iff, digitCylinder_congr h]

/-- Inclusion `sparseBasicCylinder ... a n ⊆ digitCylinder a n`. -/
theorem sparseBasicCylinder_subset_digitCylinder (nSeq : ℕ → ℕ) (N M : ℕ) (c₁ c₂ A₁ A₂ : ℝ)
    (a : ℕ → ℕ) (n : ℕ) :
    sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a n ⊆ digitCylinder a n :=
  fun _ hx ↦ (mem_sparseBasicCylinder_iff.mp hx).1

/-- Borel measurability of `sparseBasicCylinder`. -/
theorem measurableSet_sparseBasicCylinder (nSeq : ℕ → ℕ) (N M : ℕ) (c₁ c₂ A₁ A₂ : ℝ)
    (a : ℕ → ℕ) (n : ℕ) :
    MeasurableSet (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a n) :=
  (sparseDigitFinset nSeq N M c₁ c₂ A₁ A₂ (n + 1)).measurableSet_biUnion
    fun _ _ ↦ measurableSet_digitCylinder _ _

/-- Disjointness of order-`n` basic cylinders for distinct prefixes on `{1, …, n}`. -/
theorem disjoint_sparseBasicCylinder_of_exists_ne {nSeq : ℕ → ℕ} {N M : ℕ} {c₁ c₂ A₁ A₂ : ℝ}
    {a b : ℕ → ℕ} {n : ℕ} (hne : ∃ k, 1 ≤ k ∧ k ≤ n ∧ a k ≠ b k) :
    Disjoint (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a n)
      (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ b n) :=
  (disjoint_digitCylinder_of_exists_ne hne).mono
    (sparseBasicCylinder_subset_digitCylinder nSeq N M c₁ c₂ A₁ A₂ a n)
    (sparseBasicCylinder_subset_digitCylinder nSeq N M c₁ c₂ A₁ A₂ b n)

section BlockBasicCylinders
variable {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0) (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1))
include h0 hstep

/-- Exact identification of `sparseBasicCylinder` with `digitCylinderRange` over
`[sparseDigitLower, sparseDigitUpper]`. -/
theorem sparseBasicCylinder_eq_digitCylinderRange (N : ℕ) {M : ℕ} (hM : 1 ≤ M) {c₁ c₂ A₁ A₂ : ℝ}
    (hc₁ : ∀ k, 1 ≤ c₁ * A₁ ^ nSeq k) (hc₂ : ∀ k, 1 ≤ c₂ * A₂ ^ nSeq k) (a : ℕ → ℕ) (n : ℕ) :
    sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a n =
      digitCylinderRange a n (sparseDigitLower nSeq N c₁ c₂ A₁ A₂ (n + 1))
        (sparseDigitUpper nSeq N M c₁ c₂ A₁ A₂ (n + 1)) := by
  obtain ⟨_, _, heq⟩ := sparseDigitFinset_eq_Icc h0 hstep N hM hc₁ hc₂ (m := n + 1) (by omega)
  rw [sparseBasicCylinder_def, heq, digitCylinderRange_def]

/-- Exact closure of `sparseBasicCylinder`. -/
theorem closure_sparseBasicCylinder (N : ℕ) {M : ℕ} (hM : 1 ≤ M) {c₁ c₂ A₁ A₂ : ℝ}
    (hc₁ : ∀ k, 1 ≤ c₁ * A₁ ^ nSeq k) (hc₂ : ∀ k, 1 ≤ c₂ * A₂ ^ nSeq k) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    closure (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a n) =
      Set.Icc
        (digitCylinderRangeLeft a n (sparseDigitLower nSeq N c₁ c₂ A₁ A₂ (n + 1))
          (sparseDigitUpper nSeq N M c₁ c₂ A₁ A₂ (n + 1)))
        (digitCylinderRangeRight a n (sparseDigitLower nSeq N c₁ c₂ A₁ A₂ (n + 1))
          (sparseDigitUpper nSeq N M c₁ c₂ A₁ A₂ (n + 1))) := by
  obtain ⟨hv, hvV, _⟩ := sparseDigitFinset_eq_Icc h0 hstep N hM hc₁ hc₂ (m := n + 1) (by omega)
  rw [sparseBasicCylinder_eq_digitCylinderRange h0 hstep N hM hc₁ hc₂,
    closure_digitCylinderRange ha hv hvV]

/-- Exact Lebesgue measure of `sparseBasicCylinder`. -/
theorem volume_sparseBasicCylinder (N : ℕ) {M : ℕ} (hM : 1 ≤ M) {c₁ c₂ A₁ A₂ : ℝ}
    (hc₁ : ∀ k, 1 ≤ c₁ * A₁ ^ nSeq k) (hc₂ : ∀ k, 1 ≤ c₂ * A₂ ^ nSeq k) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    let v := sparseDigitLower nSeq N c₁ c₂ A₁ A₂ (n + 1)
    let V := sparseDigitUpper nSeq N M c₁ c₂ A₁ A₂ (n + 1)
    volume (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a n) =
      ENNReal.ofReal (((V : ℝ) + 1 - (v : ℝ)) /
        (((v : ℝ) * (cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)) *
          (((V : ℝ) + 1) * (cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)))) := by
  obtain ⟨hv, hvV, _⟩ := sparseDigitFinset_eq_Icc h0 hstep N hM hc₁ hc₂ (m := n + 1) (by omega)
  rw [sparseBasicCylinder_eq_digitCylinderRange h0 hstep N hM hc₁ hc₂,
    volume_digitCylinderRange ha hv hvV]

/-- Exact metric diameter of `sparseBasicCylinder`. -/
theorem diam_sparseBasicCylinder (N : ℕ) {M : ℕ} (hM : 1 ≤ M) {c₁ c₂ A₁ A₂ : ℝ}
    (hc₁ : ∀ k, 1 ≤ c₁ * A₁ ^ nSeq k) (hc₂ : ∀ k, 1 ≤ c₂ * A₂ ^ nSeq k) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    let v := sparseDigitLower nSeq N c₁ c₂ A₁ A₂ (n + 1)
    let V := sparseDigitUpper nSeq N M c₁ c₂ A₁ A₂ (n + 1)
    Metric.diam (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a n) =
      ((V : ℝ) + 1 - (v : ℝ)) /
        (((v : ℝ) * (cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)) *
          (((V : ℝ) + 1) * (cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ))) := by
  obtain ⟨hv, hvV, _⟩ := sparseDigitFinset_eq_Icc h0 hstep N hM hc₁ hc₂ (m := n + 1) (by omega)
  rw [sparseBasicCylinder_eq_digitCylinderRange h0 hstep N hM hc₁ hc₂,
    diam_digitCylinderRange ha hv hvV]
end BlockBasicCylinders

/-- Supporting sparse Cantor set unifying $E$ (when `N ∣ sparseGapLen nSeq k`) and
$\widetilde{E}$. -/
def sparseCantorSet (nSeq : ℕ → ℕ) (N M : ℕ) (c₁ c₂ A₁ A₂ : ℝ) : Set ℝ :=
  {x ∈ Set.Ico (0 : ℝ) 1 |
    ∀ m, 1 ≤ m → cfDigit x m ∈ sparseDigitFinset nSeq N M c₁ c₂ A₁ A₂ m}
theorem sparseCantorSet_def (nSeq : ℕ → ℕ) (N M : ℕ) (c₁ c₂ A₁ A₂ : ℝ) :
    sparseCantorSet nSeq N M c₁ c₂ A₁ A₂ =
      {x ∈ Set.Ico (0 : ℝ) 1 |
        ∀ m, 1 ≤ m → cfDigit x m ∈ sparseDigitFinset nSeq N M c₁ c₂ A₁ A₂ m} := rfl
@[simp, grind =] theorem mem_sparseCantorSet_iff {nSeq : ℕ → ℕ} {N M : ℕ} {c₁ c₂ A₁ A₂ x : ℝ} :
    x ∈ sparseCantorSet nSeq N M c₁ c₂ A₁ A₂ ↔
      x ∈ Set.Ico (0 : ℝ) 1 ∧
        ∀ m, 1 ≤ m → cfDigit x m ∈ sparseDigitFinset nSeq N M c₁ c₂ A₁ A₂ m := Iff.rfl

/-- Inclusion `sparseCantorSet ⊆ [0, 1)`. -/
theorem sparseCantorSet_subset_Ico (nSeq : ℕ → ℕ) (N M : ℕ) (c₁ c₂ A₁ A₂ : ℝ) :
    sparseCantorSet nSeq N M c₁ c₂ A₁ A₂ ⊆ Set.Ico (0 : ℝ) 1 := fun _ hx ↦ hx.1

/-- Borel measurability of `sparseCantorSet`. -/
theorem measurableSet_sparseCantorSet (nSeq : ℕ → ℕ) (N M : ℕ) (c₁ c₂ A₁ A₂ : ℝ) :
    MeasurableSet (sparseCantorSet nSeq N M c₁ c₂ A₁ A₂) := by
  have heq : sparseCantorSet nSeq N M c₁ c₂ A₁ A₂ = Set.Ico (0 : ℝ) 1 ∩
      ⋂ (m : ℕ) (_ : 1 ≤ m),
        (cfDigit · m) ⁻¹' (sparseDigitFinset nSeq N M c₁ c₂ A₁ A₂ m : Set ℕ) := by
    ext x; simp [sparseCantorSet_def]
  rw [heq]
  exact measurableSet_Ico.inter <| MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
    (Finset.measurableSet _).preimage (measurable_cfDigit m)

/-- Every element of `sparseCantorSet` is irrational. -/
theorem irrational_of_mem_sparseCantorSet {nSeq : ℕ → ℕ} {N M : ℕ} {c₁ c₂ A₁ A₂ x : ℝ}
    (hx : x ∈ sparseCantorSet nSeq N M c₁ c₂ A₁ A₂) : Irrational x :=
  irrational_of_one_le_cfDigit hx.1 fun m hm ↦ one_le_of_mem_sparseDigitFinset (hx.2 m hm)

/-- Every `x ∈ sparseCantorSet` has `cfDigit x ∈ sparsePrefixSet n` and
`x ∈ sparseBasicCylinder (cfDigit x) n`. -/
theorem mem_sparseBasicCylinder_cfDigit {nSeq : ℕ → ℕ} {N M : ℕ} {c₁ c₂ A₁ A₂ x : ℝ}
    (hx : x ∈ sparseCantorSet nSeq N M c₁ c₂ A₁ A₂) (n : ℕ) :
    cfDigit x ∈ sparsePrefixSet nSeq N M c₁ c₂ A₁ A₂ n ∧
      x ∈ sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ (cfDigit x) n :=
  ⟨fun m hm _ ↦ hx.2 m hm,
    mem_sparseBasicCylinder_iff.mpr ⟨⟨hx.1, fun _ _ _ ↦ rfl⟩, hx.2 (n + 1) (by omega)⟩⟩

/-- Exact Cantor-level intersection representation
`sparseCantorSet = ⋂ n ≥ 1, ⋃ a ∈ sparsePrefixSet n, sparseBasicCylinder a n`. -/
theorem sparseCantorSet_eq_iInter_biUnion (nSeq : ℕ → ℕ) (N M : ℕ) (c₁ c₂ A₁ A₂ : ℝ) :
    sparseCantorSet nSeq N M c₁ c₂ A₁ A₂ =
      ⋂ (n : ℕ) (_ : 1 ≤ n), ⋃ a ∈ sparsePrefixSet nSeq N M c₁ c₂ A₁ A₂ n,
        sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a n := by
  ext x; simp only [mem_sparseCantorSet_iff, mem_iInter, mem_iUnion, exists_prop]
  refine ⟨fun hx n _ ↦ ⟨cfDigit x, mem_sparseBasicCylinder_cfDigit hx n⟩, fun hall ↦ ?_⟩
  obtain ⟨a₁, ha₁, hx₁⟩ := hall 1 le_rfl
  rw [mem_sparseBasicCylinder_iff] at hx₁
  refine ⟨hx₁.1.1, fun m hm ↦ ?_⟩
  rcases eq_or_lt_of_le hm with rfl | _
  · rw [hx₁.1.2 1 le_rfl le_rfl]; exact ha₁ 1 le_rfl le_rfl
  · obtain ⟨a, _, hxa⟩ := hall (m - 1) (by omega)
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ m)] using (mem_sparseBasicCylinder_iff.mp hxa).2

/-- Inclusion `sparseCantorSet nSeq N M c₁ c₂ A₁ A₂ ⊆ consecBandSet c₁ c₂ A₁ A₂`. -/
theorem sparseCantorSet_subset_consecBandSet {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) (N M : ℕ) (c₁ c₂ A₁ A₂ : ℝ) :
    sparseCantorSet nSeq N M c₁ c₂ A₁ A₂ ⊆ consecBandSet c₁ c₂ A₁ A₂ := by
  have hn := strictMono_of_step_two hstep
  intro x hx; refine ⟨hx.1, frequently_atTop.mpr fun K ↦ ⟨nSeq K, hn.id_le K, ?_⟩⟩
  have h1 := hx.2 (nSeq K) (h0.trans (hn.monotone (Nat.zero_le K)))
  rw [sparseDigitFinset_nSeq, mem_sparseBurstRange_iff] at h1
  have h2 := hx.2 (nSeq K + 1) (by omega)
  rw [sparseDigitFinset_nSeq_add_one h0 hstep, mem_sparseBurstRange_iff] at h2
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- Product block space parametrizing all `N`-words and burst digit pairs of `sparseCantorSet`. -/
abbrev SparseBlockSpace (nSeq : ℕ → ℕ) (N M : ℕ) (c₁ c₂ A₁ A₂ : ℝ) : Type :=
  ∀ k : ℕ,
    (Fin (sparseWordCount nSeq N k) → {u : Fin N → ℕ // ∀ i, u i ∈ Set.Icc 1 M}) ×
      sparseBurstRange c₁ A₁ (nSeq k) × sparseBurstRange c₂ A₂ (nSeq k)

/-- Digit extracted at index `m` from block `k`'s factor tuple. -/
def sparseCodeBlockAt (nSeq : ℕ → ℕ) (N k : ℕ) {M : ℕ} {c₁ c₂ A₁ A₂ : ℝ}
    (b : (Fin (sparseWordCount nSeq N k) → {u : Fin N → ℕ // ∀ i, u i ∈ Set.Icc 1 M}) ×
      sparseBurstRange c₁ A₁ (nSeq k) × sparseBurstRange c₂ A₂ (nSeq k)) (m : ℕ) : ℕ :=
  if m = nSeq k then b.2.1.1
  else if m = nSeq k + 1 then b.2.2.1
  else if h : (m - (sparseBlockStart nSeq k + 1)) / N < sparseWordCount nSeq N k ∧
      (m - (sparseBlockStart nSeq k + 1)) % N < N then
    ((b.1 ⟨_, h.1⟩).1 ⟨_, h.2⟩)
  else 2

/-- Digit sequence assembled block-by-block from `ω : SparseBlockSpace` (with padding digits
equal to `2`). -/
def sparseCodeDigits (nSeq : ℕ → ℕ) (N : ℕ) {M : ℕ} {c₁ c₂ A₁ A₂ : ℝ}
    (ω : SparseBlockSpace nSeq N M c₁ c₂ A₁ A₂) (m : ℕ) : ℕ :=
  if m = 0 then 0
  else sparseCodeBlockAt nSeq N (sparseBlockIdx nSeq m) (ω (sparseBlockIdx nSeq m)) m
theorem sparseCodeDigits_def (nSeq : ℕ → ℕ) (N : ℕ) {M : ℕ} {c₁ c₂ A₁ A₂ : ℝ}
    (ω : SparseBlockSpace nSeq N M c₁ c₂ A₁ A₂) (m : ℕ) :
    sparseCodeDigits nSeq N ω m = if m = 0 then 0
      else sparseCodeBlockAt nSeq N (sparseBlockIdx nSeq m) (ω (sparseBlockIdx nSeq m)) m := rfl
@[simp, grind =] theorem sparseCodeDigits_zero (nSeq : ℕ → ℕ) (N : ℕ) {M : ℕ}
    {c₁ c₂ A₁ A₂ : ℝ} (ω : SparseBlockSpace nSeq N M c₁ c₂ A₁ A₂) :
    sparseCodeDigits nSeq N ω 0 = 0 := rfl

private lemma sparseCodeDigits_eq_blockAt {nSeq : ℕ → ℕ} {N M k m : ℕ} {c₁ c₂ A₁ A₂ : ℝ}
    (ω : SparseBlockSpace nSeq N M c₁ c₂ A₁ A₂) (hm0 : m ≠ 0) (hk : sparseBlockIdx nSeq m = k) :
    sparseCodeDigits nSeq N ω m = sparseCodeBlockAt nSeq N k (ω k) m := by
  simp only [sparseCodeDigits_def, hm0, ↓reduceIte]; cases hk; rfl

/-- Unconditional positivity `1 ≤ sparseCodeDigits nSeq N ω m` for `1 ≤ m`. -/
theorem one_le_sparseCodeDigits (nSeq : ℕ → ℕ) (N : ℕ) {M : ℕ} {c₁ c₂ A₁ A₂ : ℝ}
    (ω : SparseBlockSpace nSeq N M c₁ c₂ A₁ A₂) {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ sparseCodeDigits nSeq N ω m := by
  rw [sparseCodeDigits_eq_blockAt ω (by omega) rfl]; dsimp [sparseCodeBlockAt]
  split_ifs with h1 h2 h3
  · exact one_le_of_mem_sparseBurstRange (ω _).2.1.2
  · exact one_le_of_mem_sparseBurstRange (ω _).2.2.2
  · exact (((ω _).1 ⟨_, h3.1⟩).2 ⟨_, h3.2⟩).1
  · omega

/-- Evaluation map `ω ↦ infEvalInt 0 (sparseCodeDigits nSeq N ω)` from `SparseBlockSpace` into
`ℝ`. -/
noncomputable def sparseBlockEval (nSeq : ℕ → ℕ) (N : ℕ) {M : ℕ} {c₁ c₂ A₁ A₂ : ℝ}
    (ω : SparseBlockSpace nSeq N M c₁ c₂ A₁ A₂) : ℝ :=
  infEvalInt 0 (sparseCodeDigits nSeq N ω)

theorem sparseBlockEval_def (nSeq : ℕ → ℕ) (N : ℕ) {M : ℕ} {c₁ c₂ A₁ A₂ : ℝ}
    (ω : SparseBlockSpace nSeq N M c₁ c₂ A₁ A₂) :
    sparseBlockEval nSeq N ω = infEvalInt 0 (sparseCodeDigits nSeq N ω) := rfl

/-- Measurability of `sparseCodeDigits` with respect to the product measurable space. -/
theorem measurable_sparseCodeDigits (nSeq : ℕ → ℕ) (N M : ℕ) (c₁ c₂ A₁ A₂ : ℝ) :
    Measurable
      (sparseCodeDigits nSeq N (M := M) (c₁ := c₁) (c₂ := c₂) (A₁ := A₁) (A₂ := A₂)) := by
  refine measurable_pi_iff.mpr fun m ↦ ?_
  by_cases hm : m = 0
  · subst hm; exact measurable_const
  · have heq : (fun ω : SparseBlockSpace nSeq N M c₁ c₂ A₁ A₂ ↦ sparseCodeDigits nSeq N ω m) =
        fun ω ↦ sparseCodeBlockAt nSeq N (sparseBlockIdx nSeq m) (ω (sparseBlockIdx nSeq m)) m :=
      funext fun ω ↦ sparseCodeDigits_eq_blockAt ω hm rfl
    rw [heq]
    exact (measurable_of_countable
      (fun b ↦ sparseCodeBlockAt nSeq N (sparseBlockIdx nSeq m) b m)).comp
      (measurable_pi_apply (sparseBlockIdx nSeq m))

/-- Measurability of `sparseBlockEval` from `SparseBlockSpace` into `ℝ`. -/
theorem measurable_sparseBlockEval (nSeq : ℕ → ℕ) (N M : ℕ) (c₁ c₂ A₁ A₂ : ℝ) :
    Measurable
      (sparseBlockEval nSeq N (M := M) (c₁ := c₁) (c₂ := c₂) (A₁ := A₁) (A₂ := A₂)) := by
  have hm_fin : ∀ n : ℕ, Measurable
      (fun ω : SparseBlockSpace nSeq N M c₁ c₂ A₁ A₂ ↦
        finEvalInt 0 (sparseCodeDigits nSeq N ω) n) := fun n ↦ by
    let g : (Fin n → ℕ) → ℝ := fun u ↦ finEvalInt 0 (gaussWordSeq u) n
    have hproj : Measurable (fun ω : SparseBlockSpace nSeq N M c₁ c₂ A₁ A₂ ↦
        fun i : Fin n ↦ sparseCodeDigits nSeq N ω (i.1 + 1)) :=
      measurable_pi_iff.mpr fun i ↦
        (measurable_pi_apply (i.1 + 1)).comp (measurable_sparseCodeDigits nSeq N M c₁ c₂ A₁ A₂)
    have heq : (fun ω : SparseBlockSpace nSeq N M c₁ c₂ A₁ A₂ ↦
        finEvalInt 0 (sparseCodeDigits nSeq N ω) n) =
        g ∘ fun ω i ↦ sparseCodeDigits nSeq N ω (i.1 + 1) :=
      funext fun ω ↦ finEvalInt_congr 0 fun j hj1 hjn ↦ by
        rw [gaussWordSeq_of_mem _ hj1 hjn]; simp [Nat.sub_add_cancel hj1]
    rw [heq]
    exact (measurable_of_countable g).comp hproj
  exact measurable_of_tendsto_metrizable hm_fin (tendsto_pi_nhds.mpr fun ω ↦
    tendsto_finEvalInt 0 fun m hm ↦ one_le_sparseCodeDigits nSeq N ω hm)

/-- Evaluation of `sparseCodeDigits` at `nSeq k`. -/
@[simp] theorem sparseCodeDigits_nSeq {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) (N : ℕ) {M : ℕ} {c₁ c₂ A₁ A₂ : ℝ}
    (ω : SparseBlockSpace nSeq N M c₁ c₂ A₁ A₂) (k : ℕ) :
    sparseCodeDigits nSeq N ω (nSeq k) = (ω k).2.1.1 := by
  have hn := strictMono_of_step_two hstep
  have hm : 1 ≤ nSeq k := h0.trans (hn.monotone (Nat.zero_le k))
  have hk : sparseBlockIdx nSeq (nSeq k) = k := (sparseBlockIdx_eq_iff hn hm k).mpr
    ⟨sparseBlockStart_lt_nSeq h0 hstep k, Nat.le_succ _⟩
  rw [sparseCodeDigits_eq_blockAt ω (by omega) hk]; simp [sparseCodeBlockAt]

/-- Evaluation of `sparseCodeDigits` at `nSeq k + 1`. -/
@[simp] theorem sparseCodeDigits_nSeq_add_one {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) (N : ℕ) {M : ℕ} {c₁ c₂ A₁ A₂ : ℝ}
    (ω : SparseBlockSpace nSeq N M c₁ c₂ A₁ A₂) (k : ℕ) :
    sparseCodeDigits nSeq N ω (nSeq k + 1) = (ω k).2.2.1 := by
  have hn := strictMono_of_step_two hstep
  have hk : sparseBlockIdx nSeq (nSeq k + 1) = k := (sparseBlockIdx_eq_iff hn (by omega) k).mpr
    ⟨(sparseBlockStart_lt_nSeq h0 hstep k).trans (Nat.lt_succ_self _), le_rfl⟩
  rw [sparseCodeDigits_eq_blockAt ω (by omega) hk]; simp [sparseCodeBlockAt]

/-- Evaluation of `sparseCodeDigits` at the `j`-th letter of the `i`-th `N`-word in block `k`. -/
@[simp] theorem sparseCodeDigits_word {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) {N : ℕ} (hN : 1 ≤ N) {M : ℕ} {c₁ c₂ A₁ A₂ : ℝ}
    (ω : SparseBlockSpace nSeq N M c₁ c₂ A₁ A₂) (k : ℕ) (i : Fin (sparseWordCount nSeq N k))
    (j : Fin N) :
    sparseCodeDigits nSeq N ω (sparseBlockStart nSeq k + i.1 * N + j.1 + 1) =
      ((ω k).1 i).1 j := by
  set m := sparseBlockStart nSeq k + i.1 * N + j.1 + 1
  have hn := strictMono_of_step_two hstep
  have hij_lt : i.1 * N + j.1 < sparseWordCount nSeq N k * N := by
    calc i.1 * N + j.1 < i.1 * N + N := Nat.add_lt_add_left j.2 _
      _ = (i.1 + 1) * N := by ring
      _ ≤ sparseWordCount nSeq N k * N := Nat.mul_le_mul_right N (Nat.succ_le_of_lt i.2)
  have hm_pad : m ≤ sparsePadStart nSeq N k := by rw [sparsePadStart_def]; omega
  have hpad_lt := sparsePadStart_lt_nSeq h0 hstep N k
  have hk : sparseBlockIdx nSeq m = k := (sparseBlockIdx_eq_iff hn (by omega) k).mpr
    ⟨by omega, by omega⟩
  have hpos : m - (sparseBlockStart nSeq k + 1) = i.1 * N + j.1 := by omega
  have hdiv : (i.1 * N + j.1) / N = i.1 := by
    rw [mul_comm, Nat.mul_add_div hN, Nat.div_eq_zero_iff.mpr (Or.inr j.2), add_zero]
  have hmod : (i.1 * N + j.1) % N = j.1 := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
  have hne1 : m ≠ nSeq k := by omega
  have hne2 : m ≠ nSeq k + 1 := by omega
  rw [sparseCodeDigits_eq_blockAt ω (by omega) hk]
  simp [sparseCodeBlockAt, hne1, hne2, hpos, hdiv, hmod]

/-- Evaluation of `sparseCodeDigits` on padding indices `sparsePadStart nSeq N k < m < nSeq k`. -/
theorem sparseCodeDigits_of_pad {nSeq : ℕ → ℕ}
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) {N : ℕ} (hN : 1 ≤ N) {M : ℕ} {c₁ c₂ A₁ A₂ : ℝ}
    (ω : SparseBlockSpace nSeq N M c₁ c₂ A₁ A₂) {k m : ℕ}
    (hlo : sparsePadStart nSeq N k < m) (hhi : m < nSeq k) :
    sparseCodeDigits nSeq N ω m = 2 := by
  have hn := strictMono_of_step_two hstep
  have hk : sparseBlockIdx nSeq m = k := (sparseBlockIdx_eq_iff hn (by omega) k).mpr
    ⟨(sparseBlockStart_le_sparsePadStart nSeq N k).trans_lt hlo, by omega⟩
  have hge : sparseWordCount nSeq N k * N ≤ m - (sparseBlockStart nSeq k + 1) := by
    rw [sparsePadStart_def] at hlo; omega
  have hdiv_ge : sparseWordCount nSeq N k ≤ (m - (sparseBlockStart nSeq k + 1)) / N :=
    (Nat.le_div_iff_mul_le hN).mpr hge
  rw [sparseCodeDigits_eq_blockAt ω (by omega) hk]; dsimp [sparseCodeBlockAt]
  split_ifs with h1 h2 h3 <;> [omega; omega; omega; rfl]

private lemma exists_word_pos_of_le_pad {nSeq : ℕ → ℕ} {N k m : ℕ} (hN : 1 ≤ N)
    (hlo : sparseBlockStart nSeq k < m) (hhi : m ≤ sparsePadStart nSeq N k) :
    ∃ (i : Fin (sparseWordCount nSeq N k)) (j : Fin N),
      m = sparseBlockStart nSeq k + i.1 * N + j.1 + 1 := by
  let pos := m - (sparseBlockStart nSeq k + 1)
  have hpos_lt : pos < sparseWordCount nSeq N k * N := by
    rw [sparsePadStart_def] at hhi; dsimp [pos]; omega
  refine ⟨⟨pos / N, (Nat.div_lt_iff_lt_mul hN).mpr hpos_lt⟩, ⟨pos % N, Nat.mod_lt _ hN⟩, ?_⟩
  have hdiv := Nat.div_add_mod pos N
  dsimp [pos] at hdiv ⊢; rw [mul_comm] at hdiv; omega

/-- Every `sparseCodeDigits nSeq N ω` has allowed digits at all levels `m ≥ 1`. -/
theorem sparseCodeDigits_mem_sparseDigitFinset {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) {N : ℕ} (hN : 1 ≤ N) {M : ℕ} {c₁ c₂ A₁ A₂ : ℝ}
    (ω : SparseBlockSpace nSeq N M c₁ c₂ A₁ A₂) {m : ℕ} (hm : 1 ≤ m) :
    sparseCodeDigits nSeq N ω m ∈ sparseDigitFinset nSeq N M c₁ c₂ A₁ A₂ m := by
  have hcases := sparseIndex_four_cases h0 hstep N hm
  generalize sparseBlockIdx nSeq m = k at hcases
  rcases hcases with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | hm1 | hm2
  · rw [sparseDigitFinset_of_word h0 hstep N M c₁ c₂ A₁ A₂ hlo hhi]
    obtain ⟨i, j, rfl⟩ := exists_word_pos_of_le_pad hN hlo hhi
    rw [sparseCodeDigits_word h0 hstep hN ω k i j, Finset.mem_Icc]
    exact ((ω k).1 i).2 j
  · rw [sparseDigitFinset_of_pad h0 hstep N M c₁ c₂ A₁ A₂ hlo hhi,
      sparseCodeDigits_of_pad hstep hN ω hlo hhi, Finset.mem_singleton]
  · rw [hm1, sparseDigitFinset_nSeq, sparseCodeDigits_nSeq h0 hstep N ω k]; exact (ω k).2.1.2
  · rw [hm2, sparseDigitFinset_nSeq_add_one h0 hstep, sparseCodeDigits_nSeq_add_one h0 hstep N ω k]
    exact (ω k).2.2.2

/-- Digit recovery `cfDigit (sparseBlockEval nSeq N ω) m = sparseCodeDigits nSeq N ω m`
for `1 ≤ m`. -/
theorem cfDigit_sparseBlockEval (nSeq : ℕ → ℕ) (N : ℕ) {M : ℕ} {c₁ c₂ A₁ A₂ : ℝ}
    (ω : SparseBlockSpace nSeq N M c₁ c₂ A₁ A₂) {m : ℕ} (hm : 1 ≤ m) :
    cfDigit (sparseBlockEval nSeq N ω) m = sparseCodeDigits nSeq N ω m :=
  cfDigit_infEvalInt_zero (fun _ hj ↦ one_le_sparseCodeDigits nSeq N ω hj) hm

/-- Every `sparseBlockEval nSeq N ω` belongs to `sparseCantorSet`. -/
theorem sparseBlockEval_mem_sparseCantorSet {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) {N : ℕ} (hN : 1 ≤ N) {M : ℕ} {c₁ c₂ A₁ A₂ : ℝ}
    (ω : SparseBlockSpace nSeq N M c₁ c₂ A₁ A₂) :
    sparseBlockEval nSeq N ω ∈ sparseCantorSet nSeq N M c₁ c₂ A₁ A₂ := by
  have ha : ∀ j, 1 ≤ j → 1 ≤ sparseCodeDigits nSeq N ω j :=
    fun _ hj ↦ one_le_sparseCodeDigits nSeq N ω hj
  refine ⟨⟨(infEvalInt_zero_pos ha).le, infEvalInt_zero_lt_one ha⟩, fun m hm ↦ ?_⟩
  rw [cfDigit_sparseBlockEval nSeq N ω hm]
  exact sparseCodeDigits_mem_sparseDigitFinset h0 hstep hN ω hm

/-- Inverse block decoder mapping `x : sparseCantorSet` to `SparseBlockSpace`. -/
noncomputable def sparseBlockDecode {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) (N : ℕ) {M : ℕ} {c₁ c₂ A₁ A₂ : ℝ}
    (x : sparseCantorSet nSeq N M c₁ c₂ A₁ A₂) :
    SparseBlockSpace nSeq N M c₁ c₂ A₁ A₂ := fun k ↦
  (fun i ↦ ⟨fun j ↦ cfDigit x.1 (sparseBlockStart nSeq k + i.1 * N + j.1 + 1), fun j ↦ by
      have hij_lt : i.1 * N + j.1 < sparseWordCount nSeq N k * N := by
        calc i.1 * N + j.1 < i.1 * N + N := Nat.add_lt_add_left j.2 _
          _ = (i.1 + 1) * N := by ring
          _ ≤ sparseWordCount nSeq N k * N := Nat.mul_le_mul_right N (Nat.succ_le_of_lt i.2)
      have hm := x.2.2 (sparseBlockStart nSeq k + i.1 * N + j.1 + 1) (by omega)
      rw [sparseDigitFinset_of_word h0 hstep N M c₁ c₂ A₁ A₂ (k := k) (by omega)
        (by rw [sparsePadStart_def]; omega), Finset.mem_Icc] at hm
      exact hm⟩,
    ⟨cfDigit x.1 (nSeq k), by
      have hm := x.2.2 (nSeq k)
        (h0.trans ((strictMono_of_step_two hstep).monotone (Nat.zero_le k)))
      rwa [sparseDigitFinset_nSeq] at hm⟩,
    ⟨cfDigit x.1 (nSeq k + 1), by
      have hm := x.2.2 (nSeq k + 1) (by omega)
      rwa [sparseDigitFinset_nSeq_add_one h0 hstep] at hm⟩)

/-- Exact bijection between `SparseBlockSpace` and `sparseCantorSet` via `sparseBlockEval`. -/
noncomputable def sparseBlockEquiv {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) {N : ℕ} (hN : 1 ≤ N) (M : ℕ) (c₁ c₂ A₁ A₂ : ℝ) :
    SparseBlockSpace nSeq N M c₁ c₂ A₁ A₂ ≃ sparseCantorSet nSeq N M c₁ c₂ A₁ A₂ where
  toFun ω := ⟨sparseBlockEval nSeq N ω, sparseBlockEval_mem_sparseCantorSet h0 hstep hN ω⟩
  invFun := sparseBlockDecode h0 hstep N
  left_inv ω := by
    ext k : 1
    refine Prod.ext (funext fun i ↦ Subtype.ext (funext fun j ↦ ?_))
      (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · dsimp [sparseBlockDecode]
      rw [cfDigit_sparseBlockEval nSeq N ω (by omega), sparseCodeDigits_word h0 hstep hN ω k i j]
    · dsimp [sparseBlockDecode]
      have hm : 1 ≤ nSeq k := h0.trans ((strictMono_of_step_two hstep).monotone (Nat.zero_le k))
      rw [cfDigit_sparseBlockEval nSeq N ω hm, sparseCodeDigits_nSeq h0 hstep N ω k]
    · dsimp [sparseBlockDecode]
      rw [cfDigit_sparseBlockEval nSeq N ω (by omega),
        sparseCodeDigits_nSeq_add_one h0 hstep N ω k]
  right_inv x := by
    ext
    dsimp only [sparseBlockEval_def]
    have hx_pos := (irrational_iff_forall_one_le_cfDigit x.2.1).mp
      (irrational_of_mem_sparseCantorSet x.2)
    have hdig_eq : ∀ m, 1 ≤ m → sparseCodeDigits nSeq N (sparseBlockDecode h0 hstep N x) m =
        cfDigit x.1 m := fun m hm ↦ by
      have hcases := sparseIndex_four_cases h0 hstep N hm
      generalize sparseBlockIdx nSeq m = k at hcases
      rcases hcases with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | hm1 | hm2
      · obtain ⟨i, j, rfl⟩ := exists_word_pos_of_le_pad hN hlo hhi
        rw [sparseCodeDigits_word h0 hstep hN _ k i j]; rfl
      · rw [sparseCodeDigits_of_pad hstep hN _ hlo hhi]
        have hm_mem := x.2.2 m hm
        rw [sparseDigitFinset_of_pad h0 hstep N M c₁ c₂ A₁ A₂ hlo hhi,
          Finset.mem_singleton] at hm_mem
        exact hm_mem.symm
      · rw [hm1, sparseCodeDigits_nSeq h0 hstep N _ k]; rfl
      · rw [hm2, sparseCodeDigits_nSeq_add_one h0 hstep N _ k]; rfl
    have heval : infEvalInt 0 (sparseCodeDigits nSeq N (sparseBlockDecode h0 hstep N x)) =
        infEvalInt 0 (cfDigit x.1) := by
      simp only [infEvalInt_def]; congr 1; ext n
      exact finEvalInt_congr 0 fun m hm _ ↦ hdig_eq m hm
    rw [heval, ← eq_infEvalInt_of_one_le_cfDigit x.2.1 hx_pos]

@[simp] theorem coe_sparseBlockEquiv_apply {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) {N : ℕ} (hN : 1 ≤ N) (M : ℕ) (c₁ c₂ A₁ A₂ : ℝ)
    (ω : SparseBlockSpace nSeq N M c₁ c₂ A₁ A₂) :
    ((sparseBlockEquiv h0 hstep hN M c₁ c₂ A₁ A₂ ω : sparseCantorSet nSeq N M c₁ c₂ A₁ A₂) : ℝ) =
      sparseBlockEval nSeq N ω := rfl

/-- Injectivity of `sparseBlockEval` on `SparseBlockSpace`. -/
theorem injective_sparseBlockEval {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) {N : ℕ} (hN : 1 ≤ N) (M : ℕ) (c₁ c₂ A₁ A₂ : ℝ) :
    Function.Injective
      (sparseBlockEval nSeq N (M := M) (c₁ := c₁) (c₂ := c₂) (A₁ := A₁) (A₂ := A₂)) :=
  Subtype.val_injective.comp (sparseBlockEquiv h0 hstep hN M c₁ c₂ A₁ A₂).injective

/-- Exact range identity `Set.range (sparseBlockEval nSeq N) = sparseCantorSet`. -/
theorem range_sparseBlockEval {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) {N : ℕ} (hN : 1 ≤ N) (M : ℕ) (c₁ c₂ A₁ A₂ : ℝ) :
    Set.range (sparseBlockEval nSeq N (M := M) (c₁ := c₁) (c₂ := c₂) (A₁ := A₁) (A₂ := A₂)) =
      sparseCantorSet nSeq N M c₁ c₂ A₁ A₂ := by
  ext x
  refine ⟨fun ⟨ω, hω⟩ ↦ hω ▸ sparseBlockEval_mem_sparseCantorSet h0 hstep hN ω, fun hx ↦ ?_⟩
  refine ⟨(sparseBlockEquiv h0 hstep hN M c₁ c₂ A₁ A₂).symm ⟨x, hx⟩, ?_⟩
  exact congrArg Subtype.val ((sparseBlockEquiv h0 hstep hN M c₁ c₂ A₁ A₂).apply_symm_apply ⟨x, hx⟩)

/-- Exact cylinder preimage characterization under `sparseBlockEval` for
`Measure.infinitePi` pushforwards. -/
theorem preimage_sparseBlockEval_sparseBasicCylinder {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) {N : ℕ} (hN : 1 ≤ N) (M : ℕ) (c₁ c₂ A₁ A₂ : ℝ)
    (a : ℕ → ℕ) (n : ℕ) :
    (sparseBlockEval nSeq N (M := M) (c₁ := c₁) (c₂ := c₂) (A₁ := A₁) (A₂ := A₂)) ⁻¹'
        sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a n =
      {ω | ∀ m, 1 ≤ m → m ≤ n → sparseCodeDigits nSeq N ω m = a m} := by
  ext ω
  simp only [mem_preimage, mem_sparseBasicCylinder_iff, mem_digitCylinder_iff, mem_ofPred_eq]
  have hmem := sparseBlockEval_mem_sparseCantorSet h0 hstep hN ω
  refine ⟨fun ⟨⟨_, hd⟩, _⟩ m hm1 hmn ↦ ?_, fun hd ↦ ⟨⟨hmem.1, fun m hm1 hmn ↦ ?_⟩,
    hmem.2 (n + 1) (by omega)⟩⟩
  · rw [← cfDigit_sparseBlockEval nSeq N ω hm1, hd m hm1 hmn]
  · rw [cfDigit_sparseBlockEval nSeq N ω hm1, hd m hm1 hmn]

/-- Padding-slot invariance: for any `n` with `sparsePadStart nSeq N k ≤ n < nSeq k` and
`a ∈ sparsePrefixSet n`, the preimage of `sparseBasicCylinder a n` under `sparseBlockEval` equals
the preimage at `sparsePadStart nSeq N k`. -/
theorem preimage_sparseBlockEval_eq_of_pad {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) {N : ℕ} (hN : 1 ≤ N) (M : ℕ) (c₁ c₂ A₁ A₂ : ℝ)
    {k n : ℕ} (hlo : sparsePadStart nSeq N k ≤ n) (hhi : n < nSeq k) {a : ℕ → ℕ}
    (ha : a ∈ sparsePrefixSet nSeq N M c₁ c₂ A₁ A₂ n) :
    (sparseBlockEval nSeq N (M := M) (c₁ := c₁) (c₂ := c₂) (A₁ := A₁) (A₂ := A₂)) ⁻¹'
        sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a n =
      (sparseBlockEval nSeq N (M := M) (c₁ := c₁) (c₂ := c₂) (A₁ := A₁) (A₂ := A₂)) ⁻¹'
        sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (sparsePadStart nSeq N k) := by
  rw [preimage_sparseBlockEval_sparseBasicCylinder h0 hstep hN M c₁ c₂ A₁ A₂ a n,
    preimage_sparseBlockEval_sparseBasicCylinder h0 hstep hN M c₁ c₂ A₁ A₂ a _]
  ext ω; simp only [mem_ofPred_eq]
  refine ⟨fun h m hm1 hmp ↦ h m hm1 (hmp.trans hlo), fun h m hm1 hmn ↦ ?_⟩
  rcases le_or_gt m (sparsePadStart nSeq N k) with hle | hgt
  · exact h m hm1 hle
  · have ham := ha m hm1 hmn
    rw [sparseDigitFinset_of_pad h0 hstep N M c₁ c₂ A₁ A₂ hgt (hmn.trans_lt hhi),
      Finset.mem_singleton] at ham
    rw [sparseCodeDigits_of_pad hstep hN ω hgt (hmn.trans_lt hhi), ham]

/-- Extracted `i`-th length-`N` word in block `k` from a digit sequence `a : ℕ → ℕ`. -/
def sparseExtractedWord (a : ℕ → ℕ) (nSeq : ℕ → ℕ) (N k : ℕ)
    (i : Fin (sparseWordCount nSeq N k)) : Fin N → ℕ :=
  fun j ↦ a (sparseBlockStart nSeq k + i.1 * N + j.1 + 1)

theorem sparseExtractedWord_def (a : ℕ → ℕ) (nSeq : ℕ → ℕ) (N k : ℕ)
    (i : Fin (sparseWordCount nSeq N k)) :
    sparseExtractedWord a nSeq N k i =
      fun j ↦ a (sparseBlockStart nSeq k + i.1 * N + j.1 + 1) := rfl

@[simp] theorem sparseExtractedWord_sparseCodeDigits {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) {N : ℕ} (hN : 1 ≤ N) {M : ℕ} {c₁ c₂ A₁ A₂ : ℝ}
    (ω : SparseBlockSpace nSeq N M c₁ c₂ A₁ A₂) (k : ℕ) (i : Fin (sparseWordCount nSeq N k)) :
    sparseExtractedWord (sparseCodeDigits nSeq N ω) nSeq N k i = ((ω k).1 i).1 := by
  ext j; simp [sparseExtractedWord_def, sparseCodeDigits_word h0 hstep hN ω k i j]

end CantorSetAndCoding

end Papers.arxiv_2208_09091
