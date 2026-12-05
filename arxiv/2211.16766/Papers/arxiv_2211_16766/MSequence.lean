module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyan Jing, Aixian Zhang, Keqin Feng,
   "Arithmetic autocorrelation distribution of binary $m$-sequences", arXiv:2211.16766 (v1),
   https://arxiv.org/abs/2211.16766v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.MSequence.Basic
public import Papers.arxiv_2211_16766.BinarySeq
public import Papers.arxiv_2211_16766.PrimitiveBasis

/-!
# Binary $m$-Sequences, Shift Spaces, Pattern Distribution, and Block Counts

Foundational theory of binary $m$-sequences $s_\lambda = \mathrm{Tr}(\pi^\lambda)$ of period
$n = 2^m - 1$ over $\mathbb{F}_2$ (`main.tex`, Sections 1 and 3):

1. **Sequence definition and shifts**: `Papers.arxiv_2211_16766.mSeq`,
   `Papers.arxiv_2211_16766.mSeq_def`, `Papers.arxiv_2211_16766.mSeq_apply`,
   `Papers.arxiv_2211_16766.seqShift_cyclicEvalMap`, `Papers.arxiv_2211_16766.seqShift_mSeq`,
   `Papers.arxiv_2211_16766.seqShift_mSeq_apply`.
2. **Shift-space linearity**: `Papers.arxiv_2211_16766.range_seqShift_eq_image_Iio`,
   `Papers.arxiv_2211_16766.mSeq_shiftSpace_eq_cyclicEvalCode`,
   `Papers.arxiv_2211_16766.span_mSeq_shiftSpace_eq_cyclicEvalCode`,
   `Papers.arxiv_2211_16766.finrank_mSeq_shiftSpace`, and
   `Papers.arxiv_2211_16766.mSeq_add_seqShift_eq`.
3. **Uniform pattern distribution**: `Papers.arxiv_2211_16766.patternCount_mSeq`.
4. **Ideal classical autocorrelation and minimal period**:
   `Papers.arxiv_2211_16766.classicalAutocorr_mSeq` and
   `Papers.arxiv_2211_16766.hasMinimalPeriod_mSeq`.
5. **Trace-equation block counts**:
   `Papers.arxiv_2211_16766.blockTypeCount_mSeq_eq_natCard_nonzero`,
   `Papers.arxiv_2211_16766.blockTypeCount_mSeq_add_eq_natCard_nonzero`,
   `Papers.arxiv_2211_16766.blockTypeCount_mSeq_zero_add`, and
   `Papers.arxiv_2211_16766.blockTypeCount_mSeq_one_add`.
6. **Window block-count identities and `(1, 0)` column witness**:
   `Papers.arxiv_2211_16766.blockTypeCount_mSeq_eq_zero_of_le`,
   `Papers.arxiv_2211_16766.sum_blockTypeCount_mSeq`,
   `Papers.arxiv_2211_16766.sum_blockTypeCount_mSeq_zero`,
   `Papers.arxiv_2211_16766.sum_blockTypeCount_mSeq_one`,
   `Papers.arxiv_2211_16766.pairG_mSeq_eq`, and
   `Papers.arxiv_2211_16766.exists_col_one_zero_mSeq_shift`.
7. **Canonical binary $m$-sequence bridge**:
   `Papers.arxiv_2211_16766.periodicExtend_mSeq_apply` and
   `Papers.arxiv_2211_16766.isBinaryMSequence_periodicExtend_mSeq`.

## Main declarations

* `Papers.arxiv_2211_16766.mSeq`, `Papers.arxiv_2211_16766.mSeq_def`,
  `Papers.arxiv_2211_16766.mSeq_apply`, `Papers.arxiv_2211_16766.seqShift_cyclicEvalMap`,
  `Papers.arxiv_2211_16766.seqShift_mSeq`, `Papers.arxiv_2211_16766.seqShift_mSeq_apply`.
* `Papers.arxiv_2211_16766.range_seqShift_eq_image_Iio`,
  `Papers.arxiv_2211_16766.mSeq_shiftSpace_eq_cyclicEvalCode`,
  `Papers.arxiv_2211_16766.span_mSeq_shiftSpace_eq_cyclicEvalCode`,
  `Papers.arxiv_2211_16766.finrank_mSeq_shiftSpace`,
  `Papers.arxiv_2211_16766.mSeq_add_seqShift_eq`.
* `Papers.arxiv_2211_16766.patternCount_mSeq`,
  `Papers.arxiv_2211_16766.classicalAutocorr_mSeq`,
  `Papers.arxiv_2211_16766.hasMinimalPeriod_mSeq`.
* `Papers.arxiv_2211_16766.blockTypeCount_mSeq_eq_natCard_nonzero`,
  `Papers.arxiv_2211_16766.blockTypeCount_mSeq_add_eq_natCard_nonzero`,
  `Papers.arxiv_2211_16766.blockTypeCount_mSeq_zero_add`,
  `Papers.arxiv_2211_16766.blockTypeCount_mSeq_one_add`.
* `Papers.arxiv_2211_16766.blockTypeCount_mSeq_eq_zero_of_le`,
  `Papers.arxiv_2211_16766.sum_blockTypeCount_mSeq`,
  `Papers.arxiv_2211_16766.sum_blockTypeCount_mSeq_zero`,
  `Papers.arxiv_2211_16766.sum_blockTypeCount_mSeq_one`,
  `Papers.arxiv_2211_16766.pairG_mSeq_eq`,
  `Papers.arxiv_2211_16766.exists_col_one_zero_mSeq_shift`.
* `Papers.arxiv_2211_16766.periodicExtend_mSeq_apply`,
  `Papers.arxiv_2211_16766.isBinaryMSequence_periodicExtend_mSeq`.

## Source correspondence

* `main.tex`:
  * Section 1 (`\label{sec1}`, `L143–L170`): `Papers.arxiv_2211_16766.mSeq`,
    `Papers.arxiv_2211_16766.seqShift_mSeq`,
    `Papers.arxiv_2211_16766.mSeq_shiftSpace_eq_cyclicEvalCode`,
    `Papers.arxiv_2211_16766.span_mSeq_shiftSpace_eq_cyclicEvalCode`,
    `Papers.arxiv_2211_16766.finrank_mSeq_shiftSpace`,
    `Papers.arxiv_2211_16766.mSeq_add_seqShift_eq`,
    `Papers.arxiv_2211_16766.patternCount_mSeq`,
    `Papers.arxiv_2211_16766.classicalAutocorr_mSeq`,
    `Papers.arxiv_2211_16766.hasMinimalPeriod_mSeq`,
    `Papers.arxiv_2211_16766.periodicExtend_mSeq_apply`,
    `Papers.arxiv_2211_16766.isBinaryMSequence_periodicExtend_mSeq`.
  * Section 3 (`\label{sec3}`, `L545–L640`, Eqs. `(4)`–`(5)`):
    `Papers.arxiv_2211_16766.blockTypeCount_mSeq_add_eq_natCard_nonzero`,
    `Papers.arxiv_2211_16766.blockTypeCount_mSeq_zero_add`,
    `Papers.arxiv_2211_16766.blockTypeCount_mSeq_one_add`,
    `Papers.arxiv_2211_16766.blockTypeCount_mSeq_eq_zero_of_le`,
    `Papers.arxiv_2211_16766.sum_blockTypeCount_mSeq`,
    `Papers.arxiv_2211_16766.sum_blockTypeCount_mSeq_zero`,
    `Papers.arxiv_2211_16766.sum_blockTypeCount_mSeq_one`,
    `Papers.arxiv_2211_16766.pairG_mSeq_eq`,
    `Papers.arxiv_2211_16766.exists_col_one_zero_mSeq_shift`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_16766

open Finset PaperLib TauCeti

/-! ### Private `ZMod 2` and counting helpers -/

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have h : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
  exact h x

private lemma zmod_two_eq_iff_add_eq_zero (x y : ZMod 2) : x = y ↔ x + y = 0 := by
  have h : ∀ a b : ZMod 2, a = b ↔ a + b = 0 := by decide
  exact h x y

private lemma zmod_two_add_eq_one_iff (x y : ZMod 2) :
    x + y = 1 ↔ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := by
  have h : ∀ a b : ZMod 2, a + b = 1 ↔ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
  exact h x y

private lemma zmod_two_ne_iff_eq_one_sub (x y : ZMod 2) : x ≠ y ↔ y = 1 - x := by
  have h : ∀ a b : ZMod 2, a ≠ b ↔ b = 1 - a := by decide
  exact h x y

private lemma zmod_two_ne_one_sub (x : ZMod 2) : x ≠ 1 - x := by
  have h : ∀ y : ZMod 2, y ≠ 1 - y := by decide
  exact h x

private lemma neg_one_pow_zmod_two_val (x : ZMod 2) :
    (-1 : ℤ) ^ x.val = if x = 0 then 1 else -1 := by
  have h : ∀ y : ZMod 2, (-1 : ℤ) ^ y.val = if y = 0 then 1 else -1 := by decide
  exact h x

private lemma finrank_pos_of_field {F : Type*} [Field F] [Algebra (ZMod 2) F] [Finite F]
    {m : ℕ} (hF : Module.finrank (ZMod 2) F = m) : 0 < m :=
  hF ▸ Module.finrank_pos

private lemma two_pow_sub_one_pos {m : ℕ} (hm : 0 < m) : 0 < 2 ^ m - 1 :=
  Nat.sub_pos_of_lt (Nat.one_lt_two_pow hm.ne')

private lemma natCard_subtype_ne_zero_add_one {F : Type*} [Zero F] [Finite F]
    {P : F → Prop} (hP0 : P 0) :
    Nat.card { x : F // x ≠ 0 ∧ P x } + 1 = Nat.card { x : F // P x } := by
  classical
  let e : { x : F // P x } ≃ Option { x : F // x ≠ 0 ∧ P x } :=
    { toFun := fun x ↦ if hx : x.1 = 0 then none else some ⟨x.1, hx, x.2⟩
      invFun := fun o ↦ match o with
        | none => ⟨0, hP0⟩
        | some x => ⟨x.1, x.2.2⟩
      left_inv := fun x ↦ by
        by_cases hx : x.1 = 0
        · simp [hx, Subtype.ext_iff]
        · simp [hx]
      right_inv := fun o ↦ by
        cases o with
        | none => simp
        | some x => simp [x.2.1] }
  have := Fintype.ofFinite { x : F // x ≠ 0 ∧ P x }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card (α := Option { x : F // x ≠ 0 ∧ P x }),
    Fintype.card_option, Nat.card_eq_fintype_card]

private noncomputable def primitivePowEquivNeZero {F : Type*} [Field F] [Algebra (ZMod 2) F]
    [Finite F] {m : ℕ} (hF : Module.finrank (ZMod 2) F = m) {π : F}
    (hπ : IsPrimitiveRoot π (2 ^ m - 1)) :
    Fin (2 ^ m - 1) ≃ { x : F // x ≠ 0 } :=
  let hm : 0 < m := finrank_pos_of_field hF
  let hn : 2 ^ m - 1 ≠ 0 := (two_pow_sub_one_pos hm).ne'
  let hπ0 : π ≠ 0 := hπ.ne_zero hn
  let f : Fin (2 ^ m - 1) → { x : F // x ≠ 0 } := fun i ↦ ⟨π ^ (i : ℕ), pow_ne_zero _ hπ0⟩
  have hf_inj : Function.Injective f := fun i j hij ↦
    Fin.ext (hπ.pow_inj i.isLt j.isLt (congrArg Subtype.val hij))
  have hcard : Fintype.card (Fin (2 ^ m - 1)) = Nat.card { x : F // x ≠ 0 } := by
    classical
    have hne0 : Nat.card { x : F // x ≠ 0 ∧ True } + 1 = Nat.card { x : F // True } :=
      natCard_subtype_ne_zero_add_one trivial
    have e1 : { x : F // x ≠ 0 ∧ True } ≃ { x : F // x ≠ 0 } :=
      Equiv.subtypeEquivRight fun _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, trivial⟩⟩
    have e2 : { x : F // True } ≃ F := Equiv.subtypeUnivEquiv fun _ ↦ trivial
    rw [Nat.card_congr e1, Nat.card_congr e2, natCard_eq_two_pow_of_finrank hF] at hne0
    rw [Fintype.card_fin]
    omega
  Equiv.ofBijective f (by
    classical
    have := Fintype.ofFinite { x : F // x ≠ 0 }
    exact (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf_inj, by rw [hcard, Nat.card_eq_fintype_card]⟩)

private lemma exists_pow_eq_of_ne_zero {F : Type*} [Field F] [Algebra (ZMod 2) F] [Finite F]
    {m : ℕ} (hF : Module.finrank (ZMod 2) F = m) {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1))
    {u : F} (hu : u ≠ 0) :
    ∃ τ : ℕ, τ < 2 ^ m - 1 ∧ π ^ τ = u := by
  let i := (primitivePowEquivNeZero hF hπ).symm ⟨u, hu⟩
  refine ⟨i.1, i.2, ?_⟩
  exact congrArg Subtype.val ((primitivePowEquivNeZero hF hπ).apply_symm_apply ⟨u, hu⟩)

private lemma card_filter_eq_natCard_nonzero {F : Type*} [Field F] [Algebra (ZMod 2) F]
    [Finite F] {m : ℕ} (hF : Module.finrank (ZMod 2) F = m) {π : F}
    (hπ : IsPrimitiveRoot π (2 ^ m - 1))
    (P : Fin (2 ^ m - 1) → Prop) [DecidablePred P] (Q : F → Prop)
    (hPQ : ∀ i : Fin (2 ^ m - 1), P i ↔ Q (π ^ (i : ℕ))) :
    (Finset.univ.filter P).card = Nat.card { x : F // x ≠ 0 ∧ Q x } := by
  classical
  let e : Fin (2 ^ m - 1) ≃ { x : F // x ≠ 0 } := primitivePowEquivNeZero hF hπ
  let e1 : { i : Fin (2 ^ m - 1) // i ∈ Finset.univ.filter P } ≃
      { x : { x : F // x ≠ 0 } // Q x.1 } :=
    { toFun := fun i ↦ ⟨e i.1, (hPQ i.1).mp (Finset.mem_filter.mp i.2).2⟩
      invFun := fun x ↦ ⟨e.symm x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hPQ (e.symm x.1)]
        have hv : (e (e.symm x.1) : F) = x.1.1 := congrArg Subtype.val (e.apply_symm_apply x.1)
        change Q (e (e.symm x.1) : F)
        rw [hv]
        exact x.2⟩⟩
      left_inv := fun i ↦ Subtype.ext (e.symm_apply_apply i.1)
      right_inv := fun x ↦ Subtype.ext (e.apply_symm_apply x.1) }
  let e2 : { x : { x : F // x ≠ 0 } // Q x.1 } ≃ { x : F // x ≠ 0 ∧ Q x } :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr e1, Nat.card_congr e2]

/-! ### Binary $m$-sequences and cyclic shifts -/

section MSequenceDef

variable {F : Type*} [Field F] [Algebra (ZMod 2) F]

/-- The binary `m`-sequence of length `n` generated by `π : F`, defined as the trace evaluation
`i ↦ Algebra.trace (ZMod 2) F (π ^ (i : ℕ))`. -/
noncomputable def mSeq (π : F) (n : ℕ) : Fin n → ZMod 2 :=
  cyclicEvalMap n π (Algebra.trace (ZMod 2) F) 1

/-- Definitional equation for `mSeq`. -/
theorem mSeq_def (π : F) (n : ℕ) :
    mSeq π n = cyclicEvalMap n π (Algebra.trace (ZMod 2) F) 1 := by rfl

/-- Coordinate evaluation of `mSeq`. -/
@[simp, grind =]
theorem mSeq_apply (π : F) (n : ℕ) (i : Fin n) :
    mSeq π n i = Algebra.trace (ZMod 2) F (π ^ (i : ℕ)) := by
  simp [mSeq_def]

/-- Cyclic left shift of a cyclic evaluation codeword when `z ^ n = 1` multiplies its parameter
`c` by `z ^ τ`. -/
theorem seqShift_cyclicEvalMap {K : Type*} [Semiring K] [Algebra (ZMod 2) K]
    {n : ℕ} {z : K} (hz : z ^ n = 1) (φ : K →ₗ[ZMod 2] ZMod 2) (c : K) (τ : ℕ) :
    seqShift (cyclicEvalMap n z φ c) τ = cyclicEvalMap n z φ (c * z ^ τ) := by
  ext i
  rw [seqShift_apply, cyclicEvalMap_apply, cyclicEvalMap_apply]
  have hpow : z ^ (((i : ℕ) + τ) % n) = z ^ ((i : ℕ) + τ) := by
    conv_rhs => rw [← Nat.div_add_mod ((i : ℕ) + τ) n]
    rw [pow_add, pow_mul, hz, one_pow, one_mul]
  rw [hpow, Nat.add_comm (i : ℕ) τ, pow_add, mul_assoc]

/-- Shifting `mSeq π (2 ^ m - 1)` by `τ` yields the cyclic evaluation of `π ^ τ`. -/
theorem seqShift_mSeq {m : ℕ} {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) (τ : ℕ) :
    seqShift (mSeq π (2 ^ m - 1)) τ =
      cyclicEvalMap (2 ^ m - 1) π (Algebra.trace (ZMod 2) F) (π ^ τ) := by
  rw [mSeq_def, seqShift_cyclicEvalMap hπ.pow_eq_one, one_mul]

/-- Coordinate evaluation of `seqShift (mSeq π (2 ^ m - 1)) τ`. -/
theorem seqShift_mSeq_apply {m : ℕ} {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1))
    (τ : ℕ) (i : Fin (2 ^ m - 1)) :
    seqShift (mSeq π (2 ^ m - 1)) τ i = Algebra.trace (ZMod 2) F (π ^ τ * π ^ (i : ℕ)) := by
  rw [seqShift_mSeq hπ τ, cyclicEvalMap_apply]

end MSequenceDef

/-! ### Shift-space linearity, pattern distribution, classical autocorrelation, and period -/

section ShiftSpaceAndSection1

variable {F : Type*} [Field F] [Algebra (ZMod 2) F] [Finite F]

/-- When `0 < n`, the full range of cyclic shifts `seqShift a` equals its image on `Set.Iio n`. -/
theorem range_seqShift_eq_image_Iio {n : ℕ} (hn : 0 < n) (a : Fin n → ZMod 2) :
    Set.range (seqShift a) = seqShift a '' Set.Iio n := by
  ext v
  simp only [Set.mem_range, Set.mem_image, Set.mem_Iio]
  constructor
  · rintro ⟨τ, rfl⟩
    exact ⟨τ % n, Nat.mod_lt τ hn, seqShift_mod a τ⟩
  · rintro ⟨τ, _, rfl⟩
    exact ⟨τ, rfl⟩

/-- The shift family of `mSeq π (2 ^ m - 1)` together with `0` equals the underlying set of the
cyclic evaluation code generated by `π` and the field trace. -/
theorem mSeq_shiftSpace_eq_cyclicEvalCode {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) :
    insert (0 : Fin (2 ^ m - 1) → ZMod 2) (Set.range (seqShift (mSeq π (2 ^ m - 1)))) =
      (cyclicEvalCode (2 ^ m - 1) π (Algebra.trace (ZMod 2) F) :
        Set (Fin (2 ^ m - 1) → ZMod 2)) := by
  ext v
  simp only [Set.mem_insert_iff, Set.mem_range, SetLike.mem_coe, mem_cyclicEvalCode_iff]
  constructor
  · rintro (rfl | ⟨τ, rfl⟩)
    · exact ⟨0, map_zero _⟩
    · exact ⟨π ^ τ, (seqShift_mSeq hπ τ).symm⟩
  · rintro ⟨c, rfl⟩
    by_cases hc : c = 0
    · left
      rw [hc, map_zero]
    · right
      obtain ⟨τ, _, hτ⟩ := exists_pow_eq_of_ne_zero hF hπ hc
      exact ⟨τ, by rw [seqShift_mSeq hπ τ, hτ]⟩

/-- The `ZMod 2`-span of `0` and all cyclic shifts of `mSeq π (2 ^ m - 1)` equals
`cyclicEvalCode (2 ^ m - 1) π (Algebra.trace (ZMod 2) F)`. -/
theorem span_mSeq_shiftSpace_eq_cyclicEvalCode {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) :
    Submodule.span (ZMod 2) (insert 0 (Set.range (seqShift (mSeq π (2 ^ m - 1))))) =
      cyclicEvalCode (2 ^ m - 1) π (Algebra.trace (ZMod 2) F) := by
  rw [mSeq_shiftSpace_eq_cyclicEvalCode hF hπ]
  exact le_antisymm (Submodule.span_le.mpr Set.Subset.rfl) Submodule.subset_span

/-- The `ZMod 2`-vector space spanned by `0` and all cyclic shifts of `mSeq π (2 ^ m - 1)` has
dimension `m`. -/
theorem finrank_mSeq_shiftSpace {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) :
    Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (insert 0 (Set.range (seqShift (mSeq π (2 ^ m - 1)))))) = m := by
  have hm : 0 < m := finrank_pos_of_field hF
  have : NeZero (2 ^ m - 1) := ⟨(two_pow_sub_one_pos hm).ne'⟩
  rw [span_mSeq_shiftSpace_eq_cyclicEvalCode hF hπ,
    finrank_cyclicEvalCode_eq_finrank hπ.pow_eq_one (adjoin_primitive_eq_top hF hπ)
      (Algebra.trace_ne_zero (ZMod 2) F), hF]

/-- For every proper shift `1 ≤ τ < 2 ^ m - 1`, the sum `mSeq π (2 ^ m - 1) + seqShift ... τ`
is again a cyclic shift `seqShift (mSeq π (2 ^ m - 1)) κ` for some `κ < 2 ^ m - 1`. -/
theorem mSeq_add_seqShift_eq {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) {τ : ℕ} (hτ₁ : 1 ≤ τ) (hτ₂ : τ < 2 ^ m - 1) :
    ∃ κ < 2 ^ m - 1,
      mSeq π (2 ^ m - 1) + seqShift (mSeq π (2 ^ m - 1)) τ =
        seqShift (mSeq π (2 ^ m - 1)) κ := by
  obtain ⟨κ, hκ, hpow⟩ := exists_pow_eq_of_ne_zero hF hπ (one_add_pow_ne_zero hπ hτ₁ hτ₂)
  refine ⟨κ, hκ, ?_⟩
  rw [seqShift_mSeq hπ τ, seqShift_mSeq hπ κ, mSeq_def, ← map_add, hpow]

/-- Uniform pattern distribution for `mSeq π (2 ^ m - 1)`: for `l ≤ m`, every nonzero
`l`-tuple occurs `2 ^ (m - l)` times while the all-zero `l`-tuple occurs `2 ^ (m - l) - 1` times. -/
theorem patternCount_mSeq {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) {l : ℕ} (hl₂ : l ≤ m)
    (p : Fin l → ZMod 2) :
    patternCount (mSeq π (2 ^ m - 1)) l p =
      if p = 0 then 2 ^ (m - l) - 1 else 2 ^ (m - l) := by
  rw [patternCount_def]
  have hiff : ∀ i : Fin (2 ^ m - 1),
      (∀ j : Fin l, seqShift (mSeq π (2 ^ m - 1)) (j : ℕ) i = p j) ↔
        (∀ j : Fin l, Algebra.trace (ZMod 2) F (π ^ (j : ℕ) * π ^ (i : ℕ)) = p j) := by
    intro i
    refine forall_congr' fun j ↦ ?_
    rw [seqShift_mSeq_apply hπ (j : ℕ) i]
  rw [card_filter_eq_natCard_nonzero hF hπ _
    (fun x : F ↦ ∀ j : Fin l, Algebra.trace (ZMod 2) F (π ^ (j : ℕ) * x) = p j) hiff]
  have hli : LinearIndependent (ZMod 2) (fun j : Fin l ↦ π ^ (j : ℕ)) :=
    linearIndependent_primitive_pow_fin hF hπ hl₂
  have hfib : Nat.card { x : F // ∀ j : Fin l, Algebra.trace (ZMod 2) F (π ^ (j : ℕ) * x) = p j } =
      2 ^ (m - l) :=
    natCard_fiber_traceEvalMap_eq hF hli p
  by_cases hp : p = 0
  · rw [ite_eq_left hp]
    have hP0 : ∀ j : Fin l, Algebra.trace (ZMod 2) F (π ^ (j : ℕ) * 0) = p j := fun j ↦ by
      rw [mul_zero, map_zero, hp, Pi.zero_apply]
    have hadd := natCard_subtype_ne_zero_add_one
      (P := fun x : F ↦ ∀ j : Fin l, Algebra.trace (ZMod 2) F (π ^ (j : ℕ) * x) = p j) hP0
    rw [hfib] at hadd
    omega
  · rw [ite_eq_right hp, ← hfib]
    have hne0 : ∃ j : Fin l, p j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hp (funext hall)
    refine Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
    refine ⟨fun hx ↦ hx.2, fun hx ↦ ⟨?_, hx⟩⟩
    intro hx0
    obtain ⟨j, hj⟩ := hne0
    have hxj := hx j
    rw [hx0, mul_zero, map_zero] at hxj
    exact hj hxj.symm

/-- Ideal classical autocorrelation of `mSeq π (2 ^ m - 1)`: for every proper shift
`1 ≤ τ < 2 ^ m - 1`, `classicalAutocorr (mSeq π (2 ^ m - 1)) τ = -1`. -/
theorem classicalAutocorr_mSeq {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) {τ : ℕ} (hτ₁ : 1 ≤ τ) (hτ₂ : τ < 2 ^ m - 1) :
    classicalAutocorr (mSeq π (2 ^ m - 1)) τ = -1 := by
  have hm : 0 < m := finrank_pos_of_field hF
  obtain ⟨κ, _, hκ⟩ := mSeq_add_seqShift_eq hF hπ hτ₁ hτ₂
  rw [classicalAutocorr_def]
  have hsum :
      ∑ i : Fin (2 ^ m - 1),
          (-1 : ℤ) ^ (mSeq π (2 ^ m - 1) i + seqShift (mSeq π (2 ^ m - 1)) τ i).val =
        ∑ i : Fin (2 ^ m - 1), (-1 : ℤ) ^ (mSeq π (2 ^ m - 1) i).val := by
    calc
      ∑ i : Fin (2 ^ m - 1),
            (-1 : ℤ) ^ (mSeq π (2 ^ m - 1) i + seqShift (mSeq π (2 ^ m - 1)) τ i).val
          = ∑ i : Fin (2 ^ m - 1), (-1 : ℤ) ^ (seqShift (mSeq π (2 ^ m - 1)) κ i).val := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Pi.add_apply, hκ]
      _ = ∑ i : Fin (2 ^ m - 1), (-1 : ℤ) ^ (mSeq π (2 ^ m - 1) i).val := by
            simp only [seqShift_apply_finShiftPerm]
            exact Equiv.sum_comp (finShiftPerm (2 ^ m - 1) κ)
              (fun i ↦ (-1 : ℤ) ^ (mSeq π (2 ^ m - 1) i).val)
  rw [hsum]
  have hite :
      ∑ i : Fin (2 ^ m - 1), (-1 : ℤ) ^ (mSeq π (2 ^ m - 1) i).val =
        ∑ i : Fin (2 ^ m - 1), if mSeq π (2 ^ m - 1) i = 0 then (1 : ℤ) else -1 :=
    Finset.sum_congr rfl fun i _ ↦ neg_one_pow_zmod_two_val _
  rw [hite, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, mul_one,
    nsmul_eq_mul]
  have hpat := patternCount_mSeq hF hπ hm (0 : Fin 1 → ZMod 2)
  rw [ite_eq_left rfl, patternCount_def] at hpat
  have h0_eq :
      (Finset.univ.filter fun i : Fin (2 ^ m - 1) ↦ mSeq π (2 ^ m - 1) i = 0) =
        Finset.univ.filter fun i : Fin (2 ^ m - 1) ↦
          ∀ j : Fin 1, seqShift (mSeq π (2 ^ m - 1)) (j : ℕ) i = (0 : Fin 1 → ZMod 2) j := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.forall_fin_one, Fin.val_zero,
      seqShift_zero, Pi.zero_apply]
  have hc0 : (Finset.univ.filter fun i : Fin (2 ^ m - 1) ↦ mSeq π (2 ^ m - 1) i = 0).card =
      2 ^ (m - 1) - 1 := h0_eq ▸ hpat
  have htot : (Finset.univ.filter fun i : Fin (2 ^ m - 1) ↦ mSeq π (2 ^ m - 1) i = 0).card +
      (Finset.univ.filter fun i : Fin (2 ^ m - 1) ↦ ¬ mSeq π (2 ^ m - 1) i = 0).card =
      2 ^ m - 1 := by
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    have hsum1 : ∑ x : Fin (2 ^ m - 1),
        ((if mSeq π (2 ^ m - 1) x = 0 then 1 else 0) +
          (if ¬ mSeq π (2 ^ m - 1) x = 0 then 1 else 0)) =
        ∑ _x : Fin (2 ^ m - 1), 1 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : mSeq π (2 ^ m - 1) x = 0
      · rw [ite_eq_left hx, ite_eq_right (not_not.mpr hx), add_zero]
      · rw [ite_eq_right hx, ite_eq_left hx, zero_add]
    rw [hsum1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm]
    rw [pow_succ']
  have h2m1 : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
  have hc1 : (Finset.univ.filter fun i : Fin (2 ^ m - 1) ↦ ¬ mSeq π (2 ^ m - 1) i = 0).card =
      2 ^ (m - 1) := by omega
  rw [hc0, hc1]
  have hle1 : 1 ≤ (2 ^ (m - 1) : ℤ) := Int.ofNat_le.mpr h2m1
  rw [Int.ofNat_sub h2m1]
  push_cast
  ring

/-- Every binary `m`-sequence of length `2 ^ m - 1` has minimal period `2 ^ m - 1`. -/
theorem hasMinimalPeriod_mSeq {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) :
    HasMinimalPeriod (mSeq π (2 ^ m - 1)) := by
  rw [hasMinimalPeriod_iff]
  intro τ hτ₁ hτ₂ heq
  have hm : 0 < m := finrank_pos_of_field hF
  have : NeZero (2 ^ m - 1) := ⟨(two_pow_sub_one_pos hm).ne'⟩
  rw [seqShift_mSeq hπ τ, mSeq_def] at heq
  have hpow : π ^ τ = 1 :=
    cyclicEvalMap_trace_injective hπ.pow_eq_one (adjoin_primitive_eq_top hF hπ) heq
  exact absurd hpow (hπ.pow_ne_one_of_pos_of_lt (by omega) hτ₂)

end ShiftSpaceAndSection1

/-! ### Section 3 trace-equation block counts and window identities -/

section BlockCounts

variable {F : Type*} [Field F] [Algebra (ZMod 2) F]

private lemma isTypeBlock_mSeq_iff {m : ℕ} {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1))
    (τ : ℕ) (α β : ZMod 2) (l : ℕ) (t : Fin (2 ^ m - 1)) :
    IsTypeBlock α β l
        (seqPairWindow (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) l t) ↔
      Algebra.trace (ZMod 2) F (π ^ (t : ℕ)) = α ∧
      Algebra.trace (ZMod 2) F (π ^ τ * π ^ (t : ℕ)) = 1 - α ∧
      Algebra.trace (ZMod 2) F (π ^ (l + 1) * π ^ (t : ℕ)) = β ∧
      Algebra.trace (ZMod 2) F (π ^ (l + 1) * π ^ τ * π ^ (t : ℕ)) = 1 - β ∧
      ∀ j ∈ Finset.Icc 1 l,
        Algebra.trace (ZMod 2) F (π ^ j * (1 + π ^ τ) * π ^ (t : ℕ)) = 0 := by
  rw [isTypeBlock_iff]
  simp only [seqPairWindow_apply_zero, seqPairWindow_apply_one, Fin.val_zero, seqShift_add,
    add_zero, seqShift_mSeq_apply hπ, pow_zero, one_mul, Fin.val_last, Fin.val_succ,
    Fin.val_castSucc]
  have hlast : π ^ (τ + (l + 1)) * π ^ (t : ℕ) = π ^ (l + 1) * π ^ τ * π ^ (t : ℕ) := by
    rw [Nat.add_comm τ (l + 1), pow_add]
  rw [hlast]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  have hpow_j : ∀ j : ℕ, π ^ (τ + j) = π ^ j * π ^ τ := fun j ↦ by
    rw [Nat.add_comm, pow_add]
  constructor
  · intro h j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
    have hcj := h ⟨j - 1, by omega⟩
    have hj_eq : j - 1 + 1 = j := Nat.sub_add_cancel hj1
    rw [hj_eq, hpow_j j, mul_assoc (π ^ j), zmod_two_eq_iff_add_eq_zero, ← map_add] at hcj
    simpa [mul_add, add_mul, mul_assoc] using hcj
  · intro h c
    have hc : (c : ℕ) + 1 ∈ Finset.Icc 1 l := Finset.mem_Icc.mpr ⟨by omega, c.isLt⟩
    have hcj := h ((c : ℕ) + 1) hc
    rw [hpow_j ((c : ℕ) + 1), mul_assoc (π ^ ((c : ℕ) + 1)), zmod_two_eq_iff_add_eq_zero,
      ← map_add]
    simpa [mul_add, add_mul, mul_assoc] using hcj

section Finite

variable [Finite F]

/-- Trace-equation cardinality representation for a single block type `[α, β; l]`. -/
theorem blockTypeCount_mSeq_eq_natCard_nonzero {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) (τ : ℕ) (α β : ZMod 2) (l : ℕ) :
    blockTypeCount (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) α β l =
      Nat.card { x : F // x ≠ 0 ∧
        Algebra.trace (ZMod 2) F x = α ∧
        Algebra.trace (ZMod 2) F (π ^ τ * x) = 1 - α ∧
        Algebra.trace (ZMod 2) F (π ^ (l + 1) * x) = β ∧
        Algebra.trace (ZMod 2) F (π ^ (l + 1) * π ^ τ * x) = 1 - β ∧
        ∀ j ∈ Finset.Icc 1 l, Algebra.trace (ZMod 2) F (π ^ j * (1 + π ^ τ) * x) = 0 } := by
  rw [blockTypeCount_def]
  exact card_filter_eq_natCard_nonzero hF hπ _ _ (fun t ↦ isTypeBlock_mSeq_iff hπ τ α β l t)

/-- Trace-equation cardinality representation for `N^{(\tau)}(α, 0; l) + N^{(\tau)}(α, 1; l)`. -/
theorem blockTypeCount_mSeq_add_eq_natCard_nonzero {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) (τ : ℕ) (α : ZMod 2) (l : ℕ) :
    blockTypeCount (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) α 0 l +
        blockTypeCount (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) α 1 l =
      Nat.card { x : F // x ≠ 0 ∧
        Algebra.trace (ZMod 2) F x = α ∧
        Algebra.trace (ZMod 2) F (π ^ τ * x) = 1 - α ∧
        Algebra.trace (ZMod 2) F (π ^ (l + 1) * (1 + π ^ τ) * x) = 1 ∧
        ∀ j ∈ Finset.Icc 1 l, Algebra.trace (ZMod 2) F (π ^ j * (1 + π ^ τ) * x) = 0 } := by
  classical
  have := Fintype.ofFinite F
  rw [blockTypeCount_mSeq_eq_natCard_nonzero hF hπ τ α 0 l,
    blockTypeCount_mSeq_eq_natCard_nonzero hF hπ τ α 1 l]
  let P : F → Prop := fun x ↦ x ≠ 0 ∧ Algebra.trace (ZMod 2) F x = α ∧
    Algebra.trace (ZMod 2) F (π ^ τ * x) = 1 - α ∧
    ∀ j ∈ Finset.Icc 1 l, Algebra.trace (ZMod 2) F (π ^ j * (1 + π ^ τ) * x) = 0
  let A₀ : Finset F := Finset.univ.filter fun x ↦ P x ∧
    Algebra.trace (ZMod 2) F (π ^ (l + 1) * x) = 0 ∧
    Algebra.trace (ZMod 2) F (π ^ (l + 1) * π ^ τ * x) = 1
  let A₁ : Finset F := Finset.univ.filter fun x ↦ P x ∧
    Algebra.trace (ZMod 2) F (π ^ (l + 1) * x) = 1 ∧
    Algebra.trace (ZMod 2) F (π ^ (l + 1) * π ^ τ * x) = 0
  let B : Finset F := Finset.univ.filter fun x ↦ P x ∧
    Algebra.trace (ZMod 2) F (π ^ (l + 1) * (1 + π ^ τ) * x) = 1
  have hA₀ : Nat.card { x : F // x ≠ 0 ∧ Algebra.trace (ZMod 2) F x = α ∧
      Algebra.trace (ZMod 2) F (π ^ τ * x) = 1 - α ∧
      Algebra.trace (ZMod 2) F (π ^ (l + 1) * x) = 0 ∧
      Algebra.trace (ZMod 2) F (π ^ (l + 1) * π ^ τ * x) = 1 - 0 ∧
      ∀ j ∈ Finset.Icc 1 l, Algebra.trace (ZMod 2) F (π ^ j * (1 + π ^ τ) * x) = 0 } =
      A₀.card := by
    rw [← Fintype.card_coe A₀, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
    simp only [A₀, Finset.mem_filter, Finset.mem_univ, true_and, sub_zero, P]
    tauto
  have hA₁ : Nat.card { x : F // x ≠ 0 ∧ Algebra.trace (ZMod 2) F x = α ∧
      Algebra.trace (ZMod 2) F (π ^ τ * x) = 1 - α ∧
      Algebra.trace (ZMod 2) F (π ^ (l + 1) * x) = 1 ∧
      Algebra.trace (ZMod 2) F (π ^ (l + 1) * π ^ τ * x) = 1 - 1 ∧
      ∀ j ∈ Finset.Icc 1 l, Algebra.trace (ZMod 2) F (π ^ j * (1 + π ^ τ) * x) = 0 } =
      A₁.card := by
    rw [← Fintype.card_coe A₁, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
    simp only [A₁, Finset.mem_filter, Finset.mem_univ, true_and, sub_self, P]
    tauto
  have hB : B.card = Nat.card { x : F // x ≠ 0 ∧ Algebra.trace (ZMod 2) F x = α ∧
      Algebra.trace (ZMod 2) F (π ^ τ * x) = 1 - α ∧
      Algebra.trace (ZMod 2) F (π ^ (l + 1) * (1 + π ^ τ) * x) = 1 ∧
      ∀ j ∈ Finset.Icc 1 l, Algebra.trace (ZMod 2) F (π ^ j * (1 + π ^ τ) * x) = 0 } := by
    rw [← Fintype.card_coe B, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, P]
    tauto
  have hdisj : Disjoint A₀ A₁ := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    simp only [A₀, A₁, Finset.mem_filter, Finset.mem_univ, true_and] at hx0 hx1
    exact zero_ne_one (hx0.2.1.symm.trans hx1.2.1)
  have hunion : A₀ ∪ A₁ = B := by
    ext x
    simp only [A₀, A₁, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    have htr : Algebra.trace (ZMod 2) F (π ^ (l + 1) * (1 + π ^ τ) * x) =
        Algebra.trace (ZMod 2) F (π ^ (l + 1) * x) +
          Algebra.trace (ZMod 2) F (π ^ (l + 1) * π ^ τ * x) := by
      rw [← map_add]
      congr 1
      ring
    rw [htr, zmod_two_add_eq_one_iff]
    tauto
  rw [hA₀, hA₁, ← Finset.card_union_of_disjoint hdisj, hunion, hB]

/-- Trace-equation cardinality representation for `N^{(\tau)}(0, 0; l) + N^{(\tau)}(0, 1; l)`. -/
theorem blockTypeCount_mSeq_zero_add {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) (τ l : ℕ) :
    blockTypeCount (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) 0 0 l +
        blockTypeCount (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) 0 1 l =
      Nat.card { x : F // x ≠ 0 ∧
        Algebra.trace (ZMod 2) F x = 0 ∧
        Algebra.trace (ZMod 2) F (π ^ τ * x) = 1 ∧
        Algebra.trace (ZMod 2) F (π ^ (l + 1) * (1 + π ^ τ) * x) = 1 ∧
        ∀ j ∈ Finset.Icc 1 l, Algebra.trace (ZMod 2) F (π ^ j * (1 + π ^ τ) * x) = 0 } := by
  simpa using blockTypeCount_mSeq_add_eq_natCard_nonzero hF hπ τ 0 l

/-- Trace-equation cardinality representation for `N^{(\tau)}(1, 0; l) + N^{(\tau)}(1, 1; l)`. -/
theorem blockTypeCount_mSeq_one_add {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) (τ l : ℕ) :
    blockTypeCount (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) 1 0 l +
        blockTypeCount (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) 1 1 l =
      Nat.card { x : F // x ≠ 0 ∧
        Algebra.trace (ZMod 2) F x = 1 ∧
        Algebra.trace (ZMod 2) F (π ^ τ * x) = 0 ∧
        Algebra.trace (ZMod 2) F (π ^ (l + 1) * (1 + π ^ τ) * x) = 1 ∧
        ∀ j ∈ Finset.Icc 1 l, Algebra.trace (ZMod 2) F (π ^ j * (1 + π ^ τ) * x) = 0 } := by
  simpa using blockTypeCount_mSeq_add_eq_natCard_nonzero hF hπ τ 1 l

private lemma exists_disagree_le_of_mSeq {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) {τ : ℕ} (hτ₁ : 1 ≤ τ) (hτ₂ : τ < 2 ^ m - 1)
    (t : Fin (2 ^ m - 1)) :
    ∃ k ∈ Finset.Icc 1 m,
      seqShift (mSeq π (2 ^ m - 1)) k t ≠
        seqShift (seqShift (mSeq π (2 ^ m - 1)) τ) k t := by
  have hm : 0 < m := finrank_pos_of_field hF
  obtain ⟨κ, _, hκ⟩ := mSeq_add_seqShift_eq hF hπ hτ₁ hτ₂
  by_contra hno
  push Not at hno
  let s := mSeq π (2 ^ m - 1)
  let t' : Fin (2 ^ m - 1) := finShiftPerm (2 ^ m - 1) 1 t
  have hpat_pos : 0 < patternCount (seqShift s κ) m (0 : Fin m → ZMod 2) := by
    rw [patternCount_def, Finset.card_pos]
    refine ⟨t', Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ ?_⟩⟩
    have hj : (j : ℕ) + 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩
    have heq := hno ((j : ℕ) + 1) hj
    rw [seqShift_finShiftPerm, seqShift_add, Nat.add_comm 1 (j : ℕ), ← hκ, seqShift_add_word,
      Pi.add_apply, (zmod_two_eq_iff_add_eq_zero _ _).mp heq, Pi.zero_apply]
  have hpat_zero : patternCount (seqShift s κ) m (0 : Fin m → ZMod 2) = 0 := by
    rw [patternCount_seqShift, patternCount_mSeq hF hπ le_rfl (0 : Fin m → ZMod 2),
      ite_eq_left rfl, Nat.sub_self, pow_zero, Nat.sub_self]
  omega

/-- Every block type of length `l ≥ m` has multiplicity `0` for `mSeq π (2 ^ m - 1)` against its
proper cyclic shift `seqShift (mSeq π (2 ^ m - 1)) τ`. -/
theorem blockTypeCount_mSeq_eq_zero_of_le {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) {τ : ℕ}
    (hτ₁ : 1 ≤ τ) (hτ₂ : τ < 2 ^ m - 1) (α β : ZMod 2) {l : ℕ} (hl : m ≤ l) :
    blockTypeCount (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) α β l = 0 := by
  rw [blockTypeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t _ htb
  rw [isTypeBlock_iff] at htb
  obtain ⟨k, hk, hk_ne⟩ := exists_disagree_le_of_mSeq hF hπ hτ₁ hτ₂ t
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
  have hmid := htb.2.2.2.2 ⟨k - 1, by omega⟩
  simp only [seqPairWindow_apply_zero, seqPairWindow_apply_one, Fin.val_succ, Fin.val_castSucc,
    Nat.sub_add_cancel hk1] at hmid
  exact hk_ne hmid

private lemma isTypeBlock_unique_of_mSeq {n : ℕ} (a b : Fin n → ZMod 2)
    {α β₁ β₂ : ZMod 2} {l₁ l₂ : ℕ} {t : Fin n}
    (h₁ : IsTypeBlock α β₁ l₁ (seqPairWindow a b l₁ t))
    (h₂ : IsTypeBlock α β₂ l₂ (seqPairWindow a b l₂ t)) :
    l₁ = l₂ ∧ β₁ = β₂ := by
  rw [isTypeBlock_iff] at h₁ h₂
  simp only [seqPairWindow_apply_zero, seqPairWindow_apply_one, Fin.val_last, Fin.val_succ,
    Fin.val_castSucc] at h₁ h₂
  have hl_eq : l₁ = l₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmid := h₂.2.2.2.2 ⟨l₁, hlt⟩
      have hdis : seqShift a (l₁ + 1) t ≠ seqShift b (l₁ + 1) t := by
        rw [h₁.2.2.1, h₁.2.2.2.1]
        exact zmod_two_ne_one_sub β₁
      exact hdis hmid
    · have hmid := h₁.2.2.2.2 ⟨l₂, hgt⟩
      have hdis : seqShift a (l₂ + 1) t ≠ seqShift b (l₂ + 1) t := by
        rw [h₂.2.2.1, h₂.2.2.2.1]
        exact zmod_two_ne_one_sub β₂
      exact hdis hmid
  subst hl_eq
  refine ⟨rfl, ?_⟩
  exact h₁.2.2.1.symm.trans h₂.2.2.1

/-- For each starting top-bit `α : ZMod 2`, the total number of windows of type `[α, 0; l]` or
`[α, 1; l]` with `l < m` equals `2 ^ (m - 2)`. -/
theorem sum_blockTypeCount_mSeq {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) {τ : ℕ}
    (hτ₁ : 1 ≤ τ) (hτ₂ : τ < 2 ^ m - 1) (α : ZMod 2) :
    ∑ l ∈ Finset.range m,
        (blockTypeCount (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) α 0 l +
          blockTypeCount (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) α 1 l) =
      2 ^ (m - 2) := by
  classical
  let s := mSeq π (2 ^ m - 1)
  let b := seqShift s τ
  let S : Finset (Fin (2 ^ m - 1)) := Finset.univ.filter fun t ↦ s t = α ∧ b t = 1 - α
  let A : ZMod 2 → ℕ → Finset (Fin (2 ^ m - 1)) := fun β l ↦
    Finset.univ.filter fun t ↦ IsTypeBlock α β l (seqPairWindow s b l t)
  have hS_eq : S = (Finset.range m).biUnion (fun l ↦ A 0 l ∪ A 1 l) := by
    ext t
    simp only [S, A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_union]
    constructor
    · rintro ⟨ht₀, ht₁⟩
      obtain ⟨k₀, hk₀, hk₀_ne⟩ := exists_disagree_le_of_mSeq hF hπ hτ₁ hτ₂ t
      have hex : ∃ k : ℕ, 1 ≤ k ∧ seqShift s k t ≠ seqShift b k t :=
        ⟨k₀, (Finset.mem_Icc.mp hk₀).1, hk₀_ne⟩
      let kmin := Nat.find hex
      have hkmin_spec : 1 ≤ kmin ∧ seqShift s kmin t ≠ seqShift b kmin t := Nat.find_spec hex
      have hkmin_le : kmin ≤ m := (Nat.find_le_iff hex m).mpr
        ⟨k₀, (Finset.mem_Icc.mp hk₀).2, (Finset.mem_Icc.mp hk₀).1, hk₀_ne⟩
      let l := kmin - 1
      have hl_lt : l < m := by omega
      have hkl : l + 1 = kmin := Nat.sub_add_cancel hkmin_spec.1
      let β := seqShift s (l + 1) t
      have htb : IsTypeBlock α β l (seqPairWindow s b l t) := by
        rw [isTypeBlock_iff]
        simp only [seqPairWindow_apply_zero, seqPairWindow_apply_one, Fin.val_zero, seqShift_zero,
          Fin.val_last, Fin.val_succ, Fin.val_castSucc]
        refine ⟨ht₀, ht₁, rfl, ?_, fun c ↦ ?_⟩
        · dsimp only [β]
          rw [← zmod_two_ne_iff_eq_one_sub, hkl]
          exact hkmin_spec.2
        · have hc_lt : (c : ℕ) + 1 < kmin := by omega
          by_contra hne
          exact Nat.find_min hex hc_lt ⟨by omega, hne⟩
      refine ⟨l, hl_lt, ?_⟩
      rcases zmod_two_eq_zero_or_one β with h0 | h1
      · left; exact h0 ▸ htb
      · right; exact h1 ▸ htb
    · rintro ⟨l, _, htb | htb⟩ <;>
      · rw [isTypeBlock_iff] at htb
        simp only [seqPairWindow_apply_zero, seqPairWindow_apply_one, Fin.val_zero,
          seqShift_zero] at htb
        exact ⟨htb.1, htb.2.1⟩
  have hdisj_l : Set.PairwiseDisjoint (Finset.range m : Set ℕ) (fun l ↦ A 0 l ∪ A 1 l) := by
    intro l₁ _ l₂ _ hne
    change Disjoint (A 0 l₁ ∪ A 1 l₁) (A 0 l₂ ∪ A 1 l₂)
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    simp only [A, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
    rcases ht₁ with h₁ | h₁ <;> rcases ht₂ with h₂ | h₂ <;>
      exact hne (isTypeBlock_unique_of_mSeq s b h₁ h₂).1
  have hdisj_β : ∀ l : ℕ, Disjoint (A 0 l) (A 1 l) := by
    intro l
    rw [Finset.disjoint_left]
    intro t ht₀ ht₁
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at ht₀ ht₁
    exact zero_ne_one (isTypeBlock_unique_of_mSeq s b ht₀ ht₁).2
  have hsum_card :
      ∑ l ∈ Finset.range m,
          (blockTypeCount s b α 0 l + blockTypeCount s b α 1 l) = S.card := by
    rw [hS_eq, Finset.card_biUnion hdisj_l]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.card_union_of_disjoint (hdisj_β l), blockTypeCount_def, blockTypeCount_def]
  rw [hsum_card]
  have hiff : ∀ t : Fin (2 ^ m - 1), (s t = α ∧ b t = 1 - α) ↔
      (Algebra.trace (ZMod 2) F (1 * π ^ (t : ℕ)) = α ∧
        Algebra.trace (ZMod 2) F (π ^ τ * π ^ (t : ℕ)) = 1 - α) := by
    intro t
    simp only [s, b, mSeq_apply, seqShift_mSeq_apply hπ, one_mul]
  rw [card_filter_eq_natCard_nonzero hF hπ _
    (fun x : F ↦ Algebra.trace (ZMod 2) F (1 * x) = α ∧
      Algebra.trace (ZMod 2) F (π ^ τ * x) = 1 - α) hiff]
  have heq : { x : F // x ≠ 0 ∧ Algebra.trace (ZMod 2) F (1 * x) = α ∧
        Algebra.trace (ZMod 2) F (π ^ τ * x) = 1 - α } ≃
      { x : F // Algebra.trace (ZMod 2) F (1 * x) = α ∧
        Algebra.trace (ZMod 2) F (π ^ τ * x) = 1 - α } := by
    refine Equiv.subtypeEquivRight fun x ↦ ⟨fun hx ↦ hx.2, fun hx ↦ ⟨?_, hx⟩⟩
    intro hx0
    simp only [hx0, mul_zero, map_zero] at hx
    exact zmod_two_ne_one_sub α (hx.1.symm.trans hx.2)
  rw [Nat.card_congr heq]
  exact natCard_traceEvalMap_two hF (linearIndependent_one_primitive_pow hπ hτ₁ hτ₂) α (1 - α)

/-- Specialization of `sum_blockTypeCount_mSeq` to top-row bit `α = 0`:
`∑ l ∈ Finset.range m, (N^{(\tau)}(0, 0; l) + N^{(\tau)}(0, 1; l)) = 2 ^ (m - 2)`. -/
theorem sum_blockTypeCount_mSeq_zero {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) {τ : ℕ}
    (hτ₁ : 1 ≤ τ) (hτ₂ : τ < 2 ^ m - 1) :
    ∑ l ∈ Finset.range m,
        (blockTypeCount (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) 0 0 l +
          blockTypeCount (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) 0 1 l) =
      2 ^ (m - 2) :=
  sum_blockTypeCount_mSeq hF hπ hτ₁ hτ₂ 0

/-- Specialization of `sum_blockTypeCount_mSeq` to top-row bit `α = 1`:
`∑ l ∈ Finset.range m, (N^{(\tau)}(1, 0; l) + N^{(\tau)}(1, 1; l)) = 2 ^ (m - 2)`. -/
theorem sum_blockTypeCount_mSeq_one {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) {τ : ℕ}
    (hτ₁ : 1 ≤ τ) (hτ₂ : τ < 2 ^ m - 1) :
    ∑ l ∈ Finset.range m,
        (blockTypeCount (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) 1 0 l +
          blockTypeCount (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) 1 1 l) =
      2 ^ (m - 2) :=
  sum_blockTypeCount_mSeq hF hπ hτ₁ hτ₂ 1

/-- Formula for `pairG (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ)` when
`1 ≤ τ < 2 ^ m - 1`. -/
theorem pairG_mSeq_eq {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) {τ : ℕ}
    (hτ₁ : 1 ≤ τ) (hτ₂ : τ < 2 ^ m - 1) :
    pairG (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) =
      2 ^ (m - 2) +
        ∑ l ∈ Finset.Ico 1 m,
          l * (blockTypeCount (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) 0 0 l +
            blockTypeCount (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) 0 1 l) := by
  let s := mSeq π (2 ^ m - 1)
  let b := seqShift s τ
  have hm0 : 0 < m := finrank_pos_of_field hF
  have hm_le : m ≤ 2 ^ m - 1 := by
    have hlt : m < 2 ^ m := Nat.lt_two_pow_self
    omega
  have hsplit : Finset.range (2 ^ m - 1) = Finset.range m ∪ Finset.Ico m (2 ^ m - 1) := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
      Finset.Ico_union_Ico_eq_Ico (Nat.zero_le m) hm_le]
  have hdisj : Disjoint (Finset.range m) (Finset.Ico m (2 ^ m - 1)) := by
    rw [Finset.range_eq_Ico]
    exact Finset.Ico_disjoint_Ico_consecutive 0 m (2 ^ m - 1)
  have hzero0 :
      ∑ l ∈ Finset.Ico m (2 ^ m - 1),
          l * (blockTypeCount s b 0 0 l + blockTypeCount s b 0 1 l) = 0 := by
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hml : m ≤ l := (Finset.mem_Ico.mp hl).1
    rw [blockTypeCount_mSeq_eq_zero_of_le hF hπ hτ₁ hτ₂ 0 0 hml,
      blockTypeCount_mSeq_eq_zero_of_le hF hπ hτ₁ hτ₂ 0 1 hml, add_zero, mul_zero]
  have hzero1 :
      ∑ l ∈ Finset.Ico m (2 ^ m - 1),
          (blockTypeCount s b 1 0 l + blockTypeCount s b 1 1 l) = 0 := by
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hml : m ≤ l := (Finset.mem_Ico.mp hl).1
    rw [blockTypeCount_mSeq_eq_zero_of_le hF hπ hτ₁ hτ₂ 1 0 hml,
      blockTypeCount_mSeq_eq_zero_of_le hF hπ hτ₁ hτ₂ 1 1 hml, add_zero]
  have hrange0 :
      ∑ l ∈ Finset.range m, l * (blockTypeCount s b 0 0 l + blockTypeCount s b 0 1 l) =
        ∑ l ∈ Finset.Ico 1 m, l * (blockTypeCount s b 0 0 l + blockTypeCount s b 0 1 l) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hm0, zero_mul,
      zero_add, Nat.zero_add]
  rw [pairG_def]
  change (∑ l ∈ Finset.range (2 ^ m - 1),
        l * (blockTypeCount s b 0 0 l + blockTypeCount s b 0 1 l)) +
      ∑ l ∈ Finset.range (2 ^ m - 1), (blockTypeCount s b 1 0 l + blockTypeCount s b 1 1 l) = _
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_union hdisj, hzero0, hzero1, add_zero, add_zero,
    hrange0, sum_blockTypeCount_mSeq_one hF hπ hτ₁ hτ₂, add_comm]

/-- For `1 ≤ τ < 2 ^ m - 1`, there exists an index `j : Fin (2 ^ m - 1)` where
`mSeq π (2 ^ m - 1)` has bit `1` and `seqShift (mSeq π (2 ^ m - 1)) τ` has bit `0`. -/
theorem exists_col_one_zero_mSeq_shift {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) {τ : ℕ}
    (hτ₁ : 1 ≤ τ) (hτ₂ : τ < 2 ^ m - 1) :
    ∃ j : Fin (2 ^ m - 1),
      mSeq π (2 ^ m - 1) j = 1 ∧ seqShift (mSeq π (2 ^ m - 1)) τ j = 0 := by
  classical
  have hsum := sum_blockTypeCount_mSeq_one hF hπ hτ₁ hτ₂
  have hpos : 0 < ∑ l ∈ Finset.range m,
      (blockTypeCount (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) 1 0 l +
        blockTypeCount (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) 1 1 l) := by
    rw [hsum]
    exact Nat.two_pow_pos (m - 2)
  have hex : ∃ l ∈ Finset.range m,
      0 < blockTypeCount (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) 1 0 l +
        blockTypeCount (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) 1 1 l := by
    by_contra hall
    push Not at hall
    have hz : ∑ l ∈ Finset.range m,
        (blockTypeCount (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) 1 0 l +
          blockTypeCount (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) 1 1 l) = 0 :=
      Finset.sum_eq_zero fun l hl ↦ Nat.eq_zero_of_le_zero (hall l hl)
    omega
  obtain ⟨l, _, hlpos⟩ := hex
  have hne :
      0 < blockTypeCount (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) 1 0 l ∨
      0 < blockTypeCount (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) 1 1 l := by omega
  rcases hne with h0 | h1
  · rw [blockTypeCount_def, Finset.card_pos] at h0
    obtain ⟨j, hj⟩ := h0
    have htb := (isTypeBlock_iff).mp (Finset.mem_filter.mp hj).2
    simp only [seqPairWindow_apply_zero, seqPairWindow_apply_one, Fin.val_zero, seqShift_zero,
      sub_self] at htb
    exact ⟨j, htb.1, htb.2.1⟩
  · rw [blockTypeCount_def, Finset.card_pos] at h1
    obtain ⟨j, hj⟩ := h1
    have htb := (isTypeBlock_iff).mp (Finset.mem_filter.mp hj).2
    simp only [seqPairWindow_apply_zero, seqPairWindow_apply_one, Fin.val_zero, seqShift_zero,
      sub_self] at htb
    exact ⟨j, htb.1, htb.2.1⟩

end Finite

end BlockCounts

/-! ### Canonical binary $m$-sequence bridge -/

section CanonicalMSequenceBridge

variable {F : Type*} [Field F] [Algebra (ZMod 2) F] [Finite F]

/-- Periodic extension of `mSeq π (2 ^ m - 1)` evaluates at `i : ℕ` to
`Algebra.trace (ZMod 2) F (π ^ i)`. -/
theorem periodicExtend_mSeq_apply {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) (i : ℕ) :
    periodicExtend (mSeq π (2 ^ m - 1)) i = Algebra.trace (ZMod 2) F (π ^ i) := by
  have hm : 0 < m := finrank_pos_of_field hF
  have hn : 0 < 2 ^ m - 1 := two_pow_sub_one_pos hm
  rw [periodicExtend_apply_of_pos hn, mSeq_apply]
  congr 1
  conv_rhs => rw [← Nat.mod_add_div i (2 ^ m - 1)]
  rw [pow_add, pow_mul, hπ.pow_eq_one, one_pow, mul_one]

/-- The periodic extension of `mSeq π (2 ^ m - 1)` is a canonical binary $m$-sequence of order `m`
in the sense of `InformationTheory.IsBinaryMSequence`. -/
theorem isBinaryMSequence_periodicExtend_mSeq {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) :
    InformationTheory.IsBinaryMSequence m (periodicExtend (mSeq π (2 ^ m - 1))) :=
  InformationTheory.isBinaryMSequence_of_trace_repr hF hπ one_ne_zero fun i ↦ by
    rw [one_mul, periodicExtend_mSeq_apply hF hπ i]

end CanonicalMSequenceBridge

end Papers.arxiv_2211_16766
