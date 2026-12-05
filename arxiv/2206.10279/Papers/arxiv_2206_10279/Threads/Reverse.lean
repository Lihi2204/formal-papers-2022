module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Hájek, Andrés Quilis, "A complete
   metric space without non-trivial separable Lipschitz retracts", arXiv:2206.10279,
   https://arxiv.org/abs/2206.10279, DOI: https://doi.org/10.1016/j.jfa.2023.109941. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10279.Threads.FatCantor
public import Papers.arxiv_2206_10279.Threads.NoLipschitz

import Mathlib.MeasureTheory.Group.Measure

/-!
# Reversed Threads and Fat Cantor Small-Gaps Bridge

This module provides order-reversing isometric reflections of $\mathbb{R}$-threads together with
the small-gaps characterization of the fat Cantor threads $T_\gamma(1, a)$ from Section 2 of
Petr Hájek and Andrés Quilis, *A complete metric space without non-trivial separable Lipschitz
retracts* (`arXiv:2206.10279`
`A_complete_metric_space_with_no_non-trivial_separable_Lipschitz_retracts.tex`, `arXiv:2206.10279`).

Reversing a thread via $x \mapsto l - x$ exchanges its endpoints $0$ and $l$ while preserving its
metric, gaps, gap lengths, Lebesgue measure, empty interior, total separatedness, and `HasSmallGaps`
property. This allows unordered pairs $\{p, q\}$ in threading spaces to be traversed in either
direction without duplicating thread lemmas.

## Main declarations

All declarations live in `namespace Papers.arxiv_2206_10279`:

- `RThread.reverse`: the reflected thread $\{l - x \mid x \in T\}$ of the same length and width.
- `RThread.reverseIso`: the order-reversing isometric equivalence `(T.reverse).Point ≃ᵢ T.Point`.
- `RThread.isGap_reverse_iff`: characterization of gaps of `T.reverse`.
- `hasSmallGaps_reverse`: invariance of `HasSmallGaps` under thread reversal.
- `instTotallySeparatedSpace_reverse`: total separatedness of `T.reverse`.
- `RThread.volume_reverse`, `RThread.interior_reverse`: invariance of Lebesgue measure and empty
  interior under reversal.
- `hasSmallGaps_fatThread`: every fat Cantor thread `fatThread γ a ha ha1` satisfies
  `HasSmallGaps _ γ.toFun`.

## Source correspondence

- `arXiv:2206.10279`
  `A_complete_metric_space_with_no_non-trivial_separable_Lipschitz_retracts.tex`:
  - Section 2.1–2.3 and Section 4 (orientation symmetry of threads $T_\gamma(p, q)$ and
    decreasing gap enumeration of $T_\gamma(1, a)$): `RThread.reverse`, `RThread.reverseIso`,
    `hasSmallGaps_reverse`, `hasSmallGaps_fatThread`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_10279

open MeasureTheory Set
open scoped NNReal Topology

namespace RThread

/-- The reflected thread `{T.len - x | x ∈ T.carrier}` of the same length and width. -/
def reverse (T : RThread) : RThread where
  len := T.len
  width := T.width
  width_pos := T.width_pos
  width_le_len := T.width_le_len
  carrier := (fun x ↦ T.len - x) '' T.carrier
  isClosed_carrier := by
    have hinv : (fun x ↦ T.len - x) '' T.carrier = (fun x ↦ T.len - x) ⁻¹' T.carrier := by
      ext y; simp only [mem_image, mem_preimage]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rwa [show T.len - y = x by linarith],
        fun hy ↦ ⟨T.len - y, hy, by ring⟩⟩
    rw [hinv]
    exact T.isClosed_carrier.preimage (continuous_const.sub continuous_id)
  subset_Icc := by
    rintro _ ⟨x, hx, rfl⟩
    have hxI := T.subset_Icc hx
    exact ⟨by linarith [hxI.2], by linarith [hxI.1]⟩
  zero_mem := ⟨T.len, T.len_mem, sub_self T.len⟩
  len_mem := ⟨0, T.zero_mem, sub_zero T.len⟩

@[simp]
theorem reverse_len (T : RThread) : T.reverse.len = T.len := rfl

@[simp]
theorem reverse_width (T : RThread) : T.reverse.width = T.width := rfl

theorem mem_reverse_carrier_iff {T : RThread} {y : ℝ} :
    y ∈ T.reverse.carrier ↔ T.len - y ∈ T.carrier := by
  change y ∈ (fun x ↦ T.len - x) '' T.carrier ↔ T.len - y ∈ T.carrier
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rwa [show T.len - y = x by linarith],
    fun hy ↦ ⟨T.len - y, hy, by ring⟩⟩

/-- Order-reversing isometric equivalence `(T.reverse).Point ≃ᵢ T.Point`, given by `x ↦ T.len - x`.
-/
def reverseIso (T : RThread) : (T.reverse).Point ≃ᵢ T.Point where
  toFun x := ⟨T.len - x.val, mem_reverse_carrier_iff.mp x.mem⟩
  invFun y := ⟨T.len - y.val, mem_reverse_carrier_iff.mpr (by simpa using y.mem)⟩
  left_inv x := by ext; dsimp; ring
  right_inv y := by ext; dsimp; ring
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    change threadDist T.len T.width (T.len - x.val) (T.len - y.val) =
      threadDist T.len T.width x.val y.val
    rw [threadDist_def, threadDist_def]
    have h1 : |(T.len - x.val) - (T.len - y.val)| = |x.val - y.val| := by
      rw [show (T.len - x.val) - (T.len - y.val) = -(x.val - y.val) by ring, abs_neg]
    have h2 : T.len - x.val + (T.len - (T.len - y.val)) + T.width =
        y.val + (T.len - x.val) + T.width := by ring
    have h3 : T.len - y.val + (T.len - (T.len - x.val)) + T.width =
        x.val + (T.len - y.val) + T.width := by ring
    rw [h1, h2, h3, min_comm (y.val + (T.len - x.val) + T.width)]

@[simp]
theorem reverseIso_val (T : RThread) (x : (T.reverse).Point) :
    (T.reverseIso x).val = T.len - x.val := rfl

@[simp]
theorem reverseIso_symm_val (T : RThread) (y : T.Point) :
    (T.reverseIso.symm y).val = T.len - y.val := rfl

@[simp]
theorem reverseIso_zero (T : RThread) : T.reverseIso T.reverse.zero = T.endpoint := by
  ext; simp [zero_val, endpoint_val]

@[simp]
theorem reverseIso_endpoint (T : RThread) : T.reverseIso T.reverse.endpoint = T.zero := by
  ext; simp [zero_val, endpoint_val]

@[simp]
theorem reverseIso_symm_zero (T : RThread) : T.reverseIso.symm T.zero = T.reverse.endpoint := by
  ext; simp [zero_val, endpoint_val]

@[simp]
theorem reverseIso_symm_endpoint (T : RThread) : T.reverseIso.symm T.endpoint = T.reverse.zero := by
  ext; simp [zero_val, endpoint_val]

theorem reverseIso_le_iff (T : RThread) {x y : (T.reverse).Point} :
    T.reverseIso x ≤ T.reverseIso y ↔ y ≤ x := by
  change T.len - x.val ≤ T.len - y.val ↔ y.val ≤ x.val
  constructor <;> intro h <;> linarith

theorem reverseIso_lt_iff (T : RThread) {x y : (T.reverse).Point} :
    T.reverseIso x < T.reverseIso y ↔ y < x := by
  change T.len - x.val < T.len - y.val ↔ y.val < x.val
  constructor <;> intro h <;> linarith

theorem isGap_reverse_iff (T : RThread) (p q : (T.reverse).Point) :
    T.reverse.IsGap p q ↔ T.IsGap (T.reverseIso q) (T.reverseIso p) := by
  rw [isGap_iff, isGap_iff, reverseIso_lt_iff]
  constructor
  · rintro ⟨hpq, hcov⟩
    refine ⟨hpq, fun z ↦ ?_⟩
    rcases hcov (T.reverseIso.symm z) with hz | hz
    · right
      have := (reverseIso_le_iff T).mpr hz
      simpa using this
    · left
      have := (reverseIso_le_iff T).mpr hz
      simpa using this
  · rintro ⟨hpq, hcov⟩
    refine ⟨hpq, fun z ↦ ?_⟩
    rcases hcov (T.reverseIso z) with hz | hz
    · exact Or.inr ((reverseIso_le_iff T).mp hz)
    · exact Or.inl ((reverseIso_le_iff T).mp hz)

theorem volume_reverse (T : RThread) :
    MeasureTheory.volume T.reverse.carrier = MeasureTheory.volume T.carrier := by
  have h1 : T.reverse.carrier =
      (fun y ↦ (-T.len) + y) ⁻¹' ((fun y ↦ (-1 : ℝ) * y) ⁻¹' T.carrier) := by
    ext y
    simp only [mem_reverse_carrier_iff, mem_preimage]
    have heq : (-1 : ℝ) * (-T.len + y) = T.len - y := by ring
    rw [heq]
  rw [h1, MeasureTheory.measure_preimage_add, Real.volume_preimage_mul_left (by norm_num)]
  simp

theorem interior_reverse {T : RThread} (h : interior T.carrier = ∅) :
    interior T.reverse.carrier = ∅ := by
  let e : ℝ ≃ₜ ℝ := Homeomorph.subLeft T.len
  have he : T.reverse.carrier = e '' T.carrier := rfl
  rw [he, ← e.image_interior, h, Set.image_empty]

end RThread

/-- `HasSmallGaps` is preserved by thread reversal. -/
theorem hasSmallGaps_reverse {T : RThread} {γ : ℕ → ℝ} (hT : HasSmallGaps T γ) :
    HasSmallGaps T.reverse γ := by
  intro k ⟨f, hf_inj, hf⟩
  refine hT k ⟨fun i ↦ (T.reverseIso (f i).2, T.reverseIso (f i).1), ?_, fun i ↦ ?_⟩
  · intro i j hij
    have h1 := congrArg Prod.fst hij
    have h2 := congrArg Prod.snd hij
    have h2' := T.reverseIso.injective h1
    have h1' := T.reverseIso.injective h2
    exact hf_inj (Prod.ext h1' h2')
  · refine ⟨(T.isGap_reverse_iff _ _).mp (hf i).1, ?_⟩
    rw [dist_comm, T.reverseIso.dist_eq]
    exact (hf i).2

/-- Reversing a totally separated thread yields a totally separated thread. -/
instance instTotallySeparatedSpace_reverse (T : RThread) [TotallySeparatedSpace T.Point] :
    TotallySeparatedSpace (T.reverse).Point where
  isTotallySeparated_univ := fun x _ y _ hxy ↦ by
    obtain ⟨u, v, hu, hv, hxu, hyv, hcov, hdisj⟩ :=
      TotallySeparatedSpace.isTotallySeparated_univ (x := T.reverseIso x) (y := T.reverseIso y)
        trivial trivial (fun h ↦ hxy (T.reverseIso.injective h))
    refine ⟨T.reverseIso ⁻¹' u, T.reverseIso ⁻¹' v, hu.preimage T.reverseIso.continuous,
      hv.preimage T.reverseIso.continuous, hxu, hyv, fun z _ ↦ hcov (mem_univ (T.reverseIso z)),
      hdisj.preimage _⟩

/-- Every fat Cantor thread `fatThread γ a ha ha1` has small gaps bounded by `γ.toFun`. -/
theorem hasSmallGaps_fatThread (γ : DeltaSeq) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    HasSmallGaps (fatThread γ a ha ha1) γ.toFun := by
  let T := fatThread γ a ha ha1
  let C : ℕ → T.Point × T.Point := fun k ↦
    (⟨ratPos (gapIdx γ k), left_mem_fatThreadSet γ k⟩,
     ⟨ratPos (gapIdx γ k) + γ.toFun k, right_mem_fatThreadSet γ k⟩)
  have hdist : ∀ k, dist (C k).1 (C k).2 = γ.toFun k :=
    fun k ↦ gapLength_fatThread_eq rfl rfl
  refine hasSmallGaps_of_enum (C := C) ?_ ?_ ?_
  · intro p q hpq
    obtain ⟨k, hkp, hkq⟩ := (isGap_fatThread_iff p q).mp hpq
    refine ⟨k, Prod.ext ?_ ?_⟩ <;> ext <;> [exact hkp.symm; exact hkq.symm]
  · intro i j hij
    dsimp only
    rw [hdist i, hdist j]
    exact γ.antitone hij
  · intro k
    rw [hdist k]

/-- If `γ.toFun 0 < r`, every gap of `fatThread γ a ha ha1` has length `< r`. -/
theorem gapLength_lt_of_fatThread {γ : DeltaSeq} {a r : ℝ} {ha : 0 < a} {ha1 : a ≤ 1}
    (hr : γ.toFun 0 < r) {p q : (fatThread γ a ha ha1).Point}
    (hgap : (fatThread γ a ha ha1).IsGap p q) :
    dist p q < r := by
  obtain ⟨k, hkp, hkq⟩ := (isGap_fatThread_iff p q).mp hgap
  rw [gapLength_fatThread_eq hkp hkq]
  exact (γ.antitone (Nat.zero_le k)).trans_lt hr

end Papers.arxiv_2206_10279
