module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pandelis Dodos, Konstantinos Tyros,
   "Anticoncentration and Berry–Esseen bounds for random tensors", arXiv:2205.00708,
   https://arxiv.org/abs/2205.00708, DOI: https://doi.org/10.1007/s00440-023-01211-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Exchangeability.TensorConditionalLaw
public import Mathlib.Probability.Moments.Variance

import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Independence.Map

/-!
# Framework, Assumptions, Parameters, and Hoeffding Operators for Random Tensors

Foundational definitions, assumptions, intrinsic parameters, and Hoeffding tensor operators for
normal approximation of linear functions of exchangeable random tensors (`arxiv-2205.00708`).

Finite index sets `[n]` and `[d]` are represented by `Fin n` and `Fin d`, so `[n]^d` is
`Fin d → Fin n` and doubly-indexed tensors live on `(Fin d → Fin n) → (Fin d → Fin n) → ℝ`.
Axis symmetry (`ProbabilityTheory.IsSymmetricTensor`), vanishing diagonal
(`ProbabilityTheory.IsVanishingDiagTensor`), vertex reindexing (`ProbabilityTheory.tensorReindex`),
finite-window restriction (`ProbabilityTheory.tensorFinRestrict`), axis permutation
(`ProbabilityTheory.tensorAxisPerm`), and infinite joint exchangeability and dissociation
(`ProbabilityTheory.JointlyExchangeableTensor`, `ProbabilityTheory.JointlyDissociatedTensor`) are
reused directly from `PaperLib.Probability.Exchangeability.TensorConditionalLaw`.

## Main declarations

- Index and pair-equivalence API: `injTupleSet`, `ExtendsPrefix`, `ExtendsSubset`,
  `TuplePairEquiv`, `canonIdx₀`, `canonOverlapIdx`, `pcIdx₁`, `pcIdx₂`, `pcIdx₃`, `pcIdx₄`,
  `canonIdx₀_def`, `pcIdx₁_def`, `pcIdx₂_def`, `pcIdx₃_def`, `pcIdx₄_def`.
- Assumptions and bridges: `IsExchangeableFinTensor`, `IsDissociatedFinTensor`, `IsTensorA1`,
  `IsTensorA2`, `IsTensorA3`, `IsDoubleTensorA5`, `IsDoubleTensorA6`,
  `isExchangeableFinTensor_tensorFinRestrict`, `isDissociatedFinTensor_tensorFinRestrict`.
- Intrinsic parameters: `tensorInner`, `tensorSeminorm`, `tensorDelta`,
  `integral_mul_eq_tensorDelta`, `abs_tensorDelta_le_one`, `tensorSigma`, `tensorOsc`, `tensorB`,
  `tensorKappa`, `tensorPC`.
- Hoeffding tensors, permutation statistics, and operators: `IsHoeffdingTensor`,
  `IsSingleHoeffdingTensor`, `permZStat`, `permWStatTerm`, `tensorSumOp`, `tensorAvgOp`,
  `tensorHoeffdingOp`, `doubleTensorAvgOp`, `doubleTensorHoeffdingOp`, `tensorSumPrefix`,
  `tensorAvgPrefix`, `doubleTensorAvgPrefix`, `isHoeffdingTensor_doubleTensorHoeffdingOp`,
  `isSingleHoeffdingTensor_tensorHoeffdingOp`,
  `doubleTensorHoeffdingOp_eq_tensorHoeffdingOp_uncurry`, `doubleTensorHoeffdingOp_mul`.
- Non-vacuity and separation witnesses on `[Nontrivial]` carriers for `IsHoeffdingTensor`,
  `IsTensorA3`, `IsDoubleTensorA5`, and `IsDoubleTensorA6`.

## Source correspondence

- `Tensors-v3.tex`:
  `\label{subsec1.1}`–`\label{subsec1.2}` (`(\mathcal{A}1)`–`(\mathcal{A}3)`, `\label{e1.1}`,
  `\label{e1.5}`, `\label{e1.6}`, `\label{e1.7}`, `\label{e1.9}`, `\label{e1.10}`),
  `\label{subsec2.1}` (`\label{e2.1}`, `\label{d2.1}`, `\label{e2.2}`, `\label{e2.3}`),
  `\label{subsec3.2}` (`\label{e3.7}`, dissociated tensors), `\label{sec4}`,
  `\label{subsec9.1}`–`\label{subsec9.2}` (`\label{e9.1}`–`\label{e9.4}`, `\label{f9.1}`,
  `\label{r9.1}`, `(\mathcal{A}5)`, `(\mathcal{A}6)`), `\label{l10.4}` (`\label{e10.11}`).
-/

@[expose] public section

open MeasureTheory Finset
open scoped BigOperators ENNReal ProbabilityTheory

namespace Papers.arxiv_2205_00708

open ProbabilityTheory

/-! ## Index Sets, Extensions, Pair Equivalence, and Canonical Test Multi-Indices -/

section IndexAPI

variable {n s d : ℕ}

/-- The finset `[n]^d_{\mathrm{Inj}}` of all injective multi-indices `Fin d → Fin n`. -/
def injTupleSet (n d : ℕ) : Finset (Fin d → Fin n) := Finset.univ.filter Function.Injective
theorem injTupleSet_def (n d : ℕ) : injTupleSet n d = Finset.univ.filter Function.Injective := rfl
@[simp, grind =] lemma mem_injTupleSet {i : Fin d → Fin n} :
    i ∈ injTupleSet n d ↔ Function.Injective i := by simp [injTupleSet]

/-- Prefix extension `j ⊑ i`: `i : Fin d → Fin n` agrees with `j : Fin s → Fin n` on `0, …, s-1`. -/
def ExtendsPrefix (hs : s ≤ d) (j : Fin s → Fin n) (i : Fin d → Fin n) : Prop :=
  ∀ r : Fin s, i (Fin.castLE hs r) = j r
theorem extendsPrefix_def (hs : s ≤ d) (j : Fin s → Fin n) (i : Fin d → Fin n) :
    ExtendsPrefix hs j i = ∀ r : Fin s, i (Fin.castLE hs r) = j r := rfl
@[simp, grind =] lemma extendsPrefix_iff {hs : s ≤ d} {j : Fin s → Fin n} {i : Fin d → Fin n} :
    ExtendsPrefix hs j i ↔ ∀ r : Fin s, i (Fin.castLE hs r) = j r := Iff.rfl
/-- Decidability of prefix extension `ExtendsPrefix`. -/
instance instDecidableExtendsPrefix {hs : s ≤ d} (j : Fin s → Fin n) (i : Fin d → Fin n) :
    Decidable (ExtendsPrefix hs j i) :=
  inferInstanceAs (Decidable (∀ r : Fin s, i (Fin.castLE hs r) = j r))

/-- Subset extension `j ⊑ i`: `i : Fin d → Fin n` restricts to `j : F → Fin n` on `F`. -/
def ExtendsSubset {F : Finset (Fin d)} (j : F → Fin n) (i : Fin d → Fin n) : Prop :=
  ∀ r : F, i r.1 = j r
theorem extendsSubset_def {F : Finset (Fin d)} (j : F → Fin n) (i : Fin d → Fin n) :
    ExtendsSubset j i = ∀ r : F, i r.1 = j r := rfl
@[simp, grind =] lemma extendsSubset_iff {F : Finset (Fin d)} {j : F → Fin n}
    {i : Fin d → Fin n} : ExtendsSubset j i ↔ ∀ r : F, i r.1 = j r := Iff.rfl
/-- Decidability of subset extension `ExtendsSubset`. -/
instance instDecidableExtendsSubset {F : Finset (Fin d)} (j : F → Fin n) (i : Fin d → Fin n) :
    Decidable (ExtendsSubset j i) :=
  inferInstanceAs (Decidable (∀ r : F, i r.1 = j r))

/-- Pair equivalence `(i, j) ~ (p, q)`: there exists `π : Equiv.Perm (Fin n)` with `p = π ∘ i`
and `q = π ∘ j`. -/
def TuplePairEquiv (ij pq : (Fin d → Fin n) × (Fin d → Fin n)) : Prop :=
  ∃ π : Equiv.Perm (Fin n), pq.1 = π ∘ ij.1 ∧ pq.2 = π ∘ ij.2
theorem tuplePairEquiv_def (ij pq : (Fin d → Fin n) × (Fin d → Fin n)) :
    TuplePairEquiv ij pq = ∃ π : Equiv.Perm (Fin n), pq.1 = π ∘ ij.1 ∧ pq.2 = π ∘ ij.2 := rfl
@[simp, grind =] lemma tuplePairEquiv_iff {ij pq : (Fin d → Fin n) × (Fin d → Fin n)} :
    TuplePairEquiv ij pq ↔ ∃ π : Equiv.Perm (Fin n), pq.1 = π ∘ ij.1 ∧ pq.2 = π ∘ ij.2 := Iff.rfl
/-- `TuplePairEquiv` is an equivalence relation on `(Fin d → Fin n) × (Fin d → Fin n)`. -/
theorem equivalence_tuplePairEquiv : Equivalence (TuplePairEquiv (n := n) (d := d)) where
  refl _ := ⟨1, rfl, rfl⟩
  symm := fun ⟨π, h1, h2⟩ ↦ ⟨π⁻¹, by rw [h1, ← Function.comp_assoc]; ext r; simp,
    by rw [h2, ← Function.comp_assoc]; ext r; simp⟩
  trans := fun ⟨π₁, h1, h2⟩ ⟨π₂, h3, h4⟩ ↦ ⟨π₂ * π₁, by rw [h3, h1]; rfl, by rw [h4, h2]; rfl⟩

/-- Canonical injective multi-index `(0, 1, …, d - 1)` when `2 * d ≤ n`. -/
def canonIdx₀ (h : 2 * d ≤ n) : Fin d → Fin n := fun r ↦ ⟨r.1, by omega⟩
theorem canonIdx₀_def (h : 2 * d ≤ n) : canonIdx₀ h = fun r : Fin d ↦ ⟨r.1, by omega⟩ := rfl
@[simp, grind =] lemma canonIdx₀_apply (h : 2 * d ≤ n) (r : Fin d) : (canonIdx₀ h r : ℕ) = r.1 :=
  rfl
/-- `canonIdx₀ h` is injective. -/
theorem injective_canonIdx₀ (h : 2 * d ≤ n) : Function.Injective (canonIdx₀ h) :=
  fun _ _ hr ↦ Fin.ext (by simpa [canonIdx₀] using congrArg Fin.val hr)

/-- Canonical injective multi-index `(0, …, s - 1, d, …, 2 * d - s - 1)` overlapping with
`canonIdx₀ h` in exactly `s` values (`s ≤ d`, `2 * d ≤ n`). -/
def canonOverlapIdx (h : 2 * d ≤ n) (s : ℕ) (hs : s ≤ d) : Fin d → Fin n :=
  fun r ↦ if r.1 < s then ⟨r.1, by omega⟩ else ⟨d + r.1 - s, by omega⟩
theorem canonOverlapIdx_def (h : 2 * d ≤ n) (s : ℕ) (hs : s ≤ d) :
    canonOverlapIdx h s hs =
      fun r : Fin d ↦ if r.1 < s then ⟨r.1, by omega⟩ else ⟨d + r.1 - s, by omega⟩ := rfl
@[simp, grind =] lemma canonOverlapIdx_apply_lt (h : 2 * d ≤ n) (s : ℕ) (hs : s ≤ d) {r : Fin d}
    (hr : r.1 < s) : (canonOverlapIdx h s hs r : ℕ) = r.1 := by simp [canonOverlapIdx, hr]
@[simp, grind =] lemma canonOverlapIdx_apply_ge (h : 2 * d ≤ n) (s : ℕ) (hs : s ≤ d) {r : Fin d}
    (hr : s ≤ r.1) : (canonOverlapIdx h s hs r : ℕ) = d + r.1 - s := by
  simp [canonOverlapIdx, Nat.not_lt.mpr hr]
/-- `canonOverlapIdx h s hs` is injective. -/
theorem injective_canonOverlapIdx (h : 2 * d ≤ n) (s : ℕ) (hs : s ≤ d) :
    Function.Injective (canonOverlapIdx h s hs) := by
  intro r₁ r₂ hr; have hv := congrArg Fin.val hr
  by_cases h1 : r₁.1 < s <;> by_cases h2 : r₂.1 < s
  · rw [canonOverlapIdx_apply_lt h s hs h1, canonOverlapIdx_apply_lt h s hs h2] at hv
    exact Fin.ext hv
  · rw [canonOverlapIdx_apply_lt h s hs h1,
      canonOverlapIdx_apply_ge h s hs (Nat.not_lt.mp h2)] at hv; omega
  · rw [canonOverlapIdx_apply_ge h s hs (Nat.not_lt.mp h1),
      canonOverlapIdx_apply_lt h s hs h2] at hv; omega
  · rw [canonOverlapIdx_apply_ge h s hs (Nat.not_lt.mp h1),
      canonOverlapIdx_apply_ge h s hs (Nat.not_lt.mp h2)] at hv; exact Fin.ext (by omega)
/-- The images of `canonIdx₀ h` and `canonOverlapIdx h s hs` intersect in exactly `s` elements. -/
theorem card_image_canonIdx₀_inter_canonOverlapIdx (h : 2 * d ≤ n) (s : ℕ) (hs : s ≤ d) :
    ((Finset.univ.image (canonIdx₀ h)) ∩ (Finset.univ.image (canonOverlapIdx h s hs))).card =
      s := by
  have hEq : (Finset.univ.image (canonIdx₀ h)) ∩ (Finset.univ.image (canonOverlapIdx h s hs)) =
      (Finset.univ : Finset (Fin s)).image (fun r : Fin s ↦ (⟨r.1, by omega⟩ : Fin n)) := by
    ext x; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨r₁, rfl⟩, ⟨r₂, hr₂⟩⟩; have hv := congrArg Fin.val hr₂
      by_cases hlt : r₂.1 < s
      · rw [canonOverlapIdx_apply_lt h s hs hlt, canonIdx₀_apply] at hv
        exact ⟨⟨r₂.1, hlt⟩, Fin.ext hv⟩
      · rw [canonOverlapIdx_apply_ge h s hs (Nat.not_lt.mp hlt), canonIdx₀_apply] at hv; omega
    · rintro ⟨r, rfl⟩
      exact ⟨⟨⟨r.1, by omega⟩, Fin.ext rfl⟩,
        ⟨⟨r.1, by omega⟩, Fin.ext (canonOverlapIdx_apply_lt h s hs r.2)⟩⟩
  rw [hEq, Finset.card_image_of_injective _ fun _ _ hab ↦
    Fin.ext (by simpa using congrArg Fin.val hab)]
  simp

/-- First canonical multi-index `(0, …, d - 1)` for parallelepipedal correlation (`1 ≤ d`,
`4 * d ≤ n`). -/
def pcIdx₁ (hd : 1 ≤ d) (h : 4 * d ≤ n) : Fin d → Fin n := fun r ↦ ⟨r.1, by omega⟩
/-- Second canonical multi-index for parallelepipedal correlation: `0` at `d = 1`, and
`(0, d, …, 2 * d - 2)` at `d ≥ 2`. -/
def pcIdx₂ (hd : 1 ≤ d) (h : 4 * d ≤ n) : Fin d → Fin n :=
  fun r ↦ if r.1 = 0 then ⟨0, by omega⟩ else ⟨d + r.1 - 1, by omega⟩
/-- Third canonical multi-index for parallelepipedal correlation: `1` at `d = 1`, and
`(2 * d - 1, …, 3 * d - 2)` at `d ≥ 2`. -/
def pcIdx₃ (hd : 1 ≤ d) (h : 4 * d ≤ n) : Fin d → Fin n := fun r ↦ ⟨2 * d - 1 + r.1, by omega⟩
/-- Fourth canonical multi-index for parallelepipedal correlation: `1` at `d = 1`, and
`(2 * d - 1, 3 * d - 1, …, 4 * d - 3)` at `d ≥ 2`. -/
def pcIdx₄ (hd : 1 ≤ d) (h : 4 * d ≤ n) : Fin d → Fin n :=
  fun r ↦ if r.1 = 0 then ⟨2 * d - 1, by omega⟩ else ⟨3 * d + r.1 - 2, by omega⟩
theorem pcIdx₁_def (hd : 1 ≤ d) (h : 4 * d ≤ n) :
    pcIdx₁ hd h = fun r : Fin d ↦ ⟨r.1, by omega⟩ := rfl
theorem pcIdx₂_def (hd : 1 ≤ d) (h : 4 * d ≤ n) :
    pcIdx₂ hd h = fun r : Fin d ↦ if r.1 = 0 then ⟨0, by omega⟩ else ⟨d + r.1 - 1, by omega⟩ := rfl
theorem pcIdx₃_def (hd : 1 ≤ d) (h : 4 * d ≤ n) :
    pcIdx₃ hd h = fun r : Fin d ↦ ⟨2 * d - 1 + r.1, by omega⟩ := rfl
theorem pcIdx₄_def (hd : 1 ≤ d) (h : 4 * d ≤ n) :
    pcIdx₄ hd h =
      fun r : Fin d ↦ if r.1 = 0 then ⟨2 * d - 1, by omega⟩ else ⟨3 * d + r.1 - 2, by omega⟩ := rfl
@[simp, grind =] lemma pcIdx₁_apply (hd : 1 ≤ d) (h : 4 * d ≤ n) (r : Fin d) :
    (pcIdx₁ hd h r : ℕ) = r.1 := rfl
@[simp, grind =] lemma pcIdx₂_apply_zero (hd : 1 ≤ d) (h : 4 * d ≤ n) {r : Fin d}
    (hr : r.1 = 0) : (pcIdx₂ hd h r : ℕ) = 0 := by simp [pcIdx₂, hr]
@[simp, grind =] lemma pcIdx₂_apply_pos (hd : 1 ≤ d) (h : 4 * d ≤ n) {r : Fin d}
    (hr : r.1 ≠ 0) : (pcIdx₂ hd h r : ℕ) = d + r.1 - 1 := by simp [pcIdx₂, hr]
@[simp, grind =] lemma pcIdx₃_apply (hd : 1 ≤ d) (h : 4 * d ≤ n) (r : Fin d) :
    (pcIdx₃ hd h r : ℕ) = 2 * d - 1 + r.1 := rfl
@[simp, grind =] lemma pcIdx₄_apply_zero (hd : 1 ≤ d) (h : 4 * d ≤ n) {r : Fin d}
    (hr : r.1 = 0) : (pcIdx₄ hd h r : ℕ) = 2 * d - 1 := by simp [pcIdx₄, hr]
@[simp, grind =] lemma pcIdx₄_apply_pos (hd : 1 ≤ d) (h : 4 * d ≤ n) {r : Fin d}
    (hr : r.1 ≠ 0) : (pcIdx₄ hd h r : ℕ) = 3 * d + r.1 - 2 := by simp [pcIdx₄, hr]
/-- At `d = 1`, `pcIdx₁` and `pcIdx₂` both equal the constant `0` map. -/
theorem pcIdx₁_eq_pcIdx₂_of_eq_one (h : 4 * 1 ≤ n) :
    pcIdx₁ (le_refl 1) h = pcIdx₂ (le_refl 1) h := by funext r; fin_cases r; rfl
/-- At `d = 1`, `pcIdx₃` and `pcIdx₄` both equal the constant `1` map. -/
theorem pcIdx₃_eq_pcIdx₄_of_eq_one (h : 4 * 1 ≤ n) :
    pcIdx₃ (le_refl 1) h = pcIdx₄ (le_refl 1) h := by funext r; fin_cases r; rfl
/-- `pcIdx₁ hd h` is injective. -/
theorem injective_pcIdx₁ (hd : 1 ≤ d) (h : 4 * d ≤ n) : Function.Injective (pcIdx₁ hd h) :=
  fun _ _ hr ↦ Fin.ext (by simpa [pcIdx₁] using congrArg Fin.val hr)
/-- `pcIdx₂ hd h` is injective. -/
theorem injective_pcIdx₂ (hd : 1 ≤ d) (h : 4 * d ≤ n) : Function.Injective (pcIdx₂ hd h) := by
  intro r₁ r₂ hr; have hv := congrArg Fin.val hr
  by_cases h1 : r₁.1 = 0 <;> by_cases h2 : r₂.1 = 0
  · exact Fin.ext (by omega)
  · rw [pcIdx₂_apply_zero hd h h1, pcIdx₂_apply_pos hd h h2] at hv; omega
  · rw [pcIdx₂_apply_pos hd h h1, pcIdx₂_apply_zero hd h h2] at hv; omega
  · rw [pcIdx₂_apply_pos hd h h1, pcIdx₂_apply_pos hd h h2] at hv; exact Fin.ext (by omega)
/-- `pcIdx₃ hd h` is injective. -/
theorem injective_pcIdx₃ (hd : 1 ≤ d) (h : 4 * d ≤ n) : Function.Injective (pcIdx₃ hd h) := by
  intro r₁ r₂ hr; have hv := congrArg Fin.val hr
  rw [pcIdx₃_apply, pcIdx₃_apply] at hv; exact Fin.ext (by omega)
/-- `pcIdx₄ hd h` is injective. -/
theorem injective_pcIdx₄ (hd : 1 ≤ d) (h : 4 * d ≤ n) : Function.Injective (pcIdx₄ hd h) := by
  intro r₁ r₂ hr; have hv := congrArg Fin.val hr
  by_cases h1 : r₁.1 = 0 <;> by_cases h2 : r₂.1 = 0
  · exact Fin.ext (by omega)
  · rw [pcIdx₄_apply_zero hd h h1, pcIdx₄_apply_pos hd h h2] at hv; omega
  · rw [pcIdx₄_apply_pos hd h h1, pcIdx₄_apply_zero hd h h2] at hv; omega
  · rw [pcIdx₄_apply_pos hd h h1, pcIdx₄_apply_pos hd h h2] at hv; exact Fin.ext (by omega)
/-- The vertex support of `(pcIdx₁, pcIdx₂)` is disjoint from that of `(pcIdx₃, pcIdx₄)`. -/
theorem disjoint_pcIdx₁₂_pcIdx₃₄ (hd : 1 ≤ d) (h : 4 * d ≤ n) :
    Disjoint ((Finset.univ.image (pcIdx₁ hd h)) ∪ (Finset.univ.image (pcIdx₂ hd h)))
      ((Finset.univ.image (pcIdx₃ hd h)) ∪ (Finset.univ.image (pcIdx₄ hd h))) := by
  rw [Finset.disjoint_left]; intro x hx₁₂ hx₃₄
  have hlt : x.1 < 2 * d - 1 := by
    rcases Finset.mem_union.mp hx₁₂ with hx₁ | hx₂
    · rcases Finset.mem_image.mp hx₁ with ⟨r, _, rfl⟩; simp only [pcIdx₁_apply]; omega
    · rcases Finset.mem_image.mp hx₂ with ⟨r, _, rfl⟩
      by_cases hr : r.1 = 0
      · rw [pcIdx₂_apply_zero hd h hr]; omega
      · rw [pcIdx₂_apply_pos hd h hr]; omega
  have hge : 2 * d - 1 ≤ x.1 := by
    rcases Finset.mem_union.mp hx₃₄ with hx₃ | hx₄
    · rcases Finset.mem_image.mp hx₃ with ⟨r, _, rfl⟩; simp only [pcIdx₃_apply]; omega
    · rcases Finset.mem_image.mp hx₄ with ⟨r, _, rfl⟩
      by_cases hr : r.1 = 0
      · rw [pcIdx₄_apply_zero hd h hr]
      · rw [pcIdx₄_apply_pos hd h hr]; omega
  omega
/-- `pcIdx₁` and `pcIdx₂` share exactly one vertex (`0`). -/
theorem card_image_pcIdx₁_inter_pcIdx₂ (hd : 1 ≤ d) (h : 4 * d ≤ n) :
    ((Finset.univ.image (pcIdx₁ hd h)) ∩ (Finset.univ.image (pcIdx₂ hd h))).card = 1 := by
  have hEq : (Finset.univ.image (pcIdx₁ hd h)) ∩ (Finset.univ.image (pcIdx₂ hd h)) =
      {(⟨0, by omega⟩ : Fin n)} := by
    ext x; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨r₁, rfl⟩, ⟨r₂, hr₂⟩⟩; have hv := congrArg Fin.val hr₂
      by_cases h2 : r₂.1 = 0
      · rw [pcIdx₂_apply_zero hd h h2, pcIdx₁_apply] at hv; exact Fin.ext hv.symm
      · rw [pcIdx₂_apply_pos hd h h2, pcIdx₁_apply] at hv; omega
    · rintro rfl
      exact ⟨⟨⟨0, by omega⟩, Fin.ext rfl⟩, ⟨⟨0, by omega⟩, Fin.ext (pcIdx₂_apply_zero hd h rfl)⟩⟩
  rw [hEq, Finset.card_singleton]
/-- `pcIdx₃` and `pcIdx₄` share exactly one vertex (`2 * d - 1`). -/
theorem card_image_pcIdx₃_inter_pcIdx₄ (hd : 1 ≤ d) (h : 4 * d ≤ n) :
    ((Finset.univ.image (pcIdx₃ hd h)) ∩ (Finset.univ.image (pcIdx₄ hd h))).card = 1 := by
  have hEq : (Finset.univ.image (pcIdx₃ hd h)) ∩ (Finset.univ.image (pcIdx₄ hd h)) =
      {(⟨2 * d - 1, by omega⟩ : Fin n)} := by
    ext x; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨r₁, rfl⟩, ⟨r₂, hr₂⟩⟩; have hv := congrArg Fin.val hr₂
      by_cases h2 : r₂.1 = 0
      · rw [pcIdx₄_apply_zero hd h h2, pcIdx₃_apply] at hv
        exact Fin.ext (by change (pcIdx₃ hd h r₁ : ℕ) = 2 * d - 1; rw [pcIdx₃_apply]; omega)
      · rw [pcIdx₄_apply_pos hd h h2, pcIdx₃_apply] at hv; omega
    · rintro rfl
      exact ⟨⟨⟨0, by omega⟩, Fin.ext (by simp [pcIdx₃])⟩,
        ⟨⟨0, by omega⟩, Fin.ext (pcIdx₄_apply_zero hd h rfl)⟩⟩
  rw [hEq, Finset.card_singleton]

end IndexAPI

/-! ## Finite Exchangeability, Dissociativity, and Assumptions `(\mathcal{A}1)`–`(\mathcal{A}6)` -/

section Assumptions

variable {n d r : ℕ} {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- A finite `d`-ary random tensor `X : (Fin d → Fin n) → Ω → α` is **exchangeable** under `μ` if
every vertex permutation `π : Equiv.Perm (Fin n)` preserves its joint law. -/
def IsExchangeableFinTensor (μ : Measure Ω) (X : (Fin d → Fin n) → Ω → α) : Prop :=
  ∀ π : Equiv.Perm (Fin n),
    μ.map (fun ω (i : Fin d → Fin n) ↦ X (π ∘ i) ω) = μ.map (fun ω (i : Fin d → Fin n) ↦ X i ω)
theorem isExchangeableFinTensor_def (μ : Measure Ω) (X : (Fin d → Fin n) → Ω → α) :
    IsExchangeableFinTensor μ X = ∀ π : Equiv.Perm (Fin n),
      μ.map (fun ω (i : Fin d → Fin n) ↦ X (π ∘ i) ω) =
        μ.map (fun ω (i : Fin d → Fin n) ↦ X i ω) := rfl
@[simp, grind =] lemma isExchangeableFinTensor_iff {μ : Measure Ω}
    {X : (Fin d → Fin n) → Ω → α} :
    IsExchangeableFinTensor μ X ↔ ∀ π : Equiv.Perm (Fin n),
      μ.map (fun ω (i : Fin d → Fin n) ↦ X (π ∘ i) ω) =
        μ.map (fun ω (i : Fin d → Fin n) ↦ X i ω) := Iff.rfl

/-- A finite `d`-ary random tensor `X : (Fin d → Fin n) → Ω → α` is **dissociated** under `μ` if
sub-tensors on `K^d` and `L^d` are independent for all disjoint `K, L : Finset (Fin n)`. -/
def IsDissociatedFinTensor (μ : Measure Ω) (X : (Fin d → Fin n) → Ω → α) : Prop :=
  ∀ K L : Finset (Fin n), Disjoint K L →
    IndepFun (fun ω ↦ (Fintype.piFinset fun _ : Fin d ↦ K).restrict (fun i ↦ X i ω))
      (fun ω ↦ (Fintype.piFinset fun _ : Fin d ↦ L).restrict (fun i ↦ X i ω)) μ
theorem isDissociatedFinTensor_def (μ : Measure Ω) (X : (Fin d → Fin n) → Ω → α) :
    IsDissociatedFinTensor μ X = ∀ K L : Finset (Fin n), Disjoint K L →
      IndepFun (fun ω ↦ (Fintype.piFinset fun _ : Fin d ↦ K).restrict (fun i ↦ X i ω))
        (fun ω ↦ (Fintype.piFinset fun _ : Fin d ↦ L).restrict (fun i ↦ X i ω)) μ := rfl
@[simp, grind =] lemma isDissociatedFinTensor_iff {μ : Measure Ω}
    {X : (Fin d → Fin n) → Ω → α} :
    IsDissociatedFinTensor μ X ↔ ∀ K L : Finset (Fin n), Disjoint K L →
      IndepFun (fun ω ↦ (Fintype.piFinset fun _ : Fin d ↦ K).restrict (fun i ↦ X i ω))
        (fun ω ↦ (Fintype.piFinset fun _ : Fin d ↦ L).restrict (fun i ↦ X i ω)) μ := Iff.rfl

/-- Restricting an infinite jointly exchangeable tensor on `ℕ` via `tensorFinRestrict n` yields
an `IsExchangeableFinTensor`. -/
theorem isExchangeableFinTensor_tensorFinRestrict {μ : Measure Ω} {X : (Fin d → ℕ) → Ω → α}
    (hX : JointlyExchangeableTensor μ X) (hmeas : ∀ i, AEMeasurable (X i) μ) :
    IsExchangeableFinTensor μ (fun i ω ↦ tensorFinRestrict n (fun j ↦ X j ω) i) := by
  rw [isExchangeableFinTensor_iff]; intro π
  let σ : Equiv.Perm ℕ := Equiv.Perm.viaFintypeEmbedding π Fin.valEmbedding
  have hcomm : (fun ω (i : Fin d → Fin n) ↦ X (fun r ↦ ((π ∘ i) r : ℕ)) ω) =
      tensorFinRestrict n ∘ (fun ω (j : Fin d → ℕ) ↦ X (σ ∘ j) ω) := by
    funext ω i; exact congrArg (fun j ↦ X j ω) (funext fun r ↦ by
      simpa [σ] using (Equiv.Perm.viaFintypeEmbedding_apply_image π Fin.valEmbedding (i r)).symm)
  simp only [tensorFinRestrict_apply]
  rw [hcomm, show (fun ω (i : Fin d → Fin n) ↦ X (fun r ↦ (i r : ℕ)) ω) =
      tensorFinRestrict n ∘ (fun ω (j : Fin d → ℕ) ↦ X j ω) from rfl,
    ← AEMeasurable.map_map_of_aemeasurable (measurable_tensorFinRestrict n).aemeasurable
      (AEMeasurable.of_eval fun j ↦ hmeas (σ ∘ j)),
    ← AEMeasurable.map_map_of_aemeasurable (measurable_tensorFinRestrict n).aemeasurable
      (AEMeasurable.of_eval hmeas),
    (jointlyExchangeableTensor_iff.mp hX) σ]

/-- Restricting a coordinatewise measurable infinite jointly dissociated tensor on `ℕ` under a
zero-or-probability measure `μ` via `tensorFinRestrict n` yields an `IsDissociatedFinTensor`. -/
theorem isDissociatedFinTensor_tensorFinRestrict {μ : Measure Ω} [IsZeroOrProbabilityMeasure μ]
    {X : (Fin d → ℕ) → Ω → α} (hX : JointlyDissociatedTensor μ X)
    (hmeas : ∀ i, Measurable (X i)) :
    IsDissociatedFinTensor μ (fun i ω ↦ tensorFinRestrict n (fun j ↦ X j ω) i) := by
  rw [isDissociatedFinTensor_iff]; intro K L hKL
  have hind := (jointlyDissociatedTensor_iff_indepFun_restrict hmeas).1 hX
    (K.map Fin.valEmbedding) (L.map Fin.valEmbedding) ((Finset.disjoint_map _).2 hKL)
  let liftCube (S : Finset (Fin n)) :
      (↥(Fintype.piFinset fun _ : Fin d ↦ S.map Fin.valEmbedding) → α) →
        (↥(Fintype.piFinset fun _ : Fin d ↦ S) → α) :=
    fun z q ↦ z ⟨fun r ↦ (q.1 r : ℕ), Fintype.mem_piFinset.2 fun r ↦
      Finset.mem_map_of_mem Fin.valEmbedding (Fintype.mem_piFinset.1 q.2 r)⟩
  exact hind.comp (φ := liftCube K) (ψ := liftCube L)
    (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
    (Measurable.of_eval fun _ ↦ measurable_pi_apply _)

/-- Assumption `(\mathcal{A}1)`: each entry is `AEMeasurable` with zero mean, second moment at
most `1`, and finite absolute third moment. -/
def IsTensorA1 (μ : Measure Ω) (X : (Fin d → Fin n) → Ω → ℝ) : Prop :=
  ∀ i : Fin d → Fin n, AEMeasurable (X i) μ ∧ (∫ ω, X i ω ∂μ) = 0 ∧
    (∫ ω, (X i ω) ^ 2 ∂μ) ≤ 1 ∧ (∫⁻ ω, ‖X i ω‖ₑ ^ (3 : ℝ) ∂μ) < ∞
theorem isTensorA1_def (μ : Measure Ω) (X : (Fin d → Fin n) → Ω → ℝ) :
    IsTensorA1 μ X = ∀ i : Fin d → Fin n, AEMeasurable (X i) μ ∧ (∫ ω, X i ω ∂μ) = 0 ∧
      (∫ ω, (X i ω) ^ 2 ∂μ) ≤ 1 ∧ (∫⁻ ω, ‖X i ω‖ₑ ^ (3 : ℝ) ∂μ) < ∞ := rfl
@[simp, grind =] lemma isTensorA1_iff {μ : Measure Ω} {X : (Fin d → Fin n) → Ω → ℝ} :
    IsTensorA1 μ X ↔ ∀ i : Fin d → Fin n, AEMeasurable (X i) μ ∧ (∫ ω, X i ω ∂μ) = 0 ∧
      (∫ ω, (X i ω) ^ 2 ∂μ) ≤ 1 ∧ (∫⁻ ω, ‖X i ω‖ₑ ^ (3 : ℝ) ∂μ) < ∞ := Iff.rfl

/-- Under `IsTensorA1`, every entry `X i` belongs to `L^3(μ)`. -/
theorem IsTensorA1.memLp_three {μ : Measure Ω} {X : (Fin d → Fin n) → Ω → ℝ}
    (h : IsTensorA1 μ X) (i : Fin d → Fin n) : MemLp (X i) 3 μ := by
  obtain ⟨hmeas, _, _, h3⟩ := h i
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
    hmeas.aestronglyMeasurable]
  simpa using h3
/-- Under `IsTensorA1` and a finite measure `μ`, every entry `X i` belongs to `L^2(μ)`. -/
theorem IsTensorA1.memLp_two {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : (Fin d → Fin n) → Ω → ℝ} (h : IsTensorA1 μ X) (i : Fin d → Fin n) :
    MemLp (X i) 2 μ := (h.memLp_three i).mono_exponent (by norm_num)
/-- Under `IsTensorA1` and a finite measure `μ`, every entry `X i` is integrable. -/
theorem IsTensorA1.integrable {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : (Fin d → Fin n) → Ω → ℝ} (h : IsTensorA1 μ X) (i : Fin d → Fin n) :
    Integrable (X i) μ := (h.memLp_two i).integrable (by norm_num)
/-- Under `IsTensorA1` and a finite measure `μ`, every product `X i * X j` is integrable. -/
theorem IsTensorA1.integrable_mul {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : (Fin d → Fin n) → Ω → ℝ} (h : IsTensorA1 μ X) (i j : Fin d → Fin n) :
    Integrable (fun ω ↦ X i ω * X j ω) μ := (h.memLp_two i).integrable_mul (h.memLp_two j)

/-- Assumption `(\mathcal{A}2)`: `X` is pointwise axis-symmetric, exchangeable, and has vanishing
generalized diagonal. -/
def IsTensorA2 (μ : Measure Ω) (X : (Fin d → Fin n) → Ω → ℝ) : Prop :=
  (∀ ω, IsSymmetricTensor (fun i ↦ X i ω)) ∧ IsExchangeableFinTensor μ X ∧
    (∀ ω, IsVanishingDiagTensor (fun i ↦ X i ω))
theorem isTensorA2_def (μ : Measure Ω) (X : (Fin d → Fin n) → Ω → ℝ) :
    IsTensorA2 μ X = ((∀ ω, IsSymmetricTensor (fun i ↦ X i ω)) ∧ IsExchangeableFinTensor μ X ∧
      (∀ ω, IsVanishingDiagTensor (fun i ↦ X i ω))) := rfl
@[simp, grind =] lemma isTensorA2_iff {μ : Measure Ω} {X : (Fin d → Fin n) → Ω → ℝ} :
    IsTensorA2 μ X ↔ (∀ ω, IsSymmetricTensor (fun i ↦ X i ω)) ∧ IsExchangeableFinTensor μ X ∧
      (∀ ω, IsVanishingDiagTensor (fun i ↦ X i ω)) := Iff.rfl

/-- Assumption `(\mathcal{A}3)`: deterministic real tensor `θ` is axis-symmetric and has vanishing
generalized diagonal. -/
def IsTensorA3 (θ : (Fin d → Fin n) → ℝ) : Prop := IsSymmetricTensor θ ∧ IsVanishingDiagTensor θ
theorem isTensorA3_def (θ : (Fin d → Fin n) → ℝ) :
    IsTensorA3 θ = (IsSymmetricTensor θ ∧ IsVanishingDiagTensor θ) := rfl
@[simp, grind =] lemma isTensorA3_iff {θ : (Fin d → Fin n) → ℝ} :
    IsTensorA3 θ ↔ IsSymmetricTensor θ ∧ IsVanishingDiagTensor θ := Iff.rfl

/-- Assumption `(\mathcal{A}5)`: doubly-indexed real tensor `ζ` is invariant under independent axis
permutations in both multi-index arguments. -/
def IsDoubleTensorA5 (ζ : (Fin r → Fin n) → (Fin r → Fin n) → ℝ) : Prop :=
  ∀ (i j : Fin r → Fin n) (τ ρ : Equiv.Perm (Fin r)), ζ (i ∘ τ) (j ∘ ρ) = ζ i j
theorem isDoubleTensorA5_def (ζ : (Fin r → Fin n) → (Fin r → Fin n) → ℝ) :
    IsDoubleTensorA5 ζ =
      ∀ (i j : Fin r → Fin n) (τ ρ : Equiv.Perm (Fin r)), ζ (i ∘ τ) (j ∘ ρ) = ζ i j := rfl
@[simp, grind =] lemma isDoubleTensorA5_iff {ζ : (Fin r → Fin n) → (Fin r → Fin n) → ℝ} :
    IsDoubleTensorA5 ζ ↔
      ∀ (i j : Fin r → Fin n) (τ ρ : Equiv.Perm (Fin r)), ζ (i ∘ τ) (j ∘ ρ) = ζ i j := Iff.rfl

/-- Assumption `(\mathcal{A}6)`: doubly-indexed real tensor `ζ` vanishes whenever either argument
is non-injective. -/
def IsDoubleTensorA6 (ζ : (Fin r → Fin n) → (Fin r → Fin n) → ℝ) : Prop :=
  ∀ i j : Fin r → Fin n, (¬Function.Injective i ∨ ¬Function.Injective j) → ζ i j = 0
theorem isDoubleTensorA6_def (ζ : (Fin r → Fin n) → (Fin r → Fin n) → ℝ) :
    IsDoubleTensorA6 ζ =
      ∀ i j : Fin r → Fin n, (¬Function.Injective i ∨ ¬Function.Injective j) → ζ i j = 0 := rfl
@[simp, grind =] lemma isDoubleTensorA6_iff {ζ : (Fin r → Fin n) → (Fin r → Fin n) → ℝ} :
    IsDoubleTensorA6 ζ ↔
      ∀ i j : Fin r → Fin n, (¬Function.Injective i ∨ ¬Function.Injective j) → ζ i j = 0 :=
  Iff.rfl

end Assumptions

/-! ## Intrinsic Parameters of Deterministic and Random Tensors -/

section Parameters

variable {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Linear pairing `⟨θ, x⟩ = ∑ i, θ i * x i` of two `d`-ary real tensors on `Fin n`. -/
def tensorInner (θ x : (Fin d → Fin n) → ℝ) : ℝ := ∑ i : Fin d → Fin n, θ i * x i
theorem tensorInner_def (θ x : (Fin d → Fin n) → ℝ) :
    tensorInner θ x = ∑ i : Fin d → Fin n, θ i * x i := rfl
@[simp, grind =] lemma tensorInner_apply (θ x : (Fin d → Fin n) → ℝ) :
    tensorInner θ x = ∑ i : Fin d → Fin n, θ i * x i := rfl

/-- The `s`-th tensor seminorm `|||θ|||_s = (∑_{j ∈ [n]^s} (∑_{j ⊑ i ∈ [n]^d} θ_i)^2)^{1/2}`. -/
noncomputable def tensorSeminorm (s : ℕ) (hs : s ≤ d) (θ : (Fin d → Fin n) → ℝ) : ℝ :=
  Real.sqrt (∑ j : Fin s → Fin n, (∑ i ∈ Finset.univ.filter (ExtendsPrefix hs j), θ i) ^ 2)
theorem tensorSeminorm_def (s : ℕ) (hs : s ≤ d) (θ : (Fin d → Fin n) → ℝ) :
    tensorSeminorm s hs θ = Real.sqrt (∑ j : Fin s → Fin n,
      (∑ i ∈ Finset.univ.filter (ExtendsPrefix hs j), θ i) ^ 2) := rfl
/-- `tensorSeminorm s hs θ` is nonnegative. -/
theorem tensorSeminorm_nonneg (s : ℕ) (hs : s ≤ d) (θ : (Fin d → Fin n) → ℝ) :
    0 ≤ tensorSeminorm s hs θ := Real.sqrt_nonneg _
/-- The square of `tensorSeminorm s hs θ` equals the sum of squared prefix sums. -/
theorem tensorSeminorm_sq (s : ℕ) (hs : s ≤ d) (θ : (Fin d → Fin n) → ℝ) :
    tensorSeminorm s hs θ ^ 2 =
      ∑ j : Fin s → Fin n, (∑ i ∈ Finset.univ.filter (ExtendsPrefix hs j), θ i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
/-- At `s = 0`, `tensorSeminorm 0 _ θ = |∑ i, θ i|`. -/
@[simp] theorem tensorSeminorm_zero (θ : (Fin d → Fin n) → ℝ) :
    tensorSeminorm 0 (Nat.zero_le d) θ = |∑ i : Fin d → Fin n, θ i| := by
  rw [tensorSeminorm_def]
  have hfilt : ∀ j : Fin 0 → Fin n,
      Finset.univ.filter (ExtendsPrefix (Nat.zero_le d) j) = Finset.univ := fun _ ↦ by
    ext i; simp [ExtendsPrefix]
  simp only [hfilt, Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul]
  exact Real.sqrt_sq_eq_abs _
/-- At `s = d`, `tensorSeminorm d _ θ = √(∑ i, (θ i)^2)`. -/
@[simp] theorem tensorSeminorm_self (θ : (Fin d → Fin n) → ℝ) :
    tensorSeminorm d (le_refl d) θ = Real.sqrt (∑ i : Fin d → Fin n, θ i ^ 2) := by
  rw [tensorSeminorm_def]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfilt : Finset.univ.filter (ExtendsPrefix (le_refl d) j) = {j} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      ExtendsPrefix, Fin.castLE_refl]
    exact ⟨fun h ↦ funext h, fun h r ↦ congrFun h r⟩
  rw [hfilt, Finset.sum_singleton]

/-- Correlation parameter `δ_s(X) = E[X_{canonIdx₀} * X_{canonOverlapIdx s}]` (`s ≤ d`,
`2 * d ≤ n`). -/
noncomputable def tensorDelta (h : 2 * d ≤ n) (s : ℕ) (hs : s ≤ d) (μ : Measure Ω)
    (X : (Fin d → Fin n) → Ω → ℝ) : ℝ :=
  ∫ ω, X (canonIdx₀ h) ω * X (canonOverlapIdx h s hs) ω ∂μ
theorem tensorDelta_def (h : 2 * d ≤ n) (s : ℕ) (hs : s ≤ d) (μ : Measure Ω)
    (X : (Fin d → Fin n) → Ω → ℝ) :
    tensorDelta h s hs μ X = ∫ ω, X (canonIdx₀ h) ω * X (canonOverlapIdx h s hs) ω ∂μ := rfl

private lemma exists_perm_and_axisPerms_of_card_inter (h : 2 * d ≤ n) {s : ℕ} (hs : s ≤ d)
    {i j : Fin d → Fin n} (hi : Function.Injective i) (hj : Function.Injective j)
    (hcard : ((Finset.univ.image i) ∩ (Finset.univ.image j)).card = s) :
    ∃ (π : Equiv.Perm (Fin n)) (τ₁ τ₂ : Equiv.Perm (Fin d)),
      π ∘ canonIdx₀ h = i ∘ τ₁ ∧ π ∘ canonOverlapIdx h s hs = j ∘ τ₂ := by
  classical
  let A := Finset.univ.image i; let B := Finset.univ.image j; let C := A ∩ B
  have hA : A.card = d := by
    rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]
  have hB : B.card = d := by
    rw [Finset.card_image_of_injective _ hj, Finset.card_univ, Fintype.card_fin]
  have hAs : (A \ C).card = d - s := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, hA, hcard]
  have hBs : (B \ C).card = d - s := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hB, hcard]
  let eC : Fin s ≃ ↥C :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hcard)).symm
  let eA : Fin (d - s) ≃ ↥(A \ C) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hAs)).symm
  let eB : Fin (d - s) ≃ ↥(B \ C) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hBs)).symm
  let f : Fin (2 * d - s) → Fin n := fun k ↦
    if hk1 : k.1 < s then (eC ⟨k.1, hk1⟩).1
    else if hk2 : k.1 < d then (eA ⟨k.1 - s, by omega⟩).1
    else (eB ⟨k.1 - d, by omega⟩).1
  have hf_notC : ∀ k : Fin (2 * d - s), ¬(k.1 < s) → f k ∉ C := fun k hk ↦ by
    by_cases hk2 : k.1 < d
    · simp only [f, hk, hk2, ↓reduceDIte]; exact (Finset.mem_sdiff.mp (eA _).2).2
    · simp only [f, hk, hk2, ↓reduceDIte]; exact (Finset.mem_sdiff.mp (eB _).2).2
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ hk
    by_cases h1 : k₁.1 < s <;> by_cases h2 : k₂.1 < s
    · simp only [f, h1, h2, ↓reduceDIte] at hk
      exact Fin.ext (by simpa using congrArg Fin.val (eC.injective (Subtype.ext hk)))
    · exact (hf_notC k₂ h2 (hk ▸ by simp only [f, h1, ↓reduceDIte]; exact (eC _).2)).elim
    · exact (hf_notC k₁ h1 (hk.symm ▸ by simp only [f, h2, ↓reduceDIte]; exact (eC _).2)).elim
    · by_cases h1' : k₁.1 < d <;> by_cases h2' : k₂.1 < d
      · simp only [f, h1, h2, h1', h2', ↓reduceDIte] at hk
        have hv := congrArg Fin.val (eA.injective (Subtype.ext hk)); simp only at hv
        exact Fin.ext (by omega)
      · have hm1 : f k₁ ∈ A := by
          simp only [f, h1, h1', ↓reduceDIte]; exact (Finset.mem_sdiff.mp (eA _).2).1
        have hm2 : f k₂ ∈ B \ C := by simp only [f, h2, h2', ↓reduceDIte]; exact (eB _).2
        exact ((Finset.mem_sdiff.mp hm2).2
          (Finset.mem_inter.mpr ⟨hk ▸ hm1, (Finset.mem_sdiff.mp hm2).1⟩)).elim
      · have hm2 : f k₂ ∈ A := by
          simp only [f, h2, h2', ↓reduceDIte]; exact (Finset.mem_sdiff.mp (eA _).2).1
        have hm1 : f k₁ ∈ B \ C := by simp only [f, h1, h1', ↓reduceDIte]; exact (eB _).2
        exact ((Finset.mem_sdiff.mp hm1).2
          (Finset.mem_inter.mpr ⟨hk.symm ▸ hm2, (Finset.mem_sdiff.mp hm1).1⟩)).elim
      · simp only [f, h1, h2, h1', h2', ↓reduceDIte] at hk
        have hv := congrArg Fin.val (eB.injective (Subtype.ext hk)); simp only at hv
        exact Fin.ext (by omega)
  let g : Fin (2 * d - s) → Fin n := fun k ↦ ⟨k.1, by omega⟩
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair g f
    (fun _ _ hab ↦ Fin.ext (by simpa [g] using congrArg Fin.val hab)) hf_inj
  have hπA : ∀ r : Fin d, ∃ r' : Fin d, i r' = π (canonIdx₀ h r) := fun r ↦ by
    have hmem : π (canonIdx₀ h r) ∈ A := by
      rw [show π (canonIdx₀ h r) = f ⟨r.1, by omega⟩ from hπ ⟨r.1, by omega⟩]
      by_cases hr : r.1 < s
      · simp only [f, hr, ↓reduceDIte]; exact Finset.inter_subset_left (eC _).2
      · simp only [f, hr, r.2, ↓reduceDIte]; exact (Finset.mem_sdiff.mp (eA _).2).1
    obtain ⟨r', _, hr'⟩ := Finset.mem_image.mp hmem; exact ⟨r', hr'⟩
  have hπB : ∀ r : Fin d, ∃ r' : Fin d, j r' = π (canonOverlapIdx h s hs r) := fun r ↦ by
    have hmem : π (canonOverlapIdx h s hs r) ∈ B := by
      by_cases hr : r.1 < s
      · rw [show canonOverlapIdx h s hs r = g ⟨r.1, by omega⟩ from
          Fin.ext (canonOverlapIdx_apply_lt h s hs hr), hπ]
        simp only [f, hr, ↓reduceDIte]; exact Finset.inter_subset_right (eC _).2
      · rw [show canonOverlapIdx h s hs r = g ⟨d + r.1 - s, by omega⟩ from
          Fin.ext (canonOverlapIdx_apply_ge h s hs (Nat.not_lt.mp hr)), hπ]
        have hnot1 : ¬(d + r.1 - s < s) := by omega
        have hnot2 : ¬(d + r.1 - s < d) := by omega
        simp only [f, hnot1, hnot2, ↓reduceDIte]; exact (Finset.mem_sdiff.mp (eB _).2).1
    obtain ⟨r', _, hr'⟩ := Finset.mem_image.mp hmem; exact ⟨r', hr'⟩
  choose t₁ ht₁ using hπA; choose t₂ ht₂ using hπB
  exact ⟨π,
    Equiv.ofBijective t₁ (Finite.injective_iff_bijective.mp fun a b hab ↦
      (injective_canonIdx₀ h) (π.injective (by rw [← ht₁ a, ← ht₁ b, hab]))),
    Equiv.ofBijective t₂ (Finite.injective_iff_bijective.mp fun a b hab ↦
      (injective_canonOverlapIdx h s hs) (π.injective (by rw [← ht₂ a, ← ht₂ b, hab]))),
    funext fun r ↦ (ht₁ r).symm, funext fun r ↦ (ht₂ r).symm⟩

/-- **Exchangeability and symmetry invariance of pairwise correlations**: under `IsTensorA1` and
`IsTensorA2`, `E[X_i X_j] = δ_s(X)` for any injective `i, j` whose images intersect in `s`
elements (`s ≤ d`, `2 * d ≤ n`). -/
theorem integral_mul_eq_tensorDelta {μ : Measure Ω} {X : (Fin d → Fin n) → Ω → ℝ}
    (h : 2 * d ≤ n) {s : ℕ} (hs : s ≤ d) (hA1 : IsTensorA1 μ X) (hA2 : IsTensorA2 μ X)
    {i j : Fin d → Fin n} (hi : Function.Injective i) (hj : Function.Injective j)
    (hcard : ((Finset.univ.image i) ∩ (Finset.univ.image j)).card = s) :
    (∫ ω, X i ω * X j ω ∂μ) = tensorDelta h s hs μ X := by
  obtain ⟨π, τ₁, τ₂, h1, h2⟩ := exists_perm_and_axisPerms_of_card_inter h hs hi hj hcard
  have hmeas_X : Measurable (fun x : (Fin d → Fin n) → ℝ ↦
      x (canonIdx₀ h) * x (canonOverlapIdx h s hs)) :=
    (measurable_pi_apply _).mul (measurable_pi_apply _)
  have hInt : (∫ ω, X (π ∘ canonIdx₀ h) ω * X (π ∘ canonOverlapIdx h s hs) ω ∂μ) =
      ∫ ω, X (canonIdx₀ h) ω * X (canonOverlapIdx h s hs) ω ∂μ := by
    calc (∫ ω, X (π ∘ canonIdx₀ h) ω * X (π ∘ canonOverlapIdx h s hs) ω ∂μ)
        = ∫ x, x (canonIdx₀ h) * x (canonOverlapIdx h s hs)
            ∂(μ.map (fun ω k ↦ X (π ∘ k) ω)) :=
          (integral_map (AEMeasurable.of_eval fun k ↦ (hA1 (π ∘ k)).1)
            hmeas_X.aestronglyMeasurable).symm
      _ = ∫ x, x (canonIdx₀ h) * x (canonOverlapIdx h s hs)
            ∂(μ.map (fun ω k ↦ X k ω)) := by rw [hA2.2.1 π]
      _ = ∫ ω, X (canonIdx₀ h) ω * X (canonOverlapIdx h s hs) ω ∂μ :=
          integral_map (AEMeasurable.of_eval fun k ↦ (hA1 k).1) hmeas_X.aestronglyMeasurable
  rw [tensorDelta_def, ← hInt]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  have hs1 : X (i ∘ τ₁) ω = X i ω := hA2.1 ω i τ₁
  have hs2 : X (j ∘ τ₂) ω = X j ω := hA2.1 ω j τ₂
  rw [h1, h2, hs1, hs2]

/-- Under `IsTensorA1` and a finite measure `μ`, every correlation satisfies `|δ_s(X)| ≤ 1`. -/
theorem abs_tensorDelta_le_one {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : (Fin d → Fin n) → Ω → ℝ} (h : 2 * d ≤ n) (s : ℕ) (hs : s ≤ d) (hA1 : IsTensorA1 μ X) :
    |tensorDelta h s hs μ X| ≤ 1 := by
  rw [tensorDelta_def]
  set f := X (canonIdx₀ h); set g := X (canonOverlapIdx h s hs)
  have hf2 : Integrable (fun ω ↦ f ω ^ 2) μ := (hA1.memLp_two (canonIdx₀ h)).integrable_sq
  have hg2 : Integrable (fun ω ↦ g ω ^ 2) μ :=
    (hA1.memLp_two (canonOverlapIdx h s hs)).integrable_sq
  have hfg : Integrable (fun ω ↦ |f ω * g ω|) μ :=
    (hA1.integrable_mul (canonIdx₀ h) (canonOverlapIdx h s hs)).abs
  have hpw : ∀ ω, |f ω * g ω| ≤ (f ω ^ 2 + g ω ^ 2) / 2 := fun ω ↦ by
    have hsq : 0 ≤ (|f ω| - |g ω|) ^ 2 := sq_nonneg _
    rw [abs_mul]; nlinarith [sq_abs (f ω), sq_abs (g ω)]
  calc |∫ ω, f ω * g ω ∂μ| ≤ ∫ ω, |f ω * g ω| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (f ω ^ 2 + g ω ^ 2) / 2 ∂μ := integral_mono hfg ((hf2.add hg2).div_const 2) hpw
    _ = ((∫ ω, f ω ^ 2 ∂μ) + (∫ ω, g ω ^ 2 ∂μ)) / 2 := by rw [integral_div, integral_add hf2 hg2]
    _ ≤ (1 + 1) / 2 := by
        linarith [(hA1 (canonIdx₀ h)).2.2.1, (hA1 (canonOverlapIdx h s hs)).2.2.1]
    _ = 1 := by norm_num

/-- Alternating binomial transform `Σ_s(X) = ∑_{t=0}^s C(s, t) (-1)^{s - t} δ_t(X)`. -/
noncomputable def tensorSigma (h : 2 * d ≤ n) (s : ℕ) (hs : s ≤ d) (μ : Measure Ω)
    (X : (Fin d → Fin n) → Ω → ℝ) : ℝ :=
  ∑ t : Fin (s + 1), (Nat.choose s t.1 : ℝ) * (-1 : ℝ) ^ (s - t.1) *
    tensorDelta h t.1 (by omega) μ X
theorem tensorSigma_def (h : 2 * d ≤ n) (s : ℕ) (hs : s ≤ d) (μ : Measure Ω)
    (X : (Fin d → Fin n) → Ω → ℝ) :
    tensorSigma h s hs μ X = ∑ t : Fin (s + 1), (Nat.choose s t.1 : ℝ) * (-1 : ℝ) ^ (s - t.1) *
      tensorDelta h t.1 (by omega) μ X := rfl

/-- Oscillation parameter `osc(X)` for `1 ≤ d` and `2 * d ≤ n`: the `L^1`-norm of the empirical
second moment of first-coordinate averages minus `δ_1(X)`. -/
noncomputable def tensorOsc (hd : 1 ≤ d) (h : 2 * d ≤ n) (μ : Measure Ω)
    (X : (Fin d → Fin n) → Ω → ℝ) : ℝ :=
  ∫ ω, |(1 / (n : ℝ)) * ∑ j : Fin n, ((1 / (n : ℝ) ^ (d - 1)) *
    ∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦ i ⟨0, hd⟩ = j), X i ω) ^ 2 -
    tensorDelta h 1 hd μ X| ∂μ
theorem tensorOsc_def (hd : 1 ≤ d) (h : 2 * d ≤ n) (μ : Measure Ω)
    (X : (Fin d → Fin n) → Ω → ℝ) :
    tensorOsc hd h μ X = ∫ ω, |(1 / (n : ℝ)) * ∑ j : Fin n, ((1 / (n : ℝ) ^ (d - 1)) *
      ∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦ i ⟨0, hd⟩ = j), X i ω) ^ 2 -
      tensorDelta h 1 hd μ X| ∂μ := rfl
/-- `tensorOsc` is always nonnegative. -/
theorem tensorOsc_nonneg (hd : 1 ≤ d) (h : 2 * d ≤ n) (μ : Measure Ω)
    (X : (Fin d → Fin n) → Ω → ℝ) : 0 ≤ tensorOsc hd h μ X := integral_nonneg fun _ ↦ abs_nonneg _

/-- Mean-square global average `B(X) = E[(n^{-d} ∑_i X_i)^2]`. -/
noncomputable def tensorB (μ : Measure Ω) (X : (Fin d → Fin n) → Ω → ℝ) : ℝ :=
  ∫ ω, ((1 / (n : ℝ) ^ d) * ∑ i : Fin d → Fin n, X i ω) ^ 2 ∂μ
theorem tensorB_def (μ : Measure Ω) (X : (Fin d → Fin n) → Ω → ℝ) :
    tensorB μ X = ∫ ω, ((1 / (n : ℝ) ^ d) * ∑ i : Fin d → Fin n, X i ω) ^ 2 ∂μ := rfl
/-- `tensorB` is always nonnegative. -/
theorem tensorB_nonneg (μ : Measure Ω) (X : (Fin d → Fin n) → Ω → ℝ) :
    0 ≤ tensorB μ X := integral_nonneg fun _ ↦ sq_nonneg _

/-- Dimension-dependent constant `κ(d) = 20 d^3 18^d (2d)!`. -/
def tensorKappa (d : ℕ) : ℝ :=
  (20 : ℝ) * (d : ℝ) ^ 3 * (18 : ℝ) ^ d * (Nat.factorial (2 * d) : ℝ)
theorem tensorKappa_def (d : ℕ) :
    tensorKappa d = (20 : ℝ) * (d : ℝ) ^ 3 * (18 : ℝ) ^ d * (Nat.factorial (2 * d) : ℝ) := rfl
@[simp, grind =] lemma tensorKappa_apply (d : ℕ) :
    tensorKappa d = (20 : ℝ) * (d : ℝ) ^ 3 * (18 : ℝ) ^ d * (Nat.factorial (2 * d) : ℝ) := rfl
/-- `tensorKappa d` is strictly positive whenever `1 ≤ d`. -/
theorem tensorKappa_pos (hd : 1 ≤ d) : 0 < tensorKappa d := by
  rw [tensorKappa_def]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac_pos : (0 : ℝ) < (Nat.factorial (2 * d) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  positivity

/-- Parallelepipedal correlation `pc(X) = |E[X_{pcIdx₁} X_{pcIdx₂} X_{pcIdx₃} X_{pcIdx₄}] - δ_1^2|`
for `1 ≤ d` and `4 * d ≤ n`. -/
noncomputable def tensorPC (hd : 1 ≤ d) (h : 4 * d ≤ n) (μ : Measure Ω)
    (X : (Fin d → Fin n) → Ω → ℝ) : ℝ :=
  |(∫ ω, X (pcIdx₁ hd h) ω * X (pcIdx₂ hd h) ω * X (pcIdx₃ hd h) ω * X (pcIdx₄ hd h) ω ∂μ) -
    tensorDelta (by omega : 2 * d ≤ n) 1 hd μ X ^ 2|
theorem tensorPC_def (hd : 1 ≤ d) (h : 4 * d ≤ n) (μ : Measure Ω)
    (X : (Fin d → Fin n) → Ω → ℝ) :
    tensorPC hd h μ X =
      |(∫ ω, X (pcIdx₁ hd h) ω * X (pcIdx₂ hd h) ω * X (pcIdx₃ hd h) ω * X (pcIdx₄ hd h) ω ∂μ) -
        tensorDelta (by omega : 2 * d ≤ n) 1 hd μ X ^ 2| := rfl
/-- `tensorPC` is always nonnegative. -/
theorem tensorPC_nonneg (hd : 1 ≤ d) (h : 4 * d ≤ n) (μ : Measure Ω)
    (X : (Fin d → Fin n) → Ω → ℝ) : 0 ≤ tensorPC hd h μ X := abs_nonneg _

end Parameters

/-! ## Hoeffding Tensors, Permutation Statistics, and Hoeffding Operators -/

section HoeffdingOperators

variable {n s d r : ℕ}

/-- A singly-indexed tensor `a : (Fin s → Fin n) → ℝ` is a **single Hoeffding tensor** if every
one-coordinate slice sum `∑_{j₀ ⊑ i} a i` vanishes. -/
def IsSingleHoeffdingTensor (a : (Fin s → Fin n) → ℝ) : Prop :=
  ∀ (r : Fin s) (j₀ : ↥(Finset.univ.erase r) → Fin n),
    ∑ i ∈ Finset.univ.filter (ExtendsSubset j₀), a i = 0
theorem isSingleHoeffdingTensor_def (a : (Fin s → Fin n) → ℝ) :
    IsSingleHoeffdingTensor a = ∀ (r : Fin s) (j₀ : ↥(Finset.univ.erase r) → Fin n),
      ∑ i ∈ Finset.univ.filter (ExtendsSubset j₀), a i = 0 := rfl
@[simp, grind =] lemma isSingleHoeffdingTensor_iff {a : (Fin s → Fin n) → ℝ} :
    IsSingleHoeffdingTensor a ↔ ∀ (r : Fin s) (j₀ : ↥(Finset.univ.erase r) → Fin n),
      ∑ i ∈ Finset.univ.filter (ExtendsSubset j₀), a i = 0 := Iff.rfl

/-- A doubly-indexed tensor `ξ : (Fin d → Fin n) → (Fin d → Fin n) → ℝ` is a **Hoeffding tensor**
if all one-coordinate slice sums vanish in each argument. -/
def IsHoeffdingTensor (ξ : (Fin d → Fin n) → (Fin d → Fin n) → ℝ) : Prop :=
  ∀ (r : Fin d) (j₀ q₀ : ↥(Finset.univ.erase r) → Fin n) (i₀ p₀ : Fin d → Fin n),
    (∑ i ∈ Finset.univ.filter (ExtendsSubset j₀), ξ i p₀) = 0 ∧
    (∑ p ∈ Finset.univ.filter (ExtendsSubset q₀), ξ i₀ p) = 0
theorem isHoeffdingTensor_def (ξ : (Fin d → Fin n) → (Fin d → Fin n) → ℝ) :
    IsHoeffdingTensor ξ =
      ∀ (r : Fin d) (j₀ q₀ : ↥(Finset.univ.erase r) → Fin n) (i₀ p₀ : Fin d → Fin n),
        (∑ i ∈ Finset.univ.filter (ExtendsSubset j₀), ξ i p₀) = 0 ∧
        (∑ p ∈ Finset.univ.filter (ExtendsSubset q₀), ξ i₀ p) = 0 := rfl
@[simp, grind =] lemma isHoeffdingTensor_iff {ξ : (Fin d → Fin n) → (Fin d → Fin n) → ℝ} :
    IsHoeffdingTensor ξ ↔
      ∀ (r : Fin d) (j₀ q₀ : ↥(Finset.univ.erase r) → Fin n) (i₀ p₀ : Fin d → Fin n),
        (∑ i ∈ Finset.univ.filter (ExtendsSubset j₀), ξ i p₀) = 0 ∧
        (∑ p ∈ Finset.univ.filter (ExtendsSubset q₀), ξ i₀ p) = 0 := Iff.rfl

private lemma sum_filter_extendsSubset_erase_eq_sum_update (r : Fin d) (i₀ : Fin d → Fin n)
    (f : (Fin d → Fin n) → ℝ) :
    (∑ i ∈ Finset.univ.filter
        (ExtendsSubset (F := Finset.univ.erase r) (fun u ↦ i₀ u.1)), f i) =
      ∑ x : Fin n, f (Function.update i₀ r x) := by
  refine Finset.sum_bij (fun i _ ↦ i r) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro i₁ hi₁ i₂ hi₂ hEq
    have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2
    funext k; by_cases hk : k = r
    · subst hk; exact hEq
    · have hm : k ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩
      rw [h1 ⟨k, hm⟩, h2 ⟨k, hm⟩]
  · intro x _
    exact ⟨Function.update i₀ r x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u ↦
      Function.update_of_ne (Finset.mem_erase.mp u.2).1 x i₀⟩, Function.update_self r x i₀⟩
  · intro i hi
    have h1 := (Finset.mem_filter.mp hi).2; congr 1; funext k; by_cases hk : k = r
    · subst hk; simp
    · rw [Function.update_of_ne hk, h1 ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩⟩]

/-- Coordinate-update characterization of `IsSingleHoeffdingTensor`. -/
theorem isSingleHoeffdingTensor_iff_sum_update (hn : 0 < n) {a : (Fin s → Fin n) → ℝ} :
    IsSingleHoeffdingTensor a ↔
      ∀ (r : Fin s) (i₀ : Fin s → Fin n), ∑ x : Fin n, a (Function.update i₀ r x) = 0 := by
  constructor
  · intro h r i₀; rw [← sum_filter_extendsSubset_erase_eq_sum_update r i₀ a]
    exact h r (fun u ↦ i₀ u.1)
  · intro h r j₀
    let i₀ : Fin s → Fin n := fun k ↦
      if hk : k ∈ Finset.univ.erase r then j₀ ⟨k, hk⟩ else ⟨0, hn⟩
    have hEq : (fun u : ↥(Finset.univ.erase r) ↦ i₀ u.1) = j₀ :=
      funext fun u ↦ dite_eq_left u.2
    rw [← hEq, sum_filter_extendsSubset_erase_eq_sum_update r i₀ a]; exact h r i₀

/-- Coordinate-update characterization of `IsHoeffdingTensor`. -/
theorem isHoeffdingTensor_iff_sum_update (hn : 0 < n)
    {ξ : (Fin d → Fin n) → (Fin d → Fin n) → ℝ} :
    IsHoeffdingTensor ξ ↔
      ∀ (r : Fin d) (i₀ p₀ : Fin d → Fin n),
        (∑ x : Fin n, ξ (Function.update i₀ r x) p₀) = 0 ∧
        (∑ y : Fin n, ξ i₀ (Function.update p₀ r y)) = 0 := by
  constructor
  · intro h r i₀ p₀
    have h' := h r (fun u ↦ i₀ u.1) (fun u ↦ p₀ u.1) i₀ p₀
    rw [sum_filter_extendsSubset_erase_eq_sum_update r i₀ (fun i ↦ ξ i p₀),
      sum_filter_extendsSubset_erase_eq_sum_update r p₀ (fun p ↦ ξ i₀ p)] at h'
    exact h'
  · intro h r j₀ q₀ i₀ p₀
    let i₁ : Fin d → Fin n := fun k ↦ if hk : k ∈ Finset.univ.erase r then j₀ ⟨k, hk⟩ else ⟨0, hn⟩
    let p₁ : Fin d → Fin n := fun k ↦ if hk : k ∈ Finset.univ.erase r then q₀ ⟨k, hk⟩ else ⟨0, hn⟩
    have hEq₁ : (fun u : ↥(Finset.univ.erase r) ↦ i₁ u.1) = j₀ := funext fun u ↦ dite_eq_left u.2
    have hEq₂ : (fun u : ↥(Finset.univ.erase r) ↦ p₁ u.1) = q₀ := funext fun u ↦ dite_eq_left u.2
    refine ⟨?_, ?_⟩
    · rw [← hEq₁, sum_filter_extendsSubset_erase_eq_sum_update r i₁ (fun i ↦ ξ i p₀)]
      exact (h r i₁ p₀).1
    · rw [← hEq₂, sum_filter_extendsSubset_erase_eq_sum_update r p₁ (fun p ↦ ξ i₀ p)]
      exact (h r i₀ p₁).2

/-- Tensor permutation statistic `Z(π) = ∑_{i ∈ [n]^d} ζ(i, π ∘ i)`. -/
def permZStat (ζ : (Fin d → Fin n) → (Fin d → Fin n) → ℝ) (π : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i : Fin d → Fin n, ζ i (π ∘ i)
theorem permZStat_def (ζ : (Fin d → Fin n) → (Fin d → Fin n) → ℝ) (π : Equiv.Perm (Fin n)) :
    permZStat ζ π = ∑ i : Fin d → Fin n, ζ i (π ∘ i) := rfl
@[simp, grind =] lemma permZStat_apply (ζ : (Fin d → Fin n) → (Fin d → Fin n) → ℝ)
    (π : Equiv.Perm (Fin n)) : permZStat ζ π = ∑ i : Fin d → Fin n, ζ i (π ∘ i) := rfl

/-- Order-`s` Hoeffding permutation statistic term `∑_{i ∈ [n]^s_{\mathrm{Inj}}} ξ(i, π ∘ i)`. -/
def permWStatTerm (ξ : (Fin s → Fin n) → (Fin s → Fin n) → ℝ) (π : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i ∈ injTupleSet n s, ξ i (π ∘ i)
theorem permWStatTerm_def (ξ : (Fin s → Fin n) → (Fin s → Fin n) → ℝ) (π : Equiv.Perm (Fin n)) :
    permWStatTerm ξ π = ∑ i ∈ injTupleSet n s, ξ i (π ∘ i) := rfl
@[simp, grind =] lemma permWStatTerm_apply (ξ : (Fin s → Fin n) → (Fin s → Fin n) → ℝ)
    (π : Equiv.Perm (Fin n)) : permWStatTerm ξ π = ∑ i ∈ injTupleSet n s, ξ i (π ∘ i) := rfl

/-- Summing operator `\mathcal{S}_F[a](i) = ∑_{i ⊑ j ∈ [n]^s} a(j)`. -/
def tensorSumOp (F : Finset (Fin s)) (a : (Fin s → Fin n) → ℝ) (i : F → Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.filter (ExtendsSubset i), a j
theorem tensorSumOp_def (F : Finset (Fin s)) (a : (Fin s → Fin n) → ℝ) (i : F → Fin n) :
    tensorSumOp F a i = ∑ j ∈ Finset.univ.filter (ExtendsSubset i), a j := rfl
@[simp, grind =] lemma tensorSumOp_apply (F : Finset (Fin s)) (a : (Fin s → Fin n) → ℝ)
    (i : F → Fin n) : tensorSumOp F a i = ∑ j ∈ Finset.univ.filter (ExtendsSubset i), a j := rfl

/-- Averaging operator `\mathcal{A}_F[a](i) = n^{-(s - |F|)} ∑_{i ⊑ j ∈ [n]^s} a(j)`. -/
noncomputable def tensorAvgOp (F : Finset (Fin s)) (a : (Fin s → Fin n) → ℝ) (i : F → Fin n) : ℝ :=
  (1 / (n : ℝ) ^ (s - F.card)) * tensorSumOp F a i
theorem tensorAvgOp_def (F : Finset (Fin s)) (a : (Fin s → Fin n) → ℝ) (i : F → Fin n) :
    tensorAvgOp F a i = (1 / (n : ℝ) ^ (s - F.card)) * tensorSumOp F a i := rfl
@[simp, grind =] lemma tensorAvgOp_apply (F : Finset (Fin s)) (a : (Fin s → Fin n) → ℝ)
    (i : F → Fin n) : tensorAvgOp F a i = (1 / (n : ℝ) ^ (s - F.card)) * tensorSumOp F a i := rfl

/-- Restriction of `i : Fin s → Fin n` to a subset `F : Finset (Fin s)`. -/
def restrictSubset (F : Finset (Fin s)) (i : Fin s → Fin n) : F → Fin n := fun r ↦ i r.1
theorem restrictSubset_def (F : Finset (Fin s)) (i : Fin s → Fin n) :
    restrictSubset F i = fun r : F ↦ i r.1 := rfl
@[simp, grind =] lemma restrictSubset_apply (F : Finset (Fin s)) (i : Fin s → Fin n) (r : F) :
    restrictSubset F i r = i r.1 := rfl

/-- Single-tensor Hoeffding operator
`\mathcal{H}[a](i) = ∑_{F ⊆ [s]} (-1)^{s - |F|} \mathcal{A}_F[a](i ↾ F)`. -/
noncomputable def tensorHoeffdingOp (a : (Fin s → Fin n) → ℝ) (i : Fin s → Fin n) : ℝ :=
  ∑ F : Finset (Fin s), (-1 : ℝ) ^ (s - F.card) * tensorAvgOp F a (restrictSubset F i)
theorem tensorHoeffdingOp_def (a : (Fin s → Fin n) → ℝ) (i : Fin s → Fin n) :
    tensorHoeffdingOp a i =
      ∑ F : Finset (Fin s), (-1 : ℝ) ^ (s - F.card) * tensorAvgOp F a (restrictSubset F i) := rfl
@[simp, grind =] lemma tensorHoeffdingOp_apply (a : (Fin s → Fin n) → ℝ) (i : Fin s → Fin n) :
    tensorHoeffdingOp a i =
      ∑ F : Finset (Fin s), (-1 : ℝ) ^ (s - F.card) * tensorAvgOp F a (restrictSubset F i) := rfl

/-- Doubly-indexed averaging operator
`\mathcal{A}_{F,G}[ζ](i, p) = n^{-(2s - |F| - |G|)} ∑_{i ⊑ j, p ⊑ q} ζ(j, q)`. -/
noncomputable def doubleTensorAvgOp (F G : Finset (Fin s))
    (ζ : (Fin s → Fin n) → (Fin s → Fin n) → ℝ) (i : F → Fin n) (p : G → Fin n) : ℝ :=
  (1 / (n : ℝ) ^ (2 * s - F.card - G.card)) *
    ∑ j ∈ Finset.univ.filter (ExtendsSubset i), ∑ q ∈ Finset.univ.filter (ExtendsSubset p), ζ j q
theorem doubleTensorAvgOp_def (F G : Finset (Fin s)) (ζ : (Fin s → Fin n) → (Fin s → Fin n) → ℝ)
    (i : F → Fin n) (p : G → Fin n) :
    doubleTensorAvgOp F G ζ i p = (1 / (n : ℝ) ^ (2 * s - F.card - G.card)) *
      ∑ j ∈ Finset.univ.filter (ExtendsSubset i),
        ∑ q ∈ Finset.univ.filter (ExtendsSubset p), ζ j q := rfl
@[simp, grind =] lemma doubleTensorAvgOp_apply (F G : Finset (Fin s))
    (ζ : (Fin s → Fin n) → (Fin s → Fin n) → ℝ) (i : F → Fin n) (p : G → Fin n) :
    doubleTensorAvgOp F G ζ i p = (1 / (n : ℝ) ^ (2 * s - F.card - G.card)) *
      ∑ j ∈ Finset.univ.filter (ExtendsSubset i),
        ∑ q ∈ Finset.univ.filter (ExtendsSubset p), ζ j q := rfl

/-- Doubly-indexed Hoeffding operator
`\mathcal{H}[ζ](i, p) = ∑_{F, G ⊆ [s]} (-1)^{|F| + |G|} \mathcal{A}_{F,G}[ζ](i ↾ F, p ↾ G)`. -/
noncomputable def doubleTensorHoeffdingOp (ζ : (Fin s → Fin n) → (Fin s → Fin n) → ℝ)
    (i p : Fin s → Fin n) : ℝ :=
  ∑ F : Finset (Fin s), ∑ G : Finset (Fin s),
    (-1 : ℝ) ^ (F.card + G.card) *
      doubleTensorAvgOp F G ζ (restrictSubset F i) (restrictSubset G p)
theorem doubleTensorHoeffdingOp_def (ζ : (Fin s → Fin n) → (Fin s → Fin n) → ℝ)
    (i p : Fin s → Fin n) :
    doubleTensorHoeffdingOp ζ i p = ∑ F : Finset (Fin s), ∑ G : Finset (Fin s),
      (-1 : ℝ) ^ (F.card + G.card) *
        doubleTensorAvgOp F G ζ (restrictSubset F i) (restrictSubset G p) := rfl
@[simp, grind =] lemma doubleTensorHoeffdingOp_apply (ζ : (Fin s → Fin n) → (Fin s → Fin n) → ℝ)
    (i p : Fin s → Fin n) :
    doubleTensorHoeffdingOp ζ i p = ∑ F : Finset (Fin s), ∑ G : Finset (Fin s),
      (-1 : ℝ) ^ (F.card + G.card) *
        doubleTensorAvgOp F G ζ (restrictSubset F i) (restrictSubset G p) := rfl

/-- Prefix specialization `\mathcal{S}_{[s]}[a]` on `Fin s → Fin n` for `s ≤ d`. -/
def tensorSumPrefix (hs : s ≤ d) (a : (Fin d → Fin n) → ℝ) (j : Fin s → Fin n) : ℝ :=
  ∑ i ∈ Finset.univ.filter (ExtendsPrefix hs j), a i
theorem tensorSumPrefix_def (hs : s ≤ d) (a : (Fin d → Fin n) → ℝ) (j : Fin s → Fin n) :
    tensorSumPrefix hs a j = ∑ i ∈ Finset.univ.filter (ExtendsPrefix hs j), a i := rfl
@[simp, grind =] lemma tensorSumPrefix_apply (hs : s ≤ d) (a : (Fin d → Fin n) → ℝ)
    (j : Fin s → Fin n) :
    tensorSumPrefix hs a j = ∑ i ∈ Finset.univ.filter (ExtendsPrefix hs j), a i := rfl

/-- Prefix specialization `\mathcal{A}_{[s]}[a]` on `Fin s → Fin n` for `s ≤ d`. -/
noncomputable def tensorAvgPrefix (hs : s ≤ d) (a : (Fin d → Fin n) → ℝ) (j : Fin s → Fin n) : ℝ :=
  (1 / (n : ℝ) ^ (d - s)) * tensorSumPrefix hs a j
theorem tensorAvgPrefix_def (hs : s ≤ d) (a : (Fin d → Fin n) → ℝ) (j : Fin s → Fin n) :
    tensorAvgPrefix hs a j = (1 / (n : ℝ) ^ (d - s)) * tensorSumPrefix hs a j := rfl
@[simp, grind =] lemma tensorAvgPrefix_apply (hs : s ≤ d) (a : (Fin d → Fin n) → ℝ)
    (j : Fin s → Fin n) :
    tensorAvgPrefix hs a j = (1 / (n : ℝ) ^ (d - s)) * tensorSumPrefix hs a j := rfl

/-- Prefix specialization `\mathcal{A}_{[s],[s]}[ζ]` on `(Fin s → Fin n) × (Fin s → Fin n)` for
`s ≤ r`. -/
noncomputable def doubleTensorAvgPrefix (hs : s ≤ r) (ζ : (Fin r → Fin n) → (Fin r → Fin n) → ℝ)
    (i p : Fin s → Fin n) : ℝ :=
  (1 / (n : ℝ) ^ (2 * (r - s))) *
    ∑ j ∈ Finset.univ.filter (ExtendsPrefix hs i), ∑ q ∈ Finset.univ.filter (ExtendsPrefix hs p),
      ζ j q
theorem doubleTensorAvgPrefix_def (hs : s ≤ r) (ζ : (Fin r → Fin n) → (Fin r → Fin n) → ℝ)
    (i p : Fin s → Fin n) :
    doubleTensorAvgPrefix hs ζ i p = (1 / (n : ℝ) ^ (2 * (r - s))) *
      ∑ j ∈ Finset.univ.filter (ExtendsPrefix hs i),
        ∑ q ∈ Finset.univ.filter (ExtendsPrefix hs p), ζ j q := rfl
@[simp, grind =] lemma doubleTensorAvgPrefix_apply (hs : s ≤ r)
    (ζ : (Fin r → Fin n) → (Fin r → Fin n) → ℝ) (i p : Fin s → Fin n) :
    doubleTensorAvgPrefix hs ζ i p = (1 / (n : ℝ) ^ (2 * (r - s))) *
      ∑ j ∈ Finset.univ.filter (ExtendsPrefix hs i),
        ∑ q ∈ Finset.univ.filter (ExtendsPrefix hs p), ζ j q := rfl

private lemma sum_update_tensorAvgOp_of_notMem {F : Finset (Fin s)} {r : Fin s} (hr : r ∉ F)
    (a : (Fin s → Fin n) → ℝ) (i₀ : Fin s → Fin n) :
    (∑ x : Fin n, tensorAvgOp F a (restrictSubset F (Function.update i₀ r x))) =
      (n : ℝ) * tensorAvgOp F a (restrictSubset F i₀) := by
  have hconst : ∀ x : Fin n,
      restrictSubset F (Function.update i₀ r x) = restrictSubset F i₀ := fun x ↦ by
    funext u; exact Function.update_of_ne (fun hEq : u.1 = r ↦ hr (hEq ▸ u.2)) x i₀
  simp [hconst]

private lemma sum_update_tensorAvgOp_of_mem (hn : 0 < n) {F : Finset (Fin s)} {r : Fin s}
    (hr : r ∈ F) (a : (Fin s → Fin n) → ℝ) (i₀ : Fin s → Fin n) :
    (∑ x : Fin n, tensorAvgOp F a (restrictSubset F (Function.update i₀ r x))) =
      (n : ℝ) * tensorAvgOp (F.erase r) a (restrictSubset (F.erase r) i₀) := by
  have hsum : (∑ x : Fin n, tensorSumOp F a (restrictSubset F (Function.update i₀ r x))) =
      tensorSumOp (F.erase r) a (restrictSubset (F.erase r) i₀) := by
    simp only [tensorSumOp_apply]; rw [← Finset.sum_biUnion]
    · congr 1; ext j
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and,
        ExtendsSubset, restrictSubset_apply]
      constructor
      · rintro ⟨x, hx⟩ ⟨u, hu⟩
        simpa [Function.update_of_ne (Finset.mem_erase.mp hu).1] using
          hx ⟨u, (Finset.mem_erase.mp hu).2⟩
      · intro hj; refine ⟨j r, fun ⟨u, hu⟩ ↦ ?_⟩
        by_cases hEq : u = r
        · subst hEq; simp
        · rw [Function.update_of_ne hEq]; exact hj ⟨u, Finset.mem_erase.mpr ⟨hEq, hu⟩⟩
    · intro x _ y _ hxy
      exact Finset.disjoint_left.mpr fun j hjx hjy ↦ by
        have h1 := (Finset.mem_filter.mp hjx).2 ⟨r, hr⟩
        have h2 := (Finset.mem_filter.mp hjy).2 ⟨r, hr⟩
        simp only [restrictSubset_apply, Function.update_self] at h1 h2
        exact hxy (h1.symm.trans h2)
  simp only [tensorAvgOp_apply, ← Finset.mul_sum, hsum]
  have hcard_le : F.card ≤ s := by simpa using Finset.card_le_univ F
  have hcard_pos : 1 ≤ F.card := Finset.one_le_card.mpr ⟨r, hr⟩
  have hcard_erase : (F.erase r).card = F.card - 1 := Finset.card_erase_of_mem hr
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show s - (F.erase r).card = (s - F.card) + 1 by omega, pow_succ]; field_simp [hn0]

/-- Single-tensor Hoeffding property: for `0 < n` and any `a : (Fin s → Fin n) → ℝ`,
`\mathcal{H}[a]` satisfies `IsSingleHoeffdingTensor`. -/
theorem isSingleHoeffdingTensor_tensorHoeffdingOp (hn : 0 < n) (a : (Fin s → Fin n) → ℝ) :
    IsSingleHoeffdingTensor (tensorHoeffdingOp a) := by
  rw [isSingleHoeffdingTensor_iff_sum_update hn]; intro r i₀
  simp only [tensorHoeffdingOp_apply]; rw [Finset.sum_comm]
  have hpart : (Finset.univ : Finset (Finset (Fin s))) =
      (Finset.univ.filter (fun F : Finset (Fin s) ↦ r ∉ F)) ∪
        (Finset.univ.filter (fun F : Finset (Fin s) ↦ r ∈ F)) := by
    ext F; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact (em (r ∈ F)).symm
  have hdisj : Disjoint (Finset.univ.filter (fun F : Finset (Fin s) ↦ r ∉ F))
      (Finset.univ.filter (fun F : Finset (Fin s) ↦ r ∈ F)) :=
    Finset.disjoint_left.mpr fun F h1 h2 ↦ (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  rw [hpart, Finset.sum_union hdisj]
  have hbij :
      (∑ F ∈ Finset.univ.filter (fun F : Finset (Fin s) ↦ r ∈ F),
          ∑ x : Fin n, (-1 : ℝ) ^ (s - F.card) *
            tensorAvgOp F a (restrictSubset F (Function.update i₀ r x))) =
        -(∑ F ∈ Finset.univ.filter (fun F : Finset (Fin s) ↦ r ∉ F),
          ∑ x : Fin n, (-1 : ℝ) ^ (s - F.card) *
            tensorAvgOp F a (restrictSubset F (Function.update i₀ r x))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun F _ ↦ F.erase r)
      (fun F _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase r F⟩)
      (fun F₁ hF₁ F₂ hF₂ hEq ↦ by
        rw [← Finset.insert_erase (Finset.mem_filter.mp hF₁).2,
          ← Finset.insert_erase (Finset.mem_filter.mp hF₂).2, hEq])
      (fun G hG ↦ ⟨insert r G, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_insert_self r G⟩, Finset.erase_insert (Finset.mem_filter.mp hG).2⟩)
      (fun F hF ↦ ?_)
    have hr : r ∈ F := (Finset.mem_filter.mp hF).2
    have hcard_le : F.card ≤ s := by simpa using Finset.card_le_univ F
    have hcard_pos : 1 ≤ F.card := Finset.one_le_card.mpr ⟨r, hr⟩
    have hcard_erase : (F.erase r).card = F.card - 1 := Finset.card_erase_of_mem hr
    rw [← Finset.mul_sum, ← Finset.mul_sum, sum_update_tensorAvgOp_of_mem hn hr a i₀,
      sum_update_tensorAvgOp_of_notMem (Finset.notMem_erase r F) a i₀,
      show s - (F.erase r).card = (s - F.card) + 1 by omega, pow_succ]
    ring
  rw [hbij, add_neg_cancel]

/-- Canonical identification of `(Fin s → Fin n) × (Fin s → Fin n)` with `Fin (2 * s) → Fin n`. -/
def pairToDoubleTuple (i p : Fin s → Fin n) : Fin (2 * s) → Fin n :=
  fun k ↦ if hk : k.1 < s then i ⟨k.1, hk⟩ else p ⟨k.1 - s, by omega⟩
theorem pairToDoubleTuple_def (i p : Fin s → Fin n) :
    pairToDoubleTuple i p =
      fun k : Fin (2 * s) ↦ if hk : k.1 < s then i ⟨k.1, hk⟩ else p ⟨k.1 - s, by omega⟩ := rfl
@[simp, grind =] lemma pairToDoubleTuple_apply_lt (i p : Fin s → Fin n) {k : Fin (2 * s)}
    (hk : k.1 < s) : pairToDoubleTuple i p k = i ⟨k.1, hk⟩ := by simp [pairToDoubleTuple, hk]
@[simp, grind =] lemma pairToDoubleTuple_apply_ge (i p : Fin s → Fin n) {k : Fin (2 * s)}
    (hk : s ≤ k.1) : pairToDoubleTuple i p k = p ⟨k.1 - s, by omega⟩ := by
  simp [pairToDoubleTuple, Nat.not_lt.mpr hk]

/-- Inverse identification splitting `u : Fin (2 * s) → Fin n` into its two halves of length `s`. -/
def doubleTupleToPair (u : Fin (2 * s) → Fin n) : (Fin s → Fin n) × (Fin s → Fin n) :=
  (fun r ↦ u ⟨r.1, by omega⟩, fun r ↦ u ⟨s + r.1, by omega⟩)
theorem doubleTupleToPair_def (u : Fin (2 * s) → Fin n) :
    doubleTupleToPair u = (fun r ↦ u ⟨r.1, by omega⟩, fun r ↦ u ⟨s + r.1, by omega⟩) := rfl
@[simp, grind =] lemma doubleTupleToPair_pairToDoubleTuple (i p : Fin s → Fin n) :
    doubleTupleToPair (pairToDoubleTuple i p) = (i, p) := by
  refine Prod.ext (funext fun r ↦ by simp [doubleTupleToPair, pairToDoubleTuple])
    (funext fun r ↦ ?_)
  dsimp only [doubleTupleToPair]
  rw [pairToDoubleTuple_apply_ge i p (k := ⟨s + r.1, by omega⟩) (Nat.le_add_right s r.1)]
  exact congrArg p (Fin.ext (Nat.add_sub_cancel_left s r.1))
@[simp, grind =] lemma pairToDoubleTuple_doubleTupleToPair (u : Fin (2 * s) → Fin n) :
    pairToDoubleTuple (doubleTupleToPair u).1 (doubleTupleToPair u).2 = u := by
  funext k; by_cases hk : k.1 < s
  · simp [pairToDoubleTuple, doubleTupleToPair, hk]
  · rw [pairToDoubleTuple_apply_ge _ _ (Nat.not_lt.mp hk)]
    dsimp only [doubleTupleToPair]; exact congrArg u (Fin.ext (by simp; omega))

/-- Uncurried `2s`-ary tensor `a_ζ` associated with a doubly-indexed tensor `ζ`. -/
def doubleTensorUncurry (ζ : (Fin s → Fin n) → (Fin s → Fin n) → ℝ) : (Fin (2 * s) → Fin n) → ℝ :=
  fun u ↦ ζ (doubleTupleToPair u).1 (doubleTupleToPair u).2
theorem doubleTensorUncurry_def (ζ : (Fin s → Fin n) → (Fin s → Fin n) → ℝ) :
    doubleTensorUncurry ζ = fun u ↦ ζ (doubleTupleToPair u).1 (doubleTupleToPair u).2 := rfl
@[simp, grind =] lemma doubleTensorUncurry_apply (ζ : (Fin s → Fin n) → (Fin s → Fin n) → ℝ)
    (u : Fin (2 * s) → Fin n) :
    doubleTensorUncurry ζ u = ζ (doubleTupleToPair u).1 (doubleTupleToPair u).2 := rfl
lemma doubleTensorUncurry_pairToDoubleTuple (ζ : (Fin s → Fin n) → (Fin s → Fin n) → ℝ)
    (i p : Fin s → Fin n) : doubleTensorUncurry ζ (pairToDoubleTuple i p) = ζ i p := by
  simp [doubleTensorUncurry]

private def combineSubset (F G : Finset (Fin s)) : Finset (Fin (2 * s)) :=
  (F.map ⟨fun r : Fin s ↦ ⟨r.1, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩)
  ∪
  (G.map ⟨fun r : Fin s ↦ ⟨s + r.1, by omega⟩, fun _ _ h ↦
    Fin.ext (by have := congrArg Fin.val h; simp only at this; omega)⟩)

private lemma mem_combineSubset_iff (F G : Finset (Fin s)) (k : Fin (2 * s)) :
    k ∈ combineSubset F G ↔ (∃ r ∈ F, r.1 = k.1) ∨ (∃ r ∈ G, s + r.1 = k.1) := by
  simp only [combineSubset, Finset.mem_union, Finset.mem_map]
  exact ⟨fun h ↦ h.imp (fun ⟨r, hr, hEq⟩ ↦ ⟨r, hr, congrArg Fin.val hEq⟩)
      (fun ⟨r, hr, hEq⟩ ↦ ⟨r, hr, congrArg Fin.val hEq⟩),
    fun h ↦ h.imp (fun ⟨r, hr, hEq⟩ ↦ ⟨r, hr, Fin.ext hEq⟩)
      (fun ⟨r, hr, hEq⟩ ↦ ⟨r, hr, Fin.ext hEq⟩)⟩

private lemma card_combineSubset (F G : Finset (Fin s)) :
    (combineSubset F G).card = F.card + G.card := by
  rw [combineSubset, Finset.card_union_of_disjoint]
  · simp
  · exact Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
      rcases Finset.mem_map.mp hk1 with ⟨r₁, _, rfl⟩
      rcases Finset.mem_map.mp hk2 with ⟨r₂, _, hEq⟩
      have hv : s + r₂.1 = r₁.1 := congrArg Fin.val hEq; omega

private def splitSubset (H : Finset (Fin (2 * s))) : Finset (Fin s) × Finset (Fin s) :=
  (Finset.univ.filter (fun r : Fin s ↦ (⟨r.1, by omega⟩ : Fin (2 * s)) ∈ H),
   Finset.univ.filter (fun r : Fin s ↦ (⟨s + r.1, by omega⟩ : Fin (2 * s)) ∈ H))

private lemma splitSubset_combineSubset (F G : Finset (Fin s)) :
    splitSubset (combineSubset F G) = (F, G) := by
  refine Prod.ext (Finset.ext fun r ↦ ?_) (Finset.ext fun r ↦ ?_)
  · simp only [splitSubset, Finset.mem_filter, Finset.mem_univ, true_and, mem_combineSubset_iff]
    exact ⟨fun h ↦ h.elim (fun ⟨r', hr', hEq⟩ ↦ (Fin.ext hEq : r' = r) ▸ hr')
      (fun ⟨_, _, hEq⟩ ↦ by omega), fun hr ↦ Or.inl ⟨r, hr, rfl⟩⟩
  · simp only [splitSubset, Finset.mem_filter, Finset.mem_univ, true_and, mem_combineSubset_iff]
    exact ⟨fun h ↦ h.elim (fun ⟨_, _, hEq⟩ ↦ by omega)
      (fun ⟨r', hr', hEq⟩ ↦ (Fin.ext (by omega : r'.1 = r.1) : r' = r) ▸ hr'),
      fun hr ↦ Or.inr ⟨r, hr, rfl⟩⟩

private lemma combineSubset_splitSubset (H : Finset (Fin (2 * s))) :
    combineSubset (splitSubset H).1 (splitSubset H).2 = H := by
  ext k
  simp only [mem_combineSubset_iff, splitSubset, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨r, hr, hEq⟩ | ⟨r, hr, hEq⟩)
    · exact (Fin.ext hEq : (⟨r.1, by omega⟩ : Fin (2 * s)) = k) ▸ hr
    · exact (Fin.ext hEq : (⟨s + r.1, by omega⟩ : Fin (2 * s)) = k) ▸ hr
  · intro hk; by_cases hlt : k.1 < s
    · exact Or.inl ⟨⟨k.1, hlt⟩, by convert hk, rfl⟩
    · refine Or.inr ⟨⟨k.1 - s, by omega⟩, ?_, by change s + (k.1 - s) = k.1; omega⟩
      rwa [show (⟨s + (k.1 - s), by omega⟩ : Fin (2 * s)) = k from Fin.ext (by dsimp only; omega)]

private lemma neg_one_pow_eq_sub_two_mul {k : ℕ} (hk : k ≤ 2 * s) :
    (-1 : ℝ) ^ k = (-1 : ℝ) ^ (2 * s - k) := by
  have h1 : (-1 : ℝ) ^ (2 * s) = 1 := by rw [pow_mul]; norm_num
  have h2 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ (2 * s - k) = 1 := by
    rw [← pow_add, show k + (2 * s - k) = 2 * s by omega, h1]
  have h3 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc (-1 : ℝ) ^ k = (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ (2 * s - k)) := by rw [h2, mul_one]
    _ = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (-1 : ℝ) ^ (2 * s - k) := by ring
    _ = (-1 : ℝ) ^ (2 * s - k) := by rw [h3, one_mul]

/-- Identification of the doubly-indexed Hoeffding operator `\mathcal{H}[ζ]` with the
single-tensor Hoeffding operator `\mathcal{H}[a_ζ]` under `pairToDoubleTuple`. -/
theorem doubleTensorHoeffdingOp_eq_tensorHoeffdingOp_uncurry
    (ζ : (Fin s → Fin n) → (Fin s → Fin n) → ℝ) (i p : Fin s → Fin n) :
    doubleTensorHoeffdingOp ζ i p =
      tensorHoeffdingOp (doubleTensorUncurry ζ) (pairToDoubleTuple i p) := by
  have havg (F G : Finset (Fin s)) :
      doubleTensorAvgOp F G ζ (restrictSubset F i) (restrictSubset G p) =
        tensorAvgOp (combineSubset F G) (doubleTensorUncurry ζ)
          (restrictSubset (combineSubset F G) (pairToDoubleTuple i p)) := by
    rw [doubleTensorAvgOp_apply, tensorAvgOp_apply, tensorSumOp_apply, card_combineSubset,
      Nat.sub_sub]
    congr 1; rw [← Finset.sum_product']
    refine Finset.sum_bij (fun jq _ ↦ pairToDoubleTuple jq.1 jq.2)
      (fun jq hjq ↦ ?_) (fun _ _ _ _ hEq ↦ by simpa using congrArg doubleTupleToPair hEq)
      (fun u hu ↦ ?_) (fun _ _ ↦ by simp [doubleTensorUncurry])
    · rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hjq
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ⟨k, hk⟩ ↦ ?_⟩
      rcases (mem_combineSubset_iff F G k).mp hk with ⟨r, hr, hEq⟩ | ⟨r, hr, hEq⟩
      · have hlt : k.1 < s := by omega
        simp only [pairToDoubleTuple_apply_lt _ _ hlt, restrictSubset_apply]
        rw [show (⟨k.1, hlt⟩ : Fin s) = r from Fin.ext hEq.symm]; exact hjq.1.2 ⟨r, hr⟩
      · have hge : s ≤ k.1 := by omega
        simp only [pairToDoubleTuple_apply_ge _ _ hge, restrictSubset_apply]
        rw [show (⟨k.1 - s, by omega⟩ : Fin s) = r from Fin.ext (by dsimp only; omega)]
        exact hjq.2.2 ⟨r, hr⟩
    · refine ⟨doubleTupleToPair u, ?_, pairToDoubleTuple_doubleTupleToPair u⟩
      have hu' := (Finset.mem_filter.mp hu).2
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, fun ⟨r, hr⟩ ↦ ?_⟩, ⟨Finset.mem_univ _, fun ⟨r, hr⟩ ↦ ?_⟩⟩
      · have hm : (⟨r.1, by omega⟩ : Fin (2 * s)) ∈ combineSubset F G :=
          (mem_combineSubset_iff F G _).mpr (Or.inl ⟨r, hr, rfl⟩)
        simpa [doubleTupleToPair, restrictSubset, pairToDoubleTuple] using
          hu' ⟨⟨r.1, by omega⟩, hm⟩
      · have hm : (⟨s + r.1, by omega⟩ : Fin (2 * s)) ∈ combineSubset F G :=
          (mem_combineSubset_iff F G _).mpr (Or.inr ⟨r, hr, rfl⟩)
        have hspec := hu' ⟨⟨s + r.1, by omega⟩, hm⟩
        simp only [restrictSubset_apply] at hspec
        rw [pairToDoubleTuple_apply_ge i p (k := ⟨s + r.1, by omega⟩) (Nat.le_add_right s r.1)]
          at hspec
        have hrEq : (⟨s + r.1 - s, by omega⟩ : Fin s) = r :=
          Fin.ext (Nat.add_sub_cancel_left s r.1)
        simpa [doubleTupleToPair, hrEq] using hspec
  rw [doubleTensorHoeffdingOp_apply, tensorHoeffdingOp_apply, ← Finset.sum_product']
  refine Finset.sum_bij (fun FG _ ↦ combineSubset FG.1 FG.2) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ hEq ↦ by simpa [splitSubset_combineSubset] using congrArg splitSubset hEq)
    (fun H _ ↦ ⟨splitSubset H, Finset.mem_univ _, combineSubset_splitSubset H⟩) (fun FG _ ↦ ?_)
  rw [havg FG.1 FG.2, card_combineSubset]
  have h1 : FG.1.card ≤ s := by simpa using Finset.card_le_univ FG.1
  have h2 : FG.2.card ≤ s := by simpa using Finset.card_le_univ FG.2
  rw [neg_one_pow_eq_sub_two_mul (by omega : FG.1.card + FG.2.card ≤ 2 * s)]

/-- For `0 < n` and any doubly-indexed tensor `ζ`, `\mathcal{H}[ζ]` is a Hoeffding tensor. -/
theorem isHoeffdingTensor_doubleTensorHoeffdingOp (hn : 0 < n)
    (ζ : (Fin s → Fin n) → (Fin s → Fin n) → ℝ) :
    IsHoeffdingTensor (doubleTensorHoeffdingOp ζ) := by
  rw [isHoeffdingTensor_iff_sum_update hn]; intro r i₀ p₀
  have hsingle := (isSingleHoeffdingTensor_iff_sum_update hn).mp
    (isSingleHoeffdingTensor_tensorHoeffdingOp hn (doubleTensorUncurry ζ))
  refine ⟨?_, ?_⟩
  · have hEq : (fun x : Fin n ↦ doubleTensorHoeffdingOp ζ (Function.update i₀ r x) p₀) =
        fun x : Fin n ↦ tensorHoeffdingOp (doubleTensorUncurry ζ)
          (Function.update (pairToDoubleTuple i₀ p₀) ⟨r.1, by omega⟩ x) := by
      funext x; rw [doubleTensorHoeffdingOp_eq_tensorHoeffdingOp_uncurry]; congr 1; funext k
      by_cases hk : k = ⟨r.1, by omega⟩
      · subst hk; simp [pairToDoubleTuple]
      · rw [Function.update_of_ne hk]; by_cases hlt : k.1 < s
        · have hne : (⟨k.1, hlt⟩ : Fin s) ≠ r := fun h ↦
            hk (Fin.ext (by simpa using congrArg Fin.val h))
          simp [pairToDoubleTuple, hlt, Function.update_of_ne hne]
        · simp [pairToDoubleTuple, hlt]
    rw [hEq]; exact hsingle ⟨r.1, by omega⟩ (pairToDoubleTuple i₀ p₀)
  · have hEq : (fun y : Fin n ↦ doubleTensorHoeffdingOp ζ i₀ (Function.update p₀ r y)) =
        fun y : Fin n ↦ tensorHoeffdingOp (doubleTensorUncurry ζ)
          (Function.update (pairToDoubleTuple i₀ p₀) ⟨s + r.1, by omega⟩ y) := by
      funext y; rw [doubleTensorHoeffdingOp_eq_tensorHoeffdingOp_uncurry]; congr 1; funext k
      by_cases hk : k = ⟨s + r.1, by omega⟩
      · subst hk
        rw [Function.update_self,
          pairToDoubleTuple_apply_ge i₀ _ (k := ⟨s + r.1, by omega⟩) (Nat.le_add_right s r.1),
          show (⟨s + r.1 - s, by omega⟩ : Fin s) = r from Fin.ext (Nat.add_sub_cancel_left s r.1),
          Function.update_self]
      · rw [Function.update_of_ne hk]; by_cases hlt : k.1 < s
        · simp [pairToDoubleTuple, hlt]
        · have hne : (⟨k.1 - s, by omega⟩ : Fin s) ≠ r := fun h ↦ by
            have hv := congrArg Fin.val h; dsimp only at hv
            exact hk (Fin.ext (by dsimp only; omega))
          simp [pairToDoubleTuple, hlt, Function.update_of_ne hne]
    rw [hEq]; exact hsingle ⟨s + r.1, by omega⟩ (pairToDoubleTuple i₀ p₀)

/-- Coherence of Hoeffding operators on product tensors:
`\mathcal{H}[a ⊗ b](i, p) = \mathcal{H}[a](i) * \mathcal{H}[b](p)`. -/
theorem doubleTensorHoeffdingOp_mul (a b : (Fin s → Fin n) → ℝ) (i p : Fin s → Fin n) :
    doubleTensorHoeffdingOp (fun j q ↦ a j * b q) i p =
      tensorHoeffdingOp a i * tensorHoeffdingOp b p := by
  have havg (F G : Finset (Fin s)) :
      doubleTensorAvgOp F G (fun j q ↦ a j * b q) (restrictSubset F i) (restrictSubset G p) =
        tensorAvgOp F a (restrictSubset F i) * tensorAvgOp G b (restrictSubset G p) := by
    simp only [doubleTensorAvgOp_apply, tensorAvgOp_apply, tensorSumOp_apply]
    have hF : F.card ≤ s := by simpa using Finset.card_le_univ F
    have hG : G.card ≤ s := by simpa using Finset.card_le_univ G
    rw [show 2 * s - F.card - G.card = (s - F.card) + (s - G.card) by omega, pow_add]
    have hsum :
        (∑ j ∈ Finset.univ.filter (ExtendsSubset (restrictSubset F i)),
          ∑ q ∈ Finset.univ.filter (ExtendsSubset (restrictSubset G p)), a j * b q) =
          (∑ j ∈ Finset.univ.filter (ExtendsSubset (restrictSubset F i)), a j) *
            (∑ q ∈ Finset.univ.filter (ExtendsSubset (restrictSubset G p)), b q) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hsum]; ring
  rw [doubleTensorHoeffdingOp_apply, tensorHoeffdingOp_apply, tensorHoeffdingOp_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun G _ ↦ ?_
  rw [havg F G]
  have hF : F.card ≤ s := by simpa using Finset.card_le_univ F
  have hG : G.card ≤ s := by simpa using Finset.card_le_univ G
  have hsign : (-1 : ℝ) ^ (F.card + G.card) =
      (-1 : ℝ) ^ (s - F.card) * (-1 : ℝ) ^ (s - G.card) := by
    rw [← pow_add, show (s - F.card) + (s - G.card) = 2 * s - (F.card + G.card) by omega]
    exact neg_one_pow_eq_sub_two_mul (by omega)
  rw [hsign]; ring

end HoeffdingOperators

/-! ## Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Non-vacuity and non-tautology witnesses for `IsTensorA3` on `(Fin 2 → Fin 4) → ℝ`. -/
theorem exists_isTensorA3_and_exists_not_isTensorA3 :
    (∃ θ : (Fin 2 → Fin 4) → ℝ, θ ≠ 0 ∧ IsTensorA3 θ) ∧
      (∃ θ : (Fin 2 → Fin 4) → ℝ, ¬IsTensorA3 θ) := by
  refine ⟨⟨offDiagConstTensor (1 : ℝ), fun h0 ↦ ?_,
    isSymmetricTensor_offDiagConstTensor 1, isVanishingDiagTensor_offDiagConstTensor 1⟩,
    ⟨fun _ ↦ (1 : ℝ), fun hA3 ↦ ?_⟩⟩
  · have h1 := congrFun h0 (![0, 1] : Fin 2 → Fin 4)
    have hinj : Function.Injective (![0, 1] : Fin 2 → Fin 4) := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp at hab ⊢
    simp [hinj] at h1
  · have h0 := hA3.2 (![0, 0] : Fin 2 → Fin 4) fun hinj ↦ by
      have := hinj (a₁ := (0 : Fin 2)) (a₂ := (1 : Fin 2)) rfl; simp at this
    norm_num at h0

/-- Non-vacuity and non-tautology witnesses for `IsDoubleTensorA5` on `Fin 2 → Fin 4`. -/
theorem exists_isDoubleTensorA5_and_exists_not_isDoubleTensorA5 :
    (∃ ζ : (Fin 2 → Fin 4) → (Fin 2 → Fin 4) → ℝ, ζ ≠ 0 ∧ IsDoubleTensorA5 ζ) ∧
      (∃ ζ : (Fin 2 → Fin 4) → (Fin 2 → Fin 4) → ℝ, ¬IsDoubleTensorA5 ζ) := by
  refine ⟨⟨fun _ _ ↦ (1 : ℝ), fun h0 ↦ ?_, fun _ _ _ _ ↦ rfl⟩,
    ⟨fun i _ ↦ (i 0 : ℝ), fun hA5 ↦ ?_⟩⟩
  · have h1 := congrFun (congrFun h0 ![0, 1]) ![0, 1]; norm_num at h1
  · have h := hA5 (![0, 1] : Fin 2 → Fin 4) ![0, 1] (Equiv.swap 0 1) 1; norm_num at h

/-- Non-vacuity and non-tautology witnesses for `IsDoubleTensorA6` on `Fin 2 → Fin 4`. -/
theorem exists_isDoubleTensorA6_and_exists_not_isDoubleTensorA6 :
    (∃ ζ : (Fin 2 → Fin 4) → (Fin 2 → Fin 4) → ℝ, ζ ≠ 0 ∧ IsDoubleTensorA6 ζ) ∧
      (∃ ζ : (Fin 2 → Fin 4) → (Fin 2 → Fin 4) → ℝ, ¬IsDoubleTensorA6 ζ) := by
  let ζ₀ : (Fin 2 → Fin 4) → (Fin 2 → Fin 4) → ℝ :=
    fun i j ↦ offDiagConstTensor (1 : ℝ) i * offDiagConstTensor (1 : ℝ) j
  refine ⟨⟨ζ₀, fun h0 ↦ ?_, fun i j h ↦ ?_⟩, ⟨fun _ _ ↦ (1 : ℝ), fun hA6 ↦ ?_⟩⟩
  · have h1 := congrFun (congrFun h0 (![0, 1] : Fin 2 → Fin 4)) (![0, 1] : Fin 2 → Fin 4)
    have hinj : Function.Injective (![0, 1] : Fin 2 → Fin 4) := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp at hab ⊢
    simp [ζ₀, hinj] at h1
  · rcases h with hi | hj
    · simp [ζ₀, hi]
    · simp [ζ₀, hj]
  · have h := hA6 (![0, 0] : Fin 2 → Fin 4) ![0, 0] (Or.inl fun hinj ↦ by
      have := hinj (a₁ := (0 : Fin 2)) (a₂ := (1 : Fin 2)) rfl; simp at this)
    norm_num at h

/-- Non-vacuity and non-tautology witnesses for `IsHoeffdingTensor` on `Fin 1 → Fin 2`. -/
theorem exists_isHoeffdingTensor_and_exists_not_isHoeffdingTensor :
    (∃ ξ : (Fin 1 → Fin 2) → (Fin 1 → Fin 2) → ℝ, ξ ≠ 0 ∧ IsHoeffdingTensor ξ) ∧
      (∃ ξ : (Fin 1 → Fin 2) → (Fin 1 → Fin 2) → ℝ, ¬IsHoeffdingTensor ξ) := by
  let a : (Fin 1 → Fin 2) → ℝ := fun i ↦ if i 0 = 0 then 1 else -1
  let ξ₀ : (Fin 1 → Fin 2) → (Fin 1 → Fin 2) → ℝ := fun i p ↦ a i * a p
  refine ⟨⟨ξ₀, fun h0 ↦ ?_, ?_⟩, ⟨fun _ _ ↦ (1 : ℝ), fun hH ↦ ?_⟩⟩
  · have h1 := congrFun (congrFun h0 (fun _ ↦ 0)) (fun _ ↦ 0); simp [ξ₀, a] at h1
  · rw [isHoeffdingTensor_iff_sum_update (by omega : 0 < 2)]; intro r i₀ p₀; fin_cases r
    have ha : ∑ x : Fin 2, a (Function.update i₀ 0 x) = 0 := by simp [Fin.sum_univ_two, a]
    have hb : ∑ y : Fin 2, a (Function.update p₀ 0 y) = 0 := by simp [Fin.sum_univ_two, a]
    exact ⟨by simp [ξ₀, ← Finset.sum_mul, ha], by simp [ξ₀, ← Finset.mul_sum, hb]⟩
  · have h := ((isHoeffdingTensor_iff_sum_update (by omega : 0 < 2)).mp hH
      0 (fun _ ↦ 0) (fun _ ↦ 0)).1
    norm_num [Fin.sum_univ_two] at h

end Witnesses

end Papers.arxiv_2205_00708
