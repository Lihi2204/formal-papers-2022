module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anna A. Taranenko, "Multidimensional threshold matrices and extremal matrices of order 2",
arXiv:2210.12405 (v1), https://arxiv.org/abs/2210.12405. Original paper copyright (c) 2022 Anna A.
Taranenko, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original author is implied.
See README.md. -/

public import Papers.arxiv_2210_12405.HyperplaneProfile
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fin.Tuple.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-Padding Invariance, Diversity Basics, and Diversity-1 Extremal Matrices

Formalization of zero-padding invariance (Section 1, line 102), diversity definitions and
equivalence transfer (Section 3, line 323), two-block layer combinatorics, and the diversity-$1$
characterization (Section 3, Proposition at lines 327–335) of Anna A. Taranenko,
*Multidimensional threshold matrices and extremal matrices of order $2$* (`arXiv:2210.12405v1`):

- **Section 1 (line 102) & Section 3 (line 323)**: `essentialCover`, `padZeroWeights`,
  `isExtremalMultiMatrix_padZeroWeights_iff`, `isOptimalHyperplaneCover_padZeroWeights_iff`,
  `eq_zero_natAdd_of_isOptimalHyperplaneCover_padZeroWeights`, `reindexCoverEquiv`, equivalence
  transfers, `essentialWeightsOfCover`, `HasDiversity`, `HasDiversity.exists_equiv_essentialCover`.
- **Two-block layer combinatorics**: `xCount`, `yCount`, `layerSet`, `card_layerSet`,
  `card_layerSet_pos`, `mul_card_layerSet_filter_castAdd`, `mul_card_layerSet_filter_natAdd`,
  `weightedLayer`, `const_xBlock_of_tight_layer`, `const_yBlock_of_tight_layer`.
- **Section 3, Proposition (lines 327–335)**: `diversity_one_iff`,
  `cover_properties_of_hasDiversity_one`, `isExtremal_and_hasDiversity_one_iff`.

## Main declarations

- `essentialCover`, `flipAntipode`, `padZeroWeights`,
  `isExtremalMultiMatrix_padZeroWeights_iff`, `isOptimalHyperplaneCover_padZeroWeights_iff`,
  `eq_zero_natAdd_of_isOptimalHyperplaneCover_padZeroWeights`, `reindexCoverEquiv`,
  `essentialWeightsOfCover`, `HasDiversity`, `HasDiversity.exists_equiv_essentialCover`.
- `xCount`, `yCount`, `layerSet`, `card_layerSet`, `mul_card_layerSet_filter_castAdd`,
  `mul_card_layerSet_filter_natAdd`, `weightedLayer`, `const_xBlock_of_tight_layer`,
  `const_yBlock_of_tight_layer`.
- `diversity_one_iff`, `cover_properties_of_hasDiversity_one`,
  `isExtremal_and_hasDiversity_one_iff`.

## Source correspondence

Anna A. Taranenko, *Multidimensional threshold matrices and extremal matrices of order $2$*,
`arXiv:2210.12405v1`:
- Section 1 essential weights and zero-padding invariance (line 102): `essentialCover`,
  `padZeroWeights`, `isExtremalMultiMatrix_padZeroWeights_iff`,
  `isOptimalHyperplaneCover_padZeroWeights_iff`,
  `eq_zero_natAdd_of_isOptimalHyperplaneCover_padZeroWeights`.
- Section 3 diversity definition (line 323): `essentialWeightsOfCover`, `HasDiversity`,
  `IsMultiMatrixEquiv.hasDiversity_iff`, `HasDiversity.exists_equiv_essentialCover`.
- Section 3 diversity-$1$ Proposition (lines 327–335): `diversity_one_iff`,
  `cover_properties_of_hasDiversity_one`, `isExtremal_and_hasDiversity_one_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_12405

private lemma fin2_cases (j : Fin 2) : j = 0 ∨ j = 1 := by fin_cases j <;> simp

private lemma fin2_eq_of_eq_one_iff {a b : Fin 2} (h : a = 1 ↔ b = 1) : a = b := by
  fin_cases a <;> fin_cases b <;> simp_all

private lemma sum_ite_const {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] (c : ℝ) :
    (∑ x ∈ s, if p x then c else 0) = ((s.filter p).card : ℝ) * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- A nonnegative array summing to $1$ over a hyperplane has at least one strictly positive
entry. -/
lemma exists_pos_of_sum_hyperplane_eq_one {d : ℕ} {K : (Fin d → Fin 2) → ℝ}
    (hnn : ∀ α, 0 ≤ K α) {i : Fin d} {j : Fin 2}
    (hsum : ∑ α ∈ multiHyperplane d 2 i j, K α = 1) : ∃ α, 0 < K α := by
  by_contra hall; push Not at hall
  have hz : ∀ α, K α = 0 := fun α ↦ le_antisymm (hall α) (hnn α); simp [hz] at hsum

/-! ### 1. Essential-weight covers, zero-padding invariance, equivalence transfer, and diversity -/

/-- The order-$2$ hyperplane weight table placing essential weight `w i` on $\Gamma_{i, 1}$ and
$0$ on $\Gamma_{i, 0}$. -/
def essentialCover {d : ℕ} (w : Fin d → ℝ) : Fin d → Fin 2 → ℝ :=
  fun i j ↦ if j = 1 then w i else 0

lemma essentialCover_def {d : ℕ} (w : Fin d → ℝ) :
    essentialCover w = fun i j ↦ if j = 1 then w i else 0 := rfl

@[simp, grind =] lemma essentialCover_apply {d : ℕ} (w : Fin d → ℝ) (i : Fin d) (j : Fin 2) :
    essentialCover w i j = if j = 1 then w i else 0 := rfl

/-- Total cover weight of `essentialCover w` equals $\sum_i w_i$. -/
theorem coverWeight_essentialCover {d : ℕ} (w : Fin d → ℝ) :
    coverWeight (essentialCover w) = ∑ i : Fin d, w i := by
  rw [coverWeight_def]; exact Finset.sum_congr rfl fun i _ ↦ by rw [Fin.sum_univ_two]; simp

/-- Entry coverage weight of `essentialCover w` at $\alpha$ equals $\sum_{\alpha_i = 1} w_i$. -/
theorem coverEntryWeight_essentialCover {d : ℕ} (w : Fin d → ℝ) (α : Fin d → Fin 2) :
    coverEntryWeight (essentialCover w) α = ∑ i ∈ Finset.univ.filter (fun i ↦ α i = 1), w i := by
  rw [coverEntryWeight_def, Finset.sum_filter]; exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Nonnegativity of `essentialCover w` from entrywise nonnegativity of `w`. -/
lemma essentialCover_nonneg {d : ℕ} {w : Fin d → ℝ} (hw : ∀ i, 0 ≤ w i)
    (i : Fin d) (j : Fin 2) : 0 ≤ essentialCover w i j := by
  rw [essentialCover_apply]; split_ifs <;> [exact hw i; exact le_rfl]

/-- Every nonnegative `essentialCover w` is a hyperplane cover of its threshold matrix. -/
lemma isHyperplaneCover_essentialCover {d : ℕ} {w : Fin d → ℝ} (hw : ∀ i, 0 ≤ w i) :
    IsHyperplaneCover (multiMatrixOfWeights (essentialCover w)) (essentialCover w) :=
  isHyperplaneCover_iff.mpr ⟨essentialCover_nonneg hw,
    fun _ hα ↦ (multiMatrixOfWeights_apply_eq_true_iff _ _).mp hα⟩

/-- Coordinatewise antipodal involution on `Fin d → Fin 2`, swapping `0` and `1`. -/
def flipAntipode {d : ℕ} (α : Fin d → Fin 2) : Fin d → Fin 2 :=
  fun i ↦ if α i = 0 then 1 else 0

lemma flipAntipode_def {d : ℕ} (α : Fin d → Fin 2) :
    flipAntipode α = fun i ↦ if α i = 0 then 1 else 0 := rfl

@[simp, grind =] lemma flipAntipode_apply {d : ℕ} (α : Fin d → Fin 2) (i : Fin d) :
    flipAntipode α i = if α i = 0 then 1 else 0 := rfl

private lemma card_filter_flipAntipode {ι : Type*} [Fintype ι] {d : ℕ}
    (f : ι → Fin d) (α : Fin d → Fin 2) :
    (Finset.univ.filter fun i ↦ α (f i) = 1).card +
      (Finset.univ.filter fun i ↦ flipAntipode α (f i) = 1).card = Fintype.card ι := by
  have hflt : (Finset.univ.filter fun i ↦ flipAntipode α (f i) = 1) =
      Finset.univ.filter fun i ↦ ¬ α (f i) = 1 := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, flipAntipode_apply]
    rcases fin2_cases (α (f i)) with h | h <;> simp [h]
  rw [hflt, Finset.card_filter_add_card_filter_not, Finset.card_univ]

/-- Characterization of `BooleanFunction.IsSelfDualBool (boolFunOfOrderTwo d A)` in terms of
`flipAntipode`. -/
lemma isSelfDualBool_boolFunOfOrderTwo_iff' {d : ℕ} {A : (Fin d → Fin 2) → Bool} :
    BooleanFunction.IsSelfDualBool (boolFunOfOrderTwo d A) ↔
      ∀ α : Fin d → Fin 2, A (flipAntipode α) = !A α := by
  rw [BooleanFunction.isSelfDualBool_iff]
  have hconv : ∀ x : Fin d → Bool,
      (fun i ↦ if BooleanFunction.boolAntipode x i then (1 : Fin 2) else 0) =
        flipAntipode (fun i ↦ if x i then 1 else 0) := fun x ↦ funext fun i ↦ by
    rw [BooleanFunction.boolAntipode_apply]; simp only [flipAntipode_apply]
    rcases Bool.eq_false_or_eq_true (x i) with h | h <;> simp [h]
  refine ⟨fun h α ↦ ?_, fun h x ↦ by
    rw [boolFunOfOrderTwo_apply, boolFunOfOrderTwo_apply, hconv]; exact h _⟩
  have hx := h (fun i ↦ finTwoEquivBool (α i))
  rwa [boolFunOfOrderTwo_apply, boolFunOfOrderTwo_apply, hconv,
    show (fun i ↦ if finTwoEquivBool (α i) then (1 : Fin 2) else 0) = α from
      funext fun i ↦ finTwoEquivBool.left_inv (α i)] at hx

/-- Extension of an essential-weight tuple $w : \mathrm{Fin}\, d \to \mathbb{R}$ by $k$ trailing
zero weights. -/
def padZeroWeights {d k : ℕ} (w : Fin d → ℝ) : Fin (d + k) → ℝ := Fin.addCases w (fun _ ↦ 0)

lemma padZeroWeights_def {d k : ℕ} (w : Fin d → ℝ) :
    padZeroWeights (k := k) w = Fin.addCases w (fun _ ↦ 0) := rfl

@[simp, grind =] lemma padZeroWeights_castAdd {d k : ℕ} (w : Fin d → ℝ) (i : Fin d) :
    padZeroWeights (k := k) w (Fin.castAdd k i) = w i := by simp [padZeroWeights]

@[simp, grind =] lemma padZeroWeights_natAdd {d k : ℕ} (w : Fin d → ℝ) (r : Fin k) :
    padZeroWeights (k := k) w (Fin.natAdd d r) = 0 := by simp [padZeroWeights]

private lemma padZeroWeights_nonneg {d k : ℕ} {w : Fin d → ℝ} (hw : ∀ i, 0 ≤ w i)
    (i : Fin (d + k)) : 0 ≤ padZeroWeights (k := k) w i :=
  Fin.addCases (fun a ↦ by simpa using hw a) (fun _ ↦ by simp) i

private lemma coverWeight_padZeroWeights {d k : ℕ} (w : Fin d → ℝ) :
    coverWeight (essentialCover (padZeroWeights (k := k) w)) = coverWeight (essentialCover w) := by
  rw [coverWeight_essentialCover, coverWeight_essentialCover, Fin.sum_univ_add]; simp

private lemma multiMatrixOfWeights_padZeroWeights_apply {d k : ℕ} (w : Fin d → ℝ)
    (α : Fin (d + k) → Fin 2) :
    multiMatrixOfWeights (essentialCover (padZeroWeights (k := k) w)) α =
      multiMatrixOfWeights (essentialCover w) (fun i ↦ α (Fin.castAdd k i)) := by
  rw [Bool.eq_iff_iff, multiMatrixOfWeights_apply_eq_true_iff,
    multiMatrixOfWeights_apply_eq_true_iff, coverEntryWeight_def, coverEntryWeight_def,
    Fin.sum_univ_add]; simp

private lemma padCover_spec {d k : ℕ} (w : Fin d → ℝ) {Λ : Fin d → Fin 2 → ℝ}
    (hΛ : IsHyperplaneCover (multiMatrixOfWeights (essentialCover w)) Λ) :
    IsHyperplaneCover (multiMatrixOfWeights (essentialCover (padZeroWeights (k := k) w)))
      (Fin.addCases Λ (fun _ _ ↦ 0)) ∧
      coverWeight (Fin.addCases (m := d) (n := k) Λ (fun _ _ ↦ 0)) = coverWeight Λ := by
  refine ⟨isHyperplaneCover_iff.mpr ⟨fun i j ↦ Fin.addCases
      (fun a ↦ by simpa using hΛ.nonneg a j) (fun _ ↦ by simp) i, fun α hα ↦ ?_⟩,
    by rw [coverWeight_def, coverWeight_def, Fin.sum_univ_add]; simp⟩
  rw [multiMatrixOfWeights_padZeroWeights_apply] at hα
  rw [coverEntryWeight_def, Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, Finset.sum_const_zero, add_zero]
  exact hΛ.one_le_coverEntryWeight hα

private lemma one_le_dim_of_selfDual_essentialCover {d : ℕ} {w : Fin d → ℝ}
    (hsd : ∀ α : Fin d → Fin 2, multiMatrixOfWeights (essentialCover w) (flipAntipode α) =
      !(multiMatrixOfWeights (essentialCover w) α)) : 1 ≤ d := by
  by_contra h0; have hd0 : d = 0 := (by omega); subst hd0; have h := hsd Fin.elim0
  have hf : multiMatrixOfWeights (essentialCover w) Fin.elim0 = false := by
    rw [multiMatrixOfWeights_apply_eq_false_iff, coverEntryWeight_def]; simp
  rw [show flipAntipode (Fin.elim0 : Fin 0 → Fin 2) = Fin.elim0 from funext fun i ↦ i.elim0,
    hf] at h; exact Bool.noConfusion h

/-- **Zero-padding invariance of extremality**: appending $k$ zero essential weights to a
nonnegative tuple $w$ preserves whether the associated order-$2$ threshold matrix is extremal. -/
theorem isExtremalMultiMatrix_padZeroWeights_iff {d k : ℕ} {w : Fin d → ℝ} (hw : ∀ i, 0 ≤ w i) :
    IsExtremalMultiMatrix (multiMatrixOfWeights (essentialCover (padZeroWeights (k := k) w))) ↔
      IsExtremalMultiMatrix (multiMatrixOfWeights (essentialCover w)) := by
  rw [isExtremalMultiMatrix_order_two_iff, isExtremalMultiMatrix_order_two_iff,
    isSelfDualBool_boolFunOfOrderTwo_iff', isSelfDualBool_boolFunOfOrderTwo_iff']
  refine ⟨fun ⟨hsd, _⟩ ↦ ?_, fun ⟨hsd, _⟩ ↦ ?_⟩
  · have hsd' : ∀ α : Fin d → Fin 2, multiMatrixOfWeights (essentialCover w) (flipAntipode α) =
        !(multiMatrixOfWeights (essentialCover w) α) := fun α ↦ by
      have h := hsd (Fin.addCases α (fun _ ↦ 0))
      rw [multiMatrixOfWeights_padZeroWeights_apply,
        multiMatrixOfWeights_padZeroWeights_apply] at h
      rwa [show (fun i : Fin d ↦ flipAntipode (Fin.addCases α (fun _ ↦ 0)) (Fin.castAdd k i)) =
          flipAntipode α from funext fun _ ↦ by simp [flipAntipode_apply],
        show (fun i : Fin d ↦ Fin.addCases α (fun _ ↦ 0) (Fin.castAdd k i)) = α from
          funext fun _ ↦ by simp] at h
    exact ⟨hsd', (isThresholdMultiMatrix_order_two_iff_isLinearThreshold
      (one_le_dim_of_selfDual_essentialCover hsd')).mp
      (isThresholdMultiMatrix_iff.mpr ⟨essentialCover w, essentialCover_nonneg hw, rfl⟩)⟩
  · have hd := one_le_dim_of_selfDual_essentialCover hsd
    exact ⟨fun α ↦ by
        rw [multiMatrixOfWeights_padZeroWeights_apply, multiMatrixOfWeights_padZeroWeights_apply]
        exact hsd (fun i ↦ α (Fin.castAdd k i)),
      (isThresholdMultiMatrix_order_two_iff_isLinearThreshold (by omega)).mp
        (isThresholdMultiMatrix_iff.mpr ⟨essentialCover (padZeroWeights (k := k) w),
          essentialCover_nonneg (padZeroWeights_nonneg hw), rfl⟩)⟩

/-- **Zero-padding invariance of cover optimality**: for any nonnegative weight tuple $w$,
`essentialCover (padZeroWeights w)` is an optimal hyperplane cover of its threshold matrix if and
only if `essentialCover w` is an optimal hyperplane cover of its threshold matrix. -/
theorem isOptimalHyperplaneCover_padZeroWeights_iff {d k : ℕ} {w : Fin d → ℝ}
    (hw : ∀ i, 0 ≤ w i) :
    IsOptimalHyperplaneCover (multiMatrixOfWeights (essentialCover (padZeroWeights (k := k) w)))
      (essentialCover (padZeroWeights (k := k) w)) ↔
      IsOptimalHyperplaneCover (multiMatrixOfWeights (essentialCover w)) (essentialCover w) := by
  refine ⟨fun hopt' ↦ isOptimalHyperplaneCover_iff.mpr ⟨isHyperplaneCover_essentialCover hw,
      fun Λ hΛ ↦ by
        obtain ⟨hp, hw'⟩ := padCover_spec (k := k) w hΛ
        have hle := hopt'.2 _ hp; rwa [coverWeight_padZeroWeights, hw'] at hle⟩,
    fun hopt ↦ isOptimalHyperplaneCover_iff.mpr
      ⟨isHyperplaneCover_essentialCover (padZeroWeights_nonneg hw), fun Λ' hΛ' ↦ ?_⟩⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [coverWeight_padZeroWeights, coverWeight_essentialCover, coverWeight_def]
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hΛ'.nonneg i j
  · let m : Fin k → ℝ := fun r ↦ min (Λ' (Fin.natAdd d r) 0) (Λ' (Fin.natAdd d r) 1)
    let M : ℝ := ∑ r : Fin k, m r
    let β₀ : Fin k → Fin 2 := fun r ↦
      if Λ' (Fin.natAdd d r) 0 ≤ Λ' (Fin.natAdd d r) 1 then 0 else 1
    have hβ₀ : ∀ r, Λ' (Fin.natAdd d r) (β₀ r) = m r := fun r ↦ by
      dsimp only [β₀, m]; split_ifs with h
      · exact (min_eq_left h).symm
      · exact (min_eq_right (le_of_not_ge h)).symm
    let Λ : Fin d → Fin 2 → ℝ := fun i j ↦ Λ' (Fin.castAdd k i) j + if i = ⟨0, hd⟩ then M else 0
    have hΛ_cov : IsHyperplaneCover (multiMatrixOfWeights (essentialCover w)) Λ :=
      isHyperplaneCover_iff.mpr ⟨fun i j ↦ add_nonneg (hΛ'.nonneg _ _) (by
        split_ifs
        · exact Finset.sum_nonneg fun r _ ↦ le_min (hΛ'.nonneg _ 0) (hΛ'.nonneg _ 1)
        · exact le_rfl), fun α hα ↦ by
        have hce : coverEntryWeight Λ α = coverEntryWeight Λ' (Fin.addCases α β₀) := by
          rw [coverEntryWeight_def, coverEntryWeight_def, Fin.sum_univ_add]
          dsimp only [Λ]; rw [Finset.sum_add_distrib]; simp [M, hβ₀]
        rw [hce]; exact hΛ'.one_le_coverEntryWeight
          (by rw [multiMatrixOfWeights_padZeroWeights_apply]; simpa using hα)⟩
    have hwt_le : coverWeight Λ ≤ coverWeight Λ' := by
      rw [coverWeight_def, coverWeight_def, Fin.sum_univ_add]
      have hL : (∑ i : Fin d, ∑ j : Fin 2, Λ i j) =
          (∑ i : Fin d, ∑ j : Fin 2, Λ' (Fin.castAdd k i) j) + 2 * M := by
        dsimp only [Λ]; simp_rw [Finset.sum_add_distrib]; congr 1; simp [two_mul]
      rw [hL, show 2 * M = ∑ r : Fin k, 2 * m r from Finset.mul_sum _ _ _]
      refine add_le_add le_rfl (Finset.sum_le_sum fun r _ ↦ by
        rw [Fin.sum_univ_two]; linarith [min_le_left (Λ' (Fin.natAdd d r) 0)
          (Λ' (Fin.natAdd d r) 1), min_le_right (Λ' (Fin.natAdd d r) 0) (Λ' (Fin.natAdd d r) 1)])
    linarith [coverWeight_padZeroWeights (k := k) w, hopt.2 Λ hΛ_cov]

/-- In any optimal hyperplane cover $\Lambda'$ of an extremal zero-padded order-$2$ matrix, all
weights on the padded directions vanish identically. -/
theorem eq_zero_natAdd_of_isOptimalHyperplaneCover_padZeroWeights {d k : ℕ} {w : Fin d → ℝ}
    (hw : ∀ i, 0 ≤ w i)
    (hextr : IsExtremalMultiMatrix
      (multiMatrixOfWeights (essentialCover (padZeroWeights (k := k) w))))
    {Λ' : Fin (d + k) → Fin 2 → ℝ}
    (hΛ' : IsOptimalHyperplaneCover
      (multiMatrixOfWeights (essentialCover (padZeroWeights (k := k) w))) Λ')
    (r : Fin k) (j : Fin 2) : Λ' (Fin.natAdd d r) j = 0 := by
  have hA := (isExtremalMultiMatrix_padZeroWeights_iff hw).mp hextr
  obtain ⟨Λ₀, hΛ₀⟩ := exists_isOptimalHyperplaneCover hA.one_le_dim _
  obtain ⟨hΛ₀p, hwt_p⟩ := padCover_spec (k := k) w hΛ₀.isHyperplaneCover
  let β₀ : Fin k → Fin 2 := fun t ↦ if Λ' (Fin.natAdd d t) 0 = 0 then 0 else 1
  have hβ₀ : ∀ t : Fin k, Λ' (Fin.natAdd d t) (β₀ t) = 0 := fun t ↦ by
    rcases eq_zero_or_eq_zero_of_isOptimalHyperplaneCover_order_two hextr hΛ' (Fin.natAdd d t)
      with h0 | h1
    · simp [β₀, h0]
    · dsimp only [β₀]; split_ifs with h0 <;> [exact h0; exact h1]
  let Λ : Fin d → Fin 2 → ℝ := fun i j ↦ Λ' (Fin.castAdd k i) j
  have hΛ_cov : IsHyperplaneCover (multiMatrixOfWeights (essentialCover w)) Λ :=
    isHyperplaneCover_iff.mpr ⟨fun _ _ ↦ hΛ'.isHyperplaneCover.nonneg _ _, fun α hα ↦ by
      have hce : coverEntryWeight Λ α = coverEntryWeight Λ' (Fin.addCases α β₀) := by
        rw [coverEntryWeight_def, coverEntryWeight_def, Fin.sum_univ_add]; simp [Λ, hβ₀]
      rw [hce]; exact hΛ'.isHyperplaneCover.one_le_coverEntryWeight
        (by rw [multiMatrixOfWeights_padZeroWeights_apply]; simpa using hα)⟩
  have hsplit : coverWeight Λ' =
      coverWeight Λ + ∑ t : Fin k, ∑ j' : Fin 2, Λ' (Fin.natAdd d t) j' := by
    rw [coverWeight_def, coverWeight_def, Fin.sum_univ_add]
  have htail : ∑ t : Fin k, ∑ j' : Fin 2, Λ' (Fin.natAdd d t) j' = 0 := by
    have hnn : 0 ≤ ∑ t : Fin k, ∑ j' : Fin 2, Λ' (Fin.natAdd d t) j' :=
      Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun j' _ ↦ hΛ'.isHyperplaneCover.nonneg _ _
    linarith [hwt_p ▸ hΛ'.2 _ hΛ₀p, hΛ₀.2 Λ hΛ_cov]
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hΛ'.isHyperplaneCover.nonneg _ _).mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦ Finset.sum_nonneg fun j' _ ↦
      hΛ'.isHyperplaneCover.nonneg _ _).mp htail r (Finset.mem_univ r)) j (Finset.mem_univ j)

/-- Action of a direction permutation `π` and parallel-hyperplane permutations `σ` on hyperplane
weight tables, matching `reindexMultiMatrix π σ`. -/
def reindexCoverEquiv {d n : ℕ} (π : Equiv.Perm (Fin d))
    (σ : Fin d → Equiv.Perm (Fin n)) : (Fin d → Fin n → ℝ) ≃ (Fin d → Fin n → ℝ) where
  toFun Λ i j := Λ (π.symm i) (σ (π.symm i) j)
  invFun Λ i j := Λ (π i) ((σ i).symm j)
  left_inv Λ := funext fun _ ↦ funext fun _ ↦ by simp
  right_inv Λ := funext fun _ ↦ funext fun _ ↦ by simp

@[simp, grind =] lemma reindexCoverEquiv_apply {d n : ℕ} (π : Equiv.Perm (Fin d))
    (σ : Fin d → Equiv.Perm (Fin n)) (Λ : Fin d → Fin n → ℝ) (i : Fin d) (j : Fin n) :
    reindexCoverEquiv π σ Λ i j = Λ (π.symm i) (σ (π.symm i) j) := rfl

@[simp, grind =] lemma reindexCoverEquiv_symm_apply {d n : ℕ} (π : Equiv.Perm (Fin d))
    (σ : Fin d → Equiv.Perm (Fin n)) (Λ : Fin d → Fin n → ℝ) (i : Fin d) (j : Fin n) :
    (reindexCoverEquiv π σ).symm Λ i j = Λ (π i) ((σ i).symm j) := rfl

private lemma coverEntryWeight_reindexCoverEquiv {d n : ℕ} (π : Equiv.Perm (Fin d))
    (σ : Fin d → Equiv.Perm (Fin n)) (Λ : Fin d → Fin n → ℝ) (α : Fin d → Fin n) :
    coverEntryWeight (reindexCoverEquiv π σ Λ) α =
      coverEntryWeight Λ (reindexMultiIndexEquiv π σ α) := by
  rw [coverEntryWeight_def, coverEntryWeight_def]
  simp only [reindexCoverEquiv_apply, reindexMultiIndexEquiv_apply]
  rw [← Equiv.sum_comp π.symm fun k ↦ Λ k (σ k (α (π k)))]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

private lemma coverWeight_reindexCoverEquiv {d n : ℕ} (π : Equiv.Perm (Fin d))
    (σ : Fin d → Equiv.Perm (Fin n)) (Λ : Fin d → Fin n → ℝ) :
    coverWeight (reindexCoverEquiv π σ Λ) = coverWeight Λ := by
  rw [coverWeight_def, coverWeight_def]
  calc (∑ i : Fin d, ∑ j : Fin n, Λ (π.symm i) (σ (π.symm i) j))
      = ∑ i : Fin d, ∑ j' : Fin n, Λ (π.symm i) j' :=
        Finset.sum_congr rfl fun i _ ↦ Equiv.sum_comp (σ (π.symm i)) (Λ (π.symm i))
    _ = ∑ k : Fin d, ∑ j' : Fin n, Λ k j' := Equiv.sum_comp π.symm fun k ↦ ∑ j' : Fin n, Λ k j'

private lemma isHyperplaneCover_reindexCoverEquiv_iff {d n : ℕ} (π : Equiv.Perm (Fin d))
    (σ : Fin d → Equiv.Perm (Fin n)) (B : (Fin d → Fin n) → Bool) (Λ : Fin d → Fin n → ℝ) :
    IsHyperplaneCover (reindexMultiMatrix π σ B) (reindexCoverEquiv π σ Λ) ↔
      IsHyperplaneCover B Λ := by
  let e := reindexMultiIndexEquiv π σ; rw [isHyperplaneCover_iff, isHyperplaneCover_iff]
  refine ⟨fun ⟨hnn, hcov⟩ ↦ ⟨fun k j ↦ by
        simpa [reindexCoverEquiv_apply] using hnn (π k) ((σ k).symm j),
      fun β hβ ↦ by
        have hc := hcov (e.symm β) (by simpa [reindexMultiMatrix_eq_comp, e] using hβ)
        rwa [coverEntryWeight_reindexCoverEquiv, e.apply_symm_apply] at hc⟩,
    fun ⟨hnn, hcov⟩ ↦ ⟨fun _ _ ↦ hnn _ _,
      fun α hα ↦ by rw [coverEntryWeight_reindexCoverEquiv]; exact hcov (e α) hα⟩⟩

/-- Optimality of a hyperplane cover transfers equivariantly under `reindexCoverEquiv`. -/
lemma isOptimalHyperplaneCover_reindexCoverEquiv_iff {d n : ℕ} (π : Equiv.Perm (Fin d))
    (σ : Fin d → Equiv.Perm (Fin n)) (B : (Fin d → Fin n) → Bool) (Λ : Fin d → Fin n → ℝ) :
    IsOptimalHyperplaneCover (reindexMultiMatrix π σ B) (reindexCoverEquiv π σ Λ) ↔
      IsOptimalHyperplaneCover B Λ := by
  rw [isOptimalHyperplaneCover_iff, isOptimalHyperplaneCover_iff,
    isHyperplaneCover_reindexCoverEquiv_iff]
  refine ⟨fun ⟨hc, hm⟩ ↦ ⟨hc, fun Λ' hΛ' ↦ by
      have h := hm _ ((isHyperplaneCover_reindexCoverEquiv_iff π σ B Λ').mpr hΛ')
      rwa [coverWeight_reindexCoverEquiv, coverWeight_reindexCoverEquiv] at h⟩,
    fun ⟨hc, hm⟩ ↦ ⟨hc, fun Λ' hΛ' ↦ by
      have h := hm ((reindexCoverEquiv π σ).symm Λ')
        ((isHyperplaneCover_reindexCoverEquiv_iff π σ B ((reindexCoverEquiv π σ).symm Λ')).mp
          (by simpa using hΛ'))
      have hwt : coverWeight ((reindexCoverEquiv π σ).symm Λ') = coverWeight Λ' := by
        conv_rhs => rw [← (reindexCoverEquiv π σ).apply_symm_apply Λ']
        exact (coverWeight_reindexCoverEquiv π σ _).symm
      rw [coverWeight_reindexCoverEquiv, ← hwt]; exact h⟩⟩

/-- Uniqueness of the optimal hyperplane cover is invariant under matrix equivalence. -/
theorem IsMultiMatrixEquiv.hasUniqueOptimalCover_iff {d n : ℕ} {A B : (Fin d → Fin n) → Bool}
    (h : IsMultiMatrixEquiv A B) : HasUniqueOptimalCover A ↔ HasUniqueOptimalCover B := by
  suffices ∀ {X Y : (Fin d → Fin n) → Bool}, IsMultiMatrixEquiv X Y →
      HasUniqueOptimalCover Y → HasUniqueOptimalCover X from ⟨this h.symm, this h⟩
  rintro _ Y ⟨π, σ, rfl⟩ hY
  obtain ⟨Λ, hΛ, hu⟩ := Papers.arxiv_2210_12405.hasUniqueOptimalCover_iff.mp hY
  refine Papers.arxiv_2210_12405.hasUniqueOptimalCover_iff.mpr
    ⟨reindexCoverEquiv π σ Λ, (isOptimalHyperplaneCover_reindexCoverEquiv_iff π σ Y Λ).mpr hΛ,
      fun Λ' hΛ' ↦ ((reindexCoverEquiv π σ).apply_symm_apply Λ').symm.trans
        (congrArg _ (hu ((reindexCoverEquiv π σ).symm Λ')
          ((isOptimalHyperplaneCover_reindexCoverEquiv_iff π σ Y
            ((reindexCoverEquiv π σ).symm Λ')).mp (by simpa using hΛ'))))⟩

/-- The deficiency-multiples property of optimal covers is invariant under matrix equivalence. -/
theorem IsMultiMatrixEquiv.optimalCoversAreDeficiencyMultiples_iff {d n : ℕ}
    {A B : (Fin d → Fin n) → Bool} (h : IsMultiMatrixEquiv A B) :
    OptimalCoversAreDeficiencyMultiples A ↔ OptimalCoversAreDeficiencyMultiples B := by
  suffices ∀ {X Y : (Fin d → Fin n) → Bool}, IsMultiMatrixEquiv X Y →
      OptimalCoversAreDeficiencyMultiples Y → OptimalCoversAreDeficiencyMultiples X from
    ⟨this h.symm, this h⟩
  intro X Y hXY hY; have hdef := hXY.deficiency_eq
  rcases isMultiMatrixEquiv_iff.mp hXY with ⟨π, σ, rfl⟩
  rw [Papers.arxiv_2210_12405.optimalCoversAreDeficiencyMultiples_iff] at hY ⊢
  intro Λ hΛ i j
  obtain ⟨m, hm⟩ := hY ((reindexCoverEquiv π σ).symm Λ)
    ((isOptimalHyperplaneCover_reindexCoverEquiv_iff π σ Y ((reindexCoverEquiv π σ).symm Λ)).mp
      (by simpa using hΛ)) (π.symm i) (σ (π.symm i) j)
  exact ⟨m, by simpa [reindexCoverEquiv_symm_apply, hdef] using hm⟩

/-- Unit-fraction deficiency is invariant under matrix equivalence. -/
theorem IsMultiMatrixEquiv.hasUnitFractionDeficiency_iff {d n : ℕ}
    {A B : (Fin d → Fin n) → Bool} (h : IsMultiMatrixEquiv A B) :
    HasUnitFractionDeficiency A ↔ HasUnitFractionDeficiency B := by
  rw [Papers.arxiv_2210_12405.hasUnitFractionDeficiency_iff,
    Papers.arxiv_2210_12405.hasUnitFractionDeficiency_iff, h.deficiency_eq]

/-- Essential weight $\max(\Lambda_{i, 0}, \Lambda_{i, 1})$ of direction $i$ in an order-$2$
hyperplane cover $\Lambda$. -/
def essentialWeightsOfCover {d : ℕ} (Λ : Fin d → Fin 2 → ℝ) (i : Fin d) : ℝ := max (Λ i 0) (Λ i 1)

lemma essentialWeightsOfCover_def {d : ℕ} (Λ : Fin d → Fin 2 → ℝ) (i : Fin d) :
    essentialWeightsOfCover Λ i = max (Λ i 0) (Λ i 1) := rfl

lemma essentialWeightsOfCover_essentialCover {d : ℕ} {w : Fin d → ℝ} (hw : ∀ i, 0 ≤ w i)
    (i : Fin d) : essentialWeightsOfCover (essentialCover w) i = w i := by
  rw [essentialWeightsOfCover_def, essentialCover_apply, essentialCover_apply]; simp [hw i]

/-- A $d$-dimensional order-$2$ matrix $A$ has **diversity** $m$ if it admits an optimal
hyperplane cover $\Lambda$ whose essential weights are all strictly positive and take exactly $m$
distinct real values. -/
def HasDiversity {d : ℕ} (A : (Fin d → Fin 2) → Bool) (m : ℕ) : Prop :=
  ∃ Λ : Fin d → Fin 2 → ℝ, IsOptimalHyperplaneCover A Λ ∧
    (∀ i, 0 < essentialWeightsOfCover Λ i) ∧
    (Finset.univ.image (essentialWeightsOfCover Λ)).card = m

lemma hasDiversity_def {d : ℕ} (A : (Fin d → Fin 2) → Bool) (m : ℕ) :
    HasDiversity A m = (∃ Λ : Fin d → Fin 2 → ℝ, IsOptimalHyperplaneCover A Λ ∧
      (∀ i, 0 < essentialWeightsOfCover Λ i) ∧
      (Finset.univ.image (essentialWeightsOfCover Λ)).card = m) := rfl

@[simp, grind =] lemma hasDiversity_iff {d : ℕ} {A : (Fin d → Fin 2) → Bool} {m : ℕ} :
    HasDiversity A m ↔ ∃ Λ : Fin d → Fin 2 → ℝ, IsOptimalHyperplaneCover A Λ ∧
      (∀ i, 0 < essentialWeightsOfCover Λ i) ∧
      (Finset.univ.image (essentialWeightsOfCover Λ)).card = m := .rfl

private lemma essentialWeightsOfCover_reindexCoverEquiv {d : ℕ} (π : Equiv.Perm (Fin d))
    (σ : Fin d → Equiv.Perm (Fin 2)) (Λ : Fin d → Fin 2 → ℝ) (i : Fin d) :
    essentialWeightsOfCover (reindexCoverEquiv π σ Λ) i =
      essentialWeightsOfCover Λ (π.symm i) := by
  rw [essentialWeightsOfCover_def, essentialWeightsOfCover_def]
  change max (Λ (π.symm i) (σ (π.symm i) 0)) (Λ (π.symm i) (σ (π.symm i) 1)) =
    max (Λ (π.symm i) 0) (Λ (π.symm i) 1)
  have hne : σ (π.symm i) 0 ≠ σ (π.symm i) 1 := fun h ↦
    absurd ((σ (π.symm i)).injective h) (by decide)
  rcases fin2_cases (σ (π.symm i) 0) with h0 | h0 <;>
    rcases fin2_cases (σ (π.symm i) 1) with h1 | h1 <;> simp_all [max_comm]

/-- Diversity is invariant under matrix equivalence. -/
theorem IsMultiMatrixEquiv.hasDiversity_iff {d : ℕ} {A B : (Fin d → Fin 2) → Bool}
    (h : IsMultiMatrixEquiv A B) {m : ℕ} : HasDiversity A m ↔ HasDiversity B m := by
  suffices ∀ {X Y : (Fin d → Fin 2) → Bool}, IsMultiMatrixEquiv X Y →
      HasDiversity Y m → HasDiversity X m from ⟨this h.symm, this h⟩
  rintro _ Y ⟨π, σ, rfl⟩ ⟨Λ, hΛ, hpos, hcard⟩
  refine ⟨reindexCoverEquiv π σ Λ, (isOptimalHyperplaneCover_reindexCoverEquiv_iff π σ Y Λ).mpr hΛ,
    fun i ↦ by rw [essentialWeightsOfCover_reindexCoverEquiv]; exact hpos (π.symm i), ?_⟩
  have himg : Finset.univ.image (essentialWeightsOfCover (reindexCoverEquiv π σ Λ)) =
      Finset.univ.image (essentialWeightsOfCover Λ) := by
    ext r; simp only [Finset.mem_image, Finset.mem_univ, true_and,
      essentialWeightsOfCover_reindexCoverEquiv]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨π.symm i, hi⟩, fun ⟨k, hk⟩ ↦ ⟨π k, by simpa using hk⟩⟩
  rw [himg, hcard]

/-- Every extremal matrix $A$ of order $2$ and diversity $m$ is equivalent to a threshold matrix
`multiMatrixOfWeights (essentialCover w)` whose positive essential weights `w` take $m$ distinct
values and form an optimal hyperplane cover. -/
theorem HasDiversity.exists_equiv_essentialCover {d : ℕ} {A : (Fin d → Fin 2) → Bool} {m : ℕ}
    (hA : IsExtremalMultiMatrix A) (hdiv : HasDiversity A m) :
    ∃ (B : (Fin d → Fin 2) → Bool) (w : Fin d → ℝ),
      IsMultiMatrixEquiv A B ∧ (∀ i, 0 < w i) ∧ (Finset.univ.image w).card = m ∧
        IsOptimalHyperplaneCover B (essentialCover w) ∧
        B = multiMatrixOfWeights (essentialCover w) := by
  obtain ⟨Λ, hΛ_opt, hΛ_pos, hΛ_card⟩ := hasDiversity_iff.mp hdiv
  let σ : Fin d → Equiv.Perm (Fin 2) :=
    fun i ↦ if Λ i 0 = 0 then Equiv.refl (Fin 2) else Equiv.swap 0 1
  let B := reindexMultiMatrix (Equiv.refl (Fin d)) σ A
  have hBA : IsMultiMatrixEquiv B A := isMultiMatrixEquiv_iff.mpr ⟨Equiv.refl _, σ, rfl⟩
  have hcov_eq : reindexCoverEquiv (Equiv.refl (Fin d)) σ Λ =
      essentialCover (essentialWeightsOfCover Λ) := by
    ext i j; change Λ i (σ i j) = if j = 1 then max (Λ i 0) (Λ i 1) else 0
    have hnn0 := hΛ_opt.isHyperplaneCover.nonneg i 0
    have hnn1 := hΛ_opt.isHyperplaneCover.nonneg i 1
    rcases eq_zero_or_eq_zero_of_isOptimalHyperplaneCover_order_two hA hΛ_opt i with h0 | h1
    · rcases fin2_cases j with rfl | rfl <;> simp [σ, h0, hnn1]
    · by_cases h0 : Λ i 0 = 0 <;> rcases fin2_cases j with rfl | rfl <;> simp [σ, h0, h1, hnn0]
  have hB_opt : IsOptimalHyperplaneCover B (essentialCover (essentialWeightsOfCover Λ)) := by
    rw [← hcov_eq]
    exact (isOptimalHyperplaneCover_reindexCoverEquiv_iff (Equiv.refl _) σ A Λ).mpr hΛ_opt
  exact ⟨B, essentialWeightsOfCover Λ, hBA.symm, hΛ_pos, hΛ_card, hB_opt,
    (hBA.isExtremalMultiMatrix_iff.mpr hA).eq_multiMatrixOfWeights_of_isOptimalHyperplaneCover
      hB_opt⟩

/-! ### 2. Two-block layer combinatorics and swap tightness -/

/-- Number of $x$-block coordinates (indices `< t_x`) where $\alpha$ equals $1$. -/
def xCount (t_x t_y : ℕ) (α : Fin (t_x + t_y) → Fin 2) : ℕ :=
  (Finset.univ.filter fun a : Fin t_x ↦ α (Fin.castAdd t_y a) = 1).card

lemma xCount_def (t_x t_y : ℕ) (α : Fin (t_x + t_y) → Fin 2) :
    xCount t_x t_y α = (Finset.univ.filter fun a : Fin t_x ↦ α (Fin.castAdd t_y a) = 1).card := rfl

/-- Number of $y$-block coordinates (indices `≥ t_x`) where $\alpha$ equals $1$. -/
def yCount (t_x t_y : ℕ) (α : Fin (t_x + t_y) → Fin 2) : ℕ :=
  (Finset.univ.filter fun b : Fin t_y ↦ α (Fin.natAdd t_x b) = 1).card

lemma yCount_def (t_x t_y : ℕ) (α : Fin (t_x + t_y) → Fin 2) :
    yCount t_x t_y α = (Finset.univ.filter fun b : Fin t_y ↦ α (Fin.natAdd t_x b) = 1).card := rfl

/-- The $(a, b)$-layer of multi-indices with $a$ ones in the $x$-block and $b$ ones in the
$y$-block. -/
def layerSet (t_x t_y a b : ℕ) : Finset (Fin (t_x + t_y) → Fin 2) :=
  Finset.univ.filter fun α ↦ xCount t_x t_y α = a ∧ yCount t_x t_y α = b

lemma layerSet_def (t_x t_y a b : ℕ) :
    layerSet t_x t_y a b =
      Finset.univ.filter fun α ↦ xCount t_x t_y α = a ∧ yCount t_x t_y α = b := rfl

@[simp, grind =] lemma mem_layerSet_iff {t_x t_y a b : ℕ} {α : Fin (t_x + t_y) → Fin 2} :
    α ∈ layerSet t_x t_y a b ↔ xCount t_x t_y α = a ∧ yCount t_x t_y α = b := by simp [layerSet]

/-- Upper bound `xCount t_x t_y α ≤ t_x`. -/
lemma xCount_le (t_x t_y : ℕ) (α : Fin (t_x + t_y) → Fin 2) : xCount t_x t_y α ≤ t_x := by
  simpa [xCount_def] using Finset.card_filter_le (Finset.univ : Finset (Fin t_x)) _

/-- Upper bound `yCount t_x t_y α ≤ t_y`. -/
lemma yCount_le (t_x t_y : ℕ) (α : Fin (t_x + t_y) → Fin 2) : yCount t_x t_y α ≤ t_y := by
  simpa [yCount_def] using Finset.card_filter_le (Finset.univ : Finset (Fin t_y)) _

/-- Antipodal complementarity for `xCount`:
`xCount t_x t_y α + xCount t_x t_y (flipAntipode α) = t_x`. -/
lemma xCount_add_flipAntipode (t_x t_y : ℕ) (α : Fin (t_x + t_y) → Fin 2) :
    xCount t_x t_y α + xCount t_x t_y (flipAntipode α) = t_x := by
  simpa [xCount_def] using card_filter_flipAntipode (Fin.castAdd t_y) α

/-- Antipodal complementarity for `yCount`:
`yCount t_x t_y α + yCount t_x t_y (flipAntipode α) = t_y`. -/
lemma yCount_add_flipAntipode (t_x t_y : ℕ) (α : Fin (t_x + t_y) → Fin 2) :
    yCount t_x t_y α + yCount t_x t_y (flipAntipode α) = t_y := by
  simpa [yCount_def] using card_filter_flipAntipode (Fin.natAdd t_x) α

/-- Weighted antipodal complementarity on a two-block index. -/
lemma weightedCount_add_flipAntipode (t_x t_y p s : ℕ) (α : Fin (t_x + t_y) → Fin 2) :
    (xCount t_x t_y α * p + yCount t_x t_y α * s) +
      (xCount t_x t_y (flipAntipode α) * p + yCount t_x t_y (flipAntipode α) * s) =
      t_x * p + t_y * s := by
  have hx := xCount_add_flipAntipode t_x t_y α; have hy := yCount_add_flipAntipode t_x t_y α
  calc _ = (xCount t_x t_y α + xCount t_x t_y (flipAntipode α)) * p +
        (yCount t_x t_y α + yCount t_x t_y (flipAntipode α)) * s := by ring
    _ = t_x * p + t_y * s := by rw [hx, hy]

private def swapBlocksIdx (t_x t_y : ℕ) : Fin (t_x + t_y) ≃ Fin (t_y + t_x) where
  toFun := Fin.addCases (Fin.natAdd t_y) (Fin.castAdd t_x)
  invFun := Fin.addCases (Fin.natAdd t_x) (Fin.castAdd t_y)
  left_inv := Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp)
  right_inv := Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp)

private def swapBlocksVec (t_x t_y : ℕ) : (Fin (t_x + t_y) → Fin 2) ≃ (Fin (t_y + t_x) → Fin 2) :=
  Equiv.arrowCongr (swapBlocksIdx t_x t_y) (Equiv.refl (Fin 2))

private lemma swapBlocksVec_counts (t_x t_y : ℕ) (α : Fin (t_x + t_y) → Fin 2) :
    xCount t_y t_x (swapBlocksVec t_x t_y α) = yCount t_x t_y α ∧
      yCount t_y t_x (swapBlocksVec t_x t_y α) = xCount t_x t_y α := by
  constructor <;> [rw [xCount_def, yCount_def]; rw [yCount_def, xCount_def]] <;>
    simp [swapBlocksVec, swapBlocksIdx]

/-- Cardinality of `layerSet t_x t_y a b` equals $\binom{t_x}{a} \binom{t_y}{b}$. -/
theorem card_layerSet (t_x t_y a b : ℕ) :
    (layerSet t_x t_y a b).card = t_x.choose a * t_y.choose b := by
  let P := ((Finset.univ : Finset (Fin t_x)).powersetCard a) ×ˢ
    ((Finset.univ : Finset (Fin t_y)).powersetCard b)
  have hbij : (layerSet t_x t_y a b).card = P.card := by
    refine Finset.card_bij
      (fun α _ ↦ (Finset.univ.filter fun u : Fin t_x ↦ α (Fin.castAdd t_y u) = 1,
        Finset.univ.filter fun v : Fin t_y ↦ α (Fin.natAdd t_x v) = 1))
      (fun α hα ↦ Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (mem_layerSet_iff.mp hα).1⟩,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (mem_layerSet_iff.mp hα).2⟩⟩)
      (fun _ _ _ _ h ↦ funext fun k ↦ Fin.addCases
        (fun u ↦ fin2_eq_of_eq_one_iff (by simpa using Finset.ext_iff.mp (congrArg Prod.fst h) u))
        (fun v ↦ fin2_eq_of_eq_one_iff (by simpa using Finset.ext_iff.mp (congrArg Prod.snd h) v))
        k)
      (fun st hst ↦ ?_)
    obtain ⟨hs, ht⟩ := Finset.mem_product.mp hst
    refine ⟨Fin.addCases (fun u ↦ if u ∈ st.1 then 1 else 0)
      (fun v ↦ if v ∈ st.2 then 1 else 0), mem_layerSet_iff.mpr ⟨?_, ?_⟩,
      Prod.ext (by ext u; simp) (by ext v; simp)⟩
    · have hf : (Finset.univ.filter fun u : Fin t_x ↦
          (if u ∈ st.1 then (1 : Fin 2) else 0) = 1) = st.1 := by ext u; simp
      simpa [xCount_def, hf] using (Finset.mem_powersetCard.mp hs).2
    · have hf : (Finset.univ.filter fun v : Fin t_y ↦
          (if v ∈ st.2 then (1 : Fin 2) else 0) = 1) = st.2 := by ext v; simp
      simpa [yCount_def, hf] using (Finset.mem_powersetCard.mp ht).2
  rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard]; simp

/-- Nonemptiness of `layerSet t_x t_y a b` whenever `a ≤ t_x` and `b ≤ t_y`. -/
lemma card_layerSet_pos {t_x t_y a b : ℕ} (ha : a ≤ t_x) (hb : b ≤ t_y) :
    0 < (layerSet t_x t_y a b).card := by
  rw [card_layerSet]; exact Nat.mul_pos (Nat.choose_pos ha) (Nat.choose_pos hb)

private lemma counts_swap_castAdd {t_x t_y : ℕ} (u₁ u₂ : Fin t_x) (α : Fin (t_x + t_y) → Fin 2) :
    xCount t_x t_y (α ∘ Equiv.swap (Fin.castAdd t_y u₁) (Fin.castAdd t_y u₂)) = xCount t_x t_y α ∧
      yCount t_x t_y (α ∘ Equiv.swap (Fin.castAdd t_y u₁) (Fin.castAdd t_y u₂)) =
        yCount t_x t_y α := by
  let τ := Equiv.swap u₁ u₂
  have hc : ∀ u : Fin t_x, Equiv.swap (Fin.castAdd t_y u₁) (Fin.castAdd t_y u₂)
      (Fin.castAdd t_y u) = Fin.castAdd t_y (τ u) := fun u ↦ by
    dsimp only [τ]; rcases eq_or_ne u u₁ with rfl | h1
    · simp
    · rcases eq_or_ne u u₂ with rfl | h2
      · simp
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ h1 (Fin.castAdd_injective t_x t_y h))
          (fun h ↦ h2 (Fin.castAdd_injective t_x t_y h))]
  refine ⟨Finset.card_bij (fun u _ ↦ τ u)
      (fun _ hu ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Function.comp_apply, hc] at hu ⊢; exact hu) (fun _ _ _ _ h ↦ τ.injective h)
      (fun u hu ↦ ⟨τ.symm u, by simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Function.comp_apply, hc, Equiv.apply_symm_apply] at hu ⊢; exact hu, τ.apply_symm_apply u⟩),
    by rw [yCount_def, yCount_def]; congr 1; ext v
       simp [Equiv.swap_apply_of_ne_of_ne (show Fin.natAdd t_x v ≠ Fin.castAdd t_y u₁ from fun h ↦
         by have := congrArg Fin.val h; simp at this; omega)
         (show Fin.natAdd t_x v ≠ Fin.castAdd t_y u₂ from fun h ↦
           by have := congrArg Fin.val h; simp at this; omega)]⟩

/-- Double-counting identity on the $x$-block of a layer:
$t_x \cdot |\{\alpha \in \mathcal{L}_{a, b} \mid \alpha_u = 1\}| = a \cdot |\mathcal{L}_{a, b}|$,
valid uniformly for all $a, b \in \mathbb{N}$ including $a = 0$. -/
theorem mul_card_layerSet_filter_castAdd (t_x t_y a b : ℕ) (u : Fin t_x) :
    t_x * ((layerSet t_x t_y a b).filter fun α ↦ α (Fin.castAdd t_y u) = 1).card =
      a * (layerSet t_x t_y a b).card := by
  have hsymm : ∀ u' : Fin t_x,
      ((layerSet t_x t_y a b).filter fun α ↦ α (Fin.castAdd t_y u') = 1).card =
        ((layerSet t_x t_y a b).filter fun α ↦ α (Fin.castAdd t_y u) = 1).card := fun u' ↦ by
    let τ := Equiv.swap (Fin.castAdd t_y u') (Fin.castAdd t_y u)
    have hmem : ∀ {p q : Fin t_x} (hsw : τ (Fin.castAdd t_y q) = Fin.castAdd t_y p) {α},
        α ∈ (layerSet t_x t_y a b).filter (fun α ↦ α (Fin.castAdd t_y p) = 1) →
        α ∘ τ ∈ (layerSet t_x t_y a b).filter (fun α ↦ α (Fin.castAdd t_y q) = 1) :=
      fun hsw α hα ↦ by
        rw [Finset.mem_filter, mem_layerSet_iff] at hα ⊢
        exact ⟨⟨(counts_swap_castAdd u' u α).1.trans hα.1.1,
          (counts_swap_castAdd u' u α).2.trans hα.1.2⟩, by simp [hsw, hα.2]⟩
    exact Finset.card_bij (fun α _ ↦ α ∘ τ) (fun _ hα ↦ hmem (by simp [τ]) hα)
      (fun _ _ _ _ h ↦ funext fun k ↦ by simpa [τ] using congrFun h (τ.symm k))
      (fun β hβ ↦ ⟨β ∘ τ, hmem (by simp [τ]) hβ, funext fun k ↦ by simp [τ]⟩)
  calc t_x * ((layerSet t_x t_y a b).filter fun α ↦ α (Fin.castAdd t_y u) = 1).card
      = ∑ u' : Fin t_x, ((layerSet t_x t_y a b).filter fun α ↦ α (Fin.castAdd t_y u') = 1).card :=
        by rw [Finset.sum_congr rfl fun u' _ ↦ hsymm u', Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]
    _ = ∑ α ∈ layerSet t_x t_y a b, xCount t_x t_y α := by
        simp only [Finset.card_filter]; rw [Finset.sum_comm]; simp [xCount_def]
    _ = a * (layerSet t_x t_y a b).card := by
        rw [Finset.sum_congr rfl fun α hα ↦ (mem_layerSet_iff.mp hα).1, Finset.sum_const,
          smul_eq_mul, mul_comm]

/-- Double-counting identity on the $y$-block of a layer:
$t_y \cdot |\{\alpha \in \mathcal{L}_{a, b} \mid \alpha_{t_x + v} = 1\}| =
b \cdot |\mathcal{L}_{a, b}|$, valid uniformly for all $a, b \in \mathbb{N}$ including $b = 0$. -/
theorem mul_card_layerSet_filter_natAdd (t_x t_y a b : ℕ) (v : Fin t_y) :
    t_y * ((layerSet t_x t_y a b).filter fun α ↦ α (Fin.natAdd t_x v) = 1).card =
      b * (layerSet t_x t_y a b).card := by
  let e := swapBlocksVec t_x t_y
  have hcard_f : ((layerSet t_x t_y a b).filter fun α ↦ α (Fin.natAdd t_x v) = 1).card =
      ((layerSet t_y t_x b a).filter fun β ↦ β (Fin.castAdd t_x v) = 1).card := by
    refine Finset.card_bij (fun α _ ↦ e α) (fun α hα ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
      (fun β hβ ↦ ⟨e.symm β, ?_, e.apply_symm_apply β⟩)
    · rw [Finset.mem_filter, mem_layerSet_iff] at hα ⊢
      exact ⟨⟨(swapBlocksVec_counts t_x t_y α).1.trans hα.1.2,
        (swapBlocksVec_counts t_x t_y α).2.trans hα.1.1⟩,
        by simpa [e, swapBlocksVec, swapBlocksIdx] using hα.2⟩
    · rw [Finset.mem_filter, mem_layerSet_iff] at hβ ⊢
      have hcnt := swapBlocksVec_counts t_x t_y (e.symm β); rw [e.apply_symm_apply] at hcnt
      exact ⟨⟨hcnt.2.symm.trans hβ.1.2, hcnt.1.symm.trans hβ.1.1⟩,
        by simpa [e, swapBlocksVec, swapBlocksIdx] using hβ.2⟩
  rw [hcard_f, mul_card_layerSet_filter_castAdd t_y t_x b a v, card_layerSet, card_layerSet,
    mul_comm (t_y.choose b)]

/-- Uniformly weighted indicator on `layerSet t_x t_y a b` with total mass `c`. -/
noncomputable def weightedLayer (t_x t_y a b : ℕ) (c : ℝ) : (Fin (t_x + t_y) → Fin 2) → ℝ :=
  fun α ↦ if α ∈ layerSet t_x t_y a b then c / ((layerSet t_x t_y a b).card : ℝ) else 0

lemma weightedLayer_def (t_x t_y a b : ℕ) (c : ℝ) :
    weightedLayer t_x t_y a b c =
      fun α ↦ if α ∈ layerSet t_x t_y a b then c / ((layerSet t_x t_y a b).card : ℝ) else 0 := rfl

@[simp, grind =] lemma weightedLayer_apply (t_x t_y a b : ℕ) (c : ℝ)
    (α : Fin (t_x + t_y) → Fin 2) :
    weightedLayer t_x t_y a b c α =
      if α ∈ layerSet t_x t_y a b then c / ((layerSet t_x t_y a b).card : ℝ) else 0 := rfl

/-- Nonnegativity of `weightedLayer` for `0 ≤ c`. -/
lemma weightedLayer_nonneg {t_x t_y a b : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (α : Fin (t_x + t_y) → Fin 2) : 0 ≤ weightedLayer t_x t_y a b c α := by
  rw [weightedLayer_apply]; split_ifs <;> positivity

/-- Vanishing of `weightedLayer` outside `layerSet t_x t_y a b`. -/
lemma weightedLayer_of_notMem {t_x t_y a b : ℕ} {c : ℝ} {α : Fin (t_x + t_y) → Fin 2}
    (h : α ∉ layerSet t_x t_y a b) : weightedLayer t_x t_y a b c α = 0 := by
  simp only [weightedLayer_apply, h, ↓reduceIte]

/-- Total weight of `weightedLayer t_x t_y a b c` equals `c` when `a ≤ t_x` and `b ≤ t_y`. -/
lemma weightedLayer_sum_univ {t_x t_y a b : ℕ} (ha : a ≤ t_x) (hb : b ≤ t_y) (c : ℝ) :
    (∑ α, weightedLayer t_x t_y a b c α) = c := by
  have hc_pos : (0 : ℝ) < (layerSet t_x t_y a b).card := by exact_mod_cast card_layerSet_pos ha hb
  simp_rw [weightedLayer_apply]; rw [sum_ite_const]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]; exact mul_div_cancel₀ c hc_pos.ne'

/-- Hyperplane sum of `weightedLayer` from a double-counting identity. -/
lemma weightedLayer_sum_hyp {t_x t_y a b t m : ℕ} (ht : 1 ≤ t) (ha : a ≤ t_x)
    (hb : b ≤ t_y) (k : Fin (t_x + t_y)) (c : ℝ)
    (hdbl : t * ((layerSet t_x t_y a b).filter fun α ↦ α k = 1).card =
      m * (layerSet t_x t_y a b).card) :
    (∑ α ∈ multiHyperplane (t_x + t_y) 2 k 1, weightedLayer t_x t_y a b c α) =
      ((m : ℝ) / (t : ℝ)) * c := by
  have hflt : (multiHyperplane (t_x + t_y) 2 k 1).filter (fun α ↦ α ∈ layerSet t_x t_y a b) =
      (layerSet t_x t_y a b).filter fun α ↦ α k = 1 := by ext α; simp [and_comm]
  simp_rw [weightedLayer_apply]; rw [sum_ite_const, hflt]
  have hc_pos : (0 : ℝ) < (layerSet t_x t_y a b).card := by exact_mod_cast card_layerSet_pos ha hb
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  have hcast : (t : ℝ) * (((layerSet t_x t_y a b).filter fun α ↦ α k = 1).card : ℝ) =
      (m : ℝ) * ((layerSet t_x t_y a b).card : ℝ) := by exact_mod_cast hdbl
  field_simp [hc_pos.ne', ht_pos.ne']; linear_combination c * hcast

/-- If a cover $\Lambda'$ vanishes on all $0$-hyperplanes and is tight on every entry of a
non-extreme layer $(a, b)$ ($0 < a < t_x$), then $\Lambda'$ is constant across the $x$-block. -/
lemma const_xBlock_of_tight_layer {t_x t_y a b : ℕ} {Λ' : Fin (t_x + t_y) → Fin 2 → ℝ}
    (ha_pos : 0 < a) (ha_lt : a < t_x) (hb_le : b ≤ t_y) (h0 : ∀ k, Λ' k 0 = 0)
    (htight : ∀ α ∈ layerSet t_x t_y a b, coverEntryWeight Λ' α = 1)
    (u₁ u₂ : Fin t_x) : Λ' (Fin.castAdd t_y u₁) 1 = Λ' (Fin.castAdd t_y u₂) 1 := by
  rcases eq_or_ne u₁ u₂ with rfl | hne
  · rfl
  · have hu₂ : u₂ ∈ (Finset.univ : Finset (Fin t_x)).erase u₁ :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ u₂⟩
    have hcard : a - 1 ≤ ((Finset.univ.erase u₁).erase u₂).card := by
      rw [Finset.card_erase_of_mem hu₂, Finset.card_erase_of_mem (Finset.mem_univ u₁)]; simp; omega
    obtain ⟨S₀, hsub, hS₀⟩ := Finset.exists_subset_card_eq hcard
    have hu₁_n : u₁ ∉ S₀ := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (hsub h)).2).1 rfl
    have hu₂_n : u₂ ∉ S₀ := fun h ↦ (Finset.mem_erase.mp (hsub h)).1 rfl
    obtain ⟨T, _, hT_card⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin t_y))) (by simpa using hb_le)
    let S := insert u₁ S₀; let k₁ := Fin.castAdd t_y u₁; let k₂ := Fin.castAdd t_y u₂
    have hk_ne : k₁ ≠ k₂ := fun h ↦ hne (Fin.castAdd_injective t_x t_y h)
    let α : Fin (t_x + t_y) → Fin 2 :=
      Fin.addCases (fun u ↦ if u ∈ S then 1 else 0) (fun v ↦ if v ∈ T then 1 else 0)
    have hα_mem : α ∈ layerSet t_x t_y a b := mem_layerSet_iff.mpr ⟨by
      have hf : (Finset.univ.filter fun u : Fin t_x ↦ α (Fin.castAdd t_y u) = 1) = S := by
        ext u; simp [α]
      rw [xCount_def, hf, Finset.card_insert_of_notMem hu₁_n, hS₀]; omega, by
      have hf : (Finset.univ.filter fun v : Fin t_y ↦ α (Fin.natAdd t_x v) = 1) = T := by
        ext v; simp [α]
      rw [yCount_def, hf, hT_card]⟩
    have hc1 := htight α hα_mem
    have hc2 := htight (α ∘ Equiv.swap k₁ k₂) (mem_layerSet_iff.mpr
      ⟨(counts_swap_castAdd u₁ u₂ α).1.trans (mem_layerSet_iff.mp hα_mem).1,
        (counts_swap_castAdd u₁ u₂ α).2.trans (mem_layerSet_iff.mp hα_mem).2⟩)
    have hdiff : coverEntryWeight Λ' α - coverEntryWeight Λ' (α ∘ Equiv.swap k₁ k₂) =
        Λ' k₁ 1 - Λ' k₂ 1 := by
      rw [coverEntryWeight_def, coverEntryWeight_def, ← Finset.sum_sub_distrib,
        ← Finset.sum_subset (Finset.subset_univ ({k₁, k₂} : Finset _)) (fun k _ hk ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [Equiv.swap_apply_of_ne_of_ne hk.1 hk.2]),
        Finset.sum_pair hk_ne]
      simp [α, k₁, k₂, S, hne.symm, hu₂_n, h0]; ring
    linarith

/-- Symmetric swap-tightness lemma on the $y$-block ($0 < b < t_y$). -/
lemma const_yBlock_of_tight_layer {t_x t_y a b : ℕ} {Λ' : Fin (t_x + t_y) → Fin 2 → ℝ}
    (ha_le : a ≤ t_x) (hb_pos : 0 < b) (hb_lt : b < t_y) (h0 : ∀ k, Λ' k 0 = 0)
    (htight : ∀ α ∈ layerSet t_x t_y a b, coverEntryWeight Λ' α = 1)
    (v₁ v₂ : Fin t_y) : Λ' (Fin.natAdd t_x v₁) 1 = Λ' (Fin.natAdd t_x v₂) 1 := by
  let Λs : Fin (t_y + t_x) → Fin 2 → ℝ := fun k j ↦ Λ' ((swapBlocksIdx t_x t_y).symm k) j
  have htight' : ∀ β ∈ layerSet t_y t_x b a, coverEntryWeight Λs β = 1 := fun β hβ ↦ by
    let α := (swapBlocksVec t_x t_y).symm β
    have hcnt := swapBlocksVec_counts t_x t_y α; rw [Equiv.apply_symm_apply] at hcnt
    have hα : α ∈ layerSet t_x t_y a b := mem_layerSet_iff.mpr
      ⟨hcnt.2.symm.trans (mem_layerSet_iff.mp hβ).2, hcnt.1.symm.trans (mem_layerSet_iff.mp hβ).1⟩
    have hce : coverEntryWeight Λs β = coverEntryWeight Λ' α := by
      rw [coverEntryWeight_def, coverEntryWeight_def]
      calc (∑ k, Λs k (β k))
          = ∑ k, Λ' ((swapBlocksIdx t_x t_y).symm k) (α ((swapBlocksIdx t_x t_y).symm k)) :=
            Finset.sum_congr rfl fun k _ ↦ by simp [Λs, α, swapBlocksVec]
        _ = ∑ k, Λ' k (α k) := Equiv.sum_comp (swapBlocksIdx t_x t_y).symm fun k ↦ Λ' k (α k)
    rw [hce]; exact htight α hα
  simpa [Λs, swapBlocksIdx] using
    const_xBlock_of_tight_layer hb_pos hb_lt ha_le (fun k ↦ h0 _) htight' v₁ v₂

/-! ### 3. Extremal matrices of order 2 and diversity 1 -/

private lemma two_div_odd_eq_inv (m : ℕ) :
    (2 : ℝ) / (((2 * m + 1 : ℕ) : ℝ) + 1) = 1 / ((m + 1 : ℕ) : ℝ) := by
  push_cast; have hm1 : (m : ℝ) + 1 ≠ 0 := (by positivity); field_simp [hm1]; ring

private lemma uniform_layer_polyplex (m : ℕ) :
    let d := 2 * m + 1; let k := m + 1; let w : Fin d → ℝ := fun _ ↦ 1 / (k : ℝ)
    let A := multiMatrixOfWeights (essentialCover w)
    ∃ K : (Fin d → Fin 2) → ℝ, IsOptimalPolyplex A K ∧ IsOptimalHyperplaneCover A (essentialCover w)
      ∧ polyplexWeight K = (d : ℝ) / (k : ℝ) ∧ (∀ α ∈ layerSet d 0 k 0, 0 < K α) ∧
      (∀ i : Fin d, ∑ α ∈ multiHyperplane d 2 i 0, K α = 1 - 1 / (k : ℝ)) := by
  intro d k w A
  have hk_pos : (0 : ℝ) < k := (by positivity); have hd_pos : (0 : ℝ) < d := (by positivity)
  have hS_pos : (0 : ℝ) < (layerSet d 0 k 0).card := by
    exact_mod_cast card_layerSet_pos (t_x := d) (t_y := 0) (by omega) le_rfl
  let W : ℝ := (d : ℝ) / (k : ℝ); let K : (Fin d → Fin 2) → ℝ := weightedLayer d 0 k 0 W
  have hK_wt : polyplexWeight K = W := by
    rw [polyplexWeight_def]; exact weightedLayer_sum_univ (t_x := d) (t_y := 0) (by omega) le_rfl W
  have hK_hyp1 : ∀ i : Fin d, ∑ α ∈ multiHyperplane d 2 i 1, K α = 1 := fun i ↦ by
    have h := weightedLayer_sum_hyp (t_x := d) (t_y := 0) (by omega) (by omega) le_rfl
      (Fin.castAdd 0 i) W (mul_card_layerSet_filter_castAdd d 0 k 0 i)
    rw [show Fin.castAdd 0 i = i from Fin.ext rfl] at h
    exact h.trans (by dsimp only [W]; field_simp [hk_pos.ne', hd_pos.ne'])
  have hK_hyp0 : ∀ i : Fin d, ∑ α ∈ multiHyperplane d 2 i 0, K α = 1 - 1 / (k : ℝ) := fun i ↦ by
    have hsum := sum_multiHyperplane i K
    rw [Fin.sum_univ_two, hK_hyp1 i, ← polyplexWeight_def, hK_wt] at hsum
    have hW : W = 2 - 1 / (k : ℝ) := by
      dsimp only [W, d, k]; push_cast; field_simp [hk_pos.ne']; ring
    linarith
  have hK_poly : IsPolyplex A K := isPolyplex_iff.mpr
    ⟨weightedLayer_nonneg (t_x := d) (t_y := 0) (by positivity), fun α hα ↦
      weightedLayer_of_notMem (t_x := d) (t_y := 0) fun hm ↦ by
        have hce : coverEntryWeight (essentialCover w) α = 1 := by
          rw [coverEntryWeight_essentialCover]; simp only [w, Finset.sum_const, nsmul_eq_mul]
          rw [show (Finset.univ.filter fun i : Fin d ↦ α i = 1).card = k by
            simpa [xCount_def] using (mem_layerSet_iff.mp hm).1]; field_simp [hk_pos.ne']
        exact Bool.false_ne_true
          (hα.symm.trans ((multiMatrixOfWeights_apply_eq_true_iff _ _).mpr hce.ge)),
      fun i j ↦ by rcases fin2_cases j with rfl | rfl
                   · rw [hK_hyp0 i]; linarith [div_pos zero_lt_one hk_pos]
                   · rw [hK_hyp1 i]⟩
  have hΛ_cov := isHyperplaneCover_essentialCover (w := w) fun _ ↦ by positivity
  have hΛ_wt : coverWeight (essentialCover w) = W := by
    rw [coverWeight_essentialCover]; simp [w, W, div_eq_mul_inv]
  exact ⟨K, isOptimalPolyplex_iff.mpr ⟨hK_poly, fun K' hK' ↦ by
      rw [hK_wt, ← hΛ_wt]; exact polyplexWeight_le_coverWeight hK' hΛ_cov⟩,
    isOptimalHyperplaneCover_iff.mpr ⟨hΛ_cov, fun Λ' hΛ' ↦ by
      rw [hΛ_wt, ← hK_wt]; exact polyplexWeight_le_coverWeight hK_poly hΛ'⟩,
    hK_wt, fun α hα ↦ by simp only [K, weightedLayer_apply, hα, ↓reduceIte]; positivity, hK_hyp0⟩

/-- **Characterization of extremal matrices of order $2$ and diversity $1$**: an essential-weight
function $w$ of positive real numbers taking a single distinct value defines an extremal matrix $A$
with optimal cover `essentialCover w` if and only if the dimension $d$ is odd and every essential
weight equals $2 / (d + 1)$. -/
theorem diversity_one_iff {d : ℕ} (w : Fin d → ℝ) (hw_pos : ∀ i, 0 < w i)
    (hw_div1 : (Finset.univ.image w).card = 1) :
    (IsExtremalMultiMatrix (multiMatrixOfWeights (essentialCover w)) ∧
      IsOptimalHyperplaneCover (multiMatrixOfWeights (essentialCover w)) (essentialCover w)) ↔
      Odd d ∧ ∀ i, w i = 2 / ((d : ℝ) + 1) := by
  obtain ⟨c, hc_img⟩ := Finset.card_eq_one.mp hw_div1
  have hw_eq : ∀ i : Fin d, w i = c := fun i ↦
    Finset.mem_singleton.mp (hc_img ▸ Finset.mem_image_of_mem w (Finset.mem_univ i))
  have hd_pos : 1 ≤ d := by
    obtain ⟨i, _⟩ := Finset.mem_image.mp (show c ∈ Finset.univ.image w by rw [hc_img]; simp)
    have := i.isLt; omega
  have hce : ∀ α : Fin d → Fin 2,
      coverEntryWeight (essentialCover w) α = (xCount d 0 α : ℝ) * c := fun α ↦ by
    rw [coverEntryWeight_essentialCover, xCount_def]; simp [hw_eq]
  refine ⟨fun ⟨hA, hΛ⟩ ↦ ?_, fun ⟨⟨m, hd⟩, hw_val⟩ ↦ ?_⟩
  · obtain ⟨K, hK⟩ := exists_isOptimalPolyplex hA.one_le_dim _
    obtain ⟨α₀, hKα₀⟩ := exists_pos_of_sum_hyperplane_eq_one hK.isPolyplex.nonneg
      (sum_multiHyperplane_eq_one_of_isOptimal_of_pos hΛ hK
        (i := (⟨0, hd_pos⟩ : Fin d)) (j := 1) (by simpa using hw_pos ⟨0, hd_pos⟩))
    have hcov1 : (xCount d 0 α₀ : ℝ) * c = 1 := by
      rw [← hce α₀]; exact coverEntryWeight_eq_one_of_isOptimal_of_pos hΛ hK hKα₀
    let k := xCount d 0 α₀; have hk_ne : k ≠ 0 := fun h0 ↦ by simp [k, h0] at hcov1
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk_ne
    have hc_inv : c = 1 / (k : ℝ) := by field_simp [hk_pos.ne']; linarith
    have hA_iff : ∀ β : Fin d → Fin 2,
        multiMatrixOfWeights (essentialCover w) β = true ↔ k ≤ xCount d 0 β := fun β ↦ by
      rw [multiMatrixOfWeights_apply_eq_true_iff, hce, hc_inv, mul_one_div,
        le_div_iff₀ hk_pos, one_mul]; exact_mod_cast Iff.rfl
    have hsd := isSelfDualBool_boolFunOfOrderTwo_iff'.mp
      (isExtremalMultiMatrix_order_two_iff.mp hA).1
    obtain ⟨β₁, hβ₁⟩ := Finset.card_pos.mp
      (card_layerSet_pos (t_x := d) (t_y := 0) (xCount_le d 0 α₀) le_rfl)
    have hβ₁x := (mem_layerSet_iff.mp hβ₁).1; have hs1 := xCount_add_flipAntipode d 0 β₁
    have h1 : ¬ k ≤ xCount d 0 (flipAntipode β₁) := fun h ↦ by
      have ha := hsd β₁; rw [(hA_iff β₁).mpr hβ₁x.ge] at ha
      exact Bool.false_ne_true (ha.symm.trans ((hA_iff _).mpr h))
    obtain ⟨β₂, hβ₂⟩ := Finset.card_pos.mp (card_layerSet_pos (t_x := d) (t_y := 0) (a := k - 1)
      (b := 0) (by have := xCount_le d 0 α₀; omega) le_rfl)
    have hβ₂x := (mem_layerSet_iff.mp hβ₂).1; have hs2 := xCount_add_flipAntipode d 0 β₂
    have h2 : k ≤ xCount d 0 (flipAntipode β₂) := (hA_iff _).mp (by
      have ha := hsd β₂; have hf : multiMatrixOfWeights (essentialCover w) β₂ = false := by
        cases h : multiMatrixOfWeights (essentialCover w) β₂
        · rfl
        · have := (hA_iff β₂).mp h; omega
      rwa [hf] at ha)
    have hd_eq : d = 2 * (k - 1) + 1 := (by omega)
    exact ⟨⟨k - 1, hd_eq⟩, fun i ↦ by
      rw [hw_eq i, hc_inv, hd_eq, two_div_odd_eq_inv]; congr 2; omega⟩
  · subst hd
    have hw_inv : w = fun _ : Fin (2 * m + 1) ↦ 1 / ((m + 1 : ℕ) : ℝ) :=
      funext fun i ↦ (hw_val i).trans (two_div_odd_eq_inv m)
    subst hw_inv
    have hbool : boolFunOfOrderTwo (2 * m + 1)
        (multiMatrixOfWeights (essentialCover fun _ : Fin (2 * m + 1) ↦ 1 / ((m + 1 : ℕ) : ℝ))) =
        BooleanFunction.oddMajority m := by
      ext x; rw [Bool.eq_iff_iff, boolFunOfOrderTwo_apply, multiMatrixOfWeights_apply_eq_true_iff,
        BooleanFunction.oddMajority_apply, decide_eq_true_eq, hce, ← hw_eq ⟨0, hd_pos⟩,
        mul_one_div, le_div_iff₀ (by positivity : (0 : ℝ) < (m + 1 : ℕ)), one_mul]
      rw [show xCount (2 * m + 1) 0 (fun i ↦ if x i then (1 : Fin 2) else 0) =
          (Finset.univ.filter fun i ↦ x i = true).card by
        rw [xCount_def]; congr 1; ext i; cases x i <;> simp]
      exact_mod_cast Iff.rfl
    obtain ⟨_, _, hΛ_opt, _, _, _⟩ := uniform_layer_polyplex m
    exact ⟨isExtremalMultiMatrix_order_two_iff.mpr
      ⟨hbool ▸ BooleanFunction.isSelfDualBool_oddMajority m,
        hbool ▸ BooleanFunction.isLinearThreshold_oddMajority m⟩, hΛ_opt⟩

/-- All three conjectures (`HasUniqueOptimalCover`, `OptimalCoversAreDeficiencyMultiples`, and
`HasUnitFractionDeficiency`) hold for every extremal matrix of order $2$ and diversity $1$. -/
theorem cover_properties_of_hasDiversity_one {d : ℕ} {A : (Fin d → Fin 2) → Bool}
    (hA : IsExtremalMultiMatrix A) (hdiv : HasDiversity A 1) :
    HasUniqueOptimalCover A ∧ OptimalCoversAreDeficiencyMultiples A ∧
      HasUnitFractionDeficiency A := by
  obtain ⟨B, w, hAB, hw_pos, hw_card, hB_opt, hB_eq⟩ := hdiv.exists_equiv_essentialCover hA
  have hB_extr := hAB.isExtremalMultiMatrix_iff.mp hA
  rw [hAB.hasUniqueOptimalCover_iff, hAB.optimalCoversAreDeficiencyMultiples_iff,
    hAB.hasUnitFractionDeficiency_iff, hB_eq]; rw [hB_eq] at hB_extr hB_opt
  obtain ⟨⟨m, hd⟩, hw_val⟩ := (diversity_one_iff w hw_pos hw_card).mp ⟨hB_extr, hB_opt⟩
  subst hd
  have hw_inv : w = fun _ : Fin (2 * m + 1) ↦ 1 / ((m + 1 : ℕ) : ℝ) :=
    funext fun i ↦ (hw_val i).trans (two_div_odd_eq_inv m)
  subst hw_inv
  obtain ⟨K, hK_opt, hΛ_opt, hK_wt, hK_pos, hK_hyp0⟩ := uniform_layer_polyplex m
  let k := m + 1; have hk_pos : (0 : ℝ) < k := (by positivity)
  have hdef : deficiency (multiMatrixOfWeights
      (essentialCover fun _ : Fin (2 * m + 1) ↦ 1 / ((k : ℕ) : ℝ))) = 1 / (k : ℝ) := by
    rw [hK_opt.deficiency_eq, hK_wt]; dsimp only [k]; push_cast; field_simp [hk_pos.ne']; ring
  have huniq : ∀ Λ', IsOptimalHyperplaneCover
      (multiMatrixOfWeights (essentialCover fun _ : Fin (2 * m + 1) ↦ 1 / ((k : ℕ) : ℝ))) Λ' →
      Λ' = essentialCover fun _ : Fin (2 * m + 1) ↦ 1 / ((k : ℕ) : ℝ) := fun Λ' hΛ' ↦ by
    have h0 : ∀ i : Fin (2 * m + 1), Λ' i 0 = 0 := fun i ↦
      eq_zero_of_isOptimalHyperplaneCover_of_sum_multiHyperplane_ne_one hK_opt
        (by rw [hK_hyp0 i]; linarith [div_pos zero_lt_one hk_pos]) hΛ'
    have hconst : ∀ i₁ i₂ : Fin (2 * m + 1), Λ' i₁ 1 = Λ' i₂ 1 := fun i₁ i₂ ↦ by
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · congr 1; exact Fin.ext (by omega)
      · exact const_xBlock_of_tight_layer (t_x := 2 * m + 1) (t_y := 0) (a := k) (b := 0)
          (by omega) (by omega) le_rfl h0
          (fun α hα ↦ coverEntryWeight_eq_one_of_isOptimal_of_pos hΛ' hK_opt (hK_pos α hα)) i₁ i₂
    let i₀ : Fin (2 * m + 1) := ⟨0, by omega⟩
    have hval : Λ' i₀ 1 = 1 / (k : ℝ) := by
      have hwt_eq : ((2 * m + 1 : ℕ) : ℝ) * Λ' i₀ 1 = ((2 * m + 1 : ℕ) : ℝ) / (k : ℝ) := by
        have hsum : coverWeight Λ' = ((2 * m + 1 : ℕ) : ℝ) * Λ' i₀ 1 := by
          rw [coverWeight_def]
          calc (∑ i, ∑ j : Fin 2, Λ' i j) = ∑ i, Λ' i 1 :=
                Finset.sum_congr rfl fun i _ ↦ by rw [Fin.sum_univ_two, h0 i, zero_add]
            _ = ((2 * m + 1 : ℕ) : ℝ) * Λ' i₀ 1 := by
                rw [Finset.sum_congr rfl fun i _ ↦ hconst i i₀]; simp
        linarith [polyplexWeight_eq_coverWeight_of_optimal hΛ' hK_opt]
      have hd_ne : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := (by positivity)
      field_simp [hd_ne, hk_pos.ne'] at hwt_eq ⊢; linarith
    ext i j; rcases fin2_cases j with rfl | rfl <;> simp [h0 i, hconst i i₀, hval, k]
  refine ⟨⟨_, hΛ_opt, huniq⟩, fun Λ' hΛ' i j ↦ ?_, ⟨k, by omega, hdef⟩⟩
  rw [huniq Λ' hΛ', hdef, essentialCover_apply]
  split_ifs <;> [exact ⟨1, by simp⟩; exact ⟨0, by simp⟩]

/-- An essential-weight cover `essentialCover w` is an optimal hyperplane cover of an extremal
order-$2$ matrix of diversity $1$ if and only if $d$ is odd and every weight $w_i$ equals
$2 / (d + 1)$. -/
theorem isExtremal_and_hasDiversity_one_iff {d : ℕ} (w : Fin d → ℝ) :
    (IsExtremalMultiMatrix (multiMatrixOfWeights (essentialCover w)) ∧
      IsOptimalHyperplaneCover (multiMatrixOfWeights (essentialCover w)) (essentialCover w) ∧
      HasDiversity (multiMatrixOfWeights (essentialCover w)) 1) ↔
      Odd d ∧ ∀ i, w i = 2 / ((d : ℝ) + 1) := by
  refine ⟨fun ⟨hA, hopt, hdiv⟩ ↦ ?_, fun ⟨hodd, hw⟩ ↦ ?_⟩
  · obtain ⟨huniq, _, _⟩ := cover_properties_of_hasDiversity_one hA hdiv
    obtain ⟨Λ₀, hΛ₀_opt, hΛ₀_pos, hΛ₀_card⟩ := hasDiversity_iff.mp hdiv
    obtain ⟨_, _, huniq_eq⟩ := hasUniqueOptimalCover_iff.mp huniq
    have hEq : Λ₀ = essentialCover w :=
      (huniq_eq Λ₀ hΛ₀_opt).trans (huniq_eq (essentialCover w) hopt).symm
    subst hEq
    have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ by
      simpa using hopt.isHyperplaneCover.nonneg i 1
    have hew : essentialWeightsOfCover (essentialCover w) = w :=
      funext (essentialWeightsOfCover_essentialCover hw_nn)
    rw [hew] at hΛ₀_pos hΛ₀_card
    exact (diversity_one_iff w hΛ₀_pos hΛ₀_card).mp ⟨hA, hopt⟩
  · have hw_pos : ∀ i, 0 < w i := fun i ↦ by rw [hw i]; positivity
    rcases hodd with ⟨m, rfl⟩
    have hw_card : (Finset.univ.image w).card = 1 := by
      have himg : Finset.univ.image w = {2 / (((2 * m + 1 : ℕ) : ℝ) + 1)} := by
        ext r; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ hw i, fun hr ↦ ⟨⟨0, by omega⟩, hr ▸ hw _⟩⟩
      rw [himg, Finset.card_singleton]
    obtain ⟨hA, hopt⟩ := (diversity_one_iff w hw_pos hw_card).mpr ⟨⟨m, rfl⟩, hw⟩
    have hew : essentialWeightsOfCover (essentialCover w) = w :=
      funext (essentialWeightsOfCover_essentialCover fun i ↦ (hw_pos i).le)
    exact ⟨hA, hopt, hasDiversity_iff.mpr
      ⟨essentialCover w, hopt, fun i ↦ by rw [hew]; exact hw_pos i, by rw [hew, hw_card]⟩⟩

end Papers.arxiv_2210_12405
