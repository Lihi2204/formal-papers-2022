module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Heuberger, Sarah J. Selkirk,
   Stephan Wagner, "Enumeration of Generalized Dyck Paths Based on the Height of Down-Steps
   Modulo $k$", arXiv:2204.14023 (v1), https://arxiv.org/abs/2204.14023, DOI:
   https://doi.org/10.37236/11218. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Data.Fintype.Sigma

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Fin

/-!
# Classical Dyck Word Heights, Peaks, Valleys, and Double-Marked Valleys

This module develops vertex heights, peak and valley predicates, marked peaks, marked valleys, and
double-marked valleys on Mathlib's canonical `DyckWord` carrier inside
`namespace Papers.arxiv_2204_14023` under standard Lean axioms, supporting the bijective
correspondences of Section 3 of `arXiv:2204.14023v1`.

## Main declarations

- `Papers.arxiv_2204_14023.dyckHeight`,
  `Papers.arxiv_2204_14023.intCast_dyckHeight`,
  `Papers.arxiv_2204_14023.dyckHeight_succ_of_getElem_eq_U`,
  `Papers.arxiv_2204_14023.dyckHeight_succ_of_getElem_eq_D`: prefix vertex height of a classical
  `DyckWord` and its stepwise transitions.
- `Papers.arxiv_2204_14023.IsPeak`, `Papers.arxiv_2204_14023.MarkedPeak`,
  `Papers.arxiv_2204_14023.card_markedPeak_eq_sum`: peaks (`UD` consecutive step pairs) and Dyck
  words of semilength $n$ with a marked peak.
- `Papers.arxiv_2204_14023.IsValley`, `Papers.arxiv_2204_14023.MarkedValley`,
  `Papers.arxiv_2204_14023.card_markedValley_eq_sum`: valleys (`DU` consecutive step pairs) and
  Dyck words of semilength $n$ with a marked valley.
- `Papers.arxiv_2204_14023.valleyIndexSum`, `Papers.arxiv_2204_14023.DoubleMarkedValley`,
  `Papers.arxiv_2204_14023.card_doubleMarkedValley_eq_sum_valleyIndexSum`: sum of $1$-based
  valley down-step indices and its combinatorial representation by double-marked Dyck words.
- `Papers.arxiv_2204_14023.fig5Word`, `Papers.arxiv_2204_14023.valleyIndexSum_fig5Word`:
  benchmark Dyck word `UUDUDDUD` of semilength $4$ with valley down-step index sum $3 + 6 = 9$.

## Source correspondence

- `modk.tex` (lines 219–221 and 751–821, ,
  Figure 4 ): `dyckHeight`, `IsPeak`, `MarkedPeak`,
  `card_markedPeak_eq_sum`, `IsValley`, `MarkedValley`, `card_markedValley_eq_sum`.
- `modk.tex` (lines 828–932, , Figure 5
  ): `valleyIndexSum`, `DoubleMarkedValley`,
  `card_doubleMarkedValley_eq_sum_valleyIndexSum`, `fig5Word`, `valleyIndexSum_fig5Word`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2204_14023

/-! ### 1. Vertex height on `DyckWord` -/

/-- Vertex height of a classical `DyckWord` `w` after `m` steps, defined as the excess of `U`-steps
over `D`-steps in the prefix of length `m`. -/
def dyckHeight (w : DyckWord) (m : ℕ) : ℕ :=
  (w.toList.take m).count .U - (w.toList.take m).count .D

/-- Definitional unfolding of `dyckHeight`. -/
theorem dyckHeight_def (w : DyckWord) (m : ℕ) :
    dyckHeight w m = (w.toList.take m).count .U - (w.toList.take m).count .D := by rfl

/-- Integer-cast formula for `dyckHeight`, avoiding natural-number subtraction truncation via the
Dyck prefix inequality `(w.toList.take m).count .D ≤ (w.toList.take m).count .U`. -/
theorem intCast_dyckHeight (w : DyckWord) (m : ℕ) :
    (dyckHeight w m : ℤ) = ((w.toList.take m).count .U : ℤ) - ((w.toList.take m).count .D : ℤ) := by
  exact Nat.cast_sub (w.count_D_le_count_U m)

/-- The initial vertex height of any Dyck word at index `0` is `0`. -/
@[simp, grind =]
theorem dyckHeight_zero (w : DyckWord) : dyckHeight w 0 = 0 := by
  simp [dyckHeight]

/-- Beyond the total length of a Dyck word, its vertex height is `0`. -/
theorem dyckHeight_eq_zero_of_length_le (w : DyckWord) {m : ℕ} (hm : w.toList.length ≤ m) :
    dyckHeight w m = 0 := by
  rw [dyckHeight, List.take_of_length_le hm, w.count_U_eq_count_D, Nat.sub_self]

/-- The final vertex height of any Dyck word at `w.toList.length` is `0`. -/
@[simp, grind =]
theorem dyckHeight_length (w : DyckWord) : dyckHeight w w.toList.length = 0 := by
  exact dyckHeight_eq_zero_of_length_le w le_rfl

/-- An up-step `.U` at index `i` increases the vertex height by `1`. -/
theorem dyckHeight_succ_of_getElem_eq_U (w : DyckWord) {i : ℕ} (hi : i < w.toList.length)
    (h : w.toList[i] = .U) : dyckHeight w (i + 1) = dyckHeight w i + 1 := by
  have htake : w.toList.take (i + 1) = w.toList.take i ++ [.U] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi, h, Option.toList_some]
  have hle := w.count_D_le_count_U i
  have hU : (w.toList.take (i + 1)).count .U = (w.toList.take i).count .U + 1 := by
    simp [htake]
  have hD : (w.toList.take (i + 1)).count .D = (w.toList.take i).count .D := by
    simp [htake]
  rw [dyckHeight_def, dyckHeight_def, hU, hD]
  omega

/-- A down-step `.D` at index `i` decreases the vertex height by `1`. -/
theorem dyckHeight_succ_of_getElem_eq_D (w : DyckWord) {i : ℕ} (hi : i < w.toList.length)
    (h : w.toList[i] = .D) : dyckHeight w i = dyckHeight w (i + 1) + 1 := by
  have htake : w.toList.take (i + 1) = w.toList.take i ++ [.D] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi, h, Option.toList_some]
  have hU : (w.toList.take (i + 1)).count .U = (w.toList.take i).count .U := by
    simp [htake]
  have hD : (w.toList.take (i + 1)).count .D = (w.toList.take i).count .D + 1 := by
    simp [htake]
  have hle : (w.toList.take i).count .D + 1 ≤ (w.toList.take i).count .U := by
    have hpre := w.count_D_le_count_U (i + 1)
    omega
  rw [dyckHeight_def, dyckHeight_def, hU, hD]
  omega

private lemma card_fin_subtype_eq_card_filter_range {n : ℕ} (P : ℕ → Prop) [DecidablePred P] :
    Fintype.card {i : Fin n // P i.val} = #{i ∈ Finset.range n | P i} := by
  rw [Fintype.card_subtype]
  refine Finset.card_bij (fun (i : Fin n) _ ↦ i.val) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
    fun j hj ↦ ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hi ⊢
    exact ⟨i.isLt, hi⟩
  · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨⟨j, hj.1⟩, hj.2, rfl⟩

/-! ### 2. Peaks and marked peaks -/

/-- A `0`-based index `p` is a peak of `w` if step `p` is `.U` and step `p + 1` is `.D`. -/
def IsPeak (w : DyckWord) (p : ℕ) : Prop :=
  ∃ hp : p + 1 < w.toList.length,
    w.toList[p]'(Nat.lt_of_succ_lt hp) = .U ∧ w.toList[p + 1]'hp = .D

/-- Definitional characterization of `IsPeak`. -/
theorem isPeak_def (w : DyckWord) (p : ℕ) :
    IsPeak w p ↔ ∃ hp : p + 1 < w.toList.length,
      w.toList[p]'(Nat.lt_of_succ_lt hp) = .U ∧ w.toList[p + 1]'hp = .D := by rfl

/-- Unfolding equivalence for `IsPeak`. -/
@[simp, grind =]
theorem isPeak_iff {w : DyckWord} {p : ℕ} :
    IsPeak w p ↔ ∃ hp : p + 1 < w.toList.length,
      w.toList[p]'(Nat.lt_of_succ_lt hp) = .U ∧ w.toList[p + 1]'hp = .D := by rfl

/-- `Option`-indexed characterization of `IsPeak`. -/
theorem isPeak_iff_getElem? {w : DyckWord} {p : ℕ} :
    IsPeak w p ↔ w.toList[p]? = some .U ∧ w.toList[p + 1]? = some .D := by
  rw [isPeak_def]
  refine ⟨fun ⟨hp, hU, hD⟩ ↦ ⟨by rw [List.getElem?_eq_getElem (Nat.lt_of_succ_lt hp), hU],
      by rw [List.getElem?_eq_getElem hp, hD]⟩, fun ⟨hU, hD⟩ ↦ ?_⟩
  have hp : p + 1 < w.toList.length := by
    by_contra! hge
    rw [List.getElem?_eq_none hge] at hD
    cases hD
  exact ⟨hp, Option.some.inj (by rwa [List.getElem?_eq_getElem (Nat.lt_of_succ_lt hp)] at hU),
    Option.some.inj (by rwa [List.getElem?_eq_getElem hp] at hD)⟩

/-- Computable decidability of `IsPeak`. -/
instance instDecidablePredIsPeak (w : DyckWord) : DecidablePred (IsPeak w) := fun _ ↦
  decidable_of_iff' _ isPeak_iff

/-- A classical Dyck word of semilength `n` equipped with a marked peak. -/
@[ext]
structure MarkedPeak (n : ℕ) where
  /-- The underlying Dyck word. -/
  word : DyckWord
  /-- Semilength constraint `word.semilength = n`. -/
  semilength_eq : word.semilength = n
  /-- `0`-based index of the up-step beginning the marked peak. -/
  peakIdx : Fin (2 * n)
  /-- Proof that `peakIdx` is a peak of `word`. -/
  isPeak : IsPeak word peakIdx.val
  deriving DecidableEq

/-- Equivalence between `MarkedPeak n` and the dependent pair of a Dyck word of semilength `n`
and a peak index in `Fin (2 * n)`. -/
def markedPeakEquivSigma (n : ℕ) :
    MarkedPeak n ≃
      Σ w : {w : DyckWord // w.semilength = n}, {p : Fin (2 * n) // IsPeak w.1 p.val} where
  toFun m := ⟨⟨m.word, m.semilength_eq⟩, ⟨m.peakIdx, m.isPeak⟩⟩
  invFun s := ⟨s.1.1, s.1.2, s.2.1, s.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Computable `Fintype` instance on `MarkedPeak n`. -/
instance instFintypeMarkedPeak (n : ℕ) : Fintype (MarkedPeak n) :=
  Fintype.ofEquiv _ (markedPeakEquivSigma n).symm

/-- The number of marked-peak Dyck words of semilength `n` equals the total number of peaks across
all Dyck words of semilength `n`. -/
theorem card_markedPeak_eq_sum (n : ℕ) :
    Fintype.card (MarkedPeak n) =
      ∑ w : {w : DyckWord // w.semilength = n}, #{p ∈ Finset.range (2 * n) | IsPeak w.1 p} := by
  rw [Fintype.card_congr (markedPeakEquivSigma n), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  exact card_fin_subtype_eq_card_filter_range (IsPeak w.1)

/-! ### 3. Valleys, marked valleys, and double-marked valleys -/

/-- A `0`-based index `v` is a valley of `w` if step `v` is `.D` and step `v + 1` is `.U`. -/
def IsValley (w : DyckWord) (v : ℕ) : Prop :=
  ∃ hv : v + 1 < w.toList.length,
    w.toList[v]'(Nat.lt_of_succ_lt hv) = .D ∧ w.toList[v + 1]'hv = .U

/-- Definitional characterization of `IsValley`. -/
theorem isValley_def (w : DyckWord) (v : ℕ) :
    IsValley w v ↔ ∃ hv : v + 1 < w.toList.length,
      w.toList[v]'(Nat.lt_of_succ_lt hv) = .D ∧ w.toList[v + 1]'hv = .U := by rfl

/-- Unfolding equivalence for `IsValley`. -/
@[simp, grind =]
theorem isValley_iff {w : DyckWord} {v : ℕ} :
    IsValley w v ↔ ∃ hv : v + 1 < w.toList.length,
      w.toList[v]'(Nat.lt_of_succ_lt hv) = .D ∧ w.toList[v + 1]'hv = .U := by rfl

/-- `Option`-indexed characterization of `IsValley`. -/
theorem isValley_iff_getElem? {w : DyckWord} {v : ℕ} :
    IsValley w v ↔ w.toList[v]? = some .D ∧ w.toList[v + 1]? = some .U := by
  rw [isValley_def]
  refine ⟨fun ⟨hv, hD, hU⟩ ↦ ⟨by rw [List.getElem?_eq_getElem (Nat.lt_of_succ_lt hv), hD],
      by rw [List.getElem?_eq_getElem hv, hU]⟩, fun ⟨hD, hU⟩ ↦ ?_⟩
  have hv : v + 1 < w.toList.length := by
    by_contra! hge
    rw [List.getElem?_eq_none hge] at hU
    cases hU
  exact ⟨hv, Option.some.inj (by rwa [List.getElem?_eq_getElem (Nat.lt_of_succ_lt hv)] at hD),
    Option.some.inj (by rwa [List.getElem?_eq_getElem hv] at hU)⟩

/-- Computable decidability of `IsValley`. -/
instance instDecidablePredIsValley (w : DyckWord) : DecidablePred (IsValley w) := fun _ ↦
  decidable_of_iff' _ isValley_iff

/-- A classical Dyck word of semilength `n` equipped with a marked valley. -/
@[ext]
structure MarkedValley (n : ℕ) where
  /-- The underlying Dyck word. -/
  word : DyckWord
  /-- Semilength constraint `word.semilength = n`. -/
  semilength_eq : word.semilength = n
  /-- `0`-based index of the down-step beginning the marked valley. -/
  valleyIdx : Fin (2 * n)
  /-- Proof that `valleyIdx` is a valley of `word`. -/
  isValley : IsValley word valleyIdx.val
  deriving DecidableEq

/-- Equivalence between `MarkedValley n` and the dependent pair of a Dyck word of semilength `n`
and a valley index in `Fin (2 * n)`. -/
def markedValleyEquivSigma (n : ℕ) :
    MarkedValley n ≃
      Σ w : {w : DyckWord // w.semilength = n}, {v : Fin (2 * n) // IsValley w.1 v.val} where
  toFun m := ⟨⟨m.word, m.semilength_eq⟩, ⟨m.valleyIdx, m.isValley⟩⟩
  invFun s := ⟨s.1.1, s.1.2, s.2.1, s.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Computable `Fintype` instance on `MarkedValley n`. -/
instance instFintypeMarkedValley (n : ℕ) : Fintype (MarkedValley n) :=
  Fintype.ofEquiv _ (markedValleyEquivSigma n).symm

/-- The number of marked-valley Dyck words of semilength `n` equals the total number of valleys
across all Dyck words of semilength `n`. -/
theorem card_markedValley_eq_sum (n : ℕ) :
    Fintype.card (MarkedValley n) =
      ∑ w : {w : DyckWord // w.semilength = n}, #{v ∈ Finset.range (2 * n) | IsValley w.1 v} := by
  rw [Fintype.card_congr (markedValleyEquivSigma n), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  exact card_fin_subtype_eq_card_filter_range (IsValley w.1)

/-- Sum of the `1`-based indices `v + 1` of the down-steps of all valleys in a Dyck word `w`. -/
def valleyIndexSum (w : DyckWord) : ℕ :=
  ∑ v ∈ (Finset.range w.toList.length).filter (IsValley w), (v + 1)

/-- Definitional unfolding of `valleyIndexSum`. -/
theorem valleyIndexSum_def (w : DyckWord) :
    valleyIndexSum w = ∑ v ∈ (Finset.range w.toList.length).filter (IsValley w), (v + 1) := by rfl

/-- The empty Dyck word `0` has `valleyIndexSum` equal to `0`. -/
@[simp, grind =]
theorem valleyIndexSum_zero : valleyIndexSum (0 : DyckWord) = 0 := by
  have hnil : (0 : DyckWord).toList = [] := DyckWord.toList_eq_nil.mpr rfl
  simp [valleyIndexSum, hnil]

/-- A double-marked Dyck word of semilength `m`, consisting of a Dyck word of semilength `m`, a
marked valley `valleyIdx`, and a marked step `stepIdx ≤ valleyIdx`. -/
@[ext]
structure DoubleMarkedValley (m : ℕ) where
  /-- The underlying Dyck word. -/
  word : DyckWord
  /-- Semilength constraint `word.semilength = m`. -/
  semilength_eq : word.semilength = m
  /-- `0`-based index of the down-step of the marked valley. -/
  valleyIdx : Fin (2 * m)
  /-- Proof that `valleyIdx` is a valley of `word`. -/
  isValley : IsValley word valleyIdx.val
  /-- `0`-based index of the marked step weakly preceding `valleyIdx`. -/
  stepIdx : Fin (2 * m)
  /-- Ordering constraint `stepIdx ≤ valleyIdx`. -/
  step_le_valley : stepIdx ≤ valleyIdx
  deriving DecidableEq

/-- Equivalence between `DoubleMarkedValley m` and the nested sigma type of a Dyck word of
semilength `m`, a valley `v`, and a step `s ≤ v`. -/
def doubleMarkedValleyEquivSigma (m : ℕ) :
    DoubleMarkedValley m ≃
      Σ w : {w : DyckWord // w.semilength = m},
        Σ v : {v : Fin (2 * m) // IsValley w.1 v.val}, {s : Fin (2 * m) // s ≤ v.1} where
  toFun d := ⟨⟨d.word, d.semilength_eq⟩, ⟨d.valleyIdx, d.isValley⟩, ⟨d.stepIdx, d.step_le_valley⟩⟩
  invFun s := ⟨s.1.1, s.1.2, s.2.1.1, s.2.1.2, s.2.2.1, s.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Computable `Fintype` instance on `DoubleMarkedValley m`. -/
instance instFintypeDoubleMarkedValley (m : ℕ) : Fintype (DoubleMarkedValley m) :=
  Fintype.ofEquiv _ (doubleMarkedValleyEquivSigma m).symm

/-- Double-marked Dyck words of semilength `m` enumerate the sum of `valleyIndexSum` across all
Dyck words of semilength `m`. -/
theorem card_doubleMarkedValley_eq_sum_valleyIndexSum (m : ℕ) :
    Fintype.card (DoubleMarkedValley m) =
      ∑ w : {w : DyckWord // w.semilength = m}, valleyIndexSum w.1 := by
  rw [Fintype.card_congr (doubleMarkedValleyEquivSigma m), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Fintype.card_sigma, valleyIndexSum_def, ← w.1.two_mul_semilength_eq_length, w.2]
  have hcard (v : Fin (2 * m)) : Fintype.card {s : Fin (2 * m) // s ≤ v} = v.val + 1 := by
    rw [Fintype.card_subtype]
    have hfilter : (Finset.univ.filter fun s : Fin (2 * m) ↦ s ≤ v) = Finset.Iic v := by
      ext s
      simp
    rw [hfilter, Fin.card_Iic]
  simp_rw [hcard]
  rw [← Finset.sum_coe_sort ((Finset.range (2 * m)).filter (IsValley w.1))]
  refine Fintype.sum_equiv
    { toFun := fun v ↦ ⟨v.1.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr v.1.isLt, v.2⟩⟩
      invFun := fun v ↦
        ⟨⟨v.1, (Finset.mem_range.mp (Finset.mem_filter.mp v.2).1)⟩,
          (Finset.mem_filter.mp v.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
    _ _ fun _ ↦ rfl

/-- The benchmark Dyck word `UUDUDDUD` of semilength `4` (step sequence `1, 1, -1, 1, -1, -1, 1, -1`
with valleys at `1`-based down-step indices `3` and `6`). -/
def fig5Word : DyckWord :=
  (DyckWord.nest 0 + DyckWord.nest 0).nest + DyckWord.nest 0

/-- The step list of `fig5Word` is `[.U, .U, .D, .U, .D, .D, .U, .D]`. -/
@[simp, grind =]
theorem toList_fig5Word : fig5Word.toList = [.U, .U, .D, .U, .D, .D, .U, .D] := by rfl

/-- `fig5Word` has semilength `4`. -/
@[simp, grind =]
theorem semilength_fig5Word : fig5Word.semilength = 4 := by rfl

/-- The sum of `1`-based down-step indices of the valleys of `fig5Word` is `3 + 6 = 9`. -/
theorem valleyIndexSum_fig5Word : valleyIndexSum fig5Word = 9 := by
  decide

end Papers.arxiv_2204_14023
