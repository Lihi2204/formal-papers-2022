module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Dimou, "An Introduction to Complex
   Game Theory", arXiv:2204.02277 (v2), https://arxiv.org/abs/2204.02277, DOI:
   https://doi.org/10.48550/arXiv.2204.02277. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_02277.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2204_02277.SecurityLevels
import Papers.arxiv_2204_02277.StrategyPolytope

/-!
# Section 6: Domination and Elimination (`arXiv:2204.02277v2`)

This module formalizes Section 6 (*Domination and Elimination*) of Nick Dimou, *An Introduction to
Complex Game Theory* (`arXiv:2204.02277v2`), under standard Lean axioms: domination hierarchy
(Definitions 6.3–6.8), security-level bounds (Remark 6.7), convex-hull payoff monotonicity (Lemmas
6.8 and 6.10, with column counterparts), and row/column elimination theorems (Theorems 6.9 and 6.11,
including strict domination and strict payoff improvement off nonzero eliminated weight).

## Main declarations

- Domination hierarchy: `RowWeaklyDominatedByRow.to_mixed`, `ColWeaklyDominatedByCol.to_mixed`,
  `RowStrictlyDominatedByRow.to_mixed`, `ColStrictlyDominatedByCol.to_mixed`,
  `RowStrictlyDominatedByRow.to_weak`, `ColStrictlyDominatedByCol.to_weak`,
  `RowWeaklyDominatedByPair.to_mixed`, `ColWeaklyDominatedByPair.to_mixed`,
  `RowStrictlyDominatedByPair.to_mixed`, `ColStrictlyDominatedByPair.to_mixed`,
  `RowStrictlyDominatedByPair.to_weak`, `ColStrictlyDominatedByPair.to_weak`
- Security-level bounds: `inf'_le_inf'_and_le_mixedLowerValue_of_rowWeaklyDominatedByMixed`,
  `inf'_lt_inf'_and_le_mixedLowerValue_of_rowStrictlyDominatedByMixed`,
  `mixedUpperValue_le_and_sup'_le_sup'_of_colWeaklyDominatedByMixed`,
  `mixedUpperValue_le_and_sup'_lt_sup'_of_colStrictlyDominatedByMixed`
- Convex-hull extension: `complexPayoff_single_le_of_forall_pureStrategyVec`,
  `complexPayoff_single_col_le_of_forall_pureStrategyVec`,
  `complexPayoff_pair_le_of_forall_pureStrategyVec`,
  `complexPayoff_pair_col_le_of_forall_pureStrategyVec`
- Elimination: `isComplexNashEquilibrium_insertNth_of_rowWeaklyDominatedByRow`,
  `isComplexNashEquilibrium_insertNth_of_rowStrictlyDominatedByRow`,
  `complexPayoff_lt_insertNth_of_rowStrictlyDominatedByRow`,
  `isComplexNashEquilibrium_insertNth_of_colWeaklyDominatedByCol`,
  `isComplexNashEquilibrium_insertNth_of_colStrictlyDominatedByCol`,
  `isComplexNashEquilibrium_insertNth_of_rowWeaklyDominatedByPair`,
  `isComplexNashEquilibrium_insertNth_of_rowStrictlyDominatedByPair`,
  `isComplexNashEquilibrium_insertNth_of_colWeaklyDominatedByPair`,
  `isComplexNashEquilibrium_insertNth_of_colStrictlyDominatedByPair`

## Source correspondence

- `main.tex` lines 710–829: Definitions 6.3–6.8 and Remark 6.7.
- `main.tex` lines 832–898: Lemma 6.8 and
  Theorem 6.9 (row/column, weak/strict).
- `main.tex` lines 901–972: Lemma 6.10 and
  Theorem 6.11 (pair row/column, weak/strict).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_02277

open scoped ComplexConjugate Matrix

/-! ### Bilinear payoff and conjugate-transpose duality helpers -/

private theorem complexPayoff_add_left {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (z₁ z₂ : Fin m → ℂ) (w : Fin n → ℂ) :
    complexPayoff A (z₁ + z₂) w = complexPayoff A z₁ w + complexPayoff A z₂ w := by
  simp only [complexPayoff_eq_realInner, realInner_add_left]

private theorem complexPayoff_smul_left {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (r : ℝ) (z : Fin m → ℂ) (w : Fin n → ℂ) :
    complexPayoff A (r • z) w = r * complexPayoff A z w := by
  simp only [complexPayoff_eq_realInner, realInner_smul_left]

private theorem complexPayoff_add_right {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (z : Fin m → ℂ) (w₁ w₂ : Fin n → ℂ) :
    complexPayoff A z (w₁ + w₂) = complexPayoff A z w₁ + complexPayoff A z w₂ := by
  simp only [complexPayoff_eq_realInner_conjTranspose, realInner_add_right]

private theorem complexPayoff_smul_right {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (r : ℝ) (z : Fin m → ℂ) (w : Fin n → ℂ) :
    complexPayoff A z (r • w) = r * complexPayoff A z w := by
  simp only [complexPayoff_eq_realInner_conjTranspose, realInner_smul_right]

private theorem complexPayoff_neg_conjTranspose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (w : Fin n → ℂ) (z : Fin m → ℂ) :
    complexPayoff (-Aᴴ) w z = -complexPayoff A z w := by
  rw [complexPayoff_eq_realInner, Matrix.neg_mulVec, realInner_neg_right, realInner_comm,
    ← complexPayoff_eq_realInner_conjTranspose]

private theorem dotProduct_single_left {m : ℕ} (i : Fin m) (v : Fin m → ℂ) :
    star (Pi.single i (1 : ℂ)) ⬝ᵥ v = v i := by simp [dotProduct, Pi.single_apply]

private theorem im_dotProduct_single_neg_conjTranspose {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) (j : Fin n) (z : Fin m → ℂ) :
    (star (Pi.single j (1 : ℂ)) ⬝ᵥ ((-Aᴴ) *ᵥ z)).im =
      (star z ⬝ᵥ (A *ᵥ Pi.single j (1 : ℂ))).im := by
  rw [dotProduct_single_left, Matrix.neg_mulVec, Pi.neg_apply, Complex.neg_im]
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.single_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.im_sum,
    Complex.mul_im, Pi.star_apply, Complex.star_def, Complex.conj_re, Complex.conj_im]
  rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring

private theorem isComplexNashEquilibrium_neg_conjTranspose_iff {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℂ} {α β : ℝ} {z₀ : Fin m → ℂ} {w₀ : Fin n → ℂ} :
    IsComplexNashEquilibrium (-Aᴴ) β α w₀ z₀ ↔ IsComplexNashEquilibrium A α β z₀ w₀ := by
  simp only [isComplexNashEquilibrium_iff, complexPayoff_neg_conjTranspose, neg_le_neg_iff]
  exact ⟨fun ⟨hw, hz, h⟩ ↦ ⟨hz, hw, fun z hzm w hwm ↦ ⟨(h w hwm z hzm).2, (h w hwm z hzm).1⟩⟩,
    fun ⟨hz, hw, h⟩ ↦ ⟨hw, hz, fun w hwm z hzm ↦ ⟨(h z hzm w hwm).2, (h z hzm w hwm).1⟩⟩⟩

private theorem eliminateRow_neg_conjTranspose {m n : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) ℂ) (j₀ : Fin (n + 1)) :
    eliminateRow (-Aᴴ) j₀ = -(eliminateCol A j₀)ᴴ := by
  ext j i; simp [eliminateRow_apply, eliminateCol_apply]

private theorem colWeaklyDominatedByCol_iff_row {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    {α : ℝ} {j₀ j₁ : Fin n} :
    ColWeaklyDominatedByCol A α j₀ j₁ ↔ RowWeaklyDominatedByRow (-Aᴴ) α j₀ j₁ := by
  simp [complexPayoff_neg_conjTranspose]

private theorem colWeaklyDominatedByPair_iff_row {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    {α : ℝ} {j₀ j₁ j₂ : Fin n} {t : ℝ} :
    ColWeaklyDominatedByPair A α j₀ j₁ j₂ t ↔ RowWeaklyDominatedByPair (-Aᴴ) α j₀ j₁ j₂ t := by
  simp [complexPayoff_neg_conjTranspose]

/-! ### Domination hierarchy (`main.tex` lines 711–826) -/

/-- Single-row weak domination implies mixed-strategy weak domination for $\alpha \ge 0$. -/
theorem RowWeaklyDominatedByRow.to_mixed {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    {α β : ℝ} (hα₀ : 0 ≤ α) {i₀ i₁ : Fin m} (h : RowWeaklyDominatedByRow A β i₀ i₁) :
    RowWeaklyDominatedByMixed A α β i₀ (Pi.single i₁ 1) :=
  let ⟨h1, h2⟩ := rowWeaklyDominatedByRow_iff.mp h
  rowWeaklyDominatedByMixed_iff.mpr ⟨single_mem_mixedStrategySet hα₀ i₁, h1, h2⟩

/-- Single-column weak domination implies mixed-strategy weak domination for $\beta \ge 0$. -/
theorem ColWeaklyDominatedByCol.to_mixed {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    {α β : ℝ} (hβ₀ : 0 ≤ β) {j₀ j₁ : Fin n} (h : ColWeaklyDominatedByCol A α j₀ j₁) :
    ColWeaklyDominatedByMixed A α β j₀ (Pi.single j₁ 1) := by
  simpa [complexPayoff_neg_conjTranspose] using
    (colWeaklyDominatedByCol_iff_row.mp h).to_mixed hβ₀

/-- Single-row strict domination implies mixed-strategy strict domination for $\alpha \ge 0$. -/
theorem RowStrictlyDominatedByRow.to_mixed {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    {α β : ℝ} (hα₀ : 0 ≤ α) {i₀ i₁ : Fin m} (h : RowStrictlyDominatedByRow A β i₀ i₁) :
    RowStrictlyDominatedByMixed A α β i₀ (Pi.single i₁ 1) :=
  rowStrictlyDominatedByMixed_iff.mpr
    ⟨single_mem_mixedStrategySet hα₀ i₁, rowStrictlyDominatedByRow_iff.mp h⟩

/-- Single-column strict domination implies mixed-strategy strict domination for
$\beta \ge 0$. -/
theorem ColStrictlyDominatedByCol.to_mixed {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    {α β : ℝ} (hβ₀ : 0 ≤ β) {j₀ j₁ : Fin n} (h : ColStrictlyDominatedByCol A α j₀ j₁) :
    ColStrictlyDominatedByMixed A α β j₀ (Pi.single j₁ 1) := by
  simpa [complexPayoff_neg_conjTranspose] using
    (RowStrictlyDominatedByRow.to_mixed (A := -Aᴴ) hβ₀
      (by simpa [complexPayoff_neg_conjTranspose] using h))

/-- Single-row strict domination implies single-row weak domination when $n \ge 1$. -/
theorem RowStrictlyDominatedByRow.to_weak {m n : ℕ} [NeZero n]
    {A : Matrix (Fin m) (Fin n) ℂ} {β : ℝ} {i₀ i₁ : Fin m}
    (h : RowStrictlyDominatedByRow A β i₀ i₁) : RowWeaklyDominatedByRow A β i₀ i₁ :=
  let h' := rowStrictlyDominatedByRow_iff.mp h
  rowWeaklyDominatedByRow_iff.mpr ⟨fun j ↦ (h' j).le, ⟨⟨0, pow_pos (NeZero.pos n) 2⟩, h' _⟩⟩

/-- Single-column strict domination implies single-column weak domination when $m \ge 1$. -/
theorem ColStrictlyDominatedByCol.to_weak {m n : ℕ} [NeZero m]
    {A : Matrix (Fin m) (Fin n) ℂ} {α : ℝ} {j₀ j₁ : Fin n}
    (h : ColStrictlyDominatedByCol A α j₀ j₁) : ColWeaklyDominatedByCol A α j₀ j₁ :=
  colWeaklyDominatedByCol_iff_row.mpr
    (RowStrictlyDominatedByRow.to_weak (A := -Aᴴ)
      (by simpa [complexPayoff_neg_conjTranspose] using h))

/-- Pair-row weak domination implies mixed-strategy weak domination for
$\alpha \in (0, \frac{\pi}{2})$. -/
theorem RowWeaklyDominatedByPair.to_mixed {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) {i₀ i₁ i₂ : Fin m} {t : ℝ}
    (h : RowWeaklyDominatedByPair A β i₀ i₁ i₂ t) :
    RowWeaklyDominatedByMixed A α β i₀
      (t • (Pi.single i₁ 1 : Fin m → ℂ) + (1 - t) • (Pi.single i₂ 1 : Fin m → ℂ)) :=
  let ⟨ht₀, ht₁, hle, hlt⟩ := rowWeaklyDominatedByPair_iff.mp h
  rowWeaklyDominatedByMixed_iff.mpr ⟨convex_mixedStrategySet m hα₀ hα₁
    (single_mem_mixedStrategySet hα₀.le i₁) (single_mem_mixedStrategySet hα₀.le i₂)
    ht₀.le (sub_nonneg.mpr ht₁.le) (add_sub_cancel t 1), hle, hlt⟩

/-- Pair-column weak domination implies mixed-strategy weak domination for
$\beta \in (0, \frac{\pi}{2})$. -/
theorem ColWeaklyDominatedByPair.to_mixed {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    {α β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) {j₀ j₁ j₂ : Fin n} {t : ℝ}
    (h : ColWeaklyDominatedByPair A α j₀ j₁ j₂ t) :
    ColWeaklyDominatedByMixed A α β j₀
      (t • (Pi.single j₁ 1 : Fin n → ℂ) + (1 - t) • (Pi.single j₂ 1 : Fin n → ℂ)) := by
  simpa [complexPayoff_neg_conjTranspose] using
    (colWeaklyDominatedByPair_iff_row.mp h).to_mixed hβ₀ hβ₁

/-- Pair-row strict domination implies mixed-strategy strict domination for
$\alpha \in (0, \frac{\pi}{2})$. -/
theorem RowStrictlyDominatedByPair.to_mixed {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) {i₀ i₁ i₂ : Fin m} {t : ℝ}
    (h : RowStrictlyDominatedByPair A β i₀ i₁ i₂ t) :
    RowStrictlyDominatedByMixed A α β i₀
      (t • (Pi.single i₁ 1 : Fin m → ℂ) + (1 - t) • (Pi.single i₂ 1 : Fin m → ℂ)) :=
  let ⟨ht₀, ht₁, hlt⟩ := rowStrictlyDominatedByPair_iff.mp h
  rowStrictlyDominatedByMixed_iff.mpr ⟨convex_mixedStrategySet m hα₀ hα₁
    (single_mem_mixedStrategySet hα₀.le i₁) (single_mem_mixedStrategySet hα₀.le i₂)
    ht₀.le (sub_nonneg.mpr ht₁.le) (add_sub_cancel t 1), hlt⟩

/-- Pair-column strict domination implies mixed-strategy strict domination for
$\beta \in (0, \frac{\pi}{2})$. -/
theorem ColStrictlyDominatedByPair.to_mixed {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    {α β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) {j₀ j₁ j₂ : Fin n} {t : ℝ}
    (h : ColStrictlyDominatedByPair A α j₀ j₁ j₂ t) :
    ColStrictlyDominatedByMixed A α β j₀
      (t • (Pi.single j₁ 1 : Fin n → ℂ) + (1 - t) • (Pi.single j₂ 1 : Fin n → ℂ)) := by
  simpa [complexPayoff_neg_conjTranspose] using
    (RowStrictlyDominatedByPair.to_mixed (A := -Aᴴ) hβ₀ hβ₁
      (by simpa [complexPayoff_neg_conjTranspose] using h))

/-- Pair-row strict domination implies pair-row weak domination when $n \ge 1$. -/
theorem RowStrictlyDominatedByPair.to_weak {m n : ℕ} [NeZero n]
    {A : Matrix (Fin m) (Fin n) ℂ} {β : ℝ} {i₀ i₁ i₂ : Fin m} {t : ℝ}
    (h : RowStrictlyDominatedByPair A β i₀ i₁ i₂ t) :
    RowWeaklyDominatedByPair A β i₀ i₁ i₂ t :=
  let ⟨ht₀, ht₁, hlt⟩ := rowStrictlyDominatedByPair_iff.mp h
  rowWeaklyDominatedByPair_iff.mpr
    ⟨ht₀, ht₁, fun j ↦ (hlt j).le, ⟨⟨0, pow_pos (NeZero.pos n) 2⟩, hlt _⟩⟩

/-- Pair-column strict domination implies pair-column weak domination when $m \ge 1$. -/
theorem ColStrictlyDominatedByPair.to_weak {m n : ℕ} [NeZero m]
    {A : Matrix (Fin m) (Fin n) ℂ} {α : ℝ} {j₀ j₁ j₂ : Fin n} {t : ℝ}
    (h : ColStrictlyDominatedByPair A α j₀ j₁ j₂ t) :
    ColWeaklyDominatedByPair A α j₀ j₁ j₂ t :=
  colWeaklyDominatedByPair_iff_row.mpr
    (RowStrictlyDominatedByPair.to_weak (A := -Aᴴ)
      (by simpa [complexPayoff_neg_conjTranspose] using h))

/-! ### Security-level bounds under domination (Remark 6.7, `main.tex` lines 827–829) -/

/-- Remark 6.7 (row weak domination): if row $i_0$ is weakly dominated by $z \in S^m_\alpha$, then
$\min_j \mathrm{Re}((e^{i_0})^* A d^j) \le \min_j \mathrm{Re}(z^* A d^j) \le \underline{v}$. -/
theorem inf'_le_inf'_and_le_mixedLowerValue_of_rowWeaklyDominatedByMixed {m n : ℕ} [NeZero n]
    {A : Matrix (Fin m) (Fin n) ℂ} {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) {i₀ : Fin m} {z : Fin m → ℂ}
    (hdom : RowWeaklyDominatedByMixed A α β i₀ z) :
    (Finset.univ.inf' Finset.univ_nonempty fun j : Fin (n ^ 2) ↦
        complexPayoff A (Pi.single i₀ 1) (pureStrategyVec β j)) ≤
      (Finset.univ.inf' Finset.univ_nonempty fun j : Fin (n ^ 2) ↦
        complexPayoff A z (pureStrategyVec β j)) ∧
      (Finset.univ.inf' Finset.univ_nonempty fun j : Fin (n ^ 2) ↦
        complexPayoff A z (pureStrategyVec β j)) ≤ mixedLowerValue A α β := by
  obtain ⟨hz, hle, _⟩ := rowWeaklyDominatedByMixed_iff.mp hdom
  exact ⟨Finset.le_inf' Finset.univ_nonempty _ fun j hj ↦ (Finset.inf'_le _ hj).trans (hle j),
    inf'_pureStrategyVec_le_mixedLowerValue A hα₀ hα₁ hβ₀ hβ₁ hz⟩

/-- Remark 6.7 (row strict domination): if row $i_0$ is strictly dominated by $z \in S^m_\alpha$,
then $\min_j \mathrm{Re}((e^{i_0})^* A d^j) < \min_j \mathrm{Re}(z^* A d^j) \le \underline{v}$. -/
theorem inf'_lt_inf'_and_le_mixedLowerValue_of_rowStrictlyDominatedByMixed {m n : ℕ} [NeZero n]
    {A : Matrix (Fin m) (Fin n) ℂ} {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) {i₀ : Fin m} {z : Fin m → ℂ}
    (hdom : RowStrictlyDominatedByMixed A α β i₀ z) :
    (Finset.univ.inf' Finset.univ_nonempty fun j : Fin (n ^ 2) ↦
        complexPayoff A (Pi.single i₀ 1) (pureStrategyVec β j)) <
      (Finset.univ.inf' Finset.univ_nonempty fun j : Fin (n ^ 2) ↦
        complexPayoff A z (pureStrategyVec β j)) ∧
      (Finset.univ.inf' Finset.univ_nonempty fun j : Fin (n ^ 2) ↦
        complexPayoff A z (pureStrategyVec β j)) ≤ mixedLowerValue A α β := by
  obtain ⟨hz, hlt⟩ := rowStrictlyDominatedByMixed_iff.mp hdom
  obtain ⟨j₁, -, hj₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    fun j : Fin (n ^ 2) ↦ complexPayoff A z (pureStrategyVec β j)
  exact ⟨hj₁.symm ▸ (Finset.inf'_le _ (Finset.mem_univ j₁)).trans_lt (hlt j₁),
    inf'_pureStrategyVec_le_mixedLowerValue A hα₀ hα₁ hβ₀ hβ₁ hz⟩

/-- Remark 6.7 (column weak domination): if column $j_0$ is weakly dominated by
$w \in S^n_\beta$, then $\overline{v} \le \max_i \mathrm{Re}((d^i)^* A w) \le$
$\max_i \mathrm{Re}((d^i)^* A e^{j_0})$. -/
theorem mixedUpperValue_le_and_sup'_le_sup'_of_colWeaklyDominatedByMixed {m n : ℕ} [NeZero m]
    {A : Matrix (Fin m) (Fin n) ℂ} {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) {j₀ : Fin n} {w : Fin n → ℂ}
    (hdom : ColWeaklyDominatedByMixed A α β j₀ w) :
    mixedUpperValue A α β ≤
      (Finset.univ.sup' Finset.univ_nonempty fun i : Fin (m ^ 2) ↦
        complexPayoff A (pureStrategyVec α i) w) ∧
      (Finset.univ.sup' Finset.univ_nonempty fun i : Fin (m ^ 2) ↦
        complexPayoff A (pureStrategyVec α i) w) ≤
      (Finset.univ.sup' Finset.univ_nonempty fun i : Fin (m ^ 2) ↦
        complexPayoff A (pureStrategyVec α i) (Pi.single j₀ 1)) := by
  obtain ⟨hw, hle, _⟩ := colWeaklyDominatedByMixed_iff.mp hdom
  exact ⟨mixedUpperValue_le_sup'_pureStrategyVec A hα₀ hα₁ hβ₀ hβ₁ hw,
    Finset.sup'_le Finset.univ_nonempty _ fun i hi ↦ (hle i).trans (Finset.le_sup'
      (fun k : Fin (m ^ 2) ↦ complexPayoff A (pureStrategyVec α k) (Pi.single j₀ 1)) hi)⟩

/-- Remark 6.7 (column strict domination): if column $j_0$ is strictly dominated by
$w \in S^n_\beta$, then
$\overline{v} \le \max_i \mathrm{Re}((d^i)^* A w) < \max_i \mathrm{Re}((d^i)^* A e^{j_0})$. -/
theorem mixedUpperValue_le_and_sup'_lt_sup'_of_colStrictlyDominatedByMixed {m n : ℕ} [NeZero m]
    {A : Matrix (Fin m) (Fin n) ℂ} {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) {j₀ : Fin n} {w : Fin n → ℂ}
    (hdom : ColStrictlyDominatedByMixed A α β j₀ w) :
    mixedUpperValue A α β ≤
      (Finset.univ.sup' Finset.univ_nonempty fun i : Fin (m ^ 2) ↦
        complexPayoff A (pureStrategyVec α i) w) ∧
      (Finset.univ.sup' Finset.univ_nonempty fun i : Fin (m ^ 2) ↦
        complexPayoff A (pureStrategyVec α i) w) <
      (Finset.univ.sup' Finset.univ_nonempty fun i : Fin (m ^ 2) ↦
        complexPayoff A (pureStrategyVec α i) (Pi.single j₀ 1)) := by
  obtain ⟨hw, hlt⟩ := colStrictlyDominatedByMixed_iff.mp hdom
  obtain ⟨i₁, -, hi₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun i : Fin (m ^ 2) ↦ complexPayoff A (pureStrategyVec α i) w
  exact ⟨mixedUpperValue_le_sup'_pureStrategyVec A hα₀ hα₁ hβ₀ hβ₁ hw,
    hi₁.symm ▸ (hlt i₁).trans_le (Finset.le_sup' (fun k : Fin (m ^ 2) ↦
      complexPayoff A (pureStrategyVec α k) (Pi.single j₀ 1)) (Finset.mem_univ i₁))⟩

/-! ### Convex-hull extension lemmas (Lemmas 6.8 & 6.10, `main.tex` lines 832–843, 901–904) -/

private theorem complexPayoff_le_right_of_forall_pure {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) {z₁ z₂ : Fin m → ℂ}
    (h : ∀ j : Fin (n ^ 2),
      complexPayoff A z₁ (pureStrategyVec β j) ≤ complexPayoff A z₂ (pureStrategyVec β j)) :
    ∀ w ∈ mixedStrategySet n β, complexPayoff A z₁ w ≤ complexPayoff A z₂ w := by
  intro w hw; rw [mixedStrategySet_eq_convexHull_range_pureStrategyVec n hβ₀ hβ₁] at hw
  refine convexHull_min (s := Set.range (pureStrategyVec (m := n) β))
    (t := {w | complexPayoff A z₁ w ≤ complexPayoff A z₂ w}) (by rintro _ ⟨j, rfl⟩; exact h j)
    (fun w₁ hw₁ w₂ hw₂ a b ha hb _ ↦ ?_) hw
  change complexPayoff A z₁ (a • w₁ + b • w₂) ≤ complexPayoff A z₂ (a • w₁ + b • w₂)
  simp only [complexPayoff_add_right, complexPayoff_smul_right]
  exact add_le_add (mul_le_mul_of_nonneg_left hw₁ ha) (mul_le_mul_of_nonneg_left hw₂ hb)

private theorem complexPayoff_le_left_of_forall_pure {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) {w₁ w₂ : Fin n → ℂ}
    (h : ∀ i : Fin (m ^ 2),
      complexPayoff A (pureStrategyVec α i) w₁ ≤ complexPayoff A (pureStrategyVec α i) w₂) :
    ∀ z ∈ mixedStrategySet m α, complexPayoff A z w₁ ≤ complexPayoff A z w₂ := fun z hz ↦ by
  simpa [complexPayoff_neg_conjTranspose] using complexPayoff_le_right_of_forall_pure (A := -Aᴴ)
    hα₀ hα₁ (fun i ↦ by simpa [complexPayoff_neg_conjTranspose] using h i) z hz

private theorem complexPayoff_lt_right_of_forall_pure {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) {z₁ z₂ : Fin m → ℂ}
    (h : ∀ j : Fin (n ^ 2),
      complexPayoff A z₁ (pureStrategyVec β j) < complexPayoff A z₂ (pureStrategyVec β j)) :
    ∀ w ∈ mixedStrategySet n β, complexPayoff A z₁ w < complexPayoff A z₂ w := by
  intro w hw; rw [mixedStrategySet_eq_convexHull_range_pureStrategyVec n hβ₀ hβ₁] at hw
  refine convexHull_min (s := Set.range (pureStrategyVec (m := n) β))
    (t := {w | complexPayoff A z₁ w < complexPayoff A z₂ w}) (by rintro _ ⟨j, rfl⟩; exact h j)
    (fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ ?_) hw
  change complexPayoff A z₁ (a • w₁ + b • w₂) < complexPayoff A z₂ (a • w₁ + b • w₂)
  simp only [complexPayoff_add_right, complexPayoff_smul_right]
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    simpa [hb1] using hw₂
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hw₁ ha_pos)
      (mul_le_mul_of_nonneg_left hw₂.le hb)

/-- Lemma 6.8: row dominance against $T^n_\beta$ extends to all mixed
strategies $w \in S^n_\beta$. -/
theorem complexPayoff_single_le_of_forall_pureStrategyVec {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℂ} {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2)
    {i₀ i₁ : Fin m}
    (h : ∀ j : Fin (n ^ 2),
      complexPayoff A (Pi.single i₀ 1) (pureStrategyVec β j) ≤
        complexPayoff A (Pi.single i₁ 1) (pureStrategyVec β j)) :
    ∀ w ∈ mixedStrategySet n β,
      complexPayoff A (Pi.single i₀ 1) w ≤ complexPayoff A (Pi.single i₁ 1) w :=
  complexPayoff_le_right_of_forall_pure hβ₀ hβ₁ h

/-- Column counterpart of Lemma 6.8: column dominance against $T^m_\alpha$
extends to all mixed strategies $z \in S^m_\alpha$. -/
theorem complexPayoff_single_col_le_of_forall_pureStrategyVec {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℂ} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    {j₀ j₁ : Fin n}
    (h : ∀ i : Fin (m ^ 2),
      complexPayoff A (pureStrategyVec α i) (Pi.single j₁ 1) ≤
        complexPayoff A (pureStrategyVec α i) (Pi.single j₀ 1)) :
    ∀ z ∈ mixedStrategySet m α,
      complexPayoff A z (Pi.single j₁ 1) ≤ complexPayoff A z (Pi.single j₀ 1) :=
  complexPayoff_le_left_of_forall_pure hα₀ hα₁ h

/-- Lemma 6.10: pair-row dominance against $T^n_\beta$ extends to all mixed
strategies $w \in S^n_\beta$. -/
theorem complexPayoff_pair_le_of_forall_pureStrategyVec {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℂ} {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2)
    {i₀ i₁ i₂ : Fin m} {t : ℝ}
    (h : ∀ j : Fin (n ^ 2),
      complexPayoff A (Pi.single i₀ 1) (pureStrategyVec β j) ≤
        complexPayoff A
          (t • (Pi.single i₁ 1 : Fin m → ℂ) + (1 - t) • (Pi.single i₂ 1 : Fin m → ℂ))
          (pureStrategyVec β j)) :
    ∀ w ∈ mixedStrategySet n β,
      complexPayoff A (Pi.single i₀ 1) w ≤
        complexPayoff A
          (t • (Pi.single i₁ 1 : Fin m → ℂ) + (1 - t) • (Pi.single i₂ 1 : Fin m → ℂ)) w :=
  complexPayoff_le_right_of_forall_pure hβ₀ hβ₁ h

/-- Column counterpart of Lemma 6.10: pair-column dominance against
$T^m_\alpha$ extends to all mixed strategies $z \in S^m_\alpha$. -/
theorem complexPayoff_pair_col_le_of_forall_pureStrategyVec {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℂ} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    {j₀ j₁ j₂ : Fin n} {t : ℝ}
    (h : ∀ i : Fin (m ^ 2),
      complexPayoff A (pureStrategyVec α i)
        (t • (Pi.single j₁ 1 : Fin n → ℂ) + (1 - t) • (Pi.single j₂ 1 : Fin n → ℂ)) ≤
        complexPayoff A (pureStrategyVec α i) (Pi.single j₀ 1)) :
    ∀ z ∈ mixedStrategySet m α,
      complexPayoff A z
        (t • (Pi.single j₁ 1 : Fin n → ℂ) + (1 - t) • (Pi.single j₂ 1 : Fin n → ℂ)) ≤
        complexPayoff A z (Pi.single j₀ 1) :=
  complexPayoff_le_left_of_forall_pure hα₀ hα₁ h

/-! ### Row and column elimination theorems (Theorems 6.9 & 6.11, `main.tex` lines 844–972) -/

private theorem insertNth_mem_mixedStrategySet {m : ℕ} {α : ℝ} (hα₀ : 0 ≤ α)
    {z₀ : Fin m → ℂ} (hz₀ : z₀ ∈ mixedStrategySet m α) (i₀ : Fin (m + 1)) :
    i₀.insertNth 0 z₀ ∈ mixedStrategySet (m + 1) α := by
  rw [mem_mixedStrategySet_iff] at hz₀ ⊢
  refine ⟨fun i ↦ ?_, ?_⟩
  · by_cases hi : i = i₀
    · subst hi; simp [hα₀]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi; simpa using hz₀.1 k
  · rw [Fin.sum_univ_succAbove _ i₀, Fin.insertNth_apply_same, zero_add]
    simpa [Fin.insertNth_apply_succAbove] using hz₀.2

private theorem complexPayoff_eliminateRow_insertNth {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin n) ℂ) (i₀ : Fin (m + 1)) (z' : Fin m → ℂ)
    (w : Fin n → ℂ) :
    complexPayoff (eliminateRow A i₀) z' w = complexPayoff A (i₀.insertNth 0 z') w := by
  let z'' : Fin (m + 1) → ℂ := i₀.insertNth 0 z'
  simp only [complexPayoff_def]; congr 1
  change star z' ⬝ᵥ (eliminateRow A i₀ *ᵥ w) = star z'' ⬝ᵥ (A *ᵥ w)
  rw [dotProduct, dotProduct, Fin.sum_univ_succAbove (fun i ↦ star z'' i * (A *ᵥ w) i) i₀]
  have hz0 : z'' i₀ = 0 := by simp [z'']
  rw [Pi.star_apply, hz0, star_zero, zero_mul, zero_add]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [z'', Matrix.mulVec, dotProduct, eliminateRow_apply]

private theorem dotProduct_single_mul_left {m : ℕ} (k : Fin m) (c : ℂ) (v : Fin m → ℂ) :
    star (Pi.single k c) ⬝ᵥ v = conj c * v k := by
  classical
  rw [dotProduct, Finset.sum_eq_single k (fun x _ hxk ↦ by simp [Pi.single_eq_of_ne hxk])
    fun hk ↦ False.elim (hk (Finset.mem_univ k))]; simp

private theorem complexPayoff_eliminateRow_pairLift_sub {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin n) ℂ) (i₀ : Fin (m + 1)) {k₁ k₂ : Fin m} {t : ℝ}
    (z : Fin (m + 1) → ℂ) (w₀ : Fin n → ℂ) :
    complexPayoff (eliminateRow A i₀)
        ((fun k ↦ z (i₀.succAbove k)) + Pi.single k₁ (t • z i₀) +
          Pi.single k₂ ((1 - t) • z i₀)) w₀ -
      complexPayoff A z w₀ =
      (z i₀).re *
        (complexPayoff A
            (t • (Pi.single (i₀.succAbove k₁) 1 : Fin (m + 1) → ℂ) +
              (1 - t) • (Pi.single (i₀.succAbove k₂) 1 : Fin (m + 1) → ℂ)) w₀ -
          complexPayoff A (Pi.single i₀ 1) w₀) +
      (z i₀).im *
        (t * (star (Pi.single (i₀.succAbove k₁) (1 : ℂ)) ⬝ᵥ (A *ᵥ w₀)).im +
          (1 - t) * (star (Pi.single (i₀.succAbove k₂) (1 : ℂ)) ⬝ᵥ (A *ᵥ w₀)).im -
          (star (Pi.single i₀ (1 : ℂ)) ⬝ᵥ (A *ᵥ w₀)).im) := by
  set v : Fin (m + 1) → ℂ := A *ᵥ w₀
  have hv_elim : (eliminateRow A i₀) *ᵥ w₀ = fun k ↦ v (i₀.succAbove k) := by
    ext k; simp [v, Matrix.mulVec, dotProduct, eliminateRow_apply]
  have hsum_z : star z ⬝ᵥ v =
      conj (z i₀) * v i₀ + ∑ k : Fin m, conj (z (i₀.succAbove k)) * v (i₀.succAbove k) := by
    rw [dotProduct, Fin.sum_univ_succAbove _ i₀]; rfl
  have hsum_lift :
      star ((fun k ↦ z (i₀.succAbove k)) + Pi.single k₁ (t • z i₀) +
          Pi.single k₂ ((1 - t) • z i₀)) ⬝ᵥ ((eliminateRow A i₀) *ᵥ w₀) =
        (∑ k : Fin m, conj (z (i₀.succAbove k)) * v (i₀.succAbove k)) +
          conj (t • z i₀) * v (i₀.succAbove k₁) +
          conj ((1 - t) • z i₀) * v (i₀.succAbove k₂) := by
    rw [hv_elim, star_add, star_add, add_dotProduct, add_dotProduct,
      dotProduct_single_mul_left, dotProduct_single_mul_left]; rfl
  rw [complexPayoff_def, complexPayoff_def, hsum_lift, hsum_z, complexPayoff_add_left,
    complexPayoff_smul_left, complexPayoff_smul_left, complexPayoff_def, complexPayoff_def,
    complexPayoff_def, dotProduct_single_left, dotProduct_single_left, dotProduct_single_left]
  simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.real_smul,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im]; ring

private theorem pairLift_mem_mixedStrategySet {m : ℕ} {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < Real.pi / 2) (i₀ : Fin (m + 1)) (k₁ k₂ : Fin m) {t : ℝ} (ht₀ : 0 ≤ t)
    (ht₁ : t ≤ 1) {z : Fin (m + 1) → ℂ} (hz : z ∈ mixedStrategySet (m + 1) α) :
    (fun k ↦ z (i₀.succAbove k)) + Pi.single k₁ (t • z i₀) +
        Pi.single k₂ ((1 - t) • z i₀) ∈ mixedStrategySet m α := by
  rw [mem_mixedStrategySet_iff] at hz ⊢
  refine ⟨fun k ↦ abs_arg_add_le hα₀ hα₁ (abs_arg_add_le hα₀ hα₁ (hz.1 (i₀.succAbove k)) ?_) ?_,
    ?_⟩
  · by_cases hk : k = k₁
    · subst hk; simpa using abs_arg_smul_le hα₀.le ht₀ (hz.1 i₀)
    · simp [Pi.single_eq_of_ne hk, hα₀.le]
  · by_cases hk : k = k₂
    · subst hk; simpa using abs_arg_smul_le hα₀.le (sub_nonneg.mpr ht₁) (hz.1 i₀)
    · simp [Pi.single_eq_of_ne hk, hα₀.le]
  · simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
      ↓reduceIte]
    have hsum : (∑ k : Fin m, z (i₀.succAbove k)) + z i₀ = 1 := by
      rw [add_comm, ← Fin.sum_univ_succAbove z i₀]; exact hz.2
    have hsmul : t • z i₀ + (1 - t) • z i₀ = z i₀ := by
      rw [← add_smul, add_sub_cancel, one_smul]
    rw [add_assoc, hsmul, hsum]

private theorem isComplexNashEquilibrium_insertNth_of_pairLift {m n : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin n) ℂ} {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) {i₀ i₁ i₂ : Fin (m + 1)} {t : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (h₁ : i₁ ≠ i₀) (h₂ : i₂ ≠ i₀)
    {z₀ : Fin m → ℂ} {w₀ : Fin n → ℂ}
    (heq : IsComplexNashEquilibrium (eliminateRow A i₀) α β z₀ w₀)
    (hpay : complexPayoff A (Pi.single i₀ 1) w₀ ≤
      complexPayoff A
        (t • (Pi.single i₁ 1 : Fin (m + 1) → ℂ) +
          (1 - t) • (Pi.single i₂ 1 : Fin (m + 1) → ℂ)) w₀)
    (helim : (star (Pi.single i₀ (1 : ℂ)) ⬝ᵥ (A *ᵥ w₀)).im =
      t * (star (Pi.single i₁ (1 : ℂ)) ⬝ᵥ (A *ᵥ w₀)).im +
        (1 - t) * (star (Pi.single i₂ (1 : ℂ)) ⬝ᵥ (A *ᵥ w₀)).im) :
    IsComplexNashEquilibrium A α β (i₀.insertNth 0 z₀) w₀ ∧
      gameValue (eliminateRow A i₀) α β = gameValue A α β := by
  obtain ⟨hz₀, hw₀, hs⟩ := isComplexNashEquilibrium_iff.mp heq
  obtain ⟨k₁, hk₁⟩ := Fin.exists_succAbove_eq h₁
  obtain ⟨k₂, hk₂⟩ := Fin.exists_succAbove_eq h₂
  have hnash : IsComplexNashEquilibrium A α β (i₀.insertNth 0 z₀) w₀ := by
    rw [isComplexNashEquilibrium_iff]
    refine ⟨insertNth_mem_mixedStrategySet hα₀.le hz₀ i₀, hw₀, fun z hz w hw ↦ ⟨?_, ?_⟩⟩
    · let zHat := (fun k ↦ z (i₀.succAbove k)) + Pi.single k₁ (t • z i₀) +
        Pi.single k₂ ((1 - t) • z i₀)
      have hzHat := pairLift_mem_mixedStrategySet hα₀ hα₁ i₀ k₁ k₂ ht₀ ht₁ hz
      have hdiff := complexPayoff_eliminateRow_pairLift_sub A i₀ (k₁ := k₁) (k₂ := k₂) (t := t)
        z w₀
      have hprod := mul_nonneg (re_nonneg_of_abs_arg_le hα₁ ((mem_mixedStrategySet_iff.mp hz).1 i₀))
        (sub_nonneg.mpr hpay)
      rw [hk₁, hk₂, ← helim, sub_self, mul_zero, add_zero] at hdiff
      have hle : complexPayoff A z w₀ ≤ complexPayoff (eliminateRow A i₀) zHat w₀ := by linarith
      exact hle.trans
        ((hs zHat hzHat w₀ hw₀).1.trans_eq (complexPayoff_eliminateRow_insertNth A i₀ z₀ w₀))
    · exact (complexPayoff_eliminateRow_insertNth A i₀ z₀ w₀).symm.trans_le
        ((hs z₀ hz₀ w hw).2.trans_eq (complexPayoff_eliminateRow_insertNth A i₀ z₀ w))
  exact ⟨hnash,
    (gameValue_eq_complexPayoff_of_isComplexNashEquilibrium hα₀ hα₁ hβ₀ hβ₁ heq).trans
      ((complexPayoff_eliminateRow_insertNth A i₀ z₀ w₀).trans
        (gameValue_eq_complexPayoff_of_isComplexNashEquilibrium hα₀ hα₁ hβ₀ hβ₁ hnash).symm)⟩

private theorem neZero_of_mem_mixedStrategySet {m : ℕ} {α : ℝ} {z : Fin m → ℂ}
    (hz : z ∈ mixedStrategySet m α) : NeZero m :=
  ⟨by rintro rfl; simpa using (mem_mixedStrategySet_iff.mp hz).2⟩

private theorem ne_of_rowWeaklyDominatedByRow {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    {β : ℝ} {i₀ i₁ : Fin m} (hdom : RowWeaklyDominatedByRow A β i₀ i₁) : i₀ ≠ i₁ := by
  rintro rfl; obtain ⟨_, ⟨j₀, hj₀⟩⟩ := rowWeaklyDominatedByRow_iff.mp hdom; exact lt_irrefl _ hj₀

/-- Theorem 6.9 (row weak domination, `main.tex` lines 844–897): eliminating a weakly dominated
row $i_0$ satisfying the condition of elimination preserves complex Nash equilibria and the game
value $v_{A'} = v_A$. -/
theorem isComplexNashEquilibrium_insertNth_of_rowWeaklyDominatedByRow {m n : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin n) ℂ} {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) {i₀ i₁ : Fin (m + 1)}
    (hdom : RowWeaklyDominatedByRow A β i₀ i₁) {z₀ : Fin m → ℂ} {w₀ : Fin n → ℂ}
    (heq : IsComplexNashEquilibrium (eliminateRow A i₀) α β z₀ w₀)
    (helim : (star (Pi.single i₀ (1 : ℂ)) ⬝ᵥ (A *ᵥ w₀)).im =
      (star (Pi.single i₁ (1 : ℂ)) ⬝ᵥ (A *ᵥ w₀)).im) :
    IsComplexNashEquilibrium A α β (i₀.insertNth 0 z₀) w₀ ∧
      gameValue (eliminateRow A i₀) α β = gameValue A α β := by
  obtain ⟨_, hw₀, _⟩ := isComplexNashEquilibrium_iff.mp heq
  have hne := (ne_of_rowWeaklyDominatedByRow hdom).symm
  have hpay := complexPayoff_single_le_of_forall_pureStrategyVec hβ₀ hβ₁
    (rowWeaklyDominatedByRow_iff.mp hdom).1 w₀ hw₀
  exact isComplexNashEquilibrium_insertNth_of_pairLift hα₀ hα₁ hβ₀ hβ₁ zero_le_one le_rfl
    hne hne heq (by simpa using hpay) (by simp only [one_mul, sub_self, zero_mul, add_zero, helim])

/-- Theorem 6.9 (row strict domination, `main.tex` line 898): eliminating a strictly dominated
row $i_0$ satisfying the condition of elimination preserves complex Nash equilibria and the game
value. -/
theorem isComplexNashEquilibrium_insertNth_of_rowStrictlyDominatedByRow {m n : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin n) ℂ} {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) {i₀ i₁ : Fin (m + 1)}
    (hdom : RowStrictlyDominatedByRow A β i₀ i₁) {z₀ : Fin m → ℂ} {w₀ : Fin n → ℂ}
    (heq : IsComplexNashEquilibrium (eliminateRow A i₀) α β z₀ w₀)
    (helim : (star (Pi.single i₀ (1 : ℂ)) ⬝ᵥ (A *ᵥ w₀)).im =
      (star (Pi.single i₁ (1 : ℂ)) ⬝ᵥ (A *ᵥ w₀)).im) :
    IsComplexNashEquilibrium A α β (i₀.insertNth 0 z₀) w₀ ∧
      gameValue (eliminateRow A i₀) α β = gameValue A α β :=
  have : NeZero n := neZero_of_mem_mixedStrategySet (isComplexNashEquilibrium_iff.mp heq).2.1
  isComplexNashEquilibrium_insertNth_of_rowWeaklyDominatedByRow hα₀ hα₁ hβ₀ hβ₁ hdom.to_weak heq
    helim

/-- Strict payoff improvement for Theorem 6.9 (`main.tex` line 898): when row $i_0$ is strictly
dominated by row $i_1$, every strategy $z \in S^{m+1}_\alpha$ placing nonzero weight on $i_0$
receives strictly lower payoff against $w^0$ than the lifted equilibrium strategy. -/
theorem complexPayoff_lt_insertNth_of_rowStrictlyDominatedByRow {m n : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin n) ℂ} {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) {i₀ i₁ : Fin (m + 1)}
    (hdom : RowStrictlyDominatedByRow A β i₀ i₁) {z₀ : Fin m → ℂ} {w₀ : Fin n → ℂ}
    (heq : IsComplexNashEquilibrium (eliminateRow A i₀) α β z₀ w₀)
    (helim : (star (Pi.single i₀ (1 : ℂ)) ⬝ᵥ (A *ᵥ w₀)).im =
      (star (Pi.single i₁ (1 : ℂ)) ⬝ᵥ (A *ᵥ w₀)).im)
    {z : Fin (m + 1) → ℂ} (hz : z ∈ mixedStrategySet (m + 1) α) (hz₀ : z i₀ ≠ 0) :
    complexPayoff A z w₀ < complexPayoff A (i₀.insertNth 0 z₀) w₀ := by
  obtain ⟨_, hw₀, hs⟩ := isComplexNashEquilibrium_iff.mp heq
  have hpay := complexPayoff_lt_right_of_forall_pure hβ₀ hβ₁
    (rowStrictlyDominatedByRow_iff.mp hdom) w₀ hw₀
  have hne : i₁ ≠ i₀ := by rintro rfl; exact lt_irrefl _ hpay
  obtain ⟨k₁, hk₁⟩ := Fin.exists_succAbove_eq hne
  let zHat : Fin m → ℂ := (fun k ↦ z (i₀.succAbove k)) + Pi.single k₁ ((1 : ℝ) • z i₀) +
    Pi.single k₁ ((1 - 1 : ℝ) • z i₀)
  have hzHat := pairLift_mem_mixedStrategySet hα₀ hα₁ i₀ k₁ k₁ zero_le_one le_rfl hz
  have hdiff := complexPayoff_eliminateRow_pairLift_sub A i₀ (k₁ := k₁) (k₂ := k₁) (t := 1) z w₀
  have hprod := mul_pos (re_pos_of_ne_zero_of_abs_arg_le hα₁ hz₀
    ((mem_mixedStrategySet_iff.mp hz).1 i₀)) (sub_pos.mpr hpay)
  simp only [hk₁, one_smul, sub_self, zero_smul, one_mul, zero_mul, add_zero] at hdiff
  rw [← helim, sub_self, mul_zero, add_zero] at hdiff
  have hlt : complexPayoff A z w₀ < complexPayoff (eliminateRow A i₀) zHat w₀ := by
    change _ < complexPayoff (eliminateRow A i₀)
      ((fun k ↦ z (i₀.succAbove k)) + Pi.single k₁ ((1 : ℝ) • z i₀) +
        Pi.single k₁ ((1 - 1 : ℝ) • z i₀)) w₀
    simp only [one_smul, sub_self, zero_smul]; linarith
  exact hlt.trans_le ((hs zHat hzHat w₀ hw₀).1.trans_eq
    (complexPayoff_eliminateRow_insertNth A i₀ z₀ w₀))

private theorem isComplexNashEquilibrium_insertNth_col_of_row {m n : ℕ}
    {A : Matrix (Fin m) (Fin (n + 1)) ℂ} {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) (j₀ : Fin (n + 1)) {z₀ : Fin m → ℂ} {w₀ : Fin n → ℂ}
    (heq : IsComplexNashEquilibrium (eliminateCol A j₀) α β z₀ w₀)
    (hrow : IsComplexNashEquilibrium (eliminateRow (-Aᴴ) j₀) β α w₀ z₀ →
      IsComplexNashEquilibrium (-Aᴴ) β α (j₀.insertNth 0 w₀) z₀ ∧
        gameValue (eliminateRow (-Aᴴ) j₀) β α = gameValue (-Aᴴ) β α) :
    IsComplexNashEquilibrium A α β z₀ (j₀.insertNth 0 w₀) ∧
      gameValue (eliminateCol A j₀) α β = gameValue A α β := by
  have heq' : IsComplexNashEquilibrium (eliminateRow (-Aᴴ) j₀) β α w₀ z₀ := by
    rw [eliminateRow_neg_conjTranspose, isComplexNashEquilibrium_neg_conjTranspose_iff]; exact heq
  obtain ⟨hnash, _⟩ := hrow heq'
  rw [isComplexNashEquilibrium_neg_conjTranspose_iff] at hnash
  have hval : complexPayoff (eliminateCol A j₀) z₀ w₀ =
      complexPayoff A z₀ (j₀.insertNth 0 w₀) := by
    have h1 := complexPayoff_eliminateRow_insertNth (-Aᴴ) j₀ w₀ z₀
    rw [eliminateRow_neg_conjTranspose, complexPayoff_neg_conjTranspose,
      complexPayoff_neg_conjTranspose] at h1
    exact neg_inj.mp h1
  exact ⟨hnash,
    (gameValue_eq_complexPayoff_of_isComplexNashEquilibrium hα₀ hα₁ hβ₀ hβ₁ heq).trans
      (hval.trans
        (gameValue_eq_complexPayoff_of_isComplexNashEquilibrium hα₀ hα₁ hβ₀ hβ₁ hnash).symm)⟩

/-- Theorem 6.9 (column weak domination, `main.tex` line 898): eliminating a weakly dominated
column $j_0$ satisfying the condition of elimination preserves complex Nash equilibria and the
game value. -/
theorem isComplexNashEquilibrium_insertNth_of_colWeaklyDominatedByCol {m n : ℕ}
    {A : Matrix (Fin m) (Fin (n + 1)) ℂ} {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) {j₀ j₁ : Fin (n + 1)}
    (hdom : ColWeaklyDominatedByCol A α j₀ j₁) {z₀ : Fin m → ℂ} {w₀ : Fin n → ℂ}
    (heq : IsComplexNashEquilibrium (eliminateCol A j₀) α β z₀ w₀)
    (helim : (star z₀ ⬝ᵥ (A *ᵥ Pi.single j₀ 1)).im =
      (star z₀ ⬝ᵥ (A *ᵥ Pi.single j₁ 1)).im) :
    IsComplexNashEquilibrium A α β z₀ (j₀.insertNth 0 w₀) ∧
      gameValue (eliminateCol A j₀) α β = gameValue A α β :=
  isComplexNashEquilibrium_insertNth_col_of_row hα₀ hα₁ hβ₀ hβ₁ j₀ heq fun heq' ↦
    isComplexNashEquilibrium_insertNth_of_rowWeaklyDominatedByRow hβ₀ hβ₁ hα₀ hα₁
      (colWeaklyDominatedByCol_iff_row.mp hdom) heq'
      (by simpa only [im_dotProduct_single_neg_conjTranspose] using helim)

/-- Theorem 6.9 (column strict domination, `main.tex` line 898): eliminating a strictly dominated
column $j_0$ satisfying the condition of elimination preserves complex Nash equilibria and the
game value. -/
theorem isComplexNashEquilibrium_insertNth_of_colStrictlyDominatedByCol {m n : ℕ}
    {A : Matrix (Fin m) (Fin (n + 1)) ℂ} {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) {j₀ j₁ : Fin (n + 1)}
    (hdom : ColStrictlyDominatedByCol A α j₀ j₁) {z₀ : Fin m → ℂ} {w₀ : Fin n → ℂ}
    (heq : IsComplexNashEquilibrium (eliminateCol A j₀) α β z₀ w₀)
    (helim : (star z₀ ⬝ᵥ (A *ᵥ Pi.single j₀ 1)).im =
      (star z₀ ⬝ᵥ (A *ᵥ Pi.single j₁ 1)).im) :
    IsComplexNashEquilibrium A α β z₀ (j₀.insertNth 0 w₀) ∧
      gameValue (eliminateCol A j₀) α β = gameValue A α β :=
  have : NeZero m := neZero_of_mem_mixedStrategySet (isComplexNashEquilibrium_iff.mp heq).1
  isComplexNashEquilibrium_insertNth_of_colWeaklyDominatedByCol hα₀ hα₁ hβ₀ hβ₁ hdom.to_weak heq
    helim

private theorem rowWeaklyDominatedByRow_of_pair_self {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℂ} {β : ℝ} {i₀ i₁ : Fin m} {c : ℝ} (hc : 0 < c)
    (hle : ∀ j : Fin (n ^ 2), complexPayoff A (Pi.single i₀ 1) (pureStrategyVec β j) ≤
      complexPayoff A
        (c • (Pi.single i₁ 1 : Fin m → ℂ) + (1 - c) • (Pi.single i₀ 1 : Fin m → ℂ))
        (pureStrategyVec β j))
    {j₀ : Fin (n ^ 2)} (hj₀ : complexPayoff A (Pi.single i₀ 1) (pureStrategyVec β j₀) <
      complexPayoff A
        (c • (Pi.single i₁ 1 : Fin m → ℂ) + (1 - c) • (Pi.single i₀ 1 : Fin m → ℂ))
        (pureStrategyVec β j₀)) : RowWeaklyDominatedByRow A β i₀ i₁ := by
  refine rowWeaklyDominatedByRow_iff.mpr ⟨fun j ↦ ?_, ⟨j₀, ?_⟩⟩
  · have hj := hle j
    rw [complexPayoff_add_left, complexPayoff_smul_left, complexPayoff_smul_left] at hj
    exact le_of_mul_le_mul_left (by linarith) hc
  · rw [complexPayoff_add_left, complexPayoff_smul_left, complexPayoff_smul_left] at hj₀
    exact lt_of_mul_lt_mul_left (by linarith) hc.le

/-- Theorem 6.11 (pair-row weak domination, `main.tex` lines 905–967): eliminating a row $i_0$
weakly dominated by a convex combination of rows $i_1, i_2$ under the condition of elimination
preserves complex Nash equilibria and the game value $v_{A'} = v_A$. -/
theorem isComplexNashEquilibrium_insertNth_of_rowWeaklyDominatedByPair {m n : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin n) ℂ} {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) {i₀ i₁ i₂ : Fin (m + 1)} {t : ℝ}
    (hdom : RowWeaklyDominatedByPair A β i₀ i₁ i₂ t) {z₀ : Fin m → ℂ} {w₀ : Fin n → ℂ}
    (heq : IsComplexNashEquilibrium (eliminateRow A i₀) α β z₀ w₀)
    (helim : (star (Pi.single i₀ (1 : ℂ)) ⬝ᵥ (A *ᵥ w₀)).im =
      t * (star (Pi.single i₁ (1 : ℂ)) ⬝ᵥ (A *ᵥ w₀)).im +
        (1 - t) * (star (Pi.single i₂ (1 : ℂ)) ⬝ᵥ (A *ᵥ w₀)).im) :
    IsComplexNashEquilibrium A α β (i₀.insertNth 0 z₀) w₀ ∧
      gameValue (eliminateRow A i₀) α β = gameValue A α β := by
  by_cases h₁ : i₁ = i₀
  · by_cases h₂ : i₂ = i₀
    · rw [h₁, h₂] at hdom; obtain ⟨_, _, _, j₀, hj₀⟩ := rowWeaklyDominatedByPair_iff.mp hdom
      have hself : t • (Pi.single i₀ 1 : Fin (m + 1) → ℂ) +
          (1 - t) • (Pi.single i₀ 1 : Fin (m + 1) → ℂ) = Pi.single i₀ 1 := by
        rw [← add_smul, add_sub_cancel, one_smul]
      rw [hself] at hj₀; exact False.elim (lt_irrefl _ hj₀)
    · rw [h₁] at hdom helim; obtain ⟨_, ht₁, hle, _, hj₀⟩ := rowWeaklyDominatedByPair_iff.mp hdom
      have hrow := rowWeaklyDominatedByRow_of_pair_self (sub_pos.mpr ht₁)
        (fun j ↦ by simpa [add_comm, sub_sub_cancel] using hle j)
        (by simpa [add_comm, sub_sub_cancel] using hj₀)
      exact isComplexNashEquilibrium_insertNth_of_rowWeaklyDominatedByRow hα₀ hα₁ hβ₀ hβ₁ hrow heq
        (mul_left_cancel₀ (sub_ne_zero.mpr ht₁.ne') (by linarith))
  · by_cases h₂ : i₂ = i₀
    · rw [h₂] at hdom helim; obtain ⟨ht₀, _, hle, _, hj₀⟩ := rowWeaklyDominatedByPair_iff.mp hdom
      exact isComplexNashEquilibrium_insertNth_of_rowWeaklyDominatedByRow hα₀ hα₁ hβ₀ hβ₁
        (rowWeaklyDominatedByRow_of_pair_self ht₀ hle hj₀) heq
        (mul_left_cancel₀ ht₀.ne' (by linarith))
    · obtain ⟨_, hw₀, _⟩ := isComplexNashEquilibrium_iff.mp heq
      obtain ⟨ht₀, ht₁, hle, _⟩ := rowWeaklyDominatedByPair_iff.mp hdom
      exact isComplexNashEquilibrium_insertNth_of_pairLift hα₀ hα₁ hβ₀ hβ₁ ht₀.le ht₁.le
        h₁ h₂ heq (complexPayoff_pair_le_of_forall_pureStrategyVec hβ₀ hβ₁ hle w₀ hw₀) helim

/-- Theorem 6.11 (pair-row strict domination, `main.tex` line 968): eliminating a row $i_0$
strictly dominated by a convex combination of rows $i_1, i_2$ under the condition of elimination
preserves complex Nash equilibria and the game value. -/
theorem isComplexNashEquilibrium_insertNth_of_rowStrictlyDominatedByPair {m n : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin n) ℂ} {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) {i₀ i₁ i₂ : Fin (m + 1)} {t : ℝ}
    (hdom : RowStrictlyDominatedByPair A β i₀ i₁ i₂ t) {z₀ : Fin m → ℂ} {w₀ : Fin n → ℂ}
    (heq : IsComplexNashEquilibrium (eliminateRow A i₀) α β z₀ w₀)
    (helim : (star (Pi.single i₀ (1 : ℂ)) ⬝ᵥ (A *ᵥ w₀)).im =
      t * (star (Pi.single i₁ (1 : ℂ)) ⬝ᵥ (A *ᵥ w₀)).im +
        (1 - t) * (star (Pi.single i₂ (1 : ℂ)) ⬝ᵥ (A *ᵥ w₀)).im) :
    IsComplexNashEquilibrium A α β (i₀.insertNth 0 z₀) w₀ ∧
      gameValue (eliminateRow A i₀) α β = gameValue A α β :=
  have : NeZero n := neZero_of_mem_mixedStrategySet (isComplexNashEquilibrium_iff.mp heq).2.1
  isComplexNashEquilibrium_insertNth_of_rowWeaklyDominatedByPair hα₀ hα₁ hβ₀ hβ₁ hdom.to_weak heq
    helim

/-- Theorem 6.11 (pair-column weak domination, `main.tex` line 968): eliminating a column $j_0$
weakly dominated by a convex combination of columns $j_1, j_2$ under the condition of elimination
preserves complex Nash equilibria and the game value. -/
theorem isComplexNashEquilibrium_insertNth_of_colWeaklyDominatedByPair {m n : ℕ}
    {A : Matrix (Fin m) (Fin (n + 1)) ℂ} {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) {j₀ j₁ j₂ : Fin (n + 1)} {t : ℝ}
    (hdom : ColWeaklyDominatedByPair A α j₀ j₁ j₂ t) {z₀ : Fin m → ℂ} {w₀ : Fin n → ℂ}
    (heq : IsComplexNashEquilibrium (eliminateCol A j₀) α β z₀ w₀)
    (helim : (star z₀ ⬝ᵥ (A *ᵥ Pi.single j₀ 1)).im =
      t * (star z₀ ⬝ᵥ (A *ᵥ Pi.single j₁ 1)).im +
        (1 - t) * (star z₀ ⬝ᵥ (A *ᵥ Pi.single j₂ 1)).im) :
    IsComplexNashEquilibrium A α β z₀ (j₀.insertNth 0 w₀) ∧
      gameValue (eliminateCol A j₀) α β = gameValue A α β :=
  isComplexNashEquilibrium_insertNth_col_of_row hα₀ hα₁ hβ₀ hβ₁ j₀ heq fun heq' ↦
    isComplexNashEquilibrium_insertNth_of_rowWeaklyDominatedByPair hβ₀ hβ₁ hα₀ hα₁
      (colWeaklyDominatedByPair_iff_row.mp hdom) heq'
      (by simpa only [im_dotProduct_single_neg_conjTranspose] using helim)

/-- Theorem 6.11 (pair-column strict domination, `main.tex` line 968): eliminating a column $j_0$
strictly dominated by a convex combination of columns $j_1, j_2$ under the condition of elimination
preserves complex Nash equilibria and the game value. -/
theorem isComplexNashEquilibrium_insertNth_of_colStrictlyDominatedByPair {m n : ℕ}
    {A : Matrix (Fin m) (Fin (n + 1)) ℂ} {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) {j₀ j₁ j₂ : Fin (n + 1)} {t : ℝ}
    (hdom : ColStrictlyDominatedByPair A α j₀ j₁ j₂ t) {z₀ : Fin m → ℂ} {w₀ : Fin n → ℂ}
    (heq : IsComplexNashEquilibrium (eliminateCol A j₀) α β z₀ w₀)
    (helim : (star z₀ ⬝ᵥ (A *ᵥ Pi.single j₀ 1)).im =
      t * (star z₀ ⬝ᵥ (A *ᵥ Pi.single j₁ 1)).im +
        (1 - t) * (star z₀ ⬝ᵥ (A *ᵥ Pi.single j₂ 1)).im) :
    IsComplexNashEquilibrium A α β z₀ (j₀.insertNth 0 w₀) ∧
      gameValue (eliminateCol A j₀) α β = gameValue A α β :=
  have : NeZero m := neZero_of_mem_mixedStrategySet (isComplexNashEquilibrium_iff.mp heq).1
  isComplexNashEquilibrium_insertNth_of_colWeaklyDominatedByPair hα₀ hα₁ hβ₀ hβ₁ hdom.to_weak heq
    helim

end Papers.arxiv_2204_02277
