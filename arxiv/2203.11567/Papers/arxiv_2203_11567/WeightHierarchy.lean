module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongwei Zhu, Minjia Shi, "The b-symbol
   weight distribution of irreducible cyclic codes and related consequences", arXiv:2203.11567
   (v1), https://arxiv.org/abs/2203.11567. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2203_11567.Defs

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Papers.arxiv_2203_11567.CyclicBSymbol
import Papers.arxiv_2203_11567.GaussianPeriods
import Papers.arxiv_2203_11567.HammingWeightHierarchy
import Papers.arxiv_2203_11567.ShortenedCodes
import Papers.arxiv_2203_11567.WeightEnumerator
import Papers.arxiv_2203_11567.WeightEnumeratorCases
import Papers.arxiv_2203_11567.WeightEnumeratorLemSix
import Papers.arxiv_2203_11567.WeightEnumeratorSemiPrimitive
import Papers.arxiv_2203_11567.WeightHierarchyN1Two

/-!
# $b$-Symbol Weight Hierarchy of Irreducible Cyclic Codes

Formalization of Section 4 of `arXiv:2203.11567v1` (`main.tex:905–1060`) on the $b$-symbol weight
hierarchy `d_b(C(Q, N))` and its comparison with the generalized Hamming weight hierarchy
`dd_b(C(Q, N))`, proved unconditionally under standard Lean axioms. (Corollary 21
 is in `HammingWeightHierarchy.lean`, Theorem 23  is in
`WeightHierarchyN1Two.lean`, and Section 4.2 Example 25 `C(3^{10}, 2)` is in
`WeightHierarchyExample.lean`.)

## Main declarations

* `Papers.arxiv_2203_11567.bSymbolMinDist_irrCyclicCode_of_n1Param_eq_one`:
  Section 4.1 Corollary 22 (`main.tex:915–919`) for `N₁ = 1` and `1 ≤ b ≤ m`.
* `Papers.arxiv_2203_11567.bSymbolMinDist_irrCyclicCode_of_n1Param_eq_two`:
  Section 4.2 Theorem 24 (`main.tex:933–943`) giving `d_b(C(Q, N))` for `N₁ = 2` and `1 ≤ b ≤ m`.
* `Papers.arxiv_2203_11567.bSymbolMinDist_eq_generalizedHammingWeight_iff_of_n1Param_eq_two`:
  Section 4.2 Theorem 24 (`main.tex:944–948`) characterizing `d_b(C(Q, N)) = dd_b(C(Q, N))` when
  `N₁ = 2` and `1 ≤ b ≤ m`.
* `Papers.arxiv_2203_11567.bSymbolMinDist_irrCyclicCode_semiprimitive`:
  repaired Section 4.3 Theorem 26 (, `main.tex:1015–1031`) for `1 ≤ b ≤ m` in the
  semi-primitive regime.
* `Papers.arxiv_2203_11567.thm25_literal_b_gt_m_counterexample`:
  literal counterexample to unconditioned Theorem 26 for `b > m` over
  `(ZMod 2, GaloisField 2 4, N = 3, j = 1, γ = 2, b = 5)`.

## Source correspondence

* `main.tex` (`arXiv:2203.11567v1`, Section 4):
  * Section 4.1 Corollary 22 (`L915–919`): `bSymbolMinDist_irrCyclicCode_of_n1Param_eq_one`.
  * Section 4.2 Theorem 24 (`L933–948`): `bSymbolMinDist_irrCyclicCode_of_n1Param_eq_two`,
    `bSymbolMinDist_eq_generalizedHammingWeight_iff_of_n1Param_eq_two`.
  * Section 4.3 Theorem 26 (, `L1015–1031`):
    `bSymbolMinDist_irrCyclicCode_semiprimitive`, `thm25_literal_b_gt_m_counterexample`.

## Formalization Notes

* Theorem 26 (, `L1015–1031`) omits the upper bound `b ≤ m` (inherited from
  Theorem 20, ). At `(ZMod 2, GaloisField 2 4, N = 3, j = 1, γ = 2, b = 5)`
  (`b = 5 > 4 = m`), `d_5(C(16, 3)) = 5`, `min_i #U(5, i, 3) = 10`, `96 ∤ 492`, and the
  rational formula yields `492 / 96 = 41 / 8 ≠ 5` (`thm25_literal_b_gt_m_counterexample`).
-/

public section

namespace Papers.arxiv_2203_11567

open Finset Polynomial

/-! ### Shared Minimum-Distance Helpers -/

section Helpers

private lemma bSymbolMinDist_irrCyclicCode_eq_of_min_weight {Fq FQ : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Field FQ] [Fintype FQ] [Algebra Fq FQ] {N b d : ℕ}
    (hN : N ∣ Fintype.card FQ - 1) {α : FQˣ} (hα : IsPrimitiveElem α)
    (hk0 : qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N) = Module.finrank Fq FQ)
    (hex : ∃ β₀ : FQ, β₀ ≠ 0 ∧ TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α β₀) = d)
    (hlow : ∀ β : FQ, β ≠ 0 → d ≤ TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α β)) :
    TauCeti.bSymbolMinDist b
        (irrCyclicCode Fq FQ N α : Set (Fin ((Fintype.card FQ - 1) / N) → Fq)) = d := by
  set C := irrCyclicCode Fq FQ N α
  obtain ⟨β₀, hβ₀_ne, hw0⟩ := hex
  have hc0_mem : irrCyclicWord Fq FQ N α β₀ ∈ (C : Set _) :=
    mem_irrCyclicCode_iff.mpr ⟨β₀, rfl⟩
  have h0_mem : (0 : Fin ((Fintype.card FQ - 1) / N) → Fq) ∈ (C : Set _) := C.zero_mem
  have hinj := irrCyclicWord_injective_of_qOrderMod_eq_finrank (Fq := Fq) hα hN hk0
  have hc0_ne : irrCyclicWord Fq FQ N α β₀ ≠ 0 := fun h0 ↦
    hβ₀_ne (hinj (by simpa only [map_zero] using h0))
  have hnt : (C : Set _).Nontrivial := ⟨_, hc0_mem, _, h0_mem, hc0_ne⟩
  refine le_antisymm ?_ ((TauCeti.le_bSymbolMinDist_iff hnt).mpr ?_)
  · calc TauCeti.bSymbolMinDist b (C : Set _)
        ≤ TauCeti.bSymbolDist b (irrCyclicWord Fq FQ N α β₀) 0 :=
          TauCeti.bSymbolMinDist_le hc0_mem h0_mem hc0_ne
      _ = TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α β₀) :=
          TauCeti.bSymbolDist_zero_right b _
      _ = d := hw0
  · intro x hx y hy hxy
    obtain ⟨β, hβ_eq⟩ := mem_irrCyclicCode_iff.mp (C.sub_mem hx hy)
    have hβ_ne : β ≠ 0 := by
      rintro rfl
      rw [map_zero] at hβ_eq
      exact hxy (sub_eq_zero.mp hβ_eq.symm)
    rw [TauCeti.bSymbolDist_eq_bSymbolWeight_sub, ← hβ_eq]
    exact hlow β hβ_ne

private lemma real_eq_div_to_int_mul {w den : ℕ} {num : ℤ} (hden : 0 < den)
    (hR : (w : ℝ) = (num : ℝ) / (den : ℝ)) :
    (w : ℤ) * (den : ℤ) = num := by
  have hdenR : (den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden.ne'
  have hmulR : ((w : ℤ) : ℝ) * ((den : ℤ) : ℝ) = (num : ℝ) := by
    rw [Int.cast_natCast, Int.cast_natCast, hR, div_mul_cancel₀ _ hdenR]
  exact_mod_cast hmulR

end Helpers

/-! ### Section 4.1 (`N₁ = 1`): Corollary 22 (`main.tex:915–919`) -/

section N1ParamOne

/-- **Corollary 22 (`main.tex:915–919`)**: when `n1Param Fq FQ N = 1`,
`N ∣ Fintype.card FQ - 1`, and `1 ≤ b ≤ Module.finrank Fq FQ` (covering `2 ≤ b ≤ m - 1`),
`q ^ b * N ∣ (q ^ b - 1) * Q` and
`d_b(C(Q, N)) = dd_b(C(Q, N)) = (q ^ b - 1) * Q / (q ^ b * N)`. -/
theorem bSymbolMinDist_irrCyclicCode_of_n1Param_eq_one {Fq FQ : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Field FQ] [Fintype FQ] [Algebra Fq FQ] {N b : ℕ} {α : FQˣ}
    (hα : IsPrimitiveElem α) (hN : N ∣ Fintype.card FQ - 1) (hN1 : n1Param Fq FQ N = 1)
    (hb1 : 1 ≤ b) (hbm : b ≤ Module.finrank Fq FQ) :
    Fintype.card Fq ^ b * N ∣ (Fintype.card Fq ^ b - 1) * Fintype.card FQ ∧
      TauCeti.bSymbolMinDist b
          (irrCyclicCode Fq FQ N α : Set (Fin ((Fintype.card FQ - 1) / N) → Fq)) =
        TauCeti.generalizedHammingWeight (irrCyclicCode Fq FQ N α) b ∧
      TauCeti.bSymbolMinDist b
          (irrCyclicCode Fq FQ N α : Set (Fin ((Fintype.card FQ - 1) / N) → Fq)) =
        (Fintype.card Fq ^ b - 1) * Fintype.card FQ / (Fintype.card Fq ^ b * N) := by
  classical
  obtain ⟨hdvd, hghw⟩ :=
    generalizedHammingWeight_irrCyclicCode_of_n1Param_eq_one hα hN hN1 hb1 hbm
  have hk0 : qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N) = Module.finrank Fq FQ :=
    qOrderMod_eq_finrank_of_n1Param_le_two Fq FQ hN (by omega)
  have hdb : TauCeti.bSymbolMinDist b
      (irrCyclicCode Fq FQ N α : Set (Fin ((Fintype.card FQ - 1) / N) → Fq)) =
      (Fintype.card Fq ^ b - 1) * Fintype.card FQ / (Fintype.card Fq ^ b * N) :=
    bSymbolMinDist_irrCyclicCode_eq_of_min_weight hN hα hk0
      ⟨1, one_ne_zero, (bSymbolWeight_irrCyclicWord_of_n1Param_eq_one hN hN1 hb1 hbm hα
        one_ne_zero).2⟩
      fun β hβ ↦ (bSymbolWeight_irrCyclicWord_of_n1Param_eq_one hN hN1 hb1 hbm hα hβ).2.symm.le
  exact ⟨hdvd, hdb.trans hghw.symm, hdb⟩

end N1ParamOne

/-! ### Section 4.2 (`N₁ = 2`): Theorem 24 (`main.tex:933–948`) -/

section N1ParamTwo

private lemma n1Param_two_minDist_aux {q Q r u1 u2 den u0 b : ℕ} (eSgn : ℤ)
    (heSgn : eSgn = 1 ∨ eSgn = -1) (hden : 0 < den) (hr_sq : r ^ 2 = Q)
    (hmul1 : (u1 : ℤ) * (den : ℤ) =
      ((q ^ b - 1 : ℕ) : ℤ) * ((Q : ℤ) - eSgn * (r : ℤ)) + 2 * eSgn * (r : ℤ) * (u0 : ℤ))
    (hmul2 : (u2 : ℤ) * (den : ℤ) =
      ((q ^ b - 1 : ℕ) : ℤ) * ((Q : ℤ) + eSgn * (r : ℤ)) - 2 * eSgn * (r : ℤ) * (u0 : ℤ)) :
    let d := min u1 u2
    ((q ^ b - 1) / 2 ≤ u0 → 2 * u0 ≥ q ^ b - 1 →
      2 * r * u0 ≤ (q ^ b - 1) * (Q + r) ∧
      den ∣ (q ^ b - 1) * (Q + r) - 2 * r * u0 ∧
      d = ((q ^ b - 1) * (Q + r) - 2 * r * u0) / den ∧
      (d : ℝ) = (((q ^ b - 1 : ℕ) : ℝ) * ((Q : ℝ) + Real.sqrt Q) -
        2 * Real.sqrt Q * (u0 : ℝ)) / (den : ℝ)) ∧
    (u0 < (q ^ b - 1) / 2 → 2 * u0 < q ^ b - 1 →
      den ∣ (q ^ b - 1) * (Q - r) + 2 * r * u0 ∧
      d = ((q ^ b - 1) * (Q - r) + 2 * r * u0) / den ∧
      (d : ℝ) = (((q ^ b - 1 : ℕ) : ℝ) * ((Q : ℝ) - Real.sqrt Q) +
        2 * Real.sqrt Q * (u0 : ℝ)) / (den : ℝ)) := by
  intro d
  have hsqrt : Real.sqrt (Q : ℝ) = (r : ℝ) := by
    have hr : (Q : ℝ) = (r : ℝ) ^ 2 := by exact_mod_cast hr_sq.symm
    rw [hr, Real.sqrt_sq (Nat.cast_nonneg r)]
  have hdenR : (den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden.ne'
  have hr_le_Q : r ≤ Q := by
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · omega
    · rw [← hr_sq, sq]; exact Nat.le_mul_of_pos_right r hr_pos
  have finish_ge : ∀ w : ℕ, (w : ℤ) * (den : ℤ) =
      ((q ^ b - 1 : ℕ) : ℤ) * ((Q : ℤ) + (r : ℤ)) - 2 * (r : ℤ) * (u0 : ℤ) →
      2 * r * u0 ≤ (q ^ b - 1) * (Q + r) ∧
      den ∣ (q ^ b - 1) * (Q + r) - 2 * r * u0 ∧
      w = ((q ^ b - 1) * (Q + r) - 2 * r * u0) / den ∧
      (w : ℝ) = (((q ^ b - 1 : ℕ) : ℝ) * ((Q : ℝ) + Real.sqrt Q) -
        2 * Real.sqrt Q * (u0 : ℝ)) / (den : ℝ) := by
    intro w hw
    have hnonneg : (0 : ℤ) ≤ (w : ℤ) * (den : ℤ) :=
      mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hle : 2 * r * u0 ≤ (q ^ b - 1) * (Q + r) := by
      have : (2 : ℤ) * (r : ℤ) * (u0 : ℤ) ≤ ((q ^ b - 1 : ℕ) : ℤ) * ((Q : ℤ) + (r : ℤ)) := by
        linarith
      exact_mod_cast this
    have hnat : w * den = (q ^ b - 1) * (Q + r) - 2 * r * u0 := by
      apply Nat.cast_injective (R := ℤ)
      zify [hle]
      exact hw
    have hdvd : den ∣ (q ^ b - 1) * (Q + r) - 2 * r * u0 := ⟨w, by linarith⟩
    have hdiv : w = ((q ^ b - 1) * (Q + r) - 2 * r * u0) / den := by
      rw [← hnat, Nat.mul_div_cancel _ hden]
    have hR : (w : ℝ) = (((q ^ b - 1 : ℕ) : ℝ) * ((Q : ℝ) + Real.sqrt Q) -
        2 * Real.sqrt Q * (u0 : ℝ)) / (den : ℝ) := by
      rw [hsqrt, eq_div_iff hdenR]
      have hwR : (w : ℝ) * (den : ℝ) =
          ((q ^ b - 1 : ℕ) : ℝ) * ((Q : ℝ) + (r : ℝ)) - 2 * (r : ℝ) * (u0 : ℝ) := by
        exact_mod_cast hw
      linarith
    exact ⟨hle, hdvd, hdiv, hR⟩
  have finish_lt : ∀ w : ℕ, (w : ℤ) * (den : ℤ) =
      ((q ^ b - 1 : ℕ) : ℤ) * ((Q : ℤ) - (r : ℤ)) + 2 * (r : ℤ) * (u0 : ℤ) →
      den ∣ (q ^ b - 1) * (Q - r) + 2 * r * u0 ∧
      w = ((q ^ b - 1) * (Q - r) + 2 * r * u0) / den ∧
      (w : ℝ) = (((q ^ b - 1 : ℕ) : ℝ) * ((Q : ℝ) - Real.sqrt Q) +
        2 * Real.sqrt Q * (u0 : ℝ)) / (den : ℝ) := by
    intro w hw
    have hnat : w * den = (q ^ b - 1) * (Q - r) + 2 * r * u0 := by
      apply Nat.cast_injective (R := ℤ)
      zify [hr_le_Q]
      exact hw
    have hdvd : den ∣ (q ^ b - 1) * (Q - r) + 2 * r * u0 := ⟨w, by linarith⟩
    have hdiv : w = ((q ^ b - 1) * (Q - r) + 2 * r * u0) / den := by
      rw [← hnat, Nat.mul_div_cancel _ hden]
    have hR : (w : ℝ) = (((q ^ b - 1 : ℕ) : ℝ) * ((Q : ℝ) - Real.sqrt Q) +
        2 * Real.sqrt Q * (u0 : ℝ)) / (den : ℝ) := by
      rw [hsqrt, eq_div_iff hdenR]
      have hwR : (w : ℝ) * (den : ℝ) =
          ((q ^ b - 1 : ℕ) : ℝ) * ((Q : ℝ) - (r : ℝ)) + 2 * (r : ℝ) * (u0 : ℝ) := by
        exact_mod_cast hw
      linarith
    exact ⟨hdvd, hdiv, hR⟩
  constructor
  · intro _ h2u
    have hdiffZ : (2 : ℤ) * (r : ℤ) * (((q ^ b - 1 : ℕ) : ℤ) - 2 * (u0 : ℤ)) ≤ 0 := by
      have hleZ : ((q ^ b - 1 : ℕ) : ℤ) ≤ 2 * (u0 : ℤ) := by exact_mod_cast h2u
      nlinarith [(Nat.cast_nonneg r : (0 : ℤ) ≤ r)]
    rcases heSgn with rfl | rfl
    · have hle : (u2 : ℤ) * (den : ℤ) ≤ (u1 : ℤ) * (den : ℤ) := by linarith
      have hu21 : u2 ≤ u1 :=
        Int.ofNat_le.mp (le_of_mul_le_mul_right hle (Int.natCast_pos.mpr hden))
      have hd : d = u2 := min_eq_right hu21
      rw [hd]
      exact finish_ge u2 (by linarith)
    · have hle : (u1 : ℤ) * (den : ℤ) ≤ (u2 : ℤ) * (den : ℤ) := by linarith
      have hu12 : u1 ≤ u2 :=
        Int.ofNat_le.mp (le_of_mul_le_mul_right hle (Int.natCast_pos.mpr hden))
      have hd : d = u1 := min_eq_left hu12
      rw [hd]
      exact finish_ge u1 (by linarith)
  · intro _ h2u
    have hdiffZ : 0 ≤ (2 : ℤ) * (r : ℤ) * (((q ^ b - 1 : ℕ) : ℤ) - 2 * (u0 : ℤ)) := by
      have hltZ : 2 * (u0 : ℤ) < ((q ^ b - 1 : ℕ) : ℤ) := by exact_mod_cast h2u
      nlinarith [(Nat.cast_nonneg r : (0 : ℤ) ≤ r)]
    rcases heSgn with rfl | rfl
    · have hle : (u1 : ℤ) * (den : ℤ) ≤ (u2 : ℤ) * (den : ℤ) := by linarith
      have hu12 : u1 ≤ u2 :=
        Int.ofNat_le.mp (le_of_mul_le_mul_right hle (Int.natCast_pos.mpr hden))
      have hd : d = u1 := min_eq_left hu12
      rw [hd]
      exact finish_lt u1 (by linarith)
    · have hle : (u2 : ℤ) * (den : ℤ) ≤ (u1 : ℤ) * (den : ℤ) := by linarith
      have hu21 : u2 ≤ u1 :=
        Int.ofNat_le.mp (le_of_mul_le_mul_right hle (Int.natCast_pos.mpr hden))
      have hd : d = u2 := min_eq_right hu21
      rw [hd]
      exact finish_lt u2 (by linarith)

/-- **Theorem 24 (`main.tex:933–943`)**: when `n1Param Fq FQ N = 2`, `N ∣ Fintype.card FQ - 1`, and
`1 ≤ b ≤ Module.finrank Fq FQ` (covering `1 ≤ b ≤ m - 1`), `m = Module.finrank Fq FQ` is even,
`2 ∣ q ^ b - 1`, and letting `r := q ^ (m / 2)` (`r ^ 2 = Q`):
- if `(q ^ b - 1) / 2 ≤ #U(b, 0, 2)` (equivalently `q ^ b - 1 ≤ 2 * #U(b, 0, 2)`), then
  `2 * r * #U(b, 0, 2) ≤ (q ^ b - 1) * (Q + r)`,
  `N * q ^ b ∣ (q ^ b - 1) * (Q + r) - 2 * r * #U(b, 0, 2)`,
  `d_b(C(Q, N)) = ((q ^ b - 1) * (Q + r) - 2 * r * #U(b, 0, 2)) / (N * q ^ b)`, and
  the matching `ℝ` identity with `Real.sqrt Q` holds;
- if `#U(b, 0, 2) < (q ^ b - 1) / 2`, then
  `N * q ^ b ∣ (q ^ b - 1) * (Q - r) + 2 * r * #U(b, 0, 2)`,
  `d_b(C(Q, N)) = ((q ^ b - 1) * (Q - r) + 2 * r * #U(b, 0, 2)) / (N * q ^ b)`, and
  the matching `ℝ` identity with `Real.sqrt Q` holds. -/
theorem bSymbolMinDist_irrCyclicCode_of_n1Param_eq_two {Fq FQ : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Field FQ] [Fintype FQ] [DecidableEq FQ] [Algebra Fq FQ] {N b : ℕ}
    {α : FQˣ} (hα : IsPrimitiveElem α) (hN : N ∣ Fintype.card FQ - 1)
    (hN1 : n1Param Fq FQ N = 2) (hb1 : 1 ≤ b) (hbm : b ≤ Module.finrank Fq FQ) :
    let q := Fintype.card Fq
    let Q := Fintype.card FQ
    let r := q ^ (Module.finrank Fq FQ / 2)
    let u0 := (uSet Fq FQ N α b 0 2).card
    Even (Module.finrank Fq FQ) ∧
    2 ∣ q ^ b - 1 ∧
    ((q ^ b - 1) / 2 ≤ u0 →
      2 * r * u0 ≤ (q ^ b - 1) * (Q + r) ∧
      N * q ^ b ∣ (q ^ b - 1) * (Q + r) - 2 * r * u0 ∧
      TauCeti.bSymbolMinDist b (irrCyclicCode Fq FQ N α : Set (Fin ((Q - 1) / N) → Fq)) =
        ((q ^ b - 1) * (Q + r) - 2 * r * u0) / (N * q ^ b) ∧
      (TauCeti.bSymbolMinDist b (irrCyclicCode Fq FQ N α : Set (Fin ((Q - 1) / N) → Fq)) : ℝ) =
        (((q ^ b - 1 : ℕ) : ℝ) * ((Q : ℝ) + Real.sqrt Q) -
          2 * Real.sqrt Q * (u0 : ℝ)) / ((N * q ^ b : ℕ) : ℝ)) ∧
    (u0 < (q ^ b - 1) / 2 →
      N * q ^ b ∣ (q ^ b - 1) * (Q - r) + 2 * r * u0 ∧
      TauCeti.bSymbolMinDist b (irrCyclicCode Fq FQ N α : Set (Fin ((Q - 1) / N) → Fq)) =
        ((q ^ b - 1) * (Q - r) + 2 * r * u0) / (N * q ^ b) ∧
      (TauCeti.bSymbolMinDist b (irrCyclicCode Fq FQ N α : Set (Fin ((Q - 1) / N) → Fq)) : ℝ) =
        (((q ^ b - 1 : ℕ) : ℝ) * ((Q : ℝ) - Real.sqrt Q) +
          2 * Real.sqrt Q * (u0 : ℝ)) / ((N * q ^ b : ℕ) : ℝ)) := by
  classical
  intro q Q r u0
  obtain ⟨p, hp_char⟩ := CharP.exists Fq
  have _ : CharP Fq p := hp_char
  have _ : Fact p.Prime := ⟨CharP.char_is_prime Fq p⟩
  have _ : NeZero p := ⟨(CharP.char_is_prime Fq p).ne_zero⟩
  have _ : CharP FQ p := charP_of_injective_algebraMap (algebraMap Fq FQ).injective p
  let _ : Algebra (ZMod p) Fq := ZMod.algebra Fq p
  have _ : Module.Finite (ZMod p) Fq := Module.Finite.of_finite
  set s := Module.finrank (ZMod p) Fq
  have hs : Fintype.card Fq = p ^ s := (FiniteField.pow_finrank_eq_card p Fq).symm
  obtain ⟨hm_even, _, hq_odd⟩ :=
    even_finrank_and_odd_card_of_n1Param_eq_two (Fq := Fq) (FQ := FQ) hN hN1
  have hqb_even : 2 ∣ q ^ b - 1 := by
    obtain ⟨k, hk⟩ := hq_odd.pow (n := b)
    exact ⟨k, by dsimp [q] at hk ⊢; omega⟩
  have hk0 : qOrderMod q ((Q - 1) / N) = Module.finrank Fq FQ :=
    qOrderMod_eq_finrank_of_n1Param_le_two Fq FQ hN (by omega)
  have h2 : 2 ∣ Q - 1 := by
    have hs' := n1Param_dvd_and_pos Fq FQ hN
    rw [hN1] at hs'; exact hs'.2.2.1
  obtain ⟨hcard_m, _⟩ := card_eq_pow_finrank Fq FQ
  have hr_sq : r ^ 2 = Q := by
    dsimp [r, Q]; rw [hcard_m, ← pow_mul]
    congr 1; obtain ⟨t, ht⟩ := hm_even; omega
  have hsqrt : Real.sqrt (Q : ℝ) = (r : ℝ) := by
    have hr : (Q : ℝ) = (r : ℝ) ^ 2 := by exact_mod_cast hr_sq.symm
    rw [hr, Real.sqrt_sq (Nat.cast_nonneg r)]
  have hden : 0 < N * q ^ b := Nat.mul_pos (pos_of_dvd_card_sub_one hN).1
    (pow_pos Fintype.card_pos b)
  let eSgn : ℤ := if p % 4 = 1 then 1 else (-1 : ℤ) ^ (s * Module.finrank Fq FQ / 2)
  let num1 : ℤ := ((q ^ b - 1 : ℕ) : ℤ) * ((Q : ℤ) - eSgn * (r : ℤ)) +
    2 * eSgn * (r : ℤ) * (u0 : ℤ)
  let num2 : ℤ := ((q ^ b - 1 : ℕ) : ℤ) * ((Q : ℤ) + eSgn * (r : ℤ)) -
    2 * eSgn * (r : ℤ) * (u0 : ℤ)
  let u1 : ℕ := (num1 / ((q ^ b * N : ℕ) : ℤ)).toNat
  let u2 : ℕ := (num2 / ((q ^ b * N : ℕ) : ℤ)).toNat
  have hthm := bSymbolWeight_irrCyclicWord_of_n1Param_eq_two p s hs hN hN1 hα hb1 hbm
  have hu1R : (u1 : ℝ) = (num1 : ℝ) / ((N * q ^ b : ℕ) : ℝ) := by
    have h := hthm.2.2.1
    change (u1 : ℝ) = _ at h
    rw [h, hsqrt, show q ^ b * N = N * q ^ b by ring]
    dsimp only [num1, eSgn, q, Q, r, u0]
    push_cast
    ring
  have hu2R : (u2 : ℝ) = (num2 : ℝ) / ((N * q ^ b : ℕ) : ℝ) := by
    have h := hthm.2.2.2.1
    change (u2 : ℝ) = _ at h
    rw [h, hsqrt, show q ^ b * N = N * q ^ b by ring]
    dsimp only [num2, eSgn, q, Q, r, u0]
    push_cast
    ring
  have hmul1 : (u1 : ℤ) * ((N * q ^ b : ℕ) : ℤ) = num1 := real_eq_div_to_int_mul hden hu1R
  have hmul2 : (u2 : ℤ) * ((N * q ^ b : ℕ) : ℤ) = num2 := real_eq_div_to_int_mul hden hu2R
  have h1_mem : (1 : FQ) ∈ cyclotomicClass FQ 2 α 0 :=
    (mem_cyclotomicClass_iff hα h2).mpr ⟨0, by simp⟩
  have hα_mem : (α : FQ) ∈ cyclotomicClass FQ 2 α 1 :=
    (mem_cyclotomicClass_iff hα h2).mpr ⟨0, by simp⟩
  have hparts : ∀ β : FQ, β ≠ 0 →
      β ∈ cyclotomicClass FQ 2 α 0 ∨ β ∈ cyclotomicClass FQ 2 α 1 := fun β hβ ↦ by
    have hbi := biUnion_cyclotomicClass_eq_erase_zero hα h2
    have hmem : β ∈ (Finset.range 2).biUnion (cyclotomicClass FQ 2 α) := by
      rw [hbi]; exact Finset.mem_erase.mpr ⟨hβ, Finset.mem_univ _⟩
    rcases Finset.mem_biUnion.mp hmem with ⟨i, hi, hβi⟩
    rw [Finset.mem_range] at hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact Or.inl hβi
    · exact Or.inr hβi
  have hd_eq : TauCeti.bSymbolMinDist b (irrCyclicCode Fq FQ N α : Set (Fin ((Q - 1) / N) → Fq)) =
      min u1 u2 := by
    refine bSymbolMinDist_irrCyclicCode_eq_of_min_weight hN hα hk0 ?_ fun β hβ ↦ ?_
    · rcases le_total u1 u2 with h | h
      · rw [min_eq_left h]
        exact ⟨1, one_ne_zero, hthm.2.2.2.2.2.1 1 h1_mem⟩
      · rw [min_eq_right h]
        exact ⟨(α : FQ), α.ne_zero, hthm.2.2.2.2.2.2 (α : FQ) hα_mem⟩
    · rcases hparts β hβ with h0 | h1
      · rw [hthm.2.2.2.2.2.1 β h0]; exact min_le_left _ _
      · rw [hthm.2.2.2.2.2.2 β h1]; exact min_le_right _ _
  have heSgn : eSgn = 1 ∨ eSgn = -1 := by
    dsimp [eSgn]
    split_ifs
    · exact Or.inl rfl
    · rcases Nat.even_or_odd (s * Module.finrank Fq FQ / 2) with h | h
      · exact Or.inl h.neg_one_pow
      · exact Or.inr h.neg_one_pow
  have haux := n1Param_two_minDist_aux eSgn heSgn hden hr_sq hmul1 hmul2
  rw [← hd_eq] at haux
  refine ⟨hm_even, hqb_even, fun hge ↦ haux.1 hge ?_, fun hlt ↦ haux.2 hlt ?_⟩
  · obtain ⟨k, hk⟩ := hqb_even
    omega
  · obtain ⟨k, hk⟩ := hqb_even
    omega

/-- **Theorem 24 (`main.tex:944–948`)**: when `n1Param Fq FQ N = 2`, `N ∣ Fintype.card FQ - 1`, and
`1 ≤ b ≤ Module.finrank Fq FQ` (covering `2 ≤ b ≤ m - 1` as well as `b = 1` and `b = m`), letting
`m := Module.finrank Fq FQ` and `r := q ^ (m / 2)`:
- for `m / 2 < b`, `r ≤ q ^ b` and `2 * r ∣ (q ^ b - r) * (r + 1)`;
- `d_b(C(Q, N)) = dd_b(C(Q, N))` iff either `1 ≤ b ≤ m / 2 ∧ #U(b, 0, 2) = q ^ b - 1` or
  `m / 2 < b ≤ m ∧ ∃ i : Fin 2, 2 * r * #U(b, i.1, 2) = (q ^ b - r) * (r + 1)`
  (equivalently `#U(b, i.1, 2) = (q ^ b - r) * (r + 1) / (2 * r)` in `ℕ` and the matching
  `Real.sqrt Q` identity in `ℝ`). -/
theorem bSymbolMinDist_eq_generalizedHammingWeight_iff_of_n1Param_eq_two {Fq FQ : Type*}
    [Field Fq] [Fintype Fq] [DecidableEq Fq] [Field FQ] [Fintype FQ] [DecidableEq FQ]
    [Algebra Fq FQ] {N b : ℕ} {α : FQˣ} (hα : IsPrimitiveElem α)
    (hN : N ∣ Fintype.card FQ - 1) (hN1 : n1Param Fq FQ N = 2) (hb1 : 1 ≤ b)
    (hbm : b ≤ Module.finrank Fq FQ) :
    let q := Fintype.card Fq
    let m := Module.finrank Fq FQ
    let r := q ^ (m / 2)
    (m / 2 < b → r ≤ q ^ b ∧ 2 * r ∣ (q ^ b - r) * (r + 1)) ∧
    (TauCeti.bSymbolMinDist b
          (irrCyclicCode Fq FQ N α : Set (Fin ((Fintype.card FQ - 1) / N) → Fq)) =
        TauCeti.generalizedHammingWeight (irrCyclicCode Fq FQ N α) b ↔
      (1 ≤ b ∧ b ≤ m / 2 ∧ (uSet Fq FQ N α b 0 2).card = q ^ b - 1) ∨
      (m / 2 < b ∧ b ≤ m ∧ ∃ i : Fin 2,
        2 * r * (uSet Fq FQ N α b i.1 2).card = (q ^ b - r) * (r + 1))) ∧
    (TauCeti.bSymbolMinDist b
          (irrCyclicCode Fq FQ N α : Set (Fin ((Fintype.card FQ - 1) / N) → Fq)) =
        TauCeti.generalizedHammingWeight (irrCyclicCode Fq FQ N α) b ↔
      (1 ≤ b ∧ b ≤ m / 2 ∧ (uSet Fq FQ N α b 0 2).card = q ^ b - 1) ∨
      (m / 2 < b ∧ b ≤ m ∧ ∃ i : Fin 2,
        (uSet Fq FQ N α b i.1 2).card = (q ^ b - r) * (r + 1) / (2 * r))) ∧
    (TauCeti.bSymbolMinDist b
          (irrCyclicCode Fq FQ N α : Set (Fin ((Fintype.card FQ - 1) / N) → Fq)) =
        TauCeti.generalizedHammingWeight (irrCyclicCode Fq FQ N α) b ↔
      (1 ≤ b ∧ b ≤ m / 2 ∧ (uSet Fq FQ N α b 0 2).card = q ^ b - 1) ∨
      (m / 2 < b ∧ b ≤ m ∧ ∃ i : Fin 2,
        ((uSet Fq FQ N α b i.1 2).card : ℝ) =
          (((q : ℝ) ^ b - Real.sqrt (Fintype.card FQ)) *
            (Real.sqrt (Fintype.card FQ) + 1)) / (2 * Real.sqrt (Fintype.card FQ)))) := by
  classical
  intro q m r
  set Q := Fintype.card FQ
  set u0 := (uSet Fq FQ N α b 0 2).card
  set u1 := (uSet Fq FQ N α b 1 2).card
  set db := TauCeti.bSymbolMinDist b
    (irrCyclicCode Fq FQ N α : Set (Fin ((Q - 1) / N) → Fq))
  set ddb := TauCeti.generalizedHammingWeight (irrCyclicCode Fq FQ N α) b
  obtain ⟨hm_even, _, hq_odd⟩ :=
    even_finrank_and_odd_card_of_n1Param_eq_two (Fq := Fq) (FQ := FQ) hN hN1
  have hQ_pow : Q = q ^ m := (card_eq_pow_finrank Fq FQ).1
  have hr_sq : r ^ 2 = Q := by
    dsimp [r]; rw [hQ_pow, ← pow_mul]
    congr 1; obtain ⟨t, ht⟩ := hm_even; omega
  have hr_pos : 0 < r := pow_pos Fintype.card_pos _
  have hden_pos : 0 < N * q ^ b := Nat.mul_pos (pos_of_dvd_card_sub_one hN).1
    (pow_pos Fintype.card_pos b)
  have hk0 : qOrderMod q ((Q - 1) / N) = m :=
    qOrderMod_eq_finrank_of_n1Param_le_two Fq FQ hN (by omega)
  have hbk : b ≤ qOrderMod q ((Q - 1) / N) := by rw [hk0]; exact hbm
  have hsum_u : u0 + u1 = q ^ b - 1 := by
    have hs := sum_card_uSet_eq hN hα hbk
    rwa [hN1, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton] at hs
  have hu0_pos : 0 < u0 := by
    have hge := card_uSet_zero_ge (Fq := Fq) hN hα (b := b)
    rw [hN1] at hge
    have hq_gt : 1 < q := Fintype.one_lt_card
    have : 0 < b * (q - 1) := Nat.mul_pos hb1 (Nat.sub_pos_of_lt hq_gt)
    exact lt_of_lt_of_le this hge
  have hmdb := bSymbolMinDist_irrCyclicCode_of_n1Param_eq_two hα hN hN1 hb1 hbm
  have hqb_even : 2 ∣ q ^ b - 1 := hmdb.2.1
  have hdb_Z : (db : ℤ) * ((N * q ^ b : ℕ) : ℤ) =
      ((q ^ b - 1 : ℕ) : ℤ) * (Q : ℤ) - (r : ℤ) * |2 * (u0 : ℤ) - ((q ^ b - 1 : ℕ) : ℤ)| := by
    by_cases hge : (q ^ b - 1) / 2 ≤ u0
    · obtain ⟨hle, hdvd, hval, _⟩ := hmdb.2.2.1 hge
      have h2ge : q ^ b - 1 ≤ 2 * u0 := by obtain ⟨k, hk⟩ := hqb_even; omega
      have habs : |2 * (u0 : ℤ) - ((q ^ b - 1 : ℕ) : ℤ)| = 2 * (u0 : ℤ) - ((q ^ b - 1 : ℕ) : ℤ) :=
        abs_of_nonneg (Int.sub_nonneg.mpr (by exact_mod_cast h2ge))
      have hmulN : db * (N * q ^ b) = (q ^ b - 1) * (Q + r) - 2 * r * u0 := by
        dsimp [db]; rw [hval, Nat.div_mul_cancel hdvd]
      have hmulZ : (db : ℤ) * ((N * q ^ b : ℕ) : ℤ) =
          ((q ^ b - 1 : ℕ) : ℤ) * ((Q : ℤ) + (r : ℤ)) - 2 * (r : ℤ) * (u0 : ℤ) := by
        have := congrArg (Nat.cast (R := ℤ)) hmulN
        rw [Nat.cast_sub hle] at this
        push_cast at this ⊢
        exact this
      rw [habs, hmulZ]; ring
    · obtain ⟨hdvd, hval, _⟩ := hmdb.2.2.2 (lt_of_not_ge hge)
      have h2lt : 2 * u0 < q ^ b - 1 := by obtain ⟨k, hk⟩ := hqb_even; omega
      have habs : |2 * (u0 : ℤ) - ((q ^ b - 1 : ℕ) : ℤ)| =
          ((q ^ b - 1 : ℕ) : ℤ) - 2 * (u0 : ℤ) := by
        rw [abs_of_neg (by omega : 2 * (u0 : ℤ) - ((q ^ b - 1 : ℕ) : ℤ) < 0)]
        ring
      have hmulN : db * (N * q ^ b) = (q ^ b - 1) * (Q - r) + 2 * r * u0 := by
        dsimp [db]; rw [hval, Nat.div_mul_cancel hdvd]
      have hr_le_Q : r ≤ Q := by
        rw [← hr_sq, sq]; exact Nat.le_mul_of_pos_right r hr_pos
      have hmulZ : (db : ℤ) * ((N * q ^ b : ℕ) : ℤ) =
          ((q ^ b - 1 : ℕ) : ℤ) * ((Q : ℤ) - (r : ℤ)) + 2 * (r : ℤ) * (u0 : ℤ) := by
        have := congrArg (Nat.cast (R := ℤ)) hmulN
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hr_le_Q] at this
        push_cast at this ⊢
        linear_combination this
      rw [habs, hmulZ]; ring
  have hghw := generalizedHammingWeight_irrCyclicCode_of_n1Param_eq_two
    (Fq := Fq) (b := b) hα hN hN1 hb1 hbm
  have hdvd_high : m / 2 < b → r ≤ q ^ b ∧ 2 * r ∣ (q ^ b - r) * (r + 1) := fun hgt ↦ by
    have hr_dvd : r ∣ q ^ b := pow_dvd_pow q hgt.le
    have hr_le : r ≤ q ^ b := Nat.le_of_dvd (pow_pos Fintype.card_pos b) hr_dvd
    have hr_odd : Odd r := hq_odd.pow
    have h2_dvd : 2 ∣ r + 1 := Even.two_dvd hr_odd.add_one
    have hr_sub : r ∣ q ^ b - r := Nat.dvd_sub hr_dvd (dvd_refl r)
    rw [mul_comm (q ^ b - r) (r + 1)]
    exact ⟨hr_le, Nat.mul_dvd_mul h2_dvd hr_sub⟩
  have hiff_mul : db = ddb ↔
      (1 ≤ b ∧ b ≤ m / 2 ∧ u0 = q ^ b - 1) ∨
      (m / 2 < b ∧ b ≤ m ∧ ∃ i : Fin 2,
        2 * r * (uSet Fq FQ N α b i.1 2).card = (q ^ b - r) * (r + 1)) := by
    by_cases hbm2 : b ≤ m / 2
    · have hnot : ¬ m / 2 < b := not_lt_of_ge hbm2
      have hbranch := hghw.2.1 hbm2
      have hmul_dd : ddb * (N * q ^ b) = (q ^ b - 1) * (Q - r) := by
        dsimp [ddb]; rw [hbranch.2, mul_comm, Nat.mul_div_cancel' hbranch.1]
      have hr_le_Q : r ≤ Q := by
        rw [← hr_sq, sq]; exact Nat.le_mul_of_pos_right r hr_pos
      have hdd_Z : (ddb : ℤ) * ((N * q ^ b : ℕ) : ℤ) =
          ((q ^ b - 1 : ℕ) : ℤ) * (Q : ℤ) - (r : ℤ) * ((q ^ b - 1 : ℕ) : ℤ) := by
        have := congrArg (Nat.cast (R := ℤ)) hmul_dd
        simp only [Nat.cast_mul, Nat.cast_sub hr_le_Q] at this
        push_cast at this ⊢
        linear_combination this
      have hdb_iff : db = ddb ↔ (db : ℤ) * ((N * q ^ b : ℕ) : ℤ) =
          (ddb : ℤ) * ((N * q ^ b : ℕ) : ℤ) := by
        constructor
        · intro h; rw [h]
        · intro h
          have hZ : (db : ℤ) = (ddb : ℤ) :=
            mul_right_cancel₀ (Int.natCast_ne_zero.mpr hden_pos.ne') h
          exact Int.ofNat.inj hZ
      rw [hdb_iff, hdb_Z, hdd_Z]
      constructor
      · intro heq
        have hmul_abs : (r : ℤ) * |2 * (u0 : ℤ) - ((q ^ b - 1 : ℕ) : ℤ)| =
            (r : ℤ) * ((q ^ b - 1 : ℕ) : ℤ) := by linarith
        have habs_eq : |2 * (u0 : ℤ) - ((q ^ b - 1 : ℕ) : ℤ)| = ((q ^ b - 1 : ℕ) : ℤ) :=
          mul_left_cancel₀ (Int.natCast_ne_zero.mpr hr_pos.ne') hmul_abs
        rcases abs_eq (Nat.cast_nonneg (α := ℤ) (q ^ b - 1)) |>.mp habs_eq with hpos | hneg
        · exact Or.inl ⟨hb1, hbm2, by omega⟩
        · exfalso; omega
      · rintro (⟨_, _, hu0_eq⟩ | ⟨hgt, _, _⟩)
        · rw [hu0_eq,
            show 2 * ((q ^ b - 1 : ℕ) : ℤ) - ((q ^ b - 1 : ℕ) : ℤ) = ((q ^ b - 1 : ℕ) : ℤ) by
              ring,
            abs_of_nonneg (Nat.cast_nonneg _)]
        · exact absurd hgt hnot
    · have hgt : m / 2 < b := lt_of_not_ge hbm2
      have hr_le : r ≤ q ^ b := (hdvd_high hgt).1
      have hbranch := hghw.2.2 hgt
      have h2Q_le : 2 * Q ≤ Q * q ^ b := by
        have hqb2 : 2 ≤ q ^ b := by
          have : 2 ≤ q := Fintype.one_lt_card
          calc 2 ≤ q := this
            _ = q ^ 1 := (pow_one q).symm
            _ ≤ q ^ b := Nat.pow_le_pow_right Fintype.card_pos hb1
        calc 2 * Q = Q * 2 := by ring
          _ ≤ Q * q ^ b := Nat.mul_le_mul_left Q hqb2
      have hmul_dd : ddb * (N * q ^ b) = Q * q ^ b - 2 * Q + q ^ b := by
        dsimp [ddb]; rw [hbranch.2, mul_comm, Nat.mul_div_cancel' hbranch.1]
      have hdd_Z : (ddb : ℤ) * ((N * q ^ b : ℕ) : ℤ) =
          ((q ^ b - 1 : ℕ) : ℤ) * (Q : ℤ) - ((Q : ℤ) - (q ^ b : ℤ)) := by
        have := congrArg (Nat.cast (R := ℤ)) hmul_dd
        have hqb1 : 1 ≤ q ^ b := Nat.one_le_pow b q Fintype.card_pos
        rw [Nat.cast_add, Nat.cast_sub h2Q_le] at this
        rw [Nat.cast_sub hqb1]
        push_cast at this ⊢
        linear_combination this
      have hr_sqZ : (r : ℤ) * (r : ℤ) = (Q : ℤ) := by exact_mod_cast (by simpa [sq] using hr_sq)
      have hdb_iff : db = ddb ↔ (db : ℤ) * ((N * q ^ b : ℕ) : ℤ) =
          (ddb : ℤ) * ((N * q ^ b : ℕ) : ℤ) := by
        constructor
        · intro h; rw [h]
        · intro h
          have hZ : (db : ℤ) = (ddb : ℤ) :=
            mul_right_cancel₀ (Int.natCast_ne_zero.mpr hden_pos.ne') h
          exact Int.ofNat.inj hZ
      have hu1Z : (u1 : ℤ) = ((q ^ b - 1 : ℕ) : ℤ) - (u0 : ℤ) := by
        have : (u0 : ℤ) + (u1 : ℤ) = ((q ^ b - 1 : ℕ) : ℤ) := by exact_mod_cast hsum_u
        omega
      have hprodZ : (((q ^ b - r : ℕ) * (r + 1) : ℕ) : ℤ) =
          (r : ℤ) * ((q ^ b - 1 : ℕ) : ℤ) - ((Q : ℤ) - (q ^ b : ℤ)) := by
        have hqb1 : 1 ≤ q ^ b := Nat.one_le_pow b q Fintype.card_pos
        push_cast [hr_le, hqb1]
        linear_combination -hr_sqZ
      have hqb_le_Q : (q ^ b : ℤ) ≤ (Q : ℤ) := by
        exact_mod_cast (by rw [hQ_pow]; exact Nat.pow_le_pow_right Fintype.card_pos hbm : q ^ b ≤ Q)
      rw [hdb_iff, hdb_Z, hdd_Z]
      constructor
      · intro heq
        have hreq : (r : ℤ) * |2 * (u0 : ℤ) - ((q ^ b - 1 : ℕ) : ℤ)| = (Q : ℤ) - (q ^ b : ℤ) := by
          linarith
        refine Or.inr ⟨hgt, hbm, ?_⟩
        by_cases hsign : 0 ≤ 2 * (u0 : ℤ) - ((q ^ b - 1 : ℕ) : ℤ)
        · rw [abs_of_nonneg hsign] at hreq
          refine ⟨1, ?_⟩
          apply Nat.cast_injective (R := ℤ)
          rw [hprodZ]
          change (2 : ℤ) * (r : ℤ) * (u1 : ℤ) = _
          rw [hu1Z]
          linear_combination -hreq
        · rw [abs_of_neg (lt_of_not_ge hsign)] at hreq
          refine ⟨0, ?_⟩
          apply Nat.cast_injective (R := ℤ)
          rw [hprodZ]
          change (2 : ℤ) * (r : ℤ) * (u0 : ℤ) = _
          linear_combination -hreq
      · rintro (⟨_, hle, _⟩ | ⟨_, _, i, hi⟩)
        · exact absurd hle hbm2
        · have hiZ : (2 : ℤ) * (r : ℤ) * ((uSet Fq FQ N α b i.1 2).card : ℤ) =
              (r : ℤ) * ((q ^ b - 1 : ℕ) : ℤ) - ((Q : ℤ) - (q ^ b : ℤ)) := by
            have := congrArg (Nat.cast (R := ℤ)) hi
            rwa [hprodZ] at this
          fin_cases i
          · change (2 : ℤ) * (r : ℤ) * (u0 : ℤ) = _ at hiZ
            have hle0 : 2 * (u0 : ℤ) - ((q ^ b - 1 : ℕ) : ℤ) ≤ 0 := by
              nlinarith [Int.natCast_pos.mpr hr_pos]
            rw [abs_of_nonpos hle0]
            linear_combination hiZ
          · change (2 : ℤ) * (r : ℤ) * (u1 : ℤ) = _ at hiZ
            rw [hu1Z] at hiZ
            have hge0 : 0 ≤ 2 * (u0 : ℤ) - ((q ^ b - 1 : ℕ) : ℤ) := by
              nlinarith [Int.natCast_pos.mpr hr_pos]
            rw [abs_of_nonneg hge0]
            linear_combination hiZ
  have hiff_div : db = ddb ↔
      (1 ≤ b ∧ b ≤ m / 2 ∧ u0 = q ^ b - 1) ∨
      (m / 2 < b ∧ b ≤ m ∧ ∃ i : Fin 2,
        (uSet Fq FQ N α b i.1 2).card = (q ^ b - r) * (r + 1) / (2 * r)) := by
    rw [hiff_mul]
    refine or_congr Iff.rfl
      (and_congr_right fun hgt ↦ and_congr_right fun _ ↦ exists_congr fun i ↦ ?_)
    have hdvd := (hdvd_high hgt).2
    exact ⟨fun h ↦ by rw [← h, Nat.mul_div_cancel_left _ (by omega)],
      fun h ↦ by rw [h, Nat.mul_div_cancel' hdvd]⟩
  have hsqrt : Real.sqrt (Q : ℝ) = (r : ℝ) := by
    have hr : (Q : ℝ) = (r : ℝ) ^ 2 := by exact_mod_cast hr_sq.symm
    rw [hr, Real.sqrt_sq (Nat.cast_nonneg r)]
  have hiff_real : db = ddb ↔
      (1 ≤ b ∧ b ≤ m / 2 ∧ u0 = q ^ b - 1) ∨
      (m / 2 < b ∧ b ≤ m ∧ ∃ i : Fin 2,
        ((uSet Fq FQ N α b i.1 2).card : ℝ) =
          (((q : ℝ) ^ b - Real.sqrt Q) * (Real.sqrt Q + 1)) / (2 * Real.sqrt Q)) := by
    rw [hiff_mul]
    refine or_congr Iff.rfl
      (and_congr_right fun hgt ↦ and_congr_right fun _ ↦ exists_congr fun i ↦ ?_)
    have hr_le : r ≤ q ^ b := (hdvd_high hgt).1
    have hrR : (2 * (r : ℝ)) ≠ 0 := by positivity
    rw [hsqrt]
    constructor
    · intro h
      have hZ : ((2 * r * (uSet Fq FQ N α b i.1 2).card : ℕ) : ℝ) =
          (((q ^ b - r) * (r + 1) : ℕ) : ℝ) := by exact_mod_cast h
      rw [eq_div_iff hrR]
      push_cast [hr_le] at hZ
      linarith
    · intro h
      rw [eq_div_iff hrR] at h
      have hR : ((2 * r * (uSet Fq FQ N α b i.1 2).card : ℕ) : ℝ) =
          (((q ^ b - r) * (r + 1) : ℕ) : ℝ) := by
        push_cast [hr_le]
        linarith
      exact_mod_cast hR
  exact ⟨hdvd_high, hiff_mul, hiff_div, hiff_real⟩

end N1ParamTwo

/-! ### Section 4.3: Theorem 26 (, `L1015–1031`) and Counterexample -/

section SemiPrimitiveHierarchy

private lemma mod_sub_mod_surj {N₁ c : ℕ} (hN1 : 0 < N₁) (k : Fin N₁) :
    ∃ i : Fin N₁, (N₁ + c % N₁ - i.1 % N₁) % N₁ = k.1 := by
  let i : ℕ := (N₁ + c % N₁ - k.1) % N₁
  refine ⟨⟨i, Nat.mod_lt _ hN1⟩, ?_⟩
  have h1 : i % N₁ = i := Nat.mod_eq_of_lt (Nat.mod_lt _ hN1)
  have h2 : k.1 < N₁ := k.2
  have hc : c % N₁ < N₁ := Nat.mod_lt c hN1
  change (N₁ + c % N₁ - i % N₁) % N₁ = k.1
  rw [h1]
  have hid : (i + k.1) % N₁ = c % N₁ := by
    dsimp [i]
    rw [Nat.mod_add_mod]
    have hsum : N₁ + c % N₁ - k.1 + k.1 = N₁ + c % N₁ := by omega
    rw [hsum, Nat.add_mod_left, Nat.mod_mod]
  have hid2 : (N₁ + c % N₁ - i + i) % N₁ = (k.1 + i) % N₁ := by
    have hi_le : i < N₁ := Nat.mod_lt _ hN1
    have hsum : N₁ + c % N₁ - i + i = N₁ + c % N₁ := by omega
    rw [hsum, Nat.add_mod_left, Nat.mod_mod, add_comm k.1 i, hid]
  have hmod : (N₁ + c % N₁ - i) + i ≡ k.1 + i [MOD N₁] := hid2
  have hcancel := Nat.ModEq.add_right_cancel' i hmod
  rw [Nat.ModEq, Nat.mod_eq_of_lt k.2] at hcancel
  exact hcancel

/-- **Repaired Theorem 26 (, `main.tex:1015–1031`)**: in the semi-primitive regime
(`Q = p ^ (2 * j * γ)`, `0 < j`, `N₁ ∣ p ^ j + 1`), adding the omitted dimension bound `1 ≤ b ≤ m`:
let `r := p ^ (j * γ)` (`r = √Q`) and `S_U` be the nonempty finset `{#U(b, i, N₁) | i : Fin N₁}`.
- When `Odd γ ∧ N₁ ≤ r`, `k₀ = m`, `N₁ * r * S_U.max' ≤ (q ^ b - 1) * (Q + r)`,
  `q ^ b * N ∣ (q ^ b - 1) * (Q + r) - N₁ * r * S_U.max'`, and
  `d_b(C(Q, N)) = ((q ^ b - 1) * (Q + r) - N₁ * r * S_U.max') / (q ^ b * N)` (with matching `ℝ`
  formula using `Real.sqrt Q`).
- When `Even γ`, `k₀ = m`, `r ≤ Q`, `q ^ b * N ∣ (q ^ b - 1) * (Q - r) + N₁ * r * S_U.min'`, and
  `d_b(C(Q, N)) = ((q ^ b - 1) * (Q - r) + N₁ * r * S_U.min') / (q ^ b * N)` (with matching `ℝ`
  formula using `Real.sqrt Q`). -/
theorem bSymbolMinDist_irrCyclicCode_semiprimitive (p : ℕ) [NeZero p] {Fq FQ : Type*}
    [Field Fq] [Fintype Fq] [DecidableEq Fq] [Field FQ] [Fintype FQ] [DecidableEq FQ]
    [Algebra Fq FQ] [CharP FQ p] {N b j γ : ℕ} (hN : N ∣ Fintype.card FQ - 1)
    (hj : 0 < j) (hN1_dvd : n1Param Fq FQ N ∣ p ^ j + 1)
    (hcard : Fintype.card FQ = p ^ (2 * j * γ))
    {α : FQˣ} (hα : IsPrimitiveElem α) (hb1 : 1 ≤ b) (hbm : b ≤ Module.finrank Fq FQ) :
    let q := Fintype.card Fq
    let Q := Fintype.card FQ
    let N₁ := n1Param Fq FQ N
    let r := p ^ (j * γ)
    let S_U : Finset ℕ := Finset.image (fun i : Fin N₁ ↦ (uSet Fq FQ N α b i.1 N₁).card)
      Finset.univ
    have hSU : S_U.Nonempty := Finset.image_nonempty.mpr
      ⟨⟨0, (n1Param_dvd_and_pos Fq FQ hN).2.2.2⟩, Finset.mem_univ _⟩
    (Odd γ ∧ N₁ ≤ r →
      qOrderMod q ((Q - 1) / N) = Module.finrank Fq FQ ∧
      N₁ * r * S_U.max' hSU ≤ (q ^ b - 1) * (Q + r) ∧
      q ^ b * N ∣ (q ^ b - 1) * (Q + r) - N₁ * r * S_U.max' hSU ∧
      TauCeti.bSymbolMinDist b (irrCyclicCode Fq FQ N α : Set (Fin ((Q - 1) / N) → Fq)) =
        ((q ^ b - 1) * (Q + r) - N₁ * r * S_U.max' hSU) / (q ^ b * N) ∧
      (TauCeti.bSymbolMinDist b (irrCyclicCode Fq FQ N α : Set (Fin ((Q - 1) / N) → Fq)) : ℝ) =
        (((q ^ b - 1 : ℕ) : ℝ) * ((Q : ℝ) + Real.sqrt Q) -
          (N₁ : ℝ) * Real.sqrt Q * (S_U.max' hSU : ℝ)) / ((q ^ b * N : ℕ) : ℝ)) ∧
    (Even γ →
      qOrderMod q ((Q - 1) / N) = Module.finrank Fq FQ ∧
      r ≤ Q ∧
      q ^ b * N ∣ (q ^ b - 1) * (Q - r) + N₁ * r * S_U.min' hSU ∧
      TauCeti.bSymbolMinDist b (irrCyclicCode Fq FQ N α : Set (Fin ((Q - 1) / N) → Fq)) =
        ((q ^ b - 1) * (Q - r) + N₁ * r * S_U.min' hSU) / (q ^ b * N) ∧
      (TauCeti.bSymbolMinDist b (irrCyclicCode Fq FQ N α : Set (Fin ((Q - 1) / N) → Fq)) : ℝ) =
        (((q ^ b - 1 : ℕ) : ℝ) * ((Q : ℝ) - Real.sqrt Q) +
          (N₁ : ℝ) * Real.sqrt Q * (S_U.min' hSU : ℝ)) / ((q ^ b * N : ℕ) : ℝ)) := by
  classical
  intro q Q N₁ r S_U hSU
  have hN1_spec := n1Param_dvd_and_pos Fq FQ hN
  have hN1_dvd_Q : N₁ ∣ Q - 1 := hN1_spec.2.2.1
  have hN1_pos : 0 < N₁ := hN1_spec.2.2.2
  have hden : 0 < q ^ b * N := Nat.mul_pos (pow_pos Fintype.card_pos b)
    (pos_of_dvd_card_sub_one hN).1
  have hr_sq : r ^ 2 = Q := by dsimp [r, Q]; rw [hcard, ← pow_mul]; congr 1; ring
  have hsqrt : Real.sqrt (Q : ℝ) = (r : ℝ) := by
    have hr : (Q : ℝ) = (r : ℝ) ^ 2 := by exact_mod_cast hr_sq.symm
    rw [hr, Real.sqrt_sq (Nat.cast_nonneg r)]
  have hmem_class : ∀ i : ℕ, (α : FQ) ^ i ∈ cyclotomicClass FQ N₁ α i := fun i ↦
    (mem_cyclotomicClass_iff hα hN1_dvd_Q).mpr ⟨0, by simp⟩
  have hparts : ∀ β : FQ, β ≠ 0 →
      ∃ i < N₁, β ∈ cyclotomicClass FQ N₁ α i := fun β hβ ↦ by
    have hbi := biUnion_cyclotomicClass_eq_erase_zero hα hN1_dvd_Q
    have hmem : β ∈ (Finset.range N₁).biUnion (cyclotomicClass FQ N₁ α) := by
      rw [hbi]; exact Finset.mem_erase.mpr ⟨hβ, Finset.mem_univ _⟩
    obtain ⟨i, hi, hβi⟩ := Finset.mem_biUnion.mp hmem
    exact ⟨i, Finset.mem_range.mp hi, hβi⟩
  have hdenR : ((q ^ b * N : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden.ne'
  constructor
  · rintro ⟨hγ_odd, hN1_le⟩
    have hthm := bSymbolWeight_irrCyclicWord_semiprimitive p hN hj hN1_dvd hcard
      (fun _ ↦ hN1_le) hα hb1 hbm
    have hk0 : qOrderMod q ((Q - 1) / N) = Module.finrank Fq FQ := hthm.1
    set j₁ : ℕ → ℕ := fun i ↦ (N₁ + N₁ / 2 - i % N₁) % N₁
    set j₂ : ℕ → ℕ := fun i ↦ (N₁ - i % N₁) % N₁
    have finish_odd : ∀ (jfn : ℕ → ℕ) (u : ℕ → ℕ),
        (∀ i < N₁, jfn i < N₁) →
        (∀ k < N₁, ∃ i : Fin N₁, jfn i.1 = k) →
        (∀ i < N₁, (u i : ℝ) = (((q ^ b - 1 : ℕ) : ℝ) * ((Q : ℝ) + Real.sqrt Q) -
          (N₁ : ℝ) * Real.sqrt Q * ((uSet Fq FQ N α b (jfn i) N₁).card : ℝ)) /
            ((q ^ b * N : ℕ) : ℝ)) →
        (∀ i < N₁, ∀ β ∈ cyclotomicClass FQ N₁ α i,
          TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α β) = u i) →
        qOrderMod q ((Q - 1) / N) = Module.finrank Fq FQ ∧
        N₁ * r * S_U.max' hSU ≤ (q ^ b - 1) * (Q + r) ∧
        q ^ b * N ∣ (q ^ b - 1) * (Q + r) - N₁ * r * S_U.max' hSU ∧
        TauCeti.bSymbolMinDist b (irrCyclicCode Fq FQ N α : Set (Fin ((Q - 1) / N) → Fq)) =
          ((q ^ b - 1) * (Q + r) - N₁ * r * S_U.max' hSU) / (q ^ b * N) ∧
        (TauCeti.bSymbolMinDist b (irrCyclicCode Fq FQ N α : Set (Fin ((Q - 1) / N) → Fq)) : ℝ) =
          (((q ^ b - 1 : ℕ) : ℝ) * ((Q : ℝ) + Real.sqrt Q) -
            (N₁ : ℝ) * Real.sqrt Q * (S_U.max' hSU : ℝ)) / ((q ^ b * N : ℕ) : ℝ) := by
      intro jfn u hj_lt hsurj huR hwt
      obtain ⟨k₀, -, hk₀_eq⟩ := Finset.mem_image.mp (S_U.max'_mem hSU)
      obtain ⟨i₀, hi₀_eq⟩ := hsurj k₀.1 k₀.2
      have hcard_i₀ : (uSet Fq FQ N α b (jfn i₀.1) N₁).card = S_U.max' hSU := by
        rw [hi₀_eq, hk₀_eq]
      have hmulZ : ∀ i < N₁, (u i : ℤ) * ((q ^ b * N : ℕ) : ℤ) =
          ((q ^ b - 1 : ℕ) : ℤ) * ((Q : ℤ) + (r : ℤ)) -
            (N₁ : ℤ) * (r : ℤ) * ((uSet Fq FQ N α b (jfn i) N₁).card : ℤ) := fun i hi ↦ by
        apply real_eq_div_to_int_mul hden
        rw [huR i hi, hsqrt]
        push_cast
        rfl
      have hmin_i₀ : ∀ i < N₁, u i₀.1 ≤ u i := fun i hi ↦ by
        have hmem_i : (uSet Fq FQ N α b (jfn i) N₁).card ∈ S_U :=
          Finset.mem_image.mpr ⟨⟨jfn i, hj_lt i hi⟩, Finset.mem_univ _, rfl⟩
        have hle_max : (uSet Fq FQ N α b (jfn i) N₁).card ≤ S_U.max' hSU :=
          S_U.le_max' _ hmem_i
        have hZ1 := hmulZ i₀.1 i₀.2
        have hZ2 := hmulZ i hi
        rw [hcard_i₀] at hZ1
        have hleZ : (u i₀.1 : ℤ) * ((q ^ b * N : ℕ) : ℤ) ≤ (u i : ℤ) * ((q ^ b * N : ℕ) : ℤ) := by
          have hcardZ : ((uSet Fq FQ N α b (jfn i) N₁).card : ℤ) ≤ (S_U.max' hSU : ℤ) := by
            exact_mod_cast hle_max
          have hmul := mul_le_mul_of_nonneg_left hcardZ
            (mul_nonneg (Nat.cast_nonneg N₁) (Nat.cast_nonneg r))
          linarith
        exact Int.ofNat_le.mp (le_of_mul_le_mul_right hleZ (Int.natCast_pos.mpr hden))
      have hdb : TauCeti.bSymbolMinDist b
          (irrCyclicCode Fq FQ N α : Set (Fin ((Q - 1) / N) → Fq)) = u i₀.1 := by
        refine bSymbolMinDist_irrCyclicCode_eq_of_min_weight hN hα hk0 ?_ fun β hβ ↦ ?_
        · exact ⟨(α : FQ) ^ i₀.1, pow_ne_zero _ α.ne_zero,
            hwt i₀.1 i₀.2 _ (hmem_class i₀.1)⟩
        · obtain ⟨i, hi, hβi⟩ := hparts β hβ
          rw [hwt i hi β hβi]
          exact hmin_i₀ i hi
      have hZ0 := hmulZ i₀.1 i₀.2
      rw [hcard_i₀] at hZ0
      have hqb1 : 1 ≤ q ^ b := Nat.one_le_pow b q Fintype.card_pos
      have hle_num : N₁ * r * S_U.max' hSU ≤ (q ^ b - 1) * (Q + r) := by
        have hnn : (0 : ℤ) ≤ (u i₀.1 : ℤ) * ((q ^ b * N : ℕ) : ℤ) :=
          mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hleZ : (N₁ : ℤ) * (r : ℤ) * (S_U.max' hSU : ℤ) ≤
            ((q ^ b - 1 : ℕ) : ℤ) * ((Q : ℤ) + (r : ℤ)) := by linarith
        exact_mod_cast hleZ
      have hnat : u i₀.1 * (q ^ b * N) = (q ^ b - 1) * (Q + r) - N₁ * r * S_U.max' hSU := by
        apply Nat.cast_injective (R := ℤ)
        zify [hle_num]
        exact hZ0
      refine ⟨hk0, hle_num, ⟨u i₀.1, by linarith⟩, ?_, ?_⟩
      · rw [hdb, ← hnat, Nat.mul_div_cancel _ hden]
      · rw [hdb, huR i₀.1 i₀.2, hcard_i₀]
    by_cases hcond : Odd p ∧ Odd ((p ^ j + 1) / N₁)
    · have hj1_lt : ∀ i < N₁, j₁ i < N₁ := fun _ _ ↦ Nat.mod_lt _ hN1_pos
      have hj1_surj : ∀ k < N₁, ∃ i : Fin N₁, j₁ i.1 = k := fun k hk ↦ by
        have hsurj := mod_sub_mod_surj (c := N₁ / 2) hN1_pos ⟨k, hk⟩
        rwa [Nat.mod_eq_of_lt (Nat.div_lt_self hN1_pos one_lt_two)] at hsurj
      have hbr := hthm.2.2.1 ⟨hγ_odd, hcond⟩
      exact finish_odd j₁ _ hj1_lt hj1_surj hbr.2.2.1 hbr.2.2.2.2
    · have hj2_lt : ∀ i < N₁, j₂ i < N₁ := fun _ _ ↦ Nat.mod_lt _ hN1_pos
      have hj2_surj : ∀ k < N₁, ∃ i : Fin N₁, j₂ i.1 = k := fun k hk ↦ by
        simpa [j₂] using mod_sub_mod_surj (c := 0) hN1_pos ⟨k, hk⟩
      have hnot : ¬ (Odd γ ∧ Odd p ∧ Odd ((p ^ j + 1) / N₁)) := fun h ↦ hcond ⟨h.2.1, h.2.2⟩
      have hbr := hthm.2.2.2 hnot
      let num₂ : ℕ → ℤ := fun i ↦ ((q ^ b - 1 : ℕ) : ℤ) * ((Q : ℤ) - (-1 : ℤ) ^ γ * (r : ℤ)) +
        (-1 : ℤ) ^ γ * (N₁ : ℤ) * (r : ℤ) * ((uSet Fq FQ N α b (j₂ i) N₁).card : ℤ)
      let u₂ : ℕ → ℕ := fun i ↦ (num₂ i / ((q ^ b * N : ℕ) : ℤ)).toNat
      have hneg1R : (-1 : ℝ) ^ γ = -1 := hγ_odd.neg_one_pow
      have huR : ∀ i < N₁, (u₂ i : ℝ) =
          (((q ^ b - 1 : ℕ) : ℝ) * ((Q : ℝ) + Real.sqrt Q) -
            (N₁ : ℝ) * Real.sqrt Q * ((uSet Fq FQ N α b (j₂ i) N₁).card : ℝ)) /
              ((q ^ b * N : ℕ) : ℝ) := fun i hi ↦ by
        have h := hbr.2.2.1 i hi
        change (u₂ i : ℝ) = _ at h
        rw [h, hneg1R]
        ring
      exact finish_odd j₂ u₂ hj2_lt hj2_surj huR hbr.2.2.2.2
  · intro hγ_even
    have hN1_le : Odd γ → N₁ ≤ r := fun hodd ↦ absurd hodd (Nat.not_odd_iff_even.mpr hγ_even)
    have hthm := bSymbolWeight_irrCyclicWord_semiprimitive p hN hj hN1_dvd hcard hN1_le hα hb1 hbm
    have hk0 : qOrderMod q ((Q - 1) / N) = Module.finrank Fq FQ := hthm.1
    have hnot : ¬ (Odd γ ∧ Odd p ∧ Odd ((p ^ j + 1) / N₁)) :=
      fun h ↦ (Nat.not_odd_iff_even.mpr hγ_even) h.1
    have hbr := hthm.2.2.2 hnot
    set j₂ : ℕ → ℕ := fun i ↦ (N₁ - i % N₁) % N₁
    have hj2_lt : ∀ i < N₁, j₂ i < N₁ := fun _ _ ↦ Nat.mod_lt _ hN1_pos
    have hj2_surj : ∀ k < N₁, ∃ i : Fin N₁, j₂ i.1 = k := fun k hk ↦ by
      simpa [j₂] using mod_sub_mod_surj (c := 0) hN1_pos ⟨k, hk⟩
    obtain ⟨k₀, -, hk₀_eq⟩ := Finset.mem_image.mp (S_U.min'_mem hSU)
    obtain ⟨i₀, hi₀_eq⟩ := hj2_surj k₀.1 k₀.2
    have hcard_i₀ : (uSet Fq FQ N α b (j₂ i₀.1) N₁).card = S_U.min' hSU := by
      rw [hi₀_eq, hk₀_eq]
    have hneg1 : (-1 : ℤ) ^ γ = 1 := hγ_even.neg_one_pow
    have hneg1R : (-1 : ℝ) ^ γ = 1 := hγ_even.neg_one_pow
    let num₂ : ℕ → ℤ := fun i ↦ ((q ^ b - 1 : ℕ) : ℤ) * ((Q : ℤ) - (-1 : ℤ) ^ γ * (r : ℤ)) +
      (-1 : ℤ) ^ γ * (N₁ : ℤ) * (r : ℤ) * ((uSet Fq FQ N α b (j₂ i) N₁).card : ℤ)
    let u₂ : ℕ → ℕ := fun i ↦ (num₂ i / ((q ^ b * N : ℕ) : ℤ)).toNat
    have huR : ∀ i < N₁, (u₂ i : ℝ) =
        (((q ^ b - 1 : ℕ) : ℝ) * ((Q : ℝ) - Real.sqrt Q) +
          (N₁ : ℝ) * Real.sqrt Q * ((uSet Fq FQ N α b (j₂ i) N₁).card : ℝ)) /
            ((q ^ b * N : ℕ) : ℝ) := fun i hi ↦ by
      have h := hbr.2.2.1 i hi
      change (u₂ i : ℝ) = _ at h
      rw [h, hneg1R]
      ring
    have hmulZ : ∀ i < N₁, (u₂ i : ℤ) * ((q ^ b * N : ℕ) : ℤ) =
        ((q ^ b - 1 : ℕ) : ℤ) * ((Q : ℤ) - (r : ℤ)) +
          (N₁ : ℤ) * (r : ℤ) * ((uSet Fq FQ N α b (j₂ i) N₁).card : ℤ) := fun i hi ↦ by
      apply real_eq_div_to_int_mul hden
      rw [huR i hi, hsqrt]
      push_cast
      rfl
    have hmin_i₀ : ∀ i < N₁, u₂ i₀.1 ≤ u₂ i := fun i hi ↦ by
      have hmem_i : (uSet Fq FQ N α b (j₂ i) N₁).card ∈ S_U :=
        Finset.mem_image.mpr ⟨⟨j₂ i, hj2_lt i hi⟩, Finset.mem_univ _, rfl⟩
      have hmin_le : S_U.min' hSU ≤ (uSet Fq FQ N α b (j₂ i) N₁).card := S_U.min'_le _ hmem_i
      have hZ1 := hmulZ i₀.1 i₀.2
      have hZ2 := hmulZ i hi
      rw [hcard_i₀] at hZ1
      have hleZ : (u₂ i₀.1 : ℤ) * ((q ^ b * N : ℕ) : ℤ) ≤
          (u₂ i : ℤ) * ((q ^ b * N : ℕ) : ℤ) := by
        have hcardZ : (S_U.min' hSU : ℤ) ≤ ((uSet Fq FQ N α b (j₂ i) N₁).card : ℤ) := by
          exact_mod_cast hmin_le
        have hmul := mul_le_mul_of_nonneg_left hcardZ
          (mul_nonneg (Nat.cast_nonneg N₁) (Nat.cast_nonneg r))
        linarith
      exact Int.ofNat_le.mp (le_of_mul_le_mul_right hleZ (Int.natCast_pos.mpr hden))
    have hdb : TauCeti.bSymbolMinDist b
        (irrCyclicCode Fq FQ N α : Set (Fin ((Q - 1) / N) → Fq)) = u₂ i₀.1 := by
      refine bSymbolMinDist_irrCyclicCode_eq_of_min_weight hN hα hk0 ?_ fun β hβ ↦ ?_
      · exact ⟨(α : FQ) ^ i₀.1, pow_ne_zero _ α.ne_zero,
          hbr.2.2.2.2 i₀.1 i₀.2 _ (hmem_class i₀.1)⟩
      · obtain ⟨i, hi, hβi⟩ := hparts β hβ
        rw [hbr.2.2.2.2 i hi β hβi]
        exact hmin_i₀ i hi
    have hr_pos : 0 < r := pow_pos (NeZero.pos p) _
    have hr_le_Q : r ≤ Q := by rw [← hr_sq, sq]; exact Nat.le_mul_of_pos_right r hr_pos
    have hZ0 := hmulZ i₀.1 i₀.2
    rw [hcard_i₀] at hZ0
    have hnat : u₂ i₀.1 * (q ^ b * N) = (q ^ b - 1) * (Q - r) + N₁ * r * S_U.min' hSU := by
      apply Nat.cast_injective (R := ℤ)
      zify [hr_le_Q]
      exact hZ0
    have hdvd : q ^ b * N ∣ (q ^ b - 1) * (Q - r) + N₁ * r * S_U.min' hSU :=
      ⟨u₂ i₀.1, by linarith⟩
    refine ⟨hk0, hr_le_Q, hdvd, ?_, ?_⟩
    · rw [hdb, ← hnat, Nat.mul_div_cancel _ hden]
    · rw [hdb, huR i₀.1 i₀.2, hcard_i₀]

private lemma uSet_card_five_three_eq_ten {α : (GaloisField 2 4)ˣ} (hα : IsPrimitiveElem α)
    (i : ℕ) :
    let _ := Fintype.ofFinite (GaloisField 2 4)
    let _ := Classical.decEq (GaloisField 2 4)
    (uSet (ZMod 2) (GaloisField 2 4) 3 α 5 i 3).card = 10 := by
  classical
  intro _ _
  have hQ : Fintype.card (GaloisField 2 4) = 16 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 4 (by norm_num)]
    norm_num
  have hq : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hm : Module.finrank (ZMod 2) (GaloisField 2 4) = 4 := GaloisField.finrank 2 (by norm_num)
  have hN : 3 ∣ Fintype.card (GaloisField 2 4) - 1 := by rw [hQ]; norm_num
  have hk0 :
      qOrderMod (Fintype.card (ZMod 2)) ((Fintype.card (GaloisField 2 4) - 1) / 3) =
        Module.finrank (ZMod 2) (GaloisField 2 4) :=
    qOrderMod_eq_finrank_of_n1Param_le_sqrt (p := 2) (j := 1) (γ := 2) hN one_pos (by norm_num)
      (by rw [hQ]; norm_num) (by rw [n1Param_def, hQ, hq]; norm_num)
      (fun hodd ↦ absurd hodd (by decide))
  set θ : GaloisField 2 4 := (α : GaloisField 2 4) ^ 3
  have hθ_prim : IsPrimitiveRoot θ 5 := by
    simpa [hQ] using hα.isPrimitiveRoot_pow hN
  have hθ5 : θ ^ 5 = 1 := hθ_prim.pow_eq_one
  have hθ1 : θ ≠ 1 := fun h1 ↦ by
    have hdvd := hθ_prim.dvd_of_pow_eq_one 1 (by simpa using h1)
    omega
  have hpoly : θ ^ 4 + θ ^ 3 + θ ^ 2 + θ + 1 = 0 := by
    have hfac : (θ - 1) * (θ ^ 4 + θ ^ 3 + θ ^ 2 + θ + 1) = 0 := by
      calc (θ - 1) * (θ ^ 4 + θ ^ 3 + θ ^ 2 + θ + 1) = θ ^ 5 - 1 := by ring
        _ = 0 := sub_eq_zero.mpr hθ5
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hθ1)
  have h2 : (2 : GaloisField 2 4) = 0 := CharP.cast_eq_zero _ 2
  have hθ4 : θ ^ 4 = 1 + θ + θ ^ 2 + θ ^ 3 := by
    linear_combination h2 * θ ^ 4 - hpoly
  let eval4 : (Fin 4 → ZMod 2) → GaloisField 2 4 :=
    fun v ↦ ∑ r : Fin 4, algebraMap (ZMod 2) (GaloisField 2 4) (v r) * θ ^ r.1
  have heval4_inj : Function.Injective eval4 := by
    intro v₁ v₂ heq
    have hsub : eval4 (v₁ - v₂) = 0 := by
      simp only [eval4, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr heq
    have hk4 : 4 ≤ qOrderMod (Fintype.card (ZMod 2))
        ((Fintype.card (GaloisField 2 4) - 1) / 3) := by rw [hk0, hm]
    exact sub_eq_zero.mp ((sum_algebraMap_mul_pow_eq_zero_iff hN hα hk4 (v₁ - v₂)).mp hsub)
  have heval4_bij : Function.Bijective eval4 :=
    (Fintype.bijective_iff_injective_and_card eval4).mpr
      ⟨heval4_inj, by rw [Fintype.card_fun, Fintype.card_fin, hq, hQ]; norm_num⟩
  obtain ⟨e4, he4⟩ :
      ∃ e4 : (Fin 4 → ZMod 2) ≃ GaloisField 2 4, ∀ v, e4 v = eval4 v :=
    ⟨Equiv.ofBijective eval4 heval4_bij, fun _ ↦ rfl⟩
  have heval5 : ∀ u : Fin 5 → ZMod 2,
      (∑ r : Fin 5, algebraMap (ZMod 2) (GaloisField 2 4) (u r) * θ ^ r.1) =
        eval4 (fun r : Fin 4 ↦ u r.castSucc + u 4) := fun u ↦ by
    rw [Fin.sum_univ_castSucc]
    change (∑ r : Fin 4, algebraMap (ZMod 2) (GaloisField 2 4) (u r.castSucc) * θ ^ r.1) +
      algebraMap (ZMod 2) (GaloisField 2 4) (u 4) * θ ^ 4 = _
    rw [hθ4]
    have hsum4 : (1 + θ + θ ^ 2 + θ ^ 3 : GaloisField 2 4) = ∑ r : Fin 4, θ ^ r.1 := by
      rw [Fin.sum_univ_four]
      simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, Fin.val_two,
        show ((3 : Fin 4) : ℕ) = 3 by rfl]
    rw [hsum4, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_add, add_mul]
  let pairEquiv : (Fin 5 → ZMod 2) ≃ ZMod 2 × GaloisField 2 4 :=
    { toFun := fun u ↦ (u 4, e4 (fun r : Fin 4 ↦ u r.castSucc + u 4))
      invFun := fun p r ↦ if h : r.1 < 4 then e4.symm p.2 ⟨r.1, h⟩ - p.1 else p.1
      left_inv := fun u ↦ by
        ext r
        rcases lt_or_ge r.1 4 with hr | hr
        · have hsub : e4.symm (e4 (fun k : Fin 4 ↦ u k.castSucc + u 4)) ⟨r.1, hr⟩ =
              u r + u 4 := by
            rw [e4.symm_apply_apply]
            rfl
          dsimp only
          split_ifs with h
          · rw [hsub, add_sub_cancel_right]
          · exact absurd hr h
        · have hr4 : r = 4 := Fin.ext (by have := r.2; omega)
          subst hr4
          dsimp only
          split_ifs with h
          · exact absurd h (by decide)
          · rfl
      right_inv := fun p ↦ by
        have h1 : (if h : (4 : Fin 5).1 < 4 then e4.symm p.2 ⟨(4 : Fin 5).1, h⟩ - p.1
            else p.1) = p.1 := by
          split_ifs with h
          · exact absurd h (by decide)
          · rfl
        have h2 : (fun r : Fin 4 ↦
            (if h : (r.castSucc : Fin 5).1 < 4 then
                e4.symm p.2 ⟨(r.castSucc : Fin 5).1, h⟩ - p.1 else p.1) +
            (if h : (4 : Fin 5).1 < 4 then e4.symm p.2 ⟨(4 : Fin 5).1, h⟩ - p.1
              else p.1)) = e4.symm p.2 := by
          ext r
          have hr4 : (r.castSucc : Fin 5).1 < 4 := r.2
          have h44 : ¬ ((4 : Fin 5).1 < 4) := by decide
          split_ifs
          rw [sub_add_cancel]; rfl
        exact Prod.ext h1 (by dsimp only; rw [h2, e4.apply_symm_apply]) }
  have hu_equiv :
      {u : Fin 5 → ZMod 2 // u ∈ uSet (ZMod 2) (GaloisField 2 4) 3 α 5 i 3} ≃
        ZMod 2 × {y : GaloisField 2 4 // y ∈ cyclotomicClass (GaloisField 2 4) 3 α i} :=
    { toFun := fun ⟨u, hu⟩ ↦
        ⟨(pairEquiv u).1, (pairEquiv u).2, by
          rw [mem_uSet_iff] at hu
          dsimp [pairEquiv]
          rw [he4, ← heval5 u]
          exact hu.2⟩
      invFun := fun ⟨c, ⟨y, hy⟩⟩ ↦
        ⟨pairEquiv.symm (c, y), by
          rw [mem_uSet_iff]
          have hpe := pairEquiv.apply_symm_apply (c, y)
          have hy_eq : eval4 (fun r : Fin 4 ↦
              pairEquiv.symm (c, y) r.castSucc + pairEquiv.symm (c, y) 4) = y := by
            rw [← he4]
            exact congrArg Prod.snd hpe
          have hmem : (∑ r : Fin 5, algebraMap (ZMod 2) (GaloisField 2 4)
              (pairEquiv.symm (c, y) r) * θ ^ r.1) ∈
              cyclotomicClass (GaloisField 2 4) 3 α i := by
            rw [heval5, hy_eq]; exact hy
          refine ⟨fun h0 ↦ ?_, hmem⟩
          rw [h0] at hmem
          simp only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero] at hmem
          rcases (mem_cyclotomicClass_iff hα hN).mp hmem with ⟨t, ht⟩
          exact pow_ne_zero _ α.ne_zero ht.symm⟩
      left_inv := fun ⟨u, _⟩ ↦ Subtype.ext (pairEquiv.symm_apply_apply u)
      right_inv := fun ⟨c, ⟨y, _⟩⟩ ↦ by
        have h1 : (pairEquiv (pairEquiv.symm (c, y))).1 = c :=
          congrArg Prod.fst (pairEquiv.apply_symm_apply (c, y))
        have h2 : (pairEquiv (pairEquiv.symm (c, y))).2 = y :=
          congrArg Prod.snd (pairEquiv.apply_symm_apply (c, y))
        exact Prod.ext h1 (Subtype.ext h2) }
  rw [← Fintype.card_coe, Fintype.card_congr hu_equiv, Fintype.card_prod, Fintype.card_coe,
    card_cyclotomicClass hα hN i, hq, hQ]

/-- **Literal counterexample to unconditioned  (`main.tex:1015–1031`)**: over
`(ZMod 2, GaloisField 2 4)` with `N = 3`, `j = 1`, `γ = 2` (even), and `b = 5 > 4 = m`, all stated
hypotheses hold (`s * m = 4` even, `N₁ = 3 > 2`, `1` least with `2^1 ≡ -1 [MOD 3]`,
`Q = 2^(2 * 1 * 2)`), yet `d_5(C(16, 3)) = 5`, `min_i #U(5, i, 3) = 10`, `96 ∤ 492`, and the
`ℚ`/`ℝ` formula gives `492 / 96 = 41 / 8 ≠ 5` (note truncated `ℕ` division happens to equal `5`,
while exact divisibility and the rational formula fail). -/
theorem thm25_literal_b_gt_m_counterexample :
    let _ := Fintype.ofFinite (GaloisField 2 4)
    let _ := Classical.decEq (GaloisField 2 4)
    Fintype.card (ZMod 2) = 2 ∧
    Fintype.card (GaloisField 2 4) = 2 ^ (2 * 1 * 2) ∧
    Module.finrank (ZMod 2) (GaloisField 2 4) = 4 ∧
    Even (Module.finrank (ZMod 2) (ZMod 2) * Module.finrank (ZMod 2) (GaloisField 2 4)) ∧
    3 ∣ Fintype.card (GaloisField 2 4) - 1 ∧
    2 < n1Param (ZMod 2) (GaloisField 2 4) 3 ∧
    n1Param (ZMod 2) (GaloisField 2 4) 3 ∣ 2 ^ 1 + 1 ∧
    (∀ j' : ℕ, 0 < j' → j' < 1 → ¬ n1Param (ZMod 2) (GaloisField 2 4) 3 ∣ 2 ^ j' + 1) ∧
    Even 2 ∧
    Module.finrank (ZMod 2) (GaloisField 2 4) < 5 ∧
    (∃ α : (GaloisField 2 4)ˣ, IsPrimitiveElem α) ∧
    ∀ α : (GaloisField 2 4)ˣ, IsPrimitiveElem α →
      let N₁ := n1Param (ZMod 2) (GaloisField 2 4) 3
      let S_U : Finset ℕ := Finset.image
        (fun i : Fin N₁ ↦ (uSet (ZMod 2) (GaloisField 2 4) 3 α 5 i.1 N₁).card) Finset.univ
      ∃ hSU : S_U.Nonempty,
        TauCeti.bSymbolMinDist 5 (irrCyclicCode (ZMod 2) (GaloisField 2 4) 3 α :
          Set (Fin ((Fintype.card (GaloisField 2 4) - 1) / 3) → ZMod 2)) = 5 ∧
        S_U.min' hSU = 10 ∧
        ¬ (Fintype.card (ZMod 2) ^ 5 * 3 ∣
          (Fintype.card (ZMod 2) ^ 5 - 1) * (Fintype.card (GaloisField 2 4) - 2 ^ (1 * 2)) +
            N₁ * 2 ^ (1 * 2) * S_U.min' hSU) ∧
        (((Fintype.card (ZMod 2) ^ 5 - 1 : ℚ) *
            ((Fintype.card (GaloisField 2 4) : ℚ) - 2 ^ (1 * 2)) +
          (N₁ : ℚ) * 2 ^ (1 * 2) * (S_U.min' hSU : ℚ)) /
            ((Fintype.card (ZMod 2) ^ 5 * 3 : ℕ) : ℚ)) = 41 / 8 ∧
        (((Fintype.card (ZMod 2) ^ 5 - 1 : ℕ) : ℝ) *
            ((Fintype.card (GaloisField 2 4) : ℝ) -
              Real.sqrt (Fintype.card (GaloisField 2 4))) +
          (N₁ : ℝ) * Real.sqrt (Fintype.card (GaloisField 2 4)) * (S_U.min' hSU : ℝ)) /
            ((Fintype.card (ZMod 2) ^ 5 * 3 : ℕ) : ℝ) = 41 / 8 ∧
        (TauCeti.bSymbolMinDist 5 (irrCyclicCode (ZMod 2) (GaloisField 2 4) 3 α :
          Set (Fin ((Fintype.card (GaloisField 2 4) - 1) / 3) → ZMod 2)) : ℝ) ≠ 41 / 8 := by
  classical
  intro _ _
  have h16 := thm16_literal_b_gt_m_counterexample
  have hQ : Fintype.card (GaloisField 2 4) = 16 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 4 (by norm_num)]
    norm_num
  have hq : Fintype.card (ZMod 2) = 2 := h16.1
  have hm : Module.finrank (ZMod 2) (GaloisField 2 4) = 4 := h16.2.2.1
  have hN : 3 ∣ Fintype.card (GaloisField 2 4) - 1 := h16.2.2.2.2.1
  have hN1 : n1Param (ZMod 2) (GaloisField 2 4) 3 = 3 := by rw [n1Param_def, hQ, hq]; norm_num
  refine ⟨hq, h16.2.1, hm, h16.2.2.2.1, hN, h16.2.2.2.2.2.1, h16.2.2.2.2.2.2.1,
    h16.2.2.2.2.2.2.2.1, by decide, h16.2.2.2.2.2.2.2.2.2.2.1,
    h16.2.2.2.2.2.2.2.2.2.2.2.1, fun α hα ↦ ?_⟩
  intro N₁ S_U
  have hN1_pos : 0 < N₁ := (n1Param_dvd_and_pos (ZMod 2) (GaloisField 2 4) hN).2.2.2
  have hSU : S_U.Nonempty := Finset.image_nonempty.mpr ⟨⟨0, hN1_pos⟩, Finset.mem_univ _⟩
  have hSU_eq : S_U = {10} := by
    ext x
    simp only [S_U, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      exact (congrArg (fun k ↦ (uSet (ZMod 2) (GaloisField 2 4) 3 α 5 i.1 k).card)
        hN1).trans (uSet_card_five_three_eq_ten hα i.1)
    · intro hx
      refine ⟨⟨0, hN1_pos⟩, ?_⟩
      rw [hx]
      exact (congrArg (fun k ↦ (uSet (ZMod 2) (GaloisField 2 4) 3 α 5 0 k).card)
        hN1).trans (uSet_card_five_three_eq_ten hα 0)
  have hmin10 : S_U.min' hSU = 10 :=
    Finset.mem_singleton.mp (hSU_eq.subset (S_U.min'_mem hSU))
  have hk0 :
      qOrderMod (Fintype.card (ZMod 2)) ((Fintype.card (GaloisField 2 4) - 1) / 3) =
        Module.finrank (ZMod 2) (GaloisField 2 4) :=
    qOrderMod_eq_finrank_of_n1Param_le_sqrt (p := 2) (j := 1) (γ := 2) hN one_pos (by norm_num)
      h16.2.1 (by rw [hN1]; norm_num) (fun hodd ↦ absurd hodd (by decide))
  have hinj := irrCyclicWord_injective_of_qOrderMod_eq_finrank hα hN hk0
  have hc1_ne : irrCyclicWord (ZMod 2) (GaloisField 2 4) 3 α 1 ≠ 0 := fun h0 ↦
    one_ne_zero (hinj (h0.trans (map_zero _).symm))
  have hdb5 : TauCeti.bSymbolMinDist 5 (irrCyclicCode (ZMod 2) (GaloisField 2 4) 3 α :
      Set (Fin ((Fintype.card (GaloisField 2 4) - 1) / 3) → ZMod 2)) = 5 := by
    refine bSymbolMinDist_irrCyclicCode_eq_of_min_weight hN hα hk0
      ⟨1, one_ne_zero, (h16.2.2.2.2.2.2.2.2.2.2.2.2 α hα).2.1⟩ fun β hβ ↦ ?_
    by_contra hlt
    have hcβ_ne : irrCyclicWord (ZMod 2) (GaloisField 2 4) 3 α β ≠ 0 := fun h0 ↦
      hβ (hinj (h0.trans (map_zero _).symm))
    have hlen : (Fintype.card (GaloisField 2 4) - 1) / 3 = 5 := by rw [hQ]
    have hlt' : TauCeti.bSymbolWeight 5 (irrCyclicWord (ZMod 2) (GaloisField 2 4) 3 α β) <
        (Fintype.card (GaloisField 2 4) - 1) / 3 := by
      have : TauCeti.bSymbolWeight 5 (irrCyclicWord (ZMod 2) (GaloisField 2 4) 3 α β) < 5 :=
        Nat.lt_of_not_le hlt
      omega
    have hbn := (linearIndependent_cyclicShift_of_bSymbolWeight_lt (by norm_num) hcβ_ne hlt').1
    omega
  have hsqrt : Real.sqrt (Fintype.card (GaloisField 2 4) : ℝ) = 4 := by
    rw [hQ, show ((16 : ℕ) : ℝ) = (4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨hSU, hdb5, hmin10, ?_, ?_, ?_, ?_⟩
  · dsimp only [N₁]; rw [hq, hQ, hN1, hmin10]; norm_num
  · dsimp only [N₁]; rw [hq, hQ, hN1, hmin10]; norm_num
  · dsimp only [N₁]; rw [hsqrt, hq, hQ, hN1, hmin10]; norm_num
  · rw [hdb5]; norm_num

end SemiPrimitiveHierarchy

end Papers.arxiv_2203_11567

