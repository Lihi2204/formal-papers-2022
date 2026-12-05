module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Konan, "A Bijective Proof of a
   Generalization of the Non-Negative Crank-Odd Mex Identity", arXiv:2203.04267,
   https://arxiv.org/abs/2203.04267, DOI: https://doi.org/10.37236/11472. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_04267.MainBijection

import PaperLib.Combinatorics.Young.RowLens

/-!
# Bijective Proof of Corollary 1.11 (`Φ'_j / Ψ'_j` and Frobenius Top-Row Shift)

This module formalizes Section 5 and Corollary 1.11 for Isaac Konan, *A Bijective Proof of a
Generalization of the
Non-Negative Crank-Odd Mex Identity* (`arXiv:2203.04267`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `psiPrimeFrobDiagram`, `phiPrimeFrobDiagram`, `notAvoidsFrobeniusTopEquiv`,
  `notAvoidsFrobPairEquiv`: Frobenius top-row shift bijection `ψ'_j / φ'_j` between `ℱ̄_j` and
  `{Δ_{j, 1}} × ℱ_{j + 1}`.
- `pairPrimeWeight`, `pairPrimeLen`, `phiPrimeStep`, `psiPrimeStep`, `phiPrimePairMap`,
  `psiPrimePairMap`, `phiPrimePairEquiv`: maps `Φ'_j` and `Ψ'_j` transported from `Φ_{j + 1}`
  and `Ψ_{j + 1}`, with weight, length, and small-part (`r ≤ j`) conservation laws.
- `phiPrimeDiagramEquiv`, `phiPrimePartEquiv`, `phiPrimePartHasPartEquiv`,
  `bijective_cor_mainbis`, `card_not_isOddMexPart_and_hasPart_eq`: graded bijections between
  `ℳ̄_j` and `ℱ̄_j` and Corollary 1.11 (`|ℳ̄_j(n)| = |ℱ̄_j(n)|`).
- `ex_cor_bijection`: non-vacuity evaluations on `(5, 3, 2, 2) ⊢ 12` (`j = 2`) and
  `(4, 3, 2) ⊢ 9` (`j = 1`).

## Source correspondence

Source file: `main.tex` (lines 202–204, 584–602):
-  (lines 202–204): `bijective_cor_mainbis`,
  `card_not_isOddMexPart_and_hasPart_eq`.
-  (lines 584–602): Lemma 5.1 (`psiPrimeFrobDiagram`,
  `phiPrimeFrobDiagram`, `notAvoidsFrobeniusTopEquiv`, `notAvoidsFrobPairEquiv`) and `Φ'_j`/`Ψ'_j`
  (`pairPrimeWeight`, `pairPrimeLen`, `phiPrimeStep`, `psiPrimeStep`, `phiPrimePairMap`,
  `psiPrimePairMap`, `phiPrimePairEquiv`, `phiPrimeDiagramEquiv`, `phiPrimePartEquiv`,
  `phiPrimePartHasPartEquiv`).

## Formalization Notes

In Section 5 (, `main.tex`, line 601), "Similarly, $\Phi'_j$ is
obtained by $\Psi_j$ by replacing $2k$'' by $2k+1$''" intends $\Psi'_j$ for the first map.
-/

public section

namespace Papers.arxiv_2203_04267

open YoungDiagram Nat.Partition
open scoped BigOperators Finset

/-! ### Frobenius Top-Row Shift Bijection between `ℱ̄_j` and `{Δ_{j, 1}} × ℱ_{j + 1}` -/

private def psiPrimeFrobRow (j : ℕ) (la : YoungDiagram) (i : ℕ) : ℕ :=
  if i < la.frobeniusCritIdx j - 1 then la.rowLen i + 1 else la.rowLen (i + 1)

private theorem psiPrimeFrobRow_anti (j : ℕ) (la : YoungDiagram) :
    Antitone (psiPrimeFrobRow j la) := fun a b hab ↦ by
  dsimp only [psiPrimeFrobRow]
  by_cases ha : a < la.frobeniusCritIdx j - 1 <;>
    by_cases hb : b < la.frobeniusCritIdx j - 1 <;> simp only [ha, hb, ↓reduceIte]
  · exact Nat.add_le_add_right (la.rowLen_anti a b hab) 1
  · exact (la.rowLen_anti a (b + 1) (by omega)).trans (Nat.le_succ _)
  · omega
  · exact la.rowLen_anti (a + 1) (b + 1) (by omega)

private theorem psiPrimeFrobRow_fin_anti (j : ℕ) (la : YoungDiagram) :
    Antitone (fun i : Fin (la.colLen 0 - 1) ↦ psiPrimeFrobRow j la i) :=
  fun _ _ hij ↦ psiPrimeFrobRow_anti j la hij

/-- Forward diagram transformation sending `λ ∈ ℱ̄_j` to `μ ∈ ℱ_{j + 1}` by removing row
`d_j^λ - 1` (of length `d_j^λ + j`) and adding `1` to each strictly preceding row. -/
def psiPrimeFrobDiagram (j : ℕ) (la : YoungDiagram) : YoungDiagram :=
  ofRowLensFin (fun i : Fin (la.colLen 0 - 1) ↦ psiPrimeFrobRow j la i)
    (psiPrimeFrobRow_fin_anti j la)

/-- Definitional characterization of `psiPrimeFrobDiagram` via `ofRowLensFin`. -/
theorem psiPrimeFrobDiagram_def (j : ℕ) (la : YoungDiagram)
    (h : Antitone fun i : Fin (la.colLen 0 - 1) ↦
      if (i : ℕ) < la.frobeniusCritIdx j - 1 then la.rowLen i + 1 else la.rowLen (i + 1)) :
    psiPrimeFrobDiagram j la = ofRowLensFin (fun i : Fin (la.colLen 0 - 1) ↦
      if (i : ℕ) < la.frobeniusCritIdx j - 1 then la.rowLen i + 1 else la.rowLen (i + 1))
      h := by rfl

/-- Piecewise 0-indexed row-length formula for `psiPrimeFrobDiagram j la`. -/
theorem rowLen_psiPrimeFrobDiagram (j : ℕ) (la : YoungDiagram) (i : ℕ) :
    (psiPrimeFrobDiagram j la).rowLen i =
      if i < la.frobeniusCritIdx j - 1 then la.rowLen i + 1 else la.rowLen (i + 1) := by
  by_cases hi : i < la.colLen 0 - 1
  · exact rowLen_ofRowLensFin _ (psiPrimeFrobRow_fin_anti j la) ⟨i, hi⟩
  · rw [psiPrimeFrobDiagram, rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hi)]
    have hle := frobeniusCritIdx_le_colLen_zero la j
    rw [ite_eq_right_iff.mpr fun h ↦ by omega]
    exact (rowLen_eq_zero_of_colLen_le (by omega : la.colLen 0 ≤ i + 1)).symm

/-- Number of rows `(psiPrimeFrobDiagram j la).colLen 0 = la.colLen 0 - 1` on `ℱ̄_j`. -/
theorem colLen_zero_psiPrimeFrobDiagram {j : ℕ} {la : YoungDiagram}
    (hla : ¬ la.AvoidsFrobeniusTop j) :
    (psiPrimeFrobDiagram j la).colLen 0 = la.colLen 0 - 1 := by
  obtain ⟨hd_pos, _⟩ := (not_avoidsFrobeniusTop_iff la j).mp hla
  have hd_le := frobeniusCritIdx_le_colLen_zero la j
  refine le_antisymm (colLen_zero_ofRowLensFin_le _ _) ?_
  rcases Nat.eq_zero_or_pos (la.colLen 0 - 1) with h0 | hpos
  · omega
  · have hrow_pos : 0 < (psiPrimeFrobDiagram j la).rowLen (la.colLen 0 - 2) := by
      rw [rowLen_psiPrimeFrobDiagram]; split_ifs
      · omega
      · exact mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega))
    have := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hrow_pos); omega

/-- Weight conservation `(psiPrimeFrobDiagram j la).card + (j + 1) = la.card` on `ℱ̄_j`. -/
theorem card_psiPrimeFrobDiagram {j : ℕ} {la : YoungDiagram}
    (hla : ¬ la.AvoidsFrobeniusTop j) :
    (psiPrimeFrobDiagram j la).card + (j + 1) = la.card := by
  obtain ⟨hd_pos, hd_eq⟩ := (not_avoidsFrobeniusTop_iff la j).mp hla
  have hd_le := frobeniusCritIdx_le_colLen_zero la j
  rw [psiPrimeFrobDiagram, card_ofRowLensFin _ (psiPrimeFrobRow_fin_anti j la),
    Fin.sum_univ_eq_sum_range (psiPrimeFrobRow j la), card_eq_sum_range_rowLen la le_rfl]
  set d := la.frobeniusCritIdx j
  have h1 : ∑ x ∈ Finset.range (la.colLen 0 - 1), psiPrimeFrobRow j la x =
      ∑ x ∈ Finset.range (d - 1), (la.rowLen x + 1) +
        ∑ x ∈ Finset.Ico (d - 1) (la.colLen 0 - 1), la.rowLen (x + 1) := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : d - 1 ≤ la.colLen 0 - 1)]; congr 1
    · exact Finset.sum_congr rfl fun x hx ↦ by
        have hx' := Finset.mem_range.mp hx; dsimp only [psiPrimeFrobRow]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hx' h]
    · exact Finset.sum_congr rfl fun x hx ↦ by
        have hx' := Finset.mem_Ico.mp hx; dsimp only [psiPrimeFrobRow]
        rw [ite_eq_right_iff.mpr fun h ↦ by omega]
  have h2 : ∑ x ∈ Finset.range (d - 1), (la.rowLen x + 1) =
      (∑ x ∈ Finset.range (d - 1), la.rowLen x) + (d - 1) := by simp [Finset.sum_add_distrib]
  have h3 : ∑ x ∈ Finset.Ico (d - 1) (la.colLen 0 - 1), la.rowLen (x + 1) =
      ∑ y ∈ Finset.Ico d (la.colLen 0), la.rowLen y :=
    Finset.sum_bij (fun x _ ↦ x + 1) (fun _ hx ↦ by rw [Finset.mem_Ico] at hx ⊢; omega)
      (fun _ _ _ _ h ↦ by omega) (fun y hy ↦ ⟨y - 1, Finset.mem_Ico.mpr
        ⟨by rw [Finset.mem_Ico] at hy; omega, by rw [Finset.mem_Ico] at hy; omega⟩,
        by rw [Finset.mem_Ico] at hy; omega⟩) (fun _ _ ↦ rfl)
  have h4 : ∑ x ∈ Finset.range (la.colLen 0), la.rowLen x =
      (∑ x ∈ Finset.range (d - 1), la.rowLen x) + la.rowLen (d - 1) +
        ∑ y ∈ Finset.Ico d (la.colLen 0), la.rowLen y := by
    rw [← Finset.sum_range_add_sum_Ico _ hd_le, show d = (d - 1) + 1 by omega,
      Finset.sum_range_succ, Nat.add_sub_cancel]
  rw [h1, h2, h3, h4, hd_eq]; omega

/-- Weight conservation `(shiftedStaircase j 1).card + (psiPrimeFrobDiagram j la).card = la.card`
on `ℱ̄_j`. -/
theorem card_shiftedStaircase_add_psiPrimeFrobDiagram {j : ℕ} {la : YoungDiagram}
    (hla : ¬ la.AvoidsFrobeniusTop j) :
    (shiftedStaircase j 1).card + (psiPrimeFrobDiagram j la).card = la.card := by
  have := card_psiPrimeFrobDiagram hla; rw [card_shiftedStaircase_eq]; omega

/-- Critical-index shift `(psiPrimeFrobDiagram j la).frobeniusCritIdx (j + 1) =
la.frobeniusCritIdx j - 1` on `ℱ̄_j`. -/
theorem frobeniusCritIdx_psiPrimeFrobDiagram {j : ℕ} {la : YoungDiagram}
    (hla : ¬ la.AvoidsFrobeniusTop j) :
    (psiPrimeFrobDiagram j la).frobeniusCritIdx (j + 1) = la.frobeniusCritIdx j - 1 := by
  obtain ⟨hd_pos, hd_eq⟩ := (not_avoidsFrobeniusTop_iff la j).mp hla
  have hup := (frobeniusCritIdx_bounds la j).2
  refine le_antisymm ?_ ?_
  · by_contra! hlt; have hle := lt_frobeniusCritIdx_iff_le_rowLen.mp hlt
    rw [rowLen_psiPrimeFrobDiagram, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _),
      Nat.sub_add_cancel hd_pos] at hle; omega
  · rcases (by omega : la.frobeniusCritIdx j = 1 ∨ 2 ≤ la.frobeniusCritIdx j) with hd1 | hd2
    · omega
    · suffices la.frobeniusCritIdx j - 2 < (psiPrimeFrobDiagram j la).frobeniusCritIdx (j + 1) by
        omega
      rw [lt_frobeniusCritIdx_iff_le_rowLen, rowLen_psiPrimeFrobDiagram,
        ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
      have := la.rowLen_anti (la.frobeniusCritIdx j - 2) (la.frobeniusCritIdx j - 1) (by omega)
      omega

/-- Target membership `(psiPrimeFrobDiagram j la).AvoidsFrobeniusTop (j + 1)` on `ℱ̄_j`. -/
theorem avoidsFrobeniusTop_psiPrimeFrobDiagram {j : ℕ} {la : YoungDiagram}
    (hla : ¬ la.AvoidsFrobeniusTop j) :
    (psiPrimeFrobDiagram j la).AvoidsFrobeniusTop (j + 1) := by
  obtain ⟨hd_pos, hd_eq⟩ := (not_avoidsFrobeniusTop_iff la j).mp hla
  rw [avoidsFrobeniusTop_iff_strict, frobeniusCritIdx_psiPrimeFrobDiagram hla]; intro _
  rw [rowLen_psiPrimeFrobDiagram, ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
  have := la.rowLen_anti (la.frobeniusCritIdx j - 1 - 1) (la.frobeniusCritIdx j - 1) (by omega)
  omega

/-- Small-part multiplicity preservation `(psiPrimeFrobDiagram j la).rowMult r = la.rowMult r`
for all `r ≤ j` on `ℱ̄_j`. -/
theorem rowMult_psiPrimeFrobDiagram_of_le {j : ℕ} {la : YoungDiagram}
    (hla : ¬ la.AvoidsFrobeniusTop j) {r : ℕ} (hr : r ≤ j) :
    (psiPrimeFrobDiagram j la).rowMult r = la.rowMult r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · simp
  · obtain ⟨hd_pos, hd_eq⟩ := (not_avoidsFrobeniusTop_iff la j).mp hla
    have hd_le := frobeniusCritIdx_le_colLen_zero la j
    rw [rowMult_def, colLen_zero_psiPrimeFrobDiagram hla, rowMult_def]
    refine Finset.card_bij (fun i _ ↦ i + 1) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_range, rowLen_psiPrimeFrobDiagram] at hi ⊢
      have hni : ¬ i < la.frobeniusCritIdx j - 1 := fun hlt ↦ by
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h] at hi
        have := la.rowLen_anti i (la.frobeniusCritIdx j - 1) (by omega); omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hni] at hi; exact ⟨by omega, hi.2⟩
    · simp only [Finset.mem_filter, Finset.mem_range] at hk
      have hkd : la.frobeniusCritIdx j ≤ k := by
        by_contra! hlt; have := la.rowLen_anti k (la.frobeniusCritIdx j - 1) (by omega); omega
      refine ⟨k - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
      rw [rowLen_psiPrimeFrobDiagram, ite_eq_right_iff.mpr fun h ↦ by omega,
        show k - 1 + 1 = k by omega, hk.2]

private def phiPrimeFrobRow (j : ℕ) (μ : YoungDiagram) (i : ℕ) : ℕ :=
  if i < μ.frobeniusCritIdx (j + 1) then μ.rowLen i - 1
  else if i = μ.frobeniusCritIdx (j + 1) then μ.frobeniusCritIdx (j + 1) + j + 1
  else μ.rowLen (i - 1)

private theorem phiPrimeFrobRow_fin_anti {j : ℕ} {μ : YoungDiagram}
    (hμ : μ.AvoidsFrobeniusTop (j + 1)) :
    Antitone (fun i : Fin (μ.colLen 0 + 1) ↦ phiPrimeFrobRow j μ i) := by
  refine Fin.antitone_iff_succ_le.mpr fun u ↦ ?_
  dsimp only [phiPrimeFrobRow, Fin.val_castSucc, Fin.val_succ]
  have hstrict := (avoidsFrobeniusTop_iff_strict μ (j + 1)).mp hμ
  have hup := (frobeniusCritIdx_bounds μ (j + 1)).2
  split_ifs <;> try omega
  · have := μ.rowLen_anti u (u + 1) (Nat.le_succ _); omega
  · have hgt := hstrict (by omega : 0 < μ.frobeniusCritIdx (j + 1))
    rw [show (u : ℕ) = μ.frobeniusCritIdx (j + 1) - 1 by omega]; omega
  · rw [show (u : ℕ) = μ.frobeniusCritIdx (j + 1) by omega, Nat.add_sub_cancel]; omega
  · rw [Nat.add_sub_cancel]; exact μ.rowLen_anti ((u : ℕ) - 1) u (Nat.sub_le _ _)

/-- Inverse diagram transformation sending `μ ∈ ℱ_{j + 1}` to `λ ∈ ℱ̄_j` by subtracting `1`
from the first `d_{j + 1}^μ` rows and inserting a row of length `d_{j + 1}^μ + j + 1`. -/
def phiPrimeFrobDiagram (j : ℕ) (μ : YoungDiagram) : YoungDiagram :=
  if hμ : μ.AvoidsFrobeniusTop (j + 1) then
    ofRowLensFin (fun i : Fin (μ.colLen 0 + 1) ↦ phiPrimeFrobRow j μ i)
      (phiPrimeFrobRow_fin_anti hμ)
  else μ

/-- On `¬ μ.AvoidsFrobeniusTop (j + 1)`, `phiPrimeFrobDiagram j μ` reduces to `μ`. -/
theorem phiPrimeFrobDiagram_of_not_avoids (j : ℕ) {μ : YoungDiagram}
    (hμ : ¬ μ.AvoidsFrobeniusTop (j + 1)) : phiPrimeFrobDiagram j μ = μ := by
  change (if h : μ.AvoidsFrobeniusTop (j + 1) then _ else μ) = μ; split_ifs; rfl

/-- Piecewise 0-indexed row-length formula for `phiPrimeFrobDiagram j μ` on `ℱ_{j + 1}`. -/
theorem rowLen_phiPrimeFrobDiagram (j : ℕ) {μ : YoungDiagram}
    (hμ : μ.AvoidsFrobeniusTop (j + 1)) (i : ℕ) :
    (phiPrimeFrobDiagram j μ).rowLen i =
      if i < μ.frobeniusCritIdx (j + 1) then μ.rowLen i - 1
      else if i = μ.frobeniusCritIdx (j + 1) then μ.frobeniusCritIdx (j + 1) + j + 1
      else μ.rowLen (i - 1) := by
  have hdef : phiPrimeFrobDiagram j μ =
      ofRowLensFin (fun u : Fin (μ.colLen 0 + 1) ↦ phiPrimeFrobRow j μ u)
        (phiPrimeFrobRow_fin_anti hμ) := by
    change (if h' : μ.AvoidsFrobeniusTop (j + 1) then _ else μ) = _; split_ifs; rfl
  rw [hdef]; have hd_le := frobeniusCritIdx_le_colLen_zero μ (j + 1)
  by_cases hi : i < μ.colLen 0 + 1
  · exact rowLen_ofRowLensFin _ (phiPrimeFrobRow_fin_anti hμ) ⟨i, hi⟩
  · rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)]
    split_ifs <;> first | omega |
      exact (rowLen_eq_zero_of_colLen_le (by omega : μ.colLen 0 ≤ i - 1)).symm

/-- Critical-index shift `(phiPrimeFrobDiagram j μ).frobeniusCritIdx j =
μ.frobeniusCritIdx (j + 1) + 1` on `ℱ_{j + 1}`. -/
theorem frobeniusCritIdx_phiPrimeFrobDiagram {j : ℕ} {μ : YoungDiagram}
    (hμ : μ.AvoidsFrobeniusTop (j + 1)) :
    (phiPrimeFrobDiagram j μ).frobeniusCritIdx j = μ.frobeniusCritIdx (j + 1) + 1 := by
  have hup := (frobeniusCritIdx_bounds μ (j + 1)).2
  refine le_antisymm ?_ ?_
  · by_contra! hlt; have hle := lt_frobeniusCritIdx_iff_le_rowLen.mp hlt
    rw [rowLen_phiPrimeFrobDiagram j hμ, ite_eq_right_iff.mpr fun h ↦ by omega,
      ite_eq_right_iff.mpr fun h ↦ by omega, Nat.add_sub_cancel] at hle; omega
  · suffices μ.frobeniusCritIdx (j + 1) < (phiPrimeFrobDiagram j μ).frobeniusCritIdx j by omega
    rw [lt_frobeniusCritIdx_iff_le_rowLen, rowLen_phiPrimeFrobDiagram j hμ,
      ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; omega

/-- Target membership `¬ (phiPrimeFrobDiagram j μ).AvoidsFrobeniusTop j` on `ℱ_{j + 1}`. -/
theorem not_avoidsFrobeniusTop_phiPrimeFrobDiagram {j : ℕ} {μ : YoungDiagram}
    (hμ : μ.AvoidsFrobeniusTop (j + 1)) :
    ¬ (phiPrimeFrobDiagram j μ).AvoidsFrobeniusTop j := by
  rw [not_avoidsFrobeniusTop_iff, frobeniusCritIdx_phiPrimeFrobDiagram hμ, Nat.add_sub_cancel,
    rowLen_phiPrimeFrobDiagram j hμ, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; exact ⟨by omega, by omega⟩

/-- Left-inverse identity `phiPrimeFrobDiagram j (psiPrimeFrobDiagram j la) = la` on `ℱ̄_j`. -/
theorem phiPrimeFrobDiagram_psiPrimeFrobDiagram {j : ℕ} {la : YoungDiagram}
    (hla : ¬ la.AvoidsFrobeniusTop j) :
    phiPrimeFrobDiagram j (psiPrimeFrobDiagram j la) = la := by
  obtain ⟨hd_pos, hd_eq⟩ := (not_avoidsFrobeniusTop_iff la j).mp hla
  refine rowLen_injective (funext fun i ↦ ?_)
  rw [rowLen_phiPrimeFrobDiagram j (avoidsFrobeniusTop_psiPrimeFrobDiagram hla),
    frobeniusCritIdx_psiPrimeFrobDiagram hla]
  split_ifs with h1 h2
  · rw [rowLen_psiPrimeFrobDiagram, ite_eq_left_iff.mpr fun h ↦ absurd h1 h, Nat.add_sub_cancel]
  · subst h2; omega
  · rw [rowLen_psiPrimeFrobDiagram, ite_eq_right_iff.mpr fun h ↦ by omega,
      show i - 1 + 1 = i by omega]

/-- Right-inverse identity
`psiPrimeFrobDiagram j (phiPrimeFrobDiagram j μ) = μ` on `ℱ_{j + 1}`. -/
theorem psiPrimeFrobDiagram_phiPrimeFrobDiagram {j : ℕ} {μ : YoungDiagram}
    (hμ : μ.AvoidsFrobeniusTop (j + 1)) :
    psiPrimeFrobDiagram j (phiPrimeFrobDiagram j μ) = μ := by
  refine rowLen_injective (funext fun i ↦ ?_)
  rw [rowLen_psiPrimeFrobDiagram, frobeniusCritIdx_phiPrimeFrobDiagram hμ, Nat.add_sub_cancel]
  split_ifs with hi
  · rw [rowLen_phiPrimeFrobDiagram j hμ, ite_eq_left_iff.mpr fun h ↦ absurd hi h]
    have hle := lt_frobeniusCritIdx_iff_le_rowLen.mp hi; omega
  · rw [rowLen_phiPrimeFrobDiagram j hμ, ite_eq_right_iff.mpr fun h ↦ by omega,
      ite_eq_right_iff.mpr fun h ↦ by omega, Nat.add_sub_cancel]

/-- Number of rows `(phiPrimeFrobDiagram j μ).colLen 0 = μ.colLen 0 + 1` on `ℱ_{j + 1}`. -/
theorem colLen_zero_phiPrimeFrobDiagram {j : ℕ} {μ : YoungDiagram}
    (hμ : μ.AvoidsFrobeniusTop (j + 1)) :
    (phiPrimeFrobDiagram j μ).colLen 0 = μ.colLen 0 + 1 := by
  have hnot := not_avoidsFrobeniusTop_phiPrimeFrobDiagram hμ
  have hc := colLen_zero_psiPrimeFrobDiagram hnot
  rw [psiPrimeFrobDiagram_phiPrimeFrobDiagram hμ] at hc
  have := (not_avoidsFrobeniusTop_iff (phiPrimeFrobDiagram j μ) j).mp hnot
  have := frobeniusCritIdx_le_colLen_zero (phiPrimeFrobDiagram j μ) j; omega

/-- Weight conservation `(phiPrimeFrobDiagram j μ).card = μ.card + (j + 1)` on `ℱ_{j + 1}`. -/
theorem card_phiPrimeFrobDiagram {j : ℕ} {μ : YoungDiagram}
    (hμ : μ.AvoidsFrobeniusTop (j + 1)) :
    (phiPrimeFrobDiagram j μ).card = μ.card + (j + 1) := by
  have hc := card_psiPrimeFrobDiagram (not_avoidsFrobeniusTop_phiPrimeFrobDiagram hμ)
  rwa [psiPrimeFrobDiagram_phiPrimeFrobDiagram hμ, eq_comm] at hc

/-- Weight conservation `(phiPrimeFrobDiagram j μ).card = (shiftedStaircase j 1).card + μ.card`
on `ℱ_{j + 1}`. -/
theorem card_phiPrimeFrobDiagram_eq_add_shiftedStaircase {j : ℕ} {μ : YoungDiagram}
    (hμ : μ.AvoidsFrobeniusTop (j + 1)) :
    (phiPrimeFrobDiagram j μ).card = (shiftedStaircase j 1).card + μ.card := by
  have := card_phiPrimeFrobDiagram hμ; rw [card_shiftedStaircase_eq]; omega

/-- Small-part multiplicity preservation `(phiPrimeFrobDiagram j μ).rowMult r = μ.rowMult r`
for all `r ≤ j` on `ℱ_{j + 1}`. -/
theorem rowMult_phiPrimeFrobDiagram_of_le {j : ℕ} {μ : YoungDiagram}
    (hμ : μ.AvoidsFrobeniusTop (j + 1)) {r : ℕ} (hr : r ≤ j) :
    (phiPrimeFrobDiagram j μ).rowMult r = μ.rowMult r := by
  have hm := rowMult_psiPrimeFrobDiagram_of_le (not_avoidsFrobeniusTop_phiPrimeFrobDiagram hμ) hr
  rwa [psiPrimeFrobDiagram_phiPrimeFrobDiagram hμ, eq_comm] at hm

/-- Diagram-level bijection between `ℱ̄_j` and `ℱ_{j + 1}`. -/
def notAvoidsFrobeniusTopEquiv (j : ℕ) :
    {la : YoungDiagram // ¬ la.AvoidsFrobeniusTop j} ≃
      {μ : YoungDiagram // μ.AvoidsFrobeniusTop (j + 1)} where
  toFun la := ⟨psiPrimeFrobDiagram j la.1, avoidsFrobeniusTop_psiPrimeFrobDiagram la.2⟩
  invFun μ := ⟨phiPrimeFrobDiagram j μ.1, not_avoidsFrobeniusTop_phiPrimeFrobDiagram μ.2⟩
  left_inv la := Subtype.ext (phiPrimeFrobDiagram_psiPrimeFrobDiagram la.2)
  right_inv μ := Subtype.ext (psiPrimeFrobDiagram_phiPrimeFrobDiagram μ.2)
/-- Underlying diagram of `notAvoidsFrobeniusTopEquiv j la`. -/
@[simp] theorem notAvoidsFrobeniusTopEquiv_apply_coe (j : ℕ)
    (la : {la : YoungDiagram // ¬ la.AvoidsFrobeniusTop j}) :
    (notAvoidsFrobeniusTopEquiv j la : YoungDiagram) = psiPrimeFrobDiagram j la.1 := by rfl
/-- Underlying diagram of `(notAvoidsFrobeniusTopEquiv j).symm μ`. -/
@[simp] theorem notAvoidsFrobeniusTopEquiv_symm_apply_coe (j : ℕ)
    (μ : {μ : YoungDiagram // μ.AvoidsFrobeniusTop (j + 1)}) :
    ((notAvoidsFrobeniusTopEquiv j).symm μ : YoungDiagram) = phiPrimeFrobDiagram j μ.1 := by rfl

/-- Pair-level bijection between `ℱ̄_j` and `{Δ_{j, 1}} × ℱ_{j + 1}`. -/
def notAvoidsFrobPairEquiv (j : ℕ) :
    {la : YoungDiagram // ¬ la.AvoidsFrobeniusTop j} ≃
      {p : YoungDiagram × YoungDiagram //
        p.1 = shiftedStaircase j 1 ∧ p.2.AvoidsFrobeniusTop (j + 1)} where
  toFun la := ⟨(shiftedStaircase j 1, psiPrimeFrobDiagram j la.1),
    rfl, avoidsFrobeniusTop_psiPrimeFrobDiagram la.2⟩
  invFun p := ⟨phiPrimeFrobDiagram j p.1.2, not_avoidsFrobeniusTop_phiPrimeFrobDiagram p.2.2⟩
  left_inv la := Subtype.ext (phiPrimeFrobDiagram_psiPrimeFrobDiagram la.2)
  right_inv p := Subtype.ext (Prod.ext p.2.1.symm (psiPrimeFrobDiagram_phiPrimeFrobDiagram p.2.2))
/-- First component of `notAvoidsFrobPairEquiv j la`. -/
@[simp] theorem notAvoidsFrobPairEquiv_apply_fst (j : ℕ)
    (la : {la : YoungDiagram // ¬ la.AvoidsFrobeniusTop j}) :
    (notAvoidsFrobPairEquiv j la).1.1 = shiftedStaircase j 1 := by rfl
/-- Second component of `notAvoidsFrobPairEquiv j la`. -/
@[simp] theorem notAvoidsFrobPairEquiv_apply_snd (j : ℕ)
    (la : {la : YoungDiagram // ¬ la.AvoidsFrobeniusTop j}) :
    (notAvoidsFrobPairEquiv j la).1.2 = psiPrimeFrobDiagram j la.1 := by rfl
/-- Underlying diagram of `(notAvoidsFrobPairEquiv j).symm p`. -/
@[simp] theorem notAvoidsFrobPairEquiv_symm_apply_coe (j : ℕ)
    (p : {p : YoungDiagram × YoungDiagram //
      p.1 = shiftedStaircase j 1 ∧ p.2.AvoidsFrobeniusTop (j + 1)}) :
    ((notAvoidsFrobPairEquiv j).symm p : YoungDiagram) = phiPrimeFrobDiagram j p.1.2 := by rfl

/-- Weight preservation under `notAvoidsFrobPairEquiv`. -/
theorem card_notAvoidsFrobPairEquiv (j : ℕ)
    (la : {la : YoungDiagram // ¬ la.AvoidsFrobeniusTop j}) :
    (notAvoidsFrobPairEquiv j la).1.1.card + (notAvoidsFrobPairEquiv j la).1.2.card =
      la.1.card := by
  rw [notAvoidsFrobPairEquiv_apply_fst, notAvoidsFrobPairEquiv_apply_snd]
  exact card_shiftedStaircase_add_psiPrimeFrobDiagram la.2
/-- Length preservation under `notAvoidsFrobPairEquiv`. -/
theorem colLen_zero_notAvoidsFrobPairEquiv (j : ℕ)
    (la : {la : YoungDiagram // ¬ la.AvoidsFrobeniusTop j}) :
    (notAvoidsFrobPairEquiv j la).1.1.colLen 0 +
        (notAvoidsFrobPairEquiv j la).1.2.colLen 0 = la.1.colLen 0 := by
  obtain ⟨hd_pos, _⟩ := (not_avoidsFrobeniusTop_iff la.1 j).mp la.2
  have hd_le := frobeniusCritIdx_le_colLen_zero la.1 j
  rw [notAvoidsFrobPairEquiv_apply_fst, notAvoidsFrobPairEquiv_apply_snd,
    colLen_zero_shiftedStaircase, colLen_zero_psiPrimeFrobDiagram la.2]; omega
/-- Small-part multiplicity preservation (`r ≤ j`) under `notAvoidsFrobPairEquiv`. -/
theorem rowMult_notAvoidsFrobPairEquiv_of_le (j : ℕ)
    (la : {la : YoungDiagram // ¬ la.AvoidsFrobeniusTop j}) {r : ℕ} (hr : r ≤ j) :
    (notAvoidsFrobPairEquiv j la).1.2.rowMult r = la.1.rowMult r := by
  rw [notAvoidsFrobPairEquiv_apply_snd]; exact rowMult_psiPrimeFrobDiagram_of_le la.2 hr
/-- Part-`j` containment preservation under `notAvoidsFrobPairEquiv`. -/
theorem hasPartDiagram_notAvoidsFrobPairEquiv_iff (j : ℕ)
    (la : {la : YoungDiagram // ¬ la.AvoidsFrobeniusTop j}) :
    hasPartDiagram (notAvoidsFrobPairEquiv j la).1.2 j ↔ hasPartDiagram la.1 j := by
  rw [hasPartDiagram_iff, hasPartDiagram_iff, rowMult_notAvoidsFrobPairEquiv_of_le j la le_rfl]

/-! ### Maps `Φ'_j` and `Ψ'_j` via `j + 1` Transport -/

/-- Total weight `(shiftedStaircase j (2 * p.1 + 1)).card + p.2.card` of `(Δ_{j, 2k + 1}, γ)`. -/
def pairPrimeWeight (j : ℕ) (p : ℕ × YoungDiagram) : ℕ :=
  (shiftedStaircase j (2 * p.1 + 1)).card + p.2.card
/-- Definitional unfolding of `pairPrimeWeight`. -/
theorem pairPrimeWeight_def (j : ℕ) (p : ℕ × YoungDiagram) :
    pairPrimeWeight j p = (shiftedStaircase j (2 * p.1 + 1)).card + p.2.card := by rfl
/-- Evaluation of `pairPrimeWeight` on `(k, γ)`. -/
@[simp, grind =] theorem pairPrimeWeight_mk (j k : ℕ) (γ : YoungDiagram) :
    pairPrimeWeight j (k, γ) = (shiftedStaircase j (2 * k + 1)).card + γ.card := by rfl
/-- Splitting identity `pairPrimeWeight j p = j + 1 + pairWeight (j + 1) p`. -/
theorem pairPrimeWeight_eq_add (j : ℕ) (p : ℕ × YoungDiagram) :
    pairPrimeWeight j p = j + 1 + pairWeight (j + 1) p := by
  rw [pairPrimeWeight_def, pairWeight_def, show 2 * p.1 + 1 = 1 + 2 * p.1 by omega,
    shiftedStaircase_add j 1 (2 * p.1), card_joinParts, card_shiftedStaircase_eq j 1,
    show 1 * (1 + 1) / 2 + j * 1 = j + 1 by omega]; omega

/-- Total length `(2 * p.1 + 1) + p.2.colLen 0` of `(Δ_{j, 2k + 1}, γ)`. -/
def pairPrimeLen (p : ℕ × YoungDiagram) : ℕ := (2 * p.1 + 1) + p.2.colLen 0
/-- Definitional unfolding of `pairPrimeLen`. -/
theorem pairPrimeLen_def (p : ℕ × YoungDiagram) :
    pairPrimeLen p = (2 * p.1 + 1) + p.2.colLen 0 := by rfl
/-- Evaluation of `pairPrimeLen` on `(k, γ)`. -/
@[simp, grind =] theorem pairPrimeLen_mk (k : ℕ) (γ : YoungDiagram) :
    pairPrimeLen (k, γ) = (2 * k + 1) + γ.colLen 0 := by rfl
/-- Splitting identity `pairPrimeLen p = 1 + pairLen p`. -/
theorem pairPrimeLen_eq_add (p : ℕ × YoungDiagram) : pairPrimeLen p = 1 + pairLen p := by
  rw [pairPrimeLen_def, pairLen_def]; omega

/-- Single-step forward map `φ'_j` on `(k, γ)`, defined as `phiStep (j + 1)`. -/
def phiPrimeStep (j : ℕ) (p : ℕ × YoungDiagram) : ℕ × YoungDiagram := phiStep (j + 1) p
/-- Definitional unfolding of `phiPrimeStep`. -/
theorem phiPrimeStep_def (j : ℕ) (p : ℕ × YoungDiagram) :
    phiPrimeStep j p = phiStep (j + 1) p := by rfl
/-- Weight conservation `pairPrimeWeight j (phiPrimeStep j p) = pairPrimeWeight j p`. -/
@[simp] theorem pairPrimeWeight_phiPrimeStep (j : ℕ) (p : ℕ × YoungDiagram) :
    pairPrimeWeight j (phiPrimeStep j p) = pairPrimeWeight j p := by
  rw [phiPrimeStep_def, pairPrimeWeight_eq_add, pairPrimeWeight_eq_add, pairWeight_phiStep]
/-- Length conservation `pairPrimeLen (phiPrimeStep j p) = pairPrimeLen p`. -/
@[simp] theorem pairPrimeLen_phiPrimeStep (j : ℕ) (p : ℕ × YoungDiagram) :
    pairPrimeLen (phiPrimeStep j p) = pairPrimeLen p := by
  rw [phiPrimeStep_def, pairPrimeLen_eq_add, pairPrimeLen_eq_add, pairLen_phiStep]
/-- Small-part multiplicity conservation `(phiPrimeStep j p).2.rowMult r = p.2.rowMult r`
for `r ≤ j`. -/
theorem rowMult_phiPrimeStep_of_le (j : ℕ) (p : ℕ × YoungDiagram) {r : ℕ} (hr : r ≤ j) :
    (phiPrimeStep j p).2.rowMult r = p.2.rowMult r := by
  rw [phiPrimeStep_def]; exact rowMult_phiStep_of_le (j + 1) p (Nat.le_succ_of_le hr)

/-- Single-step backward map `ψ'_j` on `(k, μ)`, defined as `psiStep (j + 1)`. -/
def psiPrimeStep (j : ℕ) (p : ℕ × YoungDiagram) : ℕ × YoungDiagram := psiStep (j + 1) p
/-- Definitional unfolding of `psiPrimeStep`. -/
theorem psiPrimeStep_def (j : ℕ) (p : ℕ × YoungDiagram) :
    psiPrimeStep j p = psiStep (j + 1) p := by rfl
/-- Weight conservation `pairPrimeWeight j (psiPrimeStep j p) = pairPrimeWeight j p`. -/
@[simp] theorem pairPrimeWeight_psiPrimeStep (j : ℕ) (p : ℕ × YoungDiagram) :
    pairPrimeWeight j (psiPrimeStep j p) = pairPrimeWeight j p := by
  rw [psiPrimeStep_def, pairPrimeWeight_eq_add, pairPrimeWeight_eq_add, pairWeight_psiStep]
/-- Length conservation `pairPrimeLen (psiPrimeStep j p) = pairPrimeLen p`. -/
@[simp] theorem pairPrimeLen_psiPrimeStep (j : ℕ) (p : ℕ × YoungDiagram) :
    pairPrimeLen (psiPrimeStep j p) = pairPrimeLen p := by
  rw [psiPrimeStep_def, pairPrimeLen_eq_add, pairPrimeLen_eq_add, pairLen_psiStep]
/-- Small-part multiplicity conservation `(psiPrimeStep j p).2.rowMult r = p.2.rowMult r`
for `r ≤ j`. -/
theorem rowMult_psiPrimeStep_of_le (j : ℕ) (p : ℕ × YoungDiagram) {r : ℕ} (hr : r ≤ j) :
    (psiPrimeStep j p).2.rowMult r = p.2.rowMult r := by
  rw [psiPrimeStep_def]; exact rowMult_psiStep_of_le (j + 1) p (Nat.le_succ_of_le hr)

/-- Forward bijection map `Φ'_j` sending `(k, γ)` to the stopping diagram in `ℱ_{j + 1}`. -/
def phiPrimePairMap (j k : ℕ) (la : YoungDiagram) : YoungDiagram := phiPairMap (j + 1) k la
/-- Definitional unfolding of `phiPrimePairMap`. -/
theorem phiPrimePairMap_def (j k : ℕ) (la : YoungDiagram) :
    phiPrimePairMap j k la = phiPairMap (j + 1) k la := by rfl
/-- Backward bijection map `Ψ'_j` sending `μ ∈ ℱ_{j + 1}` to its stopping pair `(k, γ)`. -/
def psiPrimePairMap (j : ℕ) (μ : YoungDiagram) : ℕ × YoungDiagram := psiPairMap (j + 1) μ
/-- Definitional unfolding of `psiPrimePairMap`. -/
theorem psiPrimePairMap_def (j : ℕ) (μ : YoungDiagram) :
    psiPrimePairMap j μ = psiPairMap (j + 1) μ := by rfl

private theorem not_hasPart_shift {la : YoungDiagram} {j k : ℕ}
    (h : ¬ hasPartDiagram la (j + 2 * k + 2)) : ¬ hasPartDiagram la (1 + (j + 1) + 2 * k) := by
  rwa [show 1 + (j + 1) + 2 * k = j + 2 * k + 2 by omega]

/-- Target membership `(phiPrimePairMap j k la).AvoidsFrobeniusTop (j + 1)`. -/
theorem avoidsFrobeniusTop_phiPrimePairMap (j k : ℕ) {la : YoungDiagram}
    (hnot : ¬ hasPartDiagram la (j + 2 * k + 2)) :
    (phiPrimePairMap j k la).AvoidsFrobeniusTop (j + 1) := by
  rw [phiPrimePairMap_def]; exact (phiIterCount_spec (j + 1) k (not_hasPart_shift hnot)).2.1

/-- Weight conservation `(shiftedStaircase j 1).card + (phiPrimePairMap j k la).card =
(shiftedStaircase j (2 * k + 1)).card + la.card`. -/
theorem card_phiPrimePairMap (j k : ℕ) {la : YoungDiagram}
    (hnot : ¬ hasPartDiagram la (j + 2 * k + 2)) :
    (shiftedStaircase j 1).card + (phiPrimePairMap j k la).card =
      (shiftedStaircase j (2 * k + 1)).card + la.card := by
  rw [phiPrimePairMap_def, card_phiPairMap (j + 1) k (not_hasPart_shift hnot),
    card_shiftedStaircase_eq j 1]
  have hpw := pairPrimeWeight_eq_add j (k, la); rw [pairPrimeWeight_mk, pairWeight_mk] at hpw
  omega

/-- Length conservation `1 + (phiPrimePairMap j k la).colLen 0 = (2 * k + 1) + la.colLen 0`. -/
theorem colLen_zero_phiPrimePairMap (j k : ℕ) {la : YoungDiagram}
    (hnot : ¬ hasPartDiagram la (j + 2 * k + 2)) :
    1 + (phiPrimePairMap j k la).colLen 0 = (2 * k + 1) + la.colLen 0 := by
  rw [phiPrimePairMap_def, colLen_zero_phiPairMap (j + 1) k (not_hasPart_shift hnot)]; omega

/-- Small-part multiplicity conservation under `phiPrimePairMap` (`r ≤ j`). -/
theorem rowMult_phiPrimePairMap_of_le (j k : ℕ) (la : YoungDiagram) {r : ℕ} (hr : r ≤ j) :
    (phiPrimePairMap j k la).rowMult r = la.rowMult r := by
  rw [phiPrimePairMap_def]; exact rowMult_phiPairMap_of_le (j + 1) k la (Nat.le_succ_of_le hr)

/-- Stopping-state membership `¬ hasPartDiagram (psiPrimePairMap j μ).2
(j + 2 * (psiPrimePairMap j μ).1 + 2)` on `ℱ_{j + 1}`. -/
theorem not_hasPartDiagram_psiPrimePairMap (j : ℕ) {μ : YoungDiagram}
    (hμ : μ.AvoidsFrobeniusTop (j + 1)) :
    ¬ hasPartDiagram (psiPrimePairMap j μ).2 (j + 2 * (psiPrimePairMap j μ).1 + 2) := by
  rw [psiPrimePairMap_def, show j + 2 * (psiPairMap (j + 1) μ).1 + 2 =
    1 + (j + 1) + 2 * (psiPairMap (j + 1) μ).1 by omega]
  exact (psiIterCount_spec (j + 1) hμ).1

/-- Weight conservation `pairPrimeWeight j (psiPrimePairMap j μ) =
(shiftedStaircase j 1).card + μ.card`. -/
theorem pairPrimeWeight_psiPrimePairMap (j : ℕ) (μ : YoungDiagram) :
    pairPrimeWeight j (psiPrimePairMap j μ) = (shiftedStaircase j 1).card + μ.card := by
  rw [psiPrimePairMap_def, pairPrimeWeight_eq_add, pairWeight_def, pairWeight_psiPairMap,
    card_shiftedStaircase_eq]; omega

/-- Length conservation `pairPrimeLen (psiPrimePairMap j μ) = 1 + μ.colLen 0`. -/
theorem pairPrimeLen_psiPrimePairMap (j : ℕ) (μ : YoungDiagram) :
    pairPrimeLen (psiPrimePairMap j μ) = 1 + μ.colLen 0 := by
  rw [psiPrimePairMap_def, pairPrimeLen_eq_add, pairLen_def, pairLen_psiPairMap]

/-- Small-part multiplicity conservation under `psiPrimePairMap` (`r ≤ j`). -/
theorem rowMult_psiPrimePairMap_of_le (j : ℕ) (μ : YoungDiagram) {r : ℕ} (hr : r ≤ j) :
    (psiPrimePairMap j μ).2.rowMult r = μ.rowMult r := by
  rw [psiPrimePairMap_def]; exact rowMult_psiPairMap_of_le (j + 1) μ (Nat.le_succ_of_le hr)

/-- Left-inverse identity `psiPrimePairMap j (phiPrimePairMap j k la) = (k, la)`. -/
theorem psiPrimePairMap_phiPrimePairMap (j k : ℕ) {la : YoungDiagram}
    (hnot : ¬ hasPartDiagram la (j + 2 * k + 2)) :
    psiPrimePairMap j (phiPrimePairMap j k la) = (k, la) := by
  rw [psiPrimePairMap_def, phiPrimePairMap_def]
  exact (psiPairMap_phiPairMap (j + 1) k (not_hasPart_shift hnot)).2

/-- Right-inverse identity `phiPrimePairMap j (psiPrimePairMap j μ).1 ... = μ`. -/
theorem phiPrimePairMap_psiPrimePairMap (j : ℕ) {μ : YoungDiagram}
    (hμ : μ.AvoidsFrobeniusTop (j + 1)) :
    phiPrimePairMap j (psiPrimePairMap j μ).1 (psiPrimePairMap j μ).2 = μ := by
  rw [phiPrimePairMap_def, psiPrimePairMap_def]; exact (phiPairMap_psiPairMap (j + 1) hμ).2

private def primeIdxShiftEquiv (j : ℕ) :
    (Σ k : ℕ, {γ : YoungDiagram // ¬ hasPartDiagram γ (j + 2 * k + 2)}) ≃
      (Σ k : ℕ, {la : YoungDiagram // ¬ hasPartDiagram la (1 + (j + 1) + 2 * k)}) where
  toFun x := ⟨x.1, x.2.1, not_hasPart_shift x.2.2⟩
  invFun x := ⟨x.1, x.2.1,
    by rw [show j + 2 * x.1 + 2 = 1 + (j + 1) + 2 * x.1 by omega]; exact x.2.2⟩
  left_inv _ := by rfl
  right_inv _ := by rfl

private def prodAvoidsEquiv (j : ℕ) :
    {μ : YoungDiagram // μ.AvoidsFrobeniusTop (j + 1)} ≃
      {p : YoungDiagram × YoungDiagram //
        p.1 = shiftedStaircase j 1 ∧ p.2.AvoidsFrobeniusTop (j + 1)} where
  toFun μ := ⟨(shiftedStaircase j 1, μ.1), rfl, μ.2⟩
  invFun p := ⟨p.1.2, p.2.2⟩
  left_inv _ := by rfl
  right_inv p := Subtype.ext (Prod.ext p.2.1.symm rfl)

/-- Bijection between pairs `(k, γ)` representing `(Δ_{j, 2k + 1}, γ)` with
`¬ hasPartDiagram γ (j + 2 * k + 2)` and `{Δ_{j, 1}} × ℱ_{j + 1}`, transported from
`phiPairEquiv (j + 1)`. -/
def phiPrimePairEquiv (j : ℕ) :
    (Σ k : ℕ, {γ : YoungDiagram // ¬ hasPartDiagram γ (j + 2 * k + 2)}) ≃
      {p : YoungDiagram × YoungDiagram //
        p.1 = shiftedStaircase j 1 ∧ p.2.AvoidsFrobeniusTop (j + 1)} :=
  ((primeIdxShiftEquiv j).trans (phiPairEquiv (j + 1))).trans (prodAvoidsEquiv j)
/-- First component of `phiPrimePairEquiv j x`. -/
@[simp] theorem phiPrimePairEquiv_apply_fst (j : ℕ)
    (x : Σ k : ℕ, {γ : YoungDiagram // ¬ hasPartDiagram γ (j + 2 * k + 2)}) :
    (phiPrimePairEquiv j x).1.1 = shiftedStaircase j 1 := by rfl
/-- Second component of `phiPrimePairEquiv j x`. -/
@[simp] theorem phiPrimePairEquiv_apply_snd (j : ℕ)
    (x : Σ k : ℕ, {γ : YoungDiagram // ¬ hasPartDiagram γ (j + 2 * k + 2)}) :
    (phiPrimePairEquiv j x).1.2 = phiPrimePairMap j x.1 x.2.1 := by
  change (phiPairEquiv (j + 1) (primeIdxShiftEquiv j x) : YoungDiagram) = _
  rw [phiPairEquiv_apply_coe]; rfl
/-- First component of `(phiPrimePairEquiv j).symm p`. -/
@[simp] theorem phiPrimePairEquiv_symm_fst (j : ℕ)
    (p : {p : YoungDiagram × YoungDiagram //
      p.1 = shiftedStaircase j 1 ∧ p.2.AvoidsFrobeniusTop (j + 1)}) :
    ((phiPrimePairEquiv j).symm p).1 = (psiPrimePairMap j p.1.2).1 := by
  change ((phiPairEquiv (j + 1)).symm ((prodAvoidsEquiv j).symm p)).1 = _
  rw [phiPairEquiv_symm_fst]; rfl
/-- Second component of `(phiPrimePairEquiv j).symm p`. -/
@[simp] theorem phiPrimePairEquiv_symm_snd_coe (j : ℕ)
    (p : {p : YoungDiagram × YoungDiagram //
      p.1 = shiftedStaircase j 1 ∧ p.2.AvoidsFrobeniusTop (j + 1)}) :
    (((phiPrimePairEquiv j).symm p).2 : YoungDiagram) = (psiPrimePairMap j p.1.2).2 := by
  change (((phiPairEquiv (j + 1)).symm ((prodAvoidsEquiv j).symm p)).2 : YoungDiagram) = _
  rw [phiPairEquiv_symm_snd_coe]; rfl

/-- Weight conservation under `phiPrimePairEquiv`. -/
theorem card_phiPrimePairEquiv (j : ℕ)
    (x : Σ k : ℕ, {γ : YoungDiagram // ¬ hasPartDiagram γ (j + 2 * k + 2)}) :
    (phiPrimePairEquiv j x).1.1.card + (phiPrimePairEquiv j x).1.2.card =
      (shiftedStaircase j (2 * x.1 + 1)).card + x.2.1.card := by
  rw [phiPrimePairEquiv_apply_fst, phiPrimePairEquiv_apply_snd]
  exact card_phiPrimePairMap j x.1 x.2.2
/-- Length conservation under `phiPrimePairEquiv`. -/
theorem colLen_zero_phiPrimePairEquiv (j : ℕ)
    (x : Σ k : ℕ, {γ : YoungDiagram // ¬ hasPartDiagram γ (j + 2 * k + 2)}) :
    (phiPrimePairEquiv j x).1.1.colLen 0 + (phiPrimePairEquiv j x).1.2.colLen 0 =
      (2 * x.1 + 1) + x.2.1.colLen 0 := by
  rw [phiPrimePairEquiv_apply_fst, phiPrimePairEquiv_apply_snd, colLen_zero_shiftedStaircase]
  exact colLen_zero_phiPrimePairMap j x.1 x.2.2
/-- Small-part multiplicity preservation (`r ≤ j`) under `phiPrimePairEquiv`. -/
theorem rowMult_phiPrimePairEquiv_of_le (j : ℕ)
    (x : Σ k : ℕ, {γ : YoungDiagram // ¬ hasPartDiagram γ (j + 2 * k + 2)})
    {r : ℕ} (hr : r ≤ j) : (phiPrimePairEquiv j x).1.2.rowMult r = x.2.1.rowMult r := by
  rw [phiPrimePairEquiv_apply_snd]; exact rowMult_phiPrimePairMap_of_le j x.1 x.2.1 hr

/-! ### Bijective Proof of Corollary 1.11 (`ℳ̄_j` to `ℱ̄_j`) -/

/-- Weight-, length-, and small-part-preserving bijection between `ℳ̄_j` and `ℱ̄_j`. -/
noncomputable def phiPrimeDiagramEquiv (j : ℕ) :
    {la : YoungDiagram // ¬ la.IsOddMexFrom j} ≃
      {ν : YoungDiagram // ¬ ν.AvoidsFrobeniusTop j} :=
  ((evenMexDiagramEquiv j).trans (phiPrimePairEquiv j)).trans (notAvoidsFrobPairEquiv j).symm
/-- Underlying diagram of `phiPrimeDiagramEquiv j la`. -/
@[simp] theorem phiPrimeDiagramEquiv_apply_coe (j : ℕ)
    (la : {la : YoungDiagram // ¬ la.IsOddMexFrom j}) :
    (phiPrimeDiagramEquiv j la : YoungDiagram) = phiPrimeFrobDiagram j
      (phiPrimePairMap j (evenMexDiagramEquiv j la).1 (evenMexDiagramEquiv j la).2.1) := by
  change ((notAvoidsFrobPairEquiv j).symm
    (phiPrimePairEquiv j (evenMexDiagramEquiv j la)) : YoungDiagram) = _
  rw [notAvoidsFrobPairEquiv_symm_apply_coe, phiPrimePairEquiv_apply_snd]
/-- Underlying diagram of `(phiPrimeDiagramEquiv j).symm ν`. -/
@[simp] theorem phiPrimeDiagramEquiv_symm_apply_coe (j : ℕ)
    (ν : {ν : YoungDiagram // ¬ ν.AvoidsFrobeniusTop j}) :
    ((phiPrimeDiagramEquiv j).symm ν : YoungDiagram) = joinParts
      (shiftedStaircase j (2 * (psiPrimePairMap j (psiPrimeFrobDiagram j ν.1)).1 + 1))
      (psiPrimePairMap j (psiPrimeFrobDiagram j ν.1)).2 := by
  change ((evenMexDiagramEquiv j).symm
    ((phiPrimePairEquiv j).symm (notAvoidsFrobPairEquiv j ν)) : YoungDiagram) = _
  rw [evenMexDiagramEquiv_symm_apply_coe, phiPrimePairEquiv_symm_snd_coe,
    phiPrimePairEquiv_symm_fst, notAvoidsFrobPairEquiv_apply_snd]

/-- Weight preservation `(phiPrimeDiagramEquiv j la).1.card = la.1.card`. -/
theorem card_phiPrimeDiagramEquiv (j : ℕ) (la : {la : YoungDiagram // ¬ la.IsOddMexFrom j}) :
    (phiPrimeDiagramEquiv j la).1.card = la.1.card := by
  rw [phiPrimeDiagramEquiv_apply_coe, card_phiPrimeFrobDiagram_eq_add_shiftedStaircase
      (avoidsFrobeniusTop_phiPrimePairMap j _ (evenMexDiagramEquiv j la).2.2),
    card_phiPrimePairMap j _ (evenMexDiagramEquiv j la).2.2, ← card_evenMexDiagramEquiv j la]
/-- Length preservation `(phiPrimeDiagramEquiv j la).1.colLen 0 = la.1.colLen 0`. -/
theorem colLen_zero_phiPrimeDiagramEquiv (j : ℕ)
    (la : {la : YoungDiagram // ¬ la.IsOddMexFrom j}) :
    (phiPrimeDiagramEquiv j la).1.colLen 0 = la.1.colLen 0 := by
  rw [phiPrimeDiagramEquiv_apply_coe, colLen_zero_phiPrimeFrobDiagram
      (avoidsFrobeniusTop_phiPrimePairMap j _ (evenMexDiagramEquiv j la).2.2),
    add_comm, colLen_zero_phiPrimePairMap j _ (evenMexDiagramEquiv j la).2.2,
    ← colLen_zero_evenMexDiagramEquiv j la]
/-- Small-part multiplicity preservation (`r ≤ j`) under `phiPrimeDiagramEquiv`. -/
theorem rowMult_phiPrimeDiagramEquiv_of_le (j : ℕ)
    (la : {la : YoungDiagram // ¬ la.IsOddMexFrom j}) {r : ℕ} (hr : r ≤ j) :
    (phiPrimeDiagramEquiv j la).1.rowMult r = la.1.rowMult r := by
  rw [phiPrimeDiagramEquiv_apply_coe, rowMult_phiPrimeFrobDiagram_of_le
      (avoidsFrobeniusTop_phiPrimePairMap j _ (evenMexDiagramEquiv j la).2.2) hr,
    rowMult_phiPrimePairMap_of_le j _ _ hr, rowMult_evenMexDiagramEquiv_of_le j la hr]
/-- Part-`j` containment preservation under `phiPrimeDiagramEquiv`. -/
theorem hasPartDiagram_phiPrimeDiagramEquiv_iff (j : ℕ)
    (la : {la : YoungDiagram // ¬ la.IsOddMexFrom j}) :
    hasPartDiagram (phiPrimeDiagramEquiv j la).1 j ↔ hasPartDiagram la.1 j := by
  rw [hasPartDiagram_iff, hasPartDiagram_iff, rowMult_phiPrimeDiagramEquiv_of_le j la le_rfl]

/-- Graded bijection between `ℳ̄_j` and `ℱ̄_j` on partitions of `n`. -/
noncomputable def phiPrimePartEquiv (j n : ℕ) :
    {p : n.Partition // ¬ IsOddMexPart p j} ≃
      {p : n.Partition // ¬ AvoidsFrobPart p j} where
  toFun p :=
    let la : {la : YoungDiagram // ¬ la.IsOddMexFrom j} :=
      ⟨ofPartition p.1, fun h ↦ p.2 ((isOddMexPart_ofPartition p.1 j).mp h)⟩
    let ν := phiPrimeDiagramEquiv j la
    have hc : ν.1.card = n := (card_phiPrimeDiagramEquiv j la).trans (card_ofPartition p.1)
    ⟨ν.1.toPartition hc, fun h ↦ ν.2 ((avoidsFrobPart_toPartition ν.1 hc j).mp h)⟩
  invFun q :=
    let ν : {ν : YoungDiagram // ¬ ν.AvoidsFrobeniusTop j} :=
      ⟨ofPartition q.1, fun h ↦ q.2 ((avoidsFrobPart_ofPartition q.1 j).mp h)⟩
    let la := (phiPrimeDiagramEquiv j).symm ν
    have hc : la.1.card = n := by
      have h := card_phiPrimeDiagramEquiv j la
      rw [(phiPrimeDiagramEquiv j).apply_symm_apply] at h
      exact h.symm.trans (card_ofPartition q.1)
    ⟨la.1.toPartition hc, fun h ↦ la.2 ((isOddMexPart_toPartition la.1 hc j).mp h)⟩
  left_inv _ := Subtype.ext <| ofPartition_injective <| by
    dsimp only; simp only [ofPartition_toPartition, Subtype.eta, Equiv.symm_apply_apply]
  right_inv _ := Subtype.ext <| ofPartition_injective <| by
    dsimp only; simp only [ofPartition_toPartition, Subtype.eta, Equiv.apply_symm_apply]
/-- Young diagram of `phiPrimePartEquiv j n p`. -/
@[simp] theorem ofPartition_phiPrimePartEquiv_apply (j n : ℕ)
    (p : {p : n.Partition // ¬ IsOddMexPart p j}) :
    ofPartition (phiPrimePartEquiv j n p : n.Partition) =
      (phiPrimeDiagramEquiv j ⟨ofPartition p.1,
        fun h ↦ p.2 ((isOddMexPart_ofPartition p.1 j).mp h)⟩).1 := by
  simp only [phiPrimePartEquiv, Equiv.coe_fn_mk, ofPartition_toPartition]
/-- Young diagram of `(phiPrimePartEquiv j n).symm q`. -/
@[simp] theorem ofPartition_phiPrimePartEquiv_symm_apply (j n : ℕ)
    (q : {p : n.Partition // ¬ AvoidsFrobPart p j}) :
    ofPartition ((phiPrimePartEquiv j n).symm q : n.Partition) =
      ((phiPrimeDiagramEquiv j).symm ⟨ofPartition q.1,
        fun h ↦ q.2 ((avoidsFrobPart_ofPartition q.1 j).mp h)⟩).1 := by
  simp only [phiPrimePartEquiv, Equiv.coe_fn_symm_mk, ofPartition_toPartition]
/-- Part-`j` containment preservation under `phiPrimePartEquiv j n`. -/
theorem hasPart_phiPrimePartEquiv_iff (j n : ℕ)
    (p : {p : n.Partition // ¬ IsOddMexPart p j}) :
    hasPart (phiPrimePartEquiv j n p : n.Partition) j ↔ hasPart p.1 j := by
  rw [← hasPartDiagram_ofPartition, ofPartition_phiPrimePartEquiv_apply,
    hasPartDiagram_phiPrimeDiagramEquiv_iff, hasPartDiagram_ofPartition]

/-- Graded bijection between `ℳ̄_j ∩ 𝒫̄_j` and `ℱ̄_j ∩ 𝒫̄_j` on partitions of `n`. -/
noncomputable def phiPrimePartHasPartEquiv (j n : ℕ) :
    {p : n.Partition // ¬ IsOddMexPart p j ∧ hasPart p j} ≃
      {p : n.Partition // ¬ AvoidsFrobPart p j ∧ hasPart p j} where
  toFun p := let q := phiPrimePartEquiv j n ⟨p.1, p.2.1⟩
    ⟨q.1, q.2, (hasPart_phiPrimePartEquiv_iff j n ⟨p.1, p.2.1⟩).mpr p.2.2⟩
  invFun q := let p := (phiPrimePartEquiv j n).symm ⟨q.1, q.2.1⟩
    ⟨p.1, p.2, by have h := hasPart_phiPrimePartEquiv_iff j n p
                  rw [(phiPrimePartEquiv j n).apply_symm_apply] at h; exact h.mp q.2.2⟩
  left_inv p := Subtype.ext <|
    congrArg (Subtype.val : {q : n.Partition // ¬ IsOddMexPart q j} → n.Partition)
      ((phiPrimePartEquiv j n).symm_apply_apply ⟨p.1, p.2.1⟩)
  right_inv q := Subtype.ext <|
    congrArg (Subtype.val : {p : n.Partition // ¬ AvoidsFrobPart p j} → n.Partition)
      ((phiPrimePartEquiv j n).apply_symm_apply ⟨q.1, q.2.1⟩)
/-- Underlying partition of `phiPrimePartHasPartEquiv j n p`. -/
@[simp] theorem phiPrimePartHasPartEquiv_apply_coe (j n : ℕ)
    (p : {p : n.Partition // ¬ IsOddMexPart p j ∧ hasPart p j}) :
    (phiPrimePartHasPartEquiv j n p : n.Partition) =
      (phiPrimePartEquiv j n ⟨p.1, p.2.1⟩ : n.Partition) := by rfl
/-- Underlying partition of `(phiPrimePartHasPartEquiv j n).symm q`. -/
@[simp] theorem phiPrimePartHasPartEquiv_symm_apply_coe (j n : ℕ)
    (q : {p : n.Partition // ¬ AvoidsFrobPart p j ∧ hasPart p j}) :
    ((phiPrimePartHasPartEquiv j n).symm q : n.Partition) =
      ((phiPrimePartEquiv j n).symm ⟨q.1, q.2.1⟩ : n.Partition) := by rfl

/-- Bijective equinumerosity between partitions of `n` in `ℳ̄_j` and `ℱ̄_j`. -/
theorem bijective_cor_mainbis (j n : ℕ) :
    #{p : n.Partition | ¬ IsOddMexPart p j} = #{p : n.Partition | ¬ AvoidsFrobPart p j} := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (phiPrimePartEquiv j n)

/-- Bijective equinumerosity between partitions of `n` in `ℳ̄_j ∩ 𝒫̄_j` and `ℱ̄_j ∩ 𝒫̄_j`. -/
theorem card_not_isOddMexPart_and_hasPart_eq (j n : ℕ) :
    #{p : n.Partition | ¬ IsOddMexPart p j ∧ hasPart p j} =
      #{p : n.Partition | ¬ AvoidsFrobPart p j ∧ hasPart p j} := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (phiPrimePartHasPartEquiv j n)

/-! ### Concrete Non-Vacuity Witnesses -/

private def vecAt' {m : ℕ} (f : Fin m → ℕ) (i : ℕ) : ℕ :=
  if hi : i < m then f ⟨i, hi⟩ else 0
private theorem rowLen_ofRowLensFin_eq_vecAt' {m : ℕ} (f : Fin m → ℕ) (hf : Antitone f)
    (i : ℕ) : (ofRowLensFin f hf).rowLen i = vecAt' f i := by
  dsimp only [vecAt']; split_ifs with hi
  · exact rowLen_ofRowLensFin f hf ⟨i, hi⟩
  · exact rowLen_ofRowLensFin_eq_zero_of_le f hf (Nat.not_lt.mp hi)
private theorem crit_of_vecAt' {m : ℕ} (f : Fin m → ℕ) (hf : Antitone f) (s d : ℕ)
    (hd : 0 < d) (hge : d + s ≤ vecAt' f (d - 1)) (hlt : vecAt' f d < d + 1 + s) :
    (ofRowLensFin f hf).frobeniusCritIdx s = d := by
  rw [← rowLen_ofRowLensFin_eq_vecAt' f hf] at hge hlt
  refine le_antisymm (by by_contra! h; have := lt_frobeniusCritIdx_iff_le_rowLen.mp h; omega) ?_
  have := lt_frobeniusCritIdx_iff_le_rowLen.mpr
    (by omega : d - 1 + 1 + s ≤ (ofRowLensFin f hf).rowLen (d - 1)); omega
private theorem avoidsFrob_of_vecAt' {m : ℕ} (f : Fin m → ℕ) (hf : Antitone f) (s d : ℕ)
    (h : 0 < d ∧ d + s < vecAt' f (d - 1) ∧ vecAt' f d < d + 1 + s) :
    (ofRowLensFin f hf).frobeniusCritIdx s = d ∧ (ofRowLensFin f hf).AvoidsFrobeniusTop s := by
  have hc := crit_of_vecAt' f hf s d h.1 (by omega) h.2.2
  exact ⟨hc, (avoidsFrobeniusTop_iff_strict _ _).mpr fun _ ↦ by
    rw [hc, rowLen_ofRowLensFin_eq_vecAt']; exact h.2.1⟩
private theorem rowMult_ofRowLensFin_eq {n k : ℕ} (f : Fin n → ℕ) (hf : Antitone f)
    (hk : 0 < k) : (ofRowLensFin f hf).rowMult k = #{i : Fin n | f i = k} := by
  rw [rowMult_def]
  refine Finset.card_bij (fun i hi ↦ ⟨i, (Finset.mem_range.mp
      (Finset.mem_filter.mp hi).1).trans_le (colLen_zero_ofRowLensFin_le f hf)⟩)
    (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ by injection h) (fun i hi ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hi ⊢
    rw [← rowLen_ofRowLensFin f hf ⟨i, _⟩]; exact hi.2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hrow : (ofRowLensFin f hf).rowLen i = k := by rw [rowLen_ofRowLensFin f hf i]; exact hi
    have hlt : (i : ℕ) < (ofRowLensFin f hf).colLen 0 :=
      mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega))
    exact ⟨i.val, ⟨Finset.mem_range.mpr hlt, hrow⟩, Fin.ext rfl⟩
private theorem rowMult_ofRowLensFin_eq_zero_of_lt {n k : ℕ} (f : Fin n → ℕ) (hf : Antitone f)
    (hk : 0 < k) (h : ∀ i : Fin n, f i < k) : (ofRowLensFin f hf).rowMult k = 0 := by
  rw [rowMult_ofRowLensFin_eq f hf hk, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun i _ ↦ (h i).ne

/-- Concrete non-vacuity verification on `(5, 3, 2, 2) ⊢ 12` at `j = 2` and on `(4, 3, 2) ⊢ 9`
at `j = 1`. -/
theorem ex_cor_bijection :
    let la1 := ofRowLensFin ![5, 3, 2, 2] (Fin.antitone_iff_succ_le.mpr (by decide))
    let ν1 := ofRowLensFin ![4, 4, 2, 2] (Fin.antitone_iff_succ_le.mpr (by decide))
    let μ1 := ofRowLensFin ![5, 2, 2] (Fin.antitone_iff_succ_le.mpr (by decide))
    let la2 := ofRowLensFin ![4, 3, 2] (Fin.antitone_iff_succ_le.mpr (by decide))
    let μ2 := ofRowLensFin ![4, 3] (Fin.antitone_iff_succ_le.mpr (by decide))
    let ν2 := ofRowLensFin ![3, 3, 3] (Fin.antitone_iff_succ_le.mpr (by decide))
    ∃ (hla1 : ¬ la1.IsOddMexFrom 2) (hν1 : ¬ ν1.AvoidsFrobeniusTop 2)
      (hla2 : ¬ la2.IsOddMexFrom 1),
      la1.mexFrom 2 = 4 ∧ (phiPrimeDiagramEquiv 2 ⟨la1, hla1⟩ : YoungDiagram) = ν1 ∧
        (notAvoidsFrobeniusTopEquiv 2 ⟨ν1, hν1⟩ : YoungDiagram) = μ1 ∧
        la2.mexFrom 1 = 5 ∧ phiPrimePairMap 1 1 ⊥ = μ2 ∧
        (phiPrimeDiagramEquiv 1 ⟨la2, hla2⟩ : YoungDiagram) = ν2 ∧
        ν2.frobeniusCritIdx 1 = 2 ∧ ν2.rowLen 1 = 3 ∧ ν2.card = 9 := by
  intro la1 ν1 μ1 la2 μ2 ν2
  have hm_la1 : la1.mexFrom 2 = 4 := by
    rw [YoungDiagram.mexFrom_eq_iff]; refine ⟨by omega, ?_, fun t ht1 ht2 ↦ ?_⟩
    · rw [rowMult_ofRowLensFin_eq _ _ (by decide)]; decide
    · have ht3 : t = 3 := by omega
      subst ht3; rw [rowMult_ofRowLensFin_eq _ _ (by decide)]; decide
  have hla1 : ¬ la1.IsOddMexFrom 2 := not_isOddMexFrom_iff.mpr ⟨0, by rw [hm_la1]⟩
  have hν1_crit : ν1.frobeniusCritIdx 2 = 2 :=
    crit_of_vecAt' ![4, 4, 2, 2] _ 2 2 (by decide) (by decide) (by decide)
  have hν1 : ¬ ν1.AvoidsFrobeniusTop 2 := (not_avoidsFrobeniusTop_iff ν1 2).mpr
    ⟨by omega, by rw [hν1_crit, rowLen_ofRowLensFin_eq_vecAt']; decide⟩
  obtain ⟨hμ1_crit, hμ1_av⟩ := avoidsFrob_of_vecAt' ![5, 2, 2] _ 3 1 (by decide)
  have hμ1_not4 : ¬ hasPartDiagram μ1 4 := by
    rw [not_hasPartDiagram_of_pos (by decide), rowMult_ofRowLensFin_eq _ _ (by decide)]; decide
  have hk1 : (evenMexDiagramEquiv 2 ⟨la1, hla1⟩).1 = 0 := by rw [evenMexDiagramEquiv_fst, hm_la1]
  have hγ1 : (evenMexDiagramEquiv 2 ⟨la1, hla1⟩).2.1 = μ1 := by
    rw [evenMexDiagramEquiv_snd_coe, hk1]; refine eq_iff_forall_rowMult.mpr fun r ↦ ?_
    rw [rowMult_sdiffParts]; rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · simp
    · by_cases hr5 : r ≤ 5
      · interval_cases r <;> (rw [rowMult_ofRowLensFin_eq _ _ (by decide),
          rowMult_ofRowLensFin_eq _ _ (by decide), rowMult_shiftedStaircase]; decide)
      · rw [rowMult_ofRowLensFin_eq_zero_of_lt, rowMult_ofRowLensFin_eq_zero_of_lt, Nat.zero_sub]
        all_goals first | omega | (intro i; fin_cases i <;> dsimp <;> omega)
  have hpair1 : phiPrimePairMap 2 0 μ1 = μ1 := by rw [phiPrimePairMap_def]; exact
    (phiIterCount_eq_of_stopping 3 0 (N := 0) (by simpa using hμ1_not4) rfl hμ1_av
      fun _ hm ↦ by omega).2
  have hfrob1 : phiPrimeFrobDiagram 2 μ1 = ν1 := rowLen_injective (funext fun i ↦ by
    rw [rowLen_phiPrimeFrobDiagram 2 hμ1_av, hμ1_crit]
    simp only [ν1, rowLen_ofRowLensFin_eq_vecAt', vecAt']
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i) with
      rfl | rfl | rfl | rfl | hi <;> first | decide | (split_ifs <;> omega))
  have hmap1 : (phiPrimeDiagramEquiv 2 ⟨la1, hla1⟩ : YoungDiagram) = ν1 := by
    rw [phiPrimeDiagramEquiv_apply_coe, hγ1, hk1, hpair1, hfrob1]
  have hinv1 : (notAvoidsFrobeniusTopEquiv 2 ⟨ν1, hν1⟩ : YoungDiagram) = μ1 := by
    rw [notAvoidsFrobeniusTopEquiv_apply_coe]; dsimp only
    rw [← hfrob1, psiPrimeFrobDiagram_phiPrimeFrobDiagram hμ1_av]
  have hla2_ss : la2 = shiftedStaircase 1 3 := rowLen_injective (funext fun i ↦ by
    rw [rowLen_ofRowLensFin_eq_vecAt', rowLen_shiftedStaircase, vecAt']
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i) with
      rfl | rfl | rfl | hi <;> first | decide | (split_ifs <;> omega))
  have hm_la2 : la2.mexFrom 1 = 5 := by rw [hla2_ss, mexFrom_shiftedStaircase]
  have hla2 : ¬ la2.IsOddMexFrom 1 := not_isOddMexFrom_iff.mpr ⟨1, by rw [hm_la2]⟩
  have hk2 : (evenMexDiagramEquiv 1 ⟨la2, hla2⟩).1 = 1 := by rw [evenMexDiagramEquiv_fst, hm_la2]
  have hγ2 : (evenMexDiagramEquiv 1 ⟨la2, hla2⟩).2.1 = ⊥ := by
    rw [evenMexDiagramEquiv_snd_coe, hk2]; dsimp only; rw [hla2_ss]
    exact eq_iff_forall_rowMult.mpr fun _ ↦ by simp [rowMult_sdiffParts]
  have hμ2_ss : shiftedStaircase 2 2 = μ2 := rowLen_injective (funext fun i ↦ by
    rw [rowLen_ofRowLensFin_eq_vecAt', rowLen_shiftedStaircase, vecAt']
    rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with
      rfl | rfl | hi <;> first | decide | (split_ifs <;> omega))
  have hpair2 : phiPrimePairMap 1 1 ⊥ = μ2 := by
    rw [phiPrimePairMap_def, (phiPairMap_bot_of_le_one 2 (k := 1) (by decide)).2, hμ2_ss]
  obtain ⟨hμ2_crit, hμ2_av⟩ := avoidsFrob_of_vecAt' ![4, 3] _ 2 1 (by decide)
  have hfrob2 : phiPrimeFrobDiagram 1 μ2 = ν2 := rowLen_injective (funext fun i ↦ by
    rw [rowLen_phiPrimeFrobDiagram 1 hμ2_av, hμ2_crit]
    simp only [ν2, rowLen_ofRowLensFin_eq_vecAt', vecAt']
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i) with
      rfl | rfl | rfl | hi <;> first | decide | (split_ifs <;> omega))
  have hmap2 : (phiPrimeDiagramEquiv 1 ⟨la2, hla2⟩ : YoungDiagram) = ν2 := by
    rw [phiPrimeDiagramEquiv_apply_coe, hγ2, hk2, hpair2, hfrob2]
  have hν2_crit : ν2.frobeniusCritIdx 1 = 2 :=
    crit_of_vecAt' ![3, 3, 3] _ 1 2 (by decide) (by decide) (by decide)
  have hν2_row1 : ν2.rowLen 1 = 3 := by rw [rowLen_ofRowLensFin_eq_vecAt']; decide
  have hν2_card : ν2.card = 9 := by rw [card_ofRowLensFin]; decide
  exact ⟨hla1, hν1, hla2, hm_la1, hmap1, hinv1, hm_la2, hpair2, hmap2,
    hν2_crit, hν2_row1, hν2_card⟩

end Papers.arxiv_2203_04267
